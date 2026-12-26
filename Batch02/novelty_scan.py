import argparse, json, re, pathlib, subprocess
parser=argparse.ArgumentParser(description='Bounded mathematical fingerprint screen of public Lean corpora')
parser.add_argument('--mathlib-dir',required=True,type=pathlib.Path,help='mathlib4 checkout')
parser.add_argument('--benchmark-dir',required=True,type=pathlib.Path,help='directory with miniF2F and ProofNet checkouts')
parser.add_argument('--workbook-json',required=True,type=pathlib.Path,help='canonical combined Lean Workbook + Plus JSON')
args=parser.parse_args()
screen=args.benchmark_dir
patterns={
'SwissMO2027N0': (r'2026\*?[ma].*gcd',r'gcd.*2026\*?[ma]',r'2026[ma].*gcd'),
'SwissMO2027N1': (r'[pq]\^\{?2\}?\+[pq]\^\{?2\}?-1',r'[pq]\*[pq]\+[pq]\*[pq]-1'),
'SwissMO2026N1': (r'20\*?p\+26\*?q.*48',r'20\*?[ab]\+26\*?[ab].*48'),
'SwissMO2026N2': (r'\(n\+1\).*\(n\+2\).*\(n\+3\).*\(n\+4\).*\(n\+5\).*\(n\+6\)',),
'SwissMO2025N2': (r'2\*?p\^\{?2\}?-p\*?b\+1',r'p\*?\(a\+b\).*a\^\{?2\}?.*2\*?p\^\{?2\}?'),
'SwissMO2024N1': (r'\(a\+1\)\*?\(b\+1\).*n',r'n.*\(a\+1\)\*?\(b\+1\)'),
'SwissMO2024N2': (r'forall.*x.*∣n.*exists.*y.*∣n.*x\+y.*∣n',r'divisorxofn.*divisoryofn.*x\+y',r'x∣n.*∃y.*y∣n.*x\+y'),
'MR2026J729': (r'2026.*x\^\{?4\}?.*y\^\{?4\}?',r'x\^\{?4\}?.*y\^\{?4\}?.*2026',r'4052.*x\^\{?4\}?',r'x\^\{?4\}?.*4052'),
'MR2026S721': (r'2\*?n-3\*?m-1',r'm-1.*n-2.*n-2\*?m'),
'MR2026J733': (r'3\*?x\*?y\*?\(x\+y\).*60',r'3\*?z\*?\(x\+y\+z\)\*?\(x\+y\).*-63'),
}
patterns={k:[re.compile(p) for p in v] for k,v in patterns.items()}
def normalize(t):
 return re.sub(r'\s+','',t.lower().replace(r'\cdot','*').replace(r'\times','*').replace(r'\mid','∣').replace(r'\forall','forall').replace(r'\exists','exists').replace(r'\left','').replace(r'\right','').replace('−','-').replace('²','^2').replace('³','^3').replace('⁴','^4'))
def scan(records):
 out={k:[] for k in patterns};count=0
 for rid,t in records:
  count+=1; nt=normalize(t)
  for k,pats in patterns.items():
   if k=='SwissMO2024N1' and not any(x in nt for x in ['divis','∣','dvd','divide']): continue
   if any(p.search(nt) for p in pats):out[k].append((rid,t[:1100]))
 return count,out
# Each Lean file or benchmark JSONL row is one record; workbook uses statements
def file_records(paths):
 for p in paths:
  try:
   s=p.read_text(encoding='utf-8')
  except (UnicodeDecodeError,FileNotFoundError): continue
  if p.suffix=='.jsonl':
   for k,l in enumerate(s.splitlines()):
    try: row=json.loads(l)
    except:continue
    yield f'{p.name}:{k+1}',json.dumps(row,ensure_ascii=False)
  else:
   for k,l in enumerate(s.splitlines()):
    # line and next 3 to catch multi-line Lean statement
    if 'theorem' in l or 'lemma' in l or 'example' in l:
     yield f'{p.name}:{k+1}',' '.join(s.splitlines()[k:k+4])
def report(label,count,out):
 print(f'\n{label} ({count} statement records scanned)')
 for k,arr in out.items():
  print(f'{k}: {len(arr)} candidate matches')
  for rid,t in arr[:10]:print(' ',rid,repr(t))
for name in ['miniF2F','ProofNet']:
 paths=list((screen/name).rglob('*.lean'))+list((screen/name).glob('benchmark/*.jsonl'))
 print(name,subprocess.check_output(['git','-C',str(screen/name),'rev-parse','HEAD'],text=True).strip())
 report(name,*scan(file_records(paths)))
paths=[p for d in ['Mathlib','Archive','Counterexamples'] for p in (args.mathlib_dir/d).rglob('*.lean')]
report('mathlib4 v4.19.0',*scan(file_records(paths)))
j=json.load(open(args.workbook_json))
rows=((str(i)+' '+str(r.get('split','')),str(r.get('natural_language_statement',''))+'\n'+str(r.get('formal_statement',''))) for i,r in enumerate(j))
report('Lean Workbook + Plus canonical JSON',*scan(rows))
