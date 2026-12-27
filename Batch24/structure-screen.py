import pathlib,re,json,sys
root=pathlib.Path('.').resolve()
local=root/'b24_structures/screening'
base=local/'prior23'; shared=root/'shared-lean419'
sets={'B23': [*base.glob('LeanMathProofs/**/*.lean'),*base.glob('Errata/**/*.lean'),base/'CATALOG.csv',*base.glob('Errata/*.md')],
'mathlib':list((shared/'repo/.lake/packages/mathlib/Mathlib').rglob('*.lean')),
'miniF2F_ProofNet_compfiles':[p for d in ['miniF2F','ProofNet','compfiles'] for p in (shared/'corpora'/d).rglob('*') if p.is_file() and p.suffix in {'.lean','.json','.jsonl','.csv'}],
'StatLean':list(next(local.glob('Stat-Lean-*')).glob('StatLean/**/*.lean')),
'additional_public':[p for d in ['englib','formal-science','lean4phys','physlib','quantumlean'] for p in (shared/'corpora'/d).rglob('*.lean')]}
pat=[(a,b) for a,b in (x.strip().split('\t') for x in open(local/'patterns.tsv'))]
if len(sys.argv)>1:pat=[(k,r) for k,r in pat if k==sys.argv[1]]
parts={f'P{i}':k for i,(k,_) in enumerate(pat)}
regex=re.compile('|'.join(f'(?P<P{i}>{r})' for i,(_,r) in enumerate(pat)),re.I)
results={}
def collect(text,id,hits):
 found=set()
 for m in regex.finditer(text):
  k=parts[m.lastgroup]
  if k not in found:
   hits[k].append(str(id)+'::'+text[max(0,m.start()-55):m.end()+90].replace('\n',' '))
   found.add(k)
for group,files in sets.items():
 hits={k:[] for k,_ in pat}
 for p in files:
  t=p.read_text(errors='replace')
  collect(t,p.relative_to(root),hits)
 results[group]=hits
 print(group,len(files),flush=True)
data=json.load(open(shared/'corpora/lean_workbook.json'))
print('Workbook',len(data),flush=True)
hits={k:[] for k,_ in pat}
for i,row in enumerate(data): collect(str(row),i,hits)
results['Workbook']=hits
for k,_ in pat:
 print(k,' '.join(f'{g}={len(v[k])}' for g,v in results.items()))
for group,v in results.items():
 for k,ls in v.items():
  if ls:
   print(group,k,*ls[:50],sep='\n')
(local/('hits-'+sys.argv[1]+'.json' if len(sys.argv)>1 else 'hits.json')).write_text(json.dumps(results,ensure_ascii=False,indent=2))
