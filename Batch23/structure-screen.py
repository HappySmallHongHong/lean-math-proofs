import pathlib,re,json,sys
root=pathlib.Path('.').resolve()
base=root/'b22-final/staged'; shared=root/'shared-lean419'; local=root/'b23_structures/screening'
sets={'B22': [*base.glob('LeanMathProofs/**/*.lean'),*base.glob('Errata/**/*.lean'),base/'CATALOG.csv',*base.glob('Errata/*.md')],
'mathlib':list((shared/'repo/.lake/packages/mathlib/Mathlib').rglob('*.lean')),
'miniF2F_ProofNet_compfiles':[p for d in ['miniF2F','ProofNet','compfiles'] for p in (shared/'corpora'/d).rglob('*') if p.is_file() and p.suffix in {'.lean','.json','.jsonl','.csv'}],
'StatLean':list(next(local.glob('Stat-Lean-*')).glob('StatLean/**/*.lean')),
'additional_public':[p for d in ['englib','formal-science','lean4phys','physlib','quantumlean'] for p in (shared/'corpora'/d).rglob('*.lean')]}
patterns=[(a,re.compile(b,re.I)) for a,b in (x.strip().split('\t') for x in open(local/'patterns.tsv'))]
if len(sys.argv)>1: patterns=[(k,r) for k,r in patterns if k==sys.argv[1]]
results={}
for group,files in sets.items():
 hits={k:[] for k,_ in patterns}
 for p in files:
  t=p.read_text(errors='replace')
  for k,rx in patterns:
   if m:=rx.search(t):
    hits[k].append(str(p.relative_to(root))+'::'+t[max(0,m.start()-55):m.end()+90].replace('\n',' '))
 results[group]=hits
 print(group,len(files),flush=True)
data=json.load(open(shared/'corpora/lean_workbook.json'))
print('Workbook',len(data),flush=True)
hits={k:[] for k,_ in patterns}
for i,row in enumerate(data):
 t=str(row)
 for k,rx in patterns:
  if m:=rx.search(t): hits[k].append(str(i)+'::'+t[max(0,m.start()-55):m.end()+90])
results['Workbook']=hits
for k,_ in patterns:
 print(k,' '.join(f'{g}={len(v[k])}' for g,v in results.items()))
for group,v in results.items():
 for k,ls in v.items():
  if ls:
   print(group,k,*ls[:50],sep='\n')
(local/('hits-'+sys.argv[1]+'.json' if len(sys.argv)>1 else 'hits.json')).write_text(json.dumps(results,ensure_ascii=False,indent=2))
