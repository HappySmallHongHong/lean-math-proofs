import json,re,csv,pathlib,hashlib,collections
from concurrent.futures import ThreadPoolExecutor
base=pathlib.Path('../shared-lean419')
pats={a:re.compile(v,re.I) for a,v in json.load(open('screening.json')).items()}
wb=base/'corpora/lean_workbook.json'
raw=json.loads(wb.read_text())
print('CANONICAL WORKBOOK records',len(raw),'SHA256',hashlib.sha256(wb.read_bytes()).hexdigest())
print('Workbook fields',list(raw[0]))
hits={a:[] for a in pats}
for i,r in enumerate(raw):
 s=' '.join(str(r.get(k,'')) for k in ['formal_statement','natural_language_statement','answer'])
 for a,p in pats.items():
  m=p.search(s)
  if m:
   hits[a].append((i,s[max(0,m.start()-90):m.end()+150]))
for a,h in hits.items():
 print('\nWORKBOOK',a,'hits',len(h))
 for i,x in h[:25]: print(i,repr(x))
dirs={'Pinned mathlib':base/'repo/.lake/packages/mathlib/Mathlib','compfiles':base/'corpora/compfiles','miniF2F':base/'corpora/miniF2F','ProofNet':base/'corpora/ProofNet','formal-science':base/'corpora/formal-science','authored B22 baseline':pathlib.Path('../b22-final/staged/LeanMathProofs')}
for name,d in dirs.items():
 fs=list(d.rglob('*.lean'))
 print('\nCORPUS',name,len(fs),'files')
 if not fs:
  continue
 mh={k:[] for k in pats}
 for f in fs:
  s=f.read_text(errors='replace')
  for a,p in pats.items():
   if m:=p.search(s):
    mh[a].append((str(f.relative_to(d)),s[max(0,m.start()-70):m.end()+100]))
 for a,h in mh.items():
  print(a,'hits',len(h))
  for f,x in h[:10]:print(f,repr(x))
