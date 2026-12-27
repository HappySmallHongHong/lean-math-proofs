import pathlib,re,json,hashlib,zipfile
from collections import defaultdict
base=pathlib.Path('../shared-lean419')
pats={a:re.compile(v,re.I) for a,v in json.load(open('patterns.json')).items()}
allpat=re.compile('|'.join(f'(?P<{a}>{v.pattern})' for a,v in pats.items()),re.I)
def scan(records,name,n):
 print('\nCORPUS',name,n,flush=True);out=defaultdict(list);counts=defaultdict(int)
 for label,s in records:
  found={m.lastgroup for m in allpat.finditer(s)}
  for a in found:
   counts[a]+=1
   if len(out[a])<12:
    m=pats[a].search(s);out[a].append((label,s[max(0,m.start()-65):m.end()+100]))
 for a in pats: print(a,counts[a],out[a],flush=True)
wb=base/'corpora/lean_workbook.json'
rawl=wb.read_bytes();raw=json.loads(rawl)
print('Workbook sha',hashlib.sha256(rawl).hexdigest(),flush=True)
scan(((i,' '.join(str(r.get(k,'')) for k in ['formal_statement','natural_language_statement','answer','proof'])) for i,r in enumerate(raw)),'canonical workbook',len(raw))
dirs={'Pinned Mathlib':base/'repo/.lake/packages/mathlib/Mathlib','compfiles':base/'corpora/compfiles','miniF2F':base/'corpora/miniF2F','ProofNet':base/'corpora/ProofNet','formal-science':base/'corpora/formal-science'}
for name,d in dirs.items():
 fs=list(d.rglob('*.lean'))
 scan(((str(f.relative_to(d)),f.read_text(errors='replace')) for f in fs),name,len(fs))
with zipfile.ZipFile('../Batch23_1342Modules_PENDING_INTEGRATION.zip') as z:
 fs=[f for f in z.namelist() if f.startswith('LeanMathProofs/') and f.endswith('.lean')]
 scan(((f,z.read(f).decode(errors='replace')) for f in fs),'complete pending B23 baseline',len(fs))
