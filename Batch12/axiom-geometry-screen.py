import json, re, pathlib
import sys
root=pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.').resolve()
pats={
 'weakFrame':r'weak[ _-]*betweenness|betweenness[ _-]*(frame|algebra)|duentsch|düntsch|gruszczy|mench[oó]n|BT2s|BT3.*BTW|BTW.*BT3',
 'quasiTree':r'quasi[ _-]*tree|courcelle|betweenness.*median|median.*betweenness|noncollinear.*median|noncollinear.*unique.*median',
 'DSet':r'adeleke|goodrick|estrada.*D.set|homogeneous[ _-]*D[ _-]*set|D[ _-]*sets.*separation|DSet.*transitiv|transitiv.*DSet|D\(ab;xy\)',
 'weakHierarchy':r'weak[ _-]*hierarch|changat|narasimha.shenoi|closed[ _-]*hierarch|triple[ _-]*helly|no[ _-]*triangle[ _-]*pattern|pairwise intersection.*transit',
}
for name,pat in pats.items():
 r=re.compile(pat,re.I)
 print('\n===',name,pat)
 for label, folder in [('baseline',root/'lean-math-proofs-batch12'/'LeanMathProofs'),('mathlib',root/'lean20_env'/'mathlib4'/'Mathlib'),('Compfiles',root/'lean60_batch02_geometry_screen'/'compfiles'),('miniF2F',root/'lean60_batch02_geometry_screen'/'minif2f'),('ProofNet',root/'lean60_batch02_geometry_screen'/'proofnet')]:
  n=0
  for f in folder.rglob('*.lean'):
   s=f.read_text(errors='ignore')
   if r.search(s): print(label, f.relative_to(folder),r.search(s).group(0));n+=1
  print(label,'files hit',n)
 print('Workbook:')
 rows=json.load(open(root/'lean60_batch02_geometry_screen'/'lean_workbook.json'))
 n=0
 for i,row in enumerate(rows):
  s=' '.join(str(row[k]) for k in ('natural_language_statement','formal_statement'))
  if r.search(s): print(i,r.search(s).group(0),s[:400]);n+=1
 print('rows',len(rows),'hits',n)
