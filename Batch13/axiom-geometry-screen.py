import json, re, pathlib
import sys
root=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else '.').resolve()
pats={
 'roads':r'bankston|road[ _-]*system|additive[ _-]*road|separative[ _-]*road|betweenness.*disjunctiv|disjunctiv.*betweenness',
 'semimatroid':r'semi[ _-]*matroid|ardila|kawahara|central[ _-]*set.*rank|rank.*central[ _-]*set',
 'partialQuadrangle':r'partial[ _-]*quadrangle|PQ\(s,t|bamberg|de[ _-]*clerck|durante.*quadrangle|triangle[ _-]*free.*strongly[ _-]*regular',
 'separationConvexity':r'chepoi|s3[ _-]*convex|semispace|copoint.*convex|convex.*copoint|separation[ _-]*axiom[ _-]*S.?3|halfspace.*semispace',
}
for name,pat in pats.items():
 r=re.compile(pat,re.I)
 print('\n===',name,pat)
 for label, folder in [('baseline',root/'lean-math-proofs-batch13'/'LeanMathProofs'),('mathlib',root/'lean20_env'/'mathlib4'/'Mathlib'),('Compfiles',root/'lean60_batch02_geometry_screen'/'compfiles'),('miniF2F',root/'lean60_batch02_geometry_screen'/'minif2f'),('ProofNet',root/'lean60_batch02_geometry_screen'/'proofnet')]:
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
