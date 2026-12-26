import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1]).resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch16'; M=B/'.lake/packages/mathlib/Mathlib'
rules={
'Fryer2016Q3c':r'fryer[ _-]*2016.{0,200}(3c|3[ (]c)|2016[ _-]*fryer.{0,200}(3c|3[ (]c)|KPMQ|median.{0,100}63.{0,100}quadrilateral',
'Fryer2017Q3c':r'fryer[ _-]*2017.{0,200}(3c|3[ (]c)|2017[ _-]*fryer.{0,200}(3c|3[ (]c)|chord.{0,200}(PU|QU).{0,150}(RV|UV)|5\s*\*?m.{0,20}3\s*\*?\(n\s*\+\s*6\)',
'Fryer2017Q4c':r'fryer[ _-]*2017.{0,200}(4c|4[ (]c)|2017[ _-]*fryer.{0,200}(4c|4[ (]c)|dave.{0,100}yona|yona.{0,100}tam|cand(y|ies).{0,250}2n\s*\+\s*3',
'Galois2016Q2c':r'galois[ _-]*2016.{0,200}(2c|2[ (]c)|2016[ _-]*galois.{0,200}(2c|2[ (]c)|shanks[ _-]*decorated|double[ _-]*shanks',
'Galois2017Q2c':r'galois[ _-]*2017.{0,200}(2c|2[ (]c)|2017[ _-]*galois.{0,200}(2c|2[ (]c)|isaac.{0,150}jacob.{0,150}karla|breakfast.{0,300}18\.55',
'Galois2017Q2d':r'galois[ _-]*2017.{0,200}(2d|2[ (]d)|2017[ _-]*galois.{0,200}(2d|2[ (]d)|larry.{0,150}mio|breakfast.{0,300}11\.98',
'Hypatia2016Q2c':r'hypatia[ _-]*2016.{0,200}(2c|2[ (]c)|2016[ _-]*hypatia.{0,200}(2c|2[ (]c)|chord.{0,200}65.{0,200}72|65.{0,200}chord.{0,150}112',
'Hypatia2016Q4b':r'hypatia[ _-]*2016.{0,200}(4b|4[ (]b)|2016[ _-]*hypatia.{0,200}(4b|4[ (]b)|erin.{0,100}pizza|lino.{0,100}pizza|pizza.{0,200}7\.20',
'Hypatia2017Q3d':r'hypatia[ _-]*2017.{0,200}(3d|3[ (]d)|2017[ _-]*hypatia.{0,200}(3d|3[ (]d)|y.{0,8}\^2.{0,10}/.{0,8}k.{0,8}\^3.{0,150}y.{0,10}/k|parabola.{0,150}k\^3',
'Hypatia2017Q4bi':r'hypatia[ _-]*2017.{0,200}(4b|4[ (]b)|2017[ _-]*hypatia.{0,200}(4b|4[ (]b)|G\(6,\s*3\).{0,100}L\(5,\s*3\)|zigzag.{0,120}number.{0,200}first.{0,50}digit',
}
patterns={k:re.compile(v,re.I) for k,v in rules.items()}
def check(label,rows):
 counts={k:0 for k in patterns};n=0
 for ident,txt in rows:
  n+=1
  for k,r in patterns.items():
   h=r.search(txt)
   if h:
    counts[k]+=1
    if counts[k]<=100: print('HIT',label,k,ident,flush=True)
 print(label,'records',n,'counts',counts,flush=True)
def files(path,glob):
 return ((str(p.relative_to(path)),p.read_text(errors='replace')) for p in path.rglob(glob) if '.git' not in p.parts)
w=json.load(open(C/'lean_workbook.json'))
check('WorkbookPlus',((str(i),str(row.get('natural_language_statement',''))+'\n'+str(row.get('formal_statement',''))) for i,row in enumerate(w)))
check('miniF2F',files(C/'minif2f','*.lean'))
check('ProofNet source',files(C/'proofnet','*.lean'))
check('ProofNet datasets',((f+':'+str(i),line) for f,t in files(C/'proofnet','*.jsonl') for i,line in enumerate(t.splitlines())))
check('Compfiles',files(C/'compfiles','*.lean'))
check('Mathlib',files(M,'*.lean'))
check('baseline',files(B/'LeanMathProofs','*.lean'))
