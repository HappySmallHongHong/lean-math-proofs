import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1]).resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch15'; M=B/'.lake/packages/mathlib/Mathlib'
rules={
'Fryer2018Q3d':r'fryer[ _-]*2018.*(3d|3[ (]d)|2018[ _-]*fryer.*(3d|3[ (]d)|54\s*/\s*125.{0,500}2\s*\*?m|2\s*\*?m.{0,500}54\s*/\s*125',
'Fryer2018Q4c':r'bauman|fryer[ _-]*2018.*(4c|4[ (]c)|2018[ _-]*fryer.*(4c|4[ (]c)',
'Fryer2021Q2c':r'giizhig|fryer[ _-]*2021.*(2c|2[ (]c)|2021[ _-]*fryer.*(2c|2[ (]c)|240.{0,50}100.{0,80}240.{0,50}180',
'Fryer2021Q3c':r'fryer[ _-]*2021.*(3c|3[ (]c)|2021[ _-]*fryer.*(3c|3[ (]c)|reverse[ _-]*operation.{0,300}(last|position)|prefix[ _-]*reversal.{0,300}(last|position)',
'Fryer2021Q3d':r'fryer[ _-]*2021.*(3d|3[ (]d)|2021[ _-]*fryer.*(3d|3[ (]d)|reverse[ _-]*operation.{0,300}(last|position)|prefix[ _-]*reversal.{0,300}(last|position)',
'Galois2019Q2c':r'galois[ _-]*2019.*(2c|2[ (]c)|2019[ _-]*galois.*(2c|2[ (]c)|1352.{0,300}(rectangle|perpendicular)|(rectangle|perpendicular).{0,300}1352',
'Galois2019Q4b':r'digit[ _-]*balanced|galois[ _-]*2019.*(4b|4[ (]b)|2019[ _-]*galois.*(4b|4[ (]b)',
'Hypatia2019Q3c':r'hypatia[ _-]*2019.*(3c|3[ (]c)|2019[ _-]*hypatia.*(3c|3[ (]c)|arithmetic.{0,100}mean.{0,100}geometric.{0,100}mean.{0,500}50|18.{0,30}32.{0,30}50',
'Hypatia2021Q2d':r'hypatia[ _-]*2021.*(2d|2[ (]d)|2021[ _-]*hypatia.*(2d|2[ (]d)|trapezoid.{0,400}42|42.{0,400}trapezoid',
'Hypatia2021Q4c':r'hypatia[ _-]*2021.*(4c|4[ (]c)|2021[ _-]*hypatia.*(4c|4[ (]c)|area.{0,100}three.{0,80}perimeter|area.{0,100}3.{0,80}perimeter|13.{0,10}84.{0,10}85.{0,300}14.{0,10}48.{0,10}50',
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
    if counts[k]<=100: print('HIT',label,k,ident,h.group(0), txt[max(0,h.start()-100):h.end()+200].replace('\n',' '),flush=True)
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
