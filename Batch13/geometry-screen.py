import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.').resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch13'; M=R/'lean20_env/mathlib4/Mathlib'
rules={
'Galois2025Q3c':[('10,15','20,27','rectangle'),('10m+b','8/m','b<50'),('-1,29','-2,39','-3,49')],
'Galois2025Q2d':[('magic','u+3','u-5','u+2'),('magicsquare','figure4','12','u')],
'Hypatia2025Q3b':[('mx-6','-x^2+7x-90'),('x^2+(m-7)x+84','parabola'),('parabola','84','-12','26','area')],
'Hypatia2025Q3c':[('3087','parabol'),('g+h','x^2','3087'),('9-h','3087','21/2')],
'Hypatia2024Q3c':[('gdef','circle','square'),('square','diameterbe','12'),('g-6','g-3','45','gdef')],
'Fryer2025Q4b':[('0,0','7,0','9,4','2,4'),('parallelogram','integercoordinates','cdg','perimeter')],
'Fryer2025Q4c':[('0,0','7,0','9,4','2,4'),('parallelogram','perimeter','4032','triangle')],
'Galois2024Q3d':[('gold','ball','black','hat','3/4'),('eighthball','7','probability'),('goldball','k','7')],
'Fryer2024Q4b':[('spinner','1,5,10','darsh'),('spinner','carole','darsh'),('spinner','2,3,4,6,7,8,9')],
'Fryer2024Q4c':[('spinner','5,8,15','2,10,18'),('spinner','gina','fynn','erin'),('1,3,4,6,7,9,11,12,13,14,16,17,19,20',)]
}
def norm(s):return re.sub(r'\s+','',s.lower().replace('\\,','').replace('\\cdot','*').replace('\\times','×').replace('\\left','').replace('\\right',''))
def check(label,rows):
 counts={k:0 for k in rules}; n=0
 for ident,txt in rows:
  n+=1;s=norm(txt)
  for k,pats in rules.items():
   if k.lower() in s or any(all(norm(t) in s for t in pat) for pat in pats):
    counts[k]+=1
    if counts[k]<=5:print('HIT',label,k,ident,txt[:1500].replace('\n',' '),flush=True)
 print(label,'records',n,'counts',counts,flush=True)
def files(path,glob):
 return ((str(p.relative_to(path)),p.read_text(errors='replace')) for p in path.rglob(glob) if '.git' not in p.parts)
def blocks(path):
 for f,t in files(path,'*.lean'):
  for i,s in enumerate(re.split(r'(?m)^\s*(?=(?:theorem|lemma|def)\s)',t)):
   yield f+':'+str(i),s
w=json.load(open(C/'lean_workbook.json'))
check('WorkbookPlus',((str(i),str(r.get('natural_language_statement',''))+'\n'+str(r.get('formal_statement',''))) for i,r in enumerate(w)))
check('miniF2F',blocks(C/'minif2f'))
check('ProofNet source',blocks(C/'proofnet'))
check('ProofNet datasets',((f+':'+str(i),line) for f,t in files(C/'proofnet','*.jsonl') for i,line in enumerate(t.splitlines())))
check('Compfiles',blocks(C/'compfiles'))
check('Mathlib',blocks(M))
check('682 baseline',files(B/'LeanMathProofs','*.lean'))
check('historical project docs',files(B,'*.md'))
