import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1]).resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch14'; M=B/'.lake/packages/mathlib/Mathlib'
rules={
'Galois2022Q2c':[('351','perpendicular','parallel','3/2'),('l_1','351','3/2','triangle'),('39','16','351','k^2')],
'Galois2022Q4a':[('bauman','length5','a'),('baumanstring','52'),('firstandlast','letters','length5','52')],
'Galois2022Q4b':[('bauman','length6','b'),('bauman','1772'),('length6','b','1772','adjacent')],
'Hypatia2022Q3d':[('x^2-12x+39',),('x^2-12*x+39',),('alternates','39','12','quadratic')],
'Hypatia2023Q2b':[('fgd','agd','abg'),('rectangle','fgd','15','5'),('f*s','15*(1-s)','5')],
'Hypatia2023Q2c':[('pqrs','asr','rqd'),('pqrs','rectangle','pq','6','15'),('br','ap','pd','rc','pqrs','shaded')],
'Hypatia2023Q4b':[('product','divisibleby5','notdivisibleby7','four'),('565/2187',),('1695','6561','product')],
'Fryer2023Q3c':[('aca2','bac','15','12'),('1010*a+100*c+2','100*b+10*a+c'),('non-zerodigits','bac','divisibleby15')],
'Galois2023Q3d':[('12thverticalline','y=4x'),('triangle','y=4x','area','half','12'),('12','1/64','triangle','half')],
'Galois2023Q1c':[('jigsaw','14','middlepieces'),('grid','14middlepieces','edgepieces'),('puzzle','14','22','34')]
}
def norm(s):return re.sub(r'\s+','',s.lower().replace('\\,','').replace('\\cdot','*').replace('\\times','×').replace('\\left','').replace('\\right',''))
def check(label,rows):
 counts={k:0 for k in rules};n=0
 for ident,txt in rows:
  n+=1;s=norm(txt)
  for k,pats in rules.items():
   if k.lower() in s or any(all(norm(t) in s for t in pat) for pat in pats):
    counts[k]+=1
    if counts[k]<=10:print('HIT',label,k,ident,txt[:1400].replace('\n',' '),flush=True)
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
check('742 baseline',files(B/'LeanMathProofs','*.lean'))
check('historical project docs',files(B,'*.md'))
