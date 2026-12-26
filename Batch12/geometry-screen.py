import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.').resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch12'; M=R/'lean20_env/mathlib4/Mathlib'
rules={
'Fermat2019Q14':[('lettersa,b,c,d,ande','grid','exactlyonce'),('grid','a&','&e','&c&a','e&','b&c','&d','star'),('latin','g3 1','fin5')],
'Fermat2019Q15':[('sixidenticalredballs','threeidenticalgreenballs'),('6redballs','3greenballs','four','arrange'),('balls','red','green','arrangements','15','identical')],
'Fermat2019Q22':[('qv=9','st=5','circle'),('diameter','qv','st','9','5','circle','91'),('r-9/2','r-5','41/2')],
'Fermat2019Q24':[('r+87','r+7','negative'),('x^2-(r+7)*x+r+87',),('-87','-23','8098','quadratic')],
'Fermat2019Q25':[('m^2+2m-1','n-m','perimeter'),('m^2+2*m-1','n-m'),('angle','bisector','n-m','m^2+2m')],
'Fermat2018Q17':[('cos','mpn','midpoints','square'),('cos','mpn','2','square'),('square','midpoints','4/5','cos')],
'Fermat2018Q22':[('3kx+4k^2','parabola','80'),('3*k*x+4*k^2','160'),('3kx+4k','triangle','area80')],
'Fermat2018Q24':[('hockeypucks','greenbuckets'),('4hockeypucks','3pucks','2pucks','1puck'),('buckets','green','89/243')],
'Fermat2017Q17':[('144identicalcubes','perimeter'),('144','rectangularprism','perimeter','20','height'),('a+b=10','a*b*h=144')],
'Fermat2017Q19':[('3x+8y=24','equidistant'),('3*a+8*y=24','144/55'),('24/11','24/5','axes')]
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
check('622 baseline',files(B/'LeanMathProofs','*.lean'))
check('historical project docs',files(B,'*.md'))
