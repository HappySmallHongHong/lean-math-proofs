import argparse,json,re,pathlib
parser=argparse.ArgumentParser(description='Re-run the Batch10 bounded candidate screen on pinned public corpora and the 502-module baseline.')
parser.add_argument('corpora',type=pathlib.Path);parser.add_argument('baseline',type=pathlib.Path);parser.add_argument('mathlib',type=pathlib.Path)
a=parser.parse_args();C=a.corpora;B=a.baseline;M=a.mathlib/'Mathlib'
rules={
'Fermat2026Q19':[('28balls','7colours','4patterns'),('ball','colour','pattern','2/39'),('fin7','fin4','702','36')],
'Fermat2026Q20':[('arushi','grid','7','-1'),('3×4','grid','c-d','-1','7'),('a+7+b+3','4+e+c+f')],
'Fermat2026Q21':[('parabola','-3x^2+4x+27','midpoint'),('-3*x^2+4*x+27','12'),('-3x^2+4x+27','origin')],
'Fermat2026Q22':[('verticalstrip','horizontalstrip','12/13'),('rectangle','20','26','strip','12/13'),('92*n-4*n^2','480')],
'Fermat2026Q24':[('greyrocks','spottedrocks'),('rocks','100','300','5:2','neither'),('n=7*k','m≤2*k','1624')],
'Fermat2022Q14':[('zebadiah','shirts'),('3redshirts','3blueshirts','3greenshirts'),('shirts','samecolour','differentcolours','5')],
'Fermat2022Q17':[('cylinder','300','900','doubl','450'),('2*pi*r','300','900','450'),('cylinder','300','900','radius','height')],
'Fermat2022Q19':[('pr=12','qr=16','mn'),('pqr','pnr','12','16','midpoint'),('(x-8)*16','(-6)*(-12)')],
'Fermat2022Q21':[('15steelbars','bags'),('steelbars','1kg','15kg','three'),('bags','mass','15','19','bar')],
'Fermat2022Q25':[('3×3','grid','divisibleby5','central'),('3x3','grid','divisibleby5','3073'),('a+b+c','d+5+e','f+g+h'),('magic','mod','3073')]
}
def norm(s):return re.sub(r'\s+','',s.lower().replace('\\,','').replace('\\cdot','*').replace('\\times','×').replace('\\left','').replace('\\right',''))
def check(label,rows):
 counts={k:0 for k in rules}; n=0
 for ident,txt in rows:
  n+=1;s=norm(txt)
  for k,pats in rules.items():
   if k.lower() in s or any(all(norm(t) in s for t in pat) for pat in pats):
    counts[k]+=1
    if counts[k]<=5:print('HIT',label,k,ident,flush=True)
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
check('502 baseline',files(B/'LeanMathProofs','*.lean'))
check('historical project docs',files(B,'*.md'))
