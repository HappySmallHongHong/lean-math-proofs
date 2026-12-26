import argparse,json,re,pathlib
parser=argparse.ArgumentParser(description='Re-run the Batch11 bounded candidate screen on pinned public corpora and the 562-module baseline.')
parser.add_argument('corpora',type=pathlib.Path);parser.add_argument('baseline',type=pathlib.Path);parser.add_argument('mathlib',type=pathlib.Path)
a=parser.parse_args();C=a.corpora;B=a.baseline;M=a.mathlib/'Mathlib'
rules={
'Fermat2020Q11':[('15cells','10cells','5×5','moved'),('5x5','15','3','x','move','empty'),('eachrow','eachcolumn','exactlythree','x','moved')],
'Fermat2020Q17':[('pq=5','qs','area','30','13'),('trianglepqr','qs','perpendicular','30','pq=5'),('5*b=60','c^2=25+b^2','60/13')],
'Fermat2020Q18':[('fourteams','tournament','3points','tie'),('teams','tournament','11','3points','1point'),('league','6games','12','18','draw')],
'Fermat2020Q20':[('cube','2,3,4,5,6,7','dot'),('dot','cube','27','13/27'),('cube','2,3,4,5,6,and7','odd')],
'Fermat2020Q21':[('36','2592','circle'),('1,72','3,24','4,18','6,12'),('circle','2592','176')],
'Fermat2020Q25':[('x-y','x-z','7/12'),('random','independent','x-y','x-z','1/2'),('width','3/2-x','7/12')],
'Fermat2021Q17':[('9distinctpositiveintegers','average','22'),('averages','smallest','largest','22','9'),('a+b=10','h+i=44')],
'Fermat2021Q18':[('semicircle','isosceles','5times','cos'),('pq=pr','semi-circles','5times'),('semicircle','triangle','sqrt8','cos')],
'Fermat2021Q22':[('cone','paint','radius3','slantheight5'),('cone','paint','27/32'),('slantheight','paint','5','3','2')],
'Fermat2021Q23':[('shadeddots','100000','equilateral'),('unshaded','111645','triangle'),('3^n','2^n','100000','shaded')]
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
check('562 baseline',files(B/'LeanMathProofs','*.lean'))
check('historical project docs',files(B,'*.md'))
