import re,json,pathlib,sys
screen, mathlib, previous = map(pathlib.Path, sys.argv[1:4])
# Usage: python number-screen.py CORPUS_DIR MATHLIB_ROOT HISTORICAL_REPO
P={
'BMO2016R1Q2':[r'5y.{0,30}8y.{0,30}25y',r'5\*y.{0,40}max\(8\*y.{0,50}max\(25\*y'],
'BMO2016R1Q3':[r'n\^2-6\*?n=m\^2\+m-10',r'm\^2\+m-10=n\^2-6\*?n'],
'BMO2015R1Q3':[r'quadratic.{0,100}successive.{0,100}fibonacci',r'successiveterms.{0,100}fibonacci.{0,100}sequence',r'an\^2\+bn\+c.{0,150}fibonacci'],
'BMO2013R1Q3':[r'2013.{0,40}(?:digit3|threes)',r'3\^\{?2013\}?.{0,40}3s',r'highestpowerof3.{0,80}2013'],
'BMO2012R1Q3':[r'x\^2-4\*?y\+7.{0,50}y\^2-6\*?z\+14',r'y\^2-6\*?z\+14.{0,50}z\^2-2\*?x-7'],
'BMO2012R1Q4':[r'12\*?n-119.{0,80}75\*?n-539',r'75\*?n-539.{0,80}12\*?n-119'],
'BMO2011R1Q1':[r'n\^2\+20\*?n\+11',r'20\*?n\+n\^2\+11'],
'BMO2011R1Q4':[r'doublethenumberofballsinonebag',r'triplethenumberofballsinonebag',r'removeanequalnumberofballs'],
'BMO2010R1Q1':[r'40\\frac\{3\}\{4\}',r'40\.75.{0,100}removed',r'average.{0,80}40(?:3/4|\.75)'],
'BMO2010R1Q2':[r'cube.{0,60}hole.{0,100}(?:surfacearea|volume)',r'hole.{0,100}volume.{0,100}surfacearea'],
'BMO2017R1Q1':[r'365.{0,80}remainders.{0,100}366',r'366.{0,80}remainders.{0,100}365'],
'BMO2017R1Q4':[r'a_?\{?n\+1\}?\+a_?\{?n\}?=\(a_?\{?n\+1\}?-a_?\{?n\}?\)\^2',r'a.{0,20}2017.{0,100}possiblevalues'],
'BMO2014R1Q2':[r'2\(p\+a\+1\).{0,80}square',r'primegreaterthan3.{0,100}multipleof12'],
'BMO2014R1Q4':[r'x\^n\+x\^\{?-n\}?.{0,150}integer',r'x\^n\+1/x\^n.{0,150}(?:divis|integer)'],
'BMO2015R1Q6':[r'charminginteger',r'sumofdifferent.{0,30}3\^i5\^j'],
'BMO2015R1Q1':[r'2015.{0,80}book.{0,40}shelf',r'2016.{0,80}book.{0,40}shelf'],
}
def norm(t):return re.sub(r'\s+','',t.lower().replace('−','-').replace('\\left','').replace('\\right','').replace('\\cdot','*').replace('\\times','*').replace('\\displaystyle',''))
def scan(label,items):
 print(label,flush=True);counts={k:0 for k in P}
 for ident,t in items:
  q=norm(t)
  for k,ps in P.items():
   if any(re.search(p,q,re.S) for p in ps):
    counts[k]+=1
    if counts[k]<=10:print(k,ident,flush=True)
 print(counts,flush=True)
a=json.load(open(screen/'lean_workbook.json'));scan('Workbook+Plus 140214',((i,e['natural_language_statement']+' '+e['formal_statement']) for i,e in enumerate(a)))
for root in [screen/'miniF2F',screen/'ProofNet',screen/'compfiles',previous,mathlib/'Mathlib']:
 def items():
  for f in root.rglob('*.lean'):
   if '.lake' in f.parts:continue
   t=f.read_text(errors='ignore')
   for m in re.finditer(r'\b(?:theorem|lemma|example)\b[^\n]*(?:\n(?!\s*(?:theorem|lemma|example|def|private)\b)[^\n]*){0,7}',t):
    yield str(f.relative_to(root)),m.group()
 scan(root.name,items())
