import re,json,pathlib,sys
screen, mathlib, previous = map(pathlib.Path, sys.argv[1:4])
# Usage: python number-screen.py CORPUS_DIR MATHLIB_ROOT HISTORICAL_REPO
P={
'BMO2003R1Q4':[r'wicked',r'threeconsecutive.{0,80}subset',r'subset.{0,80}threeconsecutive.{0,80}(?:10|ten)'],
'BMO2001DecR1Q1':[r'\\frac\{1\}\{m\}\+\\frac\{4\}\{n\}=\\frac\{1\}\{12\}',r'1/m\+4/n=1/12'],
'BMO2001DecR1Q3':[r'x\+.{0,20}x.?/6.{0,30}x.?/2.{0,30}2\*?x.?/3',r'x\+\\left\\lfloor.{0,20}x.{0,20}6.{0,50}2x'],
'BMO2001DecR1Q5':[r'f\(n\+f\(m\)\)=f\(n\)\+m\+1'],
'BMO2001JanR1Q1':[r'10\^n-n.{0,80}170',r'170.{0,80}10\^n-n'],
'BMO2001JanR1Q4':[r'nearestinteger.{0,150}2001.{0,40}consecutive',r'2000.{0,100}2001consecutive',r'2001consecutive.{0,100}integer'],
'BMO2000R1Q2':[r'121\^n-25\^n\+1900\^n',r'1900\^n-\(-4\)\^n'],
'BMO2000R1Q4':[r'a_?\{?0\}?=1.{0,100}(-1)\^n.{0,50}a_?\{?n-1\}?.{0,100}2000',r'2000.{0,100}termofthesequence.{0,100}kn'],
'BMO1999R1Q3':[r'xy\^2-y\^2-x\+y',r'x\*y\^2-y\^2-x\+y'],
'BMO1999R1Q1':[r'oldestchild.{0,100}squares.{0,100}ages',r'youngest.{0,100}other.{0,100}twochildren'],
'CSMC2021B3':[r'payneful',r'f\(x\+y\)=f\(x\)g\(y\)\+g\(x\)f\(y\).{0,150}2021'],
'CSMC2020A5':[r'3\\sinx\+4\\cosy=5.{0,90}4\\siny\+3\\cosx=2',r'3\*?real.sinx\+4\*?real.cosy=5'],
'CSMC2020A6':[r'f\(1-x\)=1-f\(x\).{0,180}6/7',r'f\(.{0,15}6.{0,10}7.{0,50}1-x'],
'CSMC2019B2c':[r'geometricsequence.{0,200}arithmeticsequence.{0,100}\\frac\{b\}\{a\}'],
}
def norm(t):return re.sub(r'\s+','',t.lower().replace('−','-').replace('\\left','').replace('\\right','').replace('\\cdot','*').replace('\\times','*').replace('\\displaystyle',''))
def scan(label,items):
 print(label,flush=True);counts={k:0 for k in P}
 for ident,t in items:
  q=norm(t)
  for k,ps in P.items():
   if any(re.search(p,q,re.S) for p in ps):
    counts[k]+=1
    if counts[k]<=12:print(k,ident,flush=True)
 print(counts,flush=True)
a=json.load(open(screen/'lean_workbook.json'));scan('Workbook+Plus 140214',((i,e['natural_language_statement']+' '+e['formal_statement']) for i,e in enumerate(a)))
for root in [screen/'miniF2F',screen/'ProofNet',screen/'compfiles',previous,mathlib/'Mathlib']:
 def items():
  for f in root.rglob('*.lean'):
   if '.lake' in f.parts:continue
   t=f.read_text(errors='ignore')
   for m in re.finditer(r'\b(?:theorem|lemma|example)\b[^\n]*(?:\n(?!\s*(?:theorem|lemma|example|def|private)\b)[^\n]*){0,7}',t): yield str(f.relative_to(root)),m.group()
 scan(root.name,items())
