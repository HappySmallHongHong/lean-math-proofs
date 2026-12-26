import re,json,pathlib,sys
screen, mathlib, previous = map(pathlib.Path, sys.argv[1:4])
# Usage: python number-screen.py CORPUS_DIR MATHLIB_ROOT HISTORICAL_REPO
P={
'Euclid2025Q7b':[r'x\^2-8\*?x\*?y\+16\*?y\^2.{0,160}log',r'euclid2025q7b',r'2025euclid.{0,130}log'],
'BMO2009R1Q1':[r'4018.{0,130}(?:yz|y\*z)',r'(?:yz|y\*z).{0,130}4018'],
'BMO2009R1Q6':[r'x\^2\+y.{0,90}x\+y\^2.{0,130}(?:distinct|unique|injective)',r'treasure.{0,150}x\^2\+y'],
'BMO2008R1Q2':[r'\(x\+1\)\*?y\*?z=12.{0,100}\(y\+1\)\*?z\*?x=4'],
'BMO2007R1Q2':[r'x\+y-z=12.{0,100}x\^2\+y\^2-z\^2=12'],
'BMO2004R1Q1':[r'paul.{0,50}jenny.{0,250}(?:pound|times)',r'p\+3=n\*?\(j-3\)'],
'BMO2003R1Q1':[r'ab\+c\+d=3.{0,100}bc\+d\+a=5'],
'BMO2002R1Q1':[r'295232799',r'96041408476186096435'],
'BMO2006R1Q1':[r'3\^\{?32\}?-2\^\{?32\}?.{0,100}(?:prime|factor)',r'(?:prime|factor).{0,100}3\^\{?32\}?-2\^\{?32\}?'],
'BMO2005R1Q1':[r'720.{0,100}n\^2\+16',r'n\^2\+16.{0,100}720'],
'BMO2007R2Q2':[r'\\frac\{m\+1\}\{n\}\+\\frac\{n\+1\}\{m\}.{0,130}(?:infinit|positiveinteger)',r'\(m\+1\)/n\+\(n\+1\)/m.{0,130}(?:infinit|positiveinteger)'],
'BMO2008R2Q4':[r'x\^2\+y\^3.{0,40}x\^3\+y\^2',r'x\^3\+y\^2.{0,40}x\^2\+y\^3'],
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
   for m in re.finditer(r'\b(?:theorem|lemma|example)\b[^\n]*(?:\n(?!\s*(?:theorem|lemma|example|def|private)\b)[^\n]*){0,7}',t):
    yield str(f.relative_to(root)),m.group()
 scan(root.name,items())
