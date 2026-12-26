import re,json,pathlib
import sys
base=pathlib.Path(sys.argv[1]).resolve();screen=base/'lean60_batch02_geometry_screen'
P={
'Euclid2008Q6a':[r'f\(x\)=f\(x-1\)\+f\(x\+1\)',r'f\(2008\)',r'f\(1\)=1.{0,35}f\(2\)=3'],
'Euclid2008Q6b':[r'a-2.{0,70}c\+3.{0,70}geometric',r'geometric.{0,70}a-2.{0,70}c\+3',r'a\+b\+c=60.{0,80}geometric'],
'Euclid2008Q9b':[r'log.{0,30}x.{0,20}y-1.{0,100}log.{0,30}y-1.{0,20}z-1',r'x\+.*?log.{0,20}x.{0,20}=y-1',r'z\+.{0,20}log.{0,30}z-2.{0,20}=x\+2'],
'Euclid2009Q6a':[r'(?:sumofthedigits|digitsum).{0,60}24.{0,60}(?:100|999|probability)',r'100.{0,50}999.{0,80}(?:digits|sum).{0,20}24',r'three-digit.{0,80}digit.{0,30}24'],
'Euclid2010Q5b':[r'geometricsequence.{0,150}40.{0,60}76.{0,60}130',r'40.{0,60}76.{0,60}130.{0,100}geometric',r'firsttwoterms.{0,60}40.{0,60}76'],
'Euclid2012Q8b':[r'5x\+9.{0,60}x\^\{?2\}?\+6x\+9',r'5x\^\{?2\}?\+24x\+27',r'logb.{0,30}5\*x\+9.{0,80}24\*x\+27'],
'Euclid2012Q9a':[r'14boys.{0,80}10girls',r'567.{0,100}chairs',r'chairs.{0,100}567',r'14\*?r\+10\*?c\+3'],
'Euclid2013Q7b':[r'f\(x\)-g\(x\)=44',r'f\^\{?-1\}?.{0,80}44',r'linearfunctions.{0,100}44'],
'Euclid2013Q8a':[r'a\^\{?3\}?\+2a\*?b=2013',r'a\^3\+2\*a\*b=2013'],
'Euclid2012Q6b':[r'3\^\{?x\+2\}?.{0,60}2\^\{?x\+5\}?',r'3\^\(x\+2\).{0,90}2\^\(x\+5\)'],
'Euclid2014Q6b':[r'59049.{0,100}geometric',r'geometric.{0,180}59049',r'59,049.{0,100}geometric',r'geometric.{0,180}59,049'],
}
def norm(t):return re.sub(r'\s+','',t.lower().replace('−','-').replace('\\left','').replace('\\right','').replace('\\cdot','*').replace('\\times','*').replace('\\displaystyle',''))
def scan(label,items):
 print(label,flush=True);counts={k:0 for k in P}
 for ident,t in items:
  q=norm(t)
  for k,ps in P.items():
   if any(re.search(p,q,re.S) for p in ps):
    counts[k]+=1
    if counts[k]<=100:print(k,ident,flush=True)
 print(counts,flush=True)
a=json.load(open(screen/'lean_workbook.json'));scan('Workbook+Plus 140214',((i,e['natural_language_statement']+' '+e['formal_statement']) for i,e in enumerate(a)))
for root in [screen/'minif2f',screen/'proofnet',screen/'compfiles',base/'lean-math-proofs-batch14/LeanMathProofs',base/'lean-math-proofs-batch14/.lake/packages/mathlib/Mathlib']:
 def items():
  for f in root.rglob('*.lean'):
   if '.lake' in f.relative_to(root).parts:continue
   t=f.read_text(errors='ignore')
   for m in re.finditer(r'\b(?:theorem|lemma|example)\b[^\n]*(?:\n(?!\s*(?:theorem|lemma|example|def|private)\b)[^\n]*){0,7}',t):yield str(f.relative_to(root)),m.group()
 scan(root.name,items())
