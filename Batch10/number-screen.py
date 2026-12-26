import argparse,re,json,pathlib
parser=argparse.ArgumentParser(description='Re-run Batch10 number/algebra prior-art screen on pinned public corpora and 502-module baseline')
parser.add_argument('corpora',type=pathlib.Path);parser.add_argument('baseline',type=pathlib.Path);parser.add_argument('mathlib',type=pathlib.Path)
args=parser.parse_args();screen=args.corpora
P={
'BMO1994R1Q1':[r'625.{0,100}three.{0,30}digits',r'625.{0,100}f\(n\).{0,100}(?:product|ratio)',r'625.{0,50}f\(625\)'],
'BMO1993R1Q1':[r'lastthree.{0,100}firstthree.{0,100}square',r'183184|328329|528529|715716'],
'CSMC2017B3b':[r'g\(g\(n\)\+m\)=n\+g\(m\)'],
'CSMC2020B1d':[r'y=dx\+4.{0,80}y=2dx\+2',r'y=d\*?x\+4.{0,80}y=2\*?d\*?x\+2'],
'BMO1998R1Q2':[r'a_?\{?1\}?=19.{0,30}a_?\{?2\}?=98',r'1998.{0,60}dividedby8.{0,60}remainder'],
'BMO1997R1Q1':[r'r\(n\)=4\*?n\+3',r'3275.{0,60}5723',r'revers.{0,100}4n\+3'],
'BMO1997R1Q2':[r'1997.{0,100}\\frac\{n\+1\}\{n-1\}',r'\\frac\{n\+1\}\{n-1\}.{0,150}1997',r'a_?\{?1997\}?.{0,100}a_?\{?1\}?=1'],
'BMO1997R1Q3':[r'pippin',r'1997.{0,80}coin',r'coin.{0,100}1997'],
'BMO1996R1Q1':[r'3600.{0,20}2500.{0,120}square',r'four-digit.{0,100}equal.{0,30}digits.{0,70}two'],
'BMO1996R1Q2':[r'f\(1\)=1996',r'1996.{0,100}n\^2f\(n\)'],
'BMO1996R1Q4':[r'q\(n\).{0,80}sqrt.{0,80}q\(n\+1\)',r'floor.{0,80}sqrt.{0,100}q\(n\+1\)'],
'BMO1995R1Q1':[r'three4.{0,100}four4',r'4444.{0,60}perfectsquare',r'perfectsquare.{0,80}4444'],
'BMO1995R1Q3':[r'x\^2y-y\^2x.{0,100}maximum',r'x\^2y\+y\^2z\+z\^2x-x\^2z-y\^2x-z\^2y'],
'CSMC2018B2c':[r'\\frac\{1\}\{y\}-\\frac\{1\}\{z\}=\\frac\{1\}\{12\}',r'1/y-1/z=1/12'],
'CSMC2018B2d':[r'\\frac\{1\}\{r\}-\\frac\{1\}\{s\}=\\frac\{1\}\{p\^2\}',r'1/r-1/s=1/p\^2'],
'CSMC2016B3b':[r'2a_?n-1.{0,60}sqrt.{0,80}sqrt.{0,60}2a_?n',r'a_n-1.{0,100}sqrt3.{0,100}sqrt2'],
'CSMC2018A6':[r'\(4\+.{0,20}tan.{0,40}5\+.{0,20}tan.{0,40}320',r'cos.{0,20}sin.{0,100}sqrt320'],
'CSMC2018A3':[r'10\^\{?2n\}?-1.{0,50}3\(10\^n\+1\)'],
'CSMC2018B3':[r'f\(2097\)',r'3\^\{?2096\}?-2\^\{?2096\}?'],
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
for root in [screen/'minif2f',screen/'proofnet',screen/'compfiles',args.baseline,args.mathlib/'Mathlib']:
 def items():
  for f in root.rglob('*.lean'):
   if '.lake' in f.parts:continue
   t=f.read_text(errors='ignore')
   for m in re.finditer(r'\b(?:theorem|lemma|example)\b[^\n]*(?:\n(?!\s*(?:theorem|lemma|example|def|private)\b)[^\n]*){0,7}',t):yield str(f.relative_to(root)),m.group()
 scan(root.name,items())
