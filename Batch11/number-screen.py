import argparse,re,json,pathlib
parser=argparse.ArgumentParser(description='Re-run Batch11 number/algebra prior-art screen on pinned public corpora and 562-module baseline')
parser.add_argument('corpora',type=pathlib.Path);parser.add_argument('baseline',type=pathlib.Path);parser.add_argument('mathlib',type=pathlib.Path)
args=parser.parse_args();screen=args.corpora
P={
'CSMC2017B3b':[r'g\(g\(n\)\+m\)=n\+g\(m\)'],
'CSMC2013A5':[r'consecutiv.{0,100}digit.{0,100}divisibleby3',r'2013.{0,100}3210',r'fourdigits.{0,100}consecutive.{0,100}divisibleby3'],
'CSMC2013A6':[r'max\(60,min',r'max60.{0,30}min.{0,60}min.{0,30}max60'],
'CSMC2013B1d':[r'locker.{0,150}2013',r'2013.{0,100}locker',r'locker.{0,120}538'],
'CSMC2014B3b':[r'x\^\{?2\}?-3.{0,25}(?:floor|lfloor|⌊)',r'x\^\{?2\}?-3.{0,20}\[x\]',r'x\^2-3.{0,30}int.floor'],
'CSMC2015B2d':[r'ax\+b.{0,30}bx\+c.{0,120}(?:h\(h\(x|f\(f\(x|involut)',r'h\(h\(x.{0,120}ax\+b.{0,30}bx\+c',r'\(a\*x\+b\)/\(b\*x\+c\)'],
'CSMC2015B3b':[r'b_?\{?n\}?.{0,30}a_?\{?n\+1\}?.{0,100}b_?\{?n\}?.{0,30}a_?\{?n\+1\}?',r'2015.{0,80}b_?\{?n\}?=1',r'1.{0,20}6.{0,20}21.{0,20}66.{0,20}201.{0,20}606'],
'CSMC2016B1':[r'palindrome.{0,100}110.{0,100}(?:11|average)',r'palindrome.{0,100}8998',r'palindrome.{0,100}90.{0,100}89'],
'CSMC2018A4':[r'10\^\{?2n\}?-1.{0,50}3.{0,5}\(10\^\{?n\}?\+1\)',r'digit.{0,100}567',r'567.{0,100}digit'],
'CSMC2013B3bc':[r'\(m,n\)-sequence',r'\(1,2\)-sequence',r'x_?\{?i\+m\}?.{0,50}x_?\{?i\+n\}?']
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
