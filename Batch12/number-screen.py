import re,json,pathlib
import sys
base=pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.').resolve();screen=base/'lean60_batch02_geometry_screen'
P={
'CSMC2019A5':[r'605.{0,100}(?:triangle|hypotenuse)',r'(?:triangle|hypotenuse).{0,100}605',r'605\^2.{0,100}528'],
'CSMC2020A4':[r'pi.{0,30}100.{0,120}floor',r'floor.{0,50}pi.{0,60}100',r'lfloor.{0,10}pi.{0,70}100',r'⌊.{0,10}π.{0,60}100'],
'CSMC2020B3b':[r'p\^\{?2\}?-3.{0,5}q.{0,100}p\^\{?2\}?-4.{0,5}q',r'x\^\{?3\}?-px\^\{?2\}?\+qx.{0,150}3x\^\{?2\}?-2px\+q'],
'CSMC2021A5':[r'392.{0,100}(?:log|logb)',r'(?:log|logb).{0,100}392'],
'CSMC2021B2a':[r'leistra',r'216.{0,100}(?:10.{0,20}50|evenpositiveinteger)',r'216.{0,70}18.{0,30}12.{0,30}8.{0,30}6'],
'CSMC2022A3':[r'lcm.{0,50}273',r'273.{0,40}lcm',r'leastcommonmultiple.{0,50}273'],
'CSMC2022B2c':[r'sqrt\{?c\+\\?sqrt\{?c',r'√.{0,10}c\+√.{0,10}c',r'c\+real.sqrtc'],
'CSMC2023B3b':[r'sin.{0,20}n_?\{?i\}?.{0,60}sin.{0,20}n_?\{?j\}?.{0,30}2',r'sin.{0,30}ni.{0,60}sin.{0,30}nj.{0,40}2'],
'CSMC2024A4':[r'quadruples.{0,100}abc.{0,30}d.{0,50}8',r'quadruples.{0,100}d.{0,10}8.{0,50}product',r'abc=d.{0,40}8'],
'CSMC2024B1cd':[r'2\^\{?2m\+r\}?.{0,20}5\^\{?3m-r\}?',r'2\^\{?p\+q\}?.{0,20}5\^\{?p-q\}?.{0,20}80'],
'CSMC2024A6':[r'gleeson',r'2024.{0,100}(?:increasing|distinctpositiveintegers).{0,100}list']
}

def norm(t):return re.sub(r'\s+','',t.lower().replace('−','-').replace('\\left','').replace('\\right','').replace('\\cdot','*').replace('\\times','*').replace('\\displaystyle',''))
def scan(label,items):
 print(label,flush=True);counts={k:0 for k in P}
 for ident,t in items:
  q=norm(t)
  for k,ps in P.items():
   if any(re.search(p,q,re.S) for p in ps):
    counts[k]+=1
    if counts[k]<=1000:print(k,ident,repr(t[:1000]),flush=True)
 print(counts,flush=True)
a=json.load(open(screen/'lean_workbook.json'));scan('Workbook+Plus 140214',((i,e['natural_language_statement']+' '+e['formal_statement']) for i,e in enumerate(a)))
for root in [screen/'minif2f',screen/'proofnet',screen/'compfiles',base/'lean-math-proofs-batch12',base/'lean20_env/mathlib4/Mathlib']:
 def items():
  for f in root.rglob('*.lean'):
   if '.lake' in f.parts:continue
   t=f.read_text(errors='ignore')
   for m in re.finditer(r'\b(?:theorem|lemma|example)\b[^\n]*(?:\n(?!\s*(?:theorem|lemma|example|def|private)\b)[^\n]*){0,7}',t):yield str(f.relative_to(root)),m.group()
 scan(root.name,items())
