import re,json,pathlib
import sys
base=pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.').resolve();screen=base/'lean60_batch02_geometry_screen'
P={
'CSMC2011A4':[r'18800.{0,100}235|235.{0,100}18800',r'18[,.]?800.{0,100}235'],
'CSMC2011A6':[r'log.?a.{0,50}log.?b.{0,60}log.?x.{0,150}log.?y',r'magicsquare.{0,150}log',r'log.{0,150}magicsquare'],
'CSMC2011B3b':[r'mpsequence',r'1000.{0,100}half.{0,100}(?:products|triple)',r'p\^\{?2\}?-3p-2mp\+m\^\{?2\}?-3m\+2'],
'Euclid2000Q9ab':[r'fantasticpermutation',r'2000.{0,100}2001.{0,100}permutation',r'perm.{0,150}prefix.{0,100}divis'],
'Euclid2003Q5b':[r'tensdigit.{0,100}unitsdigit.{0,100}prime',r'prime.{0,100}tensdigit.{0,100}unitsdigit',r'a\^\{?2\}?\+10b.{0,30}b\^\{?2\}?\+10a'],
'Euclid2003Q10b':[r'savageinteger',r'savage.{0,100}partition',r'oddnumbers.{0,70}evennumbers.{0,100}multiplesof3'],
'Euclid2004Q6a':[r'134.{0,100}(?:loonie|pennies|quarters|nickels)',r'loonie.{0,120}(?:helicopter|134|1\.34)',r'1\.34.{0,60}coins'],
'Euclid2006Q7a':[r'2,5,10,50,500',r'15thterm.{0,60}zero',r'endswith.{0,50}zero.{0,100}2,5'],
'Euclid2007Q9ab':[r'2\(e-c\)=bd',r'x\^\{?2\}?\+bx\+c.{0,80}-x\^\{?2\}?\+dx\+e',r'b\+d.{0,50}c\+e.{0,50}parabol'],
'CSMC2025A4':[r'(?:perfectsquares|squares).{0,70}x-y=35',r'x-y=35.{0,80}(?:x\+y|squares)',r'x\^\{?2\}?-y\^\{?2\}?=35'],
'Euclid2000Q6a':[r'x.{0,10}(?:lfloor|⌊|floor).{0,10}x.{0,10}=17'],
'Euclid2003Q6b':[r'log.{0,40}x\^\{?3\}?.{0,50}y\^\{?2\}?.{0,40}=11'],
'CSMC2011B2b':[r'mediant.{0,100}(?:average|arithmeticmean)',r'(?:average|arithmeticmean).{0,100}mediant']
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
for root in [screen/'minif2f',screen/'proofnet',screen/'compfiles',base/'lean-math-proofs-batch13',base/'lean20_env/mathlib4/Mathlib']:
 def items():
  for f in root.rglob('*.lean'):
   if '.lake' in f.parts:continue
   t=f.read_text(errors='ignore')
   for m in re.finditer(r'\b(?:theorem|lemma|example)\b[^\n]*(?:\n(?!\s*(?:theorem|lemma|example|def|private)\b)[^\n]*){0,7}',t):yield str(f.relative_to(root)),m.group()
 scan(root.name,items())
