import json,re,pathlib
import sys
base=pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.').resolve()
screen=base/'lean60_batch02_geometry_screen'
P={
'HemiimplicativeSemilattice':r'hemi[-_ ]?implicative|hemi[_ -]?implicative[_ -]?semilattice|hemiimplicativesemilattice',
'SubresiduatedLattice':r'sub[-_ ]?residuated|subresiduat|sr[-_ ]lattice|bounded sublattice.{0,80}residu',
'WeaklyNilCleanRing':r'weakly[-_ ]?nil[-_ ]?clean|weak[-_ ]?nil[-_ ]?clean|weaklynilclean|nilpotent.{0,150}idempotent.{0,150}(?:sum or difference|sum or a difference|either.*difference)|(?:sum or difference|sum or a difference).{0,100}nilpotent.{0,100}idempotent',
'StarReversibleRing':r'(?:star|\*|∗)[-_ ]?reversible|reversible.{0,30}involution|starreversible|isstarreversible|star[_ ]?reversib',
}
R={k:re.compile(v,re.I|re.S) for k,v in P.items()}
def scan(label,items):
    print(label);count=dict.fromkeys(P,0)
    for ident,t in items:
      for k,r in R.items():
       if (h:=r.search(t)):
        count[k]+=1; print(k,ident,repr(t[max(0,h.start()-100):h.end()+100]))
    print(count)
a=json.load(open(screen/'lean_workbook.json'));scan('Workbook+Plus '+str(len(a)),((i,(e['natural_language_statement'] or '')+' '+(e['formal_statement'] or '')) for i,e in enumerate(a)))
for root in (screen/'minif2f',screen/'proofnet',screen/'compfiles',base/'lean-math-proofs-batch12',base/'lean20_env/mathlib4/Mathlib'):
    scan(root.name,((str(f.relative_to(root)),f.read_text(errors='ignore')) for f in root.rglob('*.lean') if '.lake' not in f.parts))
