import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1]).resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch15'; M=B/'.lake/packages/mathlib/Mathlib'
rules={
'HartmannSchumacherOrthogonalDoubleCover':r'orthogonal[ _-]*double[ _-]*(cover|covering)|Hartmann.{0,40}Schumacher|S0166-218X\(03\)00274',
'NeumaierRectagraph':r'rectagraph|0[ ,_-]+2[ )_-]*(graph|common neighbor)|Neumaier.{0,40}Suzuki',
'BlockingSemioval':r'semi[ _-]*oval|blocking.{0,60}semi[ _-]*oval|vertexless[ _-]*triangle|2507\.05037',
'GammaIncidenceSpace':r'gamma[ _-]*(incidence[ _-]*)?space|Γ[ _-]*space|none[ _-]*one[ _-]*or?[ _-]*all|Cooperstein.{0,70}Grassmann|singular[ _-]*subspace.{0,80}clique',
}
patterns={k:re.compile(v,re.I) for k,v in rules.items()}
def check(label,rows):
 counts={k:0 for k in patterns};n=0
 for ident,txt in rows:
  n+=1
  for k,r in patterns.items():
   h=r.search(txt)
   if h:
    counts[k]+=1
    if counts[k]<=100: print('HIT',label,k,ident,h.group(0), txt[max(0,h.start()-100):h.end()+200].replace('\n',' '),flush=True)
 print(label,'records',n,'counts',counts,flush=True)
def files(path,glob):
 return ((str(p.relative_to(path)),p.read_text(errors='replace')) for p in path.rglob(glob) if '.git' not in p.parts)
w=json.load(open(C/'lean_workbook.json'))
check('WorkbookPlus',((str(i),str(row.get('natural_language_statement',''))+'\n'+str(row.get('formal_statement',''))) for i,row in enumerate(w)))
check('miniF2F',files(C/'minif2f','*.lean'))
check('ProofNet source',files(C/'proofnet','*.lean'))
check('ProofNet datasets',((f+':'+str(i),line) for f,t in files(C/'proofnet','*.jsonl') for i,line in enumerate(t.splitlines())))
check('Compfiles',files(C/'compfiles','*.lean'))
check('Mathlib',files(M,'*.lean'))
check('baseline',files(B/'LeanMathProofs','*.lean'))
