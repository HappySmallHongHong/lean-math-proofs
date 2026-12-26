import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1]).resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch14'; M=B/'.lake/packages/mathlib/Mathlib'
rules={
 'BruckNet':r'bruck[ _-]*net|parallel[ _-]*class.*net|net.*parallel[ _-]*class|1601\.07231',
 'PartialSherkPlane':r'sherk|partial[ _-]*sherk|perpendicular.*injection|1601\.07231',
 'DebroeyThasSemipartialGeometry':r'semi[ _-]*partial[ _-]*geometr|debroy|debroey|semigeometric|NQ\^?-\(3,2\)|rank[ _-]*2[ _-]*geometr',
 'PrenowitzJoinHypergroup':r'prenowitz|jantosciak|join[ _-]*(hypergroup|space)|transposition[ _-]*(axiom|hypergroup)|leoreanu',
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
    if counts[k]<=12: print('HIT',label,k,ident,h.group(0), txt[:700].replace('\n',' '),flush=True)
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
check('742 baseline',files(B/'LeanMathProofs','*.lean'))
