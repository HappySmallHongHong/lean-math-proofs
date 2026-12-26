import json,re,pathlib
import sys
R=pathlib.Path(sys.argv[1]).resolve()
C=R/'lean60_batch02_geometry_screen'; B=R/'lean-math-proofs-batch16'; M=B/'.lake/packages/mathlib/Mathlib'
rules={
'BangJensenQuasiTransitiveDigraph':r'quasi[ _-]*transitive[ _-]*(di[ _-]*graph|directed|orientation)|Bang[ _-]*Jensen.{0,100}Huang|3190200205|quasitransitive.*digraph',
'BennettMendelsohnTripleSystem':r'mendelsohn|semi[ _-]*symmetric[ _-]*(quasi[ _-]*group|magma)|idempotent.{0,60}semi[ _-]*symmetric|CJM-1989-017-0',
'GnilkeDesignMosaic':r'mosaic[s]?[ _-]*(of[ _-]*)?(combinatorial[ _-]*)?design|design[ _-]*mosaic|gnilke|s10623-017-0328-6',
'AntiPaschSteinerTripleSystem':r'anti[ _-]*pasch|quadrilateral[ _-]*free.{0,30}steiner|pasch[ _-]*configuration|4[ _-]*sparse.{0,40}steiner',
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
    if counts[k]<=100: print('HIT',label,k,ident,flush=True)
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
