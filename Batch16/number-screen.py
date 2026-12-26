import re,json,pathlib
import sys
b=pathlib.Path(sys.argv[1]).resolve(); c=b/'lean60_batch02_geometry_screen'
pats={
'COMC2014B2':(r'n\^2\+6\*?n\+24|n\*n\+6\*?n\+24|comc2014b2',('24','comc2014b2')),
'COMC2014B4':(r'503.{0,30}2014|2014.{0,30}503|comc2014b4',('503','comc2014b4')),
'COMC2014C4ab':(r'(?:a-7).{0,30}(?:4-2\*?a)|sumofsquares.{0,150}x\^2\+4\*?x\+a|comc2014c4',('a-7','squares','comc2014c4')),
'COMC2015C3':(r'm\^2\+n\^2\+1.{0,150}m-n\+1|m-n\+1.{0,120}m\+n\+1.{0,120}m\^2\+n\^2\+1|comc2015c3',('m-n','comc2015c3')),
'COMC2016B1':(r'x\^3-10\*?x\^2.{0,30}-30|positiveintegerroots.{0,100}30|comc2016b1',('30','comc2016b1')),
'COMC2016B4':(r'lucky.{0,250}1000|1000.{0,250}lucky|ternary.{0,80}126|comc2016b4',('1000','126','comc2016b4')),
'COMC2016C1':(r'arithmeticsequence.{0,200}d_?1.{0,150}d_?2|d_?2=2\*?d_?1.{0,150}arithmetic|comc2016c1',('arithmetic','comc2016c1')),
'COMC2019C1':(r'f\(2019\).{0,200}(?:f\(n/10\)|f\(n-1\)|max)|2019.{0,120}(?:digit.{0,20}sum|sum.{0,20}digit).{0,120}28|comc2019c1',('2019','comc2019c1')),
'COMC2020B1':(r'(?:six|6)distinctpositiveintegers.{0,200}average.{0,100}22|average.{0,100}smallest.{0,100}largest.{0,100}22|comc2020b1',('22','comc2020b1')),
'COMC2021C3':(r'112233.{0,200}1001|1001.{0,200}112233|202122.{0,100}313233|999999.{0,150}1001|comc2021c3',('112233','202122','999999','comc2021c3')),
'COMC2021C2':(r'7.{0,5}7grid.{0,200}2.{0,5}2.{0,120}sum.{0,30}0|comc2021c2',('7grid','comc2021c2')),
'COMC2014C1':(r'geometricsequence.{0,120}t_?1.{0,20}32.{0,50}t_?5.{0,10}2|comc2014c1',('32','comc2014c1'))
}
pats={k:(re.compile(v,re.I),f) for k,(v,f) in pats.items()}
def hits(s):
 s=re.sub(r'\s+|[{}\\]','',s.lower())
 return [k for k,(p,f) in pats.items() if any(x in s for x in f) and p.search(s)]
data=json.load(open(c/'lean_workbook.json')); print('Canonical',len(data),flush=True)
for i,x in enumerate(data):
 s=json.dumps(x,ensure_ascii=False)
 h=hits(s)
 if h: print(i,','.join(h),flush=True)
for d in [c/'minif2f',c/'proofnet',c/'compfiles',b/'lean-math-proofs-batch16'/'LeanMathProofs',b/'lean-math-proofs-batch16'/'.lake/packages/mathlib/Mathlib']:
 print('SCAN',d,flush=True); z=0
 for p in d.rglob('*.lean'):
  h=hits(p.read_text(errors='ignore'))
  if h: z+=len(h); print(p.relative_to(d),','.join(h),flush=True)
 print('HITS',z,flush=True)
