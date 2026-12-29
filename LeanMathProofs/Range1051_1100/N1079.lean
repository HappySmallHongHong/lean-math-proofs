import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! A.H. Murphy, A New Vector Partition of the Probability Score (1973),
DOI10.1175/1520-0450(1973)012<0595:ANVPOT>2.0.CO;2.
Two forecast groups with relative frequency t and 1−t and binary event. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1079
structure Groups where
  t : ℝ
  r : ℝ
  s : ℝ
  p : ℝ
  q : ℝ
  t0 : 0<t
  t1 : t<1
  rRange : 0≤r ∧ r≤1
  sRange : 0≤s ∧ s≤1
  pRange : 0≤p ∧ p≤1
  qRange : 0≤q ∧ q≤1
def score (p r : ℝ) := r*(1-p)^2+(1-r)*p^2
def mean (G : Groups) := G.t*G.r+(1-G.t)*G.s
def brier (G : Groups) := G.t*score G.p G.r+(1-G.t)*score G.q G.s
def reliability (G : Groups) := G.t*(G.p-G.r)^2+(1-G.t)*(G.q-G.s)^2
def resolution (G : Groups) := G.t*(G.r-mean G)^2+(1-G.t)*(G.s-mean G)^2
def uncertainty (G : Groups) := mean G*(1-mean G)
theorem partition (G : Groups) :
    brier G = reliability G-resolution G+uncertainty G := by
  unfold brier reliability resolution uncertainty mean score
  ring
theorem exactResolution (G : Groups) :
    resolution G=G.t*(1-G.t)*(G.r-G.s)^2 := by
  unfold resolution mean; ring
def modelGroups : Groups := ⟨1/2,1/4,3/4,1/4,3/4,by norm_num,by norm_num,
  by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem model : reliability modelGroups=0 ∧ resolution modelGroups=1/16 ∧ brier modelGroups=3/16 := by
  norm_num [reliability,resolution,mean,brier,score,modelGroups]
#print axioms partition
#print axioms exactResolution
#print axioms modelGroups
#print axioms model
end LeanMathProofs.Range1051_1100.N1079
