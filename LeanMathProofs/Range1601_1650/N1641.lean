import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1641

def hq (n c k v : ℝ) := n*Real.log v+2*c*k*Real.log (Real.log n)
theorem penalty_increment (n c k d v : ℝ) :
    hq n c (k+d) v-hq n c k v=2*c*d*Real.log (Real.log n) := by
  unfold hq; ring
theorem positive_complexity_penalty (n c k d v : ℝ)
    (hn : Real.exp 1<n) (hc : 0<c) (hd : 0<d) :
    hq n c k v < hq n c (k+d) v := by
  have hn0 : 0<n := lt_trans (Real.exp_pos _) hn
  have hlog : 1<Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.strictMonoOn_log (Real.exp_pos _) hn0 hn
  have hl : 0<Real.log (Real.log n) := Real.log_pos hlog
  have h := penalty_increment n c k d v
  have hh : 0<2*c*d*Real.log (Real.log n) := by positivity
  linarith
theorem selection_threshold (n c k d v1 v2 : ℝ) (hv1 : 0<v1) (hv2 : 0<v2) :
    hq n c (k+d) v2 < hq n c k v1 ↔
      2*c*d*Real.log (Real.log n) < n*Real.log (v1/v2) := by
  unfold hq
  rw [Real.log_div (ne_of_gt hv1) (ne_of_gt hv2)]
  constructor <;> intro h <;> nlinarith only [h]
#print axioms penalty_increment
#print axioms positive_complexity_penalty
#print axioms selection_threshold
end LeanMathProofs.Range1601_1650.N1641
