import Mathlib
namespace LeanMathProofs.Range1651_1700.N1686
noncomputable section
structure RatioChain where
  p : ℝ
  q : ℝ
  hp : 0 < p
  hq : 0 < q
def exampleChain : RatioChain := ⟨2,3,by norm_num,by norm_num⟩
def denominator (r : RatioChain) := r.p*r.q+r.q+1
def w1 (r : RatioChain) := r.p*r.q/denominator r
def w2 (r : RatioChain) := r.q/denominator r
def w3 (r : RatioChain) := 1/denominator r
theorem positive_denominator (r : RatioChain) : 0 < denominator r := by
  unfold denominator
  have hp := r.hp
  have hq := r.hq
  positivity
theorem normalized_chain (r : RatioChain) :
    w1 r + w2 r + w3 r = 1 ∧ w1 r / w2 r = r.p ∧ w2 r / w3 r = r.q ∧ w1 r / w3 r = r.p*r.q := by
  have h := ne_of_gt (positive_denominator r)
  have hq := ne_of_gt r.hq
  unfold w1 w2 w3
  refine ⟨?_,?_,?_,?_⟩
  · rw [←add_div,←add_div]
    exact div_self h
  all_goals field_simp [h,hq]
theorem unique (r : RatioChain) (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hab : a/b=r.p) (hbc : b/c=r.q) (hn : a+b+c=1) :
    a=w1 r ∧ b=w2 r ∧ c=w3 r := by
  have h1 := (div_eq_iff (ne_of_gt hb)).mp hab
  have h2 := (div_eq_iff (ne_of_gt hc)).mp hbc
  have h3 : c*denominator r=1 := by
    unfold denominator
    calc
      c*(r.p*r.q+r.q+1) = r.p*(r.q*c)+r.q*c+c := by ring
      _ = 1 := by rw [←h2,←h1,hn]
  have h4 := (eq_div_iff (ne_of_gt (positive_denominator r))).mpr h3
  unfold w1 w2 w3
  refine ⟨?_,?_,h4⟩
  · rw [h1,h2,h4]; ring
  · rw [h2,h4]; ring
#print axioms positive_denominator
#print axioms normalized_chain
#print axioms unique
end
end LeanMathProofs.Range1651_1700.N1686
