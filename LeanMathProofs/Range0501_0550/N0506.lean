import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
/- Alzer and Volkmer, The Ramanujan Journal (2026), DOI 10.1007/s11139-026-01365-x,
   Corollary 1 Eq.(1.3). -/
namespace LeanMathProofs.Range0501_0550.N0506
set_option maxHeartbeats 1000000
open Real
noncomputable def term (x : ℝ) (n : ℕ) := x^(n+1)/(1-x^(n+1))
noncomputable def L (x : ℝ) := ∑' n:ℕ,term x n
private theorem summable_term {x : ℝ} (hx : 0≤x) (hx1 : x<1) : Summable (term x) := by
  have hsum : Summable (fun n : ℕ=>x^n*(x/(1-x))) :=
    (summable_geometric_of_lt_one hx hx1).mul_right _
  refine Summable.of_nonneg_of_le (g := term x) (f := fun n : ℕ=>x^n*(x/(1-x))) ?_ ?_ hsum
  · intro n; unfold term; exact div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hx hx1.le))
  · intro n
    have hp : x^(n+1)≤x := by
      rw [pow_succ]
      have H := pow_le_one₀ hx hx1.le (n := n)
      nlinarith
    have hd : 0<1-x^(n+1) := by linarith
    unfold term
    change x^(n+1)/(1-x^(n+1))≤x^n*(x/(1-x))
    rw [show x^n*(x/(1-x))=x^(n+1)/(1-x) by rw [pow_succ]; ring]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hx1) (by linarith)
private theorem union_pow {a b : ℝ} (ha : 0≤a) (ha1 : a≤1) (hb : 0≤b) (hb1 : b≤1) :
    ∀ n : ℕ, a^n+b^n-(a*b)^n≤(a+b-a*b)^n := by
  have hz : 0≤a+b-a*b := by nlinarith
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
      have haZ : a≤a+b-a*b := by nlinarith
      have hbZ : b≤a+b-a*b := by nlinarith
      have haP := pow_le_pow_left₀ ha haZ n
      have hbP := pow_le_pow_left₀ hb hbZ n
      have hA : 0≤a^n-(a*b)^n := sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg ha hb) (by nlinarith) n)
      have hB : 0≤b^n-(a*b)^n := sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg ha hb) (by nlinarith) n)
      have H := mul_le_mul_of_nonneg_right ih hz
      have H2 := mul_nonneg (sub_nonneg.mpr hbZ) hB
      have H3 := mul_nonneg (sub_nonneg.mpr haZ) hA
      -- union identity: extra = a(1-b)(b^n-(ab)^n) + b(1-a)(a^n-(ab)^n)
      rw [pow_succ,pow_succ,pow_succ,pow_succ]
      nlinarith
private theorem term_le {a b : ℝ} (ha : 0<a) (ha1 : a<1) (hb : 0<b) (hb1 : b<1) (n : ℕ) :
    term a n+term b n<term (a+b-a*b) n := by
  let A := a^(n+1)
  let B := b^(n+1)
  let Z := (a+b-a*b)^(n+1)
  have haZ : 0<a+b-a*b := by nlinarith
  have haZ1 : a+b-a*b<1 := by nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)]
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hA1 : A<1 := pow_lt_one₀ ha.le ha1 (by omega)
  have hB1 : B<1 := pow_lt_one₀ hb.le hb1 (by omega)
  have hZ1 : Z<1 := pow_lt_one₀ haZ.le haZ1 (by omega)
  have hU := union_pow ha.le ha1.le hb.le hb1.le (n+1)
  rw [mul_pow] at hU
  change A+B-A*B≤Z at hU
  have hAB : 0<(1-A)*(1-B) := mul_pos (sub_pos.mpr hA1) (sub_pos.mpr hB1)
  have hh : A/(1-A)+B/(1-B)<(A+B-A*B)/(1-(A+B-A*B)) := by
    have hd : 1-(A+B-A*B)=(1-A)*(1-B) := by ring
    rw [hd]
    have he : (A+B-A*B)/((1-A)*(1-B))-(A/(1-A)+B/(1-B))=A*B/((1-A)*(1-B)) := by
      field_simp [(sub_pos.mpr hA1).ne',(sub_pos.mpr hB1).ne']
      ring
    have hp : 0<A*B/((1-A)*(1-B)) := by positivity
    linarith
  have hmono : (A+B-A*B)/(1-(A+B-A*B))≤Z/(1-Z) := by
    apply (div_le_div_iff₀ (by linarith) (sub_pos.mpr hZ1)).mpr
    nlinarith
  exact hh.trans_le hmono
theorem solution {x y : ℝ} (hx : x∈Set.Ioo 0 1) (hy : y∈Set.Ioo 0 1) :
    L (1-x)+L (1-y)<L (1-x*y) := by
  let a := 1-x
  let b := 1-y
  have ha : 0<a := sub_pos.mpr hx.2
  have hb : 0<b := sub_pos.mpr hy.2
  have ha1 : a<1 := by dsimp [a]; linarith [hx.1]
  have hb1 : b<1 := by dsimp [b]; linarith [hy.1]
  have hz : 0<a+b-a*b := by nlinarith
  have hz1 : a+b-a*b<1 := by nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)]
  have sa := summable_term ha.le ha1
  have sb := summable_term hb.le hb1
  have sz := summable_term hz.le hz1
  have H := (sa.add sb).tsum_lt_tsum (i := 0) (fun n=>(term_le ha ha1 hb hb1 n).le) (term_le ha ha1 hb hb1 0) sz
  rw [Summable.tsum_add sa sb] at H
  have he : a+b-a*b=1-x*y := by dsimp [a,b]; ring
  rw [he] at H
  exact H
#print axioms solution
end LeanMathProofs.Range0501_0550.N0506
