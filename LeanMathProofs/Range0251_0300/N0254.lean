import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Marghidanu (2025), Prop.12 Eq.(14), explicit domain membership supplied.
https://www.ssmrmh.ro/wp-content/uploads/2025/08/INEQUALITIES-WITH-NESBITT-LACUNARY-SUMS.pdf -/
namespace LeanMathProofs.Range0251_0300.N0254
open scoped BigOperators
private theorem tangent (a s d : ℝ) (hs : 0<s) (hd : 0<d) (he : d=s-a) :
    9*a/(4*s)-1/4 ≤ a/d := by
  have hi : a/d-(9*a/(4*s)-1/4) = (3*a-s)^2/(4*s*d) := by
    field_simp [ne_of_gt hs,ne_of_gt hd]
    rw [he]
    ring
  have hn : 0≤(3*a-s)^2/(4*s*d) := by positivity
  linarith
theorem solution (f : ℝ → ℝ) (I : Set ℝ) (hf : ConvexOn ℝ I f) (hm : MonotoneOn f I)
    (h1 : (1:ℝ)∈I) (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : a/(b+c)+b/(c+a)∈I) (hB : b/(c+a)+c/(a+b)∈I) (hC : c/(a+b)+a/(b+c)∈I) :
    3*f 1 ≤ f (a/(b+c)+b/(c+a))+f (b/(c+a)+c/(a+b))+f (c/(a+b)+a/(b+c)) := by
  let A := a/(b+c)+b/(c+a)
  let B := b/(c+a)+c/(a+b)
  let C := c/(a+b)+a/(b+c)
  let w : Fin 3 → ℝ := fun _ => 1/3
  let p : Fin 3 → ℝ := ![A,B,C]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    norm_num [w]
  have hsum : ∑ i : Fin 3,w i=1 := by norm_num [Fin.sum_univ_three,w]
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ I := by
    intro i _
    fin_cases i <;> assumption
  have hj := hf.map_sum_le hw hsum hp
  have hmem := hf.1.sum_mem hw hsum hp
  simp [Fin.sum_univ_three,w,p,smul_eq_mul] at hj hmem
  have hs : 0<a+b+c := by positivity
  have t1 := tangent a (a+b+c) (b+c) hs (by positivity) (by ring)
  have t2 := tangent b (a+b+c) (c+a) hs (by positivity) (by ring)
  have t3 := tangent c (a+b+c) (a+b) hs (by positivity) (by ring)
  have hsum' : (9*a/(4*(a+b+c))-1/4)+(9*b/(4*(a+b+c))-1/4)+(9*c/(4*(a+b+c))-1/4)=3/2 := by
    field_simp [ne_of_gt hs]
    ring
  have hn : 1≤1/3*A+1/3*B+1/3*C := by unfold A B C; linarith
  simp only [one_div] at hn
  have hm' := hm h1 hmem hn
  change 3*f 1 ≤ f A+f B+f C
  linarith
theorem equality_at_equal (f : ℝ → ℝ) (a : ℝ) (ha : 0<a) :
    3*f 1=f (a/(a+a)+a/(a+a))+f (a/(a+a)+a/(a+a))+f (a/(a+a)+a/(a+a)) := by
  have h : a/(a+a)+a/(a+a)=1 := by
    field_simp [ne_of_gt (show 0<a+a by positivity)]
  rw [h]
  ring
#print axioms equality_at_equal
#print axioms solution
end LeanMathProofs.Range0251_0300.N0254
