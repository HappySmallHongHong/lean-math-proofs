import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Chesneau, Earthline J. Math. Sci. 16(6) (2026) 1035–1045, Theorem 4.2.
https://doi.org/10.34198/ejms.16626.66.10351045
https://earthlinepublishers.com/index.php/ejms/article/download/1258/772
-/
namespace LeanMathProofs.Range0051_0100.N0086
open scoped BigOperators
private theorem base (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a+b+c)*f (a+b+c) ≤ a*f (a+2*b)+b*f (b+2*c)+c*f (c+2*a) := by
  have hs : 0<a+b+c := by positivity
  let w : Fin 3 → ℝ := ![a/(a+b+c), b/(a+b+c), c/(a+b+c)]
  let p : Fin 3 → ℝ := ![a+2*b,b+2*c,c+2*a]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w] <;> positivity
  have hsum : ∑ i : Fin 3, w i = 1 := by
    simp [Fin.sum_univ_three,w]
    field_simp [ne_of_gt hs]
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ Set.Ioi (0:ℝ) := by
    intro i _
    fin_cases i <;> simp [p,Set.mem_Ioi] <;> positivity
  have h := hf.map_sum_le hw hsum hp
  have hcenter : ∑ i : Fin 3, w i • p i = a+b+c := by
    simp [Fin.sum_univ_three,w,p,smul_eq_mul]
    field_simp [ne_of_gt hs]
    ring
  rw [hcenter] at h
  simp [Fin.sum_univ_three,w,p,smul_eq_mul] at h
  have hi : a/(a+b+c)*f (a+2*b)+b/(a+b+c)*f (b+2*c)+c/(a+b+c)*f (c+2*a) =
      (a*f (a+2*b)+b*f (b+2*c)+c*f (c+2*a))/(a+b+c) := by
    field_simp [ne_of_gt hs]
  rw [hi] at h
  have h' := (le_div_iff₀ hs).mp h
  linarith
private theorem avg (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (x y z : ℝ) :
    3*g ((x+y+z)/3) ≤ g x+g y+g z := by
  let w : Fin 3 → ℝ := fun _ => 1/3
  let p : Fin 3 → ℝ := ![x,y,z]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    norm_num [w]
  have hsum : ∑ i : Fin 3, w i = 1 := by norm_num [Fin.sum_univ_three,w]
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ (Set.univ : Set ℝ) := by simp
  have h := hg.map_sum_le hw hsum hp
  have hh : ∑ i : Fin 3, w i • p i = (x+y+z)/3 := by
    simp [Fin.sum_univ_three,w,p,smul_eq_mul]
    ring
  rw [hh] at h
  simp [Fin.sum_univ_three,w,p,smul_eq_mul] at h
  linarith
theorem solution (f g : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hg : ConvexOn ℝ Set.univ g) (hm : Monotone g)
    (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*g (2*(a+b+c)/3*f (a+b+c)) ≤
      g (a*f (a+2*b)+b*f (b+2*c))+g (b*f (b+2*c)+c*f (c+2*a))+g (c*f (c+2*a)+a*f (a+2*b)) := by
  have h := base f hf a b c ha hb hc
  have hm' : 2*(a+b+c)/3*f (a+b+c) ≤
      ((a*f (a+2*b)+b*f (b+2*c))+(b*f (b+2*c)+c*f (c+2*a))+
      (c*f (c+2*a)+a*f (a+2*b)))/3 := by linarith
  have h1 := hm hm'
  have h2 := avg g hg (a*f (a+2*b)+b*f (b+2*c)) (b*f (b+2*c)+c*f (c+2*a))
    (c*f (c+2*a)+a*f (a+2*b))
  linarith
theorem equality_at_equal (f g : ℝ → ℝ) (a : ℝ) :
    3*g (2*(a+a+a)/3*f (a+a+a)) =
    g (a*f (a+2*a)+a*f (a+2*a))+g (a*f (a+2*a)+a*f (a+2*a))+g (a*f (a+2*a)+a*f (a+2*a)) := by
  have h : a+a+a=a+2*a := by ring
  have h' : 2*(a+a+a)/3=2*a := by ring
  rw [h',h]
  have h'' : 2*a*f (a+2*a)=a*f (a+2*a)+a*f (a+2*a) := by ring
  rw [h'']
  ring
#print axioms solution
#print axioms equality_at_equal
end LeanMathProofs.Range0051_0100.N0086
