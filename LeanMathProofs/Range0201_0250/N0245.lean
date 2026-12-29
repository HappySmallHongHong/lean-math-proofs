import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Euclid 2024 Q7(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html
Arun and Bella start diametrically opposite on a circular track of length L,
run in opposite directions at constant positive speeds u,v. First encounter
after Arun runs 100: they jointly cover L/2. Between the first and second
encounters their total distance is L; Bella covers 150. Times t,s are
the respective positive elapsed intervals. Equations exactly encode the
two consecutive encounters.
-/
namespace LeanMathProofs.Range0201_0250.N0245
def Config (L u v t s : ℝ) : Prop :=
  0<L ∧ 0<u ∧ 0<v ∧ u≠v ∧ 0<t ∧ 0<s ∧
  u*t=100 ∧ (u+v)*t=L/2 ∧ v*s=150 ∧ (u+v)*s=L
theorem track_length (L u v t s : ℝ) (h : Config L u v t s) : L=350 := by
  rcases h with ⟨hL,hu,hv,_,ht,hs,ha,hfirst,hb,hsecond⟩
  have hrel : (u+v)*(s-2*t)=0 := by linarith [hfirst,hsecond]
  have hpos : 0<u+v := add_pos hu hv
  have htime : s=2*t := by
    linarith [(mul_eq_zero.mp hrel).resolve_left (ne_of_gt hpos)]
  rw [htime] at hb
  linarith [ha,hb,hfirst]
theorem attainable : Config 350 100 75 1 2 := by norm_num [Config]
#print axioms track_length
#print axioms attainable
end LeanMathProofs.Range0201_0250.N0245
