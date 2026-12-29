import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Galois 2016 Q2(c). Square plate side 60, a grid of equal
squares with two shaded layers on all edges, a square of area 2500
remaining inside. n squares across, each side length s. -/
namespace LeanMathProofs.Range0851_0900.N0897
theorem grid_dimensions (n : ℕ) (s : ℝ) (hn : 4<n) (hs : 0<s)
    (hside : (n:ℝ)*s=60) (hinner : ((n:ℝ)-4)^2*s^2=2500) :
    n=24 ∧ s=5/2 := by
  have hpos : 0<((n:ℝ)-4)*s := by
    have hc : (4:ℝ)<(n:ℝ) := by exact_mod_cast hn
    exact mul_pos (sub_pos.mpr hc) hs
  have hfact : (((n:ℝ)-4)*s-50)*(((n:ℝ)-4)*s+50)=0 := by nlinarith
  have he := (mul_eq_zero.mp hfact).resolve_right (by linarith : ((n:ℝ)-4)*s+50≠0)
  have hs' : s=5/2 := by nlinarith
  have hn' : (n:ℝ)=24 := by rw [hs'] at hside; linarith
  exact ⟨by exact_mod_cast hn',hs'⟩
theorem answer (n : ℕ) (s : ℝ) (hn : 4<n) (hs : 0<s)
    (hside : (n:ℝ)*s=60) (hinner : ((n:ℝ)-4)^2*s^2=2500) :
    n^2-(n-4)^2=176 := by
  obtain ⟨rfl,_⟩ := grid_dimensions n s hn hs hside hinner
  decide
theorem feasible : ∃ n : ℕ, ∃ s : ℝ, 4<n ∧ 0<s ∧ (n:ℝ)*s=60 ∧
    ((n:ℝ)-4)^2*s^2=2500 := by
  exact ⟨24,5/2,by norm_num,by norm_num,by norm_num,by norm_num⟩
#print axioms grid_dimensions
#print axioms answer
#print axioms feasible
end LeanMathProofs.Range0851_0900.N0897
