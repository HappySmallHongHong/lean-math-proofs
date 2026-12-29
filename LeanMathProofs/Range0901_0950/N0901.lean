import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Hypatia 2016 Q2(c). Parallel chords in a circle of radius 65;
centre lies between their midpoints as in the diagram. Perpendicular
distances m,n add to 72. Half lengths 56 and v satisfy Pythagoras. -/
namespace LeanMathProofs.Range0901_0950.N0901
theorem answer (m n v : ℝ) :
    (0≤m ∧ 0≤n ∧ 0≤v ∧ m+n=72 ∧ m^2+56^2=65^2 ∧
      n^2+v^2=65^2) ↔ m=33 ∧ n=39 ∧ 2*v=104 := by
  constructor
  · rintro ⟨hm,hn,hv,hd,h1,h2⟩
    have hf : (m-33)*(m+33)=0 := by nlinarith
    have hm' : m=33 := by linarith [(mul_eq_zero.mp hf).resolve_right (by linarith : m+33≠0)]
    have hn' : n=39 := by linarith
    rw [hn'] at h2
    have hf' : (v-52)*(v+52)=0 := by nlinarith
    exact ⟨hm',hn',by linarith [(mul_eq_zero.mp hf').resolve_right (by linarith : v+52≠0)]⟩
  · rintro ⟨rfl,rfl,hv⟩
    have : v=52 := by linarith
    subst v
    norm_num
#print axioms answer
end LeanMathProofs.Range0901_0950.N0901
