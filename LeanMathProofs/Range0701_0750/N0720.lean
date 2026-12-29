import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! CEMC 2025 Galois Q3(c). The side intersections are G=(10,g), H=(x,15).
The triangle's ordinary area is (g-15)*(x-10)/2. -/
namespace LeanMathProofs.Range0701_0750.N0720
def solution (m b : ℤ) : Prop :=
  m < 0 ∧ b < 50 ∧ ∃ g x : ℝ, 15 ≤ g ∧ g ≤ 27 ∧ 10 ≤ x ∧ x ≤ 20 ∧
    g = (m:ℝ)*10+b ∧ 15 = (m:ℝ)*x+b ∧ (g-15)*(x-10)/2 = -8/(m:ℝ)
theorem answer (m b : ℤ) : solution m b ↔
    (m = -1 ∧ b = 29) ∨ (m = -2 ∧ b = 39) ∨ (m = -3 ∧ b = 49) := by
  constructor
  · rintro ⟨hm,hb,g,x,hg,_,_,_,h1,h2,ha⟩
    have hmR : (m:ℝ)<0 := by exact_mod_cast hm
    have hn : (m:ℝ)≠0 := ne_of_lt hmR
    field_simp [hn] at ha
    have hr : (m:ℝ)*(x-10)=15-g := by linarith
    have hs : (g-15)^2=16 := by
      nlinarith [congrArg (fun t : ℝ => (g-15)*t) hr]
    have eq : (g-19)*(g-11)=0 := by nlinarith
    have hg19 : g=19 := by rcases mul_eq_zero.mp eq with h|h <;> linarith
    have e : (m:ℤ)*10+b=19 := by exact_mod_cast (show (m:ℝ)*10+(b:ℝ)=19 by linarith)
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · refine ⟨by decide,by decide,19,14,?_⟩
      norm_num
    · refine ⟨by decide,by decide,19,12,?_⟩
      norm_num
    · refine ⟨by decide,by decide,19,34/3,?_⟩
      norm_num
#print axioms answer
end LeanMathProofs.Range0701_0750.N0720
