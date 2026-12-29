import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0821
/-- Value after the nth day: gain p% of previous value, then lose n/4 of that gain. -/
noncomputable def value (p : ℝ) : ℕ → ℝ
  | 0 => 100
  | n+1 => value p n * (1+p/100*(1-((n+1:ℕ):ℝ)/4))
def FirstZero (p : ℝ) (n : ℕ) : Prop :=
  value p n=0 ∧ ∀ j<n, value p j≠0

theorem unique (p : ℝ) (h : FirstZero p 1000) : p=100/249 := by
  have hp : value p 999 ≠ 0 := h.2 999 (by decide)
  have hzero := h.1
  change value p 999 * (1+p/100*(1-(1000:ℝ)/4))=0 at hzero
  exact (by have he := (mul_eq_zero.mp hzero).resolve_left hp; linarith)

theorem before_positive (n : ℕ) (hn : n<1000) : 0<value (100/249) n := by
  induction n with
  | zero => norm_num [value]
  | succ n ih =>
    rw [value]
    apply mul_pos (ih (by omega))
    have hn' : (n:ℝ)<999 := by exact_mod_cast (show n<999 by omega)
    push_cast
    linarith

theorem attainable : FirstZero (100/249) 1000 := by
  constructor
  · change value (100/249) 999 * (1+(100/249:ℝ)/100*(1-(1000:ℝ)/4))=0
    norm_num
  · intro j hj
    exact (before_positive j hj).ne'
#print axioms unique
#print axioms before_positive
#print axioms attainable
end LeanMathProofs.Range0801_0850.N0821
