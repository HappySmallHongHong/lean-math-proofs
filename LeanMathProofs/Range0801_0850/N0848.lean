import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! CEMC Hypatia 2019 Q3(c). Mean difference one, positive integer
lengths x<y≤50. Squaring is reversible because x+y-2 is nonnegative. -/
namespace LeanMathProofs.Range0801_0850.N0848
def listed (x y : ℕ) : Prop :=
  (x=2 ∧ y=8) ∨ (x=8 ∧ y=18) ∨ (x=18 ∧ y=32) ∨ (x=32 ∧ y=50)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
theorem bounded_check : ∀ a b : Fin 51, 0<a.val → a.val<b.val →
    ((a.val+b.val-2)^2=4*a.val*b.val ↔ listed a.val b.val) := by
  unfold listed
  decide

theorem answer (x y : ℕ) (hx:0<x) (hxy:x<y) (hy:y≤50) :
    ((x:ℝ)+(y:ℝ))/2-Real.sqrt ((x:ℝ)*(y:ℝ))=1 ↔ listed x y := by
  have hxn : x≤50 := by omega
  have h := bounded_check ⟨x,by omega⟩ ⟨y,by omega⟩ hx hxy
  have hcast : ((x+y-2:ℕ):ℝ) = (x:ℝ)+(y:ℝ)-2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hs : Real.sqrt ((x:ℝ)*(y:ℝ))^2=(x:ℝ)*(y:ℝ) :=
    Real.sq_sqrt (by positivity)
  have hn : 0 ≤ (x:ℝ)+(y:ℝ)-2 := by
    rw [← hcast]
    positivity
  constructor
  · intro he
    apply h.mp
    have he' : (((x+y-2:ℕ):ℝ))^2=4*(x:ℝ)*(y:ℝ) := by
      rw [hcast]
      have hsub : (x:ℝ)+(y:ℝ)-2=2*Real.sqrt ((x:ℝ)*(y:ℝ)) := by linarith
      rw [hsub]
      nlinarith
    exact_mod_cast he'
  · intro hl
    have hp := h.mpr hl
    have hp' : (((x+y-2:ℕ):ℝ))^2=4*(x:ℝ)*(y:ℝ) := by exact_mod_cast hp
    rw [hcast] at hp'
    have hs0 := Real.sqrt_nonneg ((x:ℝ)*(y:ℝ))
    have hf : ((x:ℝ)+(y:ℝ)-2-2*Real.sqrt ((x:ℝ)*(y:ℝ)))*
      ((x:ℝ)+(y:ℝ)-2+2*Real.sqrt ((x:ℝ)*(y:ℝ)))=0 := by nlinarith
    rcases mul_eq_zero.mp hf with he|he <;> linarith
#print axioms bounded_check
#print axioms answer
end LeanMathProofs.Range0801_0850.N0848
