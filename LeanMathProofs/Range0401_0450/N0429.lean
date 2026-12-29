import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Rockafellar et al. basic deviation measures (D1-D4),
https://pubsonline.informs.org/doi/pdf/10.1287/educ.1080.0052#page=8 .
Arbitrary finite nonempty probability space with all atoms positive.
Random variables are real functions on the state set (a.s. equality is
ordinary equality). Translation insensitivity, homogeneity, subadditivity
and strict positivity except constants.
-/
namespace LeanMathProofs.Range0401_0450.N0429
structure DM (Ω : Type) [Fintype Ω] where
  nonempty : Nonempty Ω
  D : (Ω→ℝ) → ℝ
  pos : ∀ x, 0≤D x
  zero : ∀ x, D x=0 ↔ ∀ a b, x a=x b
  translate : ∀ x c, D (fun a => x a+c)=D x
  hom : ∀ x t, 0≤t → D (fun a => t*x a)=t*D x
  subadd : ∀ x y, D (fun a => x a+y a)≤D x+D y

variable {Ω : Type} [Fintype Ω] (M : DM Ω)
theorem convex (x y : Ω→ℝ) (t : ℝ) (h0 : 0≤t) (h1 : t≤1) :
    M.D (fun a => t*x a+(1-t)*y a)≤t*M.D x+(1-t)*M.D y := by
  have h := M.subadd (fun a => t*x a) (fun a => (1-t)*y a)
  rw [M.hom x t h0,M.hom y (1-t) (sub_nonneg.mpr h1)] at h
  exact h

theorem differenceBound (x y : Ω→ℝ) :
    M.D x-M.D y ≤ M.D (fun a => x a-y a) := by
  have h := M.subadd (fun a => x a-y a) y
  have e : (fun a => x a-y a+y a)=x := by funext a; ring
  rw [e] at h
  linarith

noncomputable def model : DM Bool where
  nonempty := ⟨true⟩
  D := fun x => |x true-x false|
  pos := fun _ => abs_nonneg _
  zero := by
    intro x
    rw [abs_eq_zero,sub_eq_zero]
    constructor
    · intro h a b; cases a <;> cases b <;> simp_all
    · intro h; exact h true false
  translate := by
    intro x c
    change |x true+c-(x false+c)|=|x true-x false|
    congr 1; ring
  hom := by
    intro x t ht
    change |t*x true-t*x false|=t*|x true-x false|
    have e : t*x true-t*x false=t*(x true-x false) := by ring
    rw [e,abs_mul,abs_of_nonneg ht]
  subadd := by
    intro x y
    change |x true+y true-(x false+y false)|≤|x true-x false|+|y true-y false|
    have e : x true+y true-(x false+y false)=(x true-x false)+(y true-y false) := by ring
    rw [e]
    exact abs_add_le _ _

#print axioms convex
#print axioms differenceBound
#print axioms model
end LeanMathProofs.Range0401_0450.N0429
