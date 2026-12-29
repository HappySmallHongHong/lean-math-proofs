import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace LeanMathProofs.Range0001_0050.N0026
abbrev D := ZMod 2025
def Good (f : D → D) := Function.Involutive f ∧ Function.Involutive (fun x => f (x+1))

theorem characterization (f : D → D) :
    Good f ↔ ∃ c : D, ∀ x : D, f x = c-x := by
  constructor
  · rintro ⟨hf,hfg⟩
    have hstep (x : D) : f (x+1) = f x-1 := by
      have he : f (f (x+1)+1) = x := hfg x
      have he' := congrArg f he
      rw [hf] at he'
      linear_combination he'
    have hn (n : ℕ) : f (n : D) = f 0-(n : D) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,hstep,ih]
        ring
    refine ⟨f 0,fun x => ?_⟩
    simpa only [ZMod.natCast_zmod_val] using hn x.val
  · rintro ⟨c,hc⟩
    constructor
    · intro x
      rw [hc (f x), hc x]
      ring
    · intro x
      change f (f (x+1)+1) = x
      rw [hc (f (x+1)+1),hc (x+1)]
      ring

noncomputable def goodEquiv : { f : D → D // Good f } ≃ D where
  toFun f := f.val 0
  invFun c := ⟨fun x => c-x, (characterization _).mpr ⟨c, fun _ => rfl⟩⟩
  left_inv f := by
    apply Subtype.ext
    obtain ⟨c,hc⟩ := (characterization f.val).mp f.property
    funext x
    change f.val 0-x = f.val x
    rw [hc 0,hc x,sub_zero]
  right_inv c := sub_zero c

theorem solution : Nat.card { f : D → D // Good f } = 2025 := by
  rw [Nat.card_congr goodEquiv, Nat.card_eq_fintype_card, ZMod.card]

end LeanMathProofs.Range0001_0050.N0026
#print axioms LeanMathProofs.Range0001_0050.N0026.solution
