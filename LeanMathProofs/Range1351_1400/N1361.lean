import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1361
-- INTEGERS 26 (2026), A152, Theorem 2 elementary bound at exponent-coordinate level.
theorem solution (r M : ℕ) (S : Finset (Fin (r+1)→Fin (M+1)))
    (h : ∀ a∈S,∀ b∈S,(∀ i,a i≤b i) → a=b) :
    S.card≤(M+1)^r := by
  classical
  let f : (Fin (r+1)→Fin (M+1))→(Fin r→Fin (M+1)) := fun a i=>a i.castSucc
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    have H : ∀ i : Fin r, a i.castSucc=b i.castSucc := congrFun hab
    by_cases hs : a (Fin.last r) ≤ b (Fin.last r)
    · apply h a ha b hb
      intro i
      refine Fin.lastCases hs (fun j=>le_of_eq (H j)) i
    · symm
      apply h b hb a ha
      intro i
      refine Fin.lastCases (le_of_lt (lt_of_not_ge hs)) (fun j=>le_of_eq (H j).symm) i
  have hh := Finset.card_image_of_injOn hinj
  rw [← hh]
  calc
    _ ≤ (Finset.univ : Finset (Fin r→Fin (M+1))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = _ := by simp
#print axioms solution
end LeanMathProofs.Range1351_1400.N1361
