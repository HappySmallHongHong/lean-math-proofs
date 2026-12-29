import Mathlib
namespace LeanMathProofs.Range1401_1450.N1409
/-- A binary word with infinitely many copies of each letter, encoded by its
zero-based strictly increasing occurrence enumerations, a faithful change of representation. -/
structure Word where
  a : ℕ → ℕ
  b : ℕ → ℕ
  sa : StrictMono a
  sb : StrictMono b
  dis : ∀ i j, a i ≠ b j
  cover : ∀ x, (∃ i, a i=x) ∨ (∃ j, b j=x)
def relative (w : Word) (n : ℕ) : ℤ := (w.b n : ℤ)-(w.a n : ℤ)
theorem relative_position_determines_word (w v : Word) :
    w=v ↔ relative w=relative v := by
  constructor
  · rintro rfl; rfl
  · intro he
    have hp : ∀ n, w.a n=v.a n ∧ w.b n=v.b n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        have hmin : min (w.a n) (w.b n) = min (v.a n) (v.b n) := by
          apply le_antisymm
          · by_contra hn
            have hlt : min (v.a n) (v.b n) < min (w.a n) (w.b n) := by omega
            have hv : min (v.a n) (v.b n) = v.a n ∨ min (v.a n) (v.b n) = v.b n := min_choice _ _
            rcases w.cover (min (v.a n) (v.b n)) with ⟨i,hi⟩|⟨i,hi⟩
            · have hi' : i < n := by
                by_contra hh
                have := w.sa.monotone (show n ≤ i by omega)
                omega
              have h := (ih i hi').1
              rcases hv with hv|hv
              · have := v.sa hi'; omega
              · exact v.dis i n (by omega)
            · have hi' : i < n := by
                by_contra hh
                have := w.sb.monotone (show n ≤ i by omega)
                omega
              have h := (ih i hi').2
              rcases hv with hv|hv
              · exact v.dis n i (by omega)
              · have := v.sb hi'; omega
          · by_contra hn
            have hlt : min (w.a n) (w.b n) < min (v.a n) (v.b n) := by omega
            have hw : min (w.a n) (w.b n) = w.a n ∨ min (w.a n) (w.b n) = w.b n := min_choice _ _
            rcases v.cover (min (w.a n) (w.b n)) with ⟨i,hi⟩|⟨i,hi⟩
            · have hi' : i < n := by
                by_contra hh
                have := v.sa.monotone (show n ≤ i by omega)
                omega
              have h := (ih i hi').1
              rcases hw with hw|hw
              · have := w.sa hi'; omega
              · exact w.dis i n (by omega)
            · have hi' : i < n := by
                by_contra hh
                have := v.sb.monotone (show n ≤ i by omega)
                omega
              have h := (ih i hi').2
              rcases hw with hw|hw
              · exact w.dis n i (by omega)
              · have := w.sb hi'; omega
        have hd := congrFun he n
        unfold relative at hd
        omega
    cases w
    cases v
    simp only [Word.mk.injEq] at *
    exact ⟨funext (fun n => (hp n).1),funext (fun n => (hp n).2)⟩
#print axioms relative_position_determines_word
end LeanMathProofs.Range1401_1450.N1409
