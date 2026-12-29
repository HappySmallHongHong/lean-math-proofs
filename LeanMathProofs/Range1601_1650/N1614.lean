import Mathlib
namespace LeanMathProofs.Range1601_1650.N1614
/- Hafidh et al., EJGTA 2026, Theorem 2.7: bounded degree via
injective finite locating codes with neighbor offsets at most one. -/
theorem local_code_degree {V : Type*} [DecidableEq V] (neighbors : Finset V)
    (k : ℕ) (code : V → Fin k → ℤ) (center : Fin k → ℤ)
    (hnear : ∀ v ∈ neighbors, ∀ j, center j - 1 ≤ code v j ∧ code v j ≤ center j + 1)
    (hinj : ∀ u ∈ neighbors, ∀ v ∈ neighbors, code u = code v → u = v) :
    neighbors.card ≤ 3^k := by
  let offset : {v // v ∈ neighbors} → Fin k → Fin 3 := fun v j =>
    ⟨(code v j - center j + 1).toNat, by
      obtain ⟨h1,h2⟩ := hnear v v.property j
      omega⟩
  have hi : Function.Injective offset := by
    intro a b hab
    apply Subtype.ext
    apply hinj _ a.property _ b.property
    funext j
    have hh := congrArg Fin.val (congrFun hab j)
    change (code a j - center j + 1).toNat =
      (code b j - center j + 1).toNat at hh
    obtain ⟨h1,h2⟩ := hnear a a.property j
    obtain ⟨h3,h4⟩ := hnear b b.property j
    omega
  have h := Fintype.card_le_of_injective offset hi
  simpa using h

#print axioms local_code_degree
end LeanMathProofs.Range1601_1650.N1614
