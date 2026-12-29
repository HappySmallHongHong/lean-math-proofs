import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1549

-- Zhang–Liu, DML 18 (2026), Lemma 2.1(ii), exact finite cycle-neighbor model.
def near (n : ℕ) (x y : Fin n) : Prop := (x.val+1)%n=y.val ∨ (y.val+1)%n=x.val
theorem succCases (n : ℕ) (x y : Fin n) (h : (x.val+1)%n=y.val) :
    x.val+1=y.val ∨ (x.val+1=n ∧ y.val=0) := by
  by_cases hlt : x.val+1<n
  · exact Or.inl (by simpa [Nat.mod_eq_of_lt hlt] using h)
  · have he : x.val+1=n := by omega
    rw [he,Nat.mod_self] at h
    exact Or.inr ⟨he,h.symm⟩
theorem cycleNoTriangle (n : ℕ) (hn:4≤n) (x y z : Fin n)
    (hxy : near n x y) (hxz : near n x z) (hyz : near n y z)
    (hne : y≠z) : False := by
  have hyz' : y.val≠z.val := fun h=>hne (Fin.ext h)
  rcases hxy with hxy|hxy <;> rcases hxz with hxz|hxz <;> rcases hyz with hyz|hyz <;>
    rcases succCases n _ _ hxy with a|a <;> rcases succCases n _ _ hxz with b|b <;>
    rcases succCases n _ _ hyz with c|c <;> omega
theorem noThreeSameColor {C : Type*} (n : ℕ) (hn : 4≤n) (color : Fin n→C)
    (proper : ∀ x y, x≠y → ¬near n x y → color x≠color y)
    (x y z : Fin n) (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hc:color x=color y) (hd:color x=color z) : False := by
  have ha : near n x y := by by_contra h; exact proper x y hxy h hc
  have hb : near n x z := by by_contra h; exact proper x z hxz h hd
  have hh : near n y z := by by_contra h; exact proper y z hyz h (hc.symm.trans hd)
  exact cycleNoTriangle n hn x y z ha hb hh hyz

#print axioms cycleNoTriangle
#print axioms noThreeSameColor

end LeanMathProofs.Range1501_1550.N1549
