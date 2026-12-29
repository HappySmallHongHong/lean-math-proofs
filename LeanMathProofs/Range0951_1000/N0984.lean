import Mathlib.Tactic
/-! Oriented bipartite graphs and the Goldbach graph,
Discrete Math (2021), Definition 2.2, 2.3:
https://www.sciencedirect.com/science/article/abs/pii/S0012365X21002107 .
Bitransitivity is closure of a directed three-step walk by a direct arc.
Every odd walk contracts to one arc, hence no even cycle, and the parity
ordered model is bitransitive. The separately specified bipartite coloring
rules out odd cycles. -/
namespace LeanMathProofs.Range0951_1000.N0984
structure Laws {V : Type*} (R : V→V→Prop) where
  color : V→Bool
  opposite : ∀ x y, R x y → color x ≠ color y
  asymm : ∀ x y, R x y → ¬R y x
  shortcut : ∀ a b c d, R a b → R b c → R c d → R a d
inductive OddWalk {V : Type*} (R : V→V→Prop) : V→V→Prop
  | edge {a b} : R a b→OddWalk R a b
  | extend {a b c d} : OddWalk R a b→R b c→R c d→OddWalk R a d
inductive EvenWalk {V : Type*} (R : V→V→Prop) : V→V→Prop
  | pair {a b c} : R a b→R b c→EvenWalk R a c
  | extend {a b c d} : EvenWalk R a b→R b c→R c d→EvenWalk R a d
theorem oddShortcut {V : Type*} {R : V→V→Prop} (H : Laws R) {a b : V}
    (h : OddWalk R a b) : R a b := by
  induction h with
  | edge h => exact h
  | extend _ h2 h3 ih => exact H.shortcut _ _ _ _ ih h2 h3
theorem evenTwo {V : Type*} {R : V→V→Prop} (H : Laws R) {a b : V}
    (h : EvenWalk R a b) : ∃ c, R a c ∧ R c b := by
  induction h with
  | pair h1 h2 => exact ⟨_,h1,h2⟩
  | extend _ h2 h3 ih =>
    obtain ⟨c,hac,hcb⟩:=ih
    exact ⟨c,hac,H.shortcut _ _ _ _ hcb h2 h3⟩
theorem noEvenCycle {V : Type*} {R : V→V→Prop} (H : Laws R) (a : V) :
    ¬EvenWalk R a a := by
  intro h
  obtain ⟨c,hac,hca⟩:=evenTwo H h
  exact H.asymm _ _ hac hca
theorem noOddCycle {V : Type*} {R : V→V→Prop} (H : Laws R) (a : V) :
    ¬OddWalk R a a := by
  intro h
  exact H.opposite _ _ (oddShortcut H h) rfl
def orderedParity (a b : ℕ) := a<b ∧ a%2≠b%2
def model : Laws orderedParity where
  color a := decide (a%2=1)
  opposite a b h := by
    unfold orderedParity at h
    intro hh
    have ha : a%2<2:=Nat.mod_lt _ (by decide)
    have hb : b%2<2:=Nat.mod_lt _ (by decide)
    by_cases ha1 : a%2=1 <;> by_cases hb1 : b%2=1 <;> simp_all
  asymm a b h h' := by exact (Nat.lt_asymm h.1 h'.1)
  shortcut a b c d hab hbc hcd := by
    rcases hab with ⟨hab,h1⟩
    rcases hbc with ⟨hbc,h2⟩
    rcases hcd with ⟨hcd,h3⟩
    have ha : a%2<2 := Nat.mod_lt _ (by decide)
    have hb : b%2<2 := Nat.mod_lt _ (by decide)
    have hc : c%2<2 := Nat.mod_lt _ (by decide)
    have hd : d%2<2 := Nat.mod_lt _ (by decide)
    exact ⟨by omega,by omega⟩
theorem concrete : orderedParity 0 1 ∧ orderedParity 1 2 ∧ ¬orderedParity 0 2 := by norm_num [orderedParity]
#print axioms oddShortcut
#print axioms evenTwo
#print axioms noEvenCycle
#print axioms noOddCycle
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0951_1000.N0984
