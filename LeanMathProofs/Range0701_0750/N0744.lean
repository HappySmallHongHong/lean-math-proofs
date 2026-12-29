import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! Bamberg–Fawcett–Lansdown, Bruck nets and partial Sherk planes,
https://arxiv.org/pdf/1601.07231 §2, A* and N1–N3.
Parallelism includes equality (a line belongs to its own parallel class).
-/
namespace LeanMathProofs.Range0701_0750.N0744
variable {P L : Type*} (I : P → L → Prop)
def Meet (l m : L) := ∃ p, I p l ∧ I p m
def Parallel (l m : L) := l=m ∨ ¬ Meet I l m
structure IsNet : Prop where
  nonemptyP : Nonempty P
  nonemptyL : Nonempty L
  aStar : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l=m
  n1 : ∀ l p, ¬ I p l → ∃ m, I p m ∧ ¬ Meet I l m ∧
    ∀ m', I p m' → ¬ Meet I l m' → m'=m
  n2 : ∀ l, ∃ p q, p≠q ∧ ¬ I p l ∧ ¬ I q l
  n3 : ∀ p, ∃ l m, l≠m ∧ ¬ I p l ∧ ¬ I p m

theorem parallel_symm {l m : L} (h : Parallel I l m) : Parallel I m l := by
  rcases h with he|hn
  · exact Or.inl he.symm
  · exact Or.inr (fun ⟨p,hp,hm⟩ => hn ⟨p,hm,hp⟩)

theorem parallel_unique (h : IsNet I) (l : L) (p : P) :
    ∃ m, I p m ∧ Parallel I l m ∧ ∀ m', I p m' → Parallel I l m' → m'=m := by
  classical
  by_cases hp : I p l
  · refine ⟨l,hp,Or.inl rfl,?_⟩
    intro m hm hpar
    rcases hpar with he|hn
    · exact he.symm
    · exact False.elim (hn ⟨p,hp,hm⟩)
  · obtain ⟨m,hm,hn,hu⟩ := h.n1 l p hp
    refine ⟨m,hm,Or.inr hn,?_⟩
    intro m' hm' hp'
    rcases hp' with he|he
    · exact False.elim (hp (he.symm ▸ hm'))
    · exact hu m' hm' he

theorem parallel_trans (h : IsNet I) {l m n : L}
    (hlm : Parallel I l m) (hmn : Parallel I m n) : Parallel I l n := by
  classical
  by_cases he : l=n
  · exact Or.inl he
  · right
    rintro ⟨p,hpl,hpn⟩
    obtain ⟨k,_,_,hu⟩ := parallel_unique I h m p
    exact he ((hu l hpl (parallel_symm I hlm)).trans (hu n hpn hmn).symm)

theorem parallel_equivalence (h : IsNet I) : Equivalence (Parallel I) :=
  ⟨fun _ => Or.inl rfl, parallel_symm I, parallel_trans I h⟩

-- Lemma 2.1(7), lines in distinct classes meet at a unique point.
theorem distinct_classes_intersect (h : IsNet I) {l m : L}
    (hn : ¬ Parallel I l m) : ∃ p, I p l ∧ I p m ∧
      ∀ q, I q l → I q m → q=p := by
  classical
  have he : l≠m := fun he => hn (Or.inl he)
  have hm : Meet I l m := by by_contra hmeet; exact hn (Or.inr hmeet)
  obtain ⟨p,hpl,hpm⟩ := hm
  refine ⟨p,hpl,hpm,?_⟩
  intro q hql hqm
  by_contra hne
  exact he (h.aStar q p hne l m hql hpl hqm hpm)

def grid (p l : Fin 4) : Prop :=
  if l.val<2 then p.val/2=l.val else p.val%2=l.val-2

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
theorem grid_model : IsNet grid where
  nonemptyP := ⟨0⟩
  nonemptyL := ⟨0⟩
  aStar := by unfold grid; decide
  n1 := by unfold Meet grid; decide
  n2 := by unfold grid; decide
  n3 := by unfold grid; decide

theorem not_linear : ¬ ∃ l : Fin 4, grid 0 l ∧ grid 3 l := by unfold grid; decide

#print axioms parallel_unique
#print axioms parallel_equivalence
#print axioms distinct_classes_intersect
#print axioms grid_model
#print axioms not_linear
end LeanMathProofs.Range0701_0750.N0744
