import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! Sammartano, Numerical semigroups with large embedding dimension satisfy
Wilf's conjecture, Semigroup Forum 85 (2012) 439–447, Proposition 2(ii),
p.3 in arXiv:1111.1863. DOI 10.1007/s00233-011-9370-2.
The standard formulation uses the full Apéry set relative to a positive member m.
For nontrivial numerical semigroups this agrees with the paper's nonzero-maxima formulation. -/
namespace LeanMathProofs.Range1151_1200.N1164

def Apery (S : AddSubmonoid ℤ) (m w : ℤ) : Prop := w∈S ∧ w-m∉S
def PF (S : AddSubmonoid ℤ) (f : ℤ) : Prop :=
  f∉S ∧ ∀ d : ℤ, d∈S → 0<d → f+d∈S
def MaxApery (S : AddSubmonoid ℤ) (m w : ℤ) : Prop :=
  Apery S m w ∧ ∀ d : ℤ, d∈S → 0<d → ¬Apery S m (w+d)

theorem correspondence (S : AddSubmonoid ℤ) (m f : ℤ) (hm : m∈S) (hp : 0<m) :
    PF S f ↔ MaxApery S m (f+m) := by
  constructor
  · rintro ⟨hf,h⟩
    refine ⟨⟨h m hm hp,?_⟩,?_⟩
    · simpa using hf
    · intro d hd hd' H
      apply H.2
      have E : f+m+d-m=f+d := by ring
      rw [E]
      exact h d hd hd'
  · rintro ⟨⟨hw,hf⟩,h⟩
    refine ⟨by simpa using hf,?_⟩
    intro d hd hd'
    by_contra hn
    apply h d hd hd'
    refine ⟨S.add_mem hw hd,?_⟩
    simpa [show f+m+d-m=f+d by ring] using hn

theorem translated_set (S : AddSubmonoid ℤ) (m w : ℤ) (hm : m∈S) (hp : 0<m) :
    MaxApery S m w ↔ ∃ f : ℤ, PF S f ∧ w=f+m := by
  constructor
  · intro H
    refine ⟨w-m,?_,by ring⟩
    apply (correspondence S m (w-m) hm hp).mpr
    simpa using H
  · rintro ⟨f,hf,rfl⟩
    exact (correspondence S m f hm hp).mp hf

#print axioms correspondence
#print axioms translated_set
end LeanMathProofs.Range1151_1200.N1164
