import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Yakov Ben-Haim, Set-models of information-gap uncertainty: axioms
and an inference scheme, J Franklin Inst336 (1999), p.4 author PDF,
Axioms1–4 (nesting, contraction, translation, expansion), Lemmas3,6:
https://info-gap.technion.ac.il/files/2016/11/axiom.pdf#page=4
One-dimensional real carrier and all real centers, uncertainty α≥0.
Expansion means positive sizes are scalar homotheties of the origin set.
-/
namespace LeanMathProofs.Range0901_0950.N0905
open Set
structure Model where
  U : ℝ→ℝ→Set ℝ
  nesting : ∀ a b u, 0≤a → a≤b → U a u⊆U b u
  contraction : U 0 0={0}
  translation : ∀ a u, 0≤a → U a u=(fun x => x+u) '' U a 0
  expansion : ∀ a b, 0<a → 0<b → U b 0=(fun x => (b/a)*x) '' U a 0

theorem center (M : Model) (a u : ℝ) (ha : 0≤a) : u∈M.U a u := by
  rw [M.translation _ _ ha]
  refine ⟨0,?_,by simp⟩
  apply M.nesting 0 a 0 le_rfl ha
  rw [M.contraction]; simp

theorem shape (M : Model) (a u : ℝ) (ha : 0<a) :
    M.U a u=(fun x => a*x+u) '' M.U 1 0 := by
  rw [M.translation _ _ ha.le,M.expansion 1 a (by norm_num) ha]
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,by simp⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨a*z,⟨z,hz,by simp⟩,rfl⟩

def union (M N : Model) : Model where
  U a u := M.U a u ∪ N.U a u
  nesting := by
    intro a b u ha hab x hx
    exact hx.elim (fun h => Or.inl (M.nesting _ _ _ ha hab h)) (fun h => Or.inr (N.nesting _ _ _ ha hab h))
  contraction := by rw [M.contraction,N.contraction,Set.union_self]
  translation := by intro a u ha; rw [Set.image_union,M.translation _ _ ha,N.translation _ _ ha]
  expansion := by intro a b ha hb; rw [Set.image_union,M.expansion _ _ ha hb,N.expansion _ _ ha hb]

def intersection (M N : Model) : Model where
  U a u := M.U a u ∩ N.U a u
  nesting := by
    intro a b u ha hab x hx
    exact ⟨M.nesting _ _ _ ha hab hx.1,N.nesting _ _ _ ha hab hx.2⟩
  contraction := by rw [M.contraction,N.contraction,Set.inter_self]
  translation := by
    intro a u ha
    rw [M.translation _ _ ha,N.translation _ _ ha]
    symm
    exact Set.image_inter (fun x y h => by linarith)
  expansion := by
    intro a b ha hb
    rw [M.expansion _ _ ha hb,N.expansion _ _ ha hb]
    symm
    apply Set.image_inter
    intro x y h
    have hpos : 0<b/a := div_pos hb ha
    exact mul_left_cancel₀ hpos.ne' h

def asymmetric : Model where
  U a u := {x | u-a≤x ∧ x≤u+2*a}
  nesting := by intro a b u ha hab x hx; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  contraction := by ext x; simp; exact ⟨fun h => le_antisymm h.2 h.1,fun h => by subst x; simp⟩
  translation := by
    intro a u ha
    ext x
    constructor
    · intro h
      exact ⟨x-u,⟨by linarith [h.1],by linarith [h.2]⟩,by ring⟩
    · rintro ⟨y,hy,rfl⟩
      change u-a ≤ y+u ∧ y+u ≤ u+2*a
      change 0-a ≤ y ∧ y≤0+2*a at hy
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  expansion := by
    intro a b ha hb
    ext x
    constructor
    · intro h
      have h1 : -b≤x := by simpa using h.1
      have h2 : x≤2*b := by simpa using h.2
      refine ⟨x*a/b,?_ ,?_⟩
      · change 0-a ≤ x*a/b ∧ x*a/b ≤ 0+2*a
        constructor
        · apply (le_div_iff₀ hb).mpr
          nlinarith [mul_le_mul_of_nonneg_right h1 ha.le]
        · apply (div_le_iff₀ hb).mpr
          nlinarith [mul_le_mul_of_nonneg_right h2 ha.le]
      · field_simp [ha.ne',hb.ne'] ; ring
    · rintro ⟨y,hy,rfl⟩
      have h1 : -a≤y := by simpa using hy.1
      have h2 : y≤2*a := by simpa using hy.2
      change 0-b≤(b/a)*y ∧ (b/a)*y≤0+2*b
      have he : (b/a)*a=b := div_mul_cancel₀ _ ha.ne'
      have hp := (div_pos hb ha).le
      constructor
      · have H := mul_le_mul_of_nonneg_left h1 hp
        linarith [show (b/a)*(-a) = -b by rw [mul_neg,he]]
      · have H := mul_le_mul_of_nonneg_left h2 hp
        nlinarith [show (b/a)*(2*a)=2*b by rw [show (b/a)*(2*a)=2*((b/a)*a) by ring,he]]

theorem concrete : (3:ℝ)∈asymmetric.U 2 0 ∧ (-3:ℝ)∉asymmetric.U 2 0 := by
  norm_num [asymmetric]
#print axioms center
#print axioms shape
#print axioms union
#print axioms intersection
#print axioms asymmetric
#print axioms concrete
end LeanMathProofs.Range0901_0950.N0905
