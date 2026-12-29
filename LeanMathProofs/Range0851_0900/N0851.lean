import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Zhang–Xing–Wu, Entropy, Similarity Measure, Inclusion Measure of
Intuitionistic Fuzzy Sets and Their Relationships, IJCIS 5(3), 2012,
Definition 3.4 (inclusion), source formula I1, Theorem 4.12:
https://www.atlantis-press.com/article/25867989.pdf#page=4
Two-object universe: membership u and nonmembership v are nonnegative
and u+v≤1. All three source inclusion axioms hold for the explicit
normalized deficit-sum formula. Symmetrization satisfies symmetry,
identity, and chain monotonicity; source Theorem 4.12 additionally
claims S1 on crisp complements, which fails for the explicit model.
-/
namespace LeanMathProofs.Range0851_0900.N0851
structure Grade where
  u : ℝ
  v : ℝ
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  sumBound : u+v ≤ 1

abbrev IFS := Bool → Grade
def below (A B : IFS) : Prop := ∀ x, (A x).u ≤ (B x).u ∧ (B x).v ≤ (A x).v

def full : IFS := fun _ => ⟨1,0,by norm_num,by norm_num,by norm_num⟩
def empty : IFS := fun _ => ⟨0,1,by norm_num,by norm_num,by norm_num⟩

structure Inclusion where
  score : IFS → IFS → ℝ
  range : ∀ a b, 0 ≤ score a b ∧ score a b ≤ 1
  endpoints : score full empty = 0
  unitIff : ∀ a b, score a b = 1 ↔ below a b
  chain : ∀ a b c, below a b → below b c →
    score c a ≤ score b a ∧ score c a ≤ score c b

def sym (I : Inclusion) (a b : IFS) : ℝ := min (I.score a b) (I.score b a)

theorem symUnit (I : Inclusion) (a b : IFS) : sym I a b = 1 ↔ a=b := by
  constructor
  · intro h
    have h1 : I.score a b = 1 := le_antisymm (I.range a b).2 (by rw [← h]; exact min_le_left _ _)
    have h2 : I.score b a = 1 := le_antisymm (I.range b a).2 (by rw [← h]; exact min_le_right _ _)
    have hAB := (I.unitIff _ _).mp h1
    have hBA := (I.unitIff _ _).mp h2
    funext x
    cases ha : a x with
    | mk u v u0 v0 sb =>
      cases hb : b x with
      | mk u' v' u0' v0' sb' =>
        have e := hAB x
        have e' := hBA x
        rw [ha,hb] at e e'
        have hu : u=u' := le_antisymm e.1 e'.1
        have hv : v=v' := le_antisymm e'.2 e.2
        subst u'; subst v'; rfl
  · rintro rfl
    have h := (I.unitIff a a).mpr (fun _ => ⟨le_rfl,le_rfl⟩)
    simp [sym,h]

theorem symSymmetric (I : Inclusion) (a b : IFS) : sym I a b = sym I b a := min_comm _ _

theorem symChain (I : Inclusion) (a b c : IFS) (hab : below a b) (hbc : below b c) :
    sym I a c ≤ sym I a b ∧ sym I a c ≤ sym I b c := by
  have hac : below a c := fun x => ⟨le_trans (hab x).1 (hbc x).1,le_trans (hbc x).2 (hab x).2⟩
  simp only [sym,(I.unitIff _ _).mpr hab,(I.unitIff _ _).mpr hbc,(I.unitIff _ _).mpr hac]
  rw [min_eq_right (I.range c a).2,min_eq_right (I.range b a).2,min_eq_right (I.range c b).2]
  exact I.chain a b c hab hbc

noncomputable def deficit (A B : Grade) : ℝ := max 0 (A.u-B.u) + max 0 (B.v-A.v)

theorem deficitBound (A B : Grade) : 0 ≤ deficit A B ∧ deficit A B ≤ 2 := by
  unfold deficit
  have ha : A.u ≤ 1 := by linarith [A.sumBound,A.v0]
  have hb : B.v ≤ 1 := by linarith [B.sumBound,B.u0]
  have hm : max 0 (A.u-B.u) ≤ 1 := max_le (by norm_num) (by linarith [B.u0])
  have hm' : max 0 (B.v-A.v) ≤ 1 := max_le (by norm_num) (by linarith [A.v0])
  exact ⟨add_nonneg (le_max_left _ _) (le_max_left _ _),by linarith⟩

theorem deficitZero (A B : Grade) : deficit A B = 0 ↔ A.u ≤ B.u ∧ B.v ≤ A.v := by
  unfold deficit
  constructor
  · intro h
    have h0 := le_max_left (0:ℝ) (A.u-B.u)
    have h1 := le_max_left (0:ℝ) (B.v-A.v)
    have h2 := le_max_right (0:ℝ) (A.u-B.u)
    have h3 := le_max_right (0:ℝ) (B.v-A.v)
    exact ⟨by linarith,by linarith⟩
  · intro h
    rw [max_eq_left (by linarith [h.1]),max_eq_left (by linarith [h.2])]
    norm_num

noncomputable def inc (a b : IFS) : ℝ :=
  1 - (deficit (a false) (b false) + deficit (a true) (b true))/4

noncomputable def model : Inclusion where
  score := inc
  range := by
    intro a b
    unfold inc
    have h0 := deficitBound (a false) (b false)
    have h1 := deficitBound (a true) (b true)
    exact ⟨by linarith [h0.2,h1.2],by linarith [h0.1,h1.1]⟩
  endpoints := by norm_num [inc,deficit,full,empty]
  unitIff := by
    intro a b
    unfold inc
    have h0 := (deficitBound (a false) (b false)).1
    have h1 := (deficitBound (a true) (b true)).1
    constructor
    · intro H x
      cases x
      · exact (deficitZero _ _).mp (by linarith)
      · exact (deficitZero _ _).mp (by linarith)
    · intro h
      rw [(deficitZero _ _).mpr (h false),(deficitZero _ _).mpr (h true)]
      norm_num
  chain := by
    intro a b c hab hbc
    have mono0 (x : Bool) : deficit (b x) (a x) ≤ deficit (c x) (a x) := by
      unfold deficit
      exact add_le_add (max_le_max le_rfl (by linarith [(hbc x).1]))
        (max_le_max le_rfl (by linarith [(hbc x).2]))
    have mono1 (x : Bool) : deficit (c x) (b x) ≤ deficit (c x) (a x) := by
      unfold deficit
      exact add_le_add (max_le_max le_rfl (by linarith [(hab x).1]))
        (max_le_max le_rfl (by linarith [(hab x).2]))
    unfold inc
    exact ⟨by linarith [mono0 false,mono0 true],by linarith [mono1 false,mono1 true]⟩

def crispA : IFS := fun x => if x then full x else empty x
def crispComplement : IFS := fun x => if x then empty x else full x

theorem crispCounterexample :
    (∀ x, ((crispA x).u=0 ∧ (crispA x).v=1) ∨ ((crispA x).u=1 ∧ (crispA x).v=0)) ∧
    (∀ x, (crispComplement x).u=(crispA x).v ∧ (crispComplement x).v=(crispA x).u) ∧
    sym model crispA crispComplement = 1/2 := by
  refine ⟨?_,?_,?_⟩
  · intro x; cases x <;> norm_num [crispA,empty,full]
  · intro x; cases x <;> norm_num [crispA,crispComplement,empty,full]
  · norm_num [sym,model,inc,deficit,crispA,crispComplement,empty,full]

#print axioms symUnit
#print axioms symSymmetric
#print axioms symChain
#print axioms model
#print axioms crispCounterexample
end LeanMathProofs.Range0851_0900.N0851
