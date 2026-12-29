import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://link.springer.com/article/10.1186/s13663-015-0367-5 (Definition 2.3).
Menger probabilistic metric specialized to the continuous min t-norm.
CDF left continuity is expressed as left approximation in order; prove unique limit.
-/
namespace LeanMathProofs.Range0251_0300.N0256
structure MM (α : Type) where
  F : α→α→ℝ→ℝ
  range : ∀ x y t,0≤F x y t∧F x y t≤1
  mono : ∀ x y t s,t≤s→F x y t≤F x y s
  zero : ∀ x y,F x y 0=0
  leftApprox : ∀ x y t q,q<F x y t→∃ r,r<t∧q<F x y r
  supOne : ∀ x y q,q<1→∃ t,q<F x y t
  sep : ∀ x y,(∀ t,0<t→F x y t=1)↔x=y
  symm : ∀ x y t,F x y t=F y x t
  tri : ∀ x y z t s,0≤t→0≤s→min (F x y t) (F y z s)≤F x z (t+s)
def conv {α} (M : MM α) (u : Nat→α) (x : α) :=
  ∀ t q : ℝ,0<t→q<1→∃ N,∀ n,N≤n→q<M.F (u n) x t
theorem uniqueLimit {α} (M : MM α) (u : Nat→α) (x y : α) (hx:conv M u x) (hy:conv M u y) :
    x=y := by
  apply (M.sep x y).mp
  intro t ht
  apply le_antisymm (M.range x y t).2
  apply le_of_forall_lt
  intro q hq
  obtain ⟨N,hN⟩:=hx (t/2) q (by linarith) hq
  obtain ⟨K,hK⟩:=hy (t/2) q (by linarith) hq
  have h₁:=hN (max N K) (Nat.le_max_left _ _)
  have h₂:=hK (max N K) (Nat.le_max_right _ _)
  rw [M.symm (u (max N K)) x] at h₁
  have hm : q<min (M.F x (u (max N K)) (t/2)) (M.F (u (max N K)) y (t/2)) := lt_min h₁ h₂
  have h:=M.tri x (u (max N K)) y (t/2) (t/2) (by linarith) (by linarith)
  rw [show t/2+t/2=t by linarith] at h
  exact lt_of_lt_of_le hm h
def d (x y : Bool) : ℝ := if x=y then 0 else 1
noncomputable def stepCDF (x y : Bool) (t : ℝ) : ℝ := if d x y<t then 1 else 0
def dTri (x y z : Bool) : Prop := d x z≤d x y+d y z
theorem ordinaryTri (x y z : Bool) : dTri x y z := by cases x <;> cases y <;> cases z <;> norm_num [dTri,d]
theorem dNonneg (x y : Bool) : 0≤d x y := by unfold d; split <;> norm_num
noncomputable def witness : MM Bool where
  F := stepCDF
  range := by intro x y t; unfold stepCDF; split <;> norm_num
  mono := by
    intro x y t s h
    by_cases ht:d x y<t
    · simp [stepCDF,ht,lt_of_lt_of_le ht h]
    · unfold stepCDF; rw [if_neg ht]; split <;> norm_num
  zero := by intro x y; simp [stepCDF,not_lt.mpr (dNonneg x y)]
  leftApprox := by
    intro x y t q h
    by_cases ht:d x y<t
    · let r:ℝ:=(d x y+t)/2
      refine ⟨r,by dsimp [r]; linarith,?_⟩
      have hr:d x y<r:=by dsimp [r]; linarith
      simpa [stepCDF,hr,ht] using h
    · have hq:q<0:=by simpa [stepCDF,ht] using h
      refine ⟨t-1,by linarith,?_⟩
      unfold stepCDF; split <;> linarith
  supOne := by intro x y q h; exact ⟨d x y+1,by simp [stepCDF,h]⟩
  sep := by
    intro x y
    constructor
    · intro h
      by_cases he:x=y
      · exact he
      · have hh:=h (1/2) (by norm_num); norm_num [stepCDF,d,he] at hh
    · intro h t ht; subst y; simp [stepCDF,d,ht]
  symm := by
    intro x y t
    have h : d x y=d y x := by unfold d; simp [eq_comm]
    simp [stepCDF,h]
  tri := by
    intro x y z t s ht hs
    have hd:=ordinaryTri x y z
    unfold dTri at hd
    by_cases h1:d x y<t <;> by_cases h2:d y z<s
    · have h3:d x z<t+s:=by linarith
      simp [stepCDF,h1,h2,h3]
    · simp [stepCDF,h1,h2]; split <;> norm_num
    · simp [stepCDF,h1,h2]; split <;> norm_num
    · simp [stepCDF,h1,h2]; split <;> norm_num
#print axioms uniqueLimit
#print axioms witness
end LeanMathProofs.Range0251_0300.N0256
