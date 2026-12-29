import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0788
structure IBS (α : Type*) where
  j : α→α→α
  m : α→α→α
  n : α→α
  zero : α
  one : α
  j_idem : ∀ x, j x x=x
  j_comm : ∀ x y, j x y=j y x
  j_assoc : ∀ x y z, j x (j y z)=j (j x y) z
  invol : ∀ x, n (n x)=x
  m_def : ∀ x y, m x y=n (j (n x) (n y))
  weak : ∀ x y, m x (j (n x) y)=m x y
  j_zero : ∀ x, j zero x=x
  one_def : one=n zero
variable {α : Type*} (A : IBS α)
theorem m_idem (x : α) : A.m x x=x := by rw [A.m_def,A.j_idem,A.invol]
theorem m_comm (x y : α) : A.m x y=A.m y x := by rw [A.m_def,A.m_def,A.j_comm]
theorem m_assoc (x y z : α) : A.m x (A.m y z)=A.m (A.m x y) z := by
  simp only [A.m_def,A.invol,A.j_assoc]
theorem demorgan (x y : α) : A.n (A.m x y)=A.j (A.n x) (A.n y) := by rw [A.m_def,A.invol]
theorem m_one (x : α) : A.m A.one x=x := by
  rw [A.one_def,A.m_def,A.invol,A.j_zero,A.invol]
theorem dual_weak (x y : α) : A.j x (A.m (A.n x) y)=A.j x y := by
  have h := congrArg A.n (A.weak (A.n x) (A.n y))
  simp only [demorgan,A.invol] at h
  rw [A.m_def,A.invol]
  exact h
/-- Weak Kleene algebra: 0 false, 1 true, 2 infectious unknown. -/
def neg3 (x : Fin 3) : Fin 3 := if x=0 then 1 else if x=1 then 0 else 2
def join3 (x y : Fin 3) : Fin 3 := if x=2 ∨ y=2 then 2 else max x y
def meet3 (x y : Fin 3) : Fin 3 := neg3 (join3 (neg3 x) (neg3 y))
def model : IBS (Fin 3) where
  j := join3
  m := meet3
  n := neg3
  zero := 0
  one := 1
  j_idem := by decide +kernel
  j_comm := by decide +kernel
  j_assoc := by decide +kernel
  invol := by decide +kernel
  m_def := by intro x y; rfl
  weak := by decide +kernel
  j_zero := by decide +kernel
  one_def := by decide
theorem fails_absorption : model.m 0 (model.j 0 2) ≠ 0 := by decide
#print axioms m_idem
#print axioms m_comm
#print axioms m_assoc
#print axioms demorgan
#print axioms m_one
#print axioms dual_weak
#print axioms model
#print axioms fails_absorption
end LeanMathProofs.Range0751_0800.N0788
