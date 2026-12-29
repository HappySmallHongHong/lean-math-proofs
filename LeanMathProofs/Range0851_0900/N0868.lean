import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! Bennett, Quasigroup Identities and Mendelsohn Designs, Can. J. Math. 41
(1989), pp.341–368, p.343 https://doi.org/10.4153/CJM-1989-017-0.
Idempotent semisymmetric quasigroups correspond to cyclically ordered
triples in which each ordered distinct pair occurs once. -/
namespace LeanMathProofs.Range0851_0900.N0868
variable {Q : Type*}
structure IsMQ (op : Q→Q→Q) : Prop where
  nonempty : Nonempty Q
  idem : ∀ x, op x x=x
  semiL : ∀ x y, op x (op y x)=y
  semiR : ∀ x y, op (op x y) x=y

structure IsMTS (T : Q→Q→Q→Prop) : Prop where
  nonempty : Nonempty Q
  distinct : ∀ x y z, T x y z → x≠y ∧ y≠z ∧ z≠x
  rotate : ∀ x y z, T x y z → T y z x
  pair : ∀ x y, x≠y → ∃ z, T x y z ∧ ∀ z', T x y z' → z'=z

theorem left_solve {op : Q→Q→Q} (h : IsMQ op) (a b : Q) :
    ∃ x, op a x=b ∧ ∀ y, op a y=b → y=x := by
  refine ⟨op b a,h.semiL a b,?_⟩
  intro y hy
  rw [← hy,h.semiR]
theorem right_solve {op : Q→Q→Q} (h : IsMQ op) (a b : Q) :
    ∃ x, op x a=b ∧ ∀ y, op y a=b → y=x := by
  refine ⟨op a b,h.semiR a b,?_⟩
  intro y hy
  rw [← hy,h.semiL]
def triples (op : Q→Q→Q) (x y z : Q) : Prop := x≠y ∧ op x y=z

theorem from_quasigroup {op : Q→Q→Q} (h : IsMQ op) : IsMTS (triples op) := by
  have dist (x y : Q) (hn : x≠y) :
      y≠op x y ∧ op x y≠x := by
    constructor
    · intro he
      have hh := h.semiL y x
      rw [← he,h.idem] at hh
      exact hn hh.symm
    · intro he
      have hh := h.semiR x y
      rw [he,h.idem] at hh
      exact hn hh
  refine ⟨h.nonempty,?_,?_,?_⟩
  · rintro x y z ⟨hxy,rfl⟩
    exact ⟨hxy,dist x y hxy⟩
  · rintro x y z ⟨hxy,rfl⟩
    exact ⟨(dist x y hxy).1,h.semiL y x⟩
  · intro x y hn
    exact ⟨op x y,⟨hn,rfl⟩,fun z' hz => hz.2.symm⟩

noncomputable def operationOf {T : Q→Q→Q→Prop} (h : IsMTS T) (x y : Q) : Q := by
  classical
  exact if he : x=y then x else Classical.choose (h.pair x y he)

theorem operation_spec {T : Q→Q→Q→Prop} (h : IsMTS T) (x y : Q) (hn : x≠y) :
    T x y (operationOf h x y) := by
  classical
  unfold operationOf
  rw [dif_neg hn]
  exact (Classical.choose_spec (h.pair x y hn)).1

theorem operation_unique {T : Q→Q→Q→Prop} (h : IsMTS T) {x y z : Q}
    (ht : T x y z) : operationOf h x y=z := by
  classical
  have hn := (h.distinct x y z ht).1
  unfold operationOf
  rw [dif_neg hn]
  exact ((Classical.choose_spec (h.pair x y hn)).2 z ht).symm

theorem from_triples {T : Q→Q→Q→Prop} (h : IsMTS T) : IsMQ (operationOf h) := by
  classical
  have idem (x : Q) : operationOf h x x=x := by simp [operationOf]
  refine ⟨h.nonempty,idem,?_,?_⟩
  · intro x y
    by_cases he : x=y
    · subst y; simp [idem]
    · have ht := operation_spec h y x (Ne.symm he)
      exact operation_unique h (h.rotate y x _ ht)
  · intro x y
    by_cases he : x=y
    · subst y; simp [idem]
    · have ht := operation_spec h x y he
      exact operation_unique h (h.rotate y _ x (h.rotate x y _ ht))

theorem round_trip {T : Q→Q→Q→Prop} (h : IsMTS T) (x y z : Q) :
    triples (operationOf h) x y z ↔ T x y z := by
  constructor
  · rintro ⟨hn,rfl⟩
    exact operation_spec h x y hn
  · intro ht
    exact ⟨(h.distinct x y z ht).1,operation_unique h ht⟩

def mod7 (x y : Fin 7) : Fin 7 := ⟨(3*x.val+5*y.val)%7,by omega⟩
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 4096 in
theorem model : IsMQ mod7 where
  nonempty := ⟨0⟩
  idem := by unfold mod7; decide
  semiL := by unfold mod7; decide
  semiR := by unfold mod7; decide
theorem cyclic_model : IsMTS (triples mod7) := from_quasigroup model
theorem noncommutative : mod7 0 1 ≠ mod7 1 0 := by decide
#print axioms left_solve
#print axioms right_solve
#print axioms from_quasigroup
#print axioms from_triples
#print axioms round_trip
#print axioms model
#print axioms cyclic_model
#print axioms noncommutative
end LeanMathProofs.Range0851_0900.N0868
