import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
/-! Generalizing blocking semiovals in finite projective planes,
https://arxiv.org/abs/2507.05037, Definitions 2.1–2.2 and the minimality
observation. Complete projective-plane incidence assumptions, blocking
and unique tangent. Concrete PG(2,3) vertexless triangle. -/
namespace LeanMathProofs.Range0801_0850.N0808
variable {P L : Type*} (I : P → L → Prop)

def Collinear (p q r : P) := ∃ l, I p l ∧ I q l ∧ I r l
structure IsProjectivePlane : Prop where
  join : ∀ p q : P, p≠q → ∃ l, I p l ∧ I q l ∧ ∀ m, I p m → I q m → m=l
  meet : ∀ l m : L, l≠m → ∃ p, I p l ∧ I p m ∧ ∀ q, I q l → I q m → q=p
  quadrangle : ∃ a b c d : P, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
    ¬ Collinear I a b c ∧ ¬ Collinear I a b d ∧ ¬ Collinear I a c d ∧ ¬ Collinear I b c d

def Tangent (S : Set P) (p : P) (l : L) : Prop :=
  I p l ∧ ∀ q, q∈S → I q l → q=p

def IsBlocking (S : Set P) : Prop :=
  ∀ l, (∃ p, p∈S ∧ I p l) ∧ (∃ p, p∉S ∧ I p l)

structure IsBlockingSemioval (S : Set P) : Prop where
  plane : IsProjectivePlane I
  nonempty : S.Nonempty
  blocking : IsBlocking I S
  tangent : ∀ p∈S, ∃ l, Tangent I S p l ∧
    ∀ m, Tangent I S p m → m=l

theorem minimal (S T : Set P) (h : IsBlockingSemioval I S)
    (hsub : T⊆S) (hneq : T≠S) : ¬ IsBlocking I T := by
  classical
  intro ht
  have hmissing : ∃ p, p∈S ∧ p∉T := by
    by_contra! h
    exact hneq (Set.Subset.antisymm hsub h)
  obtain ⟨p,hp,hpt⟩ := hmissing
  obtain ⟨l,hl,_⟩ := h.tangent p hp
  obtain ⟨q,hq,hql⟩ := (ht l).1
  exact hpt (hl.2 q (hsub hq) hql ▸ hq)

-- Normalized representatives of 1-dimensional subspaces of F_3^3:
-- (1,a,b), (0,1,b), (0,0,1); lines represented by the same triples.
def coord (p : Fin 13) : ℕ × ℕ × ℕ :=
  if p.val<9 then (1,p.val/3,p.val%3)
  else if p.val<12 then (0,1,p.val-9) else (0,0,1)
def modelI (p l : Fin 13) : Prop :=
  ((coord p).1*(coord l).1+(coord p).2.1*(coord l).2.1+
    (coord p).2.2*(coord l).2.2)%3=0
def vertexless (p : Fin 13) : Prop :=
  ((coord p).1=0 ∧ (coord p).2.1≠0 ∧ (coord p).2.2≠0) ∨
  ((coord p).1≠0 ∧ (coord p).2.1=0 ∧ (coord p).2.2≠0) ∨
  ((coord p).1≠0 ∧ (coord p).2.1≠0 ∧ (coord p).2.2=0)
def modelS : Set (Fin 13) := {p | vertexless p}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 10000 in
theorem projective_model : IsProjectivePlane modelI where
  join := by unfold modelI coord; decide
  meet := by unfold modelI coord; decide
  quadrangle := by
    refine ⟨0,9,12,4,?_⟩
    unfold Collinear modelI coord
    decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 10000 in
theorem model : IsBlockingSemioval modelI modelS where
  plane := projective_model
  nonempty := ⟨1,by unfold modelS vertexless coord; decide⟩
  blocking := by unfold IsBlocking modelS vertexless modelI coord; simp only [Set.mem_setOf_eq]; decide
  tangent := by unfold Tangent modelS vertexless modelI coord; simp only [Set.mem_setOf_eq]; decide

theorem nonoval : ∃ a b c : Fin 13, a≠b ∧ a≠c ∧ b≠c ∧
    a∈modelS ∧ b∈modelS ∧ c∈modelS ∧ Collinear modelI a b c := by
  -- At q=3 each triangle side has only two points left: this model is
  -- nevertheless a blocking semioval of six points. Three points on a
  -- non-side line can be collinear.
  unfold modelS vertexless Collinear modelI coord
  simp only [Set.mem_setOf_eq]
  decide
#print axioms minimal
#print axioms projective_model
#print axioms model
#print axioms nonoval
end LeanMathProofs.Range0801_0850.N0808
