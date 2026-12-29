import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Dittrich–Speroni di Fenizio, Chemical organization theory: towards a
theory of constructive dynamical systems, arXiv:q-bio/0501016, §2;
https://arxiv.org/pdf/q-bio/0501016 .
Finite abstract reaction network with multisets of reactants/products.
An organization is closed and admits a mass-maintaining flux strictly
positive on every enabled reaction and zero on all other reactions.
-/
namespace LeanMathProofs.Range0651_0700.N0693
open scoped BigOperators
structure Network (X R : Type*) where
  input : R → X → ℕ
  output : R → X → ℕ

def active {X R : Type*} (N : Network X R) (O : Set X) (r : R) : Prop :=
  ∀ x, 0 < N.input r x → x ∈ O

def closed {X R : Type*} (N : Network X R) (O : Set X) : Prop :=
  ∀ r, active N O r → ∀ x, 0 < N.output r x → x ∈ O

def balance {X R : Type*} [Fintype R] (N : Network X R) (v : R → ℝ) (x : X) : ℝ :=
  ∑ r, ((N.output r x : ℝ)-(N.input r x : ℝ))*v r

structure Organization {X R : Type*} [Fintype R] (N : Network X R) where
  species : Set X
  closure : closed N species
  flux : R → ℝ
  activePositive : ∀ r, active N species r → 0 < flux r
  inactiveZero : ∀ r, ¬ active N species r → flux r = 0
  maintains : ∀ x ∈ species, 0 ≤ balance N flux x

theorem noNetSink {X R : Type*} [Fintype R] (N : Network X R) (O : Organization N)
    (x : X) (hx : x ∈ O.species) (r : R) (hr : active N O.species r)
    (hdec : N.output r x < N.input r x) :
    ∃ q, active N O.species q ∧ N.input q x < N.output q x := by
  classical
  by_contra! h
  have nonpos (q : R) :
      ((N.output q x : ℝ)-(N.input q x : ℝ))*O.flux q ≤ 0 := by
    by_cases hq : active N O.species q
    · apply mul_nonpos_of_nonpos_of_nonneg
      · exact sub_nonpos.mpr (by exact_mod_cast h q hq)
      · exact (O.activePositive q hq).le
    · rw [O.inactiveZero q hq,mul_zero]
  have hr' : ((N.output r x : ℝ)-(N.input r x : ℝ))*O.flux r < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast hdec)) (O.activePositive r hr)
  have hsum := Finset.sum_lt_sum (fun q (_ : q ∈ (Finset.univ : Finset R)) => nonpos q)
    ⟨r,Finset.mem_univ r,hr'⟩
  have hb := O.maintains x hx
  unfold balance at hb
  simp at hsum
  linarith

def network : Network Bool Bool where
  input r x := if r = x then 1 else 0
  output r x := if r ≠ x then 1 else 0

noncomputable def model : Organization network where
  species := Set.univ
  closure := by intro r hr x hx; exact Set.mem_univ _
  flux := fun _ => 1
  activePositive := by intros; norm_num
  inactiveZero := by
    intro r hr
    exact False.elim (hr (by intro x _; trivial))
  maintains := by
    intro x hx
    unfold balance
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    cases x <;> norm_num [network]

theorem properSingletonNotClosed : ¬ closed network {true} := by
  intro h
  have ha : active network {true} true := by
    intro x hx
    cases x <;> simp [network] at hx ⊢
  have hn := h true ha false (by decide)
  exact Bool.noConfusion hn
#print axioms noNetSink
#print axioms model
#print axioms properSingletonNotClosed
end LeanMathProofs.Range0651_0700.N0693
