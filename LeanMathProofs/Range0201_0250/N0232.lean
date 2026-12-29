import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open scoped BigOperators
namespace LeanMathProofs.Range0201_0250.N0232
-- Positions labeled modulo 1001; taking a ball from i to i+1.
abbrev State := ZMod 1001 → ℕ
def initial : State := fun i => i.val+1
def final : State := fun _ => 501
def weight (a : State) : ZMod 1001 := ∑ i, i*(a i : ZMod 1001)
def Move (a b : State) : Prop := ∃ i : ZMod 1001,
  0<a i ∧ ∀ j, b j + (if j=i then 1 else 0) =
    a j + (if j=i+1 then 1 else 0)
inductive Moves : ℕ → State → State → Prop
| zero (a) : Moves 0 a a
| succ {n a b c} : Moves n a b → Move b c → Moves (n+1) a c

private theorem move_weight {a b : State} (h : Move a b) :
    weight b = weight a + 1 := by
  obtain ⟨i, _, h⟩ := h
  have hw : ∀ j : ZMod 1001, j * (b j : ZMod 1001) + (if j=i then j else 0) =
    j * (a j : ZMod 1001) + (if j=i+1 then j else 0) := by
    intro j
    have hh := congrArg (fun x : ℕ => (x : ZMod 1001)) (h j)
    push_cast at hh
    have hh' : (b j : ZMod 1001) + (if j=i then 1 else 0) =
      (a j : ZMod 1001) + (if j=i+1 then 1 else 0) := by
      exact hh
    have hh'' := congrArg (fun x : ZMod 1001 => j*x) hh'
    simpa [mul_add, mul_ite] using hh''
  have hs : (∑ j : ZMod 1001, (j*(b j : ZMod 1001) + (if j=i then j else 0))) =
      ∑ j : ZMod 1001, (j*(a j : ZMod 1001) + (if j=i+1 then j else 0)) :=
    Finset.sum_congr rfl (fun j _ => hw j)
  simp [Finset.sum_add_distrib, weight] at hs
  unfold weight
  linear_combination hs
theorem moves_weight {n : ℕ} {a b : State} (h : Moves n a b) :
    weight b = weight a + n := by
  induction h with
  | zero a => simp
  | succ h₁ h₂ ih =>
    rw [move_weight h₂, ih, Nat.cast_succ]
    ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem equal_weights : weight initial = weight final := by decide +kernel
theorem divisible_moves {n : ℕ} (h : Moves n initial final) : 1001 ∣ n := by
  have h' := moves_weight h
  rw [equal_weights] at h'
  have hn : (n : ZMod 1001)=0 := by linear_combination -h'
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd n 1001).mp hn
def mass (a : State) : ℕ := ∑ i, a i
private theorem move_mass {a b : State} (h : Move a b) : mass b = mass a := by
  obtain ⟨i, _, h⟩ := h
  have hs : (∑ j : ZMod 1001, (b j + (if j=i then 1 else 0))) =
      ∑ j : ZMod 1001, (a j + (if j=i+1 then 1 else 0)) :=
    Finset.sum_congr rfl (fun j _ => h j)
  simp [Finset.sum_add_distrib] at hs
  unfold mass
  omega
theorem mass_preserved {n : ℕ} {a b : State} (h : Moves n a b) :
    mass b = mass a := by
  induction h with
  | zero a => rfl
  | succ h₁ h₂ ih => exact (move_mass h₂).trans ih
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem initial_mass : mass initial = 501501 := by decide +kernel
theorem finish {n : ℕ} {a : State} (hm : Moves n initial a)
    (he : ∀ i j, a i = a j) : 1001∣n := by
  have hsum := mass_preserved hm
  have ha : a = fun _ => a 0 := funext (fun i => he i 0)
  rw [initial_mass,ha] at hsum
  simp [mass] at hsum
  have h0 : a 0=501 := by omega
  rw [ha,h0] at hm
  exact divisible_moves hm
end LeanMathProofs.Range0201_0250.N0232
#print axioms LeanMathProofs.Range0201_0250.N0232.moves_weight
#print axioms LeanMathProofs.Range0201_0250.N0232.divisible_moves

#print axioms LeanMathProofs.Range0201_0250.N0232.mass_preserved
#print axioms LeanMathProofs.Range0201_0250.N0232.finish
