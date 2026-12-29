import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace LeanMathProofs.Range0251_0300.N0294
-- Each marble has a residue r and a block q; label = n*q+r+1.
abbrev Marble (n m : ℕ) := Fin n × Fin m
def label {n m : ℕ} (a : Marble n m) := n*a.2.val+a.1.val+1
theorem label_bounds {n m : ℕ} (a : Marble n m) : 1≤label a ∧ label a≤n*m := by
  unfold label
  have h:=Nat.mul_le_mul_left n (show a.2.val+1≤m from a.2.isLt)
  rw [Nat.mul_add] at h
  omega
theorem label_injective {n m : ℕ} (hn : 0<n) :
    Function.Injective (@label n m) := by
  intro a b h
  have hmod : (n*a.2.val+a.1.val)%n=(n*b.2.val+b.1.val)%n := by
    unfold label at h
    exact congrArg (fun x : ℕ => x%n) (Nat.add_right_cancel h)
  simp [Nat.add_mod, Nat.mod_eq_of_lt a.1.isLt,Nat.mod_eq_of_lt b.1.isLt] at hmod
  have hr:a.1=b.1 := Fin.ext hmod
  have he:n*a.2.val=n*b.2.val := by unfold label at h; omega
  exact Prod.ext hr (Fin.ext (Nat.eq_of_mul_eq_mul_left hn he))
theorem label_surjective {n m t : ℕ} (hn : 0<n) (ht : 1≤t) (ht' : t≤n*m) :
    ∃ a : Marble n m, label a=t := by
  let x := t-1
  have hx : x<n*m := by omega
  have hq : x/n<m := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.mul_comm] using hx)
  refine ⟨(⟨x%n,Nat.mod_lt _ hn⟩,⟨x/n,hq⟩),?_⟩
  unfold label
  have he := Nat.mod_add_div x n
  dsimp [x] at *
  omega
def favorable (n m : ℕ) := {p : Marble n m × Marble n m // p.1.1=p.2.1}
def encode (n m : ℕ) : favorable n m ≃ Fin n × Fin m × Fin m where
  toFun p := (p.val.1.1,p.val.1.2,p.val.2.2)
  invFun q := ⟨((q.1,q.2.1),(q.1,q.2.2)),rfl⟩
  left_inv p := by
    obtain ⟨⟨⟨r,x⟩,⟨s,y⟩⟩,h⟩ := p
    simp only at h
    subst s
    rfl
  right_inv _ := rfl
noncomputable instance (n m : ℕ) : Fintype (favorable n m) :=
  Fintype.ofEquiv _ (encode n m).symm
theorem favorable_count (n m : ℕ) : Fintype.card (favorable n m)=n*m*m := by
  rw [Fintype.card_congr (encode n m)]
  simp [Nat.mul_assoc]
theorem equivalence_of_events {n m : ℕ} (a b : Marble n m) (S : ℤ) :
    (n:ℤ) ∣ (S-label a)-(S-label b) ↔ a.1=b.1 := by
  rw [show (S-(label a:ℤ))-(S-(label b:ℤ)) = label b-label a by ring]
  unfold label
  push_cast
  constructor
  · rintro ⟨k,hk⟩
    have h : ((b.1.val:ℤ)-(a.1.val:ℤ))=n*(k+a.2.val-b.2.val) := by
      linear_combination hk
    have hdvd : (n:ℤ) ∣ (b.1.val:ℤ)-(a.1.val:ℤ) := ⟨_,h⟩
    have hr : (b.1.val:ℤ) < n := by exact_mod_cast b.1.isLt
    have hs : (a.1.val:ℤ) < n := by exact_mod_cast a.1.isLt
    by_cases hle : a.1.val ≤ b.1.val
    · have hz : (b.1.val:ℤ)-(a.1.val:ℤ)=0 :=
        Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hdvd
      exact Fin.ext (by omega)
    · have hdvd' : (n:ℤ) ∣ (a.1.val:ℤ)-(b.1.val:ℤ) := by
        rw [show (a.1.val:ℤ)-(b.1.val:ℤ) = -((b.1.val:ℤ)-(a.1.val:ℤ)) by ring]
        obtain ⟨q,hq⟩ := hdvd
        exact ⟨-q, by rw [hq]; ring⟩
      have hz : (a.1.val:ℤ)-(b.1.val:ℤ)=0 :=
        Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hdvd'
      exact Fin.ext (by omega)
  · intro h
    have he:a.1.val=b.1.val := congrArg Fin.val h
    refine ⟨(b.2.val:ℤ)-a.2.val,?_⟩
    rw [he]
    ring
theorem probability (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    (Fintype.card (favorable n m):ℚ)/(Fintype.card (Marble n m × Marble n m):ℚ)=1/(n:ℚ) := by
  rw [favorable_count]
  simp [Marble]
  have hn' : (n:ℚ)≠0 := by positivity
  have hm' : (m:ℚ)≠0 := by positivity
  field_simp
  ring
end LeanMathProofs.Range0251_0300.N0294
#print axioms LeanMathProofs.Range0251_0300.N0294.label_bounds
#print axioms LeanMathProofs.Range0251_0300.N0294.label_injective
#print axioms LeanMathProofs.Range0251_0300.N0294.equivalence_of_events
#print axioms LeanMathProofs.Range0251_0300.N0294.favorable_count
#print axioms LeanMathProofs.Range0251_0300.N0294.probability

#print axioms LeanMathProofs.Range0251_0300.N0294.label_surjective
