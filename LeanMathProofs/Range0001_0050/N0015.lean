import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Euclid 2026, question 8(b): classifying perimeters of obtuse integral triangles

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html

Restatement: classify the positive integers k such that exactly 100 congruence classes
of obtuse triangles have positive integral side lengths, perimeter 3k, and a side k.

By SSS, a congruence class is represented uniquely by its nondecreasing side triple.
For positive sorted sides a ≤ b ≤ c, the strict triangle inequality is c<a+b
and the obtuse condition, by the cosine rule, is a²+b²<c².
The proof establishes an explicit bijection between the valid triples and
the integers t satisfying k/4<t<k/2. Counting that interval gives the answer.
-/
open Finset
namespace LeanMathProofs.Range0001_0050.N0015

abbrev Triple := ℕ × ℕ × ℕ

def valid (k : ℕ) (p : Triple) : Prop :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ (a=k ∨ b=k ∨ c=k) ∧
    a+b+c=3*k ∧ c<a+b ∧ a^2+b^2<c^2

instance (k : ℕ) (p : Triple) : Decidable (valid k p) := by
  unfold valid
  infer_instance

def triangles (k : ℕ) : Finset Triple :=
  ((Icc 1 (3*k)).product ((Icc 1 (3*k)).product (Icc 1 (3*k)))).filter (valid k)

lemma mem_triangles_iff (k : ℕ) (p : Triple) :
    p ∈ triangles k ↔ valid k p := by
  constructor
  · intro hp
    exact (mem_filter.mp hp).2
  · intro hp
    apply mem_filter.mpr
    refine ⟨?_, hp⟩
    rcases p with ⟨a,b,c⟩
    unfold valid at hp
    dsimp at hp
    rcases hp with ⟨ha,hab,hbc,hs,hsum,htri,hobt⟩
    simp only [product_eq_sprod,mem_product,mem_Icc]
    omega

def parameters (k : ℕ) : Finset ℕ := Icc (k/4+1) ((k-1)/2)

lemma mem_parameters_iff {k t : ℕ} (hk : 0 < k) :
    t ∈ parameters k ↔ k < 4*t ∧ 2*t < k := by
  simp only [parameters, mem_Icc]
  omega

def sides (k t : ℕ) : Triple := (k-t,k,k+t)
def param (k : ℕ) (p : Triple) : ℕ := p.2.2-k

lemma sides_valid {k t : ℕ} (hk : 0 < k) (ht : t ∈ parameters k) :
    sides k t ∈ triangles k := by
  obtain ⟨hlo,hhi⟩ := (mem_parameters_iff hk).mp ht
  apply (mem_triangles_iff k (sides k t)).mpr
  simp only [valid,sides]
  refine ⟨by omega, by omega, by omega, Or.inr (Or.inl trivial), by omega, by omega, ?_⟩
  have ht_le : t ≤ k := by omega
  have hloZ : (k:ℤ) < 4*(t:ℤ) := by exact_mod_cast hlo
  have hp : (0 : ℤ) < (k:ℤ)*(4*(t:ℤ)-(k:ℤ)) := by
    apply mul_pos
    · exact_mod_cast hk
    · omega
  have hsq : ((k-t:ℕ):ℤ)^2 + (k:ℤ)^2 < ((k+t:ℕ):ℤ)^2 := by
    push_cast [Nat.cast_sub ht_le]
    nlinarith
  exact_mod_cast hsq

lemma classify {k : ℕ} (hk : 0 < k) {p : Triple} (hp : p ∈ triangles k) :
    param k p ∈ parameters k ∧ sides k (param k p) = p := by
  have hv := (mem_triangles_iff k p).mp hp
  rcases p with ⟨a,b,c⟩
  unfold valid at hv
  dsimp at hv
  rcases hv with ⟨ha,hab,hbc,hside,hsum,htri,hobt⟩
  have hb : b = k := by rcases hside with h|h|h <;> omega
  let t := c-k
  have hct : c = k+t := by dsimp [t]; omega
  have hat : a = k-t := by dsimp [t]; omega
  have ht_le : t ≤ k := by dsimp [t]; omega
  have hhi : 2*t < k := by dsimp [t]; omega
  have hobtZ : (a:ℤ)^2 + (b:ℤ)^2 < (c:ℤ)^2 := by exact_mod_cast hobt
  have hobt2 : ((k:ℤ)-(t:ℤ))^2+(k:ℤ)^2<((k:ℤ)+(t:ℤ))^2 := by
    rw [hat,hb,hct] at hobtZ
    push_cast [Nat.cast_sub ht_le] at hobtZ
    exact hobtZ
  have hlo : k < 4*t := by
    by_contra! hnot
    have hnZ : 4*(t:ℤ) ≤ (k:ℤ) := by exact_mod_cast hnot
    have hn : (0:ℤ) ≤ (k:ℤ)*((k:ℤ)-4*(t:ℤ)) :=
      mul_nonneg (by positivity) (by omega)
    nlinarith
  constructor
  · exact (mem_parameters_iff hk).mpr ⟨hlo,hhi⟩
  · simp only [param,sides]
    change (k-t,k,k+t) = (a,b,c)
    exact Prod.ext hat.symm (Prod.ext hb.symm hct.symm)

lemma card_triangles (k : ℕ) (hk : 0 < k) :
    (triangles k).card = (k-1)/2 + 1 - (k/4+1) := by
  have h : (parameters k).card = (triangles k).card := by
    refine card_bij' (fun t _ => sides k t) (fun p _ => param k p)
      (fun t ht => sides_valid hk ht) (fun p hp => (classify hk hp).1)
      ?_ (fun p hp => (classify hk hp).2)
    intro t ht
    simp [param,sides]
  rw [← h, parameters, Nat.card_Icc]

theorem solution (k : ℕ) (hk : 0 < k) :
    (triangles k).card = 100 ↔ k=399 ∨ k=401 ∨ k=402 ∨ k=404 := by
  rw [card_triangles k hk]
  omega

#print axioms solution
end LeanMathProofs.Range0001_0050.N0015
