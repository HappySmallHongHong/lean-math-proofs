import Mathlib
/-! JCMCC131-29 Theorem1.1[1] PDF p2. Degree-product upper
bound from an actual simple graph and an independent vertex set,
without maximum-independence or Hamiltonicity claims. -/
namespace LeanMathProofs.Range1801_1850.N1806
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def degree (adj : V → V → Bool) (v : V) := (Finset.univ.filter fun u => adj v u).card
def NK (adj : V → V → Bool) : Nat := ∏ v, degree adj v
theorem independent_degree (adj : V → V → Bool) (I : Finset V)
    (hI : ∀ v∈I, ∀ u∈I, adj v u=false) (v : V) (hv : v∈I) :
    degree adj v ≤ Fintype.card V-I.card := by
  unfold degree
  have hs : (Finset.univ.filter fun u => adj v u) ⊆ Finset.univ \ I := by
    intro u hu
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
    intro hi
    have hh := hI v hv u hi
    simp_all
  calc
    _ ≤ (Finset.univ \ I).card := Finset.card_le_card hs
    _ = _ := by rw [Finset.card_sdiff (Finset.subset_univ I),Finset.card_univ]
theorem product_bound (adj : V → V → Bool) (I : Finset V) (Δ : Nat)
    (hI : ∀ v∈I, ∀ u∈I, adj v u=false) (hΔ : ∀ v, degree adj v≤Δ) :
    NK adj ≤ (Fintype.card V-I.card)^I.card * Δ^(Fintype.card V-I.card) := by
  classical
  have h1 : ∏ v∈I, degree adj v ≤ ∏ _v∈I, (Fintype.card V-I.card) := by
    exact Finset.prod_le_prod' fun v hv => independent_degree adj I hI v hv
  have h2 : ∏ v∈(Finset.univ\I), degree adj v ≤ ∏ _v∈(Finset.univ\I : Finset V), Δ := by
    exact Finset.prod_le_prod' fun v _ => hΔ v
  unfold NK
  rw [← Finset.prod_sdiff (Finset.subset_univ I)]
  rw [Finset.prod_const] at h1 h2
  rw [Finset.card_sdiff (Finset.subset_univ I),Finset.card_univ] at h2
  simpa [mul_comm] using Nat.mul_le_mul h1 h2
def star (a b : Fin 4) : Bool := (a==0 && b != 0) || (b==0 && a != 0)
theorem witness : NK star = (4-3)^3*3^(4-3) := by decide
#print axioms LeanMathProofs.Range1801_1850.N1806.independent_degree
#print axioms LeanMathProofs.Range1801_1850.N1806.product_bound
#print axioms LeanMathProofs.Range1801_1850.N1806.witness
end LeanMathProofs.Range1801_1850.N1806
