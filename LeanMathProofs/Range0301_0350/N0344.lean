import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
/-!
# CIMC 2024 B2(d)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html
Errol runs/jogs/walks r,j,w positive integral km at speeds 12,8,4
respectively in 5 hours. Multiplying time equation by 24 yields
2r+3j+6w=120. Necessarily j=2k; then r=60-3k-3w>0 iff k+w≤19,
with positive k,w. The finite index pairs below are exactly the
valid choices, and the mapping to (r,j,w) is injective.
-/
namespace LeanMathProofs.Range0301_0350.N0344
def feasible (r j w : ℕ) : Prop := 0<r ∧ 0<j ∧ 0<w ∧ 2*r+3*j+6*w=120
def indices : Finset (ℕ×ℕ) :=
  ((Finset.range 19) ×ˢ (Finset.range 19)).filter fun p =>
    0<p.1 ∧ 0<p.2 ∧ p.1+p.2≤19

theorem classification (r j w : ℕ) :
    feasible r j w ↔ ∃ k : ℕ, (k,w)∈indices ∧ j=2*k ∧ r=60-3*k-3*w := by
  constructor
  · rintro ⟨hr,hj,hw,he⟩
    refine ⟨j/2,?_,by omega,by omega⟩
    simp [indices]
    omega
  · rintro ⟨k,hk,hj,hr⟩
    simp [indices] at hk
    unfold feasible
    omega

def solutions : Finset (ℕ×ℕ×ℕ) :=
  indices.image fun p => (60-3*p.1-3*p.2,2*p.1,p.2)
theorem solution_spec (r j w : ℕ) :
    (r,j,w)∈solutions ↔ feasible r j w := by
  rw [solutions,Finset.mem_image,classification]
  constructor
  · rintro ⟨⟨k,w'⟩,hk,he⟩
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨hr,hj,hw⟩
    subst w'
    exact ⟨k,hk,hj.symm,hr.symm⟩
  · rintro ⟨k,hk,hj,hr⟩
    refine ⟨(k,w),hk,?_⟩
    simp [hj,hr]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem count : solutions.card=171 := by decide
#print axioms classification
#print axioms solution_spec
#print axioms count
end LeanMathProofs.Range0301_0350.N0344
