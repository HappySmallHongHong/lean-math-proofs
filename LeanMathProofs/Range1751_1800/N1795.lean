import Mathlib
/-! JCMCC131-03 Theorem 3.1 PDF p7. Perfect flower's alternating
blossom and path membership propagation, conditional on maximum
independent set containing exactly one endpoint of each matching edge
(source Lemma 2.5). -/
namespace LeanMathProofs.Range1751_1800.N1795
theorem blossom_base (c : Nat → Bool) (r : Nat) (_hr : 0<r)
    (hadj : ∀ i<2*r, c i = true → c (i+1) = false)
    (hmatch : ∀ i<r, c (2*i+2) = !c (2*i+1))
    (hclose : c (2*r) = true → c 0 = false) : c 0 = false := by
  by_contra h
  have h0 : c 0 = true := by cases hC : c 0 <;> simp_all
  have hp : ∀ i≤r, c (2*i)=true := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      intro hi
      have hc := ih (by omega)
      have hn := hadj (2*i) (by omega) hc
      rw [show 2*(i+1)=2*i+2 by omega,hmatch i (by omega),hn]; rfl
  exact h (hclose (hp r le_rfl))
theorem path_odds (p : Nat → Bool) (k : Nat) (h0 : p 0 = false)
    (hmatch : ∀ i≤k, p (2*i+1) = !p (2*i))
    (hadj : ∀ i<k, p (2*i+1)=true → p (2*i+2)=false) :
    ∀ i≤k, p (2*i+1)=true := by
  intro i
  induction i with
  | zero => intro hi; rw [hmatch 0 hi,h0];rfl
  | succ i ih =>
    intro hi
    have hc := ih (by omega)
    have hn := hadj i (by omega) hc
    rw [hmatch (i+1) hi,show 2*(i+1)=2*i+2 by omega,hn];rfl
theorem triangle_path_witness : ∃ (c p : Nat → Bool), c 0=p 0 ∧ c 0=false ∧ c 1=false ∧ c 2=true ∧ p 1=true ∧ p 3=true := by
  refine ⟨fun i => i==2,fun i => i%2==1,?_⟩;decide
def flowerEdges : List (Nat × Nat) := [(0,1),(1,2),(0,2),(0,3),(3,4),(4,5)]
def independent (m : Nat) : Bool := flowerEdges.all fun e => !(m.testBit e.1 && m.testBit e.2)
def cardinal (m : Nat) := ((List.range 6).filter m.testBit).length
def maxSets := (List.range 64).filter fun m => independent m && cardinal m == 3
theorem actual_flower : ((List.range 64).filter fun m => independent m && cardinal m > 3)=[] ∧
    maxSets=[42,44] ∧ maxSets.all (fun m => m.testBit 3 && m.testBit 5)=true := by decide
#print axioms LeanMathProofs.Range1751_1800.N1795.blossom_base
#print axioms LeanMathProofs.Range1751_1800.N1795.path_odds
#print axioms LeanMathProofs.Range1751_1800.N1795.triangle_path_witness
#print axioms LeanMathProofs.Range1751_1800.N1795.actual_flower
end LeanMathProofs.Range1751_1800.N1795
