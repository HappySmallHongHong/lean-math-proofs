import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0634
open Finset
def triples : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 8).product ((Icc 1 8).product (Icc 1 8))).filter
    (fun p => p.1*p.2.1*p.2.2≤8)
def quadruples : Finset (ℕ × ℕ × ℕ × ℕ) :=
  triples.image (fun p => (p.1,p.2.1,p.2.2,p.1*p.2.1*p.2.2))
theorem mem_quadruples (a b c d : ℕ) :
    (a,b,c,d) ∈ quadruples ↔ 0<a ∧ 0<b ∧ 0<c ∧ d≤8 ∧ a*b*c=d := by
  simp [quadruples,triples]
  constructor
  · omega
  · rintro ⟨ha,hb,hc,hd,he⟩
    have hbc : 1≤b*c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hac : 1≤a*c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hab : 1≤a*b := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : a≤a*b*c := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left a hbc
    have h2 : b≤a*b*c := by
      calc b≤b*(a*c) := by simpa using Nat.mul_le_mul_left b hac
           _=a*b*c := by ring
    have h3 : c≤a*b*c := by simpa using Nat.mul_le_mul_right c hab
    omega
lemma count_triples : triples.card=38 := by decide
theorem solution : quadruples.card=38 := by
  rw [quadruples,Finset.card_image_of_injective _]
  · exact count_triples
  · intro a b h
    exact Prod.ext (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.1) h)
      (Prod.ext (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) h)
         (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) h))
#print axioms mem_quadruples
#print axioms solution
end LeanMathProofs.Range0601_0650.N0634
