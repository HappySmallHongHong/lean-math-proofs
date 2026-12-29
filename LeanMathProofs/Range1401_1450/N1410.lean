import Mathlib
namespace LeanMathProofs.Range1401_1450.N1410
def coverage {G : Type} [AddCommGroup G] [DecidableEq G] (S : List G) (g : G) : ℕ :=
  S.sublists.countP (fun t => decide (t.sum = g))
theorem coverage_append {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : List G) (z a : G) :
    coverage (S ++ [z]) (a+z) = coverage S (a+z) + coverage S a := by
  unfold coverage
  rw [List.sublists_concat,List.countP_append,List.countP_map]
  congr 1
  apply congrArg (fun p => S.sublists.countP p)
  funext t
  simp [Function.comp_def,List.sum_append]
theorem alternating_cover_multiplicity {G : Type} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (n j : ℕ) (_hcard : Fintype.card G = 2^n)
    (S : List G) (z a : G) (_hlen : S.length+1 = j+n)
    (h : ∀ g, coverage (S++[z]) g = 2^j) (m : ℕ) (hm : coverage S a = m) (k : ℕ) :
    coverage S (a+(2*k) • z) = m ∧
    coverage S (a+(2*k+1) • z) = 2^j-m := by
  have step (x : G) : coverage S (x+z) + coverage S x = 2^j := by
    rw [← coverage_append,h]
  induction k with
  | zero =>
    simp only [Nat.mul_zero,zero_nsmul,add_zero,zero_add,one_nsmul]
    exact ⟨hm, by have := step a; omega⟩
  | succ k ih =>
    have e : a+(2*(k+1)) • z = (a+(2*k+1) • z)+z := by
      rw [show 2*(k+1) = (2*k+1)+1 by omega,add_nsmul,one_nsmul,add_assoc]
    have e' : a+(2*(k+1)+1) • z = (a+(2*(k+1)) • z)+z := by
      rw [add_nsmul,one_nsmul,add_assoc]
    have he := step (a+(2*k+1) • z)
    rw [ih.2, ← e] at he
    have hold := step (a+(2*k) • z)
    rw [ih.1] at hold
    have hmle : m ≤ 2^j := by omega
    have hh : coverage S (a+(2*(k+1)) • z) = m := by omega
    refine ⟨hh,?_⟩
    rw [e']
    have hs := step (a+(2*(k+1)) • z)
    omega
#print axioms coverage_append
#print axioms alternating_cover_multiplicity
example : coverage ([1] : List (ZMod 2)) 1 = 1 := by decide
end LeanMathProofs.Range1401_1450.N1410
