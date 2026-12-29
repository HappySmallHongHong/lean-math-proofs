import Mathlib.Tactic
namespace LeanMathProofs.Range1301_1350.N1344
-- INTEGERS 26 (2026), A96, Lemma 3.
theorem solution (A B C : ℤ) (_hA : 0<A) (hB : 0<B) (hC : 2≤C)
    (hm : C∣A) (hn : ¬B∣A) (hbc : B%C=1) (hq : (A/B)%C≠C-1) :
    ((-A)%B)%C=1+(A/B)%C := by
  have hr : 0<A%B := by
    have hne : A%B≠0 := by exact fun H=>hn (Int.dvd_of_emod_eq_zero H)
    have := Int.emod_nonneg A (by omega : B≠0)
    omega
  have hlt : A%B<B := Int.emod_lt_of_pos _ hB
  have hneg : (-A)%B = B-(A%B) := by
    rw [Int.neg_emod]
    omega
  rw [hneg]
  have h : B-(A%B)=B*(A/B+1)-A := by
    have H := Int.ediv_add_emod A B
    nlinarith
  rw [h,Int.sub_emod,Int.mul_emod]
  have hm' : A%C=0 := Int.emod_eq_zero_of_dvd hm
  rw [hm',hbc,one_mul,sub_zero,Int.emod_emod]
  rw [Int.add_emod,Int.emod_eq_of_lt (by omega : (0:ℤ)≤1) (by omega : (1:ℤ)<C)]
  have hr' := Int.emod_nonneg (A/B) (by omega : C≠0)
  have hlt' := Int.emod_lt_of_pos (A/B) (by omega : 0<C)
  have hmod : ((A/B)%C+1)%C=(A/B)%C+1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  omega
#print axioms solution
end LeanMathProofs.Range1301_1350.N1344
