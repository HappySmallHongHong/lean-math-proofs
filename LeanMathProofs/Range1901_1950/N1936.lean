import Mathlib
/-! Alzer–Kwong DML15 (2025), Thm1.2 p76. Source finite rational combinatorial sums S1/S3/S4 exact equality for k=0..6; no integral statement or infinite sequence theorem. -/
namespace LeanMathProofs.Range1901_1950.N1936
open Finset
def S1 (k : ℕ) : ℚ := 8*∑ v∈range (k+1), (-16:ℚ)^v/(v+1) * (Nat.choose k v : ℚ)/(Nat.choose (4*v+4) (2*v+2):ℚ)
def S3 (k : ℕ) : ℚ := 2^(k+2)*∑ v∈range (k+1), (-1/2:ℚ)^v*(Nat.choose k v:ℚ)/((2*v+2*k+1)*(2*v+2*k+3))
def S4 (k : ℕ) : ℚ := (2^(k+1):ℚ)/(k+1)*∑ v∈range (k+2), (-1/2:ℚ)^v*(v+k+1)/(2*v+2*k+1)*(Nat.choose (k+1) v:ℚ)
theorem exact_three : ∀ k : Fin 7, S1 k.val=S3 k.val ∧ S3 k.val=S4 k.val := by
 intro k; fin_cases k <;> norm_num [S1,S3,S4,Finset.sum_range_succ,Nat.choose]
theorem values : S3 0=4/3 ∧ S3 1=44/105 ∧ S3 2=844/3465 ∧ S3 3=7676/45045 := by norm_num [S3,Finset.sum_range_succ,Nat.choose]
#print axioms LeanMathProofs.Range1901_1950.N1936.exact_three
#print axioms LeanMathProofs.Range1901_1950.N1936.values
end LeanMathProofs.Range1901_1950.N1936
