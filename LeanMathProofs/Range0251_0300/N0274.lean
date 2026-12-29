import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0274
theorem solution (m : ℤ) (_hm : 0<m) :
    |((m:ℚ)+1/2)^2+((m:ℚ)+1/2)-(m+1:ℤ)^2|=1/4 ∧
    ∀ k : ℤ, 1/4≤ |((m:ℚ)+1/2)^2+((m:ℚ)+1/2)-(k:ℚ)^2| := by
  have he : ((m:ℚ)+1/2)^2+((m:ℚ)+1/2)=(m+1:ℤ)^2-1/4 := by push_cast; ring
  rw [he]
  constructor
  · ring_nf; norm_num
  · intro k
    by_cases hk : k^2=(m+1)^2
    · have hh : (k:ℚ)^2=((m+1:ℤ):ℚ)^2 := by exact_mod_cast hk
      rw [hh]; ring_nf; norm_num [abs_of_nonneg]
    · rcases lt_or_gt_of_ne hk with hl|hl
      · have hh : (k:ℚ)^2+1≤((m+1:ℤ):ℚ)^2 := by exact_mod_cast (show k^2+1≤(m+1)^2 by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hh : ((m+1:ℤ):ℚ)^2+1≤(k:ℚ)^2 := by exact_mod_cast (show (m+1)^2+1≤k^2 by omega)
        rw [abs_of_nonpos (by linarith)]; linarith
#print axioms solution
end LeanMathProofs.Range0251_0300.N0274
