import Mathlib
/- PetrosianSignChangeDimension — AntroPy petrosian_fd Notes log formula and derivative sign-change count
Actual increasing and alternating length5 abstract integer sequences have derivative sign changes0 and3; exact finite formula value1 versus greater than1, positive denominator for admissible nonzero counts. No real fractal inference.
https://raphaelvallat.com/antropy/generated/antropy.petrosian_fd.html -/
namespace LeanMathProofs.Range2001_2050.N2012
noncomputable def dim (n s:ℝ) := Real.log n/(Real.log n+Real.log (n/(n+(2/5)*s)))
def changes (x:Fin 5→ℤ) : ℕ :=
    (Finset.univ.filter fun i:Fin 3=>
      let j:=i.val
      (x ⟨j+1,by omega⟩-x ⟨j,by omega⟩)*(x ⟨j+2,by omega⟩-x ⟨j+1,by omega⟩)<0).card
theorem actual_signs : changes ![0,1,2,3,4]=0 ∧ changes ![0,1,0,1,0]=3 := by decide
theorem dim_zero : dim 5 0=1 := by
  unfold dim
  norm_num
theorem positive_signs (s:ℝ) (hs:0<s) (hu:s≤3) : 1<dim 5 s := by
  have hd:0<5+(2/5)*s := by positivity
  have hp:0<5/(5+(2/5)*s) := div_pos (by norm_num) hd
  have hl:5/(5+(2/5)*s)<1 := by apply (div_lt_iff₀ hd).2; nlinarith
  have hlog:=Real.log_neg hp hl
  have hbig:1<(5:ℝ)*(5/(5+(2/5)*s)) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hd).2
    nlinarith
  have hden:0<Real.log 5+Real.log (5/(5+(2/5)*s)) := by
    rw [← Real.log_mul (by norm_num : (5:ℝ)≠0) hp.ne']
    exact Real.log_pos hbig
  unfold dim
  apply (lt_div_iff₀ hden).2
  linarith
theorem actual_shape_contrast :
    dim 5 (changes ![0,1,2,3,4])=1 ∧ 1<dim 5 (changes ![0,1,0,1,0]) := by
  rw [actual_signs.1,actual_signs.2]
  norm_num
  exact ⟨dim_zero,positive_signs 3 (by norm_num) (by norm_num)⟩
#print axioms actual_signs
#print axioms dim_zero
#print axioms positive_signs
#print axioms actual_shape_contrast
end LeanMathProofs.Range2001_2050.N2012
