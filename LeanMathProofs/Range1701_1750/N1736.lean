import Mathlib
namespace LeanMathProofs.Range1701_1750.N1736
/- Allagan et al., JCMCC131 (2026), Proposition2.1 and 2.3. Centered prism eigenvalues and real quartic tie loci. -/
def l0 (z:ℂ) := z^2-3*z+3
def l1 (z:ℂ) := 1-z
def l2 (z:ℂ) := 3-z
def A (x y:ℝ) := x^2-y^2-3*x+3
def B (x y:ℝ) := 2*x*y-3*y
theorem centered (z:ℂ) : l0 z=(z-3/2)^2+3/4 ∧
  l1 z= -((z-3/2)+1/2) ∧ l2 z= -((z-3/2)-3/2) := by
  constructor
  · unfold l0; ring
  constructor
  · unfold l1; ring
  · unfold l2; ring
theorem norm_l0 (z:ℂ) : Complex.normSq (l0 z)=A z.re z.im ^ 2 + B z.re z.im ^ 2 := by
  unfold l0 A B
  simp [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re,Complex.add_im]
  ring
theorem norm_l1 (z:ℂ) : Complex.normSq (l1 z)=(1-z.re)^2+z.im^2 := by
  simp [l1,Complex.normSq_apply,pow_two]
theorem norm_l2 (z:ℂ) : Complex.normSq (l2 z)=(3-z.re)^2+z.im^2 := by
  simp [l2,Complex.normSq_apply,pow_two]
theorem tie01 (z:ℂ) : Complex.normSq (l0 z)=Complex.normSq (l1 z) ↔
    A z.re z.im ^ 2+B z.re z.im ^ 2-((1-z.re)^2+z.im^2)=0 := by
  rw [norm_l0,norm_l1,sub_eq_zero]
theorem tie02 (z:ℂ) : Complex.normSq (l0 z)=Complex.normSq (l2 z) ↔
    A z.re z.im ^ 2+B z.re z.im ^ 2-((3-z.re)^2+z.im^2)=0 := by
  rw [norm_l0,norm_l2,sub_eq_zero]
theorem witness : Complex.normSq (l0 2)=Complex.normSq (l1 2) ∧ Complex.normSq (l0 2)=Complex.normSq (l2 2) := by
  norm_num [norm_l0,norm_l1,norm_l2,A,B]
#print axioms centered
#print axioms norm_l0
#print axioms norm_l1
#print axioms norm_l2
#print axioms tie01
#print axioms tie02
#print axioms witness
end LeanMathProofs.Range1701_1750.N1736
