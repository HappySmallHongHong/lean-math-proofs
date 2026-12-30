import Mathlib.Tactic
import Mathlib.Data.Real.Irrational
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1965
open BigOperators

/-! HMMT Nov 2026 Team Q2. Integer expression forces mn=1155, minimum144. -/

theorem sqrt_irrational : Irrational (Real.sqrt (1155:ℝ)) := irrational_sqrt_ofNat_iff.mpr (by decide)
theorem difference_zero (m n:ℕ) (z:ℤ)
 (h:2*Real.sqrt 1155-2*Real.sqrt ((m*n:ℕ):ℝ)=(z:ℝ)) : m*n=1155 := by
 have ha:=Real.sq_sqrt (by norm_num : (0:ℝ)≤1155)
 have hb:=Real.sq_sqrt (by positivity : (0:ℝ)≤((m*n:ℕ):ℝ))
 have hh:Real.sqrt ((m*n:ℕ):ℝ)=Real.sqrt 1155-(z:ℝ)/2:=by linarith
 rw [hh] at hb
 by_cases hz:z=0
 · rw [hz] at hb
   push_cast at hb
   norm_num at hb
   exact_mod_cast (show ((m*n:ℕ):ℝ)=1155 by push_cast at h ⊢;linarith)
 · exfalso
   have hzR:(z:ℝ)≠0 := by exact_mod_cast hz
   have eq : Real.sqrt 1155 = ((4620-4*((m*n:ℕ):ℝ)+(z:ℝ)^2)/(4*z)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hzR)).2
    nlinarith
   apply sqrt_irrational
   refine ⟨(4620-4*((m*n:ℕ):ℚ)+(z:ℚ)^2)/(4*z),?_⟩
   push_cast
   push_cast at eq
   exact eq.symm
theorem minimum (m n:ℕ) (hmn:m*n=1155) : 68 ≤ m+n := by
 by_contra h
 have hb:m+n≤67 := by omega
 have h1:=Nat.mul_le_mul hb hb
 have h2:=sq_nonneg ((m:ℤ)-n)
 have h3: (m:ℤ)*n=1155 := by exact_mod_cast hmn
 have h4: ((m:ℤ)+n)*((m:ℤ)+n)≤67*67 := by exact_mod_cast h1
 nlinarith
theorem witness : (33:ℕ)*35=1155 ∧ 21+55+33+35=144 := by decide
theorem full_min (m n:ℕ) (z:ℤ)
 (h:2*Real.sqrt 1155-2*Real.sqrt ((m*n:ℕ):ℝ)=(z:ℝ)) :
 144≤76+m+n := by have := minimum m n (difference_zero m n z h);omega

noncomputable def expr (m n:ℕ) : ℝ := (Real.sqrt 21+Real.sqrt 55)^2+(Real.sqrt m-Real.sqrt n)^2
theorem expr_expand (m n:ℕ) : expr m n=76+m+n+2*Real.sqrt 1155-2*Real.sqrt ((m*n:ℕ):ℝ) := by
 unfold expr
 have h21:=Real.sq_sqrt (by norm_num:(0:ℝ)≤21)
 have h55:=Real.sq_sqrt (by norm_num:(0:ℝ)≤55)
 have hm:=Real.sq_sqrt (by positivity : (0:ℝ) ≤ (m:ℝ))
 have hn:=Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ))
 have h1:Real.sqrt 21*Real.sqrt 55=Real.sqrt 1155 := by rw [←Real.sqrt_mul (by norm_num:(0:ℝ)≤21)];norm_num
 have h2:Real.sqrt m*Real.sqrt n=Real.sqrt ((m*n:ℕ):ℝ) := by push_cast;rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ (m:ℝ))]
 nlinarith
theorem integer_minimum (m n:ℕ) (q:ℤ) (h:expr m n=q) : 144≤q := by
 rw [expr_expand] at h
 have hz:2*Real.sqrt 1155-2*Real.sqrt ((m*n:ℕ):ℝ)=((q-76-(m:ℤ)-n:ℤ):ℝ) := by push_cast at h ⊢;linarith
 have hmn:=difference_zero m n _ hz
 have hmin:=minimum m n hmn
 have hr:Real.sqrt ((m*n:ℕ):ℝ)=Real.sqrt 1155 := by rw [hmn];rfl
 rw [hr] at h
 have hq:(144:ℝ)≤q := by
  have hb : (68:ℝ) ≤ (m:ℝ)+n := by exact_mod_cast hmin
  linarith
 exact_mod_cast hq
theorem actual_witness : expr 33 35=144 := by rw [expr_expand];norm_num

#print axioms sqrt_irrational
#print axioms difference_zero
#print axioms minimum
#print axioms witness
#print axioms full_min
#print axioms expr_expand
#print axioms integer_minimum
#print axioms actual_witness
end LeanMathProofs.Range1951_2000.N1965
