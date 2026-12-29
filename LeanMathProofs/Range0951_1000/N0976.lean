import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/- B. Samet, JMI19 (2025), Theorem 2.2 p356, Eq(2.4),
   https://files.ele-math.com/articles/jmi-19-24.pdf#page=4.
   Discrete Hermite–Hadamard inequality with fourth differences nonpositive.
   Index 0 in Lean corresponds to index 1 in paper; n=m+4≥5. -/
namespace LeanMathProofs.Range0951_1000.N0976
open Finset
open scoped BigOperators
def d4 (a:ℕ→ℝ) (i:ℕ):ℝ:=a (i+4)-4*a (i+3)+6*a (i+2)-4*a (i+1)+a i
noncomputable def b (m i:ℕ):ℝ:= (i:ℝ)*((i:ℝ)-1)*((i:ℝ)-(m+2))*((i:ℝ)-(m+3))/24
def flux (a b:ℕ→ℝ) (i:ℕ):ℝ:=
  b (i+1)*a (i+3)-a (i+1)*b (i+3)+b i*a (i+2)-a i*b (i+2)-4*(b (i+1)*a (i+2)-a (i+1)*b (i+2))
private theorem bdiff (m i:ℕ):d4 (b m) i=1 := by unfold d4 b; push_cast; ring
private theorem flux_id (a b:ℕ→ℝ) (i:ℕ):
    b (i+2)*d4 a i-a (i+2)*d4 b i=flux a b (i+1)-flux a b i := by
  unfold d4 flux; ring_nf
private theorem sums (a:ℕ→ℝ) (m k:ℕ):
    (∑ i∈range k,b m (i+2)*d4 a i)=(∑ i∈range k,a (i+2))+flux a (b m) k-flux a (b m) 0 := by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [sum_range_succ,sum_range_succ,ih]
    have H:=flux_id a (b m) k
    rw [bdiff,mul_one] at H
    linarith
theorem solution (m:ℕ) (hm:1≤m) (a:ℕ→ℝ)
    (h:∀ i<m,d4 a i≤0):
    (∑ i∈range (m+4),a i)/(m+4:ℝ)≤(a 0+a (m+3))/2-
      ((m+3:ℝ)/12)*((a (m+3)-a (m+2))-(a 1-a 0)) := by
  have S:(∑ i∈range m,b m (i+2)*d4 a i)≤0:=by
    apply sum_nonpos
    intro i hi
    have hi':i<m:=mem_range.mp hi
    apply mul_nonpos_of_nonneg_of_nonpos _ (h i hi')
    unfold b
    push_cast
    have A:0≤(i:ℝ)+2:=by positivity
    have B:0≤(i:ℝ)+2-1:=by linarith [show 0≤(i:ℝ) by positivity]
    have C:(i:ℝ)+2-((m:ℝ)+2)≤0:=by exact_mod_cast (show (i:ℤ)+2-((m:ℤ)+2)≤0 by omega)
    have D:(i:ℝ)+2-((m:ℝ)+3)≤0:=by linarith
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg A B) C) D) (by norm_num)
  rw [sums a m m] at S
  have Q:(∑ i∈range (m+4),a i)=a 0+a 1+(∑ i∈range m,a (i+2))+a (m+2)+a (m+3):=by
    rw [show m+4=2+m+2 by omega,sum_range_succ,sum_range_succ,sum_range_add]
    simp only [sum_range_succ,sum_range_zero,zero_add]
    rw [show 2+m=m+2 by omega,show m+2+1=m+3 by omega]
    congr 1
    congr 1
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [Nat.add_comm]
  have F0:flux a (b m) 0= a 1*(4*b m 2-b m 3)-a 0*b m 2:=by unfold flux b;norm_num;ring
  have Fm:flux a (b m) m=b m (m+1)*a (m+3)+(b m m-4*b m (m+1))*a (m+2):=by unfold flux b;push_cast;ring
  rw [F0,Fm] at S
  apply (div_le_iff₀ (show 0<(m:ℝ)+4 by positivity)).mpr
  rw [Q]
  unfold b at S
  push_cast at S
  nlinarith only [S]
#print axioms solution
end LeanMathProofs.Range0951_1000.N0976
