import Mathlib

namespace LeanMathProofs.Range1451_1500.N1488

-- Coordinate proof of the squared-median identity (Apollonius).
theorem median_identity (ax ay bx byy cx cy : ℝ) :
    4*(((bx+cx)/2-ax)^2+((byy+cy)/2-ay)^2)  = 
    2*((bx-ax)^2+(byy-ay)^2)+2*((cx-ax)^2+(cy-ay)^2)-
    ((bx-cx)^2+(byy-cy)^2) :=  by ring

-- For increasing positive side lengths, squared medians appear in decreasing order.
theorem median_order (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    2*a^2+2*b^2-c^2  <  2*a^2+2*c^2-b^2 ∧
    2*a^2+2*c^2-b^2  <  2*b^2+2*c^2-a^2 :=  by
  have hab' :=  mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)
  have hbc' :=  mul_pos (sub_pos.mpr hbc) (show 0 < c+b by linarith)
  constructor  <;> nlinarith

-- k  =  four times the square of the similarity ratio; compare sides in opposite order.
def auto (a b c : ℝ) : Prop := 
  ∃ k : ℝ, 0 < k ∧
    2*b^2+2*c^2-a^2 = k*c^2 ∧
    2*a^2+2*c^2-b^2 = k*b^2 ∧
    2*a^2+2*b^2-c^2 = k*a^2

theorem auto_iff (a b c : ℝ) (hb : 0 < b) :
    auto a b c ↔ a^2+c^2 = 2*b^2 :=  by
  constructor
  · rintro ⟨k,hk,h1,h2,h3⟩
    have h : (k-3)*(a^2+b^2+c^2) = 0 :=  by linear_combination -h1-h2-h3
    have hp : 0 < a^2+b^2+c^2 :=  by
      nlinarith [sq_nonneg a,sq_nonneg c,mul_pos hb hb]
    rcases mul_eq_zero.mp h with h|h
    · have hk' : k = 3 :=  by linarith
      rw [hk'] at h2
      nlinarith
    · linarith
  · intro h
    refine ⟨3,by norm_num,?_,?_,?_⟩  <;> nlinarith

theorem source_triangle : auto 7 13 17 :=  by
  rw [auto_iff 7 13 17 (by norm_num)]
  norm_num

def short (n : ℝ) : ℝ :=  n^2-2*n-1
def middle (n : ℝ) : ℝ :=  n^2+1
def long (n : ℝ) : ℝ :=  n^2+2*n-1

theorem family (n : ℝ) (hn : 4 ≤ n) :
    0 < short n ∧ short n  <  middle n ∧ middle n  <  long n ∧
    long n  <  short n + middle n ∧ auto (short n) (middle n) (long n) :=  by
  have h1 :=  mul_nonneg (show 0 ≤ n-4 by linarith) (show 0 ≤ n by linarith)
  have hm : 0 < middle n :=  by unfold middle; positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold short; nlinarith
  · unfold short middle; linarith
  · unfold middle long; linarith
  · unfold short middle long; nlinarith
  · rw [auto_iff _ _ _ hm]
    unfold short middle long
    ring

-- The ratio (c-a)/b is invariant under similarity of increasing side triples.
theorem distinct_ratios (n m : ℝ) (hn : 4 ≤ n) (hm : 4 ≤ m)
    (h : (long n-short n)*middle m = (long m-short m)*middle n) : n = m :=  by
  unfold long short middle at h
  have hp : (m-n)*(n*m-1) = 0 :=  by nlinarith
  have hprod : 1 < n*m :=  by
    nlinarith [mul_nonneg (show 0 ≤ n-4 by linarith) (show 0 ≤ m-4 by linarith)]
  rcases mul_eq_zero.mp hp with hp|hp  <;> linarith

theorem integer_family (n : ℕ) (hn : 4 ≤ n) : ∃ a b c : ℤ,
    0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < c ∧ (c:ℝ) < (a:ℝ)+b ∧
    auto a b c :=  by
  refine ⟨(n:ℤ)^2-2*(n:ℤ)-1,(n:ℤ)^2+1,(n:ℤ)^2+2*(n:ℤ)-1,?_⟩
  have h :=  family (n:ℝ) (by exact_mod_cast hn)
  simpa [short,middle,long] using h

#print axioms median_identity
#print axioms median_order
#print axioms auto_iff
#print axioms source_triangle
#print axioms family
#print axioms distinct_ratios
#print axioms integer_family

end LeanMathProofs.Range1451_1500.N1488
