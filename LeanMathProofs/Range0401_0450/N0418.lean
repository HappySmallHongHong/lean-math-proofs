import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0418

def solutions : Finset ((ℤ × ℤ) × ℤ) :=
  (((Finset.Icc (-12) 12) ×ˢ (Finset.Icc (-12) 12)) ×ˢ (Finset.Icc (-12) 12)).filter
    (fun p => |p.1.1| * |p.1.2| * |p.2|=12)

theorem membership (x y z : ℤ) :
    ((x,y),z) ∈ solutions ↔ |x| * |y| * |z|=12 := by
  simp [solutions]
  intro h
  have hx : 1≤|x| := by
    have hh := abs_nonneg x
    by_contra! hn
    have : |x|=0 := by omega
    rw [this,zero_mul,zero_mul] at h
    omega
  have hy : 1≤|y| := by
    have hh := abs_nonneg y
    by_contra! hn
    have : |y|=0 := by omega
    rw [this,mul_zero,zero_mul] at h
    omega
  have hz : 1≤|z| := by
    have hh := abs_nonneg z
    by_contra! hn
    have : |z|=0 := by omega
    rw [this,mul_zero] at h
    omega
  have hxy : |x| ≤ |x| * |y| := by nlinarith
  have hyx : |y| ≤ |x| * |y| := by nlinarith
  have hxyz : |x| * |y|≤|x| * |y| * |z| := by nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hzxy : |z|≤|x| * |y| * |z| := by nlinarith [show 1≤|x| * |y| by nlinarith]
  exact ⟨⟨abs_le.mp (by omega : |x|≤12), abs_le.mp (by omega : |y|≤12)⟩,
    abs_le.mp (by omega : |z|≤12)⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem count : solutions.card = 144 := by decide +kernel

#print axioms membership
#print axioms count
end LeanMathProofs.Range0401_0450.N0418
