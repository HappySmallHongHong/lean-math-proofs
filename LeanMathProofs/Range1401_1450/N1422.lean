import Mathlib
namespace LeanMathProofs.Range1401_1450.N1422
/-- The integer-pair tree, with the right edge computed exactly as in Shakov. -/
def left (d m : ℤ) : ℤ × ℤ := (d, m+d)
def right (d m : ℤ) : ℤ × ℤ := (((m+d)^2+1)/d, m+(m*m+1)/d)
-- The paper also identifies this map as reflection ∘ left ∘ reflection.
inductive Tree : ℤ × ℤ → Prop
  | root : Tree (1,0)
  | L {d m : ℤ} : Tree (d,m) → Tree (left d m)
  | R {d m : ℤ} : Tree (d,m) → Tree (right d m)
theorem tree_divisor {x : ℤ × ℤ} (h : Tree x) :
    1 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 ∣ x.2^2+1 := by
  induction h with
  | root => norm_num
  | @L d m h ih =>
    simp only [left, Prod.fst, Prod.snd] at *
    rcases ih with ⟨hd,hm,hdiv⟩
    rcases hdiv with ⟨k,hk⟩
    refine ⟨hd, by linarith, ⟨k+2*m+d, ?_⟩⟩
    nlinarith
  | @R d m h ih =>
    simp only [right, Prod.fst, Prod.snd] at *
    rcases ih with ⟨hd,hm,hdiv⟩
    let c := (m*m+1)/d
    have hc : d*c = m^2+1 := by
      dsimp [c]
      rw [← pow_two, Int.mul_ediv_cancel' (by simpa [pow_two] using hdiv)]
    have hcp : 0 < c := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by omega) (show c ≤ 0 by omega)
      nlinarith
    have he : (m+c)^2+1 = c*(d+2*m+c) := by nlinarith
    have he2 : (m+d)^2+1 = d*(d+2*m+c) := by nlinarith
    have hq : ((m+d)^2+1)/d = d+2*m+c := by rw [he2, Int.mul_ediv_cancel_left _ (by omega)]
    change 1 ≤ ((m+d)^2+1)/d ∧ 0 ≤ m+c ∧ ((m+d)^2+1)/d ∣ (m+c)^2+1
    rw [hq]
    refine ⟨by omega, by omega, ⟨c,?_⟩⟩
    rw [he]; ring
#print axioms tree_divisor
example : Tree (1,0) := Tree.root
end LeanMathProofs.Range1401_1450.N1422
