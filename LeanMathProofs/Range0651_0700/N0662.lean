import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Bossert–D’Ambrosio–Weber, Distance-based social index numbers: a unifying approach,
ECINEQ WP 2020/550, Section 2, Theorem (six axioms).
https://www.ecineq.org/wp-content/uploads/ECINEQ2020-550.pdf#page=6
Three-person specialization with the two other persons in the same group.
Translation invariance gives the equivalent extension to real income
coordinates. The focus law is expressed through equality of capped
positive income gaps with the reference coordinate fixed. Decomposability
on a two-person strict-richer set is a split; endpoint splits add zero.
-/
namespace LeanMathProofs.Range0651_0700.N0662
def gap (t a : ℝ) : ℝ := max 0 (a-t)
structure Index where
  value : ℝ → ℝ → ℝ → ℝ
  nonneg : ∀ t a b, 0 ≤ value t a b
  focus : ∀ t a b x y, gap t a = gap t x → gap t b = gap t y → value t a b = value t x y
  zero : ∀ t a b, value t a b = 0 ↔ a ≤ t ∧ b ≤ t
  translate : ∀ t a b d, value (t+d) (a+d) (b+d) = value t a b
  scale : ∀ r t a b, 0 < r → value (r*t) (r*a) (r*b) = r*value t a b
  decomp : ∀ t a b, t < a → t < b → value t a b = value t a t + value t t b
  anonymous : ∀ t a b, value t a b = value t b a

theorem gap_eq (t a : ℝ) : gap 0 (gap t a) = gap t a := by
  unfold gap
  rw [sub_zero]
  exact max_eq_right (le_max_left _ _)

theorem characterization (I : Index) (t a b : ℝ) :
    I.value t a b = I.value 0 1 0 * (gap t a + gap t b) := by
  have H := I.translate t a b (-t)
  have ht : t + -t = 0 := by ring
  rw [ht] at H
  have ha : gap 0 (a + -t) = gap 0 (gap t a) := by rw [gap_eq]; simp [gap,sub_eq_add_neg]
  have hb : gap 0 (b + -t) = gap 0 (gap t b) := by rw [gap_eq]; simp [gap,sub_eq_add_neg]
  rw [← H, I.focus 0 _ _ _ _ ha hb]
  generalize hx : gap t a = x
  generalize hy : gap t b = y
  have hx0 : 0 ≤ x := by rw [← hx]; exact le_max_left _ _
  have hy0 : 0 ≤ y := by rw [← hy]; exact le_max_left _ _
  have base (z : ℝ) (hz : 0 ≤ z) : I.value 0 z 0 = z * I.value 0 1 0 := by
    rcases hz.eq_or_lt with h|h
    · rw [← h]
      simp only [zero_mul]
      exact (I.zero 0 0 0).2 ⟨le_rfl,le_rfl⟩
    · simpa using I.scale z 0 1 0 h
  by_cases hx' : x = 0
  · rw [hx', I.anonymous, base _ hy0]
    ring
  by_cases hy' : y = 0
  · rw [hy',base _ hx0]
    ring
  rw [I.decomp 0 x y (lt_of_le_of_ne hx0 (Ne.symm hx')) (lt_of_le_of_ne hy0 (Ne.symm hy')),
    I.anonymous 0 0 y, base _ hx0, base _ hy0]
  ring

theorem positiveCoefficient (I : Index) : 0 < I.value 0 1 0 := by
  have h := I.nonneg 0 1 0
  have hn : I.value 0 1 0 ≠ 0 := fun hz => by
    have h1 := (I.zero 0 1 0).1 hz
    linarith [h1.1]
  exact lt_of_le_of_ne h (Ne.symm hn)

noncomputable def model : Index where
  value t a b := gap t a + gap t b
  nonneg := by intros; exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  focus := by intros t a b x y h1 h2; rw [h1,h2]
  zero := by
    intro t a b
    constructor
    · intro h
      have ha : 0 ≤ gap t a := le_max_left _ _
      have hb : 0 ≤ gap t b := le_max_left _ _
      have hc : a-t ≤ gap t a := le_max_right _ _
      have hd : b-t ≤ gap t b := le_max_right _ _
      constructor <;> linarith
    · rintro ⟨ha,hb⟩
      simp [gap,max_eq_left (show a-t ≤ 0 by linarith),max_eq_left (show b-t ≤ 0 by linarith)]
  translate := by
    intro t a b d
    unfold gap
    congr 2 <;> ring
  scale := by
    intro r t a b hr
    have hc (z : ℝ) : gap (r*t) (r*z) = r * gap t z := by
      unfold gap
      by_cases hz : z ≤ t
      · rw [max_eq_left (sub_nonpos.mpr hz),max_eq_left (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hz hr.le))]
        ring
      · have hz' : t ≤ z := le_of_lt (lt_of_not_ge hz)
        rw [max_eq_right (sub_nonneg.mpr hz'),max_eq_right (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz' hr.le))]
        ring
    rw [hc,hc,mul_add]
  decomp := by intros; simp [gap]
  anonymous := by intros; exact add_comm _ _

theorem concrete : model.value 2 1 5 = 3 := by
  norm_num [model,gap,max_def]
#print axioms characterization
#print axioms positiveCoefficient
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0651_0700.N0662
