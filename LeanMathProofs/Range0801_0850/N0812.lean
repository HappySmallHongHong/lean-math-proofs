import Mathlib.Tactic
/-! COMC 2015 C1(a,b,c), CMS official p.5.
https://cms.math.ca/wp-content/uploads/2024/06/comc2015-official-solutions-en.pdf#page=5 -/
namespace LeanMathProofs.Range0801_0850.N0812
def DoubleUp (p q : ℝ) : Prop :=
  ∃ k : ℝ, k^2+p*k+q=0 ∧ (2*k)^2+p*(2*k)+q=0 ∧
    k ≠ 2*k
-- The two roots are distinct; all source targets force a nonzero smaller root.
theorem coeffs (p q : ℝ) : DoubleUp p q ↔ ∃ k : ℝ, k ≠ 0 ∧ p= -3*k ∧ q=2*k^2 := by
  constructor
  · rintro ⟨k,h1,h2,hne⟩
    have hk : k≠0 := by intro e; apply hne; simp [e]
    have he : k*(3*k+p)=0 := by nlinarith
    have hh := (mul_eq_zero.mp he).resolve_left hk
    exact ⟨k,hk,by linarith,by nlinarith [show p*k=(-3*k)*k by rw [show p= -3*k by linarith]]⟩
  · rintro ⟨k,hk,rfl,rfl⟩
    exact ⟨k,by ring,by ring,by intro e; apply hk; linarith⟩
theorem part_a (q : ℝ) : DoubleUp (-15) q ↔ q=50 := by
  rw [coeffs]
  constructor
  · rintro ⟨k,_,hp,hq⟩
    have e : k=5 := by linarith
    subst k
    norm_num at hq
    exact hq
  · rintro rfl
    exact ⟨5,by norm_num,by norm_num,by norm_num⟩
theorem part_b (z : ℝ) : (∃ p q, DoubleUp p q ∧ (4:ℝ)^2+p*4+q=0 ∧ z=p+q) ↔ z=2 ∨ z=20 := by
  constructor
  · rintro ⟨p,q,h,hr,rfl⟩
    rcases (coeffs p q).mp h with ⟨k,_,rfl,rfl⟩
    have he : (k-2)*(k-4)=0 := by nlinarith
    rcases mul_eq_zero.mp he with h|h
    · left
      have e : k=2 := by linarith
      norm_num [e]
    · right
      have e : k=4 := by linarith
      norm_num [e]
  · rintro (rfl|rfl)
    · exact ⟨-6,8,(coeffs _ _).mpr ⟨2,by norm_num,by norm_num,by norm_num⟩,by norm_num,by norm_num⟩
    · exact ⟨-12,32,(coeffs _ _).mpr ⟨4,by norm_num,by norm_num,by norm_num⟩,by norm_num,by norm_num⟩
theorem part_c (p q : ℝ) : DoubleUp p q ∧ p+q=9 ↔
    (p= -9 ∧ q=18) ∨ (p=9/2 ∧ q=9/2) := by
  constructor
  · rintro ⟨h,hs⟩
    rcases (coeffs p q).mp h with ⟨k,_,rfl,rfl⟩
    have he : (k-3)*(2*k+3)=0 := by nlinarith
    rcases mul_eq_zero.mp he with h|h
    · left
      have : k=3 := by linarith
      norm_num [this]
    · right
      have : k= -3/2 := by linarith
      norm_num [this]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨(coeffs _ _).mpr ⟨3,by norm_num,by norm_num,by norm_num⟩,by norm_num⟩
    · exact ⟨(coeffs _ _).mpr ⟨-3/2,by norm_num,by norm_num,by norm_num⟩,by norm_num⟩
#print axioms coeffs
#print axioms part_a
#print axioms part_b
#print axioms part_c
end LeanMathProofs.Range0801_0850.N0812
