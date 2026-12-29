import Mathlib.Tactic
/- Abi-Khuzam, MIA 3(3) (2000), pp.437–442, Proposition 2 p.439.
   The identity and inequality are valid. The equality condition needs
   allowance for zero entries; all positive entries must be equal. -/
namespace LeanMathProofs.Corrections.C0002
def lhs (a b c : ℝ) := 2*a^2*(b+c)^2+2*b^2*(c+a)^2+2*c^2*(a+b)^2
def rhs (a b c : ℝ) := (a+b+c)*(a+b)*(b+c)*(c+a)
theorem identity (a b c : ℝ) :
    lhs a b c-rhs a b c = -(a*b*(a-b)^2+b*c*(b-c)^2+c*a*(c-a)^2) := by
  unfold lhs rhs
  ring

theorem inequality {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : lhs a b c≤rhs a b c := by
  have h1 : 0≤a*b*(a-b)^2 := by positivity
  have h2 : 0≤b*c*(b-c)^2 := by positivity
  have h3 : 0≤c*a*(c-a)^2 := by positivity
  linarith [identity a b c]

private theorem term_eq_iff (a b : ℝ) : a*b*(a-b)^2=0 ↔ a=0∨b=0∨a=b := by
  rw [mul_eq_zero,mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),sub_eq_zero]
  tauto

theorem corrected_equality {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    lhs a b c=rhs a b c ↔
    (a=0∨b=0∨a=b) ∧ (b=0∨c=0∨b=c) ∧ (c=0∨a=0∨c=a) := by
  have h1 : 0≤a*b*(a-b)^2 := by positivity
  have h2 : 0≤b*c*(b-c)^2 := by positivity
  have h3 : 0≤c*a*(c-a)^2 := by positivity
  constructor
  · intro he
    have hz1 : a*b*(a-b)^2=0 := by linarith [identity a b c]
    have hz2 : b*c*(b-c)^2=0 := by linarith [identity a b c]
    have hz3 : c*a*(c-a)^2=0 := by linarith [identity a b c]
    exact ⟨(term_eq_iff a b).mp hz1,(term_eq_iff b c).mp hz2,(term_eq_iff c a).mp hz3⟩
  · rintro ⟨h1',h2',h3'⟩
    linarith [identity a b c,(term_eq_iff a b).mpr h1',(term_eq_iff b c).mpr h2',(term_eq_iff c a).mpr h3']

theorem positive_equality {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    lhs a b c=rhs a b c ↔ a=b ∧ b=c := by
  rw [corrected_equality ha.le hb.le hc.le]
  simp [ha.ne',hb.ne',hc.ne']
  intro hab hbc
  exact (hab.trans hbc).symm

theorem printed_counterexample : lhs 1 1 0 = rhs 1 1 0 ∧ ¬ ((1:ℝ)=1 ∧ (1:ℝ)=0) := by norm_num [lhs,rhs]

#print axioms identity
#print axioms inequality
#print axioms corrected_equality
#print axioms positive_equality
#print axioms printed_counterexample
end LeanMathProofs.Corrections.C0002
