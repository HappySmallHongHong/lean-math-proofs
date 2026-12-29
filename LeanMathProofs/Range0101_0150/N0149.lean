import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! C. Chesneau, On the Generalized Gap Identity for the Bergström Inequality,
Earthline J. Math. Sci. 16(6) (2026), 1215–1244, Proposition 3.4.
https://www.earthlinepublishers.com/index.php/ejms/article/download/1282/791/#page=5
-/
namespace LeanMathProofs.Range0101_0150.N0149
noncomputable section
def lhs (a b c : ℝ) : ℝ := a/(2*a+b+3*c)+b/(2*b+c+3*a)+c/(2*c+a+3*b)
def rhs (_a _b _c : ℝ) : ℝ := 1/2
def term (a b c : ℝ) : ℝ := a*b*(a+b-2*c)^2/((2*a+b+3*c)*(2*b+c+3*a))
def factor (a b c : ℝ) : ℝ := 1/(2*(a+b+c)^2)
private theorem term_nonneg (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 ≤ term a b c := by
  unfold term
  positivity
private theorem term_zero (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    term a b c=0 ↔ a+b=2*c := by
  unfold term
  have hd : 0<((2*a+b+3*c)*(2*b+c+3*a)) := by positivity
  rw [div_eq_zero_iff]
  simp only [ne_of_gt hd, or_false]
  rw [mul_eq_zero]
  have hab : a*b≠0 := mul_ne_zero ha.ne' hb.ne'
  simp only [hab, false_or]
  constructor
  · intro h
    have h' := pow_eq_zero h
    linarith
  · intro h
    rw [sub_eq_zero.mpr h]
    ring
theorem solution (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    lhs a b c-rhs a b c=factor a b c*(term a b c+term b c a+term c a b) ∧
    rhs a b c≤lhs a b c ∧ (lhs a b c=rhs a b c ↔ a=b ∧ b=c) := by
  have hid : lhs a b c-rhs a b c=factor a b c*(term a b c+term b c a+term c a b) := by
    unfold lhs rhs factor term
    have h0 : (a+b+c)≠0 := ne_of_gt (by positivity)
    have h1 : (2*a+b+3*c)≠0 := ne_of_gt (by positivity)
    have h2 : (2*b+c+3*a)≠0 := ne_of_gt (by positivity)
    have h3 : (2*c+a+3*b)≠0 := ne_of_gt (by positivity)
    field_simp [h0,h1,h2,h3]
    ring
  have hf : 0<factor a b c := by unfold factor; positivity
  have h1 := term_nonneg a b c ha hb hc
  have h2 := term_nonneg b c a hb hc ha
  have h3 := term_nonneg c a b hc ha hb
  have hn : 0≤factor a b c*(term a b c+term b c a+term c a b) := by positivity
  refine ⟨hid,by linarith,?_⟩
  constructor
  · intro he
    have hz : factor a b c*(term a b c+term b c a+term c a b)=0 := by linarith
    have hz' := (mul_eq_zero.mp hz).resolve_left hf.ne'
    have ha' := (term_zero a b c ha hb hc).mp (by linarith : term a b c=0)
    have hb' := (term_zero b c a hb hc ha).mp (by linarith : term b c a=0)
    have hc' := (term_zero c a b hc ha hb).mp (by linarith : term c a b=0)
    constructor <;> linarith
  · rintro ⟨h1',h2'⟩
    subst b
    subst c
    unfold term at hid
    ring_nf at hid
    linarith
#print axioms solution
end
end LeanMathProofs.Range0101_0150.N0149
