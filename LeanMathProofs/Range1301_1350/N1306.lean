import Mathlib.Tactic
/-! Friedkin–Johnsen (1990), Social influence and opinions,
two agents mutually attend to the other with common susceptibility
0≤s<1. The anchor is one's own initial opinion, not a moving state. -/
namespace LeanMathProofs.Range1301_1350.N1306
def Equilibrium (s u v x y : ℝ) : Prop :=
  x=s*y+(1-s)*u ∧ y=s*x+(1-s)*v
noncomputable def eqX (s u v : ℝ) := (u+s*v)/(1+s)
noncomputable def eqY (s u v : ℝ) := (v+s*u)/(1+s)

theorem existence {s u v : ℝ} (hs : 0≤s) (_hs' : s<1) :
    Equilibrium s u v (eqX s u v) (eqY s u v) := by
  have h : 0<1+s := by positivity
  unfold Equilibrium eqX eqY
  constructor <;> field_simp <;> ring

theorem unique {s u v x y : ℝ} (hs : 0≤s) (hs' : s<1)
    (he : Equilibrium s u v x y) : x=eqX s u v ∧ y=eqY s u v := by
  have h : 0<1+s := by positivity
  have h' : 0<1-s := by linarith
  obtain ⟨hx,hy⟩ := he
  unfold eqX eqY
  constructor <;> apply (eq_div_iff (ne_of_gt h)).2
  · have ha : (1-s)*(x*(1+s)-(u+s*v))=0 := by linear_combination hx+s*hy
    rcases mul_eq_zero.mp ha with he|he
    · linarith
    · linarith
  · have ha : (1-s)*(y*(1+s)-(v+s*u))=0 := by linear_combination hy+s*hx
    rcases mul_eq_zero.mp ha with he|he
    · linarith
    · linarith

theorem gap {s u v : ℝ} (hs : 0≤s) :
    eqX s u v-eqY s u v=(1-s)*(u-v)/(1+s) := by
  have h : 0<1+s := by positivity
  unfold eqX eqY
  field_simp
  ring

theorem disagreement_iff {s u v : ℝ} (hs : 0≤s) (_hs' : s<1) :
    eqX s u v=eqY s u v ↔ u=v := by
  have h := gap (u:=u) (v:=v) hs
  have hp : 0<1+s := by positivity
  constructor
  · intro h'
    rw [h',sub_self] at h
    have hh := (div_eq_iff (ne_of_gt hp)).mp h.symm
    simp only [zero_mul] at hh
    rcases mul_eq_zero.mp hh with h₁|h₂ <;> linarith
  · rintro rfl
    rw [sub_self,mul_zero,zero_div] at h
    linarith

theorem witness : Equilibrium (1/2) 0 1 (1/3) (2/3) := by norm_num [Equilibrium]
#print axioms existence
#print axioms unique
#print axioms gap
#print axioms disagreement_iff
#print axioms witness
end LeanMathProofs.Range1301_1350.N1306
