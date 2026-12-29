import Mathlib.Tactic
/-! Hodrick–Prescott, Postwar U.S. Business Cycles: An Empirical
Investigation, JMCB 29 (1997), 1–16, objective with squared deviations
and λ times squared second differences. Exactly 3 observations:
one second-difference term, smoothing weight λ≥0. -/
namespace LeanMathProofs.Range1251_1300.N1251
noncomputable def curvature (a b c : ℝ) := a-2*b+c
noncomputable def obj (L a b c x y z : ℝ) :=
  (a-x)^2+(b-y)^2+(c-z)^2+L*curvature x y z^2
noncomputable def smoothedCurv (L a b c : ℝ) := curvature a b c/(1+6*L)
noncomputable def t₁ (L a b c : ℝ) := a-L*smoothedCurv L a b c
noncomputable def t₂ (L a b c : ℝ) := b+2*L*smoothedCurv L a b c
noncomputable def t₃ (L a b c : ℝ) := c-L*smoothedCurv L a b c

theorem curvature_shrink {L : ℝ} (hL : 0≤L) (a b c : ℝ) :
    curvature (t₁ L a b c) (t₂ L a b c) (t₃ L a b c)=smoothedCurv L a b c := by
  simp only [curvature,t₁,t₂,t₃,smoothedCurv]
  field_simp
  ring

theorem exact_gap {L : ℝ} (hL : 0≤L) (a b c x y z : ℝ) :
    obj L a b c x y z - obj L a b c (t₁ L a b c) (t₂ L a b c) (t₃ L a b c) =
      (x-t₁ L a b c)^2+(y-t₂ L a b c)^2+(z-t₃ L a b c)^2+
      L*(curvature x y z-smoothedCurv L a b c)^2 := by
  unfold obj
  rw [curvature_shrink hL]
  unfold t₁ t₂ t₃ smoothedCurv curvature
  field_simp
  ring

theorem minimizer_unique {L : ℝ} (hL : 0≤L) (a b c x y z : ℝ) :
    obj L a b c (t₁ L a b c) (t₂ L a b c) (t₃ L a b c) ≤ obj L a b c x y z ∧
      (obj L a b c x y z=obj L a b c (t₁ L a b c) (t₂ L a b c) (t₃ L a b c) ↔
       x=t₁ L a b c ∧ y=t₂ L a b c ∧ z=t₃ L a b c) := by
  have hh := exact_gap hL a b c x y z
  have ha := sq_nonneg (x-t₁ L a b c)
  have hb := sq_nonneg (y-t₂ L a b c)
  have hc := sq_nonneg (z-t₃ L a b c)
  have hd := mul_nonneg hL (sq_nonneg (curvature x y z-smoothedCurv L a b c))
  constructor
  · linarith
  · constructor
    · intro he
      refine ⟨?_,?_,?_⟩ <;> nlinarith
    · rintro ⟨hx,hy,hz⟩; rw [hx,hy,hz]

theorem nontrivial_model : t₁ 1 0 7 0=2 ∧ t₂ 1 0 7 0=3 ∧ t₃ 1 0 7 0=2 := by
  norm_num [t₁,t₂,t₃,smoothedCurv,curvature]
#print axioms curvature_shrink
#print axioms exact_gap
#print axioms minimizer_unique
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1251
