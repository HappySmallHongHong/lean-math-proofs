import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Blum–Oettli equilibrium bifunction A1–A4, real line specialization;
right upper hemicontinuity and lower semicontinuity formulated by
epsilon neighborhoods. https://pmc.ncbi.nlm.nih.gov/articles/PMC3830891/pdf/#page=4 .
Prove Minty equivalence, not assumed existence. -/
namespace LeanMathProofs.Range0501_0550.N0534
structure EB where
  F : ℝ→ℝ→ℝ
  diag : ∀ x,F x x=0
  mono : ∀ x y,F x y+F y x≤0
  upper : ∀ x y z ε,0<ε→∃ δ>0,∀ t,0≤t→t≤δ→t≤1→F ((1-t)*x+t*z) y≤F x y+ε
  convex : ∀ x y z t,0≤t→t≤1→F x ((1-t)*y+t*z)≤(1-t)*F x y+t*F x z
  lower : ∀ x y ε,0<ε→∃ δ>0,∀ z,|z-y|<δ→F x y≤F x z+ε
theorem minty (E : EB) (x : ℝ) : (∀ y,0≤E.F x y)↔(∀ y,E.F y x≤0) := by
  constructor
  · intro h y; linarith [E.mono x y,h y]
  · intro h y
    by_contra! hn
    have he : 0< -E.F x y/2 := by linarith
    obtain ⟨δ,hδ,hupper⟩:=E.upper x y y _ he
    let t : ℝ := min δ 1/2
    have ht : 0<t := div_pos (lt_min hδ zero_lt_one) (by norm_num)
    have htδ : t≤δ := by unfold t; linarith [min_le_left δ 1]
    have ht1 : t≤1 := by unfold t; linarith [min_le_right δ 1]
    let z : ℝ := (1-t)*x+t*y
    have hc:=E.convex z x y t (le_of_lt ht) ht1
    change E.F z z≤(1-t)*E.F z x+t*E.F z y at hc
    rw [E.diag] at hc
    have hz : 0≤E.F z y := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (h z)]
    have hu := hupper t (le_of_lt ht) htδ ht1
    change E.F z y≤_ at hu
    linarith
noncomputable def model : EB where
  F:=fun x y=>y-x
  diag:=sub_self
  mono:=by intros; linarith
  upper:=by
    intro x y z ε he
    have hp : 0< |z-x|+1 := by linarith [abs_nonneg (z-x)]
    refine ⟨ε/(|z-x|+1),div_pos he hp,?_⟩
    intro t ht hδ ht1
    have h := (le_div_iff₀ hp).mp hδ
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs (z-x)) ht
    nlinarith
  convex:=by intros; ring_nf; linarith
  lower:=by
    intro x y ε he; refine ⟨ε,he,?_⟩
    intro z h
    have hh := (abs_lt.mp h).1
    linarith
#print axioms minty
#print axioms model
end LeanMathProofs.Range0501_0550.N0534
