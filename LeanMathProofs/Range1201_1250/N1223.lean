import Mathlib.Tactic
/-! Bass, A New Product Growth Model for Consumer Durables,
Management Science 15 (1969), 215–227, p.219 peak cumulative share
(q−p)/(2q) for p≤q. Continuous normalized sales profile at share F;
p is innovation coefficient, q imitation coefficient. -/
namespace LeanMathProofs.Range1201_1250.N1223
noncomputable def rate (p q F : ℝ) := (p+q*F)*(1-F)
noncomputable def peak (p q : ℝ) := (q-p)/(2*q)

theorem completed_square {p q : ℝ} (hq : 0<q) (F : ℝ) :
    (p+q)^2/(4*q)-rate p q F=q*(F-peak p q)^2 := by
  unfold rate peak
  field_simp
  ring

theorem interior_peak {p q : ℝ} (hp : 0≤p) (hpq : p≤q) (hq : 0<q) :
    0≤peak p q ∧ peak p q≤1 ∧
      ∀ F : ℝ, rate p q F≤rate p q (peak p q) ∧
        (rate p q F=rate p q (peak p q) ↔ F=peak p q) := by
  have hp0 : 0≤peak p q := by unfold peak; exact div_nonneg (sub_nonneg.mpr hpq) (by positivity)
  have hp1 : peak p q≤1 := by
    unfold peak; apply (div_le_iff₀ (by positivity : 0<2*q)).2; linarith
  refine ⟨hp0,hp1,?_⟩
  intro F
  have hEq := completed_square (p:=p) hq (peak p q)
  simp at hEq
  have h := completed_square (p:=p) hq F
  constructor
  · linarith [mul_nonneg hq.le (sq_nonneg (F-peak p q))]
  · constructor
    · intro he
      have hz : q*(F-peak p q)^2=0 := by linarith
      rcases mul_eq_zero.mp hz with hz|hz
      · exact False.elim (hq.ne' hz)
      · nlinarith
    · intro he; rw [he]

theorem nontrivial_model : peak 1 3=(1/3 : ℝ) ∧ rate 1 3 (1/3)=4/3 := by
  norm_num [peak,rate]
#print axioms completed_square
#print axioms interior_peak
#print axioms nontrivial_model
end LeanMathProofs.Range1201_1250.N1223
