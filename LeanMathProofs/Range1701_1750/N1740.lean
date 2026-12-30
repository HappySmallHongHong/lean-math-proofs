import Mathlib
namespace LeanMathProofs.Range1701_1750.N1740
/- Changat et al., JCMCC130 (2026), Proposition3.1: two profile center cases in book graph, distances explicitly encoded from page-square geometry. -/
inductive V (n:ℕ) where | u | v | x (i:Fin n) | y (i:Fin n)
deriving DecidableEq
def dist {n:ℕ} : V n→V n→ℕ
| .u,.u | .v,.v => 0
| .u,.v | .v,.u => 1
| .u,.x _ | .x _,.u | .v,.y _ | .y _,.v => 1
| .u,.y _ | .y _,.u | .v,.x _ | .x _,.v => 2
| .x i,.x j | .y i,.y j => if i=j then 0 else 2
| .x i,.y j | .y j,.x i => if i=j then 1 else 3
def radius {n:ℕ} (a b z:V n) := max (dist a z) (dist b z)
theorem v_x_centers {n:ℕ} (i:Fin n) (z:V n) :
    radius .v (.x i) z≤1 ↔ z=.u ∨ z=.y i := by
  cases z with
  | u => simp [radius,dist]
  | v => simp [radius,dist]
  | x j => simp [radius,dist]
  | y j => by_cases h:i=j <;> simp [radius,dist,h,eq_comm]
theorem two_x_center {n:ℕ} (i j:Fin n) (hne:i≠j) (z:V n) :
    radius (.x i) (.x j) z≤1 ↔ z=.u := by
  cases z with
  | u => simp [radius,dist]
  | v => simp [radius,dist]
  | x k =>
    by_cases h:i=k <;> by_cases h':j=k <;> simp_all [radius,dist]
  | y k =>
    by_cases h:i=k <;> by_cases h':j=k <;> simp_all [radius,dist]
theorem min_radius_vx {n:ℕ} (i:Fin n) (z:V n) : 1≤radius .v (.x i) z := by
  cases z <;> simp [radius,dist]
theorem min_radius_xx {n:ℕ} (i j:Fin n) (hne:i≠j) (z:V n) : 1≤radius (.x i) (.x j) z := by
  cases z with
  | u => simp [radius,dist]
  | v => simp [radius,dist]
  | x k => by_cases h:i=k <;> by_cases h':j=k <;> simp_all [radius,dist]
  | y k => by_cases h:i=k <;> by_cases h':j=k <;> simp_all [radius,dist]
#print axioms min_radius_xx
#print axioms v_x_centers
#print axioms two_x_center
#print axioms min_radius_vx
end LeanMathProofs.Range1701_1750.N1740
