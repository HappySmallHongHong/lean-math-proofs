import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1332
/-! UKMT Maclaurin2023 question 4. Positive red/yellow/blue counts r,y,b in geometric progression, b−r=30.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Maclaurin_2023_Paper-3.pdf#page=3 -/
theorem classify (r y b : ℕ) (hr : 0<r) (hy : 0<y) (hb : b=r+30)
    (h : y*y=r*b) : (r=2 ∧ y=8) ∨ (r=10 ∧ y=20) ∨ (r=24 ∧ y=36) ∨ (r=98 ∧ y=112) := by
  have hrz : (0:ℤ)<r := by exact_mod_cast hr
  have hyz : (0:ℤ)<y := by exact_mod_cast hy
  have hz : (y:ℤ)^2=(r:ℤ)*((r:ℤ)+30) := by
    rw [hb] at h
    exact_mod_cast (by nlinarith only [h] : y^2=r*(r+30))
  have hylt : (y:ℤ)<(r:ℤ)+15 := by
    by_contra hh
    have hh' : 0≤(y:ℤ)-((r:ℤ)+15) := by omega
    have := mul_nonneg hh' (show 0≤(y:ℤ)+(r:ℤ)+15 by omega)
    nlinarith only [hz,this]
  let u : ℤ := (r:ℤ)+15-(y:ℤ)
  let v : ℤ := (r:ℤ)+15+(y:ℤ)
  have hu : 0<u := by dsimp [u]; omega
  have huv : u<v := by dsimp [u,v]; omega
  have hp : u*v=225 := by dsimp [u,v]; nlinarith only [hz]
  have hub : u<15 := by
    by_contra hh
    have hq : 0 ≤ (u-15)*(v-15) := mul_nonneg (by omega) (by omega)
    nlinarith only [hp,hq,show 30<u+v by omega]
  have hsum : u+v=2*(r:ℤ)+30 := by dsimp [u,v]; ring
  have hdiff : v-u=2*(y:ℤ) := by dsimp [u,v]; ring
  interval_cases u <;> simp_all <;> omega
theorem attainable :
    (∃ r y b : ℕ, r=2 ∧ y=8 ∧ b=r+30 ∧ y*y=r*b) ∧
    (∃ r y b : ℕ, r=10 ∧ y=20 ∧ b=r+30 ∧ y*y=r*b) ∧
    (∃ r y b : ℕ, r=24 ∧ y=36 ∧ b=r+30 ∧ y*y=r*b) ∧
    (∃ r y b : ℕ, r=98 ∧ y=112 ∧ b=r+30 ∧ y*y=r*b) := by
  exact ⟨⟨2,8,32,by decide,by decide,by decide,by decide⟩,
    ⟨10,20,40,by decide,by decide,by decide,by decide⟩,
    ⟨24,36,54,by decide,by decide,by decide,by decide⟩,
    ⟨98,112,128,by decide,by decide,by decide,by decide⟩⟩
#print axioms classify
#print axioms attainable
end LeanMathProofs.Range1301_1350.N1332
