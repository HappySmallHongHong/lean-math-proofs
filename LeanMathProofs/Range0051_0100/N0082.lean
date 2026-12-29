import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
Ando (2011), as stated in Shi and Wu (2012), Theorem 1.1, eq. 1.1.
https://epa.oszk.hu/05400/05408/00029/pdf/EPA05408_AMAPN_2012_1_21-24.pdf#page=1
-/
namespace LeanMathProofs.Range0051_0100.N0082
noncomputable section

def gap (x y z t : ℝ) : ℝ :=
  t^2*(x^3+y^3+z^3)+(t^4-2*t)*(x^2*y+y^2*z+z^2*x)-
  ((2*t^3-1)*(x*y^2+y*z^2+z*x^2)+(3*t^4-6*t^3+3*t^2-6*t+3)*x*y*z)

private theorem rotate (x y z t : ℝ) : gap x y z t = gap y z x t := by
  unfold gap
  ring

private theorem ordered (x y z t : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z) :
    0 ≤ gap x y z t ∧ (gap x y z t = 0 ↔
      (x=y ∧ y=z) ∨ (x=0 ∧ z=t*y) ∨ (x=0 ∧ y=0 ∧ t=0)) := by
  let u := y-x
  let v := z-x
  have hu : 0 ≤ u := sub_nonneg.mpr hxy
  have hv : 0 ≤ v := sub_nonneg.mpr hxz
  have hC : 0 < t^2-t+1 := by nlinarith [sq_nonneg (t-1/2)]
  have hQ : 0 ≤ u^2-u*v+v^2 := by nlinarith [sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]
  have hA : 0 ≤ x*(t^2-t+1)^2*(u^2-u*v+v^2) := by positivity
  have hB : 0 ≤ (t*u-v)^2*(t^2*v+u) := by positivity
  have hgap : gap x y z t = x*(t^2-t+1)^2*(u^2-u*v+v^2)+(t*u-v)^2*(t^2*v+u) := by
    unfold gap u v
    ring
  constructor
  · linarith
  · constructor
    · intro he
      have hAz : x*(t^2-t+1)^2*(u^2-u*v+v^2)=0 := by linarith
      have hBz : (t*u-v)^2*(t^2*v+u)=0 := by linarith
      by_cases hxx : x=0
      · rcases mul_eq_zero.mp hBz with h1|h1
        · right; left
          refine ⟨hxx, ?_⟩
          have h2 := pow_eq_zero h1
          dsimp [u,v] at h2
          rw [hxx] at h2
          simp only [sub_zero] at h2
          linarith
        · have hprod : 0 ≤ t^2*v := by positivity
          have huz : u=0 := by linarith
          have htprod : t^2*v=0 := by linarith
          rcases mul_eq_zero.mp htprod with ht|hvz
          · right; right
            exact ⟨hxx, by dsimp [u] at huz; linarith, pow_eq_zero ht⟩
          · left
            dsimp [u,v] at huz hvz
            exact ⟨by linarith, by linarith⟩
      · left
        have hqz : u^2-u*v+v^2=0 :=
          (mul_eq_zero.mp hAz).resolve_left (mul_ne_zero hxx (pow_ne_zero 2 hC.ne'))
        have hz1 : u=0 := by nlinarith [sq_nonneg (u-v),sq_nonneg v]
        have hz2 : v=0 := by nlinarith [sq_nonneg (u-v),sq_nonneg u]
        dsimp [u,v] at hz1 hz2
        constructor <;> linarith
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2,h3⟩)
      · subst y
        subst z
        unfold gap
        ring
      · rw [h1,h2]
        unfold gap
        ring
      · rw [h1,h2,h3]
        unfold gap
        ring
/-- The equality alternatives express the cyclic ratios (t:0:1) including degenerate t=0. -/
theorem solution (x y z t : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0≤gap x y z t ∧ (gap x y z t=0 ↔
      (x=y ∧ y=z) ∨ (x=0 ∧ z=t*y) ∨ (y=0 ∧ x=t*z) ∨ (z=0 ∧ y=t*x)) := by
  have hrot := rotate x y z t
  have hrot2 := rotate y z x t
  have e1 : (gap x y z t = 0 → (x=y ∧ y=z) ∨ (x=0 ∧ z=t*y) ∨
      (y=0 ∧ x=t*z) ∨ (z=0 ∧ y=t*x)) ∧ 0≤gap x y z t := by
    by_cases hxy : x≤y
    · by_cases hxz : x≤z
      · obtain ⟨hn, he⟩ := ordered x y z t hx hxy hxz
        refine ⟨?_,hn⟩
        intro h
        rcases he.mp h with h|h|⟨h1,h2,h3⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; left
          exact ⟨h2, by simp [h1,h3]⟩
      · have hzx : z≤x := le_of_lt (lt_of_not_ge hxz)
        have hzy : z≤y := hzx.trans hxy
        obtain ⟨hn,he⟩ := ordered z x y t hz hzx hzy
        rw [hrot,hrot2]
        refine ⟨?_,hn⟩
        intro h
        rcases he.mp h with ⟨h1,h2⟩|h|⟨h1,h2,h3⟩
        · exact Or.inl ⟨h2,h2.symm.trans h1.symm⟩
        · exact Or.inr (Or.inr (Or.inr h))
        · right; left
          exact ⟨h2, by simp [h1,h3]⟩
    · have hyx : y≤x := le_of_lt (lt_of_not_ge hxy)
      by_cases hyz : y≤z
      · obtain ⟨hn,he⟩ := ordered y z x t hy hyz hyx
        rw [hrot]
        refine ⟨?_,hn⟩
        intro h
        rcases he.mp h with ⟨h1,h2⟩|h|⟨h1,h2,h3⟩
        · exact Or.inl ⟨h2.symm.trans h1.symm,h1⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · right; right; right
          exact ⟨h2, by simp [h1,h3]⟩
      · have hzy : z≤y := le_of_lt (lt_of_not_ge hyz)
        obtain ⟨hn,he⟩ := ordered z x y t hz (hzy.trans hyx) hzy
        rw [hrot,hrot2]
        refine ⟨?_,hn⟩
        intro h
        rcases he.mp h with ⟨h1,h2⟩|h|⟨h1,h2,h3⟩
        · exact Or.inl ⟨h2,h2.symm.trans h1.symm⟩
        · exact Or.inr (Or.inr (Or.inr h))
        · right; left
          exact ⟨h2, by simp [h1,h3]⟩
  refine ⟨e1.2,e1.1,?_⟩
  rintro (⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩)
  · subst y
    subst z
    unfold gap
    ring
  · rw [h1,h2]
    unfold gap
    ring
  · rw [h1,h2]
    unfold gap
    ring
  · rw [h1,h2]
    unfold gap
    ring
#print axioms solution
end
end LeanMathProofs.Range0051_0100.N0082
