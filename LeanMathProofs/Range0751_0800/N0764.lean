import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0764
open Finset
def IntegralAt (a r : ℝ) (k : ℕ) : Prop := ∃ z : ℤ, (z:ℝ)=a*r^k
lemma forced (a r : ℝ) (h2 : a+a*r=40) (h3 : a+a*r+a*r^2=76)
  (h4 : a+a*r+a*r^2+a*r^3=130) : a=16 ∧ r=3/2 := by
  have hA : a*r^2=36 := by linarith
  have hB : a*r^3=54 := by linarith
  have hr : r=3/2 := by nlinarith [congrArg (fun t : ℝ => t*r) hA]
  rw [hr] at h2
  exact ⟨by linarith,hr⟩
lemma integral_criterion (k : ℕ) : IntegralAt 16 (3/2) k ↔ k≤4 := by
  constructor
  · rintro ⟨z,hz⟩
    by_contra! hk
    rw [div_pow] at hz
    have heR : (z:ℝ)*(2:ℝ)^k=16*(3:ℝ)^k := by
      have hne : (2:ℝ)^k≠0 := by positivity
      field_simp [hne] at hz
      linarith
    have he : z*(2:ℤ)^k=16*(3:ℤ)^k := by exact_mod_cast heR
    have he' : z*(2:ℤ)^(k-4)=(3:ℤ)^k := by
      have hpow : (2:ℤ)^k=16*(2:ℤ)^(k-4) := by
        calc
          (2:ℤ)^k = (2:ℤ)^(4+(k-4)) := by congr 1; omega
          _ = _ := by rw [pow_add]; norm_num
      rw [hpow] at he
      nlinarith only [he]
    have hd : 2∣(2:ℤ)^(k-4) := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show k-4≠0 by omega)
      rw [hl,pow_succ]
      exact dvd_mul_left _ _
    have hd' : (2:ℤ)∣3^k := he' ▸ (dvd_mul_of_dvd_right hd z)
    have hodd : Odd ((3:ℤ)^k) := (show Odd (3:ℤ) by decide).pow
    obtain ⟨u,hu⟩ := hodd
    obtain ⟨v,hv⟩ := hd'
    omega
  · intro hk
    interval_cases k
    · exact ⟨16,by norm_num⟩
    · exact ⟨24,by norm_num⟩
    · exact ⟨36,by norm_num⟩
    · exact ⟨54,by norm_num⟩
    · exact ⟨81,by norm_num⟩
noncomputable def integers (a r : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range 20).filter (IntegralAt a r)
theorem solution (a r : ℝ) (h2 : a+a*r=40) (h3 : a+a*r+a*r^2=76)
  (h4 : a+a*r+a*r^2+a*r^3=130) : (integers a r).card=5 := by
  rcases forced a r h2 h3 h4 with ⟨rfl,rfl⟩
  have h : integers 16 (3/2)=Finset.range 5 := by
    classical
    ext k
    simp [integers,integral_criterion]
    omega
  rw [h]
  decide
#print axioms solution
end LeanMathProofs.Range0751_0800.N0764
