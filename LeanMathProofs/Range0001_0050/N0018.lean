import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace LeanMathProofs.Range0001_0050.N0018

private theorem cube_gap_bound (P Q R k : ℤ)
    (hP : 0<P) (hQ : 0<Q) (hR : 0<R)
    (hd : P-Q=R*k)
    (hgap : P^3-Q^3 > 3*P*Q*R+R^3) :
    2*(3*P*Q*R+4*R^3) ≤ P^3-Q^3 := by
  have hidentity : P^3-Q^3=(P-Q)^3+3*P*Q*(P-Q) := by ring
  have hd0 : 0 ≤ P-Q := by
    have hpq : Q ≤ P := by
      by_contra h
      have hpq' : P ≤ Q := le_of_lt (lt_of_not_ge h)
      have hpow : P^3 ≤ Q^3 := pow_le_pow_left₀ hP.le hpq' 3
      have hnn : 0 ≤ 3*P*Q*R+R^3 := by positivity
      linarith
    exact sub_nonneg.mpr hpq
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k ≤ 1 := by omega
    have hle : P-Q ≤ R := by
      calc
        P-Q = R*k := hd
        _ ≤ R*1 := mul_le_mul_of_nonneg_left hk1 hR.le
        _ = R := by ring
    have hpow : (P-Q)^3 ≤ R^3 := pow_le_pow_left₀ hd0 hle 3
    have hterm : 3*P*Q*(P-Q) ≤ 3*P*Q*R :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hle : 2*R ≤ P-Q := by
    calc
      2*R = R*2 := by ring
      _ ≤ R*k := mul_le_mul_of_nonneg_left hk2 hR.le
      _ = P-Q := hd.symm
  have hpow : (2*R)^3 ≤ (P-Q)^3 :=
    pow_le_pow_left₀ (by positivity) hle 3
  have hterm : 3*P*Q*(2*R) ≤ 3*P*Q*(P-Q) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  calc
    2*(3*P*Q*R+4*R^3) = (2*R)^3 + 3*P*Q*(2*R) := by ring
    _ ≤ (P-Q)^3+3*P*Q*(P-Q) := add_le_add hpow hterm
    _ = P^3-Q^3 := hidentity.symm

/-- Mathematical Reflections 2026 issue 2, S728 (Alessandro Ventullo).
    The conclusion is multiplied by 2 to avoid any truncating division.
    Source: https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-02/mr_2_2026_problems.pdf -/
theorem math_reflections_2026_s728 (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpm : p % r = 1) (hqm : q % r = 1)
    (hgap : (p:ℤ)^3-(q:ℤ)^3 > 3*(p:ℤ)*(q:ℤ)*(r:ℤ)+(r:ℤ)^3) :
    2*(3*(p:ℤ)*(q:ℤ)*(r:ℤ)+4*(r:ℤ)^3) ≤ (p:ℤ)^3-(q:ℤ)^3 := by
  have ep : (p:ℤ) = 1+(r:ℤ)*((p/r:ℕ):ℤ) := by
    have e := Nat.mod_add_div p r
    rw [hpm] at e
    exact_mod_cast e.symm
  have eq : (q:ℤ) = 1+(r:ℤ)*((q/r:ℕ):ℤ) := by
    have e := Nat.mod_add_div q r
    rw [hqm] at e
    exact_mod_cast e.symm
  have hdiff : (p:ℤ)-(q:ℤ) = (r:ℤ)*(((p/r:ℕ):ℤ)-((q/r:ℕ):ℤ)) := by
    calc
      (p:ℤ)-(q:ℤ) = (1+(r:ℤ)*((p/r:ℕ):ℤ))-(1+(r:ℤ)*((q/r:ℕ):ℤ)) :=
        congrArg₂ (· - ·) ep eq
      _ = (r:ℤ)*(((p/r:ℕ):ℤ)-((q/r:ℕ):ℤ)) := by ring
  exact cube_gap_bound p q r _ (by exact_mod_cast hp.pos)
    (by exact_mod_cast hq.pos) (by exact_mod_cast hr.pos) hdiff hgap

#print axioms math_reflections_2026_s728
end LeanMathProofs.Range0001_0050.N0018
