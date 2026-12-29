import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0880
/-- A reduced positive rational ratio p/q yielding an infinite integer progression has q=1. -/
theorem denominator_one (p q : ℕ) (hq : 0<q) (hc : Nat.Coprime q p)
    (g : ℕ → ℕ) (hg : 0<g 0)
    (h : ∀ n, q*g (n+1)=p*g n) : q=1 := by
  have hi (n : ℕ) : q^n*g n=p^n*g 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        q^(n+1)*g (n+1) = q^n*(q*g (n+1)) := by ring
        _ = p*(q^n*g n) := by rw [h]; ring
        _ = p^(n+1)*g 0 := by rw [ih]; ring
  have hd (n : ℕ) : q^n∣g 0 := by
    have hdiv : q^n∣p^n*g 0 := ⟨g n,(hi n).symm⟩
    exact ((hc.pow_left n).pow_right n).dvd_of_dvd_mul_left hdiv
  by_contra! hne
  have hq2 : 1<q := by omega
  have hl : g 0 < q^(g 0) := Nat.lt_pow_self hq2
  exact (not_lt_of_ge (Nat.le_of_dvd hg (hd (g 0)))) hl

/-- Positive infinite arithmetic progression cannot have negative difference. -/
theorem nonnegative_difference (a d : ℤ) (h : ∀ n : ℕ, 0<a+(n:ℤ)*d) : 0≤d := by
  by_contra! hd
  have ha : 0<a := by simpa using h 0
  have h' := h a.toNat
  rw [Int.toNat_of_nonneg ha.le] at h'
  nlinarith [mul_nonneg (show 0≤a by omega) (show 0≤ -d-1 by omega)]

/-- The recurrence is the exact cross-multiplied geometric ratio (a+d)/a. -/
theorem shared_progressions (a d : ℕ) (ha : 0<a) (g : ℕ → ℕ)
    (hg : g 0=a) (h : ∀ n, a*g (n+1)=(a+d)*g n) :
    ∀ n, ∃ m : ℕ, g n=a+m*d := by
  let b := a+d
  let c := Nat.gcd a b
  let q := a/c
  let p := b/c
  have hc : 0<c := Nat.gcd_pos_of_pos_left b ha
  have haq : q*c=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hbp : p*c=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hq : 0<q := Nat.div_gcd_pos_of_pos_left b ha
  have hpq : Nat.Coprime q p := Nat.coprime_div_gcd_div_gcd hc
  have hr (n : ℕ) : q*g (n+1)=p*g n := by
    have hn := h n
    change a*g (n+1)=b*g n at hn
    rw [←haq,←hbp] at hn
    apply Nat.eq_of_mul_eq_mul_left hc
    nlinarith [show c*(q*g (n+1))=(q*c)*g (n+1) by ring,
      show c*(p*g n)=(p*c)*g n by ring]
  have hq1 := denominator_one p q hq hpq g (by rw [hg]; exact ha) hr
  have hgstep (n : ℕ) : g (n+1)=p*g n := by simpa [hq1] using hr n
  have hp : a*p=a+d := by
    have h0 := h 0
    rw [hgstep,hg] at h0
    have he : a*(a*p)=a*(a+d) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left ha he
  intro n
  induction n with
  | zero => exact ⟨0,by simp [hg]⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨1+p*m,?_⟩
    rw [hgstep,hm]
    calc
      p*(a+m*d) = a*p+p*m*d := by ring
      _ = a+(1+p*m)*d := by rw [hp]; ring
#print axioms denominator_one
#print axioms nonnegative_difference
#print axioms shared_progressions
end LeanMathProofs.Range0851_0900.N0880
