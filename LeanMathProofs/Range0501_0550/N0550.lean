import Mathlib.Tactic
/- Lahwate, Ighachane, El Moutawakil, DOI 10.7153/jmi-2025-19-34,
   Theorem 2.6 Eq. (2.1), p.543. -/
namespace LeanMathProofs.Range0501_0550.N0550
open Set Finset
open scoped BigOperators
def MConvex (f : ℝ→ℝ) (m B : ℝ) : Prop :=
    ∀ x∈Set.Icc 0 B, ∀ y∈Set.Icc 0 B, ∀ t∈Set.Icc 0 1,
      f (t*x+m*(1-t)*y)≤t*f x+m*(1-t)*f y

theorem solution {f : ℝ→ℝ} {m B u v t : ℝ} (hm : m∈Set.Icc 0 1)
    (hf : MConvex f m B) (hu : u∈Set.Icc 0 B) (hv : v∈Set.Icc 0 B)
    (N : ℕ) (ht : 0≤t) (htN : t≤1/(2:ℝ)^N) :
    f (t*u+m*(1-t)*v)+
      (∑ k ∈ range N, (2:ℝ)^(k+1)*t*
        ((m*f v+f ((m*((2:ℝ)^k-1)*v+u)/(2:ℝ)^k))/2-
          f ((m*((2:ℝ)^(k+1)-1)*v+u)/(2:ℝ)^(k+1))))≤t*f u+m*(1-t)*f v := by
  let z (k : ℕ) := (m*((2:ℝ)^k-1)*v+u)/(2:ℝ)^k
  have hp (k : ℕ) : 0<(2:ℝ)^k := by positivity
  have hbase (k : ℕ) : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num) 
  have hz (k : ℕ) : z k∈Set.Icc 0 B := by
    have ha : 0≤(2:ℝ)^k-1 := sub_nonneg.mpr (hbase k)
    have hb : 0≤v := hv.1
    have hc : 0≤u := hu.1
    have hB : 0≤B := hc.trans hu.2
    have hmV : m*v≤B := (mul_le_mul_of_nonneg_right hm.2 hb).trans (by simpa using hv.2)
    constructor
    · have hm0 := hm.1
      unfold z; positivity
    · apply (div_le_iff₀ (hp k)).mpr
      have H := mul_le_mul_of_nonneg_right hmV ha
      nlinarith [hu.2]
  have hzn : z 0=u := by simp [z]
  have htel (n : ℕ) :
      (∑ k ∈ range n, (2:ℝ)^(k+1)*t*((m*f v+f (z k))/2-f (z (k+1)))) =
        t*f u + m*((2:ℝ)^n-1)*t*f v - (2:ℝ)^n*t*f (z n) := by
    induction n with
    | zero => simp [hzn]
    | succ n ih =>
        rw [sum_range_succ,ih,pow_succ]
        ring
  have ht' : (2:ℝ)^N*t∈Set.Icc 0 1 := ⟨by positivity,by
    have h := (le_div_iff₀ (hp N)).mp htN
    nlinarith⟩
  have H := hf (z N) (hz N) v hv ((2:ℝ)^N*t) ht'
  have he : (2:ℝ)^N*t*z N+m*(1-(2:ℝ)^N*t)*v=t*u+m*(1-t)*v := by
    dsimp [z]
    field_simp [(hp N).ne']
    ring
  rw [he] at H
  change f (t*u+m*(1-t)*v)+(∑ k∈range N,(2:ℝ)^(k+1)*t*((m*f v+f (z k))/2-f (z (k+1))))≤_
  rw [htel]
  linarith
#print axioms solution
end LeanMathProofs.Range0501_0550.N0550
