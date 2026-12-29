import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- D. Pečarić, J. Pečarić, J. Miao, DOI 10.3390/axioms14080563,
   Theorem 9 Eq.(41), Section 4; finite-distribution comparison. -/
namespace LeanMathProofs.Range0551_0600.N0556
open Set Finset
open scoped BigOperators
private theorem chord {f : ℝ→ℝ} (hf : ConvexOn ℝ (Ici 0) f) {a b : ℝ} (ha : 0≤a) (hab : a<b)
    (x : ℝ) (hx : 0≤x) :
    (a≤x∧x≤b → f x≤((b-x)*f a+(x-a)*f b)/(b-a)) ∧
    (x≤a ∨ b≤x → ((b-x)*f a+(x-a)*f b)/(b-a)≤f x) := by
  have hp : 0<b-a := sub_pos.mpr hab
  have hb : 0≤b := ha.trans hab.le
  constructor
  · intro h
    have H := hf.2 ha hb (div_nonneg (sub_nonneg.mpr h.2) hp.le)
      (div_nonneg (sub_nonneg.mpr h.1) hp.le)
      (by field_simp [hp.ne'] : (b-x)/(b-a)+(x-a)/(b-a)=1)
    simp only [smul_eq_mul] at H
    have he : (b-x)/(b-a)*a+(x-a)/(b-a)*b=x := by field_simp [hp.ne']; ring
    rw [he] at H
    convert H using 1; ring
  · rintro (h|h)
    · have hxb : 0<b-x := by linarith
      have H := hf.2 hx hb (div_nonneg hp.le hxb.le) (div_nonneg (sub_nonneg.mpr h) hxb.le)
        (by field_simp [hxb.ne'] : (b-a)/(b-x)+(a-x)/(b-x)=1)
      simp only [smul_eq_mul] at H
      rw [show (b-a)/(b-x)*x+(a-x)/(b-x)*b=a by field_simp [hxb.ne']; ring] at H
      apply (div_le_iff₀ hp).mpr
      have H' := (le_div_iff₀ hxb).mp (show f a≤((b-a)*f x+(a-x)*f b)/(b-x) by convert H using 1; ring)
      linarith
    · have hxa : 0<x-a := by linarith
      have H := hf.2 ha hx (div_nonneg (sub_nonneg.mpr h) hxa.le) (div_nonneg hp.le hxa.le)
        (by field_simp [hxa.ne'] : (x-b)/(x-a)+(b-a)/(x-a)=1)
      simp only [smul_eq_mul] at H
      rw [show (x-b)/(x-a)*a+(b-a)/(x-a)*x=b by field_simp [hxa.ne']; ring] at H
      apply (div_le_iff₀ hp).mpr
      have H' := (le_div_iff₀ hxa).mp (show f b≤((x-b)*f a+(b-a)*f x)/(x-a) by convert H using 1; ring)
      linarith
noncomputable def divergence {ι : Type*} [Fintype ι] (f : ℝ→ℝ) (p q : ι→ℝ) := ∑ i,q i*f (p i/q i)
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ℝ→ℝ} (hf : ConvexOn ℝ (Ici 0) f) (p q : ι→ℝ) (P Q : κ→ℝ)
    (hp : ∀ i,0≤p i) (hP : ∀ i,0≤P i) (hq : ∀ i,0<q i) (hQ : ∀ i,0<Q i)
    (hps : ∑ i,p i=1) (hqs : ∑ i,q i=1) (hPs : ∑ i,P i=1) (hQs : ∑ i,Q i=1)
    {a b : ℝ} (ha : 0≤a) (ha1 : a≤1) (hb1 : 1≤b)
    (hinside : ∀ i,a≤p i/q i∧p i/q i≤b) (houtside : ∀ i,P i/Q i≤a ∨ b≤P i/Q i) :
    divergence f p q≤divergence f P Q := by
  by_cases he : a=b
  · have haone : a=1 := by linarith
    have hi (i : ι) : p i/q i=1 := by linarith [(hinside i).1,(hinside i).2]
    have hJ := hf.map_sum_le (t := (univ : Finset κ)) (w := Q) (p := fun i=>P i/Q i)
      (fun i _=>(hQ i).le) hQs (fun i _=>div_nonneg (hP i) (hQ i).le)
    simp only [smul_eq_mul] at hJ
    have hEq : (∑ i,Q i*(P i/Q i))=1 := by
      calc
        _ = ∑ i,P i := by apply sum_congr rfl; intro i _; field_simp [(hQ i).ne']
        _ = 1 := hPs
    rw [hEq] at hJ
    unfold divergence
    simp_rw [hi,← sum_mul,hqs,one_mul]
    exact hJ
  · have hab : a<b := lt_of_le_of_ne (ha1.trans hb1) he
    let g (x : ℝ) := ((b-x)*f a+(x-a)*f b)/(b-a)
    have h1 := sum_le_sum (s := (univ : Finset ι)) (fun i _=>mul_le_mul_of_nonneg_left ((chord hf ha hab _ (div_nonneg (hp i) (hq i).le)).1 (hinside i)) (hq i).le)
    have h2 := sum_le_sum (s := (univ : Finset κ)) (fun i _=>mul_le_mul_of_nonneg_left ((chord hf ha hab _ (div_nonneg (hP i) (hQ i).le)).2 (houtside i)) (hQ i).le)
    have hmid1 : (∑ i,q i*g (p i/q i))=((b-1)*f a+(1-a)*f b)/(b-a) := by
      have hh (i : ι) : q i*g (p i/q i)=((b*q i-p i)*f a+(p i-a*q i)*f b)/(b-a) := by unfold g; field_simp [(hq i).ne',sub_ne_zero.mpr hab.ne']; ring
      simp_rw [hh,← sum_div,sum_add_distrib,← sum_mul,sum_sub_distrib,← mul_sum,hps,hqs,mul_one]
    have hmid2 : (∑ i,Q i*g (P i/Q i))=((b-1)*f a+(1-a)*f b)/(b-a) := by
      have hh (i : κ) : Q i*g (P i/Q i)=((b*Q i-P i)*f a+(P i-a*Q i)*f b)/(b-a) := by unfold g; field_simp [(hQ i).ne',sub_ne_zero.mpr hab.ne']; ring
      simp_rw [hh,← sum_div,sum_add_distrib,← sum_mul,sum_sub_distrib,← mul_sum,hPs,hQs,mul_one]
    change (∑ i,q i*f (p i/q i))≤∑ i,Q i*f (P i/Q i)
    exact h1.trans (hmid1.le.trans (hmid2.ge.trans h2))
#print axioms solution
end LeanMathProofs.Range0551_0600.N0556
