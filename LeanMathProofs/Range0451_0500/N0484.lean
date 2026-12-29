import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-67, Theorem 2.2 and Corollary 2.3, pp.1127–28. -/
namespace LeanMathProofs.Range0451_0500.N0484
open Real Finset
open scoped BigOperators

noncomputable def G {ι : Type*} [Fintype ι] (w x : ι → ℝ) :=
  exp (∑ i, w i * log (x i))
noncomputable def C (m M s : ℝ) := max (m^(s-1)) (M^(s-1))

theorem geometric_eq_product {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    G w x = ∏ i, (x i)^w i := by
  unfold G
  rw [Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [rpow_def_of_pos (hx i), mul_comm]

private theorem diagonal {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1) {x : ℝ} (hx : 0<x) :
    G w (fun _ => x) = x := by
  unfold G
  rw [← sum_mul, hw, one_mul, exp_log hx]

private theorem boxed {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0<w i) (hs : ∑ i,w i=1) {m M : ℝ} (hm : 0<m) (hx : ∀ i,m≤x i∧x i≤M) :
    m≤G w x ∧ G w x≤M := by
  have hM : 0<M := by
    by_contra! h
    have h0 : ∀ i, False := fun i => (not_lt_of_ge (hx i).2) (lt_of_le_of_lt h (hm.trans_le (hx i).1))
    have hh : ∑ i,w i=0 := sum_eq_zero (fun i _ => (h0 i).elim)
    linarith
  have hl := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (log_le_log hm (hx i).1) (hw i).le)
  have hr := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (log_le_log (hm.trans_le (hx i).1) (hx i).2) (hw i).le)
  rw [← sum_mul,hs,one_mul] at hl hr
  unfold G
  exact ⟨by rw [← exp_log hm]; exact exp_le_exp.mpr hl,
         by rw [← exp_log hM]; exact exp_le_exp.mpr hr⟩

private theorem scalar_bound {m M y s : ℝ} (hm : 0<m) (hmy : m≤y) (hyM : y≤M) :
    y^(s-1) ≤ C m M s := by
  unfold C
  by_cases h : 1≤s
  · exact (rpow_le_rpow (hm.le.trans hmy) hyM (by linarith)).trans (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos hm hmy (by linarith)).trans (le_max_left _ _)

theorem solution {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0<w i) (hws : ∑ i,w i=1) (P : (ι → ℝ) → ℝ)
    (hP : ∀ x, (∀ i,0<x i) → G w x≤P x)
    (hD : ∀ x>0, P (fun _ => x)=x)
    {m M s c : ℝ} (hm : 0<m) (hM : m≤M) :
    (∀ x, (∀ i,m≤x i∧x i≤M) → (G w x)^s≤c*P x) ↔ C m M s≤c := by
  have hMp := hm.trans_le hM
  constructor
  · intro H
    apply max_le
    · have h := H (fun _ => m) (fun _=>⟨le_rfl,hM⟩)
      rw [diagonal w hws hm,hD m hm,show s=(s-1)+1 by ring,rpow_add hm,rpow_one] at h
      exact (mul_le_mul_right hm).mp h
    · have h := H (fun _ => M) (fun _=>⟨hM,le_rfl⟩)
      rw [diagonal w hws hMp,hD M hMp,show s=(s-1)+1 by ring,rpow_add hMp,rpow_one] at h
      exact (mul_le_mul_right hMp).mp h
  · intro H x hx
    obtain ⟨h1,h2⟩ := boxed w x hw hws hm hx
    have hG : 0<G w x := hm.trans_le h1
    have hc : 0≤c := (rpow_nonneg hm.le (s-1)).trans ((le_max_left _ _).trans H)
    calc
      (G w x)^s = (G w x)^(s-1)*G w x := by
        calc
          _ = (G w x)^((s-1)+1) := by congr 1; ring
          _ = _ := by rw [rpow_add hG,rpow_one]
      _ ≤ c*G w x := mul_le_mul_of_nonneg_right ((scalar_bound hm h1 h2).trans H) hG.le
      _ ≤ c*P x := mul_le_mul_of_nonneg_left (hP x (fun i => hm.trans_le (hx i).1)) hc

theorem equality_at_sharp {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i,0<w i) (hws : ∑ i,w i=1) (P : (ι→ℝ)→ℝ)
    (hP : ∀ x,(∀ i,0<x i) → G w x≤P x)
    (hD : ∀ x>0,P (fun _ => x)=x)
    (hstrict : ∀ x,(∀ i,0<x i) → G w x=P x → ∃ u, x=(fun _ => u))
    {m M s : ℝ} (hm : 0<m) (hM : m≤M) (x : ι→ℝ) (hx : ∀ i,m≤x i∧x i≤M) :
    (G w x)^s=C m M s*P x ↔
      (s<1 ∧ x=(fun _=>m)) ∨ (s=1 ∧ ∃ u∈Set.Icc m M,x=(fun _=>u)) ∨
      (1<s ∧ x=(fun _=>M)) := by
  obtain ⟨hl,hr⟩ := boxed w x hw hws hm hx
  have hGp := hm.trans_le hl
  have hMp := hm.trans_le hM
  have hC : 0<C m M s := (rpow_pos_of_pos hm _).trans_le (le_max_left _ _)
  have hfac : (G w x)^s=(G w x)^(s-1)*G w x := by
    calc
      _ = (G w x)^((s-1)+1) := by congr 1; ring
      _ = _ := by rw [rpow_add hGp,rpow_one]
  have hle : (G w x)^s≤C m M s*G w x := by rw [hfac]; exact mul_le_mul_of_nonneg_right (scalar_bound hm hl hr) hGp.le
  have hle2 := mul_le_mul_of_nonneg_left (hP x (fun i=>hm.trans_le (hx i).1)) hC.le
  have hc1 (h : s<1) : C m M s=m^(s-1) := max_eq_left (rpow_le_rpow_of_nonpos hm hM (by linarith))
  have hc2 (h : 1<s) : C m M s=M^(s-1) := max_eq_right (rpow_le_rpow hm.le hM (by linarith))
  constructor
  · intro H
    have hEQ : G w x=P x := (mul_right_inj' hC.ne').mp (le_antisymm hle2 (by linarith))
    obtain ⟨u,hu⟩ := hstrict x (fun i=>hm.trans_le (hx i).1) hEQ
    have hIU : Nonempty ι := by
      by_contra! H
      have hzero : ∑ i,w i=0 := sum_eq_zero (fun i _ => (H ⟨i⟩).elim)
      linarith
    obtain ⟨i⟩ := hIU
    have hU := hx i
    rw [hu] at hU
    have hUpos := hm.trans_le hU.1
    have hUg : G w x=u := by rw [hu,diagonal w hws hUpos]
    have he : (G w x)^(s-1)=C m M s := by
      apply (mul_left_inj' hGp.ne').mp
      rw [← hfac,H,hEQ]
    rw [hUg] at he
    rcases lt_trichotomy s 1 with Hs|rfl|Hs
    · left
      rw [hc1 Hs] at he
      have hu' := (rpow_left_inj hUpos.le hm.le (show s-1≠0 by linarith)).mp he
      exact ⟨Hs,by rw [hu]; funext j; exact hu'⟩
    · exact Or.inr (Or.inl ⟨rfl,u,hU,hu⟩)
    · right; right
      rw [hc2 Hs] at he
      have hu' := (rpow_left_inj hUpos.le hMp.le (show s-1≠0 by linarith)).mp he
      exact ⟨Hs,by rw [hu]; funext j; exact hu'⟩
  · rintro (⟨hs,rfl⟩|⟨rfl,u,hu,rfl⟩|⟨hs,rfl⟩)
    · rw [diagonal w hws hm,hD m hm,hc1 hs,show s=(s-1)+1 by ring,rpow_add hm,rpow_one]
      ring_nf
    · have hp := hm.trans_le hu.1
      rw [diagonal w hws hp,hD u hp,rpow_one]
      simp [C]
    · rw [diagonal w hws hMp,hD M hMp,hc2 hs,show s=(s-1)+1 by ring,rpow_add hMp,rpow_one]
      ring_nf
#print axioms geometric_eq_product
#print axioms solution
#print axioms equality_at_sharp
end LeanMathProofs.Range0451_0500.N0484
