import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/- Montalvo–Reynal-Querol 2008, Economic Journal 118, p1840,
Property 1b and Theorem 2: equality at the permitted boundary α=1.
Normalized DP(k=1) is sum t^(1+α)*(1-t); positive k preserves comparisons. -/
namespace LeanMathProofs.Corrections.C0037
noncomputable def term (α t : ℝ) : ℝ := t ^ (1+α) * (1-t)
noncomputable def dp (α : ℝ) (l : List ℝ) : ℝ := (l.map (term α)).sum

theorem term_at_one (t : ℝ) : term 1 t = t^2*(1-t) := by
  unfold term
  rw [show (1:ℝ)+1=2 by norm_num]
  norm_num

theorem exact_boundary :
    (0:ℝ) < 1/3 ∧ (0:ℝ) < 2/3 ∧ (1/3:ℝ)+(2/3)=1 ∧
    (1/3:ℝ)+(1/3)=2/3 ∧
    4*dp 1 [1/3,2/3] = 8/9 ∧ 4*dp 1 [1/3,1/3,1/3] = 8/9 := by
  simp only [dp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term_at_one]
  norm_num

theorem item_bound (α p q t : ℝ) (ha : 1 ≤ α) (hpq : p+q=1)
    (ht : 0 ≤ t) (htp : t ≤ p) (htq : t ≤ q) :
    term α t ≤ t * (q^α*p) := by
  have hq : 0 ≤ q := ht.trans htq
  have hp : 0 ≤ p := ht.trans htp
  have h₀ : 0 ≤ t*(1-t) := by nlinarith [mul_nonneg ht (show 0 ≤ 1-t by linarith)]
  have h₁ : t*(1-t) ≤ p*q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htp) (sub_nonneg.mpr htq)]
  have h₂ : t^(α-1) ≤ q^(α-1) := Real.rpow_le_rpow ht htq (by linarith)
  have h₃ : 0 ≤ q^(α-1) := Real.rpow_nonneg hq _
  by_cases hzero : t = 0
  · subst t; simp [term, Real.zero_rpow (show 1+α ≠ 0 by linarith)]
  have htp' : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
  have hqp : 0 < q := lt_of_lt_of_le htp' htq
  have ht_eq : t^(1+α) = t*t*t^(α-1) := by
    rw [show (1:ℝ)+α = 2+(α-1) by ring, Real.rpow_add htp', Real.rpow_two]
    ring
  have hq_eq : q^α = q*q^(α-1) := by
    conv_lhs => rw [show α = 1+(α-1) by ring, Real.rpow_add hqp, Real.rpow_one]
  unfold term
  rw [ht_eq,hq_eq]
  calc
    t*t*t^(α-1)*(1-t) = t * (t*(1-t)*t^(α-1)) := by ring
    _ ≤ t * (p*q*q^(α-1)) := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.rpow_nonneg ht _) (mul_nonneg hp hq)) ht
    _ = t*(q*q^(α-1)*p) := by ring

theorem sum_split_bound (α p q : ℝ) (qs : List ℝ) (ha : 1 ≤ α) (hpq : p+q=1)
    (hb : ∀ t ∈ qs, 0 ≤ t ∧ t ≤ p ∧ t ≤ q) :
    dp α qs ≤ qs.sum * (q^α*p) := by
  induction qs with
  | nil => simp [dp]
  | cons a l ih =>
    have h := hb a (by simp)
    have hh := item_bound α p q a ha hpq h.1 h.2.1 h.2.2
    have hl := ih (fun t ht => hb t (List.mem_cons_of_mem a ht))
    simp only [dp, List.map_cons,List.sum_cons] at hl ⊢
    linarith

theorem member_le_sum (l : List ℝ) (h : ∀ t ∈ l, 0 ≤ t) (x : ℝ) (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : 0 ≤ l.sum := List.sum_nonneg (fun t ht => h t (List.mem_cons_of_mem a ht))
    rcases List.mem_cons.mp hx with he | hm
    · subst x; simp; linarith
    · have h' := ih (fun t ht => h t (List.mem_cons_of_mem a ht)) hm
      simp; linarith

theorem weak_split (α p : ℝ) (qs : List ℝ) (ha : 1 ≤ α)
    (_hp : 0 ≤ p) (hs : p+qs.sum=1) (hb : ∀ t ∈ qs, 0 ≤ t ∧ t≤p) :
    dp α (p::qs) ≤ dp α [p,qs.sum] := by
  have hq : 0 ≤ qs.sum := List.sum_nonneg (fun t ht => (hb t ht).1)
  have hl := sum_split_bound α p qs.sum qs ha hs (fun t ht =>
    ⟨(hb t ht).1,(hb t ht).2,member_le_sum qs (fun a ha => (hb a ha).1) t ht⟩)
  have he : term α qs.sum = qs.sum*(qs.sum^α*p) := by
    by_cases h0 : qs.sum = 0
    · simp [h0,term,Real.zero_rpow (show 1+α ≠ 0 by linarith)]
    · have hp0 : 0 < qs.sum := lt_of_le_of_ne hq (Ne.symm h0)
      unfold term
      rw [Real.rpow_add hp0,Real.rpow_one,show 1-qs.sum=p by linarith]
      ring
  simp only [dp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  unfold dp at hl
  linarith


theorem below_one_counterexample (α : ℝ) (ha : α < 1) :
    dp α [1/3,1/3,1/3] > dp α [1/3,2/3] := by
  have h2 : (2:ℝ)^(1+α) < 4 := by
    calc
      (2:ℝ)^(1+α) < (2:ℝ)^(2:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hp : 0 < (1/3:ℝ)^(1+α) := Real.rpow_pos_of_pos (by norm_num) _
  have hr : (2/3:ℝ)^(1+α) = (2:ℝ)^(1+α)*(1/3:ℝ)^(1+α) := by
    conv_lhs => rw [show (2/3:ℝ)=2*(1/3) by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]
  simp only [dp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term]
  rw [hr]
  nlinarith [mul_pos hp (sub_pos.mpr h2)]

theorem corrected_iff (α : ℝ) :
    (∀ (p : ℝ) (qs : List ℝ), 0 ≤ p → 2 ≤ qs.length →
      p+qs.sum=1 → (∀ t ∈ qs, 0 ≤ t ∧ t≤p) →
      dp α (p::qs) ≤ dp α [p,qs.sum]) ↔ 1≤α := by
  constructor
  · intro h
    by_contra hn
    have ha : α < 1 := lt_of_not_ge hn
    have hh := h (1/3) [1/3,1/3] (by norm_num) (by decide)
      (by norm_num) (by intro t ht; simp at ht; rw [ht]; norm_num)
    have hs : ([1/3,1/3] : List ℝ).sum = 2/3 := by norm_num
    rw [hs] at hh
    exact (not_le_of_gt (below_one_counterexample α ha)) hh
  · intro ha p qs hp _ hs hb
    exact weak_split α p qs ha hp hs hb

theorem positive_scale_iff (α k : ℝ) (hk : 0<k) :
    (∀ (p : ℝ) (qs : List ℝ), 0 ≤ p → 2 ≤ qs.length →
      p+qs.sum=1 → (∀ t ∈ qs, 0 ≤ t ∧ t≤p) →
      k*dp α (p::qs) ≤ k*dp α [p,qs.sum]) ↔ 1≤α := by
  constructor
  · intro h
    apply (corrected_iff α).mp
    intro p qs hp hn hs hb
    exact (mul_le_mul_left hk).mp (h p qs hp hn hs hb)
  · intro ha p qs hp hn hs hb
    exact (mul_le_mul_left hk).mpr ((corrected_iff α).mpr ha p qs hp hn hs hb)

#print axioms positive_scale_iff
#print axioms below_one_counterexample
#print axioms corrected_iff
#print axioms term_at_one
#print axioms exact_boundary
#print axioms item_bound
#print axioms sum_split_bound
#print axioms member_le_sum
#print axioms weak_split
end LeanMathProofs.Corrections.C0037
