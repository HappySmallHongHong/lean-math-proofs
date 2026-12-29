import Mathlib.Tactic
/- Ali and Bibi, DOI10.1186/s13660-025-03418-z, Proposition 2.5
   symmetric endpoint cap, both convex and concave directions. -/
namespace LeanMathProofs.Range0551_0600.N0563
open Finset Set
open scoped BigOperators
private theorem sum_super {ι : Type*} [DecidableEq ι] (h : ℝ→ℝ)
    (ha : ∀ a≥0,∀ b≥0,h a+h b≤h (a+b)) (h0 : 0≤h 0)
    (s : Finset ι) (w : ι→ℝ) (hw : ∀ i∈s,0≤w i) :
    ∑ i∈s,h (w i)≤h (∑ i∈s,w i) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s has ih =>
    rw [sum_insert has,sum_insert has]
    have hwa := hw a (mem_insert_self _ _)
    have hws : ∀ i∈s,0≤w i := fun i hi=>hw i (mem_insert_of_mem hi)
    exact (add_le_add_left (ih hws) _).trans (ha _ hwa _ (sum_nonneg hws))
-- The nonempty finite family formulation avoids an empty-sum assumption on h(0).
private theorem sum_sub_nonempty {ι : Type*} [DecidableEq ι] (h : ℝ→ℝ)
    (ha : ∀ a≥0,∀ b≥0,h (a+b)≤h a+h b)
    (s : Finset ι) (hs : s.Nonempty) (w : ι→ℝ) (hw : ∀ i∈s,0≤w i) :
    h (∑ i∈s,w i)≤∑ i∈s,h (w i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s has ih =>
    rw [sum_insert has,sum_insert has]
    by_cases e : s=∅
    · simp [e]
    · have hwa := hw a (mem_insert_self _ _)
      have hws : ∀ i∈s,0≤w i := fun i hi=>hw i (mem_insert_of_mem hi)
      exact (ha _ hwa _ (sum_nonneg hws)).trans (add_le_add_left (ih (nonempty_iff_ne_empty.mpr e) hws) _)

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι]
    (h f : ℝ→ℝ) (a b : ℝ) (hab : a≤b) (x w : ι→ℝ)
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hx : ∀ i,x i∈Icc a b)
    (hn : ∀ t≥0,0≤h t) (hfpos : ∀ t∈Icc a b,0≤f t)
    (hne : ∃ t≥0,0<h t) :
    ((∀ u∈Icc a b,∀ v∈Icc a b,∀ t∈Set.Ioo 0 1,f ((1-t)*u+t*v)≤h (1-t)*f u+h t*f v) →
      (∀ t∈Set.Ioo 0 1,h (1-t)+h t≤1) →
      (∀ u≥0,∀ v≥0,h u+h v≤h (u+v)) →
      (∀ u≥0,∀ v≥0,h u*h v≤h (u*v)) →
      ∑ i,h (w i)*(f (x i)+f (a+b-x i))≤f a+f b) ∧
    ((∀ u∈Icc a b,∀ v∈Icc a b,∀ t∈Set.Ioo 0 1,h (1-t)*f u+h t*f v≤f ((1-t)*u+t*v)) →
      (∀ t∈Set.Ioo 0 1,1≤h (1-t)+h t) →
      (∀ u≥0,∀ v≥0,h (u+v)≤h u+h v) →
      (∀ u≥0,∀ v≥0,h (u*v)≤h u*h v) →
      f a+f b≤∑ i,h (w i)*(f (x i)+f (a+b-x i))) := by
  classical
  have ha : a∈Icc a b := ⟨le_rfl,hab⟩
  have hb : b∈Icc a b := ⟨hab,le_rfl⟩
  have hC : 0≤f a+f b := add_nonneg (hfpos _ ha) (hfpos _ hb)
  have params (z : ℝ) (_hz : z∈Icc a b) (hz1 : a<z) (hz2 : z<b) :
      ∃ t∈Set.Ioo 0 1,(1-t)*a+t*b=z ∧ (1-t)*b+t*a=a+b-z := by
    have hd : 0<b-a := by linarith
    refine ⟨(z-a)/(b-a),⟨div_pos (by linarith) hd,(div_lt_iff₀ hd).mpr (by linarith)⟩,?_,?_⟩
    · field_simp [hd.ne']; ring
    · field_simp [hd.ne']; ring
  constructor
  · intro hf hc hadd hmul
    have h1 : h 1≤1 := by
      have H := hmul 1 (by norm_num) 1 (by norm_num)
      rw [mul_one] at H
      nlinarith [hn 1 (by norm_num)]
    have Hsum := sum_super h hadd (hn 0 le_rfl) (univ : Finset ι) w (fun i _=>hw i)
    rw [hs] at Hsum
    have Hpt (i : ι) : f (x i)+f (a+b-x i)≤f a+f b := by
      by_cases e : x i=a
      · rw [e,show a+b-a=b by ring]
      by_cases e' : x i=b
      · simp [e',show a+b-b=a by ring,add_comm]
      obtain ⟨t,ht,hxy,hzy⟩ := params (x i) (hx i) (lt_of_le_of_ne (hx i).1 (Ne.symm e)) (lt_of_le_of_ne (hx i).2 e')
      have H1 := hf a ha b hb t ht
      have H2 := hf b hb a ha t ht
      rw [hxy] at H1
      rw [hzy] at H2
      nlinarith [mul_nonneg (sub_nonneg.mpr (hc t ht)) hC]
    have H := sum_le_sum (s:=(univ : Finset ι)) (fun i _=>mul_le_mul_of_nonneg_left (Hpt i) (hn _ (hw i)))
    rw [←sum_mul] at H
    exact H.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr (Hsum.trans h1)) hC])
  · intro hf hc hadd hmul
    obtain ⟨t,ht,hp⟩ := hne
    have H1 := hmul 1 (by norm_num) t ht
    rw [one_mul] at H1
    have h1 : 1≤h 1 := by
      by_contra! hbad
      nlinarith [mul_lt_mul_of_pos_right hbad hp]
    have Hsum := sum_sub_nonempty h hadd (univ : Finset ι) univ_nonempty w (fun i _=>hw i)
    rw [hs] at Hsum
    have Hpt (i : ι) : f a+f b≤f (x i)+f (a+b-x i) := by
      by_cases e : x i=a
      · rw [e,show a+b-a=b by ring]
      by_cases e' : x i=b
      · simp [e',show a+b-b=a by ring,add_comm]
      obtain ⟨u,hu,hxy,hzy⟩ := params (x i) (hx i) (lt_of_le_of_ne (hx i).1 (Ne.symm e)) (lt_of_le_of_ne (hx i).2 e')
      have H1 := hf a ha b hb u hu
      have H2 := hf b hb a ha u hu
      rw [hxy] at H1
      rw [hzy] at H2
      nlinarith [mul_nonneg (sub_nonneg.mpr (hc u hu)) hC]
    have HH := sum_le_sum (s:=(univ : Finset ι)) (fun i _=>mul_le_mul_of_nonneg_left (Hpt i) (hn _ (hw i)))
    rw [←sum_mul] at HH
    exact (show f a+f b≤(∑ i,h (w i))*(f a+f b) by nlinarith [mul_nonneg (sub_nonneg.mpr (h1.trans Hsum)) hC]).trans HH
#print axioms solution
end LeanMathProofs.Range0551_0600.N0563
