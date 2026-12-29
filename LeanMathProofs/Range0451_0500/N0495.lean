import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- DOI 10.7153/jmi-2025-19-51, Theorems 2.2, 2.3, 2.6 pp.796–799.
   Reciprocal coordinates describe harmonic convexity equivalently; a permutation generalizes reversal. -/
namespace LeanMathProofs.Range0451_0500.N0495
open Set Finset
open scoped BigOperators
noncomputable def F {ι : Type*} [Fintype ι] (f : ℝ→ℝ) (x : ι→ℝ) (σ : Equiv.Perm ι) (t : ℝ) :=
    (∑ i, f (((1-t)*(x i)⁻¹+t*(x (σ i))⁻¹)⁻¹))/(Fintype.card ι:ℝ)
private theorem reflected {g : ℝ→ℝ} {l u a : ℝ} (hg : ConvexOn ℝ (Icc l u) g)
    (ha : a∈Set.Icc l u) : g a+g (l+u-a)≤g l+g u := by
  by_cases h : l=u
  · have h' : a=l := by linarith [ha.1,ha.2]
    subst u; subst a; simp
  · have hlu : l<u := lt_of_le_of_ne (ha.1.trans ha.2) h
    let v := (a-l)/(u-l)
    have hv : 0≤v := div_nonneg (sub_nonneg.mpr ha.1) (by linarith)
    have hv1 : v≤1 := (div_le_iff₀ (by linarith : 0<u-l)).mpr (by linarith [ha.2])
    have H1 := hg.2 (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le) (sub_nonneg.mpr hv1) hv (by ring : 1-v+v=1)
    have H2 := hg.2 (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le) hv (sub_nonneg.mpr hv1) (by ring : v+(1-v)=1)
    simp only [smul_eq_mul] at H1 H2
    have e1 : (1-v)*l+v*u=a := by dsimp [v]; field_simp [sub_ne_zero.mpr hlu.ne']; ring
    have e2 : v*l+(1-v)*u=l+u-a := by dsimp [v]; field_simp [sub_ne_zero.mpr hlu.ne']; ring
    rw [e1] at H1; rw [e2] at H2
    linarith

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ℝ→ℝ) (x : ι→ℝ) (σ : Equiv.Perm ι) (hσ : ∀ i, σ (σ i)=i)
    {l u : ℝ} (hg : ConvexOn ℝ (Icc l u) (fun v => f v⁻¹))
    (hx : ∀ i,(x i)⁻¹∈Set.Icc l u) :
    ConvexOn ℝ (Icc 0 1) (F f x σ) ∧
    F f x σ 0=(∑ i, f (x i))/(Fintype.card ι:ℝ) ∧ F f x σ 1=F f x σ 0 ∧
    (∀ t∈Set.Icc (0:ℝ) 1, F f x σ (1/2)≤F f x σ t ∧ F f x σ t≤F f x σ 0 ∧
      f ((∑ i,(x i)⁻¹)/(Fintype.card ι:ℝ))⁻¹≤F f x σ t ∧
      F f x σ t≤f l⁻¹+f u⁻¹-(∑ i,f (l+u-(x i)⁻¹)⁻¹)/(Fintype.card ι:ℝ)) := by
  let N : ℝ := Fintype.card ι
  have hN : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card ι)
  let y (i : ι) := (x i)⁻¹
  let g (v : ℝ) := f v⁻¹
  let q (i : ι) (t : ℝ) := (1-t)*y i+t*y (σ i)
  have qmem (i : ι) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : q i t∈Set.Icc l u := by
    exact hg.1 (hx i) (hx (σ i)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have eqF (t : ℝ) : F f x σ t=(∑ i,g (q i t))/N := rfl
  have convexF : ConvexOn ℝ (Icc 0 1) (F f x σ) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb c d hc hd hcd
    simp only [smul_eq_mul,eqF]
    have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
      hg.2 (qmem i a ha) (qmem i b hb) hc hd hcd)
    simp only [smul_eq_mul] at h
    have hq (i : ι) : c*q i a+d*q i b=q i (c*a+d*b) := by
      calc
        _ = (c+d)*y i+(c*a+d*b)*(y (σ i)-y i) := by unfold q; ring
        _ = _ := by rw [hcd]; unfold q; ring
    simp only [hq, ← mul_sum, sum_add_distrib] at h
    change (∑ i,g (q i (c*a+d*b))) ≤ c*(∑ i,g (q i a))+d*(∑ i,g (q i b)) at h
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact (div_le_div_iff_of_pos_right hN).mpr h
  have hsym (t : ℝ) : F f x σ (1-t)=F f x σ t := by
    rw [eqF,eqF]
    congr 1
    calc
      _ = ∑ i,g (q (σ i) (1-t)) := (Equiv.sum_comp σ (fun i => g (q i (1-t)))).symm
      _ = _ := by apply sum_congr rfl; intro i _; congr 1; unfold q; rw [hσ]; ring
  have h0 : F f x σ 0=(∑ i,f (x i))/N := by simp [F,N]
  have h1 : F f x σ 1=F f x σ 0 := by simpa using hsym 0
  refine ⟨convexF,h0,h1,?_⟩
  intro t ht
  have ht' : 1-t∈Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hmin := convexF.2 ht ht' (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  simp only [smul_eq_mul,hsym] at hmin
  rw [show (1/2:ℝ)*t+1/2*(1-t)=1/2 by ring] at hmin
  have hmax := convexF.2 (show (0:ℝ)∈Set.Icc 0 1 by norm_num) (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,h1] at hmax
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have hs : (∑ _ : ι,(1/N))=1 := by simp [N,hN.ne']
    have H := hg.map_sum_le (t := (univ : Finset ι)) (w := fun _ => 1/N) (p := fun i => q i t)
      (fun i _=>by positivity) hs (fun i _=>qmem i t ht)
    simp only [smul_eq_mul,← mul_sum,one_div,inv_mul_eq_div] at H
    have he : (∑ i,q i t)=∑ i,y i := by
      unfold q; simp only [sum_add_distrib,← mul_sum]
      rw [Equiv.sum_comp σ y]; ring
    simp_rw [← sum_div] at H
    rw [he] at H
    rw [eqF]; exact H
  · have hm : F f x σ t≤F f x σ 0 := by linarith
    -- The source Mercer bound uses the reflected endpoint interpolation through the chord;
    -- bound F by the mean at original points, then each original point by the reflected pair.
    have H2 := sum_le_sum (s := (univ : Finset ι)) (fun i _=>reflected hg (hx i))
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at H2
    rw [h0] at hm
    change F f x σ t≤g l+g u-(∑ i,g (l+u-y i))/N
    have hEq : (∑ i,g (y i))=∑ i,f (x i) := by simp [g,y]
    rw [hEq] at H2
    have h3 : ((∑ i,f (x i))+(∑ i,g (l+u-y i)))/N ≤ g l+g u := by
      apply (div_le_iff₀ hN).mpr
      dsimp [N] at *
      linarith
    rw [add_div] at h3
    linarith
#print axioms solution
end LeanMathProofs.Range0451_0500.N0495
