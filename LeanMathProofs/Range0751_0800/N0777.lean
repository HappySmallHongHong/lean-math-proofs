import Mathlib.Tactic
import Mathlib.Data.Real.Basic
/- Goswami–Páles, JMI 17 (2023), Proposition 2.5 p.463,
   https://files.ele-math.com/articles/jmi-17-31.pdf#page=5.
   Closure of approximate Φ-convex functions under pointwise finite-valued supremum
   and pointwise finite-valued infimum of a totally ordered family. -/
namespace LeanMathProofs.Range0751_0800.N0777
open Set
def AC (I:Set ℝ) (f φ:ℝ→ℝ) := ∀ x∈I,∀ y∈I,∀ t:ℝ,0≤t→t≤1→
    f (t*x+(1-t)*y)≤t*(f x+φ ((1-t)*|x-y|))+(1-t)*(f y+φ (t*|x-y|))
theorem solution {ι:Type*} [Nonempty ι] (I:Set ℝ) (hI:Convex ℝ I)
    (F:ι→ℝ→ℝ) (φ:ℝ→ℝ) (hf:∀ i, AC I (F i) φ) :
    ((∀ x∈I,BddAbove (range (fun i=>F i x))) →
       AC I (fun x=>sSup (range (fun i=>F i x))) φ) ∧
    ((∀ x∈I,BddBelow (range (fun i=>F i x))) →
     (∀ i j, (∀ x∈I,F i x≤F j x)∨(∀ x∈I,F j x≤F i x)) →
       AC I (fun x=>sInf (range (fun i=>F i x))) φ) := by
  constructor
  · intro hb x hx y hy t ht ht'
    apply csSup_le (range_nonempty _)
    rintro v ⟨i,rfl⟩
    have A := hf i x hx y hy t ht ht'
    have B := mul_le_mul_of_nonneg_left (add_le_add_right (le_csSup (hb x hx) (mem_range_self i)) (φ ((1-t)*|x-y|))) ht
    have C := mul_le_mul_of_nonneg_left (add_le_add_right (le_csSup (hb y hy) (mem_range_self i)) (φ (t*|x-y|))) (sub_nonneg.mpr ht')
    linarith
  · intro hb hchain x hx y hy t ht ht'
    have hz : t*x+(1-t)*y∈I := by
      simpa [smul_eq_mul] using hI hx hy ht (sub_nonneg.mpr ht') (by ring : t+(1-t)=1)
    let a := sInf (range (fun i=>F i x))
    let b := sInf (range (fun i=>F i y))
    change sInf (range (fun i=>F i (t*x+(1-t)*y))) ≤ t*(a+φ ((1-t)*|x-y|))+(1-t)*(b+φ (t*|x-y|))
    by_contra! hn
    let e := (sInf (range (fun i=>F i (t*x+(1-t)*y))) -(t*(a+φ ((1-t)*|x-y|))+(1-t)*(b+φ (t*|x-y|))))/2
    have he : 0<e := by dsimp [e]; linarith
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt (range_nonempty (fun i=>F i x)) (show a<a+e by linarith)
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (range_nonempty (fun i=>F i y)) (show b<b+e by linarith)
    have H : ∃ k, F k x<a+e ∧ F k y<b+e := by
      rcases hchain i j with H|H
      · exact ⟨i,hi,lt_of_le_of_lt (H y hy) hj⟩
      · exact ⟨j,lt_of_le_of_lt (H x hx) hi,hj⟩
    obtain ⟨k,hkx,hky⟩:=H
    have A := csInf_le (hb _ hz) (mem_range_self k)
    have B := hf k x hx y hy t ht ht'
    have C := mul_le_mul_of_nonneg_left (add_le_add_right hkx.le (φ ((1-t)*|x-y|))) ht
    have D := mul_le_mul_of_nonneg_left (add_le_add_right hky.le (φ (t*|x-y|))) (sub_nonneg.mpr ht')
    have E : t*(a+e+φ ((1-t)*|x-y|))+(1-t)*(b+e+φ (t*|x-y|)) = t*(a+φ ((1-t)*|x-y|))+(1-t)*(b+φ (t*|x-y|))+e := by ring
    have K := add_le_add C D
    rw [E] at K
    dsimp [e] at K he
    linarith
#print axioms solution
end LeanMathProofs.Range0751_0800.N0777
