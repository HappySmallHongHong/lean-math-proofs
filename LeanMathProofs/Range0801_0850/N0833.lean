import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Feebly clean rings
Source: Yuanlin Li and Qinghai Zhong, *On clean, weakly clean, and feebly clean
commutative group rings*, J. Algebra Appl., DOI 10.1142/S0219498822500852,
arXiv:2012.15509, p. 1.
The defining decomposition is unit plus the difference of two orthogonal
idempotents. The consequences below use this precise condition; no group-ring
classification is claimed.
-/
namespace LeanMathProofs.Range0801_0850.N0833

def FeeblyClean (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ u e f : R, IsUnit u ∧ e * e = e ∧ f * f = f ∧
    e * f = 0 ∧ f * e = 0 ∧ a = u + e - f

def WeaklyClean (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ u e : R, IsUnit u ∧ e * e = e ∧
    (a = u + e ∨ a = u - e)

theorem weaklyClean_implies_feeblyClean {R : Type*} [Ring R]
    (h : WeaklyClean R) : FeeblyClean R := by
  intro a
  obtain ⟨u,e,hu,he,ha|ha⟩ := h a
  · exact ⟨u,e,0,hu,he,by simp,by simp,by simp,by simpa using ha⟩
  · exact ⟨u,0,e,hu,by simp,he,by simp,by simp,by simpa using ha⟩

theorem difference_tripotent {R : Type*} [Ring R] (e f : R)
    (he : e*e=e) (hf : f*f=f) (hef : e*f=0) (hfe : f*e=0) :
    (e-f)^3=e-f := by
  have hsq : (e-f)*(e-f)=e+f := by
    calc
      (e-f)*(e-f) = e*e-e*f-f*e+f*f := by noncomm_ring
      _ = e+f := by rw [he,hf,hef,hfe,sub_zero,sub_zero]
  calc
    (e-f)^3 = ((e-f)*(e-f))*(e-f) := by noncomm_ring
    _ = (e+f)*(e-f) := by rw [hsq]
    _ = e*e-e*f+f*e-f*f := by noncomm_ring
    _ = e-f := by rw [he,hf,hef,hfe,sub_zero,add_zero]

theorem unit_plus_tripotent {R : Type*} [Ring R] (h : FeeblyClean R)
    (a : R) : ∃ u t : R, IsUnit u ∧ t^3=t ∧ a=u+t := by
  obtain ⟨u,e,f,hu,he,hf,hef,hfe,ha⟩ := h a
  exact ⟨u,e-f,hu,difference_tripotent e f he hf hef hfe,by rw [ha]; noncomm_ring⟩

theorem indecomposable_iff {R : Type*} [Ring R]
    (hidem : ∀ e : R, e*e=e → e=0 ∨ e=1) :
    FeeblyClean R ↔ WeaklyClean R := by
  constructor
  · intro h a
    obtain ⟨u,e,f,hu,he,hf,hef,_,ha⟩ := h a
    rcases hidem e he with h0|h1
    · exact ⟨u,f,hu,hf,Or.inr (by simpa [h0] using ha)⟩
    · have hf0 : f=0 := by simpa [h1] using hef
      exact ⟨u,e,hu,he,Or.inl (by simpa [hf0] using ha)⟩
  · exact weaklyClean_implies_feeblyClean

theorem model : FeeblyClean (ZMod 4) := by
  apply weaklyClean_implies_feeblyClean
  intro a
  fin_cases a
  · exact ⟨1,1,isUnit_one,by decide,Or.inr (by change (0 : ZMod 4) = 1 - 1; decide)⟩
  · exact ⟨1,0,isUnit_one,by decide,Or.inl (by change (1 : ZMod 4) = 1 + 0; decide)⟩
  · exact ⟨1,1,isUnit_one,by decide,Or.inl (by change (2 : ZMod 4) = 1 + 1; decide)⟩
  · refine ⟨(3 : ZMod 4),0,?_,by decide,Or.inl (by change (3 : ZMod 4) = 3 + 0; decide)⟩
    exact ⟨⟨3,3,by decide,by decide⟩,rfl⟩

theorem nontrivial_model : (0 : ZMod 4) ≠ 1 := by decide

#print axioms weaklyClean_implies_feeblyClean
#print axioms difference_tripotent
#print axioms unit_plus_tripotent
#print axioms indecomposable_iff
#print axioms model
#print axioms nontrivial_model
end LeanMathProofs.Range0801_0850.N0833
