import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic
/- Gao–Hou, OAM19 (2025), Theorem 2.15, pp.38–39, DOI 10.7153/oam-2025-19-03. -/
namespace LeanMathProofs.Range1151_1200.N1193
open scoped ComplexConjugate
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def evaluate (l s : ℝ) (x y : E) (z : ℂ) : E :=
  ((s:ℂ)*z) • x + (((l-s:ℝ):ℂ)*conj z) • y
def values (l s : ℝ) (x y : E) := {r : ℝ | ∃ z : ℂ, ‖z‖=1 ∧ r=‖evaluate l s x y z‖}
noncomputable def F (l : ℝ) (x y : E) (s : ℝ) := sSup (values l s x y)
private theorem bounded (l s : ℝ) (x y : E) : BddAbove (values l s x y) := by
  refine ⟨|s| *‖x‖+|l-s| *‖y‖,?_⟩
  rintro r ⟨z,hz,rfl⟩
  calc
    _ ≤ _ := norm_add_le _ _
    _ = _ := by simp [evaluate,norm_smul,norm_mul,hz,Complex.norm_conj,← Complex.ofReal_sub]
private theorem ne (l s : ℝ) (x y : E) : (values l s x y).Nonempty := ⟨_,1,by simp,rfl⟩
private theorem leF (l s : ℝ) (x y : E) {z : ℂ} (hz : ‖z‖=1) :
    ‖evaluate l s x y z‖ ≤ F l x y s := le_csSup (bounded ..) ⟨z,hz,rfl⟩
private theorem affine (l a b p q : ℝ) (hpq : p+q=1) (x y : E) (z : ℂ) :
    evaluate l (p*a+q*b) x y z = (p:ℂ) • evaluate l a x y z + (q:ℂ) • evaluate l b x y z := by
  unfold evaluate
  have h : (p:ℂ)+(q:ℂ)=1 := by exact_mod_cast hpq
  push_cast
  simp only [smul_add,smul_smul,add_smul]
  rw [show (l:ℂ)-((p:ℂ)*a+(q:ℂ)*b) = (p:ℂ)*((l:ℂ)-a)+(q:ℂ)*((l:ℂ)-b) by linear_combination -((l:ℂ))*h]
  module
theorem convex (l : ℝ) (x y : E) : ConvexOn ℝ univ (F l x y) := by
  refine ⟨convex_univ,?_⟩
  intro a ha b hb p q hp hq hpq
  apply csSup_le (ne ..)
  rintro r ⟨z,hz,rfl⟩
  change ‖evaluate l (p*a+q*b) x y z‖ ≤ p*F l x y a+q*F l x y b
  rw [affine l a b p q hpq]
  calc
    _ ≤ ‖(p:ℂ) • evaluate l a x y z‖+‖(q:ℂ) • evaluate l b x y z‖ := norm_add_le _ _
    _ = p*‖evaluate l a x y z‖+q*‖evaluate l b x y z‖ := by simp [norm_smul,abs_of_nonneg hp,abs_of_nonneg hq]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (leF l a x y hz) hp) (mul_le_mul_of_nonneg_left (leF l b x y hz) hq)
theorem continuous (l : ℝ) (x y : E) : Continuous (F l x y) := by
  have h := convex l x y
  have h' := h.continuousOn_interior
  rw [interior_univ] at h'
  exact continuous_iff_continuousAt.mpr fun a => (h' a (mem_univ a)).continuousAt Filter.univ_mem
theorem symmetry (S : E → E) (hs : ∀ x, ‖S x‖=‖x‖) (ha : ∀ x y, S (x+y)=S x+S y)
    (hm : ∀ (z : ℂ) x, S (z • x)=conj z • S x) (hi : ∀ x, S (S x)=x)
    (l s : ℝ) (x : E) : F l x (S x) s = F l x (S x) (l-s) := by
  have he : ∀ z : ℂ, ‖evaluate l s x (S x) z‖ = ‖evaluate l (l-s) x (S x) z‖ := by
    intro z
    rw [← hs (evaluate l s x (S x) z)]
    simp [evaluate,ha,hm,hi,add_comm]
  unfold F
  congr 1
  ext r
  simp only [values,mem_setOf_eq]
  constructor
  · rintro ⟨z,hz,hr⟩
    exact ⟨z,hz,hr.trans (he z)⟩
  · rintro ⟨z,hz,hr⟩
    exact ⟨z,hz,hr.trans (he z).symm⟩
theorem extrema (S : E → E) (hs : ∀ x, ‖S x‖=‖x‖) (ha : ∀ x y, S (x+y)=S x+S y)
    (hm : ∀ (z : ℂ) x, S (z • x)=conj z • S x) (hi : ∀ x, S (S x)=x)
    (l : ℝ) (hl : 0<l) (x : E) :
    ConvexOn ℝ (Icc 0 l) (F l x (S x)) ∧ ContinuousOn (F l x (S x)) (Icc 0 l) ∧
    ∀ s ∈ Icc 0 l, F l x (S x) (l/2) ≤ F l x (S x) s ∧
      F l x (S x) s ≤ F l x (S x) 0 ∧ F l x (S x) s ≤ F l x (S x) l := by
  have hconv := convex l x (S x)
  have hsym := symmetry S hs ha hm hi l
  refine ⟨hconv.subset (subset_univ _) (convex_Icc _ _), (continuous ..).continuousOn,?_⟩
  intro s hmem
  have hmin := hconv.2 (mem_univ s) (mem_univ (l-s)) (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmin
  rw [show (1/2:ℝ)*s+1/2*(l-s)=l/2 by ring,← hsym s x] at hmin
  have hx := hconv.2 (mem_univ (0:ℝ)) (mem_univ l)
    (show 0≤1-s/l by rw [sub_nonneg]; exact (div_le_one hl).mpr hmem.2)
    (div_nonneg hmem.1 hl.le) (by ring)
  simp only [smul_eq_mul] at hx
  rw [show (1-s/l)*0+s/l*l=s by field_simp] at hx
  have he : F l x (S x) 0=F l x (S x) l := by simpa using hsym 0 x
  rw [← he,← add_mul,show 1-s/l+s/l=1 by ring,one_mul] at hx
  refine ⟨?_,hx,he ▸ hx⟩
  linarith
end LeanMathProofs.Range1151_1200.N1193
#print axioms LeanMathProofs.Range1151_1200.N1193.extrema
