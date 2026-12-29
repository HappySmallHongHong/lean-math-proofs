import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- Source: https://azjm.org/volumes/1501/pdf/1501-14.pdf#page=2
Gähler 2-norm axioms, dimension ≥2 expressed by existence of an independent pair.
Prove invariance under adding a multiple of either vector; determinant-area model.
-/
namespace LeanMathProofs.Range0201_0250.N0248
def dep {V : Type} [AddCommGroup V] [Module ℝ V] (x y : V) :=
  ∃ a b : ℝ,(a≠0∨b≠0)∧a•x+b•y=0
structure TN (V : Type) [AddCommGroup V] [Module ℝ V] where
  N : V→V→ℝ
  independentPair : ∃ x y : V, ¬ dep x y
  nonneg : ∀ x y,0≤N x y
  sep : ∀ x y,N x y=0↔dep x y
  symm : ∀ x y,N x y=N y x
  scale : ∀ x y c,N (c•x) y=|c| * N x y
  tri : ∀ x y z,N x (y+z)≤N x y+N x z
theorem selfZero {V} [AddCommGroup V] [Module ℝ V] (T : TN V) (x : V) : T.N x x=0 := by
  apply (T.sep x x).mpr
  exact ⟨1,-1,Or.inl (by norm_num),by simp⟩
theorem scalarZero {V} [AddCommGroup V] [Module ℝ V] (T : TN V) (x : V) (r:ℝ) :
    T.N x (r•x)=0 := by rw [T.symm,T.scale,selfZero T,mul_zero]
theorem shearInvariant {V} [AddCommGroup V] [Module ℝ V] (T : TN V) (x y : V) (r:ℝ) :
    T.N x (y+r•x)=T.N x y := by
  apply le_antisymm
  · simpa only [scalarZero T,add_zero] using T.tri x y (r•x)
  · have h:=T.tri x (y+r•x) ((-r)•x)
    rw [scalarZero T,add_zero,neg_smul,add_neg_cancel_right] at h
    exact h
def det (x y : ℝ×ℝ) := x.1*y.2-x.2*y.1
theorem depIff (x y : ℝ×ℝ) : dep x y ↔ det x y=0 := by
  constructor
  · rintro ⟨a,b,hab,h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a*x.1+b*y.1=0 at h1
    change a*x.2+b*y.2=0 at h2
    unfold det
    rcases hab with ha|hb
    · have e : a*(x.1*y.2-x.2*y.1)=0 := by
        calc
          _ = (a*x.1+b*y.1)*y.2-(a*x.2+b*y.2)*y.1 := by ring
          _ = 0 := by rw [h1,h2]; ring
      exact (mul_eq_zero.mp e).resolve_left ha
    · have e : b*(x.1*y.2-x.2*y.1)=0 := by
        calc
          _ = x.1*(a*x.2+b*y.2)-x.2*(a*x.1+b*y.1) := by ring
          _ = 0 := by rw [h1,h2]; ring
      exact (mul_eq_zero.mp e).resolve_left hb
  · intro h
    unfold det at h
    by_cases hx:x.1=0
    · by_cases hy:x.2=0
      · refine ⟨1,0,Or.inl (by norm_num),?_⟩
        apply Prod.ext <;> simp [hx,hy]
      · refine ⟨y.2,-x.2,Or.inr (neg_ne_zero.mpr hy),?_⟩
        apply Prod.ext
        · change y.2*x.1+(-x.2)*y.1=0; nlinarith
        · change y.2*x.2+(-x.2)*y.2=0; ring
    · refine ⟨y.1,-x.1,Or.inr (neg_ne_zero.mpr hx),?_⟩
      apply Prod.ext
      · change y.1*x.1+(-x.1)*y.1=0; ring
      · change y.1*x.2+(-x.1)*y.2=0; nlinarith
noncomputable def witness : TN (ℝ×ℝ) where
  N x y  := |det x y|
  independentPair := ⟨(1,0),(0,1),fun h=>by have h':= (depIff _ _).mp h; norm_num [det] at h'⟩
  nonneg := by intros; exact abs_nonneg _
  sep := by intro x y; rw [depIff,abs_eq_zero]
  symm := by
    intro x y
    have h:det x y = -(det y x) := by unfold det; ring
    rw [h,abs_neg]
  scale := by
    intro x y c
    have h:det (c•x) y=c*det x y := by change (c*x.1)*y.2-(c*x.2)*y.1=c*(x.1*y.2-x.2*y.1); ring
    rw [h,abs_mul]
  tri := by
    intro x y z
    have h:det x (y+z)=det x y+det x z := by
      change x.1*(y.2+z.2)-x.2*(y.1+z.1)=(x.1*y.2-x.2*y.1)+(x.1*z.2-x.2*z.1)
      ring
    rw [h]; exact abs_add_le _ _
#print axioms shearInvariant
#print axioms depIff
#print axioms witness
end LeanMathProofs.Range0201_0250.N0248
