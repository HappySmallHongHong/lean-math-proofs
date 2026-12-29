import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Real 2-inner products (Diminnie, Gähler, White); real axioms as in
https://vuir.vu.edu.au/17314/1/seo42.pdf .
A nonnegative symmetric bilinear form is obtained for each fixed third
vector, with its degeneracy exactly linear dependence on that vector.
-/
namespace LeanMathProofs.Range0251_0300.N0299
def dep {V : Type} [AddCommGroup V] [Module ℝ V] (x y : V) :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0

structure TwoIP (V : Type) [AddCommGroup V] [Module ℝ V] where
  ip : V → V → V → ℝ
  independentPair : ∃ x y : V, ¬ dep x y
  pos : ∀ x z, 0 ≤ ip x x z
  sep : ∀ x z, ip x x z = 0 ↔ dep x z
  exchange : ∀ x z, ip x x z = ip z z x
  symm : ∀ x y z, ip x y z = ip y x z
  addFirst : ∀ x y w z, ip (x+y) w z = ip x w z + ip y w z
  smulFirst : ∀ x y z (c : ℝ), ip (c • x) y z = c * ip x y z

variable {V : Type} [AddCommGroup V] [Module ℝ V] (T : TwoIP V)

theorem secondAdd (x y w z : V) : T.ip x (y+w) z = T.ip x y z + T.ip x w z := by
  calc
    _ = T.ip (y+w) x z := T.symm ..
    _ = T.ip y x z + T.ip w x z := T.addFirst ..
    _ = _ := by rw [T.symm y x, T.symm w x]

theorem parallelogram (x y z : V) :
    T.ip (x+y) (x+y) z + T.ip (x+(-1:ℝ) • y) (x+(-1:ℝ) • y) z =
      2*(T.ip x x z + T.ip y y z) := by
  have hs (a b : V) (c : ℝ) : T.ip a (c • b) z = c*T.ip a b z := by
    rw [T.symm a (c • b), T.smulFirst, T.symm b a]
  simp only [T.addFirst, secondAdd T, T.smulFirst, hs]
  ring

def det (x y : ℝ × ℝ) := x.1*y.2-x.2*y.1

theorem depIff (x y : ℝ × ℝ) : dep x y ↔ det x y = 0 := by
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

noncomputable def model : TwoIP (ℝ × ℝ) where
  ip := fun x y z => det x z * det y z
  independentPair := ⟨(1,0),(0,1),fun h => by have e := (depIff _ _).mp h; norm_num [det] at e⟩
  pos := fun x z => mul_self_nonneg (det x z)
  sep := by intro x z; rw [depIff]; simp [mul_eq_zero]
  exchange := by intro x z; unfold det; ring
  symm := by intros; ring
  addFirst := by
    intro x y w z
    change ((x.1+y.1)*z.2-(x.2+y.2)*z.1)*det w z =
      det x z*det w z+det y z*det w z
    unfold det
    ring
  smulFirst := by
    intro x y z c
    change ((c*x.1)*z.2-(c*x.2)*z.1)*det y z = c*(det x z*det y z)
    unfold det
    ring

#print axioms secondAdd
#print axioms parallelogram
#print axioms depIff
#print axioms model
end LeanMathProofs.Range0251_0300.N0299
