import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Charnes–Cooper–Rhodes production technology, postulates as restated
by Banker–Charnes–Cooper, Some Models for Estimating Technical and Scale
Inefficiencies in Data Envelopment Analysis, Management Science30 (1984),
section 2, https://file.lianxh.cn/Refs/TE/Zhang/Banker_1984_MS.pdf#page=5 .
Single input and single output, two observed nonnegative production
points with positive inputs. Convexity, free disposability, constant returns
and minimal extrapolation (intersection of all technologies obeying
postulates and containing observations). Exact frontier and technical
efficiency for this scope. -/
namespace LeanMathProofs.Range0901_0950.N0927
structure Technology where
  feasible : ℝ→ℝ→Prop
  nonnegative : ∀ x y, feasible x y→0≤x ∧ 0≤y
  convex : ∀ x y a b t, feasible x y→feasible a b→0≤t→t≤1→
    feasible (t*x+(1-t)*a) (t*y+(1-t)*b)
  free : ∀ x y a b, feasible x y→x≤a→0≤b→b≤y→feasible a b
  scale : ∀ x y t, feasible x y→0≤t→feasible (t*x) (t*y)

structure Data where
  x1 : ℝ
  y1 : ℝ
  x2 : ℝ
  y2 : ℝ
  hx1 : 0<x1
  hy1 : 0≤y1
  hx2 : 0<x2
  hy2 : 0≤y2

noncomputable def slope (D : Data) : ℝ := max (D.y1/D.x1) (D.y2/D.x2)

def containing (D : Data) (T : Technology) := T.feasible D.x1 D.y1 ∧ T.feasible D.x2 D.y2

def minimal (D : Data) (x y : ℝ) : Prop :=
  ∀ T : Technology, containing D T→T.feasible x y

theorem rayUnion (T : Technology) (a b x y : ℝ) (ha : 0<a) (hab : T.feasible a b)
    (hx : 0≤x) (hy : 0≤y) (hb : y≤(b/a)*x) : T.feasible x y := by
  have h0 : 0≤x/a := div_nonneg hx ha.le
  have hscale := T.scale a b (x/a) hab h0
  have he : x/a*a=x := (div_mul_cancel₀ _ ha.ne')
  rw [he] at hscale
  refine T.free x (x/a*b) x y hscale le_rfl hy ?_
  convert hb using 1
  ring

noncomputable def frontier (k : ℝ) (hk : 0≤k) : Technology where
  feasible x y := 0≤x ∧ 0≤y ∧ y≤k*x
  nonnegative := fun _ _ h=>⟨h.1,h.2.1⟩
  convex := by
    intro x y a b t hx ha ht ht'
    refine ⟨add_nonneg (mul_nonneg ht hx.1) (mul_nonneg (sub_nonneg.mpr ht') ha.1),
      add_nonneg (mul_nonneg ht hx.2.1) (mul_nonneg (sub_nonneg.mpr ht') ha.2.1),?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ht,mul_le_mul_of_nonneg_left ha.2.2 (sub_nonneg.mpr ht')]
  free := by
    intro x y a b h hxa hb hby
    exact ⟨le_trans h.1 hxa,hb,le_trans hby (le_trans h.2.2 (mul_le_mul_of_nonneg_left hxa hk))⟩
  scale := by
    intro x y t h ht
    exact ⟨mul_nonneg ht h.1,mul_nonneg ht h.2.1,by nlinarith [mul_le_mul_of_nonneg_left h.2.2 ht]⟩

theorem slopeNonneg (D : Data) : 0≤slope D :=
  le_trans (div_nonneg D.hy1 D.hx1.le) (le_max_left _ _)

theorem frontierContains (D : Data) : containing D (frontier (slope D) (slopeNonneg D)) := by
  exact ⟨⟨D.hx1.le,D.hy1,(div_le_iff₀ D.hx1).mp (le_max_left _ _)⟩,
    ⟨D.hx2.le,D.hy2,(div_le_iff₀ D.hx2).mp (le_max_right _ _)⟩⟩

theorem characterization (D : Data) (x y : ℝ) :
    minimal D x y ↔ 0≤x ∧ 0≤y ∧ y≤slope D*x := by
  constructor
  · intro h
    exact h _ (frontierContains D)
  · rintro ⟨hx,hy,hle⟩ T hT
    unfold slope at hle
    rcases le_total (D.y1/D.x1) (D.y2/D.x2) with h|h
    · rw [max_eq_right h] at hle
      exact rayUnion T D.x2 D.y2 x y D.hx2 hT.2 hx hy hle
    · rw [max_eq_left h] at hle
      exact rayUnion T D.x1 D.y1 x y D.hx1 hT.1 hx hy hle

theorem inputEfficiency (D : Data) (x y : ℝ) (hx : 0<x) (hy : 0≤y) (hk : 0<slope D) (t : ℝ) :
    (0≤t ∧ minimal D (t*x) y) ↔ y/(slope D*x)≤t := by
  have hpos := mul_pos hk hx
  rw [characterization]
  constructor
  · rintro ⟨ht,_,_,hh⟩
    apply (div_le_iff₀ hpos).2
    nlinarith
  · intro h
    refine ⟨le_trans (div_nonneg hy hpos.le) h,mul_nonneg (le_trans (div_nonneg hy hpos.le) h) hx.le,hy,?_⟩
    nlinarith [(div_le_iff₀ hpos).mp h]

def sample : Data := ⟨1,2,2,3,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem concrete : minimal sample 2 4 ∧ ¬minimal sample 2 5 := by
  simp [characterization,sample,slope]
  norm_num

#print axioms rayUnion
#print axioms frontier
#print axioms frontierContains
#print axioms characterization
#print axioms inputEfficiency
#print axioms concrete
end LeanMathProofs.Range0901_0950.N0927
