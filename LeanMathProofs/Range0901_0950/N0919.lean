import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Scarsini's bivariate concordance on copulas, with Blomqvist's beta.
Source: Mesiar et al., Convex weak concordance measures and their constructions
(2024), Sec. 2 (c1–c5), https://doi.org/10.1016/j.fss.2023.108841 ;
https://library.utia.cas.cz/separaty/2024/E/mesiar-0599050.pdf#page=2 .
We use unit-square copula functions and sequential pointwise continuity
(stronger-looking equivalent on the copula class). No assertion on values outside
the unit square. The reflection and transpose laws are relationally stated
on the corresponding copula, which is mathematically equivalent. -/
namespace LeanMathProofs.Range0901_0950.N0919

def Unit (x : ℝ) : Prop := 0≤x ∧ x≤1

structure Copula where
  c : ℝ → ℝ → ℝ
  zeroLeft : ∀ y, Unit y → c 0 y=0
  zeroRight : ∀ x, Unit x → c x 0=0
  oneLeft : ∀ y, Unit y → c 1 y=y
  oneRight : ∀ x, Unit x → c x 1=x
  increasing : ∀ a b x y, Unit a → Unit b → Unit x → Unit y → a≤b → x≤y →
    0≤c b y-c a y-c b x+c a x

theorem bounds (C : Copula) (x y : ℝ) (hx : Unit x) (hy : Unit y) :
    max 0 (x+y-1) ≤ C.c x y ∧ C.c x y≤min x y := by
  have h0 : Unit 0 := by norm_num [Unit]
  have h1 : Unit 1 := by norm_num [Unit]
  have a := C.increasing 0 x 0 y h0 hx h0 hy hx.1 hy.1
  have b := C.increasing x 1 y 1 hx h1 hy h1 hx.2 hy.2
  have c := C.increasing 0 x y 1 h0 hx hy h1 hx.1 hy.2
  have d := C.increasing x 1 0 y hx h1 h0 hy hx.2 hy.1
  rw [C.zeroLeft _ hy,C.zeroRight _ hx,C.zeroLeft _ h0] at a
  rw [C.oneLeft _ h1,C.oneRight _ hx,C.oneLeft _ hy] at b
  rw [C.oneRight _ hx,C.zeroLeft _ h1,C.zeroLeft _ hy] at c
  rw [C.oneLeft _ hy,C.zeroRight _ h1,C.zeroRight _ hx] at d
  exact ⟨max_le (by linarith) (by linarith),le_min (by linarith) (by linarith)⟩

noncomputable def minCopula : Copula where
  c := min
  zeroLeft := by intro y h; exact min_eq_left h.1
  zeroRight := by intro x h; exact min_eq_right h.1
  oneLeft := by intro y h; exact min_eq_right h.2
  oneRight := by intro x h; exact min_eq_left h.2
  increasing := by
    intro a b x y ha hb hx hy hab hxy
    simp only [min_def]
    split <;> split <;> split <;> split <;> linarith

def independent : Copula where
  c := (·*·)
  zeroLeft := by intros; ring
  zeroRight := by intros; ring
  oneLeft := by intros; ring
  oneRight := by intros; ring
  increasing := by
    intro a b x y ha hb hx hy hab hxy
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]

structure Concordance where
  k : Copula → ℝ
  normalization : k minCopula=1
  symmetry : ∀ C D, (∀ x y,Unit x→Unit y→D.c x y=C.c y x)→ k D=k C
  reflection : ∀ C D, (∀ x y,Unit x→Unit y→D.c x y=y-C.c (1-x) y)→ k D= -k C
  monotone : ∀ C D, (∀ x y,Unit x→Unit y→C.c x y≤D.c x y)→ k C≤k D
  continuity : ∀ (cs : ℕ → Copula) C,
    (∀ x y, Unit x → Unit y → ∀ ε : ℝ, 0<ε →
      ∃ N : ℕ, ∀ n, N≤n → |(cs n).c x y-C.c x y|<ε) →
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n,N≤n→|k (cs n)-k C|<ε

def reflect (C : Copula) : Copula where
  c x y := y-C.c (1-x) y
  zeroLeft := by intro y hy; norm_num; rw [C.oneLeft _ hy]; ring
  zeroRight := by
    intro x hx
    have hx' : Unit (1-x) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [C.zeroRight _ hx']; ring
  oneLeft := by intro y hy; norm_num; rw [C.zeroLeft _ hy]
  oneRight := by
    intro x hx
    have hx' : Unit (1-x) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [C.oneRight _ hx']; ring
  increasing := by
    intro a b x y ha hb hx hy hab hxy
    have ha' : Unit (1-a) := ⟨by linarith [ha.2],by linarith [ha.1]⟩
    have hb' : Unit (1-b) := ⟨by linarith [hb.2],by linarith [hb.1]⟩
    linarith [C.increasing (1-b) (1-a) x y hb' ha' hx hy (by linarith) hxy]

theorem independentZero (K : Concordance) : K.k independent=0 := by
  have h := K.reflection independent independent (by intro x y hx hy; simp only [independent]; ring)
  linarith

theorem range (K : Concordance) (C : Copula) : -1≤K.k C ∧ K.k C≤1 := by
  have h1 := K.monotone C minCopula (fun x y hx hy => (bounds C x y hx hy).2)
  have hr := K.reflection minCopula (reflect minCopula) (by intros; rfl)
  rw [K.normalization] at hr h1
  have h2 := K.monotone (reflect minCopula) C (by
    intro x y hx hy
    have hh := (bounds C x y hx hy).1
    change y - min (1-x) y ≤ C.c x y
    rw [max_le_iff] at hh
    simp only [min_def]; split <;> linarith [hh.1,hh.2])
  rw [hr] at h2
  exact ⟨h2,h1⟩

noncomputable def beta : Concordance where
  k C := 4*C.c (1/2) (1/2)-1
  normalization := by norm_num [minCopula]
  symmetry := by intro C D h; rw [h _ _ (by norm_num [Unit]) (by norm_num [Unit])]
  reflection := by
    intro C D h
    rw [h _ _ (by norm_num [Unit]) (by norm_num [Unit])]
    norm_num; ring
  monotone := by intro C D h; linarith [h (1/2) (1/2) (by norm_num [Unit]) (by norm_num [Unit])]
  continuity := by
    intro cs C h ε he
    obtain ⟨N,hN⟩ := h (1/2) (1/2) (by norm_num [Unit]) (by norm_num [Unit]) (ε/4) (by linarith)
    refine ⟨N,fun n hn=>?_⟩
    have hh := hN n hn
    rw [abs_lt] at hh ⊢
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem betaStrictAtCenter (C D : Copula) :
    beta.k C<beta.k D ↔ C.c (1/2) (1/2)<D.c (1/2) (1/2) := by
  change 4*C.c (1/2) (1/2)-1<4*D.c (1/2) (1/2)-1 ↔ _
  constructor <;> intro h <;> linarith

theorem betaDistinguishes : beta.k independent < beta.k minCopula := by
  rw [independentZero,beta.normalization]
  norm_num

#print axioms bounds
#print axioms minCopula
#print axioms independent
#print axioms reflect
#print axioms independentZero
#print axioms range
#print axioms beta
#print axioms betaStrictAtCenter
#print axioms betaDistinguishes
end LeanMathProofs.Range0901_0950.N0919
