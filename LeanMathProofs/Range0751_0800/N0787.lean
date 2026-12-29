import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Mohan–Neogy Condition C on an eta-invex set, as stated in
Noor et al., Generalized Preinvex Functions, AMEN 2020, p. 237, Definition 1
and Condition C: https://www.math.nthu.edu.tw/~amen/2020/AMEN-190424.pdf#page=2 .
Real-line specialization, path y+t eta(x,y), closure and both identities.
The two-parameter identity is derived, not postulated.
-/
namespace LeanMathProofs.Range0751_0800.N0787
structure Space where
  domain : Set ℝ
  inhabited : domain.Nonempty
  eta : ℝ → ℝ → ℝ
  invex : ∀ x ∈ domain, ∀ y ∈ domain, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    y+t*eta x y ∈ domain
  c1 : ∀ x ∈ domain, ∀ y ∈ domain, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    eta y (y+t*eta x y) = -t*eta x y
  c2 : ∀ x ∈ domain, ∀ y ∈ domain, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    eta x (y+t*eta x y) = (1-t)*eta x y

theorem selfZero (S : Space) (x : ℝ) (hx : x ∈ S.domain) : S.eta x x = 0 := by
  simpa using S.c1 x hx x hx 0 (by norm_num) (by norm_num)

theorem pathDifferenceOrdered (S : Space) (x y : ℝ) (hx : x ∈ S.domain) (hy : y ∈ S.domain)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    S.eta (y+t*S.eta x y) (y+s*S.eta x y) = (t-s)*S.eta x y := by
  by_cases hz : t = 0
  · have hs' : s = 0 := by linarith
    simp [hz,hs',selfZero S y hy]
  have ht0 : 0 < t := lt_of_le_of_ne (le_trans hs hst) (Ne.symm hz)
  let z := y+t*S.eta x y
  have hzmem := S.invex x hx y hy t ht0.le ht
  have hzy : S.eta y z = -t*S.eta x y := S.c1 x hx y hy t ht0.le ht
  let a := (t-s)/t
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hst) ht0.le
  have ha1 : a ≤ 1 := (div_le_one ht0).mpr (by linarith)
  have he := S.c1 y hy z hzmem a ha0 ha1
  have hpath : z+a*S.eta y z = y+s*S.eta x y := by
    rw [hzy]
    dsimp [z,a]
    field_simp [hz]
    ring
  rw [hpath,hzy] at he
  rw [show -a * (-t*S.eta x y) = (t-s)*S.eta x y by dsimp [a]; field_simp [hz]; ring] at he
  exact he

theorem pathDifference (S : Space) (x y : ℝ) (hx : x ∈ S.domain) (hy : y ∈ S.domain)
    (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    S.eta (y+t*S.eta x y) (y+s*S.eta x y) = (t-s)*S.eta x y := by
  rcases le_total s t with h|h
  · exact pathDifferenceOrdered S x y hx hy s t hs0 h ht1
  · have e := pathDifferenceOrdered S x y hx hy t s ht0 h hs1
    have hp := S.c1 (y+s*S.eta x y) (S.invex x hx y hy s hs0 hs1)
      (y+t*S.eta x y) (S.invex x hx y hy t ht0 ht1) 1 (by norm_num) (by norm_num)
    rw [e] at hp
    rw [show y+t*S.eta x y+1*((s-t)*S.eta x y) = y+s*S.eta x y by ring] at hp
    calc
      S.eta (y+t*S.eta x y) (y+s*S.eta x y) = -1*((s-t)*S.eta x y) := hp
      _ = (t-s)*S.eta x y := by ring

def dom : Set ℝ := {x | x ≤ 0 ∨ 1 ≤ x}
noncomputable def direction (x y : ℝ) : ℝ :=
  if (x ≤ 0 ∧ y ≤ 0) ∨ (1 ≤ x ∧ 1 ≤ y) then x-y else 0

theorem modelLaws (x y t : ℝ) (hx : x ∈ dom) (hy : y ∈ dom) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    y+t*direction x y ∈ dom ∧
    direction y (y+t*direction x y) = -t*direction x y ∧
    direction x (y+t*direction x y) = (1-t)*direction x y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · have hp : y+t*(x-y) ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hx,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-t) hy]
    rw [show direction x y = x-y by simp [direction,hx,hy]]
    refine ⟨Or.inl hp,?_⟩
    simp [direction,hx,hy,hp]
    ring
  · have hnx : ¬ 1 ≤ x := by linarith
    have hny : ¬ y ≤ 0 := by linarith
    simp [direction,hx,hy,hnx,hny,dom]
  · have hnx : ¬ x ≤ 0 := by linarith
    have hny : ¬ 1 ≤ y := by linarith
    simp [direction,hx,hy,hnx,hny,dom]
  · have hp : 1 ≤ y+t*(x-y) := by
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx),mul_nonneg (by linarith : 0 ≤ 1-t) (sub_nonneg.mpr hy)]
    rw [show direction x y = x-y by simp [direction,hx,hy]]
    refine ⟨Or.inr hp,?_⟩
    simp [direction,hx,hy,hp]
    ring

noncomputable def model : Space where
  domain := dom
  inhabited := ⟨0,Or.inl le_rfl⟩
  eta := direction
  invex x hx y hy t h0 h1 := (modelLaws x y t hx hy h0 h1).1
  c1 x hx y hy t h0 h1 := (modelLaws x y t hx hy h0 h1).2.1
  c2 x hx y hy t h0 h1 := (modelLaws x y t hx hy h0 h1).2.2

theorem nonconvex : (0 : ℝ) ∈ model.domain ∧ (1 : ℝ) ∈ model.domain ∧
    (1/2 : ℝ) ∉ model.domain ∧ model.eta (-2) (-1) = -1 := by
  norm_num [model,dom,direction]
#print axioms selfZero
#print axioms pathDifferenceOrdered
#print axioms pathDifference
#print axioms model
#print axioms nonconvex
end LeanMathProofs.Range0751_0800.N0787
