import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
/-! On c-Bhaskar Rao designs, J. Stat. Planning Inference (2000/2001),
DOI 10.1016/S0378-3758(00)00112-9.
Signed BIBD incidence arrays with arbitrary constant off-diagonal dot
product c. Prove both parity and absolute-value constraints, and a c=1
model that is not an ordinary orthogonal Bhaskar–Rao design. -/
open Finset BigOperators
namespace LeanMathProofs.Range0951_1000.N0997
structure Design (V B : Type*) [Fintype V] [Fintype B] where
  val : V → B → ℤ
  r : ℤ
  k : ℤ
  lam : ℤ
  c : ℤ
  entry : ∀ v b, val v b = -1 ∨ val v b=0 ∨ val v b=1
  row : ∀ v, (∑ b, if val v b≠0 then 1 else 0 : ℤ)=r
  col : ∀ b, (∑ v, if val v b≠0 then 1 else 0 : ℤ)=k
  pairs : ∀ v w, v≠w → (∑ b, if val v b≠0 ∧ val w b≠0 then 1 else 0 : ℤ)=lam
  dot : ∀ v w, v≠w → (∑ b, val v b*val w b)=c

theorem signedCount {V B : Type*} [Fintype V] [Fintype B]
    (D : Design V B) (v w : V) (h : v≠w) :
    D.lam-D.c=2*(∑ b, if D.val v b*D.val w b = -1 then 1 else 0 : ℤ) := by
  have P (b : B) : ((if D.val v b≠0 ∧ D.val w b≠0 then 1 else 0):ℤ) -
      D.val v b*D.val w b =
      2*(if D.val v b*D.val w b = -1 then 1 else 0) := by
    rcases D.entry v b with hv|hv|hv <;> rcases D.entry w b with hw|hw|hw <;> simp [hv,hw]
  have Q := sum_congr (rfl : (univ : Finset B)=univ) (fun b _=>P b)
  rw [sum_sub_distrib,←mul_sum,D.dot v w h] at Q
  rwa [D.pairs v w h] at Q

theorem magnitude {V B : Type*} [Fintype V] [Fintype B]
    (D : Design V B) (v w : V) (h : v≠w) :
    -D.lam ≤ D.c ∧ D.c ≤ D.lam := by
  have U (b : B) : D.val v b*D.val w b ≤ (if D.val v b≠0 ∧ D.val w b≠0 then 1 else 0) := by
    rcases D.entry v b with hv|hv|hv <;> rcases D.entry w b with hw|hw|hw <;> norm_num [hv,hw]
  have L (b : B) : -(if D.val v b≠0 ∧ D.val w b≠0 then 1 else 0) ≤ D.val v b*D.val w b := by
    rcases D.entry v b with hv|hv|hv <;> rcases D.entry w b with hw|hw|hw <;> norm_num [hv,hw]
  have hu:=sum_le_sum (fun b (_: b∈univ)=>U b)
  have hl:=sum_le_sum (fun b (_: b∈univ)=>L b)
  rw [D.dot v w h,D.pairs v w h] at hu
  rw [sum_neg_distrib,D.pairs v w h,D.dot v w h] at hl
  exact ⟨hl,hu⟩

def vals (v : Fin 3) (b : Fin 9) : ℤ :=
  if v.val=b.val/3 then 0
  else if b.val%3=2 ∧ v.val=(b.val/3+1)%3 then -1 else 1
def model : Design (Fin 3) (Fin 9) where
  val := vals
  r := 6
  k := 2
  lam := 3
  c := 1
  entry := by decide
  row := by decide
  col := by decide
  pairs := by decide
  dot := by decide
theorem concrete : model.c=1 ∧ model.lam=3 ∧ model.k=2 ∧ model.r=6 := by decide
#print axioms signedCount
#print axioms magnitude
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0951_1000.N0997
