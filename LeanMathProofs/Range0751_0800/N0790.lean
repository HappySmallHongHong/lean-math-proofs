import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Hashimoto–Hirata–Kesten–Kurino–Ünver, Two axiomatic approaches to
the probabilistic serial mechanism, Theoretical Economics 9 (2014),
259–261, Definition 1 and Theorem 1:
https://www.wzb.eu/system/files/docs/ende/wett/hhkku-te-2014.pdf#page=7
Exact two-agent two-object specialization with unit supply and both
objects acceptable. A bistochastic assignment is parameterized by its
diagonal probability x; non-wastefulness is automatic as supply clears.
The two strict preferences are specified by their top objects.
Ordinal fairness says any positive recipient's cumulative probability
at that object does not exceed any other agent's respective cumulative
probability there. We derive the unique allocation and verify existence
for every profile, not the general probabilistic serial theorem.
-/
namespace LeanMathProofs.Range0751_0800.N0790

def probability (x : ℝ) (i a : Bool) : ℝ :=
  if i = a then x else 1-x

def top (t0 t1 i : Bool) : Bool := if i then t1 else t0

def surplus (x : ℝ) (t0 t1 i a : Bool) : ℝ :=
  if a = top t0 t1 i then probability x i a else 1

structure Assignment (t0 t1 : Bool) where
  x : ℝ
  nonnegative : 0 ≤ x
  atMostOne : x ≤ 1
  ordinalFair : ∀ i j a : Bool, 0 < probability x i a →
    surplus x t0 t1 i a ≤ surplus x t0 t1 j a

noncomputable def serial (t0 t1 : Bool) : ℝ :=
  if t0 = t1 then 1/2 else if t0 then 0 else 1

theorem rowSum (x : ℝ) (i : Bool) : probability x i false + probability x i true = 1 := by
  cases i <;> simp [probability]

theorem columnSum (x : ℝ) (a : Bool) : probability x false a + probability x true a = 1 := by
  cases a <;> simp [probability]

theorem characterize {t0 t1 : Bool} (A : Assignment t0 t1) : A.x = serial t0 t1 := by
  cases t0 <;> cases t1
  · have h0 := A.ordinalFair false true false
    have h1 := A.ordinalFair true false false
    simp [probability,surplus,top] at h0 h1
    simp [serial]
    by_cases h : A.x < 1/2
    · have H := h1 (by linarith)
      linarith
    · by_cases h' : 1/2 < A.x
      · have H := h0 (by linarith)
        linarith
      · linarith
  · have h := A.ordinalFair false true true
    simp [probability,surplus,top] at h
    simp [serial]
    by_cases hn : A.x = 1
    · exact hn
    · exact le_antisymm A.atMostOne (h (lt_of_le_of_ne A.atMostOne hn))
  · have h := A.ordinalFair false true false
    simp [probability,surplus,top] at h
    simp [serial]
    by_cases hn : A.x = 0
    · exact hn
    · exact le_antisymm (h (lt_of_le_of_ne A.nonnegative (Ne.symm hn))) A.nonnegative
  · have h0 := A.ordinalFair false true true
    have h1 := A.ordinalFair true false true
    simp [probability,surplus,top] at h0 h1
    simp [serial]
    by_cases h : A.x < 1/2
    · have H := h0 (by linarith)
      linarith
    · by_cases h' : 1/2 < A.x
      · have H := h1 (by linarith)
        linarith
      · linarith

noncomputable def model (t0 t1 : Bool) : Assignment t0 t1 where
  x := serial t0 t1
  nonnegative := by cases t0 <;> cases t1 <;> norm_num [serial]
  atMostOne := by cases t0 <;> cases t1 <;> norm_num [serial]
  ordinalFair := by
    intro i j a h
    cases t0 <;> cases t1 <;> cases i <;> cases j <;> cases a <;>
      norm_num [serial,probability,surplus,top] at h ⊢

theorem examples : (model false false).x = 1/2 ∧ (model false true).x = 1 ∧
    (model true false).x = 0 ∧ (model true true).x = 1/2 := by norm_num [model,serial]

#print axioms rowSum
#print axioms columnSum
#print axioms characterize
#print axioms model
#print axioms examples
end LeanMathProofs.Range0751_0800.N0790
