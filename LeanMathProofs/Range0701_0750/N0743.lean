import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Chen–Teng–Zhang, A Systematic Framework and Characterization of
Influence-Based Network Centrality, arXiv:1810.09981, Axioms3.1–3.2,
Theorem3.2: https://arxiv.org/pdf/1810.09981#page=11
Two-vertex directed influence profiles are two activation probabilities
(p,q) in [0,1]^2; deterministic graphs are their four Boolean corners.
Graph conformity here uses individual out-neighbor count, anonymity is
vertex swap, and the Bayesian axiom is convex mixing of profiles.
-/
namespace LeanMathProofs.Range0701_0750.N0743
def unit (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1
structure Centrality where
  score : ℝ → ℝ → Bool → ℝ
  anonymous : ∀ p q, unit p → unit q → score p q true = score q p false
  bayesian : ∀ p q r s a, unit p → unit q → unit r → unit s → unit a → ∀ v,
    score (a*p+(1-a)*r) (a*q+(1-a)*s) v =
      a*score p q v + (1-a)*score r s v
  conformity : ∀ p q : Bool,
    score (if p then 1 else 0) (if q then 1 else 0) false = if p then 1 else 0

theorem corners (C : Centrality) (p q : Bool) :
    C.score (if p then 1 else 0) (if q then 1 else 0) true = if q then 1 else 0 := by
  cases p <;> cases q <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    rw [C.anonymous _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)] <;>
    first | exact C.conformity false false | exact C.conformity true false |
      exact C.conformity false true | exact C.conformity true true

theorem uniqueness (C : Centrality) (p q : ℝ) (hp : unit p) (hq : unit q) :
    C.score p q false = p ∧ C.score p q true = q := by
  have u0 : unit 0 := by constructor <;> norm_num
  have u1 : unit 1 := by constructor <;> norm_num
  have f (p : ℝ) (hp : unit p) (q : ℝ) (hq : unit q) : C.score p q false = p := by
    have h0 := C.bayesian 1 0 0 0 p u1 u0 u0 u0 hp false
    have h1 := C.bayesian 1 1 0 1 p u1 u1 u0 u1 hp false
    have h := C.bayesian p 1 p 0 q hp u1 hp u0 hq false
    have c00 := C.conformity false false
    have c10 := C.conformity true false
    have c01 := C.conformity false true
    have c11 := C.conformity true true
    simp at c00 c10 c01 c11
    simp [c00,c10] at h0
    simp [c01,c11] at h1
    have e2 : q*p+(1-q)*p = p := by ring
    rw [e2] at h
    simp at h
    rw [h1,h0] at h
    linarith
  exact ⟨f p hp q hq,(C.anonymous p q hp hq).trans (f q hq p hp)⟩

noncomputable def model : Centrality where
  score p q v := if v then q else p
  anonymous := by intros; rfl
  bayesian := by intro p q r s a _ _ _ _ _ v; cases v <;> rfl
  conformity := by intros; rfl

theorem concrete : model.score (1/3) (3/4) false = 1/3 ∧
    model.score (1/3) (3/4) true = 3/4 := by simp [model]
#print axioms corners
#print axioms uniqueness
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0701_0750.N0743
