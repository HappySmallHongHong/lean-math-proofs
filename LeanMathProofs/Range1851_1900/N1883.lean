import Mathlib

/- CuturiSoftDTWTwoGrid — Cuturi Blondel ICML2017 Eq1, Algorithm1 2x2 feasible alignment paths
Two-by-two monotone alignment grid distinct three paths and constant costs; exact soft minimum and strictly negative zero-cost self score for positive smoothing, no empirical claims.
https://arxiv.org/pdf/1703.01541 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1883
-- On a 2x2 grid there are precisely these three monotone complete paths.
inductive Move | diagonal | horizontal | vertical deriving DecidableEq
def paths : List (List Move) := [[Move.diagonal],[Move.horizontal,Move.vertical],[Move.vertical,Move.horizontal]]
def cost (c : ℝ) (p : List Move) : ℝ := (p.length+1)*c
def soft (g c : ℝ) := -g*Real.log ((paths.map fun p=>Real.exp (-cost c p/g)).sum)
theorem exact_paths (c : ℝ) : paths.map (cost c)=[2*c,3*c,3*c] := by norm_num [paths,cost]
theorem soft_formula (g c : ℝ) :
 soft g c= -g*Real.log (Real.exp (-(2*c)/g)+2*Real.exp (-(3*c)/g)) := by
 unfold soft
 simp [paths,cost]; ring_nf; simp
theorem strict_below_hard (g c : ℝ) (hg : 0 < g) :
 soft g c < 2*c := by
 rw [soft_formula]
 have he : 0 < Real.exp (-(2*c)/g) := Real.exp_pos _
 have h2 : 0 < Real.exp (-(3*c)/g) := Real.exp_pos _
 have hl := Real.log_lt_log he (show Real.exp (-(2*c)/g) < Real.exp (-(2*c)/g)+2*Real.exp (-(3*c)/g) by linarith)
 rw [Real.log_exp] at hl
 have hh:=mul_lt_mul_of_pos_left hl hg
 have hEq : g*(-(2*c)/g)= -(2*c) := by field_simp [ne_of_gt hg]; ring
 rw [hEq] at hh
 nlinarith
theorem constant_self (g : ℝ) (hg : 0 < g) : soft g 0= -g*Real.log 3 ∧ soft g 0 < 0 := by
 constructor
 · rw [soft_formula]; norm_num
 · simpa using strict_below_hard g 0 hg
theorem paths_count : paths.Nodup ∧ paths.length=3 := by decide
#print axioms paths_count
#print axioms exact_paths
#print axioms soft_formula
#print axioms strict_below_hard
#print axioms constant_self
end LeanMathProofs.Range1851_1900.N1883
