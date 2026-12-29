import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Mokken monotone homogeneity model (1971), as presented in van Schuur
(2003), Mokken Scaling, §3, https://pure.rug.nl/ws/portalfiles/portal/32065541/SchuurWHvan-Mokken-RUG-2003.pdf#page=8 .
Two ordered latent classes with arbitrary item set, positive Bernoulli
response probabilities nondecreasing in latent ability. Local independence
is interpreted by conditional products for distinct items. Derive exact
covariance decomposition and nonnegative observed covariance; nontrivial
model not satisfying Rasch's ability-ratio invariance. -/
namespace LeanMathProofs.Range0951_1000.N0965
structure Model (I : Type*) where
  priorHigh : ℝ
  prior0 : 0≤priorHigh
  prior1 : priorHigh≤1
  lo : I→ℝ
  hi : I→ℝ
  lo0 : ∀ i,0<lo i
  lo1 : ∀ i,lo i<1
  hi0 : ∀ i,0<hi i
  hi1 : ∀ i,hi i<1
  monotone : ∀ i,lo i≤hi i

variable {I : Type*}
def marginal (M : Model I) (i : I) : ℝ :=
  (1-M.priorHigh)*M.lo i+M.priorHigh*M.hi i

def joint (M : Model I) (i j : I) : ℝ :=
  (1-M.priorHigh)*M.lo i*M.lo j+M.priorHigh*M.hi i*M.hi j

theorem covariance (M : Model I) (i j : I) :
    joint M i j-marginal M i*marginal M j =
      M.priorHigh*(1-M.priorHigh)*(M.hi i-M.lo i)*(M.hi j-M.lo j) := by
  unfold joint marginal
  ring

theorem nonnegativeCovariance (M : Model I) (i j : I) :
    marginal M i*marginal M j≤joint M i j := by
  have h := covariance M i j
  have hp := mul_nonneg (mul_nonneg (mul_nonneg M.prior0 (sub_nonneg.mpr M.prior1))
    (sub_nonneg.mpr (M.monotone i))) (sub_nonneg.mpr (M.monotone j))
  linarith

theorem strictCovariance (M : Model I) (i j : I) (hp : 0<M.priorHigh) (hp' : M.priorHigh<1)
    (hi : M.lo i<M.hi i) (hj : M.lo j<M.hi j) :
    marginal M i*marginal M j<joint M i j := by
  have h := covariance M i j
  have hpos := mul_pos (mul_pos (mul_pos hp (sub_pos.mpr hp')) (sub_pos.mpr hi)) (sub_pos.mpr hj)
  linarith

noncomputable def odds (x : ℝ) := x/(1-x)
theorem notRaschPossible :
    ∃ M : Model Bool, odds (M.hi false)/odds (M.lo false) ≠
      odds (M.hi true)/odds (M.lo true) ∧
      marginal M false*marginal M true<joint M false true := by
  let M : Model Bool :=
    {priorHigh := 1/2, prior0 := by norm_num, prior1 := by norm_num,
     lo := fun i=>if i then 1/4 else 1/3,
     hi := fun i=>if i then 3/4 else 2/3,
     lo0 := by intro i; cases i <;> norm_num,
     lo1 := by intro i; cases i <;> norm_num,
     hi0 := by intro i; cases i <;> norm_num,
     hi1 := by intro i; cases i <;> norm_num,
     monotone := by intro i; cases i <;> norm_num}
  refine ⟨M,?_,?_⟩
  · norm_num [M,odds]
  · exact strictCovariance M false true (by norm_num [M]) (by norm_num [M])
      (by norm_num [M]) (by norm_num [M])

#print axioms covariance
#print axioms nonnegativeCovariance
#print axioms strictCovariance
#print axioms notRaschPossible
end LeanMathProofs.Range0951_1000.N0965
