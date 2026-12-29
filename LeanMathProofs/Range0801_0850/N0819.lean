import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Dubois, Fariñas del Cerro, Herzig and Prade, qualitative conditional
possibility via the maximal solution of the min equation:
https://ijcai.org/proceedings/1997/0010.pdf#page=2
A maxitive normalized possibility measure (real [0,1] scale, extending
the source finite ordinal chains embedded in [0,1]) with least-specific
conditional operator. Source convention on false events at zero-possibility
conditions is exceptional; our algebraic total extension takes the
maximum solution, and matches the source on positive conditioning. Unlike the baseline
unconditional two-valued possibility measure, this treats graded
conditioning and proves the conditional chain rule.
-/
namespace LeanMathProofs.Range0801_0850.N0819
structure Space (A : Type*) where
  pi : Set A → ℝ
  range : ∀ E, 0 ≤ pi E ∧ pi E ≤ 1
  empty : pi ∅ = 0
  full : pi Set.univ = 1
  maxitive : ∀ E F, pi (E∪F) = max (pi E) (pi F)

variable {A : Type*}
theorem monotone (P : Space A) {E F : Set A} (h : E⊆F) : P.pi E ≤ P.pi F := by
  have he := P.maxitive E F
  rw [Set.union_eq_right.mpr h] at he
  rw [he]
  exact le_max_left _ _

noncomputable def condition (x y : ℝ) : ℝ := if x=y then 1 else x

theorem solves (x y : ℝ) (hxy : x≤y) (hy : y≤1) :
    min (condition x y) y = x := by
  unfold condition
  split
  · rename_i e
    rw [min_eq_right hy,e]
  · exact min_eq_left hxy

theorem maximal (x y z : ℝ) (_hxy : x≤y) (hz : z≤1) (h : min z y=x) :
    z ≤ condition x y := by
  unfold condition
  split
  · exact hz
  · rename_i hne
    rcases le_total z y with hz'|hz'
    · rw [min_eq_left hz'] at h
      exact h.le
    · rw [min_eq_right hz'] at h
      exact False.elim (hne h.symm)

noncomputable def cond (P : Space A) (E F : Set A) : ℝ := condition (P.pi (E∩F)) (P.pi F)

theorem conditionalEquation (P : Space A) (E F : Set A) :
    min (cond P E F) (P.pi F) = P.pi (E∩F) :=
  solves _ _ (monotone P Set.inter_subset_right) (P.range F).2

theorem largestSolution (P : Space A) (E F : Set A) (z : ℝ) (hz : z≤1)
    (h : min z (P.pi F)=P.pi (E∩F)) : z ≤ cond P E F :=
  maximal _ _ _ (monotone P Set.inter_subset_right) hz h

theorem numericChain (x y z : ℝ) (hxy : x≤y) (hyz : y≤z) (hz : z≤1) :
    min (condition y z) (condition x y) = condition x z := by
  by_cases h1 : y=z
  · subst z
    simp only [condition,if_pos rfl]
    by_cases he : x=y
    · simp [he]
    · simp [he,min_eq_right (le_trans hxy hz)]
  · have h2 : x≠z := by
      intro h; exact h1 (le_antisymm hyz (h ▸ hxy))
    simp [condition,h1,h2]
    by_cases he : x=y
    · simp [he,min_eq_left (le_trans hyz hz)]
    · simp [he,min_eq_right hxy]

theorem chain (P : Space A) (E F G : Set A) :
    cond P (E∩F) G = min (cond P F G) (cond P E (F∩G)) := by
  let x := P.pi (E∩(F∩G))
  let y := P.pi (F∩G)
  let z := P.pi G
  have hxy : x≤y := monotone P Set.inter_subset_right
  have hyz : y≤z := monotone P Set.inter_subset_right
  unfold cond
  rw [Set.inter_assoc]
  exact (numericChain x y z hxy hyz (P.range G).2).symm

theorem emptyPositive (P : Space A) (F : Set A) (h : 0<P.pi F) :
    cond P ∅ F = 0 := by
  unfold cond condition
  rw [Set.empty_inter,P.empty,if_neg h.ne]

noncomputable def pi2 (E : Set Bool) : ℝ := by
  classical
  exact max (if false ∈ E then 1 else 0) (if true ∈ E then 1/2 else 0)

noncomputable def model : Space Bool where
  pi := pi2
  range := by
    classical
    intro E
    by_cases h0 : false ∈ E <;> by_cases h1 : true ∈ E <;> norm_num [pi2,h0,h1]
  empty := by
    classical
    norm_num [pi2]
  full := by
    classical
    norm_num [pi2]
  maxitive := by
    classical
    intro E F
    by_cases e0 : false ∈ E <;> by_cases e1 : true ∈ E <;>
      by_cases f0 : false ∈ F <;> by_cases f1 : true ∈ F <;> norm_num [pi2,e0,e1,f0,f1]

theorem concrete : cond model {true} Set.univ = 1/2 ∧ cond model {true} {true} = 1 := by
  classical
  norm_num [cond,condition,model,pi2]

#print axioms conditionalEquation
#print axioms largestSolution
#print axioms numericChain
#print axioms chain
#print axioms emptyPositive
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0801_0850.N0819
