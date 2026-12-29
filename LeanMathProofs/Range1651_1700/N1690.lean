import Mathlib
namespace LeanMathProofs.Range1651_1700.N1690
noncomputable section
open scoped BigOperators
def plus {ι : Type*} (s : Finset ι) (p : ι → ι → ℝ) (i : ι) := ∑ j ∈ s,p i j
def minus {ι : Type*} (s : Finset ι) (p : ι → ι → ℝ) (i : ι) := ∑ j ∈ s,p j i
def net {ι : Type*} (s : Finset ι) (p : ι → ι → ℝ) (i : ι) := plus s p i-minus s p i
theorem zero_total {ι : Type*} (s : Finset ι) (p : ι → ι → ℝ) : ∑ i ∈ s,net s p i = 0 := by
  unfold net plus minus
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := s) (t := s)]
  -- The two double sums coincide by exchanging their dummy names.
  ring
theorem transpose_negate {ι : Type*} (s : Finset ι) (p : ι → ι → ℝ) (i : ι) :
    net s (fun a b => p b a) i = - net s p i := by
  unfold net plus minus
  ring
theorem bounded {ι : Type*} (s : Finset ι) (p : ι → ι → ℝ) (i : ι)
    (h : ∀ j ∈ s,0≤p i j ∧ p i j≤1 ∧ 0≤p j i ∧ p j i≤1) :
    -(s.card:ℝ) ≤ net s p i ∧ net s p i ≤ s.card := by
  have h1 : 0 ≤ plus s p i := Finset.sum_nonneg (fun j hj => (h j hj).1)
  have h2 : 0 ≤ minus s p i := Finset.sum_nonneg (fun j hj => (h j hj).2.2.1)
  have h3 : plus s p i ≤ s.card := by
    unfold plus
    calc
      _ ≤ ∑ j ∈ s,(1:ℝ) := Finset.sum_le_sum (fun j hj => (h j hj).2.1)
      _ = _ := by simp
  have h4 : minus s p i ≤ s.card := by
    unfold minus
    calc
      _ ≤ ∑ j ∈ s,(1:ℝ) := Finset.sum_le_sum (fun j hj => (h j hj).2.2.2)
      _ = _ := by simp
  unfold net
  constructor <;> linarith
theorem witness : net ({0,1}:Finset ℕ) (fun a b => if a=0 ∧ b=1 then 1 else 0) 0 = 1 := by norm_num [net,plus,minus]
#print axioms zero_total
#print axioms transpose_negate
#print axioms bounded
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1690
