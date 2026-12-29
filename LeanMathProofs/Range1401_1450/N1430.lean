import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1430

def allocation (s t g : ℝ) := s+t*g
def disruption (s g x : ℝ) := (s+g-x)/(x-s)

 theorem equal_disruptions_and_efficiency (s₁ s₂ s₃ g₁ g₂ g₃ V : ℝ) (h₁ : 0 < g₁) (h₂ : 0 < g₂) (h₃ : 0 < g₃) (hV : s₁+s₂+s₃ < V) (t : ℝ) (ht : t=(V-(s₁+s₂+s₃))/(g₁+g₂+g₃)) : allocation s₁ t g₁+allocation s₂ t g₂+allocation s₃ t g₃=V ∧ disruption s₁ g₁ (allocation s₁ t g₁)=disruption s₂ g₂ (allocation s₂ t g₂) ∧ allocation s₃ t g₃ > s₃ := by
  have hg : 0 < g₁+g₂+g₃ := by positivity
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) hg
  have htV : t*(g₁+g₂+g₃)=V-(s₁+s₂+s₃) := (eq_div_iff (ne_of_gt hg)).1 ht
  unfold allocation disruption
  refine ⟨by linarith,?_,by nlinarith [mul_pos ht0 h₃]⟩
  have hd₁ : s₁+t*g₁-s₁ ≠ 0 := by nlinarith [mul_pos ht0 h₁]
  have hd₂ : s₂+t*g₂-s₂ ≠ 0 := by nlinarith [mul_pos ht0 h₂]
  field_simp [hd₁,hd₂]
  ring

 theorem three_player_model : allocation 1 (1/2) 2+allocation 2 (1/2) 4+allocation 3 (1/2) 6=12 ∧ disruption 1 2 2=disruption 2 4 4 := by
  norm_num [allocation,disruption]

theorem degenerate_propensity (s x : ℝ) (h : s < x) : disruption s 0 x = -1 := by
  unfold disruption
  apply (div_eq_iff (ne_of_gt (sub_pos.mpr h))).2
  ring

theorem source_example_nonunique :
    (4:ℝ)+9/2+11/2=14 ∧ (7/2:ℝ)+5+11/2=14 ∧
    disruption 3 0 4= -1 ∧ disruption 4 0 (9/2)= -1 ∧ disruption 5 0 (11/2)= -1 ∧
    disruption 3 0 (7/2)= -1 ∧ disruption 4 0 5= -1 ∧ disruption 5 0 (11/2)= -1 := by
  norm_num [disruption]
#print axioms degenerate_propensity
#print axioms source_example_nonunique
#print axioms equal_disruptions_and_efficiency
#print axioms three_player_model

end LeanMathProofs.Range1401_1450.N1430
