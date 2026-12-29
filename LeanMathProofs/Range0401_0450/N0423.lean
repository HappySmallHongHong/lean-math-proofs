import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/- CEMC 2025 Euclid Contest, question 5(b):
   https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
   Full range of cosine values satisfying the actual geometric-sequence condition. -/
namespace LeanMathProofs.Range0401_0450.N0423
noncomputable section

def Geo (θ : ℝ) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ 1+Real.sin θ = r*(2-2*Real.cos θ) ∧
    2+2*Real.cos θ = r*(1+Real.sin θ)

theorem geo_iff_sin (θ : ℝ) : Geo θ ↔ Real.sin θ = 1 ∨ Real.sin θ = -(1:ℝ)/3 := by
  have hc := Real.sin_sq_add_cos_sq θ
  constructor
  · rintro ⟨r,_,hr1,hr2⟩
    have hprod : (1+Real.sin θ)^2 =
        (2-2*Real.cos θ)*(2+2*Real.cos θ) := by
      calc
        _ = (r*(2-2*Real.cos θ))*(1+Real.sin θ) := by rw [← hr1]; ring
        _ = (2-2*Real.cos θ)*(r*(1+Real.sin θ)) := by ring
        _ = _ := by rw [←hr2]
    have hfac : (Real.sin θ-1)*(3*Real.sin θ+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h|h
    · left; linarith
    · right; linarith
  · intro hs
    have hprod : (1+Real.sin θ)^2 =
        (2-2*Real.cos θ)*(2+2*Real.cos θ) := by
      rcases hs with h|h <;> rw [h] at hc ⊢ <;> nlinarith
    have hA : 2-2*Real.cos θ ≠ 0 := by
      intro h
      have hc' : Real.cos θ=1 := by linarith
      rw [hc'] at hc
      rcases hs with h|h <;> rw [h] at hc <;> norm_num at hc
    have hB : 1+Real.sin θ ≠ 0 := by
      rcases hs with h|h <;> rw [h] <;> norm_num
    refine ⟨(1+Real.sin θ)/(2-2*Real.cos θ),div_ne_zero hB hA,?_,?_⟩
    · field_simp
    · field_simp [hA]
      nlinarith [hprod]

private def k : ℝ := 2*Real.sqrt 2/3
private theorem k_sq : k^2 = 8/9 := by
  unfold k
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
private theorem k_pos : 0 < k := by unfold k; positivity

theorem solution (c : ℝ) :
    (∃ θ : ℝ, Geo θ ∧ Real.cos θ=c) ↔ c=0 ∨ c=2*Real.sqrt 2/3 ∨ c=-(2*Real.sqrt 2/3) := by
  change (∃ θ : ℝ, Geo θ ∧ Real.cos θ=c) ↔ c=0 ∨ c=k ∨ c=-k
  constructor
  · rintro ⟨θ,hg,rfl⟩
    have hh := Real.sin_sq_add_cos_sq θ
    rcases (geo_iff_sin θ).1 hg with hs|hs
    · left; rw [hs] at hh; nlinarith
    · right
      rw [hs] at hh
      have h : (Real.cos θ-k)*(Real.cos θ+k)=0 := by nlinarith [k_sq]
      rcases mul_eq_zero.mp h with h|h
      · left; linarith
      · right; linarith
  · have θs : Real.sin (Real.arcsin (-(1:ℝ)/3)) = -(1:ℝ)/3 :=
      Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos : Real.cos (Real.arcsin (-(1:ℝ)/3)) = k := by
      have hh := Real.sin_sq_add_cos_sq (Real.arcsin (-(1:ℝ)/3))
      rw [θs] at hh
      have h : (Real.cos (Real.arcsin (-(1:ℝ)/3))-k)*
          (Real.cos (Real.arcsin (-(1:ℝ)/3))+k)=0 := by nlinarith [k_sq]
      rcases mul_eq_zero.mp h with h|h
      · linarith
      · linarith [Real.cos_arcsin_nonneg (-(1:ℝ)/3),k_pos]
    rintro (rfl|rfl|rfl)
    · refine ⟨Real.pi/2,(geo_iff_sin _).2 (Or.inl Real.sin_pi_div_two),Real.cos_pi_div_two⟩
    · exact ⟨Real.arcsin (-(1:ℝ)/3),(geo_iff_sin _).2 (Or.inr θs),hcos⟩
    · refine ⟨Real.pi-Real.arcsin (-(1:ℝ)/3),(geo_iff_sin _).2 (Or.inr ?_),?_⟩
      · rw [Real.sin_pi_sub,θs]
      · rw [Real.cos_pi_sub,hcos]
#print axioms geo_iff_sin
#print axioms solution
end
end LeanMathProofs.Range0401_0450.N0423
