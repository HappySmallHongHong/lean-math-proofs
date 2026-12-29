import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1261
variable {I X : Type*} [Nonempty I]
def raw (q slack : I→ℝ) (x y z : I→X) (F : X→ℝ) (i : I) :=
  F (z i)-q i*F (x i)-(1-q i)*F (y i)-slack i
noncomputable def residual (q slack : I→ℝ) (x y z : I→X) (F : X→ℝ) :=
  sSup (Set.range fun i => max 0 (raw q slack x y z F i))
/-- Mathematics 14(12), 2209, Proposition 3: residual Lipschitz bound. 
Uniform input bound η is used directly rather than invoking a normed structure. -/
theorem stability (q slack : I→ℝ) (x y z : I→X)
    (hq : ∀ i,0≤q i ∧ q i≤1) (F G : X→ℝ) (η : ℝ) (he : 0≤η)
    (hFG : ∀ a,|F a-G a|≤η)
    (hF : BddAbove (Set.range fun i => max 0 (raw q slack x y z F i)))
    (hG : BddAbove (Set.range fun i => max 0 (raw q slack x y z G i))) :
    |residual q slack x y z F-residual q slack x y z G|≤2*η := by
  have hp (i : I) : |raw q slack x y z F i-raw q slack x y z G i|≤2*η := by
    have h1 := abs_le.mp (hFG (x i))
    have h2 := abs_le.mp (hFG (y i))
    have h3 := abs_le.mp (hFG (z i))
    have hxlo := mul_le_mul_of_nonneg_left h1.1 (hq i).1
    have hxhi := mul_le_mul_of_nonneg_left h1.2 (hq i).1
    have hylo := mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.mpr (hq i).2)
    have hyhi := mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.mpr (hq i).2)
    unfold raw; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs (i : I) (F G : ℝ) (h : |F-G|≤2*η) : max 0 F≤max 0 G+2*η := by
    apply max_le
    · linarith [le_max_left 0 G]
    · linarith [(abs_le.mp h).2,le_max_right 0 G]
  have h1 (i : I) : max 0 (raw q slack x y z F i) ≤ residual q slack x y z G+2*η :=
    (hs i _ _ (hp i)).trans (add_le_add_right (le_csSup hG ⟨i,rfl⟩) _)
  have h2 (i : I) : max 0 (raw q slack x y z G i) ≤ residual q slack x y z F+2*η := by
    have ht := hp i
    rw [abs_sub_comm] at ht
    exact (hs i _ _ ht).trans (add_le_add_right (le_csSup hF ⟨i,rfl⟩) _)
  have h3 : residual q slack x y z F ≤ residual q slack x y z G+2*η :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact h1 i)
  have h4 : residual q slack x y z G ≤ residual q slack x y z F+2*η :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact h2 i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms stability
end LeanMathProofs.Range1251_1300.N1261
