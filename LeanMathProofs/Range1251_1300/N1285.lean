import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1285
open scoped BigOperators
-- Albalahi et al., DML 16 (2025), Prop.2.1(i), p.109.
-- Edge table ordered by its endpoint degrees, a≤b. The equality characterization
-- here is edgewise equality (on connected graphs it means regularity).
noncomputable def hso (a b : ℝ) := Real.sqrt (a^2+b^2)/a
private theorem point (a b : ℝ) (ha : 0<a) (hab : a≤b) :
   Real.sqrt 2 ≤ hso a b ∧ (Real.sqrt 2=hso a b ↔ a=b) := by
  have p2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have p : 0≤Real.sqrt 2 := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (a^2+b^2))^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  have hs : 0≤Real.sqrt (a^2+b^2) := Real.sqrt_nonneg _
  unfold hso
  have hl : Real.sqrt 2*a ≤ Real.sqrt (a^2+b^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0≤a+b by linarith), show 0≤Real.sqrt 2*a by positivity]
  refine ⟨(le_div_iff₀ ha).2 hl, ?_⟩
  constructor
  · intro he
    have hee := (eq_div_iff ha.ne').1 he
    have hs2 := congrArg (fun t : ℝ => t^2) hee
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0≤a+b by linarith)]
  · rintro rfl
    apply (eq_div_iff ha.ne').2
    nlinarith [sq_nonneg (Real.sqrt 2*a-Real.sqrt (a^2+a^2)),show 0≤Real.sqrt 2*a by positivity]
theorem solution {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i∈s,0<a i) (hab : ∀ i∈s,a i≤b i) :
    (s.card:ℝ)*Real.sqrt 2 ≤ ∑ i∈s, hso (a i) (b i) ∧
    ((s.card:ℝ)*Real.sqrt 2 = ∑ i∈s,hso (a i) (b i) ↔ ∀ i∈s,a i=b i) := by
  have hconst : (∑ _i∈s, Real.sqrt 2) = (s.card:ℝ)*Real.sqrt 2 := by simp
  rw [← hconst]
  refine ⟨Finset.sum_le_sum (fun i hi => (point _ _ (ha i hi) (hab i hi)).1), ?_⟩
  constructor
  · intro he i hi
    have hz : (∑ j∈s, (hso (a j) (b j)-Real.sqrt 2))=0 := by rw [Finset.sum_sub_distrib, ← he]; ring
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => hso (a j) (b j)-Real.sqrt 2) (s := s)
      (fun j hj => sub_nonneg.mpr (point _ _ (ha j hj) (hab j hj)).1)).mp hz i hi
    exact (point _ _ (ha i hi) (hab i hi)).2.mp (by linarith)
  · intro he
    exact Finset.sum_congr rfl (fun i hi => (point _ _ (ha i hi) (hab i hi)).2.mpr (he i hi))
#print axioms solution
end LeanMathProofs.Range1251_1300.N1285
