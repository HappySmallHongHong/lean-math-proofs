import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/- Echenique–Fryer, author manuscript June 2006, p32 Lemma6(2).
A nonnegative irreducible matrix can have an eigenvalue -L with equal modulus.
If a positive eigenvector for L exists, the correct weak modulus bound
follows directly by the maximal weighted norm argument. -/
namespace LeanMathProofs.Corrections.C0019
open scoped BigOperators

theorem weak_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : ι → ι → ℝ) (L : ℝ) (y : ι → ℝ)
    (hC : ∀ i j, 0≤C i j) (hy : ∀ i, 0<y i)
    (hL : ∀ i, (∑ j, C i j*y j)=L*y i)
    (σ : ℂ) (w : ι → ℂ) (hw : ∃ j, w j ≠ 0)
    (he : ∀ i, (∑ j, (C i j : ℂ)*w j)=σ*w i) :
    ‖σ‖ ≤ L := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (fun j=>‖w j‖/y j) Finset.univ_nonempty
  let M := ‖w i‖/y i
  have hM : ∀ j, ‖w j‖≤M*y j := by
    intro j
    exact (div_le_iff₀ (hy j)).mp (hi j (Finset.mem_univ j))
  obtain ⟨k,hk⟩ := hw
  have hkpos : 0<‖w k‖ := norm_pos_iff.mpr hk
  have hMi : 0<M := by
    have h := hM k
    by_contra hn
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (hy k).le
    linarith
  have hwi : M*y i=‖w i‖ := by
    dsimp [M]
    field_simp [ne_of_gt (hy i)]
  have hwi0 : 0<‖w i‖ := hwi ▸ mul_pos hMi (hy i)
  have hh : ‖σ‖*‖w i‖ ≤ L*‖w i‖ := calc
    ‖σ‖*‖w i‖ = ‖σ*w i‖ := (norm_mul _ _).symm
    _ = ‖∑ j, (C i j : ℂ)*w j‖ := by rw [he i]
    _ ≤ ∑ j, ‖(C i j : ℂ)*w j‖ := norm_sum_le _ _
    _ = ∑ j, C i j*‖w j‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hC i j)]
    _ ≤ ∑ j, C i j*(M*y j) := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hM j) (hC i j))
    _ = M*(∑ j, C i j*y j) := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    _ = L*‖w i‖ := by rw [hL,← hwi];ring
  exact le_of_mul_le_mul_right hh hwi0

def swap (i j : Fin 2) : ℝ := if i=j then 0 else 1

theorem swap_nonnegative (i j : Fin 2) : 0≤swap i j := by
  unfold swap;split <;> norm_num

theorem swap_irreducible (i j : Fin 2) : Relation.TransGen (fun u v=>0<swap u v) i j := by
  fin_cases i <;> fin_cases j
  · exact Relation.TransGen.tail (Relation.TransGen.single (b:=1) (by norm_num [swap])) (by norm_num [swap])
  · exact Relation.TransGen.single (by norm_num [swap])
  · exact Relation.TransGen.single (by norm_num [swap])
  · exact Relation.TransGen.tail (Relation.TransGen.single (b:=0) (by norm_num [swap])) (by norm_num [swap])

theorem swap_perron (i : Fin 2) : (∑ j, swap i j*(1:ℝ))=1*(1:ℝ) := by
  fin_cases i <;> norm_num [Fin.sum_univ_two,swap]

def minus_vector (i : Fin 2) : ℂ := if i=0 then 1 else -1

theorem swap_minus (i : Fin 2) : (∑ j, (swap i j : ℂ)*minus_vector j)=(-1:ℂ)*minus_vector i := by
  fin_cases i <;> norm_num [Fin.sum_univ_two,swap,minus_vector]

theorem exact_equal_modulus :
    (∃ i, minus_vector i≠0) ∧ (-1:ℂ)≠1 ∧ ‖(-1:ℂ)‖ = (1:ℝ) := by
  refine ⟨⟨0,by norm_num [minus_vector]⟩,by norm_num,by norm_num⟩

#print axioms weak_bound
#print axioms swap_nonnegative
#print axioms swap_irreducible
#print axioms swap_perron
#print axioms swap_minus
#print axioms exact_equal_modulus
end LeanMathProofs.Corrections.C0019
