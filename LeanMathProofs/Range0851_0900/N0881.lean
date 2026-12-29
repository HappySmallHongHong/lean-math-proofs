import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0881

theorem classification (x y : ℝ) :
    x+Int.fract y=732/100 ∧ y+(⌊x⌋:ℝ)=874/100 ↔ x=658/100 ∧ y=274/100 := by
  constructor
  · rintro ⟨h1,h2⟩
    have hfy := Int.fract_add_floor y
    have hnon := Int.fract_nonneg y
    have hlt := Int.fract_lt_one y
    have hsum : (⌊x⌋+⌊y⌋:ℤ)=8 := by
      have hlow : (7:ℝ)<((⌊x⌋+⌊y⌋:ℤ):ℝ) := by push_cast; linarith
      have hup : ((⌊x⌋+⌊y⌋:ℤ):ℝ)<9 := by push_cast; linarith
      have hlo : (7:ℤ)<⌊x⌋+⌊y⌋ := by exact_mod_cast hlow
      have hhi : ⌊x⌋+⌊y⌋<(9:ℤ) := by exact_mod_cast hup
      omega
    have hi : (⌊x⌋:ℝ)+(⌊y⌋:ℝ)=8 := by exact_mod_cast hsum
    have hx : x=658/100 := by linarith
    have hfloor : ⌊x⌋=6 := by apply Int.floor_eq_iff.mpr; rw [hx]; norm_num
    exact ⟨hx,by rw [hfloor] at h2; linarith⟩
  · rintro ⟨rfl,rfl⟩
    have h1 : ⌊(658/100:ℝ)⌋=6 := Int.floor_eq_iff.mpr (by norm_num)
    have h2 : ⌊(274/100:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    simp [Int.fract,h1,h2]
    norm_num

theorem fractional_answer (x y : ℝ) (h1 : x+Int.fract y=732/100)
    (h2 : y+(⌊x⌋:ℝ)=874/100) : Int.fract x=58/100 := by
  obtain ⟨rfl,_⟩ := (classification x y).mp ⟨h1,h2⟩
  have hf : ⌊(658/100:ℝ)⌋=6 := Int.floor_eq_iff.mpr (by norm_num)
  norm_num [Int.fract,hf]
#print axioms classification
#print axioms fractional_answer
end LeanMathProofs.Range0851_0900.N0881
