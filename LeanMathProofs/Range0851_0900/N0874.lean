import Mathlib.Tactic
import Mathlib.Data.Finset.Basic
/-! COMC 2016 B4 p.6, https://cms.math.ca/wp-content/uploads/2024/06/comc2016-official-solutions-en.pdf#page=6
Repeated floor division by 3 is quotient by 3^k; lucky iff all positive iterates not multiples of 3. The finite count is checked in Lean's kernel. -/
namespace LeanMathProofs.Range0851_0900.N0874
open Finset
def Lucky (n : ℕ) : Prop := 0<n ∧ ∀ k : ℕ, n/3^k=0 ∨ ¬ 3 ∣ n/3^k
def luckyCheck (n : ℕ) : Bool :=
  decide (0<n ∧ ∀ k : Fin 7, n/3^k.val=0 ∨ ¬ 3 ∣ n/3^k.val)
theorem check_iff (n : ℕ) (hn : n≤1000) : luckyCheck n = true ↔ Lucky n := by
  simp only [luckyCheck,decide_eq_true_eq,Lucky]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun k => ?_⟩
    by_cases hk : k<7
    · exact h ⟨k,hk⟩
    · left
      have hpow : (3:ℕ)^7≤3^k := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.div_eq_of_lt (by norm_num at hpow; omega)
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun k => h k.val⟩
def luckyNumbers : Finset ℕ := (range 1001).filter (fun n => luckyCheck n=true)
theorem mem_iff (n : ℕ) : n∈luckyNumbers ↔ n≤1000 ∧ Lucky n := by
  simp [luckyNumbers,mem_filter,mem_range]
  constructor
  · rintro ⟨hn,hc⟩
    exact ⟨by omega,(check_iff n (by omega)).mp hc⟩
  · rintro ⟨hn,hl⟩
    exact ⟨by omega,(check_iff n hn).mpr hl⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem cardinality : luckyNumbers.card=126 := by decide
#print axioms check_iff
#print axioms mem_iff
#print axioms cardinality
end LeanMathProofs.Range0851_0900.N0874
