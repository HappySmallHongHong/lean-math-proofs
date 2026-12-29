import Mathlib

/- CMS CJMC2026 C4. Six distinct cards, two suits for each of three ranks: 240 permutations have no equal adjacent rank.
   List permutations' complete and unique, rank = label/2; direct kernel count. -/

namespace LeanMathProofs.Range1651_1700.N1662
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def good : List ℕ → Bool
| a::b::xs => (a/2 != b/2) && good (b::xs)
| _ => true
def allCards : List ℕ := [0,1,2,3,4,5]
theorem count : (allCards.permutations'.filter good).length=240 := by decide

theorem enumeration (xs : List ℕ) : xs ∈ allCards.permutations' ↔ xs.Perm allCards := List.mem_permutations'
theorem unique : allCards.permutations'.Nodup := by
  rw [← (List.permutations_perm_permutations' allCards).nodup_iff]
  exact List.nodup_permutations _ (by decide)
#print axioms unique
#print axioms enumeration
#print axioms count
end LeanMathProofs.Range1651_1700.N1662
