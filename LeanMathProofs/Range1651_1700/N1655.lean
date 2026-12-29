import Mathlib

/- CMS CLMC2025 C4. Nine binary-letter strings excluding adjacent AA and BBB: exactly 21.
   Explicit full-length list enumeration, true=A and false=B. Official solution Q14. -/

namespace LeanMathProofs.Range1651_1700.N1655
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def strings : ℕ → List (List Bool)
| 0 => [[]]
| n+1 => (strings n).map (true :: ·) ++ (strings n).map (false :: ·)
def valid : List Bool → Bool
| true::true::_ => false
| false::false::false::_ => false
| _::xs => valid xs
| [] => true
theorem count : ((strings 9).filter valid).length=21 := by decide


theorem complete (n : ℕ) (xs : List Bool) : xs ∈ strings n ↔ xs.length=n := by
  induction n generalizing xs with
  | zero => simp [strings]
  | succ n ih =>
    cases xs with
    | nil => simp [strings]
    | cons b xs => cases b <;> simp [strings, ih]

theorem unique (n : ℕ) : (strings n).Nodup := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,List.nodup_append]
    refine ⟨ih.map (by intro a b h; simpa using h), ih.map (by intro a b h; simpa using h), ?_⟩
    simp [List.disjoint_left]
#print axioms unique
#print axioms complete
#print axioms count
end LeanMathProofs.Range1651_1700.N1655
