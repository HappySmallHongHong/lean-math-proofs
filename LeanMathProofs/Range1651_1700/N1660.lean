import Mathlib

/- CMS CLMC2024 Q13. Six fair coin flips, H multiplies score by ten and T adds two, starting at two: 40/64 scores exceed 2024.
   Exact list of length six and ordered fold, each fair flip sequence probability 1/64. -/

namespace LeanMathProofs.Range1651_1700.N1660
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def score (xs : List Bool) : ℕ := xs.foldl (fun s b => if b then 10*s else s+2) 2
def strings : ℕ → List (List Bool)
| 0 => [[]]
| n+1 => (strings n).map (true :: ·) ++ (strings n).map (false :: ·)
theorem count : (strings 6).length=64 ∧ ((strings 6).filter (fun xs => 2024<score xs)).length=40 := by decide
theorem probability : (((strings 6).filter (fun xs => 2024<score xs)).length:ℚ)/(strings 6).length=5/8 := by rw [count.1,count.2]; norm_num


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
#print axioms probability
end LeanMathProofs.Range1651_1700.N1660
