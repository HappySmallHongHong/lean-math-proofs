import Mathlib.Tactic
namespace LeanMathProofs.Range1151_1200.N1191
/-- Permitted choice has another divisor remaining. The forced opponent move
removes all divisors, including the chosen number from the shared list. -/
def legal (s : List ℕ) (n : ℕ) : Bool :=
  s.contains n && s.any (fun d => d != n && n % d == 0)
def after (s : List ℕ) (n : ℕ) : List ℕ := s.filter (fun d => n % d != 0)
def scores : ℕ → List ℕ → List ℕ
| 0, _ => [0]
| k+1, s =>
  let moves := s.filter (legal s)
  if moves.isEmpty then [0]
  else moves.flatMap (fun n => (scores k (after s n)).map (n+·))
theorem chosen_removed (s : List ℕ) (n : ℕ) : n ∉ after s n := by
  simp [after]
theorem after_length_lt (s : List ℕ) (n : ℕ) (hn : n ∈ s) :
    (after s n).length < s.length := by
  unfold after
  exact List.length_filter_lt_length_iff_exists.mpr ⟨n,hn,by simp⟩
def initial : List ℕ := (List.range 10).map (·+1)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem solution : (scores 10 initial).foldl max 0 = 40 := by decide
theorem witness :
    let s := initial
    let s1 := after s 7
    let s2 := after s1 9
    let s3 := after s2 6
    let s4 := after s3 10
    let s5 := after s4 8
    legal s 7=true ∧ legal s1 9=true ∧ legal s2 6=true ∧
      legal s3 10=true ∧ legal s4 8=true ∧ (s5.filter (legal s5)).isEmpty=true ∧
      (7+9+6+10+8 : ℕ)=40 := by decide
#print axioms chosen_removed
#print axioms after_length_lt
#print axioms solution
#print axioms witness
end LeanMathProofs.Range1151_1200.N1191
