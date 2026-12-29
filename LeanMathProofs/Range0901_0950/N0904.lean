import Mathlib.Data.List.Permutation
/-! CEMC Hypatia 2017 Q4(b)(i). Zigzag decimal words are permutations
of digits 1..n, each consecutive triple alternating strict order.
G and L count words with a specified initial digit and initial rise/fall. -/
namespace LeanMathProofs.Range0901_0950.N0904
def digits (n : ℕ) : List ℕ := (List.range n).map (·+1)
def zigTail (a b : ℕ) : List ℕ → Bool
  | [] => true
  | c::xs => decide ((a<b ∧ c<b) ∨ (b<a ∧ b<c)) && zigTail b c xs
def zig : List ℕ → Bool
  | a::b::xs => zigTail a b xs
  | _ => true
def up (k : ℕ) : List ℕ → Bool
  | a::b::_ => decide (a=k ∧ a<b)
  | _ => false
def down (k : ℕ) : List ℕ → Bool
  | a::b::_ => decide (a=k ∧ b<a)
  | _ => false
def G (n k : ℕ) := ((digits n).permutations'.filter fun w => zig w && up k w).length
def L (n k : ℕ) := ((digits n).permutations'.filter fun w => zig w && down k w).length

theorem enumeration_exact (n : ℕ) (w : List ℕ) :
    w∈(digits n).permutations' ↔ List.Perm w (digits n) := List.mem_permutations'
theorem enumeration_unique (n : ℕ) : (digits n).permutations'.Nodup := by
  rw [← (List.permutations_perm_permutations' (digits n)).nodup_iff]
  apply List.nodup_permutations
  unfold digits
  apply List.Nodup.map
  · intro a b he
    exact Nat.add_right_cancel he
  · exact List.nodup_range
theorem G_exact (n k : ℕ) (w : List ℕ) :
    w∈((digits n).permutations'.filter fun u => zig u && up k u) ↔
      List.Perm w (digits n) ∧ zig w=true ∧ up k w=true := by
  simp [List.mem_permutations']
theorem L_exact (n k : ℕ) (w : List ℕ) :
    w∈((digits n).permutations'.filter fun u => zig u && down k u) ↔
      List.Perm w (digits n) ∧ zig w=true ∧ down k w=true := by
  simp [List.mem_permutations']
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem answer : G 6 3=L 5 3+L 5 4+L 5 5 := by decide
#print axioms enumeration_exact
#print axioms enumeration_unique
#print axioms G_exact
#print axioms L_exact
#print axioms answer
end LeanMathProofs.Range0901_0950.N0904
