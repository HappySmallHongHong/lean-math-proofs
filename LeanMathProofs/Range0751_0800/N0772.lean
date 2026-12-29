import Mathlib.Data.List.Nodup
/-! CEMC 2022 Galois Q4(a). Letters A,B,C,D,E encoded 0..4.
Enumerate words with no equal successive letters by adding an allowed
first letter, proving exact membership and uniqueness. -/
namespace LeanMathProofs.Range0751_0800.N0772
def valid : List ℕ → Prop
  | [] => True
  | x :: xs => x<5 ∧ xs.head?≠some x ∧ valid xs

def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs =>
      ((List.range 5).filter fun x => decide (xs.head?≠some x)).map fun x => x::xs

theorem exact_words (n : ℕ) (w : List ℕ) : w∈words n ↔ w.length=n ∧ valid w := by
  induction n generalizing w with
  | zero => cases w <;> simp [words,valid]
  | succ n ih =>
    cases w with
    | nil => simp [words,valid]
    | cons a w =>
      simp [words,valid,ih,and_assoc,and_comm,and_left_comm]

theorem nodup_words (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_flatMap]
    constructor
    · intro xs _
      apply List.Nodup.map
      · intro a b he
        exact (List.cons.inj he).1
      · exact List.nodup_range.filter _
    · apply ih.imp
      intro a b hn w ha hb
      simp only [List.mem_map,List.mem_filter] at ha hb
      obtain ⟨x,_,rfl⟩ := ha
      obtain ⟨y,_,he⟩ := hb
      exact hn (List.cons.inj he).2.symm

def selected := (words 5).filter fun w => decide (w.head?=some 0 ∧ w.getLast?=some 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem answer : selected.length=52 := by decide
#print axioms exact_words
#print axioms nodup_words
#print axioms answer
end LeanMathProofs.Range0751_0800.N0772
