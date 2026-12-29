import Mathlib

namespace LeanMathProofs.Range1501_1550.N1526

/-- false denotes A and true denotes B. -/
def word : ℕ → List Bool
  | 0 => [false,false,true]
  | n+1 => (word n).flatMap (fun x => if x then [false] else [false,false,true])

def bPositions (xs : List Bool) : List ℕ :=
  (xs.zipIdx).filterMap (fun (x,i) => if x then some (i+1) else none)

/- The substitution grammar admits short recurrences for length and B-count.
   Select the B occurrence by descending these blocks, rather than constructing
   a thousands-element list inside kernel reduction. General correctness lemmas
   link the scalar calculation to the original list definitions. -/
private def block : ℕ → Bool → List Bool
  | 0, b => [b]
  | n+1, false => block n false ++ (block n false ++ block n true)
  | n+1, true => block n false

private theorem substitute_block (n : ℕ) (b : Bool) :
    (block n b).flatMap (fun x => if x then [false] else [false,false,true]) =
      block (n+1) b := by
  induction n generalizing b with
  | zero => cases b <;> rfl
  | succ n ih => cases b <;> simp only [block, List.flatMap_append, ih]

private theorem word_block (n : ℕ) : word n = block (n+1) false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, ih, substitute_block]

private def blen : ℕ → Bool → ℕ
  | 0, _ => 1
  | n+1, false => blen n false + (blen n false + blen n true)
  | n+1, true => blen n false

private def bcount : ℕ → Bool → ℕ
  | 0, false => 0
  | 0, true => 1
  | n+1, false => bcount n false + (bcount n false + bcount n true)
  | n+1, true => bcount n false

private theorem block_length (n : ℕ) (b : Bool) :
    (block n b).length = blen n b := by
  induction n generalizing b with
  | zero => cases b <;> rfl
  | succ n ih => cases b <;> simp only [block, blen, List.length_append, ih]

private def fromPos (xs : List Bool) (k : ℕ) : List ℕ :=
  (xs.zipIdx k).filterMap (fun (x,i) => if x then some (i+1) else none)

private theorem fromPos_append (xs ys : List Bool) (k : ℕ) :
    fromPos (xs ++ ys) k = fromPos xs k ++ fromPos ys (k + xs.length) := by
  simp only [fromPos, List.zipIdx_append, List.filterMap_append]

private theorem fromPos_length (n : ℕ) (b : Bool) (k : ℕ) :
    (fromPos (block n b) k).length = bcount n b := by
  induction n generalizing b k with
  | zero => cases b <;> rfl
  | succ n ih =>
    cases b <;> simp only [block, bcount, fromPos_append, List.length_append, ih]

private def choosePos : ℕ → Bool → ℕ → ℕ → Option ℕ
  | 0, false, _, _ => none
  | 0, true, k, i => if i = 0 then some (k+1) else none
  | n+1, true, k, i => choosePos n false k i
  | n+1, false, k, i =>
    if i < bcount n false then choosePos n false k i
    else if i - bcount n false < bcount n false then
      choosePos n false (k + blen n false) (i - bcount n false)
    else choosePos n true ((k + blen n false) + blen n false)
      ((i - bcount n false) - bcount n false)

private theorem choosePos_correct (n : ℕ) (b : Bool) (k i : ℕ) :
    (fromPos (block n b) k)[i]? = choosePos n b k i := by
  induction n generalizing b k i with
  | zero =>
    cases b
    · rfl
    · cases i <;> simp [fromPos, block, choosePos]
  | succ n ih =>
    cases b
    · simp only [block, choosePos, fromPos_append, block_length, List.getElem?_append,
        fromPos_length, ih]
    · exact ih false k i

/-- first word is number 9, represented as word 8 by zero-based indexing. -/
theorem first_long_word :
    (word 8).length ≥ 2026 ∧ ∀ n : Fin 8, (word n).length < 2026 := by
  constructor
  · rw [word_block, block_length]
    decide
  · intro n
    rw [word_block, block_length]
    fin_cases n <;> decide

theorem positions :
    (bPositions (word 8))[98]? = some 338 ∧
    (bPositions (word 8))[349]? = some 1194 := by
  change (fromPos (word 8) 0)[98]? = some 338 ∧
    (fromPos (word 8) 0)[349]? = some 1194
  rw [word_block, choosePos_correct, choosePos_correct]
  decide

#print axioms first_long_word
#print axioms positions

end LeanMathProofs.Range1501_1550.N1526
