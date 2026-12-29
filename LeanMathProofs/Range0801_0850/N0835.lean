import Mathlib.Data.List.Nodup
/-! CEMC Fryer 2018 Q4(c). Decimal digit words over {1,2}; maximal
constant runs are counted by one plus changes between successive digits.
Each positive word of sum 7 has length from 1 through 7. -/
namespace LeanMathProofs.Range0801_0850.N0835
def valid : List ℕ → Prop
  | [] => True
  | d::w => (d=1 ∨ d=2) ∧ valid w

def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [1::w,2::w]

def blocks : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a::b::w => (if a=b then 0 else 1) + blocks (b::w)

theorem exact_words (n : ℕ) (w : List ℕ) :
    w∈words n ↔ w.length=n ∧ valid w := by
  induction n generalizing w with
  | zero => cases w <;> simp [words,valid]
  | succ n ih =>
    cases w with
    | nil => simp [words,valid]
    | cons a w =>
      simp only [words,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,valid,ih]
      constructor
      · rintro ⟨u,⟨hlen,hv⟩,he|he⟩
        · rcases he with ⟨rfl,rfl⟩
          exact ⟨hlen,Or.inl rfl,hv⟩
        · rcases he with ⟨rfl,rfl⟩
          exact ⟨hlen,Or.inr rfl,hv⟩
      · rintro ⟨hlen,ha,hv⟩
        refine ⟨w,⟨hlen,hv⟩,?_⟩
        rcases ha with rfl|rfl
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩

theorem unique_words (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_flatMap]
    constructor
    · intro w _
      simp
    · apply ih.imp
      intro a b hab w hwa hwb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hwa hwb
      rcases hwa with he|he <;> rcases hwb with he'|he' <;>
        rw [he] at he' <;> simp_all

theorem length_le_sum (w : List ℕ) (h : valid w) : w.length≤w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rcases h with ⟨ha,hw⟩
    have hle := ih hw
    simp only [List.length_cons,List.sum_cons]
    rcases ha with rfl|rfl <;> omega

def count (n : ℕ) := ((words n).filter fun w => decide (w.sum=7 ∧ blocks w≤3)).length

theorem eligible_bounded (w : List ℕ) (h : valid w) (hs : w.sum=7) :
    w.length∈List.range 8 ∧ w∈words w.length := by
  have hl := length_le_sum w h
  exact ⟨by simp; omega, (exact_words _ _).2 ⟨rfl,h⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem answer : ((List.range 8).map count).sum=16 := by decide
#print axioms exact_words
#print axioms unique_words
#print axioms eligible_bounded
#print axioms answer
end LeanMathProofs.Range0801_0850.N0835
