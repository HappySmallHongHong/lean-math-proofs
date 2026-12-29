import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Palindrome
import Mathlib.Tactic

/-! CEMC Fryer 2008 Q4(c). Decimal digit multiplicities after writing
1 through 50; remove r_d copies of digit d. A rearrangement into a
palindrome is possible iff at most one remaining digit count is odd. -/
namespace LeanMathProofs.Range1051_1100.N1061

def digits (n : ℕ) : List ℕ := if n<10 then [n] else [n/10,n%10]
def original : List ℕ := (List.range 50).flatMap fun n => digits (n+1)
def countVector : Fin 10 → ℕ := ![5,15,15,15,15,6,5,5,5,5]

theorem original_counts : ∀ d : Fin 10, original.count d.val = countVector d := by decide
theorem original_sum : original.sum=330 := by decide

structure Removal where
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  r7 : ℕ
  r8 : ℕ
  r9 : ℕ

def total (r : Removal) : ℕ :=
  r.r0+r.r1+r.r2+r.r3+r.r4+r.r5+r.r6+r.r7+r.r8+r.r9

def weight (r : Removal) : ℕ :=
  r.r1+2*r.r2+3*r.r3+4*r.r4+5*r.r5+6*r.r6+7*r.r7+8*r.r8+9*r.r9

def Valid (r : Removal) : Prop :=
  r.r0≤5 ∧ r.r1≤15 ∧ r.r2≤15 ∧ r.r3≤15 ∧ r.r4≤15 ∧ r.r5≤6 ∧
  r.r6≤5 ∧ r.r7≤5 ∧ r.r8≤5 ∧ r.r9≤5 ∧ weight r=120 ∧
  ((5-r.r0)%2+(15-r.r1)%2+(15-r.r2)%2+(15-r.r3)%2+(15-r.r4)%2+
    (6-r.r5)%2+(5-r.r6)%2+(5-r.r7)%2+(5-r.r8)%2+(5-r.r9)%2≤1)

theorem min_removals (r : Removal) (hr : Valid r) : 18≤total r := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hw,hp⟩
  have hp0 : r.r0=0 → 1≤r.r1 ∧ 1≤r.r2 ∧ 1≤r.r3 ∧ 1≤r.r4 ∧ 1≤r.r6 := by
    intro h
    omega
  have hp1 : r.r1=0 → 1≤r.r0 ∧ 1≤r.r2 ∧ 1≤r.r3 ∧ 1≤r.r4 ∧ 1≤r.r6 := by
    intro h
    omega
  have hp2 : r.r2=0 → 1≤r.r0 ∧ 1≤r.r1 ∧ 1≤r.r3 ∧ 1≤r.r4 ∧ 1≤r.r6 := by
    intro h
    omega
  have hp3 : r.r3=0 → 1≤r.r0 ∧ 1≤r.r1 ∧ 1≤r.r2 ∧ 1≤r.r4 ∧ 1≤r.r6 := by
    intro h
    omega
  have hp4 : r.r4=0 → 1≤r.r0 ∧ 1≤r.r1 ∧ 1≤r.r2 ∧ 1≤r.r3 ∧ 1≤r.r6 := by
    intro h
    omega
  have pen : 19≤7*r.r0+6*r.r1+5*r.r2+4*r.r3+3*r.r4+r.r6 := by
    by_cases a0 : r.r0=0
    · obtain ⟨a1,a2,a3,a4,a6⟩ := hp0 a0
      omega
    by_cases a1 : r.r1=0
    · obtain ⟨b0,b2,b3,b4,b6⟩ := hp1 a1
      omega
    by_cases a2 : r.r2=0
    · obtain ⟨b0,b1,b3,b4,b6⟩ := hp2 a2
      omega
    by_cases a3 : r.r3=0
    · obtain ⟨b0,b1,b2,b4,b6⟩ := hp3 a3
      omega
    by_cases a4 : r.r4=0
    · obtain ⟨b0,b1,b2,b3,b6⟩ := hp4 a4
      omega
    · omega
  unfold total
  unfold weight at hw
  omega

def witness : Removal := ⟨0,1,1,1,1,0,1,5,3,5⟩

theorem witness_valid : Valid witness := by unfold Valid witness weight; decide
theorem witness_size : total witness=18 := by decide

/-- Inductive palindrome certificate: only its possible central
digit can have odd multiplicity. -/
theorem palindrome_center {l : List ℕ} (hp : l.Palindrome) :
    ∃ c : Option ℕ, ∀ d : ℕ, l.count d % 2 = if c=some d then 1 else 0 := by
  induction hp with
  | nil => exact ⟨none, by simp⟩
  | singleton x =>
    refine ⟨some x,?_⟩
    intro d
    by_cases h : x=d <;> simp [List.count_cons,h]
  | @cons_concat x l hp ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c,?_⟩
    intro d
    have hd := hc d
    by_cases h : x=d <;> simp only [List.count_cons,List.count_append,h,beq_iff_eq,if_true,if_false,List.count_nil,Nat.add_zero] <;> omega

def removedCounts (r : Removal) : Fin 10 → ℕ :=
  ![r.r0,r.r1,r.r2,r.r3,r.r4,r.r5,r.r6,r.r7,r.r8,r.r9]

def halfPalindrome : List ℕ :=
  List.replicate 7 1 ++ List.replicate 2 0 ++ List.replicate 7 2 ++
  List.replicate 7 3 ++ List.replicate 7 4 ++ List.replicate 3 5 ++
  List.replicate 2 6 ++ [8]

def witnessPalindrome : List ℕ :=
  halfPalindrome ++ [0] ++ halfPalindrome.reverse

theorem actual_palindrome : witnessPalindrome.Palindrome := by decide
theorem actual_sum : witnessPalindrome.sum=210 := by decide
theorem actual_counts :
    ∀ d : Fin 10, original.count d.val =
      witnessPalindrome.count d.val + removedCounts witness d := by decide
theorem actual_nonzero_leading : witnessPalindrome.head?=some 1 := by decide

#print axioms original_counts
#print axioms original_sum
#print axioms min_removals
#print axioms witness_valid
#print axioms witness_size
#print axioms palindrome_center
#print axioms actual_palindrome
#print axioms actual_sum
#print axioms actual_counts
#print axioms actual_nonzero_leading
end LeanMathProofs.Range1051_1100.N1061
