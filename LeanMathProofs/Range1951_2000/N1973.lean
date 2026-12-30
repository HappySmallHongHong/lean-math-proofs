import Mathlib.Tactic
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1973
open BigOperators

/-! UKMT MOG 2026 Q4. Subtraction games. A strategy returns a losing pile to the opponent. -/
def legalA (n k:ℕ):Prop := (k=2∨k=3)∧k≤n
def legalB (n k:ℕ):Prop := (k=1∨k=3∨k=4)∧k≤n
inductive Won (legal:ℕ→ℕ→Prop) : ℕ→Prop
 | step {n k} : legal n k → (∀ j,legal (n-k) j→ Won legal (n-k-j)) → Won legal n
-- Strategy before the opponent's turn: complement to five, with exact final take.
theorem gameA_response (n k:ℕ) (hn:0<n) (hmod:n%5=0) (hk:legalA n k) :
 legalA (n-k) (5-k) ∧ (n-k-(5-k))%5=0 ∧ n-k-(5-k)<n := by
 unfold legalA at *
 omega
theorem first_A : ∀ k,legalA 100 k→ legalA (100-k) (5-k) ∧ 100-k-(5-k)=95 := by
 intro k hk;unfold legalA at *;omega
-- Losing residues for subtraction {1,3,4} are 0 or 2 modulo 7.
def loss (n:ℕ):Prop := n%7=0∨n%7=2
theorem move_from_loss (n k:ℕ) (h:loss n) (hk:legalB n k) : ¬ loss (n-k) := by
 unfold loss legalB at *;omega
theorem move_to_loss (n:ℕ) (h:¬loss n) : ∃ k,legalB n k ∧ loss (n-k) := by
 unfold loss legalB at *
 have hm:n%7<7:=Nat.mod_lt _ (by decide)
 by_cases h1:n%7=1
 · exact ⟨1,by omega,by omega⟩
 by_cases h3:n%7=3
 · exact ⟨3,by omega,by omega⟩
 by_cases h4:n%7=4
 · exact ⟨4,by omega,by omega⟩
 by_cases h5:n%7=5
 · exact ⟨3,by omega,by omega⟩
 · exact ⟨4,by omega,by omega⟩
theorem first_B : ∀ k,legalB 700 k→ ∃ j,legalB (700-k) j ∧ (700-k-j=693∨700-k-j=695) := by
 intro k hk
 unfold legalB at *
 rcases hk.1 with rfl|rfl|rfl
 · exact ⟨4,by decide,by decide⟩
 · exact ⟨4,by decide,by decide⟩
 · exact ⟨3,by decide,by decide⟩
theorem starting_loss : loss 700 ∧ loss 7 ∧ loss 9 := by unfold loss;decide

-- A certificate means each possible opponent move can be answered, strictly decreasing the pile,
-- until the response takes the final counter. The existence of an opponent move excludes draws.

def ResponseWin (legal:ℕ→ℕ→Prop) : ℕ→ℕ→Prop
 | 0,n=>n=0
 | f+1,n=>n=0∨((∃ k,legal n k) ∧ ∀ k,legal n k→∃ j,legal (n-k) j∧n-k-j<n∧ResponseWin legal f (n-k-j))
theorem gameA_winning (f n:ℕ) (h:n%5=0) (hb:n≤f) : ResponseWin legalA f n := by
 induction f generalizing n with
 | zero=>simp [ResponseWin];omega
 | succ f ih=>
  unfold ResponseWin
  by_cases hn:n=0
  · exact Or.inl hn
  · right
    refine ⟨⟨2,by unfold legalA;omega⟩,?_⟩
    intro k hk
    obtain ⟨hj,hm,hl⟩:=gameA_response n k (by omega) h hk
    exact ⟨5-k,hj,hl,ih _ hm (by omega)⟩
theorem gameB_winning (f n:ℕ) (h:loss n) (hb:n≤f) : ResponseWin legalB f n := by
 induction f generalizing n with
 | zero=>simp [ResponseWin];omega
 | succ f ih=>
  unfold ResponseWin
  by_cases hn:n=0
  · exact Or.inl hn
  · right
    refine ⟨⟨1,by unfold legalB;omega⟩,?_⟩
    intro k hk
    obtain ⟨j,hj,hm⟩:=move_to_loss (n-k) (move_from_loss n k h hk)
    have hl:n-k-j<n := by unfold legalB at hk;omega
    exact ⟨j,hj,hl,ih _ hm (by omega)⟩
theorem principal : ResponseWin legalA 100 100 ∧ ResponseWin legalB 700 700 := ⟨gameA_winning 100 100 (by decide) (by decide),gameB_winning 700 700 starting_loss.1 (by decide)⟩
#print axioms gameA_response
#print axioms first_A
#print axioms move_from_loss
#print axioms move_to_loss
#print axioms first_B
#print axioms starting_loss
#print axioms gameA_winning
#print axioms gameB_winning
#print axioms principal
end LeanMathProofs.Range1951_2000.N1973
