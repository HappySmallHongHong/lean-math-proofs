import Mathlib
/-! Aditya Gupta, INTEGERS26 (2026) A151, Lemma1 p4. Exact limited scope: Exact modular ordered-difference self-opposite equality when twice one residue equals modulus. Actual 13/21 modular ruler witnesses, folding 21→7 with and without collision, deleting one endpoint in collision case, resulting g=3 multiplicity bounded. No general arbitrary-size folding theorem or optimal ruler length. -/
namespace LeanMathProofs.Range1951_2000.N1985

def differences (m : ℕ) (l : List ℕ) : List ℕ :=
  l.flatMap fun a => (l.filter (fun b => b != a)).map fun b => (a+m-b)%m
def isRuler (g m : ℕ) (l : List ℕ) : Bool :=
  decide l.Nodup && (l.all (fun x => x < m)) &&
    ((List.range m).drop 1).all (fun d => (differences m l).count d ≤ g)
theorem opposite_equal (m a b:ℕ) (ha : a < m) (hb : b < m) (h : a ≠ b)
    (hd : 2*((a+m-b)%m)=m) : (b+m-a)%m=(a+m-b)%m := by
  by_cases hab : b ≤ a
  · have s : a+m-b=m+(a-b) := by omega
    have hlt : a-b < m := by omega
    have hlt2 : b+m-a < m := by omega
    have heq : (a+m-b)%m=a-b := by rw [s, Nat.add_mod]; simp [Nat.mod_eq_of_lt hlt]
    rw [heq] at hd ⊢
    rw [Nat.mod_eq_of_lt hlt2];omega
  · have hlt : a+m-b < m := by omega
    have hlt2 : b-a < m := by omega
    have s : b+m-a=m+(b-a) := by omega
    have heq : (b+m-a)%m=b-a := by rw [s, Nat.add_mod];simp [Nat.mod_eq_of_lt hlt2]
    rw [Nat.mod_eq_of_lt hlt] at hd ⊢
    rw [heq];omega
theorem folding_witness : isRuler 1 13 [0,1,3,9]=true ∧ isRuler 2 13 [0,1,3,9]=true := by decide
theorem folded_small : isRuler 1 21 [0,1,4,9]=true ∧
 ([0,1,4,9]:List ℕ).map (·%7)=[0,1,4,2] ∧ isRuler 3 7 [0,1,4,2]=true := by decide
theorem collision_deleted : isRuler 1 21 [0,1,4,14]=true ∧
 ([0,1,4,14]:List ℕ).map (·%7)=[0,1,4,0] ∧ isRuler 3 7 [0,1,4]=true := by decide

#print axioms LeanMathProofs.Range1951_2000.N1985.opposite_equal
#print axioms LeanMathProofs.Range1951_2000.N1985.folding_witness
#print axioms LeanMathProofs.Range1951_2000.N1985.folded_small
#print axioms LeanMathProofs.Range1951_2000.N1985.collision_deleted
end LeanMathProofs.Range1951_2000.N1985
