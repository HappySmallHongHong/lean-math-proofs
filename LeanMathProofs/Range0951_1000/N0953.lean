import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P4.
The two allowed knight moves contribute (2,1) or (1,2). -/
namespace LeanMathProofs.Range0951_1000.N0953
inductive Move | north | east
deriving DecidableEq
def disp : List Move → ℕ × ℕ
  | [] => (0,0)
  | Move.north :: l => let (n,e) := disp l; (n+2,e+1)
  | Move.east :: l => let (n,e) := disp l; (n+1,e+2)
theorem conservation (l : List Move) : (disp l).1+(disp l).2=3*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [disp] at * <;> omega
theorem target (l : List Move) (h : disp l=(2009,2008)) : l.length=1339 := by
  have q:=conservation l
  rw [h] at q
  omega
theorem witness : ∃ l : List Move, disp l=(2009,2008) ∧ l.length=1339 := by
  refine ⟨List.replicate 670 Move.north ++ List.replicate 669 Move.east, ?_⟩
  decide +kernel
#print axioms conservation
#print axioms target
#print axioms witness
end LeanMathProofs.Range0951_1000.N0953
