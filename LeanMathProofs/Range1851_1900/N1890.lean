import Mathlib
/-! DML18 34–35 corrigendum to Queens graph results, Figure1(b). Exact independent dominating 15-class assignment on 9×9; closed-neighborhood coverage and independence checked by row. This is lower certificate only, no upper bound. -/
namespace LeanMathProofs.Range1851_1900.N1890
def board : Fin 9 → Fin 9 → Fin 15 :=
  ![![8,1,9,14,3,7,5,13,4],![13,10,7,11,2,1,14,6,3],![14,4,6,0,7,10,12,9,2],
    ![3,5,12,9,8,14,0,10,11],![1,6,2,3,0,5,4,7,8],![9,12,0,13,1,11,10,3,5],
    ![4,11,10,12,6,0,7,2,13],![5,7,13,8,4,9,6,12,14],![2,14,3,6,5,13,11,8,1]]
def cells : List (Fin 9 × Fin 9) := (List.finRange 9).flatMap fun r => (List.finRange 9).map fun c => (r,c)
def attack (a b : Fin 9 × Fin 9) : Bool :=
  a.1==b.1 || a.2==b.2 || (a.1.val+a.2.val==b.1.val+b.2.val) ||
  (a.1.val+b.2.val==b.1.val+a.2.val)
def color (a : Fin 9 × Fin 9) := board a.1 a.2
def coverage (r : Fin 9) : Bool :=
  (List.finRange 9).all fun c =>
    (List.finRange 15).all fun k => cells.any fun b => attack (r,c) b && color b==k
def independent (r : Fin 9) : Bool :=
  (List.finRange 9).all fun c => cells.all fun b =>
    if color (r,c)==color b && (r,c) != b then !attack (r,c) b else true
set_option maxHeartbeats 3000000 in
theorem cover_rows (r : Fin 9) : coverage r=true := by fin_cases r <;> decide
set_option maxHeartbeats 3000000 in
theorem indep_rows (r : Fin 9) : independent r=true := by fin_cases r <;> decide
theorem every_color (k : Fin 15) : ∃ b∈cells, color b=k := by
  have h:=cover_rows 0
  simp only [coverage,List.all_eq_true] at h
  have h1 := h 0 (by simp)
  have h2 := h1 k (by simp)
  obtain ⟨b,hb,hc⟩:=List.any_eq_true.mp h2
  simp at hc
  exact ⟨b,hb,hc.2⟩
#print axioms LeanMathProofs.Range1851_1900.N1890.cover_rows
#print axioms LeanMathProofs.Range1851_1900.N1890.indep_rows
#print axioms LeanMathProofs.Range1851_1900.N1890.every_color
end LeanMathProofs.Range1851_1900.N1890
