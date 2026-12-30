import Mathlib
/-! Bu, DML14 (2024) 1–6, p1 after Definition1.1. Independent finite certificate for the printed length-four example values; first-return formula unchanged. U=1,D=-1,F=0, area sum of pre-step heights (equal trapezoid total for a closed walk). -/
namespace LeanMathProofs.Corrections.C0069
def area : ℤ → List ℤ → ℤ
 | _,[] => 0
 | h,k::ks => h+area (h+k) ks
def words : List (List ℤ) := [[1,-1,1,-1],[1,0,0,-1],[1,0,-1,0],[0,1,-1,0],[0,0,0,0]]
def doubleTrap : ℤ → List ℤ → ℤ
 | _,[] => 0
 | h,k::ks => 2*h+k+doubleTrap (h+k) ks
theorem exact_trapezoid (h : ℤ) (ks : List ℤ) : doubleTrap h ks=2*area h ks+ks.sum := by
 induction ks generalizing h with
 | nil => simp [doubleTrap,area]
 | cons k ks ih => simp only [doubleTrap,area,ih,List.sum_cons];ring
theorem closed_words : words.all (fun w=>w.sum==0)=true := by decide
theorem actual_table : words.map (area 0)=[2,3,2,1,0] := by decide
theorem printed_mismatch : words.map (area 0)≠[2,4,3,1,0] := by decide
theorem trapezoid_table : words.map (doubleTrap 0)=[4,6,4,2,0] := by decide
#print axioms LeanMathProofs.Corrections.C0069.exact_trapezoid
#print axioms LeanMathProofs.Corrections.C0069.closed_words
#print axioms LeanMathProofs.Corrections.C0069.actual_table
#print axioms LeanMathProofs.Corrections.C0069.printed_mismatch
#print axioms LeanMathProofs.Corrections.C0069.trapezoid_table
end LeanMathProofs.Corrections.C0069
