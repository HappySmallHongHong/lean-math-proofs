import Mathlib
/-! Selig–Zhu DML14 (2024), Thm2.1/Eq1–2 and Example2.1 pp80–81. Exact trapezium telescoping and actual source parking path/displacement witness. -/
namespace LeanMathProofs.Range1901_1950.N1922
def freqWord (n : ℕ) (p : List ℕ) : List ℤ := (List.range n).map (fun i => (p.count (i+1) : ℤ) - 1)
def rawArea : ℤ → List ℤ → ℤ
 | _, [] => 0
 | h, k::ks => (k+1)*(2*h+k) + rawArea (h+k) ks
def hsum : ℤ → List ℤ → ℤ
 | _, [] => 0
 | h,k::ks => h+hsum (h+k) ks
theorem telescope (h : ℤ) (ks : List ℤ) : rawArea h ks = (h+ks.sum)^2-h^2+2*hsum h ks+ks.sum := by
 induction ks generalizing h with
 | nil => simp [rawArea,hsum]
 | cons k ks ih => simp only [rawArea,hsum,List.sum_cons,ih]; ring
theorem closed (ks : List ℤ) (h : ks.sum=0) : rawArea 0 ks=2*hsum 0 ks := by rw [telescope,h]; ring
def p : List ℕ := [1,1,1,3,4,4,7,8,8,8,8,12]
def l : List ℤ := [2,-1,0,1,-1,-1,0,3,-1,-1,-1,0]
def decode (xs : List ℤ) : List ℕ := (xs.zipIdx).flatMap (fun (k,i) => List.replicate (k+1).toNat (i+1))
def displacement (xs : List ℕ) : List ℕ := (xs.zipIdx).map (fun (v,i)=>i+1-v)
theorem source_example : freqWord 12 p=l ∧ decode l=p ∧ rawArea 0 l=26 ∧ (displacement p).sum=13 ∧ (displacement p).foldl max 0=3 := by decide
def maxHeight : ℤ → List ℤ → ℤ
 | h,[]=>h
 | h,k::ks=>max h (maxHeight (h+k) ks)
theorem example_height : maxHeight 0 l=3 := by decide
#print axioms LeanMathProofs.Range1901_1950.N1922.telescope
#print axioms LeanMathProofs.Range1901_1950.N1922.closed
#print axioms LeanMathProofs.Range1901_1950.N1922.source_example
#print axioms LeanMathProofs.Range1901_1950.N1922.example_height
end LeanMathProofs.Range1901_1950.N1922
