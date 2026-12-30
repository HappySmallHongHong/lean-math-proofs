import Mathlib
/-! Helmut Prodinger, INTEGERS26 (2026) A129, Theorem1 and open coefficients pp5–6. Exact limited scope: Actual nonnegative-height Motzkin transitions with two distinct horizontal variants at odd levels, represented by duplicate destinations in the path list. Open counts n0..4, independent dynamic recurrence counts n0..6, matching actual list bridge n0..4 and exact n4 terminal counts. No analytic generating function proof. -/
namespace LeanMathProofs.Range1951_2000.N1979

def step (h : ℕ) : List ℕ := [h+1,h] ++ (if h%2=1 then [h] else []) ++ (if h=0 then [] else [h-1])
def paths : ℕ → List ℕ
| 0 => [0]
| n+1 => (paths n).flatMap step
def openCount (n:ℕ) := (paths n).length
def endCount (n h:ℕ) := ((paths n).filter (·==h)).length
theorem open_coefficients : (List.range 5).map openCount=[1,2,6,19,62] := by decide
-- Dynamic counts avoid constructing exponentially many paths.
def countAt : ℕ → ℕ → ℕ
| 0,h => if h=0 then 1 else 0
| n+1,h => (if h=0 then 0 else countAt n (h-1))+(if h%2=1 then 2 else 1)*countAt n h+countAt n (h+1)
def totalFast (n:ℕ) := ((List.range (n+1)).map (countAt n)).sum
theorem dynamic_prefix : (List.range 7).map totalFast=[1,2,6,19,62,205,684] := by decide
theorem finite_bridge : (List.range 5).all (fun n=>totalFast n=openCount n)=true := by decide
theorem small_ends : (List.range 5).map (endCount 4)=[14,27,14,6,1] := by decide
theorem two_variants : step 1=[2,1,1,0] ∧ step 0=[1,0] := by decide

#print axioms LeanMathProofs.Range1951_2000.N1979.open_coefficients
#print axioms LeanMathProofs.Range1951_2000.N1979.dynamic_prefix
#print axioms LeanMathProofs.Range1951_2000.N1979.finite_bridge
#print axioms LeanMathProofs.Range1951_2000.N1979.small_ends
#print axioms LeanMathProofs.Range1951_2000.N1979.two_variants
end LeanMathProofs.Range1951_2000.N1979
