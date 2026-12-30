import Mathlib
/-! INTEGERS 26A A17 Prop1 and Prop3 p4–6. Exact finite source classification of A+2A (Prop3(a) corrected, three values 15 not 16) after deleting one point from [0,4] or two interior points from [0,6]. -/
namespace LeanMathProofs.Range1801_1850.N1850
def deleted (n : ℕ) (xs : Finset ℕ) : Finset ℕ := (Finset.range (n+1)) \ xs
def sumDilate (A : Finset ℕ) : Finset ℕ := (A ×ˢ A).image (fun z => z.1+2*z.2)
theorem single (x : Fin 5) :
    (sumDilate (deleted 4 {x.val})).card =
      (if x.val=1 ∨ x.val=3 then 11 else if x.val=2 then 13 else 10) := by
  fin_cases x <;> decide
theorem two (x y : Fin 6) (hx : x.val>0) (hxy : x.val<y.val) :
    (sumDilate (deleted 6 {x.val,y.val})).card =
      if ({x.val,y.val} : Finset ℕ) ∈ ({ {1,2},{4,5}} : Finset (Finset ℕ)) then 16
      else if ({x.val,y.val} : Finset ℕ) ∈ ({ {1,3},{3,5},{1,5}} : Finset (Finset ℕ)) then 15
      else if ({x.val,y.val} : Finset ℕ) = {2,4} then 17
      else if ({x.val,y.val} : Finset ℕ) ∈ ({ {1,4},{2,5}} : Finset (Finset ℕ)) then 18 else 19 := by
  fin_cases x <;> fin_cases y <;> simp_all <;> decide
theorem explicit_support :
    sumDilate (deleted 4 {1}) = (Finset.range 13) \ {1,5} := by decide
#print axioms LeanMathProofs.Range1801_1850.N1850.single
#print axioms LeanMathProofs.Range1801_1850.N1850.two
#print axioms LeanMathProofs.Range1801_1850.N1850.explicit_support
end LeanMathProofs.Range1801_1850.N1850
