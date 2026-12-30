import Mathlib

/- OptimalStringAlignmentTriangle — van der Loo R Journal 2014 Eq4 OSA recurrence and triangle violation, supplemental RapidFuzz OSA_py actual CA/ABC
Actual restricted optimal string alignment prefix/head recurrence with unit costs and adjacent transposition; generic distinct-symbol relabelled triangle failure with literal strings.
https://journal.r-project.org/articles/RJ-2014-011/ -/
set_option autoImplicit false
namespace LeanMathProofs.Range1851_1900.N1878
-- Source Eq4, head recursion is the equivalent reversed-prefix formulation.
def osa : ℕ → List ℕ → List ℕ → ℕ
 | 0,a,b => a.length+b.length
 | _+1,[],b => b.length
 | _+1,a,[] => a.length
 | n+1,a::as,b::bs =>
   let ordinary:=min (1+osa n as (b::bs)) (min (1+osa n (a::as) bs) ((if a=b then 0 else 1)+osa n as bs))
   match as,bs with
   | c::cs,d::ds => if a=d ∧ c=b then min ordinary (1+osa n cs ds) else ordinary
   | _,_ => ordinary
def d (a b : List ℕ) := osa (a.length+b.length+1) a b
theorem actual_scores : d [2,0] [0,2]=1 ∧ d [0,2] [0,1,2]=1 ∧ d [2,0] [0,1,2]=3 := by decide
theorem triangle_failure : d [2,0] [0,1,2] > d [2,0] [0,2]+d [0,2] [0,1,2] := by decide
theorem relabelled_failure (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
 d [c,a] [a,c]=1 ∧ d [a,c] [a,b,c]=1 ∧ d [c,a] [a,b,c]=3 := by
 have hba := Ne.symm hab; have hca:=Ne.symm hac; have hcb:=Ne.symm hbc
 simp [d,osa,hab,hac,hbc,hba,hca,hcb]
#print axioms actual_scores
#print axioms triangle_failure
#print axioms relabelled_failure
end LeanMathProofs.Range1851_1900.N1878
