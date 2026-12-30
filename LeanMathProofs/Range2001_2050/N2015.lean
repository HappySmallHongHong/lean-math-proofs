import Mathlib
/- StuartKendallTauCNormalization — SciPy kendalltau Notes tie counts and tau-b / tau-c normalization
Actual two four-observation ordinal tables with category sizes2×3 and2×2, exact concordance/discordance/tie counts; tau-c ranking1 versus3/4 reversed in squared nonnegative tau-b4/5 versus1. No significance.
https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.kendalltau.html -/
namespace LeanMathProofs.Range2001_2050.N2015
def pairs := (Finset.univ : Finset (Fin 4×Fin 4)).filter fun p=>p.1<p.2
def concord (x y:Fin 4→ℤ) := (pairs.filter fun p=>(x p.1-x p.2)*(y p.1-y p.2)>0).card
def discord (x y:Fin 4→ℤ) := (pairs.filter fun p=>(x p.1-x p.2)*(y p.1-y p.2)<0).card
def tieOne (x y:Fin 4→ℤ) := (pairs.filter fun p=>x p.1=x p.2 ∧ y p.1≠y p.2).card
def aX : Fin 4→ℤ := ![0,0,1,1]
def aY : Fin 4→ℤ := ![0,1,2,2]
def bX : Fin 4→ℤ := ![0,1,1,1]
def bY : Fin 4→ℤ := ![0,1,1,1]
def tauC (p q:ℕ) : ℚ := 2*((p:ℚ)-q)/(4^2*(1-1/2))
def tauBSq (p q t u:ℕ) : ℚ := ((p:ℚ)-q)^2/(((p:ℚ)+q+t)*((p:ℚ)+q+u))
theorem exact_counts :
    concord aX aY=4 ∧ discord aX aY=0 ∧ tieOne aX aY=1 ∧ tieOne aY aX=0 ∧
    concord bX bY=3 ∧ discord bX bY=0 ∧ tieOne bX bY=0 ∧ tieOne bY bX=0 := by decide
theorem category_sizes :
    (Finset.univ.image aX).card=2 ∧ (Finset.univ.image aY).card=3 ∧
    (Finset.univ.image bX).card=2 ∧ (Finset.univ.image bY).card=2 := by decide
theorem tau_normalizations_rank_reversal :
    tauC (concord aX aY) (discord aX aY)=1 ∧ tauC (concord bX bY) (discord bX bY)=3/4 ∧
    tauBSq (concord aX aY) (discord aX aY) (tieOne aX aY) (tieOne aY aX)=4/5 ∧
    tauBSq (concord bX bY) (discord bX bY) (tieOne bX bY) (tieOne bY bX)=1 := by
  rcases exact_counts with ⟨a,b,c,d,e,f,g,h⟩
  rw [a,b,c,d,e,f,g,h];norm_num [tauC,tauBSq]
#print axioms exact_counts
#print axioms category_sizes
#print axioms tau_normalizations_rank_reversal
end LeanMathProofs.Range2001_2050.N2015
