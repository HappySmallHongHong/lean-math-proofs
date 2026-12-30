import Mathlib
/- BakerHubertGammaPairs — Desgraupes clusterCrit vignette §2 internal Gamma index, strict within/between dissimilarity comparisons
Actual four collinear points and two binary partitions, exact Cartesian within/between comparison counts, gamma1 vs-1/2 and sharp general sign range. Ties excluded, no empirical clustering claim.
https://cran.r-project.org/web/packages/clusterCrit/vignettes/clusterCrit.pdf -/
namespace LeanMathProofs.Range2001_2050.N2005
def x : Fin 4 → ℤ := ![0,1,4,5]
def nearPart : Fin 4 → Bool := ![false,false,true,true]
def crossPart : Fin 4 → Bool := ![false,true,false,true]
def pairs := (Finset.univ : Finset (Fin 4×Fin 4)).filter fun p=>p.1<p.2
def within (g:Fin 4→Bool) := pairs.filter fun p=>g p.1=g p.2
def between (g:Fin 4→Bool) := pairs.filter fun p=>g p.1≠g p.2
def dist (p:Fin 4×Fin 4) := |x p.1-x p.2|
def pos (g:Fin 4→Bool) := ((within g).product (between g)).filter fun p=>dist p.1<dist p.2
def neg (g:Fin 4→Bool) := ((within g).product (between g)).filter fun p=>dist p.2<dist p.1
def gamma (a b:ℕ) : ℚ := ((a:ℚ)-b)/(a+b)
theorem actual_pair_counts :
    (pos nearPart).card=8 ∧ (neg nearPart).card=0 ∧
    (pos crossPart).card=2 ∧ (neg crossPart).card=6 := by decide
theorem exact_partition_scores : gamma (pos nearPart).card (neg nearPart).card=1 ∧
    gamma (pos crossPart).card (neg crossPart).card= -1/2 := by
  rcases actual_pair_counts with ⟨a,b,c,d⟩
  rw [a,b,c,d];norm_num [gamma]
theorem sharp_sign_range (a b:ℕ) (h:0<a+b) : -1≤gamma a b ∧ gamma a b≤1 := by
  have h' : 0 < (a:ℚ)+b := by exact_mod_cast h
  unfold gamma
  constructor
  · apply (le_div_iff₀ h').2
    linarith [show 0≤(a:ℚ) by positivity]
  · apply (div_le_iff₀ h').2
    linarith [show 0≤(b:ℚ) by positivity]
#print axioms actual_pair_counts
#print axioms exact_partition_scores
#print axioms sharp_sign_range
end LeanMathProofs.Range2001_2050.N2005
