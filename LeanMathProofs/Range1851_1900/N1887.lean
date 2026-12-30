import Mathlib

/- CODASGatedRanking — pymcdm codas.py _psi and _method lines11–14,73–92; normalizations.py linear_normalization lines140–163; exact default tau=.02
Strictly positive normalized raw decision table, CODAS default threshold activation with negative-ideal Euclidean and taxicab distances; antisymmetric pair relation and actual final preference ranking reversal, not universal method ranking.
https://raw.githubusercontent.com/kotbaton/pymcdm/master/pymcdm/methods/codas.py -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1887
def psi (x : ℝ) : ℝ := if |x| ≥ 1/50 then 1 else 0
def rel (e t f u : ℝ) := (e-f)+psi (e-f)*(t-u)
theorem rel_antisymm (e t f u : ℝ) : rel e t f u = -rel f u e t := by
 unfold rel psi
 rw [← abs_sub_comm e f]
 split <;> ring
def score (E T : Fin 4→ℝ) (i : Fin 4) : ℝ := ∑ j, rel (E i) (T i) (E j) (T j)
def raw (i : Fin 4) (j : Fin 2) : ℝ :=
 if i.val=0 then 1/10 else if i.val=1 then (if j.val=0 then 19/25 else 1/10)
 else if i.val=2 then (if j.val=0 then 29/50 else 23/50) else 1
def shift (i : Fin 4) (j : Fin 2) := raw i j/2-1/20
def E (i : Fin 4) := Real.sqrt ((shift i 0)^2+(shift i 1)^2)
def T (i : Fin 4) := |shift i 0|+|shift i 1|
theorem actual_input : (∀ i j, 0 < raw i j ∧ raw i j ≤ 1) ∧ raw 3 0=1 ∧ raw 3 1=1 := by
 constructor
 · intro i j; fin_cases i <;> fin_cases j <;> norm_num [raw,Fin.val_ofNat',Fin.val_natCast]
 · exact ⟨rfl,rfl⟩
theorem actual_distances : E 0=0 ∧ E 1=33/100 ∧ E 2=3/10 ∧ E 3=Real.sqrt (81/200) ∧
 T 0=0 ∧ T 1=33/100 ∧ T 2=21/50 ∧ T 3=9/10 := by
 have h0 : E 0=0 := by norm_num [E,shift,raw,Fin.val_ofNat',Fin.val_natCast]
 have h1 : E 1=33/100 := by
   unfold E; rw [show (shift 1 0)^2+(shift 1 1)^2=(33/100:ℝ)^2 by norm_num [shift,raw,Fin.val_ofNat',Fin.val_natCast]]
   rw [Real.sqrt_sq_eq_abs]; norm_num
 have h2 : E 2=3/10 := by
   unfold E; rw [show (shift 2 0)^2+(shift 2 1)^2=(3/10:ℝ)^2 by norm_num [shift,raw,Fin.val_ofNat',Fin.val_natCast]]
   rw [Real.sqrt_sq_eq_abs]; norm_num
 have h3 : E 3=Real.sqrt (81/200) := by
   unfold E; congr 1; change (1/2-1/20:ℝ)^2+(1/2-1/20)^2=81/200; norm_num
 refine ⟨h0,h1,h2,h3,?_,?_,?_,?_⟩
 · change |(1/10:ℝ)/2-1/20|+|1/10/2-1/20|=0; norm_num
 · change |(19/25:ℝ)/2-1/20|+|1/10/2-1/20|=33/100; norm_num
 · change |(29/50:ℝ)/2-1/20|+|23/50/2-1/20|=21/50
   norm_num [abs_of_nonneg (by norm_num : 0 ≤ (6/25:ℝ)),abs_of_nonneg (by norm_num : 0 ≤ (9/50:ℝ))] 
 · change |(1:ℝ)/2-1/20|+|1/2-1/20|=9/10
   rw [abs_of_nonneg (by norm_num)]; norm_num
theorem ranking_reversal : E 1 > E 2 ∧ score E T 1-score E T 2= -6/25 := by
 obtain ⟨h0,h1,h2,h3,t0,t1,t2,t3⟩:=actual_distances
 have hs : 3/5 < Real.sqrt (81/200:ℝ) := by
   have hsq : (Real.sqrt (81/200:ℝ))^2=81/200 := Real.sq_sqrt (by norm_num)
   nlinarith [Real.sqrt_nonneg (81/200:ℝ)]
 constructor
 · rw [h1,h2]; norm_num
 · have hg1 : psi (33/100-Real.sqrt (81/200))=1 := by
     unfold psi; rw [abs_of_neg (by linarith)]; exact if_pos (by linarith)
   have hg2 : psi (3/10-Real.sqrt (81/200))=1 := by
     unfold psi; rw [abs_of_neg (by linarith)]; exact if_pos (by linarith)
   unfold score
   simp only [Fin.sum_univ_four,h0,h1,h2,h3,t0,t1,t2,t3,rel,hg1,hg2]
   norm_num [psi,abs_of_nonneg (by norm_num : 0 ≤ (33/100:ℝ)),abs_of_nonneg (by norm_num : 0 ≤ (3/10:ℝ)),abs_of_nonneg (by norm_num : 0 ≤ (3/100:ℝ))]
   ring
#print axioms rel_antisymm
#print axioms actual_input
#print axioms actual_distances
#print axioms ranking_reversal
end LeanMathProofs.Range1851_1900.N1887
