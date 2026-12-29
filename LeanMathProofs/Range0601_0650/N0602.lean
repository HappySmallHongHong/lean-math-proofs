import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Jaksetic, D. Pecaric and J. Pecaric, DOI10.7153/mia-2018-21-42,
   Thm11 p582, and Remark1 extension to all real exponents p583. -/
namespace LeanMathProofs.Range0601_0650.N0602
open Finset Real
open scoped BigOperators
noncomputable def zeta (N : ℕ) (s q : ℝ) := ∑ i : Fin N, 1/(((i.val+1:ℕ):ℝ)+q)^s
theorem solution (N : ℕ) (hN : 0<N) (q : ℝ) (hq : 0≤q) :
    Antitone (fun s : ℝ=>zeta N (s-1) q/zeta N s q) := by
  intro s t hst
  let a (i : Fin N) : ℝ := ((i.val+1:ℕ):ℝ)+q
  let w (i : Fin N) := (a i)^(-t)
  let b (i : Fin N) := (a i)^(t-s)
  have hapos (i : Fin N) : 0<a i := add_pos_of_pos_of_nonneg (by positivity) hq
  have hw (i : Fin N) : 0≤w i := rpow_nonneg (hapos i).le _
  have hab (i j : Fin N) : 0≤(a i-a j)*(b i-b j) := by
    rcases le_total (a i) (a j) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (rpow_le_rpow (hapos i).le h (sub_nonneg.mpr hst)))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (rpow_le_rpow (hapos j).le h (sub_nonneg.mpr hst)))
  have H : 0≤∑ i : Fin N,∑ j : Fin N,w i*w j*((a i-a j)*(b i-b j)) :=
    sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (hw i) (hw j)) (hab i j)))
  have hE (i j : Fin N) :
    w i*w j*((a i-a j)*(b i-b j))=
      (w i*a i*b i)*w j-(w i*a i)*(w j*b j)-(w i*b i)*(w j*a j)+w i*(w j*a j*b j) := by ring
  simp_rw [hE,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul] at H
  have H' : (∑ i,w i*a i)*(∑ i,w i*b i)≤(∑ i,w i)*(∑ i,w i*a i*b i) := by
    nlinarith
  have he0 : (∑ i,w i)=zeta N t q := by
    unfold zeta
    apply sum_congr rfl; intro i _
    dsimp [w,a]; rw [rpow_neg (hapos i).le,one_div]
  have he1 : (∑ i,w i*a i)=zeta N (t-1) q := by
    unfold zeta
    apply sum_congr rfl; intro i _
    change (a i)^(-t)*a i=1/(a i)^(t-1)
    nth_rw 2 [←rpow_one (a i)]
    rw [←rpow_add (hapos i),show -t+1=-(t-1) by ring,rpow_neg (hapos i).le,one_div]
  have he2 : (∑ i,w i*b i)=zeta N s q := by
    unfold zeta
    apply sum_congr rfl; intro i _
    change (a i)^(-t)*(a i)^(t-s)=1/(a i)^s
    rw [←rpow_add (hapos i),show -t+(t-s)=-s by ring,rpow_neg (hapos i).le,one_div]
  have he3 : (∑ i,w i*a i*b i)=zeta N (s-1) q := by
    unfold zeta
    apply sum_congr rfl; intro i _
    change (a i)^(-t)*a i*(a i)^(t-s)=1/(a i)^(s-1)
    nth_rw 2 [←rpow_one (a i)]
    rw [←rpow_add (hapos i),←rpow_add (hapos i),show -t+1+(t-s)=-(s-1) by ring,rpow_neg (hapos i).le,one_div]
  rw [he0,he1,he2,he3] at H'
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hz (v : ℝ) : 0<zeta N v q := sum_pos (fun i _=>one_div_pos.mpr (rpow_pos_of_pos (hapos i) _)) univ_nonempty
  exact (div_le_div_iff₀ (hz t) (hz s)).mpr (by nlinarith)
#print axioms solution
end LeanMathProofs.Range0601_0650.N0602
