import Mathlib
namespace LeanMathProofs.Range1501_1550.N1504
open scoped BigOperators
variable {V : Type*} [Fintype V]
-- Finite distance model from Thm2.3. The given tree center distance
-- characterization and Wiener decomposition are the paper's prior results.
-- This proves the subsequent eccentric-distance inequalities, not random walks.
theorem bounds (d : V→V→ℝ) (c : V→ℝ) (rad diam W X HT : ℝ)
    (hn : 2≤Fintype.card V)
    (hrad : 0<rad) (hdiam : 0<diam)
    (hd0 : ∀ i j, 0≤d i j) (hd : ∀ i j,d i j≤diam)
    (hdiag : ∀ i,d i i=0)
    (hc : ∀ i,0≤c i)
    (hcenter : ∀ v, (∑ i,c i)≤∑ i,d i v)
    (hcenterStrict : ∃ v : V, (∑ i,c i)<∑ i,d i v)
    (hmass : ∑ i,∑ j,d i j=2*W)
    (hHT : HT=W+2*X) :
    ((Fintype.card V:ℝ)*(∑ i,(rad+c i)*(∑ j,d i j))) /
        (2*(Fintype.card V:ℝ)*rad+2*((Fintype.card V:ℝ)-1)*diam)+2*X < HT ∧
    HT ≤ (∑ i,(rad+c i)*(∑ j,d i j))/(2*rad)+2*X := by
  classical
  let N : ℝ := Fintype.card V
  let S : ℝ := ∑ i,(rad+c i)*(∑ j,d i j)
  have hN : 2≤N := by
    dsimp [N]
    exact_mod_cast hn
  have hn0 : 0≤N := by linarith
  have hnm : 0≤N-1 := by linarith
  have hcSum : N*(∑ i,c i)<2*W := by
    obtain ⟨v,hv⟩ := hcenterStrict
    have H := Finset.sum_lt_sum (s:=(Finset.univ : Finset V)) (fun i _=>hcenter i) ⟨v,Finset.mem_univ v,hv⟩
    rw [Finset.sum_const, nsmul_eq_mul] at H
    rw [Finset.sum_comm,hmass] at H
    exact H
  have hrow (i : V) : (∑ j,d i j) ≤ (N-1)*diam := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag,add_zero]
    calc
      _ ≤ ∑ _j ∈ (Finset.univ : Finset V).erase i,diam :=
        Finset.sum_le_sum fun j _=>hd i j
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
        have hv : 1≤Fintype.card V := by omega
        rw [Nat.cast_sub hv]
        norm_num [N]
  have hdecomp : S = 2*rad*W + ∑ i,c i*(∑ j,d i j) := by
    dsimp [S]
    simp_rw [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hmass]
    ring
  have hL : 2*rad*W≤S := by
    rw [hdecomp]
    have H : 0≤∑ i,c i*(∑ j,d i j) :=
      Finset.sum_nonneg fun i _=>mul_nonneg (hc i) (Finset.sum_nonneg fun j _=>hd0 i j)
    linarith
  have hU : S≤2*rad*W+(N-1)*diam*(∑ i,c i) := by
    rw [hdecomp]
    rw [Finset.mul_sum]
    exact add_le_add_left (Finset.sum_le_sum fun i _ =>
      by rw [mul_comm ((N-1)*diam)]; exact mul_le_mul_of_nonneg_left (hrow i) (hc i)) _
  have hden : 0<2*N*rad+2*(N-1)*diam := by positivity
  have huv := mul_le_mul_of_nonneg_left hU hn0
  have hcv := mul_lt_mul_of_pos_left hcSum (mul_pos (by linarith : 0<N-1) hdiam)
  change N*S/(2*N*rad+2*(N-1)*diam)+2*X<HT ∧ HT≤S/(2*rad)+2*X
  rw [hHT]
  constructor
  · have H : N*S<W*(2*N*rad+2*(N-1)*diam) := by nlinarith
    exact add_lt_add_right ((div_lt_iff₀ hden).mpr H) _
  · exact add_le_add_right ((le_div_iff₀ (by positivity : 0<2*rad)).mpr (by nlinarith)) _
#print axioms bounds
end LeanMathProofs.Range1501_1550.N1504
