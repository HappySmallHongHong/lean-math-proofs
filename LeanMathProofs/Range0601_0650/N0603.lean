import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Jaksetic, D. Pecaric, J. Pecaric, DOI10.7153/mia-2018-21-42,
   Thm8 Eq(21), p581, Zipf–Mandelbrot probability. -/
namespace LeanMathProofs.Range0601_0650.N0603
open Real Finset
open scoped BigOperators
noncomputable def zeta (N : ℕ) (s q : ℝ) := ∑ i : Fin N, (1/(((i.val+1:ℕ):ℝ)+q)^s)
noncomputable def pmf (N k : ℕ) (s q : ℝ) := (1/((k:ℝ)+q)^s)/zeta N s q
theorem solution (N k : ℕ) (hN : 0<N) (hk : 0<k) (_hkN : k≤N) (q r s : ℝ) (hq : 0≤q) (hr : 0<r) (hs : 0<s) :
    (N:ℝ)*pmf N k (s+r) q≤((N:ℝ)*pmf N k s q)*((N:ℝ)*pmf N k r q) := by
  let a (i : Fin N) := 1/(((i.val+1:ℕ):ℝ)+q)^s
  let b (i : Fin N) := 1/(((i.val+1:ℕ):ℝ)+q)^r
  have hbase (i : Fin N) : 0<((i.val+1:ℕ):ℝ)+q := by exact add_pos_of_pos_of_nonneg (by positivity) hq
  have hab (i j : Fin N) : 0≤(a i-a j)*(b i-b j) := by
    by_cases hij : i.val≤j.val
    · have hle : (((i.val+1:ℕ):ℝ)+q)≤(((j.val+1:ℕ):ℝ)+q) := add_le_add_right (by exact_mod_cast Nat.succ_le_succ hij) q
      have hsa := one_div_le_one_div_of_le (rpow_pos_of_pos (hbase i) _) (rpow_le_rpow (hbase i).le hle hs.le)
      have hsb := one_div_le_one_div_of_le (rpow_pos_of_pos (hbase i) _) (rpow_le_rpow (hbase i).le hle hr.le)
      exact mul_nonneg (sub_nonneg.mpr hsa) (sub_nonneg.mpr hsb)
    · have hle : (((j.val+1:ℕ):ℝ)+q)≤(((i.val+1:ℕ):ℝ)+q) := by
        have H : (j.val + 1 : ℕ) ≤ i.val + 1 := by omega
        exact add_le_add_right (by exact_mod_cast H) q
      have hsa := one_div_le_one_div_of_le (rpow_pos_of_pos (hbase j) _) (rpow_le_rpow (hbase j).le hle hs.le)
      have hsb := one_div_le_one_div_of_le (rpow_pos_of_pos (hbase j) _) (rpow_le_rpow (hbase j).le hle hr.le)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hsa) (sub_nonpos.mpr hsb)
  have H : 0≤∑ i : Fin N,∑ j : Fin N,(a i-a j)*(b i-b j) :=
    sum_nonneg (fun i _=>sum_nonneg (fun j _=>hab i j))
  have Heq : (∑ i : Fin N,∑ j : Fin N,(a i-a j)*(b i-b j))=
      2*((N:ℝ)*(∑ i,a i*b i)-(∑ i,a i)*(∑ i,b i)) := by
    simp_rw [sub_mul,mul_sub,sum_sub_distrib,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,←sum_mul]
    rw [←mul_sum]
    ring
  rw [Heq] at H
  have HE : (∑ i,a i*b i)=zeta N (s+r) q := by
    unfold zeta
    apply sum_congr rfl
    intro i _
    dsimp [a,b]
    rw [rpow_add (hbase i)]
    ring
  rw [HE] at H
  change 0≤2*((N:ℝ)*zeta N (s+r) q-zeta N s q*zeta N r q) at H
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hz (t : ℝ) : 0<zeta N t q := sum_pos (fun i _=>one_div_pos.mpr (rpow_pos_of_pos (hbase i) _)) univ_nonempty
  have hk0 : 0<(k:ℝ)+q := add_pos_of_pos_of_nonneg (by exact_mod_cast hk) hq
  unfold pmf
  rw [rpow_add hk0]
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hh : zeta N s q*zeta N r q≤(N:ℝ)*zeta N (s+r) q := by linarith
  have hden : 0<((k:ℝ)+q)^s*((k:ℝ)+q)^r*zeta N (s+r) q := mul_pos (mul_pos (rpow_pos_of_pos hk0 _) (rpow_pos_of_pos hk0 _)) (hz _)
  have hden2 : 0<(((k:ℝ)+q)^s*zeta N s q)*(((k:ℝ)+q)^r*zeta N r q) := mul_pos (mul_pos (rpow_pos_of_pos hk0 _) (hz _)) (mul_pos (rpow_pos_of_pos hk0 _) (hz _))
  have H1 : (N:ℝ)*(1/(((k:ℝ)+q)^s*((k:ℝ)+q)^r)/zeta N (s+r) q)=
      (N:ℝ)/(((k:ℝ)+q)^s*((k:ℝ)+q)^r*zeta N (s+r) q) := by ring
  have H2 : (N:ℝ)*(1/(((k:ℝ)+q)^s)/zeta N s q)*((N:ℝ)*(1/(((k:ℝ)+q)^r)/zeta N r q))=
      (N:ℝ)^2/((((k:ℝ)+q)^s*zeta N s q)*(((k:ℝ)+q)^r*zeta N r q)) := by ring
  rw [H1,H2]
  apply (div_le_div_iff₀ hden hden2).mpr
  have HH := mul_le_mul_of_nonneg_left hh (mul_nonneg hN0.le (mul_nonneg (rpow_nonneg hk0.le s) (rpow_nonneg hk0.le r)))
  convert HH using 1 <;> ring
#print axioms solution
end LeanMathProofs.Range0601_0650.N0603
