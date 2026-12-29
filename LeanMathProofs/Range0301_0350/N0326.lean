import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0326
theorem solution (n : ℤ) :
    (∃ k : ℤ, n^2+20*n+11=k^2) ↔ n=35∨n= -55 := by
  constructor
  · rintro ⟨k,h⟩
    let u := n+10-k
    let v := n+10+k
    have huv : u*v=89 := by dsimp [u,v]; nlinarith
    have hd : u∣(89:ℤ) := ⟨v,huv.symm⟩
    have hu0 : u≠0 := by intro hh; simp [hh] at huv
    have hv0 : v≠0 := by intro hh; simp [hh] at huv
    have hb : -89≤u ∧ u≤89 ∧ -89≤v ∧ v≤89 := by
      rcases lt_or_gt_of_ne hu0 with hu|hu <;> rcases lt_or_gt_of_ne hv0 with hv|hv
      · have h1 := mul_le_mul_of_nonneg_right (show 1≤ -u by omega) (show 0≤ -v by omega)
        have h2 := mul_le_mul_of_nonneg_right (show 1≤ -v by omega) (show 0≤ -u by omega)
        have h1' : -v≤89 := by nlinarith only [h1,huv]
        have h2' : -u≤89 := by nlinarith only [h2,huv]
        omega
      · have h1 := mul_nonpos_of_nonpos_of_nonneg (show u≤0 by omega) (show 0≤v by omega)
        omega
      · have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0≤u by omega) (show v≤0 by omega)
        omega
      · have h1 := mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤v by omega)
        have h2 := mul_le_mul_of_nonneg_right (show 1≤v by omega) (show 0≤u by omega)
        have h1' : v≤89 := by nlinarith only [h1,huv]
        have h2' : u≤89 := by nlinarith only [h2,huv]
        omega
    have hb1 : -89≤u := hb.1
    have hb2 : u≤89 := hb.2.1
    have hs : u+v=2*n+20 := by dsimp [u,v]; ring
    interval_cases u <;> norm_num at hd huv hs <;> omega
  · rintro (rfl|rfl) <;> exact ⟨44,by decide⟩
#print axioms solution
end LeanMathProofs.Range0301_0350.N0326
