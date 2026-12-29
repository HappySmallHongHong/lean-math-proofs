import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0328
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
private theorem bounded_divisors :
    ∀ u : Fin 820, (0<(u.val:ℤ) ∧ (u.val:ℤ)∣819) →
      u.val=1∨u.val=3∨u.val=7∨u.val=9∨u.val=13∨u.val=21∨u.val=39∨u.val=63∨u.val=91∨u.val=117∨u.val=273∨u.val=819 := by decide
theorem solution (n : ℤ) (_hn : 0<n) :
    (∃ a b : ℤ, 12*n-119=a^2 ∧ 75*n-539=b^2) ↔ n=12∨n=20 := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    let A := |a|
    let B := |b|
    have hA : A^2=12*n-119 := by dsimp [A]; rw [sq_abs]; linarith
    have hB : B^2=75*n-539 := by dsimp [B]; rw [sq_abs]; linarith
    have ha0 : 0≤A := abs_nonneg _
    have hb0 : 0≤B := abs_nonneg _
    let u := 2*B-5*A
    let v := 2*B+5*A
    have huv : u*v=819 := by dsimp [u,v]; nlinarith
    have hh : 0<v := by
      by_contra hn
      have hv0 : v=0 := by dsimp [v] at *; omega
      simp [hv0] at huv
    have hu : 0<u := by
      by_contra hn
      have hg := mul_nonpos_of_nonpos_of_nonneg (show u≤0 by omega) (show 0≤v by omega)
      omega
    have hle : u≤819 := by
      have hh' := mul_le_mul_of_nonneg_left (show 1≤v by omega) (show 0≤u by omega)
      nlinarith only [hh',huv]
    let U : Fin 820 := ⟨u.toNat,by omega⟩
    have hU : (U.val:ℤ)=u := by dsimp [U]; omega
    have hd := bounded_divisors U ⟨by omega,by rw [hU]; exact ⟨v,huv.symm⟩⟩
    have hs : u+v=4*B := by dsimp [u,v]; ring
    have hdiff : v-u=10*A := by dsimp [u,v]; ring
    rcases hd with h|h|h|h|h|h|h|h|h|h|h|h <;>
      (have h' := congrArg (fun x : ℕ => (x:ℤ)) h) <;>
      simp only at h' <;> rw [hU] at h' <;>
      rw [h'] at huv hs hdiff <;>
      norm_num at huv hs hdiff <;>
      try omega
    all_goals
      have aeq : A=5 ∨ A=11 ∨ A=27 := by omega
      rcases aeq with h|h|h <;> rw [h] at hA <;> norm_num at hA <;> omega
  · rintro (rfl|rfl)
    · exact ⟨5,19,by decide,by decide⟩
    · exact ⟨11,31,by decide,by decide⟩
#print axioms solution
end LeanMathProofs.Range0301_0350.N0328
