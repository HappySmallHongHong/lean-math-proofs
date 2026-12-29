import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0151_0200.N0194
theorem swiss2017_z2 (r : ℕ) :
    (∃ a b : ℕ, 0<a ∧ 0<b ∧ 3*a^2+b=(3*a*b+a)*r) ↔ r=1 := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have hd : a∣b := by
      have hdiv : a∣3*a^2+b := ⟨(3*b+1)*r,by nlinarith⟩
      exact (Nat.dvd_add_iff_right (show a∣3*a^2 from ⟨3*a,by ring⟩)).mpr hdiv
    obtain ⟨k,hk⟩ := hd
    have hkpos : 0<k := by
      by_contra! hh
      simp [show k=0 by omega] at hk
      omega
    have hh : a*(3*a+k)=a*((3*a*k+1)*r) := by rw [hk] at he; nlinarith
    have hrel := Nat.eq_of_mul_eq_mul_left ha hh
    have hbound : 3*a+k≤3*a*k+1 := by
      have hm := Nat.mul_le_mul_right (k-1) (show 1≤3*a by omega)
      have hk1 : k-1+1=k := by omega
      have hprod := congrArg (fun t : ℕ => 3*a*t) hk1
      dsimp only at hprod
      nlinarith
    have hr : 0<r := by by_contra! hh; simp [show r=0 by omega] at hrel; omega
    by_contra! hn
    have hr2 : 2≤r := by omega
    have hm := Nat.mul_le_mul_left (3*a*k+1) hr2
    omega
  · intro h
    subst r
    exact ⟨1,1,by decide,by decide,by decide⟩
#print axioms swiss2017_z2
end LeanMathProofs.Range0151_0200.N0194
