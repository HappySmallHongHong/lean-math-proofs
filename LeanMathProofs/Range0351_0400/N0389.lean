import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0389
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem modCertificate :
    ∀ r : Fin 720, r.val%2=0 → r.val%3=0 →
      (r.val%5=0∨r.val%5=2∨r.val%5=3) →
      (r.val^2*(r.val^2+16))%720=0 := by decide
theorem solution :
    (∀ n : ℕ, 6<n → (n-1).Prime → (n+1).Prime → 720∣n^2*(n^2+16)) ∧
     ¬(∀ n : ℕ, 6<n → 720∣n^2*(n^2+16) → (n-1).Prime ∧ (n+1).Prime) := by
  constructor
  · intro n hn h1 h2
    have primeMod (p m : ℕ) (hp : m.Prime) (hpm : p<m) (h2p : 1<p) :
        m%p≠0 := by
      intro h
      have hd : p∣m := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
    have h12 := primeMod 2 (n-1) h1 (by omega) (by decide)
    have h13 := primeMod 3 (n-1) h1 (by omega) (by decide)
    have h23 := primeMod 3 (n+1) h2 (by omega) (by decide)
    have h15 := primeMod 5 (n-1) h1 (by omega) (by decide)
    have h25 := primeMod 5 (n+1) h2 (by omega) (by decide)
    have hn2 : n%2=0 := by omega
    have hn3 : n%3=0 := by
      have hcases : n%3=0∨n%3=1∨n%3=2 := by omega
      rcases hcases with h|h|h
      · exact h
      · exfalso; apply h13; omega
      · exfalso; apply h23; omega
    have hn5 : n%5=0∨n%5=2∨n%5=3 := by omega
    let R : Fin 720 := ⟨n%720,Nat.mod_lt _ (by decide)⟩
    have hR2 : R.val%2=n%2 := by dsimp [R]; omega
    have hR3 : R.val%3=n%3 := by dsimp [R]; omega
    have hR5 : R.val%5=n%5 := by dsimp [R]; omega
    have hR := modCertificate R (hR2.trans hn2) (hR3.trans hn3) (by rw [hR5]; exact hn5)
    have hmr : Nat.ModEq 720 n R.val := by simp [Nat.ModEq,R]
    have hm2 := hmr.pow 2
    have hmod := hm2.mul (hm2.add (Nat.ModEq.refl 16))
    apply Nat.dvd_of_mod_eq_zero
    change _ % 720 = _ % 720 at hmod
    rw [hmod]
    exact hR
  · intro h
    exact (by decide : ¬Nat.Prime 49) (h 48 (by decide) (by decide)).2
#print axioms solution
end LeanMathProofs.Range0351_0400.N0389
