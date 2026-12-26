import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
namespace Lean60.Batch04.Austrian2026RegionalP4
theorem austrian2026_regional_p4 :
    {s : ℕ | (∃ k n : ℕ, 0<k ∧ 0<n ∧ s=3^k+3^n) ∧ (∃ t : ℕ, s=t^2)}.Infinite ∧
    (∀ k n t : ℕ, 0<k → 0<n → 7^k+7^n≠t^2) := by
  constructor
  · let f : ℕ → ℕ := fun j => (2*3^(j+1))^2
    apply Set.infinite_of_injective_forall_mem (f := f)
    · intro a b h
      have hinj : Function.Injective (fun z : ℕ => 3^z) := (pow_right_strictMono₀ (by decide : 1<(3:ℕ))).injective
      have h1 : 2*3^(a+1)=2*3^(b+1) := by
        exact (Nat.pow_left_injective (show 2≠0 by decide)) h
      have h2 : 3^(a+1)=3^(b+1) := Nat.eq_of_mul_eq_mul_left (by decide) h1
      have h3 := hinj h2
      omega
    · intro j
      change (∃ k n : ℕ, 0<k ∧ 0<n ∧ f j=3^k+3^n) ∧ ∃ t : ℕ, f j=t^2
      refine ⟨⟨2*(j+1),2*(j+1)+1,by omega,by omega,?_⟩,⟨2*3^(j+1),rfl⟩⟩
      dsimp [f]
      rw [mul_comm 2 (j+1),pow_mul,pow_succ (3:ℕ)]
      ring
  · intro k n t _hk _hn h
    have h7 (j : ℕ) : 7^j%3=1 := by rw [Nat.pow_mod]; norm_num
    have he := congrArg (fun x : ℕ => x%3) h
    dsimp only at he
    rw [Nat.add_mod,h7,h7,Nat.pow_mod] at he
    have ht : t%3<3 := Nat.mod_lt _ (by decide)
    interval_cases t%3 <;> norm_num at he
#print axioms austrian2026_regional_p4
end Lean60.Batch04.Austrian2026RegionalP4
