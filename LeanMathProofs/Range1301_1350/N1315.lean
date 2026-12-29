import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Lattice
namespace LeanMathProofs.Range1301_1350.N1315
/-! UKMT Hamilton2022 question 6. Signed binary-step robot route; the kth move is ±2^(k−1).
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Hamilton_2022_Paper.pdf#page=3 -/
inductive Reach : ℕ → ℤ → Prop
| nil : Reach 0 0
| plus {n z} : Reach n z → Reach (n+1) (z+2^n)
| minus {n z} : Reach n z → Reach (n+1) (z-2^n)

theorem even_power (n : ℕ) (hn : 0<n) : (2:ℤ)^n%2=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [pow_succ]
  omega

theorem only_odd {n z} (h : Reach n z) (hn : 0<n) : z%2=1 := by
  induction h with
  | nil => omega
  | @plus k z h ih =>
    by_cases hk : k=0
    · subst k; cases h; norm_num
    · have he := even_power k (by omega)
      have hz := ih (by omega)
      omega
  | @minus k z h ih =>
    by_cases hk : k=0
    · subst k; cases h; norm_num
    · have he := even_power k (by omega)
      have hz := ih (by omega)
      omega

theorem all_odd_in_range (n : ℕ) (hn : 0<n) (z : ℤ)
    (ho : z%2=1) (hl : -(2:ℤ)^n<z) (hu : z<(2:ℤ)^n) : Reach n z := by
  induction n generalizing z with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      norm_num at hl hu
      have hz : z=1 ∨ z= -1 := by omega
      rcases hz with rfl|rfl
      · simpa using Reach.plus Reach.nil
      · simpa using Reach.minus Reach.nil
    · have he := even_power k (by omega)
      have hpow : 0<(2:ℤ)^k := by positivity
      rw [pow_succ] at hl hu
      by_cases hz : 0<z
      · have hr : Reach k (z-2^k) := ih (by omega) _ (by omega) (by omega) (by omega)
        have hh := Reach.plus hr
        convert hh using 1; ring
      · have hr : Reach k (z+2^k) := ih (by omega) _ (by omega) (by omega) (by omega)
        have hh := Reach.minus hr
        convert hh using 1; ring

theorem pow_bound (n : ℕ) : (n:ℤ)+1≤2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    omega

-- Routes exist at unbounded lengths precisely for odd targets; no finite set of
-- routes has unbounded length, and a fixed length has only finitely many ± choices.
theorem unbounded_lengths (z : ℤ) :
    (∀ K : ℕ, ∃ n : ℕ, K≤n ∧ Reach n z) ↔ z%2=1 := by
  constructor
  · intro h
    obtain ⟨n,hn,hr⟩ := h 1
    exact only_odd hr (by omega)
  · intro ho K
    let n := K+z.natAbs+1
    have hpow := pow_bound n
    have hnatabs : -(z.natAbs:ℤ)≤z ∧ z≤z.natAbs := by omega
    refine ⟨n,by dsimp [n]; omega,all_odd_in_range _ (by dsimp [n]; omega) _ ho ?_ ?_⟩
    all_goals have hlarge : (z.natAbs:ℤ)+1 ≤ n := by dsimp [n]; omega
    all_goals omega
theorem infinite_lengths (z : ℤ) : ({n : ℕ | Reach n z} : Set ℕ).Infinite ↔ z%2=1 := by
  constructor
  · intro hi
    apply (unbounded_lengths z).1
    intro K
    by_contra hh
    have hb : BddAbove ({n : ℕ | Reach n z} : Set ℕ) := by
      refine ⟨K,?_⟩
      intro n hn
      by_contra hn'
      exact hh ⟨n,by omega,hn⟩
    exact hi.not_bddAbove hb
  · intro ho
    apply Set.infinite_of_not_bddAbove
    rintro ⟨K,hK⟩
    obtain ⟨n,hn,hr⟩ := (unbounded_lengths z).2 ho (K+1)
    have hc := hK hr
    omega
#print axioms even_power
#print axioms pow_bound
#print axioms infinite_lengths
#print axioms only_odd
#print axioms all_odd_in_range
#print axioms unbounded_lengths
end LeanMathProofs.Range1301_1350.N1315
