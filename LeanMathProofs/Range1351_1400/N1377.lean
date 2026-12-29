import Mathlib.Tactic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Induction
namespace LeanMathProofs.Range1351_1400.N1377
open scoped BigOperators
-- Bal, INTEGERS 26 (2026), A116, Proposition 4 finite exponent-vector bound.
theorem solution {ι : Type*} (s : Finset ι) (p w α : ι→ℕ)
    (hp : ∀ i∈s,p i≤2^(w i)) :
    (∏ i∈s,p i^α i) ≤ 2^(∑ i∈s,w i*α i) := by
  calc
    _ ≤ ∏ i∈s,(2^(w i))^(α i) := Finset.prod_le_prod' (fun i hi=>Nat.pow_le_pow_left (hp i hi) _)
    _ = ∏ i∈s,2^(w i*α i) := Finset.prod_congr rfl (fun i _=> by rw [pow_mul])
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
private theorem nth_bound (n : ℕ) : Nat.nth Nat.Prime n ≤ 2^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hn : 0<Nat.nth Nat.Prime n := by have := Nat.add_two_le_nth_prime n; omega
      obtain ⟨q,hq,hlt,hle⟩:=Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) hn.ne'
      have hc : Nat.nth Nat.Prime (n+1) ≤ q := by
        by_contra h
        push_neg at h
        exact (not_le_of_gt hlt) (Nat.le_nth_of_lt_nth_succ h hq)
      rw [pow_succ]
      omega
theorem greatest (H : ℕ→ℕ) (h1 : H 1=0)
    (hm : ∀ a b, 0<a → 0<b → H (a*b)=H a+H b)
    (hp : ∀ i, H (Nat.nth Nat.Prime i)=i+1) (n : ℕ) :
    IsGreatest {m:ℕ | 0<m ∧ H m=n} (2^n) := by
  have h2 : H 2=1 := by simpa using hp 0
  have hpow : ∀ k, H (2^k)=k := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ,hm _ _ (by positivity) (by decide),ih,h2]
  refine ⟨⟨by positivity,hpow n⟩,?_⟩
  have bound : ∀ m : ℕ, 0<m → m≤2^(H m) := by
    apply Nat.recOnMul (P:=fun m=>0<m → m≤2^(H m))
    · simp
    · intro _; simp [h1]
    · intro p hh _
      have eq := Nat.nth_count hh
      rw [←eq,hp]
      exact nth_bound _
    · intro a b ha hb hab
      have ha0 : 0<a := Nat.pos_of_ne_zero (by intro h; simp [h] at hab)
      have hb0 : 0<b := Nat.pos_of_ne_zero (by intro h; simp [h] at hab)
      rw [hm a b ha0 hb0,pow_add]
      exact Nat.mul_le_mul (ha ha0) (hb hb0)
  intro m hm'
  rcases hm' with ⟨hm0,hmn⟩
  simpa [hmn] using bound m hm0
#print axioms greatest
#print axioms solution
end LeanMathProofs.Range1351_1400.N1377
