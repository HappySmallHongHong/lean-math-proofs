import Mathlib.Tactic
namespace Batch23.LouwsmaMartinoOddUnitFractions
-- Louwsma & Martino, Integers 25 (2025), A46, Proposition 1, p.3.
def units (xs : List ℤ) : ℚ := (xs.map (fun x => 1/(x:ℚ))).sum
private theorem parityRepresentation (xs : List ℤ)
    (h : ∀ x ∈ xs, x % 2 = 1) :
    ∃ a b : ℤ, a%2=(xs.length:ℤ)%2 ∧ b%2=1 ∧ units xs=(a:ℚ)/b := by
  induction xs with
  | nil => exact ⟨0,1, by decide, by decide, by norm_num [units]⟩
  | cons x xs ih =>
    have hx : x%2=1 := h x (by simp)
    have hh : ∀ y ∈ xs, y%2=1 := by intro y hy; exact h y (by simp [hy])
    obtain ⟨a,b,ha,hb,hu⟩ := ih hh
    refine ⟨b+a*x,x*b, ?_, ?_, ?_⟩
    · simp only [Int.add_emod b (a*x) 2, Int.mul_emod a x 2, ha, hb, hx]
      simp [List.length_cons]
      omega
    · simp [Int.mul_emod x b 2, hx, hb]
    · have hx' : x ≠ 0 := by omega
      have hb' : b ≠ 0 := by omega
      have hu' : units (x::xs) = 1/(x:ℚ)+units xs := by simp [units]
      rw [hu',hu]
      field_simp [show (x:ℚ) ≠ 0 by exact_mod_cast hx', show (b:ℚ) ≠ 0 by exact_mod_cast hb']
theorem solution (xs : List ℤ) (h : ∀ x ∈ xs, x%2=1)
    (hlen : xs.length % 2 = 0) (a b : ℤ) (hb : b ≠ 0)
    (he : units xs=(a:ℚ)/b) : a%2=0 := by
  obtain ⟨n,d,hn,hd,hu⟩ := parityRepresentation xs h
  have hdn : d ≠ 0 := by omega
  have eq := he.symm.trans hu
  have eq' := (div_eq_div_iff (show (b:ℚ)≠0 by exact_mod_cast hb) (show (d:ℚ)≠0 by exact_mod_cast hdn)).mp eq
  have heq : a*d = n*b := by exact_mod_cast eq'
  have hn' : n%2=0 := by
    have hh : (xs.length:ℤ)%2=0 := by exact_mod_cast hlen
    omega
  have hm := congrArg (fun x : ℤ => x%2) heq
  change (a*d)%2=(n*b)%2 at hm
  rw [Int.mul_emod a d 2, Int.mul_emod n b 2, hn', hd] at hm
  omega
#print axioms solution
end Batch23.LouwsmaMartinoOddUnitFractions
