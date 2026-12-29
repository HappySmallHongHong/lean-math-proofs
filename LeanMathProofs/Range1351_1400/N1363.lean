import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1363
-- JIS 28 (2025) Klaška, Fermat Numbers Modulo a Prime, Lemma 4.
def F (n : ℕ) : ℕ := 2^(2^n)+1
theorem solution (p i j : ℕ) (h : F i ≡ F j [MOD p]) (t : ℕ) :
    F (i+t) ≡ F (j+t) [MOD p] := by
  unfold F at h ⊢
  have h' : (2:ℕ)^(2^i) ≡ 2^(2^j) [MOD p] := by
    exact Nat.ModEq.add_right_cancel' 1 h
  rw [pow_add 2 i t,pow_add 2 j t,pow_mul,pow_mul]
  exact (h'.pow (2^t)).add (Nat.ModEq.refl 1)
theorem nonrepeat (p i j : ℕ) (hij : i≤j) (hj : ∀ t : ℕ, 0<t → ¬ F j ≡ F (j+t) [MOD p]) :
    ∀ t : ℕ, 0<t → ¬ F i ≡ F (i+t) [MOD p] := by
  intro t ht h
  have H := solution p i (i+t) h (j-i)
  rw [show i+(j-i)=j by omega,show i+t+(j-i)=j+t by omega] at H
  exact hj t ht H
#print axioms solution
#print axioms nonrepeat
end LeanMathProofs.Range1351_1400.N1363
