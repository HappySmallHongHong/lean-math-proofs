import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, Guts Round Q27.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/problems.pdf#page=5
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/solutions.pdf#page=18
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1726

def residue : ℕ → ZMod 343
  | 0 => 2
  | n+1 => residue n ^ 7 - residue n + 1
theorem seq_cast (a : ℕ → ℤ) (h0 : a 0=2) (hr : ∀ n, a (n+1)=a n^7-a n+1) :
    ∀ n, (a n : ZMod 343)=residue n := by
  intro n
  induction n with
  | zero => simp [h0,residue]
  | succ n ih => rw [hr]; push_cast; rw [ih]; rfl
theorem residue_period : ∀ n, residue (n+15)=residue (n+1) := by
  intro n
  induction n with
  | zero =>
    -- Each small step reduced separately, not a 499-step kernel reduction.
    have h0 : residue 0=2 := rfl
    have h1 : residue 1=127 := by rw [residue,h0]; norm_num
    have h2 : residue 2=71 := by rw [residue,h1]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h3 : residue 3=78 := by rw [residue,h2]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h4 : residue 4=120 := by rw [residue,h3]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h5 : residue 5=29 := by rw [residue,h4]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h6 : residue 6=169 := by rw [residue,h5]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h7 : residue 7=323 := by rw [residue,h6]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h8 : residue 8=218 := by rw [residue,h7]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h9 : residue 9=274 := by rw [residue,h8]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h10 : residue 10=267 := by rw [residue,h9]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h11 : residue 11=225 := by rw [residue,h10]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h12 : residue 12=316 := by rw [residue,h11]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h13 : residue 13=176 := by rw [residue,h12]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h14 : residue 14=22 := by rw [residue,h13]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    have h15 : residue 15=127 := by rw [residue,h14]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
    exact h15.trans h1.symm
  | succ n ih =>
    change residue (n+1+15)=residue (n+1+1)
    rw [show n+1+15=(n+15)+1 by omega]
    change residue (n+15)^7-residue (n+15)+1=residue (n+1)^7-residue (n+1)+1
    rw [ih]
theorem residue_value : residue 499=274 := by
  have h : ∀ k, residue (9+14*k)=residue 9 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 9+14*(k+1)=(8+14*k)+15 by omega,residue_period]
      simpa [show 8+14*k+1=9+14*k by omega] using ih
  rw [show (499:ℕ)=9+14*35 by decide,h]
  have h0 : residue 0=2 := rfl
  have h1 : residue 1=127 := by rw [residue,h0]; norm_num
  have h2 : residue 2=71 := by rw [residue,h1]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  have h3 : residue 3=78 := by rw [residue,h2]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  have h4 : residue 4=120 := by rw [residue,h3]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  have h5 : residue 5=29 := by rw [residue,h4]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  have h6 : residue 6=169 := by rw [residue,h5]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  have h7 : residue 7=323 := by rw [residue,h6]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  have h8 : residue 8=218 := by rw [residue,h7]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  have h9 : residue 9=274 := by rw [residue,h8]; norm_num; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide)
  exact h9
#print axioms residue_period
theorem answer (a : ℕ → ℤ) (h0 : a 0=2) (hr : ∀ n, a (n+1)=a n^7-a n+1) :
    (a 499 : ZMod 343)=274 := by rw [seq_cast a h0 hr, residue_value]
#print axioms seq_cast
#print axioms residue_value
#print axioms answer

end LeanMathProofs.Range1701_1750.N1726
