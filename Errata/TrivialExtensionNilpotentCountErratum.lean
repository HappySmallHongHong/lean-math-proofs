import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Source Călugăreanu, Rings with very few nilpotents, 2018 p147 §3 Example.
The source prints trivial extension T(ℤ,ℤ_(p^k)) with k=2 and p=2 or p=3
has two and three nilpotents respectively. In the printed pair multiplication
the nilpotents are exactly all (0,m), including zero, so number is p^k.
Prove count and corrected parameter k=1. No global classification claimed. -/
namespace TrivialExtensionNilpotentCountErratum
def mul {n : ℕ} (a b : ℤ×ZMod n) : ℤ×ZMod n :=
  (a.1*b.1,(a.1:ZMod n)*b.2+(b.1:ZMod n)*a.2)

def power {n : ℕ} (a : ℤ×ZMod n) : ℕ → ℤ×ZMod n
  | 0 => (1,0)
  | k+1 => mul (power a k) a

def Nil {n : ℕ} (a : ℤ×ZMod n) : Prop :=
  ∃ k : ℕ, power a k=(0,0)

theorem power_fst {n : ℕ} (a : ℤ×ZMod n) (k : ℕ) :
    (power a k).1=a.1^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [power,mul,ih,pow_succ]

theorem nil_iff {n : ℕ} (a : ℤ×ZMod n) : Nil a ↔ a.1=0 := by
  constructor
  · rintro ⟨k,hk⟩
    have h := congrArg Prod.fst hk
    rw [power_fst] at h
    exact IsNilpotent.eq_zero ⟨k,h⟩
  · intro h
    rcases a with ⟨r,m⟩
    dsimp at h
    subst r
    exact ⟨2,by simp [power,mul]⟩

noncomputable def nilEquiv (n : ℕ) : {a : ℤ×ZMod n // Nil a} ≃ ZMod n where
  toFun a := a.1.2
  invFun m := ⟨(0,m),(nil_iff (0,m)).2 rfl⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext ((nil_iff a.1).1 a.2).symm rfl
  right_inv _ := rfl

theorem count (n : ℕ) [NeZero n] : Nat.card {a : ℤ×ZMod n // Nil a}=n := by
  rw [Nat.card_congr (nilEquiv n),Nat.card_eq_fintype_card,ZMod.card]

theorem printed_examples_fail :
    Nat.card {a : ℤ×ZMod (2^2) // Nil a}≠2 ∧
    Nat.card {a : ℤ×ZMod (3^2) // Nil a}≠3 := by
  rw [count,count]
  decide

theorem corrected_examples :
    Nat.card {a : ℤ×ZMod 2 // Nil a}=2 ∧
    Nat.card {a : ℤ×ZMod 3 // Nil a}=3 := ⟨count 2,count 3⟩

#print axioms power_fst
#print axioms nil_iff
#print axioms count
#print axioms printed_examples_fail
#print axioms corrected_examples
end TrivialExtensionNilpotentCountErratum
