import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

namespace LeanMathProofs.Range1401_1450.N1445
set_option maxHeartbeats 800000
/-! UKMT Junior Mathematical Olympiad 2021 B1. 2×2 crossnumber: across top is a two-digit prime, other three across/down readings are two-digit perfect squares. No reading has leading zero.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021-question-paper-1.pdf#page=3 -/
def square2 (x : ℕ) : Prop := x=16 ∨ x=25 ∨ x=36 ∨ x=49 ∨ x=64 ∨ x=81
theorem square2_iff (x : ℕ) (hx : 10≤x) (hx' : x<100) :
    square2 x ↔ ∃ k : ℕ, k^2=x := by
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨4,by decide⟩
    · exact ⟨5,by decide⟩
    · exact ⟨6,by decide⟩
    · exact ⟨7,by decide⟩
    · exact ⟨8,by decide⟩
    · exact ⟨9,by decide⟩
  · rintro ⟨k,hk⟩
    have h1 : 4≤k := by by_contra! h; nlinarith
    have h2 : k≤9 := by by_contra! h; nlinarith
    interval_cases k <;> norm_num at hk <;> simp [square2,←hk]
def valid (a b c d : ℕ) : Prop :=
  0<a ∧ a<10 ∧ 0<b ∧ b<10 ∧ 0<c ∧ c<10 ∧ d<10 ∧
  Nat.Prime (10*a+b) ∧ square2 (10*c+d) ∧ square2 (10*a+c) ∧ square2 (10*b+d)
theorem classify (a b c d : ℕ) :
    valid a b c d ↔ a=8 ∧ b=3 ∧ c=1 ∧ d=6 := by
  constructor
  · rintro ⟨ha,ha',hb,hb',hc,hc',hd,hp,h1,h2,h3⟩
    unfold square2 at h1 h2 h3
    have hh : (a=8 ∧ b=1 ∧ c=1 ∧ d=6) ∨
        (a=8 ∧ b=3 ∧ c=1 ∧ d=6) ∨
        (a=6 ∧ b=4 ∧ c=4 ∧ d=9) ∨
        (a=1 ∧ b=6 ∧ c=6 ∧ d=4) ∨
        (a=3 ∧ b=6 ∧ c=6 ∧ d=4) := by
      rcases h1 with h1|h1|h1|h1|h1|h1 <;> rcases h2 with h2|h2|h2|h2|h2|h2 <;> omega
    rcases hh with h|h|h|h|h <;>
      rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num at hp ⊢
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [valid,square2]
theorem sanity : valid 8 3 1 6 ∧ ¬valid 8 1 1 6 := by norm_num [valid,square2]
#print axioms square2_iff
#print axioms classify
#print axioms sanity
end LeanMathProofs.Range1401_1450.N1445
