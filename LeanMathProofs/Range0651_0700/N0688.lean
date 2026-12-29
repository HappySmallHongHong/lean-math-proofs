import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0688
def divisors : Finset ℕ := (Finset.Icc 1 18800).filter (fun d => d∣18800 ∧ 235∣d)
def small : Finset ℕ := (Finset.Icc 1 80).filter (fun d => d∣80)
theorem mem_divisors (d : ℕ) :
  d∈divisors ↔ 0<d ∧ d∣18800 ∧ 235∣d := by
  simp [divisors]
  intro h1 h2
  constructor
  · omega
  · intro hd
    exact ⟨by omega,Nat.le_of_dvd (by decide) h1⟩
lemma correspondence : divisors = small.image (fun q => 235*q) := by
  ext d
  simp only [divisors,small,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
  constructor
  · rintro ⟨⟨hd,hd'⟩,h1,⟨q,rfl⟩⟩
    obtain ⟨t,ht⟩ := h1
    have hh0 : 235*80=235*(q*t) := by rw [←Nat.mul_assoc]; exact ht
    have hh : 80=q*t := by omega
    exact ⟨q,⟨⟨by omega,by omega⟩,⟨t,hh⟩⟩,rfl⟩
  · rintro ⟨q,⟨⟨hq,hq'⟩,⟨t,ht⟩⟩,rfl⟩
    refine ⟨⟨by omega,by omega⟩,⟨t,?_⟩,⟨q,rfl⟩⟩
    calc
      18800 = 235*80 := by decide
      _ = (235*q)*t := by rw [ht]; ring
theorem solution : divisors.card=10 := by
  rw [correspondence,Finset.card_image_of_injective _ (by intro a b h; change 235*a=235*b at h; omega)]
  decide
#print axioms mem_divisors
#print axioms solution
end LeanMathProofs.Range0651_0700.N0688
