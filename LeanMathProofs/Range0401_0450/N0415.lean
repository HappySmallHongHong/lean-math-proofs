import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0415

def sums : Finset ℕ :=
  ((Finset.Icc 1 9 ×ˢ Finset.Icc 0 9) ×ˢ Finset.Icc 1 9).image
    (fun p => 101*(p.1.1+p.2)+20*p.1.2)

theorem characterization (n : ℕ) :
    n ∈ sums ↔ ∃ a b c : ℕ, 1≤a ∧ a≤9 ∧ b≤9 ∧ 1≤c ∧ c≤9 ∧
      n = (100*a+10*b+c)+(100*c+10*b+a) := by
  simp only [sums,Finset.mem_image,Finset.mem_product,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,⟨⟨⟨ha,ha'⟩,⟨_,hb⟩⟩,⟨hc,hc'⟩⟩,he⟩
    exact ⟨a,b,c,ha,ha',hb,hc,hc',by dsimp at he; omega⟩
  · rintro ⟨a,b,c,ha,ha',hb,hc,hc',he⟩
    exact ⟨((a,b),c),⟨⟨⟨ha,ha'⟩,⟨Nat.zero_le _,hb⟩⟩,⟨hc,hc'⟩⟩,by dsimp; omega⟩

theorem count : sums.card = 170 := by decide +kernel

#print axioms characterization
#print axioms count
end LeanMathProofs.Range0401_0450.N0415
