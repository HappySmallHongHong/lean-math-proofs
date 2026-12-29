import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! CEMC 2010 Fryer, Q4(d).
Six-digit palindromes encoded by their three leading digits. -/
namespace LeanMathProofs.Range1001_1050.N1005

def palindrome (a : Fin 9) (b c : Fin 10) : ℕ :=
  100001 * (a.val + 1) + 10010 * b.val + 1100 * c.val

theorem injective_encoding :
    Function.Injective (fun t : Fin 9 × Fin 10 × Fin 10 => palindrome t.1 t.2.1 t.2.2) := by
  intro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp only [palindrome] at h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  have hf := f.isLt
  have h₁ : a.val = d.val := by omega
  have h₂ : b.val = e.val := by omega
  have h₃ : c.val = f.val := by omega
  rw [Fin.ext h₁, Fin.ext h₂, Fin.ext h₃]

theorem palindrome_count :
    (Finset.univ.filter (fun t : Fin 9 × Fin 10 × Fin 10 =>
      91 ∣ palindrome t.1 t.2.1 t.2.2)).card = 90 := by
  decide

#print axioms injective_encoding
#print axioms palindrome_count
end LeanMathProofs.Range1001_1050.N1005
