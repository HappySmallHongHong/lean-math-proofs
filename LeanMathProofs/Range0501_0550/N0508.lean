import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0508
-- Source requests one example, and we give a complete classification.
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem check :
    ∀ r : Fin 1000, 317≤r.val →
      ((r.val^2)%1000=(r.val^2)/1000+1 ↔
        r.val^2=183184∨r.val^2=328329∨r.val^2=528529∨r.val^2=715716) := by decide
theorem solution (n : ℕ) (hn : 100000≤n) (hn' : n<1000000) :
    ((∃ r : ℕ, n=r^2)∧n%1000=n/1000+1) ↔
    n=183184∨n=328329∨n=528529∨n=715716 := by
  constructor
  · rintro ⟨⟨r,rfl⟩,h⟩
    have hr1 : 317≤r := by
      by_contra hh
      have he := Nat.pow_le_pow_left (show r≤316 by omega) 2
      norm_num at he
      omega
    have hr2 : r<1000 := by
      by_contra hh
      have he := Nat.pow_le_pow_left (show 1000≤r by omega) 2
      norm_num at he
      omega
    exact (check ⟨r,hr2⟩ hr1).mp h
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨⟨428,by decide⟩,by decide⟩
    · exact ⟨⟨573,by decide⟩,by decide⟩
    · exact ⟨⟨727,by decide⟩,by decide⟩
    · exact ⟨⟨846,by decide⟩,by decide⟩
#print axioms solution
end LeanMathProofs.Range0501_0550.N0508
