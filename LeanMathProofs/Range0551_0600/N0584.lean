import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0584

theorem value (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (_h1 : a*b+c*d=38) (h2 : a*c+b*d=34) (h3 : a*d+b*c=43) :
    a+b+c+d=18 := by
  have h : (a+b)*(c+d)=77 := by nlinarith
  have hA : 2≤a+b := by omega
  have hC : 2≤c+d := by omega
  have hA' : a+b≤77 := by nlinarith
  have hC' : c+d≤77 := by nlinarith
  have hD : a+b∣77 := ⟨c+d,h.symm⟩
  have H : ∀ k : Fin 78, 2≤k.val → k.val∣77 → k.val=7 ∨ k.val=11 ∨ k.val=77 := by decide +kernel
  have hh := H ⟨a+b,by omega⟩ hA hD
  rcases hh with h'|h'|h' <;> dsimp at h' <;> rw [h'] at h <;> omega

theorem attained : ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
    a*b+c*d=38 ∧ a*c+b*d=34 ∧ a*d+b*c=43 := by
  exact ⟨2,5,7,4,by decide⟩

#print axioms value
#print axioms attained
end LeanMathProofs.Range0551_0600.N0584
