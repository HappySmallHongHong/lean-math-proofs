import Mathlib.Tactic
/-! COMC 2014 B2, official solutions https://cms.math.ca/wp-content/uploads/2024/06/comc2014-official-solutions-en.pdf#page=3 -/
namespace LeanMathProofs.Range0851_0900.N0869
theorem classification (n : ℤ) : (∃ m : ℤ, n^2+6*n+24=m^2) ↔
    n=4 ∨ n= -2 ∨ n= -4 ∨ n= -10 := by
  constructor
  · rintro ⟨m,hm⟩
    let x := n+3
    have h : (m-x)*(m+x)=15 := by dsimp [x]; nlinarith
    have hd : m-x ∣ (15:ℤ) := ⟨m+x,h.symm⟩
    have h' := Int.natAbs_dvd_natAbs.mpr hd
    have hb : (m-x).natAbs ≤ 15 := Nat.le_of_dvd (by decide) h'
    have hech : -15≤m-x ∧ m-x≤15 := by omega
    let d := m-x
    have hdl : -15 ≤ d := hech.1
    have hdu : d ≤ 15 := hech.2
    have he : d*(m+x)=15 := h
    have ed : d=m-x := rfl
    interval_cases d <;> omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨8,by norm_num⟩
    · exact ⟨4,by norm_num⟩
    · exact ⟨4,by norm_num⟩
    · exact ⟨8,by norm_num⟩
#print axioms classification
end LeanMathProofs.Range0851_0900.N0869
