import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
/-! CEMC Galois2014 Q3(d). Select cards numbered 1..75 in pairs a<b.
Each pair summing to S corresponds bijectively to a in
[max(1,S-75),min(75,(S-1)/2)], b=S-a. -/
namespace LeanMathProofs.Range0901_0950.N0944
def firsts (S : ℕ) := (List.range 76).filter fun a => 1≤a && a<S-a && S-a≤75 && a≤S
theorem firsts_exact (S a : ℕ) :
    a∈firsts S ↔ ∃ b : ℕ, 1≤a ∧ a<b ∧ b≤75 ∧ a+b=S := by
  simp only [firsts,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h1,⟨⟨⟨h2,h3⟩,h4⟩,h5⟩⟩
    exact ⟨S-a,by omega,by omega,by omega,by omega⟩
  · rintro ⟨b,h1,h2,h3,h4⟩
    omega
theorem firsts_unique (S : ℕ) : (firsts S).Nodup :=
  List.Nodup.filter _ List.nodup_range

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem finite_check :
    ((List.range 151).filter fun S => (firsts S).length==33)=[67,68,84,85] := by decide

theorem answer (S : ℕ) : (firsts S).length=33 ↔ S=67 ∨ S=68 ∨ S=84 ∨ S=85 := by
  by_cases h : S<151
  · have he : S∈((List.range 151).filter fun S => (firsts S).length==33) ↔
        (firsts S).length=33 := by simp [h]
    rw [finite_check] at he
    simpa [or_assoc] using he.symm
  · have hempty : firsts S=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨b,h1,h2,h3,h4⟩ := (firsts_exact S a).mp ha
      omega
    simp [hempty]
    omega
#print axioms firsts_exact
#print axioms firsts_unique
#print axioms finite_check
#print axioms answer
end LeanMathProofs.Range0901_0950.N0944
