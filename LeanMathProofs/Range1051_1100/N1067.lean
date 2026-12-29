import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! CEMC Galois 2009 Q4(d). c=0 in factorial radix digits a,b,c,d,e.
The image finset exactly lists distinct representable integers. -/
namespace LeanMathProofs.Range1051_1100.N1067

abbrev Digits := Fin 2 × Fin 3 × Fin 5 × Fin 6

def value (t : Digits) : ℕ :=
  t.1.val+2*t.2.1.val+24*t.2.2.1.val+120*t.2.2.2.val

def values : Finset ℕ := Finset.univ.image value

theorem value_injective : Function.Injective value := by
  intro ⟨a,b,d,e⟩ ⟨a',b',d',e'⟩ h
  simp only [value] at h
  have ha:=a.isLt
  have hb:=b.isLt
  have hd:=d.isLt
  have he:=e.isLt
  have ha':=a'.isLt
  have hb':=b'.isLt
  have hd':=d'.isLt
  have he':=e'.isLt
  have h1 : a.val=a'.val := by omega
  have h2 : b.val=b'.val := by omega
  have h3 : d.val=d'.val := by omega
  have h4 : e.val=e'.val := by omega
  rw [Fin.ext h1,Fin.ext h2,Fin.ext h3,Fin.ext h4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem sum_answer : ∑ n ∈ values, n = 63090 := by decide

#print axioms value_injective
#print axioms sum_answer
end LeanMathProofs.Range1051_1100.N1067
