import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-! Crux 52(4), MA343, originally Peter's Problem 2025 P5. -/
namespace LeanMathProofs.Range0151_0200.N0156

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_bound : ∀ a b c d : Fin 14,
    0<a.val → 0<b.val → 0<c.val → 0<d.val →
    a.val^b.val*c.val^d.val=2025 → 14≤a.val+b.val+c.val+d.val := by decide +kernel

theorem lower (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a^b*c^d=2025) : 14≤a+b+c+d := by
  by_contra hbad
  have h1 : a<14 := by omega
  have h2 : b<14 := by omega
  have h3 : c<14 := by omega
  have h4 : d<14 := by omega
  exact hbad (finite_bound ⟨a,h1⟩ ⟨b,h2⟩ ⟨c,h3⟩ ⟨d,h4⟩ ha hb hc hd h)

theorem attained : 3^4*5^2=2025 ∧ (3+4+5+2:ℕ)=14 := by decide

end LeanMathProofs.Range0151_0200.N0156
#print axioms LeanMathProofs.Range0151_0200.N0156.lower
#print axioms LeanMathProofs.Range0151_0200.N0156.attained
