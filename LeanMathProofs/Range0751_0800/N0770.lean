import Mathlib.Data.List.Nodup
/-! CEMC 2023 Fryer Q3(c). A,B,C each independently nonzero decimal digits;
the actual product is (1000A+100C+10A+2)(100B+10A+C). -/
namespace LeanMathProofs.Range0751_0800.N0770
def digits : List ℕ := (List.range 9).map (·+1)
def triples : List (ℕ × ℕ × ℕ) := digits.product (digits.product digits)
def prod (a b c : ℕ) : ℕ := (1010*a+100*c+2)*(100*b+10*a+c)
def selected := triples.filter fun t => decide (15 ∣ prod t.1 t.2.1 t.2.2 ∧ ¬ 12 ∣ prod t.1 t.2.1 t.2.2)

theorem digits_exact (d : ℕ) : d∈digits ↔ 1≤d ∧ d≤9 := by
  simp [digits]
  constructor
  · rintro ⟨x,hx,rfl⟩
    omega
  · intro h
    exact ⟨d-1,by omega,by omega⟩
theorem triples_exact (a b c : ℕ) : (a,b,c)∈triples ↔
    (1≤a ∧ a≤9) ∧ (1≤b ∧ b≤9) ∧ (1≤c ∧ c≤9) := by
  simp [triples,digits_exact]
theorem unique_triples : triples.Nodup := by
  unfold triples
  have hd : digits.Nodup := by decide
  exact hd.product (hd.product hd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem answer : selected.length=18 := by decide
#print axioms digits_exact
#print axioms triples_exact
#print axioms unique_triples
#print axioms answer
end LeanMathProofs.Range0751_0800.N0770
