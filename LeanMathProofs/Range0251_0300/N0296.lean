import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0251_0300.N0296
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem bound_search : ∀ f m c : Fin 14, 2≤f.val → f<m → m<c →
    Nat.choose f.val 2+Nat.choose m.val 2+Nat.choose c.val 2=80 →
    f.val=5∧m.val=6∧c.val=11 := by decide +kernel
theorem solution (f m c : ℕ) (hf:2≤f) (hm:f<m) (hc:m<c)
    (h : f.choose 2+m.choose 2+c.choose 2=80) :
    f=5∧m=6∧c=11 := by
  have hcb : c<14 := by
    by_contra hn
    have hc' : 14≤c := by omega
    have hmono := Nat.choose_le_choose 2 hc'
    have he : Nat.choose 14 2=91 := by decide
    rw [he] at hmono
    omega
  exact bound_search ⟨f,by omega⟩ ⟨m,by omega⟩ ⟨c,hcb⟩ hf hm hc h
theorem attended (f m c : ℕ) (hf:2≤f) (hm:f<m) (hc:m<c)
    (h : f.choose 2+m.choose 2+c.choose 2=80) : f+m+c=22 := by
  obtain ⟨rfl,rfl,rfl⟩ := solution f m c hf hm hc h
  decide
theorem attained : Nat.choose 5 2+Nat.choose 6 2+Nat.choose 11 2=80 := by decide
end LeanMathProofs.Range0251_0300.N0296
#print axioms LeanMathProofs.Range0251_0300.N0296.solution
#print axioms LeanMathProofs.Range0251_0300.N0296.attended
#print axioms LeanMathProofs.Range0251_0300.N0296.attained
