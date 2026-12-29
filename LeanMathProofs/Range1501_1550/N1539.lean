import Mathlib
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range1501_1550.N1539

/-- Exact ordered triple of digits describing a peak (palindromic) number. -/
def peak (a b c : ℕ) : ℕ := 10001*a+1010*b+100*c
abbrev validDigits (a b c : ℕ) : Prop := 0<a ∧ a<b ∧ b<c ∧ c<10

def intervalPeaks : List (ℕ×ℕ×ℕ) :=
  ((List.range 10).flatMap fun a => (List.range 10).flatMap fun b =>
    (List.range 10).map fun c => (a,b,c)).filter
    (fun (a,b,c) => decide (validDigits a b c ∧ 36245<peak a b c ∧ peak a b c<45932))

theorem peak_injective (a b c a' b' c' : ℕ)
    (h : validDigits a b c) (h' : validDigits a' b' c')
    (he : peak a b c=peak a' b' c') : a=a' ∧ b=b' ∧ c=c' := by
  unfold validDigits at h h'; unfold peak at he
  omega

theorem peak_member (a b c : ℕ) :
    (a,b,c) ∈ intervalPeaks ↔ validDigits a b c ∧ 36245<peak a b c ∧ peak a b c<45932 := by
  simp only [intervalPeaks,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    have h' := h.1
    unfold validDigits at h'
    exact ⟨a,by omega,b,by omega,c,by omega,rfl,rfl,rfl⟩

theorem interval_count : intervalPeaks.length=9 := by decide
#print axioms peak_injective
#print axioms interval_count

#print axioms peak_member

end LeanMathProofs.Range1501_1550.N1539
