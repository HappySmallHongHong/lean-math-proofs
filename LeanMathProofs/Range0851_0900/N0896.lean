import Mathlib.Data.Nat.Basic
/-! CEMC Fryer 2017 Q4(c). Each candy count loses its parity remainder;
then half of each even count is passed clockwise. The procedure stops
as soon as all three counts agree. -/
namespace LeanMathProofs.Range0851_0900.N0896
abbrev State := ℕ × ℕ × ℕ
def equal (s : State) : Prop := s.1=s.2.1 ∧ s.2.1=s.2.2
def round (s : State) : State :=
  (s.1/2+s.2.2/2,s.2.1/2+s.1/2,s.2.2/2+s.2.1/2)
def step (s : State) : State :=
  if s.1=s.2.1 ∧ s.2.1=s.2.2 then s else round s
def run (s : State) : ℕ → State
  | 0 => s
  | t+1 => step (run s t)

theorem rounds (n : ℕ) :
    run (2*n,2*n+3,2*n+3) 1=(2*n+1,2*n+1,2*n+2) ∧
    run (2*n,2*n+3,2*n+3) 2=(2*n+1,2*n,2*n+1) ∧
    run (2*n,2*n+3,2*n+3) 3=(2*n,2*n,2*n) := by
  have h1 : run (2*n,2*n+3,2*n+3) 1=(2*n+1,2*n+1,2*n+2) := by
    simp [run,step,round,Prod.ext_iff]
    omega
  have h2 : run (2*n,2*n+3,2*n+3) 2=(2*n+1,2*n,2*n+1) := by
    rw [run,h1]
    simp [step,round,Prod.ext_iff]
    omega
  have h3 : run (2*n,2*n+3,2*n+3) 3=(2*n,2*n,2*n) := by
    rw [run,h2]
    simp [step,round,Prod.ext_iff]
    omega
  exact ⟨h1,h2,h3⟩
theorem answer (n : ℕ) :
    (∀ t<3, ¬ equal (run (2*n,2*n+3,2*n+3) t)) ∧
    run (2*n,2*n+3,2*n+3) 3=(2*n,2*n,2*n) := by
  obtain ⟨h1,h2,h3⟩:=rounds n
  refine ⟨?_,h3⟩
  intro t ht
  have he : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases he with rfl|rfl|rfl
  · simp [run,equal]
  · simp [h1,equal]
  · simp [h2,equal]
#print axioms rounds
#print axioms answer
end LeanMathProofs.Range0851_0900.N0896
