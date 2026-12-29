import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0572
/-- Zero-indexed definition: b 0 = b₁ in the problem. -/
def b : ℕ → ℕ
| 0 => 1
| n+1 => if b n ≤ n+2 then b n+(n+2) else b n-(n+2)
lemma step (n : ℕ) : b (n+1) = if b n ≤ n+2 then b n+(n+2) else b n-(n+2) := rfl
lemma firststeps (s : ℕ) (hs : b s = 1) :
    b (s+1)=s+3 ∧ b (s+2)=2*s+6 ∧ b (s+3)=s+2 := by
  have h1 : b (s+1)=s+3 := by rw [step,hs,if_pos (by omega)]; omega
  have h2 : b (s+2)=2*s+6 := by rw [step,h1,if_pos (by omega)]; omega
  have h3 : b (s+3)=s+2 := by rw [step,h2,if_neg (by omega)]; omega
  exact ⟨h1,h2,h3⟩
lemma repeated (s t : ℕ) (hs : b s = 1) (ht : t ≤ s+1) :
    b (s+3+2*t)=s+2-t := by
  induction t with
  | zero => simpa using (firststeps s hs).2.2
  | succ t ih =>
    have h0 := ih (by omega)
    have h1 : b (s+3+2*t+1)=2*s+7+t := by
      rw [step,h0,if_pos (by omega)]
      omega
    have h2 : b (s+3+2*t+1+1)=s+2-(t+1) := by
      rw [step,h1,if_neg (by omega)]
      omega
    rw [show s+3+2*(t+1)=s+3+2*t+1+1 by omega]
    exact h2
lemma oddstep (s t : ℕ) (hs : b s=1) (ht : t ≤ s+1) :
    b (s+3+2*t+1)=2*s+7+t := by
  rw [step,repeated s t hs ht,if_pos (by omega)]
  omega
lemma next (s : ℕ) (hs : b s=1) : b (3*s+5)=1 := by
  have h := repeated s (s+1) hs (by omega)
  rwa [show s+3+2*(s+1)=3*s+5 by omega, show s+2-(s+1)=1 by omega] at h
lemma no_between (s k : ℕ) (hs : b s=1) (hl : s<k) (hu : k<3*s+5) :
    b k ≠ 1 := by
  obtain ⟨h1,h2,_⟩ := firststeps s hs
  by_cases hh : k=s+1
  · rw [hh,h1]; omega
  by_cases hh' : k=s+2
  · rw [hh',h2]; omega
  let t := (k-(s+3))/2
  have ht : t < s+1 := by dsimp [t]; omega
  have hk : k=s+3+2*t ∨ k=s+3+2*t+1 := by dsimp [t]; omega
  rcases hk with hk|hk
  · rw [hk,repeated s t hs (by omega)]; omega
  · rw [hk,oddstep s t hs (by omega)]; omega
theorem solution (n : ℕ) (hn : 0<n) (hbound : n<2015) :
    b (n-1)=1 ↔ n=1 ∨ n=6 ∨ n=21 ∨ n=66 ∨ n=201 ∨ n=606 ∨ n=1821 := by
  have h0 : b 0=1 := rfl
  have h5 : b 5=1 := next 0 h0
  have h20 : b 20=1 := next 5 h5
  have h65 : b 65=1 := next 20 h20
  have h200 : b 200=1 := next 65 h65
  have h605 : b 605=1 := next 200 h200
  have h1820 : b 1820=1 := next 605 h605
  constructor
  · intro h
    by_contra! hc
    rcases (show (0<n-1 ∧ n-1<5) ∨ (5<n-1 ∧ n-1<20) ∨
      (20<n-1 ∧ n-1<65) ∨ (65<n-1 ∧ n-1<200) ∨
      (200<n-1 ∧ n-1<605) ∨ (605<n-1 ∧ n-1<1820) ∨
      (1820<n-1 ∧ n-1<5465) by omega) with hI|hI|hI|hI|hI|hI|hI
    · exact no_between 0 (n-1) h0 hI.1 hI.2 h
    · exact no_between 5 (n-1) h5 hI.1 hI.2 h
    · exact no_between 20 (n-1) h20 hI.1 hI.2 h
    · exact no_between 65 (n-1) h65 hI.1 hI.2 h
    · exact no_between 200 (n-1) h200 hI.1 hI.2 h
    · exact no_between 605 (n-1) h605 hI.1 hI.2 h
    · exact no_between 1820 (n-1) h1820 hI.1 hI.2 h
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact h0
    · exact h5
    · exact h20
    · exact h65
    · exact h200
    · exact h605
    · exact h1820
#print axioms solution
end LeanMathProofs.Range0551_0600.N0572
