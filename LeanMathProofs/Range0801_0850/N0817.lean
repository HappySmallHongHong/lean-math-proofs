import Mathlib.Tactic
/-! COMC 2018 C2 official CMS solutions p.11.
https://cms.math.ca/wp-content/uploads/2024/06/comc2018-official-solutions-en.pdf#page=11
Track A coins removed cumulatively and B coins held; every valid history removes exactly the amount specified by the transitions. A monotone removal total ensures no overdraft if ending at n. -/
namespace LeanMathProofs.Range0801_0850.N0817
inductive Run : ℕ → ℕ → ℕ → Prop
  | start : Run 0 0 0
  | move : Run t b a → Run (t+1) (b+1) (a+1)
  | remove : Run t b a → Run (t+1) b (a+b)

theorem bound {t b a : ℕ} (h : Run t b a) : b≤t ∧ a≤b*(t-b+1) := by
  induction h with
  | start => simp
  | @move t b a h ih =>
    obtain ⟨hb,ha⟩ := ih
    constructor
    · omega
    · have e : t+1-(b+1)=t-b := by omega
      rw [e]
      nlinarith [Nat.zero_le (t-b)]
  | @remove t b a h ih =>
    obtain ⟨hb,ha⟩ := ih
    constructor
    · omega
    · have e : t+1-b=t-b+1 := by omega
      rw [e]
      nlinarith
theorem quadratic {t b a : ℕ} (h : Run t b a) : 4*a≤(t+1)^2 := by
  obtain ⟨hb,ha⟩ := bound h
  have e : t-b+b=t := Nat.sub_add_cancel hb
  have ez : ((t-b:ℕ):ℤ)+(b:ℤ)=t := by exact_mod_cast e
  have haz : (a:ℤ) ≤ (b:ℤ)*(((t-b:ℕ):ℤ)+1) := by exact_mod_cast ha
  have hz : 4*(a:ℤ)≤((t:ℤ)+1)^2 := by
    nlinarith [sq_nonneg ((b:ℤ)-((t-b:ℕ):ℤ)-1), congrArg (fun x : ℤ => (x+1)^2) ez]
  exact_mod_cast hz
private theorem moves {t b a : ℕ} (h : Run t b a) (n : ℕ) : Run (t+n) (b+n) (a+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [Nat.add_succ] using Run.move ih
private theorem removes {t b a : ℕ} (h : Run t b a) (n : ℕ) : Run (t+n) b (a+b*n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [Nat.add_succ,Nat.mul_succ,Nat.add_assoc] using Run.remove ih
theorem part_a : ∃ b, Run 4 b 6 := by
  exact ⟨3,Run.remove (moves Run.start 3)⟩
theorem part_b : ¬∃ b, Run 10 b 31 := by
  rintro ⟨b,h⟩
  have := quadratic h
  norm_num at this
theorem part_c_lower (t b : ℕ) (h : Run t b 2018) : 89≤t := by
  have hq := quadratic h
  by_contra! hn
  have he : t+1≤89 := by omega
  nlinarith [Nat.mul_le_mul he he]
theorem part_c_attained : ∃ b, Run 89 b 2018 := by
  exact ⟨45,removes (moves (removes (moves Run.start 38) 1) 7) 43⟩
-- Capacity-aware version: the source game ends at the first empty A.
inductive LegalRun (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : LegalRun n 0 0 0
  | move : LegalRun n t b a → a<n → LegalRun n (t+1) (b+1) (a+1)
  | remove : LegalRun n t b a → a<n → a+b≤n → LegalRun n (t+1) b (a+b)

theorem forget {n t b a : ℕ} (h : LegalRun n t b a) : Run t b a := by
  induction h with
  | start => exact Run.start
  | move _ _ ih => exact Run.move ih
  | remove _ _ _ ih => exact Run.remove ih
private theorem legalMoves {N t b a : ℕ} (h : LegalRun N t b a) (k : ℕ)
    (hk : a+k≤N) : LegalRun N (t+k) (b+k) (a+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have ih' := ih (by omega)
    simpa only [Nat.add_succ] using LegalRun.move ih' (by omega)
private theorem legalRemoves {N t b a : ℕ} (h : LegalRun N t b a) (k : ℕ)
    (hb : 0<b) (hk : a+b*k≤N) : LegalRun N (t+k) b (a+b*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ] at hk
    have ih' := ih (by omega)
    simpa only [Nat.add_succ,Nat.mul_succ,Nat.add_assoc] using
      LegalRun.remove ih' (by omega) (by omega)
theorem legal_a : ∃ b, LegalRun 6 4 b 6 := by
  exact ⟨3,LegalRun.remove (legalMoves LegalRun.start 3 (by decide)) (by decide) (by decide)⟩
theorem legal_b : ¬∃ b, LegalRun 31 10 b 31 := by
  rintro ⟨b,h⟩
  exact part_b ⟨b,forget h⟩
theorem legal_c_lower (t b : ℕ) (h : LegalRun 2018 t b 2018) : 89≤t :=
  part_c_lower t b (forget h)
theorem legal_c_attained : ∃ b, LegalRun 2018 89 b 2018 := by
  exact ⟨45,legalRemoves (legalMoves (legalRemoves (legalMoves LegalRun.start 38
    (by decide)) 1 (by decide) (by decide)) 7 (by decide)) 43 (by decide) (by decide)⟩
#print axioms legal_a
#print axioms legal_b
#print axioms legal_c_lower
#print axioms legal_c_attained
#print axioms part_a
#print axioms part_b
#print axioms part_c_lower
#print axioms part_c_attained
end LeanMathProofs.Range0801_0850.N0817
