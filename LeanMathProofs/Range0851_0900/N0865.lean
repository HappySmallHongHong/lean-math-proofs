import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Alcalde-Unzu–Vorsatz, The Measurement of Consensus: An Axiomatic
Analysis, FEDEA working paper 2008-28, §3 ANO/IIP/NEU/MON:
https://documentos.fedea.net/documento/dt-2008-28/texto
Two alternatives and fixed society size n≥2. Anonymity identifies all
profiles with the same count k of voters preferring the first option;
IIP is vacuous on a single pair. Neutrality reverses k↦n−k and the
source MON compares the rest of the society when one voter switches.
We prove strict ranking by majority strength over this entire domain.
-/
namespace LeanMathProofs.Range0851_0900.N0865
structure Measure (n : ℕ) where
  score : ℕ→ℝ
  range : ∀ k, k≤n → 0≤score k ∧ score k≤1
  neutral : ∀ k, k≤n → score (n-k)=score k
  tie : ∀ k, k<n → n=2*k+1 → score (k+1)=score k
  monotone : ∀ k, k<n → n≤2*k → score k<score (k+1)

def majority (n k : ℕ) := max k (n-k)

theorem majorityBound (n k : ℕ) (hk : k≤n) :
    majority n k≤n ∧ n≤2*majority n k := by
  unfold majority
  have h0 := le_max_left k (n-k)
  have h1 := le_max_right k (n-k)
  exact ⟨max_le hk (Nat.sub_le _ _),by omega⟩

theorem scoreMajority {n : ℕ} (M : Measure n) (k : ℕ) (hk : k≤n) :
    M.score (majority n k)=M.score k := by
  unfold majority
  rcases le_total k (n-k) with h|h
  · rw [max_eq_right h,M.neutral _ hk]
  · rw [max_eq_left h]

theorem upperStrict {n : ℕ} (M : Measure n) (a b : ℕ) (hab : a<b)
    (ha : n≤2*a) (hb : b≤n) : M.score a<M.score b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a=b
    · subst b; exact M.monotone a (by omega) ha
    · have h' := ih (by omega) (by omega)
      exact lt_trans h' (M.monotone b (by omega) (by omega))

theorem majorityRank {n : ℕ} (M : Measure n) (a b : ℕ) (ha : a≤n) (hb : b≤n)
    (h : majority n a<majority n b) : M.score a<M.score b := by
  rw [← scoreMajority M a ha,← scoreMajority M b hb]
  exact upperStrict M _ _ h (majorityBound n a ha).2 (majorityBound n b hb).1

theorem equalityIff {n : ℕ} (M : Measure n) (a b : ℕ) (ha : a≤n) (hb : b≤n) :
    M.score a=M.score b ↔ majority n a=majority n b := by
  constructor
  · intro h
    by_contra he
    rcases lt_or_gt_of_ne he with hf|hf
    · exact (ne_of_lt (majorityRank M a b ha hb hf)) h
    · exact (ne_of_gt (majorityRank M b a hb ha hf)) h
  · intro h
    rw [← scoreMajority M a ha,← scoreMajority M b hb,h]

noncomputable def value (n k : ℕ) : ℝ := (2*(majority n k:ℝ)-(n:ℝ))/(n:ℝ)

noncomputable def model (n : ℕ) (hn : 0<n) : Measure n where
  score := value n
  range := by
    intro k hk
    have h := majorityBound n k hk
    have h0 : (n:ℝ)≤2*(majority n k:ℝ) := by exact_mod_cast h.2
    have h1 : (majority n k:ℝ)≤n := by exact_mod_cast h.1
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    exact ⟨div_nonneg (by linarith) hn'.le,(div_le_iff₀ hn').mpr (by linarith)⟩
  neutral := by
    intro k hk
    unfold value majority
    rw [show n-(n-k)=k by omega,max_comm]
  tie := by
    intro k hk h
    have e1 : majority n k=k+1 := by unfold majority; omega
    have e2 : majority n (k+1)=k+1 := by unfold majority; omega
    simp [value,e1,e2]
  monotone := by
    intro k hk h
    have e1 : majority n k=k := max_eq_left (by omega)
    have e2 : majority n (k+1)=k+1 := max_eq_left (by omega)
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    unfold value
    rw [e1,e2]
    apply div_lt_div_of_pos_right _ hn'
    push_cast
    linarith

theorem concrete : (model 6 (by decide)).score 4=1/3 := by norm_num [model,value,majority]
#print axioms majorityRank
#print axioms equalityIff
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0851_0900.N0865
