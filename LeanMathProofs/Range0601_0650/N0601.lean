import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
/-! Inversive (Möbius) planes, Günaltılı–Akça–Olgun, "On finite circular
spaces", p.86 Def. I1–I3: https://www.emis.de/journals/APPS/v08/A08-GUN.pdf#page=2
Circles form a family of finite subsets; smallest order-two model uses all triples of 5 points.
-/
namespace LeanMathProofs.Range0601_0650.N0601
def unique {A : Type*} (P : A → Prop) := ∃ a, P a ∧ ∀ b, P b → b = a
structure IP (P : Type*) where
  circle : Finset P → Prop
  join : ∀ p q r : P, p ≠ q → p ≠ r → q ≠ r →
    unique (fun c => circle c ∧ p ∈ c ∧ q ∈ c ∧ r ∈ c)
  tangent : ∀ c p q, circle c → p ∈ c → q ∉ c →
    unique (fun d => circle d ∧ q ∈ d ∧ p ∈ d ∧ ∀ r, r ∈ c → r ∈ d → r = p)
  rich : ∃ c d, circle c ∧ circle d ∧ c ≠ d
  three : ∀ c, circle c → 3 ≤ c.card

theorem distinctCirclesFewIntersections (I : IP P) {c d : Finset P}
    (hc : I.circle c) (hd : I.circle d) (hne : c ≠ d) :
    ¬ ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      p ∈ c ∧ q ∈ c ∧ r ∈ c ∧ p ∈ d ∧ q ∈ d ∧ r ∈ d := by
  rintro ⟨p,q,r,hpq,hpr,hqr,hpc,hqc,hrc,hpd,hqd,hrd⟩
  obtain ⟨e,_,he⟩ := I.join p q r hpq hpr hqr
  exact hne ((he c ⟨hc,hpc,hqc,hrc⟩).trans (he d ⟨hd,hpd,hqd,hrd⟩).symm)

instance [Fintype A] [DecidableEq A] (P : A → Prop) [DecidablePred P] : Decidable (unique P) := by
  unfold unique; infer_instance
set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
def model : IP (Fin 5) where
  circle c := c.card = 3
  join := by decide
  tangent := by decide
  rich := by decide
  three := by decide
#print axioms distinctCirclesFewIntersections
#print axioms model
end LeanMathProofs.Range0601_0650.N0601
