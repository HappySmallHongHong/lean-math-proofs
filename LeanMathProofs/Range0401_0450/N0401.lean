import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# CIMC 2018 B2(d)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018CIMC.html
10 black,18 gold and r≥3 red labelled balls. Ordered distinct three
draws give denominator (r+28)(r+27)(r+26). Exactly two black and one
gold gives 3·10·9·18=4860 favorable outcomes, accounting for the
gold position. The probability threshold 1/3000 is equivalent to
the product bound 14580000. Prove the greatest integral r is 217.
-/
namespace LeanMathProofs.Range0401_0450.N0401
def Den (r : ℕ) : ℕ := (r+28)*(r+27)*(r+26)
def probability (r : ℕ) : ℚ := 4860/(Den r:ℚ)
theorem threshold_iff (r : ℕ) :
    (1/3000:ℚ)≤probability r ↔ Den r≤14580000 := by
  have hd : 0<Den r := by unfold Den; positivity
  have hd' : (0:ℚ)<(Den r:ℚ) := by exact_mod_cast hd
  rw [probability,le_div_iff₀ hd']
  constructor
  · intro h
    have he : (Den r:ℚ)≤14580000 := by linarith
    exact_mod_cast he
  · intro h
    have he : (Den r:ℚ)≤14580000 := by exact_mod_cast h
    linarith

theorem largest_red_count :
    (3≤(217:ℕ) ∧ (1/3000:ℚ)≤probability 217) ∧
    ∀ r : ℕ, 3≤r → (1/3000:ℚ)≤probability r → r≤217 := by
  refine ⟨⟨by decide,(threshold_iff 217).mpr (by decide)⟩,?_⟩
  intro r hr hp
  have hbound := (threshold_iff r).mp hp
  by_contra! hgt
  have hge : 218≤r := by omega
  have h1 : 246≤r+28 := by omega
  have h2 : 245≤r+27 := by omega
  have h3 : 244≤r+26 := by omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  change 246*245*244≤Den r at hprod
  omega
#print axioms threshold_iff
#print axioms largest_red_count
end LeanMathProofs.Range0401_0450.N0401
