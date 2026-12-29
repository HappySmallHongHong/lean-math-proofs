import Mathlib

namespace LeanMathProofs.Range1601_1650.N1610

/- Fernandes and Palma, DML18 (2026) pp107–114, Lemma 3.1.
Distance assumptions encode the cycle and neighborhood layers explicitly.
The two diameter bounds are proved from these assumptions, not a graph
construction theorem. -/

variable {V : Type*}
def triangle (d : V → V → ℕ) : Prop := ∀ x y z, d x z ≤ d x y + d y z

theorem inner_diameter (d : V → V → ℕ) (hd : triangle d)
    {k r : ℕ} (hk : k % 2 = 0) (hr : r/2 ≤ k)
    (x a b y : V)
    (hxa : d x a ≤ k/2-(r/2+1)/2)
    (hab : d a b ≤ r/2)
    (hby : d b y ≤ k/2-(r/2+1)/2) :
    d x y ≤ k := by
  have h1 := hd x a y
  have h2 := hd a b y
  omega

theorem augmented_diameter (d : V → V → ℕ) (hd : triangle d)
    {k r : ℕ} (hk : k % 2 = 0) (hr : r/2 ≤ k) (ho : (r/2)%2 = 1)
    (x a b y : V) (e f : ℕ) (he : e ≤ 1) (hf : f ≤ 1)
    (hxa : d x a ≤ k/2-(r/2+1)/2+e)
    (hby : d b y ≤ k/2-(r/2+1)/2+f)
    (hab : d a b ≤ r/2)
    (hs : e = 1 → f = 1 → d a b ≤ r/2-1) :
    d x y ≤ k := by
  have h1 := hd x a y
  have h2 := hd a b y
  by_cases hE : e = 1
  · by_cases hF : f = 1
    · have h := hs hE hF
      omega
    · omega
  · omega

#print axioms inner_diameter
#print axioms augmented_diameter
end LeanMathProofs.Range1601_1650.N1610
