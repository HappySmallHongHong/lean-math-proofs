import Mathlib
namespace LeanMathProofs.Range1701_1750.N1742
/- Osborn and Zhang, JCMCC129 (2026), Theorem2.2. Alternating sparse/full rows in an even cylinder. Rows and columns zero-based. -/
def s (r c:ℕ) : ℕ := if r%2=1 ∨ c%2=1 then 1 else 0
def w (n m r c:ℕ) : ℕ :=
  s r ((c+n-1)%n)+s r ((c+1)%n) +
  (if 0<r then s (r-1) c else 0) +
  (if r+1< m then s (r+1) c else 0)
theorem neighbor_parity (n c:ℕ) (_hn:4≤n) (he:n%2=0) (hc:c< n) :
    ((c+n-1)%n)%2=1-c%2 ∧ ((c+1)%n)%2=1-c%2 := by
  have hdiv : 2∣n := Nat.dvd_iff_mod_eq_zero.mpr he
  have hm : ((c+n-1)%n)%2=(c+n-1)%2 := Nat.mod_mod_of_dvd _ hdiv
  have hm' : ((c+1)%n)%2=(c+1)%2 := Nat.mod_mod_of_dvd _ hdiv
  rw [hm,hm']
  omega
theorem row_formula (n m r c:ℕ) (hn:4≤n) (he:n%2=0) (_hm:3 ≤ m) (_hr:r< m) (hc:c< n) :
    w n m r c =
      if r%2=0 then (if c%2=0 then 2 else 0)+(if 0<r then 1 else 0)+(if r+1< m then 1 else 0)
      else 2+(if 0<r ∧ c%2=1 then 1 else 0)+(if r+1< m ∧ c%2=1 then 1 else 0) := by
  have hnext : (r+1)%2=1-r%2 := by omega
  have hprev : 0<r → (r-1)%2=1-r%2 := by omega
  rcases neighbor_parity n c hn he hc with ⟨hl,hri⟩
  unfold w s
  rw [hl,hri]
  by_cases h:r%2=0 <;> by_cases h':c%2=0 <;> by_cases hL:0<r <;> by_cases hR:r+1< m <;>
    simp_all
theorem domination (n m r c:ℕ) (hn:4≤n) (he:n%2=0) (hm:3 ≤ m) (hr:r< m) (hc:c< n) :
    0<w n m r c := by
  rw [row_formula n m r c hn he hm hr hc]
  by_cases h:r%2=0 <;> by_cases h':c%2=0 <;> by_cases hL:0<r <;> by_cases hR:r+1< m <;> simp_all
  omega
theorem horizontal_distinct (n m r c:ℕ) (hn:4≤n) (he:n%2=0) (hm:3 ≤ m) (hr:r< m) (hc:c< n) :
    w n m r c ≠ w n m r ((c+1)%n) := by
  have hcn : (c+1)%n< n := Nat.mod_lt _ (by omega)
  have hp := (neighbor_parity n c hn he hc).2
  rw [row_formula n m r c hn he hm hr hc,row_formula n m r ((c+1)%n) hn he hm hr hcn,hp]
  by_cases h:r%2=0 <;> by_cases h':c%2=0 <;> by_cases hL:0<r <;> by_cases hR:r+1< m <;>
    simp_all <;> omega
theorem vertical_distinct (n m r c:ℕ) (hn:4≤n) (he:n%2=0) (hm:3 ≤ m) (hr:r+1< m) (hc:c< n) :
    w n m r c ≠ w n m (r+1) c := by
  rw [row_formula n m r c hn he hm (by omega) hc,row_formula n m (r+1) c hn he hm hr hc]
  have hnxt : (r+1)%2=1-r%2 := by omega
  rw [hnxt]
  have hcCases : c%2=0 ∨ c%2=1 := by omega
  have hrCases : r%2=0 ∨ r%2=1 := by omega
  rcases hcCases with h0|h1 <;> rcases hrCases with h2|h3 <;> by_cases hL:0<r <;> by_cases hR:r+2< m <;>
    simp_all <;> split <;> omega
#print axioms neighbor_parity
#print axioms row_formula
#print axioms domination
#print axioms horizontal_distinct
#print axioms vertical_distinct
end LeanMathProofs.Range1701_1750.N1742
