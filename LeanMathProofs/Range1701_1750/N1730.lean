import Mathlib
namespace LeanMathProofs.Range1701_1750.N1730
/- Kathiresan, Jothi, Gnanachandra, JCMCC131 (2026), Theorem3.2: the perfect square difference graph has a triangle iff n≥26. -/
def triangle (n : ℕ) : Prop :=
  ∃ a b c p q r : ℕ, 1≤a ∧ a<b ∧ b<c ∧ c≤n ∧
    0<p ∧ 0<q ∧ 0<r ∧ a+p*p=b ∧ b+q*q=c ∧ a+r*r=c
theorem triangle_threshold (n : ℕ) : triangle n ↔ 26≤n := by
  constructor
  · rintro ⟨a,b,c,p,q,r,ha,hab,hbc,hcn,hp,hq,hr,h1,h2,h3⟩
    have he : p*p+q*q=r*r := by omega
    by_contra! h
    have hrr : r ≤ 4 := by
      by_contra! hh
      have : 25≤r*r := by nlinarith
      omega
    have hp' : p≤4 := by
      by_contra! hh
      have hpp : 25≤p*p := by nlinarith
      have hrr' : r*r≤16 := by nlinarith
      omega
    have hq' : q≤4 := by
      by_contra! hh
      have hqq : 25≤q*q := by nlinarith
      have hrr' : r*r≤16 := by nlinarith
      omega
    interval_cases p <;> interval_cases q <;> interval_cases r <;> norm_num at he
  · intro h
    exact ⟨1,10,26,3,4,5,by omega,by omega,by omega,h,by omega,by omega,by omega,by norm_num,by norm_num,by norm_num⟩
#print axioms triangle_threshold
end LeanMathProofs.Range1701_1750.N1730
