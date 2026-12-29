import Mathlib

namespace LeanMathProofs.Range1551_1600.N1599

/-- Six distinct positions with permitted digits and positive leading digits. -/
def digit (n : ℕ) : Prop := n=0 ∨ n=2 ∨ n=3 ∨ n=5 ∨ n=8 ∨ n=9

def valid (p q r s t u : ℕ) : Prop :=
  digit p ∧ digit q ∧ digit r ∧ digit s ∧ digit t ∧ digit u ∧
  p≠q ∧ p≠r ∧ p≠s ∧ p≠t ∧ p≠u ∧ q≠r ∧ q≠s ∧ q≠t ∧ q≠u ∧
  r≠s ∧ r≠t ∧ r≠u ∧ s≠t ∧ s≠u ∧ t≠u ∧
  0<p ∧ 0<t ∧ 100*p+40+r+700+10*q+s=100*t+10*u+1

theorem digit_le {n : ℕ} (h : digit n) : n≤9 := by
  unfold digit at h
  omega

theorem digit_ne_one {n : ℕ} (h : digit n) : n≠1 := by
  unfold digit at h
  omega

set_option maxHeartbeats 2000000 in
theorem exact_solutions (p q r s t u : ℕ) (h : valid p q r s t u) :
    p=2 ∧ q=0 ∧ t=9 ∧ u=5 ∧ ((r=3 ∧ s=8) ∨ (r=8 ∧ s=3)) := by
  unfold valid at h
  obtain ⟨hp,hq,hr,hs,ht,hu,hpq,hpr,hps,hpt,hpu,hqr,hqs,hqt,hqu,hrs,hrt,hru,hst,hsu,htu,hp0,ht0,heq⟩:=h
  have bp:=digit_le hp
  have bq:=digit_le hq
  have br:=digit_le hr
  have bs:=digit_le hs
  have bt:=digit_le ht
  have bu:=digit_le hu
  have pb : p≤2 := by omega
  have pe : p=2 := by
    unfold digit at hp
    omega
  subst p
  have te : t=9 := by omega
  subst t
  have ru1 : r+s=1 ∨ r+s=11 := by omega
  have rn:=digit_ne_one hr
  have sn:=digit_ne_one hs
  have ru : r+s=11 := by omega
  have qu : u=q+5 := by omega
  have qc : q=0 ∨ q=3 := by
    unfold digit at hq
    omega
  rcases qc with rfl|rfl
  · have ue : u=5 := by omega
    subst u
    have rc : r=3 ∨ r=8 := by unfold digit at hr; omega
    have sc : s=3 ∨ s=8 := by unfold digit at hs; omega
    omega
  · have ue : u=8 := by omega
    subst u
    have rc : r≤5 := by unfold digit at hr; omega
    have sc : s≤5 := by unfold digit at hs; omega
    omega

theorem witnesses : valid 2 0 3 8 9 5 ∧ valid 2 0 8 3 9 5 := by
  norm_num [valid,digit]

#print axioms exact_solutions
#print axioms witnesses
end LeanMathProofs.Range1551_1600.N1599
