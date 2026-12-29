import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0511
def digit (n i : ℕ) := n/10^i%10
-- each difference is 0 or 1, with exactly two differences 1.
def propDigits (m n : ℕ) : Prop :=
  (∀ i : Fin 4, digit n i≤digit m i ∧ digit m i≤digit n i+1) ∧
    digit m 0+digit m 1+digit m 2+digit m 3 =
      digit n 0+digit n 1+digit n 2+digit n 3+2
private theorem root_bound (x : ℕ) (hx : 1000≤x^2) (hx' : x^2<10000) : 32≤x∧x<100 := by
  constructor
  · by_contra hh
    have hpow := Nat.pow_le_pow_left (show x≤31 by omega) 2
    norm_num at hpow
    omega
  · by_contra hh
    have hpow := Nat.pow_le_pow_left (show 100≤x by omega) 2
    norm_num at hpow
    omega
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
private theorem check :
    ∀ a b : Fin 68, propDigits ((a.val+32)^2) ((b.val+32)^2) ↔
      ((a.val+32)^2=2025∧(b.val+32)^2=1024)∨
      ((a.val+32)^2=2601∧(b.val+32)^2=1600)∨
      ((a.val+32)^2=2601∧(b.val+32)^2=2500)∨
      ((a.val+32)^2=3600∧(b.val+32)^2=2500)∨
      ((a.val+32)^2=5625∧(b.val+32)^2=4624) := by
  intro a
  fin_cases a <;> unfold propDigits digit <;> decide
theorem solution (m n : ℕ) (hm : 1000≤m) (hm' : m<10000) (hn : 1000≤n) (hn' : n<10000) :
    ((∃ a b : ℕ, m=a^2∧n=b^2)∧propDigits m n) ↔
      (m=2025∧n=1024)∨(m=2601∧n=1600)∨(m=2601∧n=2500)∨
      (m=3600∧n=2500)∨(m=5625∧n=4624) := by
  constructor
  · rintro ⟨⟨a,b,rfl,rfl⟩,h⟩
    have ha:=root_bound a hm hm'
    have hb:=root_bound b hn hn'
    let A : Fin 68:=⟨a-32,by omega⟩
    let B : Fin 68:=⟨b-32,by omega⟩
    have hA : A.val+32=a := by dsimp [A]; omega
    have hB : B.val+32=b := by dsimp [B]; omega
    have hh:=check A B
    rw [hA,hB] at hh
    exact hh.mp h
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨⟨45,32,by decide,by decide⟩,by unfold propDigits digit; decide⟩
    · exact ⟨⟨51,40,by decide,by decide⟩,by unfold propDigits digit; decide⟩
    · exact ⟨⟨51,50,by decide,by decide⟩,by unfold propDigits digit; decide⟩
    · exact ⟨⟨60,50,by decide,by decide⟩,by unfold propDigits digit; decide⟩
    · exact ⟨⟨75,68,by decide,by decide⟩,by unfold propDigits digit; decide⟩
#print axioms solution
end LeanMathProofs.Range0501_0550.N0511
