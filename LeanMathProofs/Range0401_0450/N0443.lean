import Mathlib.Tactic
namespace LeanMathProofs.Range0401_0450.N0443
-- a,b,c,d are the four ages ordered from youngest to oldest.
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem check :
    ∀ a : Fin 6, ∀ b c : Fin 17,
      2≤a.val → a.val<b.val → b.val<c.val →
      (let d : ℤ := (b.val:ℤ)+c.val-((a.val:ℤ)^2+1)/2
       (c.val:ℤ)<d → d≤16 →
       (d-1)^2=((a.val:ℤ)-1)^2+((b.val:ℤ)-1)^2+((c.val:ℤ)-1)^2 →
       (d+1)^2+((a.val:ℤ)+1)^2=((b.val:ℤ)+1)^2+((c.val:ℤ)+1)^2 →
       (a.val=3∧b.val=6∧c.val=15∧d=16)∨(a.val=3∧b.val=7∧c.val=10∧d=12)) := by decide
theorem solution (a b c d : ℤ) (ha : 2≤a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d≤16) :
    ((d-1)^2=(a-1)^2+(b-1)^2+(c-1)^2 ∧ (d+1)^2+(a+1)^2=(b+1)^2+(c+1)^2) ↔
    (a=3∧b=6∧c=15∧d=16)∨(a=3∧b=7∧c=10∧d=12) := by
  constructor
  · rintro ⟨h1,h2⟩
    have he : a^2+1=2*(b+c-d) := by nlinarith only [h1,h2]
    have ha5 : a≤5 := by
      by_contra hh
      have hmul:=mul_nonneg (show 0≤a-6 by omega) (show 0≤a+6 by omega)
      have hb14 : b≤14 := by omega
      have hbd : b+c-d≤13 := by omega
      nlinarith only [hmul,he,hbd]
    let A : Fin 6 := ⟨a.toNat,by omega⟩
    let B : Fin 17 := ⟨b.toNat,by omega⟩
    let C : Fin 17 := ⟨c.toNat,by omega⟩
    have hA : (A.val:ℤ)=a := by dsimp [A]; omega
    have hB : (B.val:ℤ)=b := by dsimp [B]; omega
    have hC : (C.val:ℤ)=c := by dsimp [C]; omega
    have hh := check A B C (by omega) (by omega) (by omega)
    dsimp only at hh
    rw [hA,hB,hC] at hh
    have hD : b+c-(a^2+1)/2=d := by omega
    rw [hD] at hh
    have hc := hh hcd hd h1 h2
    omega
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> norm_num
#print axioms solution
end LeanMathProofs.Range0401_0450.N0443
