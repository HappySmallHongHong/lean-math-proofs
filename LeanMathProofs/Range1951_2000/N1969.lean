import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1969
open BigOperators

/-! HMMT Nov 2026 Theme Q1. Integer rectangle dimensions from shown layout. -/
theorem unique (b y r u v:ℕ) (hb:0<b) (hy:0<y) (hr:0<r) (_hu:0<u) (_hv:0<v)
 (h1:b*y=60) (h2:r*u=28) (h3:r*v=49) (hs:b=y+u+v) (hh:r<b) : (u+v)*(b-r)=88 := by
 have rd28:r∣28 := ⟨u,h2.symm⟩
 have rd49:r∣49 := ⟨v,h3.symm⟩
 have rd7:r∣7 := Nat.dvd_gcd rd28 rd49
 have hr':r=1∨r=7 := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp rd7
 have bl:b≤60 := Nat.le_of_dvd (by decide) ⟨y,h1.symm⟩
 rcases hr' with rfl|rfl
 · simp at h2 h3;omega
 · have hu4:u=4 := by omega
   have hv7:v=7 := by omega
   rw [hu4,hv7] at hs
   have hb11:11≤b := by omega
   have hby:11*y≤60 := by simpa [h1] using Nat.mul_le_mul_right y hb11
   have hyle:y≤5 := by omega
   rw [hu4,hv7]
   interval_cases y <;> norm_num at h1 hs ⊢ <;> omega
theorem witness : (15:ℕ)*4=60 ∧ 7*4=28 ∧ 7*7=49 ∧ 15=4+4+7 ∧ (4+7)*(15-7)=88 := by decide
#print axioms unique
#print axioms witness
end LeanMathProofs.Range1951_2000.N1969
