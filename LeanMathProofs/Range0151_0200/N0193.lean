import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
namespace LeanMathProofs.Range0151_0200.N0193
theorem swiss2017_z1 (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    5*(Nat.lcm m n-Nat.gcd m n)=m*n ↔ (m=4∧n=20)∨(m=20∧n=4) := by
  constructor
  · intro he
    let g := Nat.gcd m n
    let l := Nat.lcm m n
    have hg : 0<g := Nat.gcd_pos_of_pos_left n hm
    have hl : 0<l := Nat.lcm_pos hm hn
    have hgl : g*l=m*n := Nat.gcd_mul_lcm m n
    have hgle : g≤l := Nat.le_of_dvd hl (dvd_trans (Nat.gcd_dvd_left m n) (Nat.dvd_lcm_left m n))
    have hh : 5*(l-g)=g*l := by rw [hgl]; exact he
    have hsub : l-g+g=l := by omega
    have hlin : 5*l=g*l+5*g := by omega
    have hgb : g≤4 := by
      by_contra! hh
      have hml := Nat.mul_le_mul_right l (show 5≤g by omega)
      omega
    have hval : g=4∧l=20 := by interval_cases g <;> omega
    have hmd : m∣20 := by rw [←hval.2]; exact Nat.dvd_lcm_left m n
    have hnd : n∣20 := by rw [←hval.2]; exact Nat.dvd_lcm_right m n
    have hgm : 4∣m := by rw [←hval.1]; exact Nat.gcd_dvd_left m n
    have hgn : 4∣n := by rw [←hval.1]; exact Nat.gcd_dvd_right m n
    have hmle := Nat.le_of_dvd (by decide : 0<20) hmd
    have hnle := Nat.le_of_dvd (by decide : 0<20) hnd
    have hmn : m*n=80 := by rw [←hgl,hval.1,hval.2]
    interval_cases m <;> norm_num at hmd hgm hmn ⊢ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
#print axioms swiss2017_z1
end LeanMathProofs.Range0151_0200.N0193
