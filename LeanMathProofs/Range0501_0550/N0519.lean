import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0519
theorem solution (p : ℕ) (hp : p.Prime) :
    ∃ r s u v : ℕ, 0<r ∧ 0<s ∧ 0<u ∧ 0<v ∧ (r,s)≠(u,v) ∧
      (1:ℚ)/r-1/s=1/(p:ℚ)^2 ∧ (1:ℚ)/u-1/v=1/(p:ℚ)^2 := by
  have hp2 : 2≤p := hp.two_le
  let r:=p^2-1
  let s:=p^2*r
  let u:=p^2-p
  let v:=p*u
  have hpp : p^2≥2*p := by nlinarith [Nat.mul_le_mul_right p hp2]
  have hr : 0<r := by dsimp [r]; omega
  have hu : 0<u := by dsimp [u]; omega
  have hs : 0<s := by dsimp [s]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have hru : r≠u := by dsimp [r,u]; omega
  have er : (r:ℚ)=(p:ℚ)^2-1 := by
    have he : r+1=p^2 := by dsimp [r]; omega
    have he' : (r:ℚ)+1=(p:ℚ)^2 := by exact_mod_cast he
    linarith
  have eu : (u:ℚ)=(p:ℚ)^2-p := by
    have he : u+p=p^2 := by dsimp [u]; omega
    have he' : (u:ℚ)+(p:ℚ)=(p:ℚ)^2 := by exact_mod_cast he
    linarith
  refine ⟨r,s,u,v,hr,hs,hu,hv,?_,?_,?_⟩
  · intro hh; exact hru (congrArg Prod.fst hh)
  · have hp0 : (p:ℚ)≠0 := by exact_mod_cast (show p≠0 by omega)
    have hr0 : (r:ℚ)≠0 := by exact_mod_cast (ne_of_gt hr)
    dsimp [s]
    push_cast
    field_simp [hp0,hr0]
    nlinarith only [er]
  · have hp0 : (p:ℚ)≠0 := by exact_mod_cast (show p≠0 by omega)
    have hu0 : (u:ℚ)≠0 := by exact_mod_cast (ne_of_gt hu)
    dsimp [v]
    push_cast
    field_simp [hp0,hu0]
    nlinarith only [eu]
#print axioms solution
end LeanMathProofs.Range0501_0550.N0519
