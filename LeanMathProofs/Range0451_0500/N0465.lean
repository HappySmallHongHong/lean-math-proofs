import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0465

theorem no_solution (x y z : ℤ) :
    (x*y+1)^2+(x*y-1)^2+(x*z+1)^2+(x*z-1)^2+(y*z+1)^2+(y*z-1)^2 ≠ 2022^2 := by
  intro h
  have hsum : (x*y)^2+(x*z)^2+(y*z)^2=2044239 := by nlinarith
  have hm : ((x:ZMod 8)*(y:ZMod 8))^2+((x:ZMod 8)*(z:ZMod 8))^2+
      ((y:ZMod 8)*(z:ZMod 8))^2=7 := by
    have hcast := congrArg (fun i : ℤ => (i:ZMod 8)) hsum
    push_cast at hcast
    exact hcast
  have H : ∀ a b c : ZMod 8, (a*b)^2+(a*c)^2+(b*c)^2≠7 := by decide +kernel
  exact H x y z hm

#print axioms no_solution
end LeanMathProofs.Range0451_0500.N0465
