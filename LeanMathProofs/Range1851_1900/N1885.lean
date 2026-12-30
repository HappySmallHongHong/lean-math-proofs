import Mathlib

/- PageHinkleyShiftReflection — River page_hinkley.py update recurrence and _test_both
Page-Hinkley dual fading sums and extremum recurrence, sign-reflection and translation of deviation, exact short synthetic trigger with no process or detection guarantee.
https://raw.githubusercontent.com/online-ml/river/main/river/drift/page_hinkley.py -/
set_option autoImplicit false
namespace LeanMathProofs.Range1851_1900.N1885
structure State where
 up : ℚ
 down : ℚ
 lo : ℚ
 hi : ℚ
def update (s : State) (alpha delta dev : ℚ) : State :=
 let u:=alpha*s.up+dev-delta
 let d:=alpha*s.down+dev+delta
 ⟨u,d,min s.lo u,max s.hi d⟩
def reflect (s : State) : State := ⟨-s.down,-s.up,-s.hi,-s.lo⟩
def test (s : State) (t : ℚ) : Prop := t < s.up-s.lo ∨ t < s.hi-s.down
theorem reflection_update (s : State) (a d x : ℚ) : reflect (update s a d x)=update (reflect s) a d (-x) := by
 unfold reflect update
 dsimp
 have hu : -(a*s.down+x+d)=a*(-s.down)+(-x)-d := by ring
 have hd : -(a*s.up+x-d)=a*(-s.up)+(-x)+d := by ring
 rw [← hu,← hd]
 congr 1
 · rcases le_total s.hi (a*s.down+x+d) with h|h
   · rw [max_eq_right h,min_eq_right (by linarith)]
   · rw [max_eq_left h,min_eq_left (by linarith)]
 · rcases le_total s.lo (a*s.up+x-d) with h|h
   · rw [min_eq_left h,max_eq_left (by linarith)]
   · rw [min_eq_right h,max_eq_right (by linarith)]
theorem reflected_trigger (s : State) (t : ℚ) : test (reflect s) t ↔ test s t := by
 unfold test reflect; dsimp
 have a : -s.down- -s.hi=s.hi-s.down := by ring
 have b : -s.lo- -s.up=s.up-s.lo := by ring
 rw [a,b,or_comm]
theorem translation_dev (x m k : ℚ) : (x+k)-(m+k)=x-m := by ring
def start (delta : ℚ) : State := ⟨-delta,delta,-delta,delta⟩
def s2 := update (start (1/4)) 1 (1/4) (0-0)
def s3 := update s2 1 (1/4) (3-(0+0+3)/3)
def s4 := update s3 1 (1/4) (3-(0+0+3+3)/4)
theorem actual_trigger : ¬test s3 2 ∧ test s4 2 := by
 norm_num [test,s4,s3,s2,start,update,min_def,max_def]
#print axioms reflection_update
#print axioms reflected_trigger
#print axioms translation_dev
#print axioms actual_trigger
end LeanMathProofs.Range1851_1900.N1885
