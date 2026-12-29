import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://www.atlantis-press.com/journals/ijcis/125941266/view
Fuzzy implicator axioms on [0,1]. Derive boundary laws.
Show standard-complement contraposition yields another fuzzy implicator.
-/
namespace LeanMathProofs.Range0151_0200.N0177
def unit (x : ℝ) := 0≤x ∧ x≤1
structure FI where
  I : ℝ → ℝ → ℝ
  bounded : ∀ x y, unit x → unit y → unit (I x y)
  anti : ∀ x y z, unit x → unit y → unit z → x≤y → I y z ≤ I x z
  mono : ∀ x y z, unit x → unit y → unit z → y≤z → I x y ≤ I x z
  zZero : I 0 0=1
  oneOne : I 1 1=1
  oneZero : I 1 0=0
theorem zeroLeft (F : FI) (x : ℝ) (hx : unit x) : F.I 0 x=1 := by
  have h := F.mono 0 0 x (by norm_num [unit]) (by norm_num [unit]) hx hx.1
  rw [F.zZero] at h
  exact le_antisymm (F.bounded 0 x (by norm_num [unit]) hx).2 h
theorem oneRight (F : FI) (x : ℝ) (hx : unit x) : F.I x 1=1 := by
  have h := F.anti x 1 1 hx (by norm_num [unit]) (by norm_num [unit]) hx.2
  rw [F.oneOne] at h
  exact le_antisymm (F.bounded x 1 hx (by norm_num [unit])).2 h
theorem compUnit (x : ℝ) (hx : unit x) : unit (1-x) := by
  unfold unit at *; constructor <;> linarith [hx.1,hx.2]
def contrapositive (F : FI) : FI where
  I x y := F.I (1-y) (1-x)
  bounded := by intro x y hx hy; exact F.bounded _ _ (compUnit y hy) (compUnit x hx)
  anti := by intro x y z hx hy hz h; exact F.mono _ _ _ (compUnit z hz) (compUnit y hy) (compUnit x hx) (by linarith)
  mono := by intro x y z hx hy hz h; exact F.anti _ _ _ (compUnit z hz) (compUnit y hy) (compUnit x hx) (by linarith)
  zZero := by simp [F.oneOne]
  oneOne := by simp [F.zZero]
  oneZero := by simp [F.oneZero]
noncomputable def witness : FI where
  I x y := max (1-x) y
  bounded := by intro x y hx hy; exact ⟨le_trans hy.1 (le_max_right _ _),max_le (compUnit x hx).2 hy.2⟩
  anti := by intro x y z hx hy hz h; exact max_le_max (by linarith) le_rfl
  mono := by intro x y z hx hy hz h; exact max_le_max le_rfl h
  zZero := by norm_num
  oneOne := by norm_num
  oneZero := by norm_num
#print axioms zeroLeft
#print axioms oneRight
#print axioms contrapositive
#print axioms witness
end LeanMathProofs.Range0151_0200.N0177
