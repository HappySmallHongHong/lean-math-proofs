import Mathlib.Tactic
/-! CMS COMC 2022 B1, official solutions p.4.
https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=4
Find largest integer x with floor(x/3)=102 and smallest integer y with
floor(y/3)=−102, and their difference. General exact characterization and witnesses. -/
namespace LeanMathProofs.Range0901_0950.N0932
theorem floor_iff (x k : ℤ) : ⌊(x:ℝ)/3⌋=k ↔ 3*k≤x ∧ x≤3*k+2 := by
  rw [Int.floor_eq_iff]
  constructor
  · intro h
    have h1 : (3*k:ℤ)≤x := by exact_mod_cast (show (3:ℝ)*(k:ℝ)≤(x:ℝ) by linarith [h.1])
    have h2 : x < 3*k+3 := by exact_mod_cast (show (x:ℝ)<3*(k:ℝ)+3 by linarith [h.2])
    omega
  · rintro ⟨h1,h2⟩
    have h1' : (3:ℝ)*(k:ℝ)≤(x:ℝ) := by exact_mod_cast h1
    have h2' : (x:ℝ)≤3*(k:ℝ)+2 := by exact_mod_cast h2
    constructor <;> linarith
theorem all_solutions (x y : ℤ) :
    (⌊(x:ℝ)/3⌋=102 ↔ x=306 ∨ x=307 ∨ x=308) ∧
    (⌊(y:ℝ)/3⌋= -102 ↔ y= -306 ∨ y= -305 ∨ y= -304) := by
  rw [floor_iff,floor_iff]
  omega
theorem extrema (k : ℤ) :
    ⌊((3*k+2:ℤ):ℝ)/3⌋=k ∧
    ⌊((-3*k:ℤ):ℝ)/3⌋= -k ∧
    (∀ x y : ℤ, ⌊(x:ℝ)/3⌋=k → ⌊(y:ℝ)/3⌋= -k →
        x≤3*k+2 ∧ -3*k≤y ∧ x-y≤6*k+2) := by
  refine ⟨(floor_iff _ _).mpr (by omega),(floor_iff _ _).mpr (by omega),?_⟩
  intro x y hx hy
  rw [floor_iff] at hx hy
  omega
theorem answer : ⌊(308:ℝ)/3⌋=102 ∧ ⌊(-306:ℝ)/3⌋= -102 ∧
    (308:ℤ)-(-306)=614 ∧ ∀ x y : ℤ, ⌊(x:ℝ)/3⌋=102 →
      ⌊(y:ℝ)/3⌋= -102 → x≤308 ∧ -306≤y ∧ x-y≤614 := by
  have h := extrema 102
  exact ⟨by norm_num,by norm_num,by decide,by simpa using h.2.2⟩
#print axioms all_solutions
#print axioms extrema
#print axioms answer
end LeanMathProofs.Range0901_0950.N0932
