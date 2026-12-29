import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Skaperdas, Contest success functions, Economic Theory7 (1996), pp283–290,
https://sites.socsci.uci.edu/~sskaperd/skaperdasET1996.pdf , Axioms1–5 plus
common scale homogeneity. Positive efforts, two- and three-player fair
contests. IIA expresses that pairwise odds agree with binary contest
odds; all pair/triple probabilities are strict positive, normalized.
We derive multiplicative odds and the exact law on positive integer
powers, with a ratio-form model. Distinct from general fixed-option Luce
choice, where effort rescaling and multiplication are absent. -/
namespace LeanMathProofs.Range0951_1000.N0977
structure Contest where
  odds : ℝ→ℝ→ℝ
  pos : ∀ x y, 0<x→0<y→0<odds x y
  higher : ∀ (x y z : ℝ),0<x→x<y→0<z→ odds x z<odds y z
  symmetric : ∀ (x : ℝ),0<x→ odds x x=1
  p1 : ℝ→ℝ→ℝ→ℝ
  p2 : ℝ→ℝ→ℝ→ℝ
  p3 : ℝ→ℝ→ℝ→ℝ
  probabilities : ∀ (x y z : ℝ),0<x→0<y→0<z→
    0<p1 x y z ∧ 0<p2 x y z ∧ 0<p3 x y z ∧ p1 x y z+p2 x y z+p3 x y z=1
  iia12 : ∀ (x y z : ℝ),0<x→0<y→0<z→ odds x y=p1 x y z/p2 x y z
  iia23 : ∀ (x y z : ℝ),0<x→0<y→0<z→ odds y z=p2 x y z/p3 x y z
  iia13 : ∀ (x y z : ℝ),0<x→0<y→0<z→ odds x z=p1 x y z/p3 x y z
  homogeneous : ∀ (x y t : ℝ),0<x→0<y→0<t→ odds (t*x) (t*y)=odds x y

theorem cocycle (C : Contest) (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    C.odds x y*C.odds y z=C.odds x z := by
  have h := C.probabilities x y z hx hy hz
  rw [C.iia12 x y z hx hy hz,C.iia23 x y z hx hy hz,C.iia13 x y z hx hy hz]
  field_simp [h.1.ne',h.2.1.ne',h.2.2.1.ne']

theorem ratio (C : Contest) (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    C.odds x y=C.odds (x/y) 1 := by
  have h := C.homogeneous (x/y) 1 y (div_pos hx hy) (by norm_num) hy
  rw [mul_one] at h
  have he : y*(x/y)=x := by field_simp
  rwa [he] at h

theorem multiplicative (C : Contest) (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    C.odds (x*y) 1=C.odds x 1*C.odds y 1 := by
  have h := C.homogeneous x 1 y hx (by norm_num) hy
  rw [mul_one,mul_comm y x] at h
  rw [←cocycle C (x*y) y 1 (mul_pos hx hy) hy (by norm_num),h]

theorem powerLaw (C : Contest) (x : ℝ) (hx : 0<x) (n : ℕ) :
    C.odds (x^n) 1=(C.odds x 1)^n := by
  induction n with
  | zero => simp [C.symmetric 1 (by norm_num)]
  | succ n ih => rw [pow_succ,pow_succ,multiplicative C (x^n) x (pow_pos hx n) hx,ih]

noncomputable def model : Contest where
  odds x y := x/y
  pos := by intro x y hx hy; exact div_pos hx hy
  higher := by intro x y z hx hxy hz; exact div_lt_div_of_pos_right hxy hz
  symmetric := by intro x hx; exact div_self hx.ne'
  p1 x y z := x/(x+y+z)
  p2 x y z := y/(x+y+z)
  p3 x y z := z/(x+y+z)
  probabilities := by
    intro x y z hx hy hz
    have h : 0<x+y+z := by linarith
    refine ⟨div_pos hx h,div_pos hy h,div_pos hz h,?_⟩
    field_simp
  iia12 := by
    intro x y z hx hy hz
    have h : 0<x+y+z := by linarith
    field_simp [h.ne',hy.ne']
  iia23 := by
    intro x y z hx hy hz
    have h : 0<x+y+z := by linarith
    field_simp [h.ne',hz.ne']
  iia13 := by
    intro x y z hx hy hz
    have h : 0<x+y+z := by linarith
    field_simp [h.ne',hz.ne']
  homogeneous := by intro x y t hx hy ht; field_simp [hy.ne',ht.ne']; ring

theorem concrete : model.p1 2 3 5=1/5 ∧ model.odds 2 3=2/3 := by norm_num [model]

#print axioms cocycle
#print axioms ratio
#print axioms multiplicative
#print axioms powerLaw
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0951_1000.N0977
