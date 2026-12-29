import Mathlib
namespace LeanMathProofs.Range1701_1750.N1702
/- Dombi t-norm, original generator formula as reprinted in Koam et al.
(2024) Definition 7. Exact positive-parameter interior domain,
generator additivity gives closure, commutativity and associativity. -/
noncomputable def gen (b x : ℝ) : ℝ := ((1-x)/x)^b
noncomputable def tnorm (b x y : ℝ) : ℝ := 1/(1+(gen b x+gen b y)^(1/b))

theorem gen_pos (b x : ℝ) (hx : 0<x) (hx' : x<1) : 0 < gen b x := by
  unfold gen
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hx') hx) _

theorem tnorm_interior (b x y : ℝ) (hx : 0<x) (hx' : x<1)
    (hy : 0<y) (hy' : y<1) :
    0<tnorm b x y ∧ tnorm b x y<1 := by
  have h : 0<gen b x+gen b y := add_pos (gen_pos b x hx hx') (gen_pos b y hy hy')
  have hp : 0<(gen b x+gen b y)^(1/b) := Real.rpow_pos_of_pos h _
  unfold tnorm
  constructor
  · positivity
  · exact (div_lt_iff₀ (by positivity : 0<1+(gen b x+gen b y)^(1/b))).mpr (by linarith)

theorem generator_additive (b x y : ℝ) (hb : 0<b)
    (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1) :
    gen b (tnorm b x y) = gen b x+gen b y := by
  have h : 0<gen b x+gen b y := add_pos (gen_pos b x hx hx') (gen_pos b y hy hy')
  have hp : 0<(gen b x+gen b y)^(1/b) := Real.rpow_pos_of_pos h _
  have hh : (1-tnorm b x y)/(tnorm b x y)=(gen b x+gen b y)^(1/b) := by
    unfold tnorm
    field_simp
  unfold gen at ⊢
  -- Rewrite only the outer odds expression.
  change ((1-tnorm b x y)/(tnorm b x y))^b = gen b x+gen b y
  rw [hh, ← Real.rpow_mul h.le, one_div_mul_cancel (ne_of_gt hb), Real.rpow_one]

theorem generator_injective (b x y : ℝ) (hb : 0<b)
    (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1)
    (h : gen b x=gen b y) : x=y := by
  unfold gen at h
  have h' := (Real.rpow_left_inj (div_nonneg (sub_nonneg.mpr hx'.le) hx.le)
    (div_nonneg (sub_nonneg.mpr hy'.le) hy.le) (ne_of_gt hb)).mp h
  field_simp at h'
  nlinarith

theorem tnorm_comm (b x y : ℝ) : tnorm b x y=tnorm b y x := by
  unfold tnorm
  rw [add_comm (gen b x)]

theorem tnorm_assoc (b x y z : ℝ) (hb : 0<b)
    (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1)
    (hz : 0<z) (hz' : z<1) :
    tnorm b (tnorm b x y) z=tnorm b x (tnorm b y z) := by
  have hxy := tnorm_interior b x y hx hx' hy hy'
  have hyz := tnorm_interior b y z hy hy' hz hz'
  have hl := tnorm_interior b (tnorm b x y) z hxy.1 hxy.2 hz hz'
  have hr := tnorm_interior b x (tnorm b y z) hx hx' hyz.1 hyz.2
  apply generator_injective b _ _ hb hl.1 hl.2 hr.1 hr.2
  rw [generator_additive b _ _ hb hxy.1 hxy.2 hz hz',
    generator_additive b _ _ hb hx hx' hyz.1 hyz.2,
    generator_additive b x y hb hx hx' hy hy',
    generator_additive b y z hb hy hy' hz hz']
  ring

#print axioms gen_pos
#print axioms tnorm_interior
#print axioms generator_additive
#print axioms generator_injective
#print axioms tnorm_comm
#print axioms tnorm_assoc
end LeanMathProofs.Range1701_1750.N1702
