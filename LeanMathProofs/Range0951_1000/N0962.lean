import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Proportional bargaining: Kalai (1977), as restated in Carvalho,
Proportional Bargaining Solutions, Strictly Comprehensive Sets and the
Axiom of Continuity, §§1–2, source axioms 1,2,4,6a and strong rationality.
https://repositorio.iscte-iul.pt/server/api/core/bitstreams/512bae81-1e70-4fce-adcb-fe1f90416105/content#page=4 .
Two-agent normalized disagreement, downward comprehensive nonnegative
feasible sets admitting a positive point and maximum on all positive rays
(the latter follows from compactness in the source). We prove the ray
model verifies Pareto, homogeneity, strong monotonicity, IIA, rationality.
Not a proof of the source's characterization of all bargaining rules. -/
namespace LeanMathProofs.Range0951_1000.N0962
abbrev Point := ℝ×ℝ
def Below (x y : Point) := x.1≤y.1 ∧ x.2≤y.2
def Strict (x y : Point) := x.1<y.1 ∧ x.2<y.2
def sm (a : ℝ) (p : Point) : Point := (a*p.1,a*p.2)
def positive (p : Point) := 0<p.1 ∧ 0<p.2

structure Feasible where
  mem : Point→Prop
  nonnegative : ∀ x, mem x→0≤x.1 ∧ 0≤x.2
  comprehensive : ∀ x y, mem y→0≤x.1→0≤x.2→Below x y→mem x
  interior : ∃ x, mem x ∧ positive x
  maximum : ∀ p, positive p→∃ t : ℝ, 0≤t ∧ mem (sm t p) ∧
     ∀ s : ℝ, 0≤s→mem (sm s p)→s≤t

def incl (S T : Feasible) := ∀ x,S.mem x→T.mem x
def scaled (S T : Feasible) (a : ℝ) := ∀ x,T.mem x↔∃ y,S.mem y ∧ sm a y=x

structure Rule where
  solve : Feasible→Point
  admissible : ∀ S : Feasible, S.mem (solve S)
  rational : ∀ S : Feasible, positive (solve S)
  pareto : ∀ (S : Feasible) y,S.mem y→¬Strict (solve S) y
  monotone : ∀ S T, incl S T→Below (solve S) (solve T)
  IIA : ∀ S T, incl S T→S.mem (solve T)→solve S=solve T
  homogeneous : ∀ S T a,0<a→scaled S T a→solve T=sm a (solve S)

noncomputable def ray (S : Feasible) (p : Point) (hp : positive p) :=
  Classical.choose (S.maximum p hp)
theorem raySpec (S : Feasible) (p : Point) (hp : positive p) :
    0≤ray S p hp ∧ S.mem (sm (ray S p hp) p) ∧
    ∀ s : ℝ, 0≤s→S.mem (sm s p)→s≤ray S p hp :=
  Classical.choose_spec (S.maximum p hp)

theorem rayPositive (S : Feasible) (p : Point) (hp : positive p) : 0<ray S p hp := by
  obtain ⟨y,hy,hypos⟩ := S.interior
  let t := min (y.1/p.1) (y.2/p.2)
  have ht : 0<t := lt_min (div_pos hypos.1 hp.1) (div_pos hypos.2 hp.2)
  have hmem : S.mem (sm t p) := S.comprehensive _ _ hy (mul_nonneg ht.le hp.1.le)
    (mul_nonneg ht.le hp.2.le) ⟨(le_div_iff₀ hp.1).mp (min_le_left _ _),
      (le_div_iff₀ hp.2).mp (min_le_right _ _)⟩
  exact lt_of_lt_of_le ht ((raySpec S p hp).2.2 t ht.le hmem)

theorem rayMonotone (S T : Feasible) (h : incl S T) (p : Point) (hp : positive p) :
    ray S p hp≤ray T p hp :=
  (raySpec T p hp).2.2 _ (raySpec S p hp).1 (h _ (raySpec S p hp).2.1)

theorem rayIIA (S T : Feasible) (h : incl S T) (p : Point) (hp : positive p)
    (hm : S.mem (sm (ray T p hp) p)) : ray S p hp=ray T p hp :=
  le_antisymm (rayMonotone S T h p hp) ((raySpec S p hp).2.2 _ (raySpec T p hp).1 hm)

theorem rayHomogeneous (S T : Feasible) (p : Point) (hp : positive p) (a : ℝ)
    (ha : 0<a) (h : scaled S T a) : ray T p hp=a*ray S p hp := by
  have h1 : T.mem (sm (a*ray S p hp) p) := (h _).2
    ⟨sm (ray S p hp) p, (raySpec S p hp).2.1,by simp [sm,mul_assoc]⟩
  have hlow := (raySpec T p hp).2.2 _ (mul_nonneg ha.le (raySpec S p hp).1) h1
  obtain ⟨y,hy,he⟩ := (h _).1 (raySpec T p hp).2.1
  have hye : y=sm (ray T p hp/a) p := by
    apply Prod.ext
    · have hh := congrArg Prod.fst he
      simp only [sm] at hh ⊢
      -- rewrite divided multiplication directly instead
      field_simp [ha.ne']
      nlinarith
    · have hh := congrArg Prod.snd he
      simp only [sm] at hh ⊢
      field_simp [ha.ne']
      nlinarith
  rw [hye] at hy
  have hup := (raySpec S p hp).2.2 _ (div_nonneg (raySpec T p hp).1 ha.le) hy
  exact le_antisymm (by nlinarith [(div_le_iff₀ ha).mp hup]) hlow

noncomputable def model (p : Point) (hp : positive p) : Rule where
  solve S := sm (ray S p hp) p
  admissible := fun S=>(raySpec S p hp).2.1
  rational := by intro S; exact ⟨mul_pos (rayPositive S p hp) hp.1,mul_pos (rayPositive S p hp) hp.2⟩
  pareto := by
    intro S y hy ht
    let t := min (y.1/p.1) (y.2/p.2)
    have hgt : ray S p hp<t := lt_min ((lt_div_iff₀ hp.1).2 ht.1) ((lt_div_iff₀ hp.2).2 ht.2)
    have h0 : 0≤t := le_trans (raySpec S p hp).1 hgt.le
    have hm : S.mem (sm t p) := S.comprehensive _ _ hy (mul_nonneg h0 hp.1.le)
      (mul_nonneg h0 hp.2.le) ⟨(le_div_iff₀ hp.1).mp (min_le_left _ _),(le_div_iff₀ hp.2).mp (min_le_right _ _)⟩
    exact (not_lt_of_ge ((raySpec S p hp).2.2 _ h0 hm)) hgt
  monotone := by
    intro S T h
    exact ⟨mul_le_mul_of_nonneg_right (rayMonotone S T h p hp) hp.1.le,
      mul_le_mul_of_nonneg_right (rayMonotone S T h p hp) hp.2.le⟩
  IIA := by intro S T h hm; rw [rayIIA S T h p hp hm]
  homogeneous := by intro S T a ha h; rw [rayHomogeneous S T p hp a ha h]; simp [sm,mul_assoc]

def triangle (b : ℝ) (hb : 0<b) : Feasible where
  mem x := 0≤x.1 ∧ 0≤x.2 ∧ x.1+x.2≤b
  nonnegative := fun _ h=>⟨h.1,h.2.1⟩
  comprehensive := by intro x y h h1 h2 hh; exact ⟨h1,h2,by linarith [h.2.2,hh.1,hh.2]⟩
  interior := ⟨(b/2,b/2),⟨by linarith,by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  maximum := by
    intro p hp
    have hs : 0<p.1+p.2 := add_pos hp.1 hp.2
    have ht : 0≤b/(p.1+p.2) := (div_pos hb hs).le
    have he : b/(p.1+p.2)*(p.1+p.2)=b := by field_simp [hs.ne']
    refine ⟨b/(p.1+p.2),ht,⟨mul_nonneg ht hp.1.le,mul_nonneg ht hp.2.le,?_⟩,?_⟩
    · dsimp [sm]; nlinarith
    · intro s h0 hm
      apply (le_div_iff₀ hs).2
      have h := hm.2.2
      dsimp [sm] at h
      nlinarith

theorem triangleRay (b : ℝ) (hb : 0<b) (p : Point) (hp : positive p) :
    ray (triangle b hb) p hp=b/(p.1+p.2) := by
  have hpos := add_pos hp.1 hp.2
  have hm := (raySpec (triangle b hb) p hp).2.1
  have hup : ray (triangle b hb) p hp≤b/(p.1+p.2) := by
    apply (le_div_iff₀ hpos).2
    have hh := hm.2.2
    dsimp [sm] at hh
    nlinarith
  have h0 := (div_pos hb hpos).le
  have he : b/(p.1+p.2)*(p.1+p.2)=b := by field_simp [hpos.ne']
  have hlo := (raySpec (triangle b hb) p hp).2.2 _ h0
    ⟨mul_nonneg h0 hp.1.le,mul_nonneg h0 hp.2.le,by dsimp [sm]; nlinarith⟩
  exact le_antisymm hup hlo

theorem concrete : (model (1,2) (by norm_num [positive])).solve (triangle 6 (by norm_num)) = (2,4) := by
  change sm (ray (triangle 6 (by norm_num)) (1,2) (by norm_num [positive])) (1,2) = _
  rw [triangleRay]
  norm_num [sm]

#print axioms rayPositive
#print axioms rayMonotone
#print axioms rayIIA
#print axioms rayHomogeneous
#print axioms model
#print axioms triangle
#print axioms triangleRay
#print axioms concrete
end LeanMathProofs.Range0951_1000.N0962
