import Mathlib.Tactic
/-! Tijs, Bounds for the core of a game and the τ-value (1981),
quasi-balanced TU games, definition of utopia and minimum-rights
vectors. Exact three-player model with v(∅)=0. τ is the efficient
convex combination of the minimum-rights and utopia vectors. -/
namespace LeanMathProofs.Range1251_1300.N1276
structure Game where
  v1 : ℝ
  v2 : ℝ
  v3 : ℝ
  v12 : ℝ
  v13 : ℝ
  v23 : ℝ
  grand : ℝ

noncomputable def u₁ (G : Game) := G.grand-G.v23
noncomputable def u₂ (G : Game) := G.grand-G.v13
noncomputable def u₃ (G : Game) := G.grand-G.v12
noncomputable def m₁ (G : Game) :=
  max (max G.v1 (G.v12-u₂ G)) (max (G.v13-u₃ G) (G.grand-u₂ G-u₃ G))
noncomputable def m₂ (G : Game) :=
  max (max G.v2 (G.v12-u₁ G)) (max (G.v23-u₃ G) (G.grand-u₁ G-u₃ G))
noncomputable def m₃ (G : Game) :=
  max (max G.v3 (G.v13-u₁ G)) (max (G.v23-u₂ G) (G.grand-u₁ G-u₂ G))
noncomputable def M (G : Game) := u₁ G+u₂ G+u₃ G
noncomputable def m (G : Game) := m₁ G+m₂ G+m₃ G

def QB (G : Game) :=
  m₁ G≤u₁ G ∧ m₂ G≤u₂ G ∧ m₃ G≤u₃ G ∧ m G≤G.grand ∧ G.grand≤M G
noncomputable def theta (G : Game) := (G.grand-m G)/(M G-m G)
noncomputable def coord (l u t : ℝ) := l+t*(u-l)

theorem theta_bounds {G : Game} (h : QB G) (hp : m G<M G) :
    0≤theta G ∧ theta G≤1 := by
  unfold theta
  exact ⟨div_nonneg (sub_nonneg.mpr h.2.2.2.1) (sub_nonneg.mpr hp.le),
    (div_le_iff₀ (sub_pos.mpr hp)).2 (by linarith [h.2.2.2.2])⟩

theorem efficient_unique {G : Game} (hp : m G<M G) (t : ℝ) :
    coord (m₁ G) (u₁ G) t + coord (m₂ G) (u₂ G) t +
      coord (m₃ G) (u₃ G) t=G.grand ↔ t=theta G := by
  have he : coord (m₁ G) (u₁ G) t + coord (m₂ G) (u₂ G) t +
      coord (m₃ G) (u₃ G) t = m G+t*(M G-m G) := by
    unfold coord m M; ring
  rw [he]
  constructor
  · intro hh
    apply (eq_div_iff (sub_pos.mpr hp).ne').2
    linarith
  · intro hh
    rw [hh]
    unfold theta
    rw [div_mul_cancel₀ _ (sub_pos.mpr hp).ne']
    ring

theorem coordinate_bounds {l u t : ℝ} (h : l≤u) (ht : 0≤t) (ht' : t≤1) :
    l≤coord l u t ∧ coord l u t≤u := by
  unfold coord
  constructor
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]

noncomputable def G₀ : Game := ⟨0,0,0,3,3,3,5⟩
theorem nontrivial_model : QB G₀ ∧ m G₀ < M G₀ ∧
    coord (m₁ G₀) (u₁ G₀) (theta G₀)=(5/3 : ℝ) := by
  norm_num [QB,G₀,m,M,m₁,m₂,m₃,u₁,u₂,u₃,theta,coord]
#print axioms theta_bounds
#print axioms efficient_unique
#print axioms coordinate_bounds
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1276
