import Mathlib.Tactic
/-! Arthur Holshouser and Harold Reiter, A Fraction Problem,
Mathematics Competitions 30(1), 2017, section 10 generalized Theorem 1, pp39–40.
https://www.wfnmc.org/Journal%202017%201.pdf#page=45
The positive integer coordinates may equivalently be encoded as natural numbers >0.
-/
namespace LeanMathProofs.Range1051_1100.N1089
def Feasible (f g : ℕ → ℝ) (a b : ℝ) (e d : ℕ) : Prop :=
  0<e ∧ 0<d ∧ a*f d<g e ∧ g e<b*f d

theorem feasible_ratio (f g : ℕ → ℝ) (a b : ℝ) (e d : ℕ)
    (hp : 0<f d) :
    Feasible f g a b e d ↔ 0<e ∧ 0<d ∧ a<g e/f d ∧ g e/f d<b := by
  unfold Feasible
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]

theorem component_min (f g : ℕ → ℝ) (a b : ℝ) (ha:0<a) (_hb:a<b)
    (hf:StrictMono f) (hg:StrictMono g)
    (e d : ℕ) (h:Feasible f g a b e d)
    (hd:∀ x y, Feasible f g a b x y → d≤y)
    (he:∀ x, Feasible f g a b x d → e≤x) :
    ∀ x y, Feasible f g a b x y → e≤x ∧ d≤y := by
  intro x y hxy
  have hdy := hd x y hxy
  refine ⟨?_,hdy⟩
  by_contra! hxe
  have h1 := hf.monotone hdy
  have h2 := hg hxe
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  have h4 : Feasible f g a b x d :=
    ⟨hxy.1,h.2.1,by linarith [hxy.2.2.1],by linarith [h.2.2.2]⟩
  exact (not_le_of_gt hxe) (he x h4)

theorem exists_component_min (f g : ℕ → ℝ) (a b : ℝ)
    (ha:0<a) (hb:a<b) (hf:StrictMono f) (hg:StrictMono g)
    (hex:∃ e d, Feasible f g a b e d) :
    ∃ e d, Feasible f g a b e d ∧
      ∀ x y, Feasible f g a b x y → e≤x ∧ d≤y := by
  classical
  have hD : ∃ d, ∃ e, Feasible f g a b e d := by
    obtain ⟨e,d,h⟩:=hex
    exact ⟨d,e,h⟩
  let d := Nat.find hD
  have he : ∃ e, Feasible f g a b e d := Nat.find_spec hD
  let e := Nat.find he
  have h : Feasible f g a b e d := Nat.find_spec he
  exact ⟨e,d,h,component_min f g a b ha hb hf hg e d h
    (fun x y hxy => Nat.find_min' hD ⟨x,hxy⟩)
    (fun x hx=>Nat.find_min' he hx)⟩

theorem unique_objective (f g : ℕ → ℝ) (a b : ℝ) (ha:0<a) (hb:a<b)
    (hf:StrictMono f) (hg:StrictMono g) (hex:∃ e d, Feasible f g a b e d)
    (F : ℕ → ℕ → ℝ)
    (hF : ∀ e d x y, e≤x → d≤y → (e<x ∨ d<y) → F e d<F x y) :
    ∃ e d, Feasible f g a b e d ∧
      (∀ x y, Feasible f g a b x y → e≤x ∧ d≤y) ∧
      ∀ x y, Feasible f g a b x y → (x≠e ∨ y≠d) → F e d<F x y := by
  obtain ⟨e,d,h,hm⟩:=exists_component_min f g a b ha hb hf hg hex
  refine ⟨e,d,h,hm,?_⟩
  intro x y hxy hne
  obtain ⟨hx,hy⟩:=hm x y hxy
  exact hF e d x y hx hy (by omega)
#print axioms feasible_ratio
#print axioms component_min
#print axioms exists_component_min
#print axioms unique_objective
end LeanMathProofs.Range1051_1100.N1089
