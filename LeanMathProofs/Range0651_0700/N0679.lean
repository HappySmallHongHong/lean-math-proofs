import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Weitzman, On Diversity, QJE 107(2), 363–405 (1992).
https://ricottalab.com/wp-content/uploads/2015/10/weitzman-1992.pdf
Original recursive diversity measure with singleton score 0;
empty score also 0 by convention. Nearest-neighbor minima and maxima
expressed using attainment and inequalities, so no arbitrary tie breaking. -/
namespace LeanMathProofs.Range0651_0700.N0679
structure Distance (X : Type*) where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  self : ∀ x, d x x = 0

variable {X : Type*} [DecidableEq X]
def nearest (d : Distance X) (s : Finset X) (x : X) (r : ℝ) : Prop :=
  (∃ y ∈ s.erase x, d.d x y = r) ∧ ∀ y ∈ s.erase x, r ≤ d.d x y
structure Score (d : Distance X) where
  v : Finset X → ℝ
  base : ∀ s, s.card ≤ 1 → v s = 0
  bound : ∀ s, 1 < s.card → ∀ x ∈ s, ∀ r, nearest d s x r → v (s.erase x) + r ≤ v s
  attain : ∀ s, 1 < s.card → ∃ x ∈ s, ∃ r, nearest d s x r ∧ v s = v (s.erase x) + r

theorem unique {d : Distance X} (u v : Score d) (s : Finset X) : u.v s = v.v s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : 1 < s.card
    · obtain ⟨x,hx,r,hr,he⟩ := u.attain s h
      obtain ⟨y,hy,t,ht,hf⟩ := v.attain s h
      have bx := v.bound s h x hx r hr
      have by' := u.bound s h y hy t ht
      rw [ih _ (Finset.erase_ssubset hx)] at he
      rw [← ih _ (Finset.erase_ssubset hy)] at hf
      exact le_antisymm (by linarith) (by linarith)
    · rw [u.base s (by omega), v.base s (by omega)]

def equidistant : Distance X where
  d x y := if x = y then 0 else 1
  nonneg x y := by split <;> norm_num
  symm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  self x := by simp

theorem nearest_one (s : Finset X) (x : X) (hx : x ∈ s) (h : 1 < s.card) :
    nearest (equidistant : Distance X) s x 1 := by
  have hc := Finset.card_erase_of_mem hx
  have hn : (s.erase x).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := hn
  refine ⟨⟨y,hy,?_⟩,?_⟩
  · simp [equidistant, Ne.symm (Finset.mem_erase.mp hy).1]
  · intro z hz
    simp [equidistant, Ne.symm (Finset.mem_erase.mp hz).1]

theorem nearest_unique (d : Distance X) (s : Finset X) (x : X) (r t : ℝ)
    (hr : nearest d s x r) (ht : nearest d s x t) : r = t := by
  obtain ⟨⟨y,hy,ey⟩,br⟩ := hr
  obtain ⟨⟨z,hz,ez⟩,bt⟩ := ht
  exact le_antisymm (by simpa [ez] using br z hz) (by simpa [ey] using bt y hy)

noncomputable def model : Score (equidistant : Distance X) where
  v s := (s.card - 1 : ℕ)
  base s h := by
    have hc : s.card - 1 = 0 := by omega
    simp [hc]
  bound s h x hx r hr := by
    have er := nearest_unique _ _ _ _ _ hr (nearest_one s x hx h)
    have hc := Finset.card_erase_of_mem hx
    have hc' : (s.erase x).card - 1 + 1 = s.card - 1 := by omega
    rw [er, ← hc']
    simp
  attain s h := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    refine ⟨x,hx,1,nearest_one s x hx h,?_⟩
    have hc := Finset.card_erase_of_mem hx
    have hc' : (s.erase x).card - 1 + 1 = s.card - 1 := by omega
    rw [← hc']
    simp

theorem concrete : (model : Score (equidistant : Distance (Fin 3))).v Finset.univ = 2 := by
  simp [model]
#print axioms unique
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0651_0700.N0679
