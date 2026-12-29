import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
/-! Weakly modular connected simple graphs, Bandelt & Chepoi,
https://pageperso.lis-lab.fr/~victor.chepoi/survey_cm_bis.pdf#page=17 .
Graph distance is characterized by triangle and geodesic descent; the
triangle and quadrangle conditions are explicit. A triangle-free model
has adjacent vertices on different distance layers.
-/
namespace LeanMathProofs.Range0351_0400.N0382
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 1000000
structure WMG (V : Type) where
  nonempty : Nonempty V
  d : V → V → Nat
  sep : ∀ x y, d x y=0 ↔ x=y
  symm : ∀ x y, d x y=d y x
  tri : ∀ x y z, d x z ≤ d x y+d y z
  step : ∀ x y, x≠y → ∃ z, d x z=1 ∧ d x y=d z y+1
  TC : ∀ u v w, d v w=1 → d u v=d u w → 1 < d u v →
    ∃ x, d v x=1 ∧ d w x=1 ∧ d u x+1=d u v
  QC : ∀ u z v w, d v w=2 → d v z=1 → d w z=1 →
    d u v+1=d u z → d u w+1=d u z →
    ∃ x, d v x=1 ∧ d w x=1 ∧ d u x+2=d u z

variable {V : Type} (G : WMG V)
def triangleFree : Prop := ∀ u v w, G.d u v=1 → G.d v w=1 → G.d w u≠1

theorem layerChanging (h : triangleFree G) (u v w : V) (hvw : G.d v w=1) :
    G.d u v≠G.d u w := by
  intro he
  by_cases h1 : 1 < G.d u v
  · obtain ⟨x,hvx,hwx,_⟩ := G.TC u v w hvw he h1
    exact h v w x hvw hwx (by rw [G.symm]; exact hvx)
  · have hle : G.d u v≤1 := by omega
    by_cases hz : G.d u v=0
    · have hv := (G.sep u v).mp hz
      have hw := (G.sep u w).mp (he.symm.trans hz)
      rw [← hv,← hw,(G.sep u u).mpr rfl] at hvw
      contradiction
    · have hq : G.d u v=1 := by omega
      have hwu : G.d w u=1 := by rw [G.symm,← he,hq]
      exact h u v w hq hvw hwu

def dGrid (x y : Fin 4) : Nat :=
  (if x.val/2=y.val/2 then 0 else 1)+(if x.val%2=y.val%2 then 0 else 1)

def model : WMG (Fin 4) where
  nonempty := ⟨0⟩
  d := dGrid
  sep := by decide
  symm := by decide
  tri := by decide
  step := by decide
  TC := by decide
  QC := by
    intro u z v w hvw _ _ huv huw
    have hb : ∀ a b : Fin 4, dGrid a b ≤ 2 := by decide
    have hs : ∀ a b : Fin 4, dGrid a b=dGrid b a := by decide
    have ht : ∀ a b c : Fin 4, dGrid a c ≤ dGrid a b+dGrid b c := by decide
    have h := ht v u w
    rw [hs v u] at h
    have hz := hb u z
    refine ⟨u,?_,?_,?_⟩
    · rw [hs v u]; omega
    · rw [hs w u]; omega
    · have h' : dGrid u u=0 := by unfold dGrid; simp
      rw [h']; omega

theorem modelTriangleFree : triangleFree model := by
  unfold triangleFree
  change ∀ u v w : Fin 4, dGrid u v=1 → dGrid v w=1 → dGrid w u≠1
  decide

#print axioms layerChanging
#print axioms model
#print axioms modelTriangleFree
end LeanMathProofs.Range0351_0400.N0382
