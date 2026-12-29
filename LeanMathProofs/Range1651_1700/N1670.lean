import Mathlib
namespace LeanMathProofs.Range1651_1700.N1670
/- Chih and Scull, EJGTA 14(1) Proposition 2.2 spider decomposition.
A graph-homotopy step allows cross adjacency between either endpoint's
image under f or g. Updating vertices by a finite order preserves
homomorphism at each intermediate stage. Explicit relational interface. -/
def mix {V W : Type*} (f g : V → W) (S : V → Prop) [DecidablePred S] : V → W :=
  fun x => if S x then g x else f x

theorem mixed_homomorphism {V W : Type*} (R : V → V → Prop) (T : W → W → Prop)
    (f g : V → W) (S : V → Prop) [DecidablePred S]
    (hff : ∀ x y, R x y → T (f x) (f y))
    (hgg : ∀ x y, R x y → T (g x) (g y))
    (hfg : ∀ x y, R x y → T (f x) (g y))
    (hgf : ∀ x y, R x y → T (g x) (f y)) :
    ∀ x y, R x y → T (mix f g S x) (mix f g S y) := by
  intro x y hxy
  by_cases hx : S x <;> by_cases hy : S y <;>
    simp [mix,hx,hy,hff x y hxy,hgg x y hxy,hfg x y hxy,hgf x y hxy]

theorem one_vertex_step {V W : Type*} [DecidableEq V] (f g : V → W)
    (S : Finset V) (v x : V) (hx : x ≠ v) :
    mix f g (fun y => y ∈ insert v S) x = mix f g (fun y => y ∈ S) x := by
  simp [mix,hx]

theorem all_vertices_updated {V W : Type*} [Fintype V] [DecidableEq V] (f g : V → W) :
    mix f g (fun y => y ∈ (Finset.univ : Finset V)) = g := by
  funext x
  simp [mix]

def prefixMix {W : Type*} {n : ℕ} (f g : Fin n → W) (t : ℕ) : Fin n → W :=
  fun x => if x.val < t then g x else f x

theorem finite_spider_prefix {W : Type*} {n : ℕ}
    (R : Fin n → Fin n → Prop) (T : W → W → Prop) (f g : Fin n → W)
    (hff : ∀ x y, R x y → T (f x) (f y))
    (hgg : ∀ x y, R x y → T (g x) (g y))
    (hfg : ∀ x y, R x y → T (f x) (g y))
    (hgf : ∀ x y, R x y → T (g x) (f y)) :
    prefixMix f g 0 = f ∧ prefixMix f g n = g ∧
      (∀ t x y, R x y → T (prefixMix f g t x) (prefixMix f g t y)) ∧
      (∀ t x, x.val ≠ t → prefixMix f g (t+1) x = prefixMix f g t x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x
    simp [prefixMix]
  · funext x
    simp [prefixMix,x.isLt]
  · intro t x y hxy
    exact mixed_homomorphism R T f g (fun v => v.val<t) hff hgg hfg hgf x y hxy
  · intro t x hx
    have hh : x.val<t+1 ↔ x.val<t := by omega
    simp [prefixMix,hh]

#print axioms finite_spider_prefix
#print axioms mixed_homomorphism
#print axioms one_vertex_step
#print axioms all_vertices_updated
end LeanMathProofs.Range1651_1700.N1670
