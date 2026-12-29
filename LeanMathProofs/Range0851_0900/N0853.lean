import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation
/-! Neumaier, Rectagraphs, diagrams, and Suzuki's sporadic simple group,
Annals Discrete Math. 15 (1982), 305–318,
https://arnold-neumaier.at/scan/19.pdf .
Connected, triangle-free simple graph with every 2-path in a unique
quadrangle: the unique other common neighbor is an equivalent formulation.
Adjacent neighborhoods are matched by the other corner of the square.
-/
namespace LeanMathProofs.Range0851_0900.N0853
variable {V : Type*} (A : V → V → Prop)

structure IsRectagraph : Prop where
  nonempty : Nonempty V
  symm : ∀ x y, A x y → A y x
  loopless : ∀ x, ¬ A x x
  connected : ∀ x y, Relation.ReflTransGen A x y
  triangle_free : ∀ x y z, A x y → A y z → ¬ A x z
  other : ∀ x y z, x≠z → A x y → A y z →
    ∃ w, w≠y ∧ A x w ∧ A w z ∧
      ∀ v, v≠y → A x v → A v z → v=w

variable [Fintype V] [DecidableEq V] [DecidableRel A]
def nbr (x : V) := Finset.univ.filter (A x)

theorem adjacent_degree (h : IsRectagraph A) {u v : V} (huv : A u v) :
    (nbr A u).card=(nbr A v).card := by
  classical
  let S := (nbr A u).erase v
  let T := (nbr A v).erase u
  have hvu := h.symm u v huv
  have step (x : V) (hx : x∈S) : ∃ y, y∈T ∧ A y x ∧
      ∀ z, z∈T → A z x → z=y := by
    have hx' : x≠v ∧ A u x := by simpa [S,nbr] using hx
    obtain ⟨y,hy,hyv,hyx,huq⟩ := h.other v u x hx'.1.symm hvu hx'.2
    refine ⟨y,by simp [T,nbr,hy,hyv],hyx,?_⟩
    intro z hz hzx
    have hz' : z≠u ∧ A v z := by simpa [T,nbr] using hz
    exact huq z hz'.1 hz'.2 hzx
  have back (y : V) (hy : y∈T) : ∃ x, x∈S ∧ A x y ∧
      ∀ z, z∈S → A z y → z=x := by
    have hy' : y≠u ∧ A v y := by simpa [T,nbr] using hy
    obtain ⟨x,hx,hxu,hxy,huq⟩ := h.other u v y hy'.1.symm huv hy'.2
    refine ⟨x,by simp [S,nbr,hx,hxu],hxy,?_⟩
    intro z hz hzy
    have hz' : z≠v ∧ A u z := by simpa [S,nbr] using hz
    exact huq z hz'.1 hz'.2 hzy
  let f (x : V) (hx : x∈S) := Classical.choose (step x hx)
  have spec (x : V) (hx : x∈S) := Classical.choose_spec (step x hx)
  have hcard : S.card=T.card := by
    apply Finset.card_bij f
    · intro x hx
      exact (spec x hx).1
    · intro x hx z hz he
      obtain ⟨a,_,_,huq⟩ := back (f x hx) (spec x hx).1
      have hxa := huq x hx (h.symm _ _ (spec x hx).2.1)
      have hza := huq z hz (h.symm _ _ (he.symm ▸ (spec z hz).2.1))
      exact hxa.trans hza.symm
    · intro y hy
      obtain ⟨x,hx,hxy,_⟩ := back y hy
      exact ⟨x,hx,((spec x hx).2.2 y hy (h.symm _ _ hxy)).symm⟩
  have hv : v∈nbr A u := by simp [nbr,huv]
  have hu : u∈nbr A v := by simp [nbr,hvu]
  have hcs := Finset.card_erase_of_mem hv
  have hct := Finset.card_erase_of_mem hu
  change S.card = _ at hcs
  change T.card = _ at hct
  have hpos1 := Finset.card_pos.mpr ⟨v,hv⟩
  have hpos2 := Finset.card_pos.mpr ⟨u,hu⟩
  omega

theorem regular (h : IsRectagraph A) (u v : V) : (nbr A u).card=(nbr A v).card := by
  induction h.connected u v with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (adjacent_degree A h hab)

-- 3-cube: adjacent binary words differ in exactly one bit.
def cube (p q : Fin 8) : Prop :=
  (p.val ^^^ q.val)=1 ∨ (p.val ^^^ q.val)=2 ∨ (p.val ^^^ q.val)=4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
theorem model : IsRectagraph cube where
  nonempty := ⟨0⟩
  symm := by unfold cube; decide
  loopless := by unfold cube; decide
  connected := by
    have h : ∀ p q : Fin 8, p=q ∨ cube p q ∨
        (∃ r, cube p r ∧ cube r q) ∨
        (∃ r s, cube p r ∧ cube r s ∧ cube s q) := by unfold cube; decide
    intro p q
    rcases h p q with rfl|hpq|⟨r,hpr,hrq⟩|⟨r,s,hpr,hrs,hsq⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hpq
    · exact .tail (.single hpr) hrq
    · exact .tail (.tail (.single hpr) hrs) hsq
  triangle_free := by unfold cube; decide
  other := by unfold cube; decide
#print axioms adjacent_degree
#print axioms regular
#print axioms model
end LeanMathProofs.Range0851_0900.N0853
