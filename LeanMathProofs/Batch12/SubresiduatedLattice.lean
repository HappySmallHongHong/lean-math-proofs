import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
namespace Lean60.Batch12.SubresiduatedLattice
/-- Relative residual with respect to a bounded sublattice, definition in
On subreducts of subresiduated lattices and logic, https://arxiv.org/abs/2211.02963. -/
structure Laws (α : Type*) [DistribLattice α] [BoundedOrder α] where
  D : Set α
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem : ∀ {a b}, a∈D → b∈D → a⊓b∈D
  sup_mem : ∀ {a b}, a∈D → b∈D → a⊔b∈D
  imp : α → α → α
  imp_mem : ∀ a b, imp a b∈D
  residual : ∀ a b d, d∈D → (d ⊓ a ≤ b ↔ d ≤ imp a b)
variable {α : Type*} [DistribLattice α] [BoundedOrder α]
theorem fixed_sublattice (L : Laws α) (a : α) : a∈L.D ↔ L.imp ⊤ a=a := by
  constructor
  · intro ha
    have h1 := (L.residual ⊤ a (L.imp ⊤ a) (L.imp_mem _ _)).mpr le_rfl
    have h2 := (L.residual ⊤ a a ha).mp (by simp)
    exact le_antisymm (by simpa using h1) h2
  · intro h
    rw [←h]
    exact L.imp_mem _ _
theorem imp_top_iff (L : Laws α) (a b : α) : L.imp a b=⊤ ↔ a≤b := by
  have he := L.residual a b ⊤ L.top_mem
  simpa [top_le_iff] using he.symm
theorem meet_preserving (L : Laws α) (a b c : α) :
    L.imp a (b⊓c)=L.imp a b⊓L.imp a c := by
  let u := L.imp a (b⊓c)
  let v := L.imp a b⊓L.imp a c
  have hu : u∈L.D := L.imp_mem _ _
  have hv : v∈L.D := L.inf_mem (L.imp_mem _ _) (L.imp_mem _ _)
  have h1 : u⊓a≤b⊓c := (L.residual _ _ _ hu).mpr le_rfl
  have hvb : v≤L.imp a b := inf_le_left
  have hvc : v≤L.imp a c := inf_le_right
  have h2 : v⊓a≤b⊓c :=
    le_inf ((L.residual _ _ _ hv).mpr hvb) ((L.residual _ _ _ hv).mpr hvc)
  exact le_antisymm
    (le_inf ((L.residual _ _ _ hu).mp (h1.trans inf_le_left))
      ((L.residual _ _ _ hu).mp (h1.trans inf_le_right)))
    ((L.residual _ _ _ hv).mp h2)
/-- All six identities of the equivalent equational presentation (Definition 2.1). -/
theorem source_equations (L : Laws α) (x y z : α) :
    L.imp x x = ⊤ ∧
    L.imp x y ≤ L.imp z (L.imp x y) ∧
    x ⊓ L.imp x y ≤ y ∧
    L.imp z (x⊓y)=L.imp z x⊓L.imp z y ∧
    L.imp (x⊔y) z=L.imp x z⊓L.imp y z ∧
    L.imp x y⊓L.imp y z ≤ L.imp x z := by
  refine ⟨(imp_top_iff L x x).mpr le_rfl,?_,?_,meet_preserving L z x y,?_,?_⟩
  · exact (L.residual _ _ _ (L.imp_mem _ _)).mp inf_le_left
  · rw [inf_comm]
    exact (L.residual _ _ _ (L.imp_mem _ _)).mpr le_rfl
  · let u := L.imp (x⊔y) z
    let v := L.imp x z⊓L.imp y z
    have hu : u∈L.D := L.imp_mem _ _
    have hv : v∈L.D := L.inf_mem (L.imp_mem _ _) (L.imp_mem _ _)
    have hh : u⊓(x⊔y)≤z := (L.residual _ _ _ hu).mpr le_rfl
    have hx : u⊓x≤z := (inf_le_inf_left u le_sup_left).trans hh
    have hy : u⊓y≤z := (inf_le_inf_left u le_sup_right).trans hh
    have hx' : v⊓x≤z := (L.residual _ _ _ hv).mpr inf_le_left
    have hy' : v⊓y≤z := (L.residual _ _ _ hv).mpr inf_le_right
    have hh' : v⊓(x⊔y)≤z := by rw [inf_sup_left]; exact sup_le hx' hy'
    exact le_antisymm (le_inf ((L.residual _ _ _ hu).mp hx) ((L.residual _ _ _ hu).mp hy))
      ((L.residual _ _ _ hv).mp hh')
  · let u := L.imp x y⊓L.imp y z
    have hu : u∈L.D := L.inf_mem (L.imp_mem _ _) (L.imp_mem _ _)
    have hxy : u⊓x≤y := (L.residual _ _ _ hu).mpr inf_le_left
    have hyz : u⊓y≤z := (L.residual _ _ _ hu).mpr inf_le_right
    have h : u⊓x≤u⊓y := le_inf inf_le_left hxy
    exact (L.residual _ _ _ hu).mp (h.trans hyz)
noncomputable def model : Laws (Fin 3) where
  D := {x | x=⊥ ∨ x=⊤}
  bot_mem := Or.inl rfl
  top_mem := Or.inr rfl
  inf_mem := by
    intro a b ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  sup_mem := by
    intro a b ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  imp a b := if a≤b then ⊤ else ⊥
  imp_mem := by intro a b; split <;> simp
  residual := by
    intro a b d hd
    rcases hd with rfl|rfl
    · simp
    · by_cases h : a≤b <;> simp [h]
theorem model_proper : (1:Fin 3)∉model.D ∧ (1:Fin 3) ≠ ⊥ ∧ (1:Fin 3) ≠ ⊤ := by
  change ¬ ((1:Fin 3)=⊥ ∨ (1:Fin 3)=⊤) ∧ (1:Fin 3)≠⊥ ∧ (1:Fin 3)≠⊤
  decide
#print axioms fixed_sublattice
#print axioms meet_preserving
#print axioms source_equations
#print axioms model
#print axioms model_proper
end Lean60.Batch12.SubresiduatedLattice
