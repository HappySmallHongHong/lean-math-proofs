import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Hunter–Konieczny basic inconsistency measure postulates (finite-valued).
Source: Thimm, "Inconsistency Measurement", §2, https://colonyofmalice.de/pub/2019/Thimm_2019d.pdf#page=4
Finite sets of formulas interpreted by a Boolean satisfaction relation; prove
the binary inconsistency indicator satisfies the four named postulates.
-/
namespace LeanMathProofs.Range0601_0650.N0604
variable {F W : Type*}
def sat (E : F → W → Prop) (s : Finset F) : Prop :=
  ∃ w, ∀ f ∈ s, E f w

def minimal (E : F → W → Prop) (s : Finset F) : Prop :=
  ¬ sat E s ∧ ∀ t ⊂ s, sat E t

def free (E : F → W → Prop) (s : Finset F) (a : F) : Prop :=
  ∀ t ⊆ s, minimal E t → a ∉ t

theorem subsetSat (E : F → W → Prop) {s t : Finset F} (h : s ⊆ t) (ht : sat E t) :
    sat E s := by
  obtain ⟨w, hw⟩ := ht
  exact ⟨w, fun f hf => hw f (h hf)⟩

theorem hasMinimal (E : F → W → Prop) (s : Finset F) (h : ¬ sat E s) :
    ∃ t ⊆ s, minimal E t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hm : ∀ t ⊂ s, sat E t
    · exact ⟨s, Finset.Subset.rfl, h, hm⟩
    · push_neg at hm
      obtain ⟨t, ht, hn⟩ := hm
      obtain ⟨u, hu, hmin⟩ := ih t ht hn
      exact ⟨u, hu.trans (Finset.ssubset_iff_subset_ne.mp ht).1, hmin⟩

variable [DecidableEq F]

structure Basic (E : F → W → Prop) where
  val : Finset F → ℝ
  nonneg : ∀ s, 0 ≤ val s
  consistent : ∀ s, val s = 0 ↔ sat E s
  mono : ∀ s t, s ⊆ t → val s ≤ val t
  freeInvariant : ∀ s a, free E (insert a s) a → val (insert a s) = val s
  dominance : ∀ s a b, (∃ w, E a w) → (∀ w, E a w → E b w) →
      val (insert b s) ≤ val (insert a s)

theorem freeSat (E : F → W → Prop) (s : Finset F) (a : F)
    (hf : free E (insert a s) a) : sat E (insert a s) ↔ sat E s := by
  refine ⟨subsetSat E (Finset.subset_insert _ _) , ?_⟩
  intro hs
  by_contra hn
  obtain ⟨t, ht, hmin⟩ := hasMinimal E _ hn
  apply hmin.1
  apply subsetSat E (t := s) _ hs
  intro f hmem
  have h := Finset.mem_insert.mp (ht hmem)
  rcases h with he | h
  · subst f
    exact (hf t ht hmin hmem).elim
  · exact h

noncomputable def indicator (E : F → W → Prop) (s : Finset F) : ℝ := by
  classical
  exact if sat E s then 0 else 1

noncomputable def model (E : F → W → Prop) : Basic E := by
  classical
  refine ⟨indicator E, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; unfold indicator; split <;> norm_num
  · intro s; unfold indicator; by_cases h : sat E s <;> simp [h]
  · intro s t h
    unfold indicator
    by_cases ht : sat E t
    · simp [ht, subsetSat E h ht]
    · simp [ht]; split <;> norm_num
  · intro s a hf
    unfold indicator
    rw [freeSat E s a hf]
  · intro s a b _ hab
    unfold indicator
    by_cases ha : sat E (insert a s)
    · obtain ⟨w,hw⟩ := ha
      have hb : sat E (insert b s) := by
        refine ⟨w, ?_⟩
        intro f hf
        rcases Finset.mem_insert.mp hf with h | h
        · subst f; exact hab _ (hw a (Finset.mem_insert_self _ _))
        · exact hw f (Finset.mem_insert_of_mem h)
      simp [hb]; split <;> norm_num
    · simp [ha]; split <;> norm_num

theorem concrete : (model (fun a w : Bool => a = w)).val {false,true} = 1 ∧
    (model (fun a w : Bool => a = w)).val {false} = 0 := by
  classical
  change indicator (fun a w : Bool => a = w) {false,true} = 1 ∧ indicator (fun a w : Bool => a = w) {false} = 0
  constructor
  · have h : ¬ sat (fun a w : Bool => a = w) {false,true} := by
      unfold sat; decide
    simp [indicator,h]
  · have h : sat (fun a w : Bool => a = w) {false} := by
      unfold sat; decide
    simp [indicator,h]
#print axioms hasMinimal
#print axioms freeSat
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0601_0650.N0604
