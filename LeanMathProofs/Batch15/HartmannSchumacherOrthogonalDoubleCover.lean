import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
/-! Hartmann and Schumacher, Orthogonal double covers of general graphs,
J. Discrete Applied Mathematics 138 (2004), 107–116,
https://doi.org/10.1016/S0166-218X(03)00274-9, §1 complete-graph case.
Each unordered edge is in exactly two indexed pages and each pair of
distinct pages shares exactly one edge. The source's page-size conclusion
is proved by a bijection; star pages give an explicit universal model. -/
namespace HartmannSchumacherOrthogonalDoubleCover
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Edge (V : Type*) := {e : Finset V // e.card=2}

structure IsODC (pages : V → Finset (Edge V)) : Prop where
  twice : ∀ e, ∃ i j : V, i≠j ∧ e∈pages i ∧ e∈pages j ∧
    ∀ k, e∈pages k → k=i ∨ k=j
  orthogonal : ∀ i j : V, i≠j → ∃ e, e∈pages i ∧ e∈pages j ∧
    ∀ e', e'∈pages i → e'∈pages j → e'=e

omit [Fintype V] [DecidableEq V] in
theorem other_unique {pages : V → Finset (Edge V)} (h : IsODC pages)
    {i j k : V} {e : Edge V} (hij : i≠j) (hik : i≠k)
    (hi : e∈pages i) (hj : e∈pages j) (hk : e∈pages k) : j=k := by
  obtain ⟨a,b,_,_,_,hu⟩ := h.twice e
  rcases hu i hi with rfl|rfl <;> rcases hu j hj with rfl|rfl <;>
    rcases hu k hk with rfl|rfl <;> simp_all

theorem page_size {pages : V → Finset (Edge V)} (h : IsODC pages) (i : V) :
    (pages i).card=Fintype.card V-1 := by
  classical
  let S := Finset.univ.erase i
  have hne (j : V) (hj : j∈S) : i≠j := by
    exact (Finset.ne_of_mem_erase hj).symm
  let f (j : V) (hj : j∈S) := Classical.choose (h.orthogonal i j (hne j hj))
  have spec (j : V) (hj : j∈S) :
      f j hj ∈ pages i ∧ f j hj ∈ pages j ∧
      ∀ e', e'∈pages i → e'∈pages j → e'=f j hj :=
    Classical.choose_spec (h.orthogonal i j (hne j hj))
  have hcard : S.card=(pages i).card := by
    apply Finset.card_bij f
    · intro j hj
      exact (spec j hj).1
    · intro j hj k hk he
      exact other_unique h (hne j hj) (hne k hk) (spec j hj).1
        (spec j hj).2.1 (he.symm ▸ (spec k hk).2.1)
    · intro e he
      obtain ⟨a,b,hab,ha,hb,hu⟩ := h.twice e
      rcases hu i he with rfl|rfl
      · have hmem : b∈S := by simp [S,hab.symm]
        exact ⟨b,hmem,((spec b hmem).2.2 e he hb).symm⟩
      · have hmem : a∈S := by simp [S,hab]
        exact ⟨a,hmem,((spec a hmem).2.2 e he ha).symm⟩
  rw [← hcard,show S=Finset.univ.erase i by rfl,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]

def starPages (i : V) : Finset (Edge V) := Finset.univ.filter fun e => i∈e.val

theorem stars : IsODC (starPages (V:=V)) := by
  constructor
  · intro e
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp e.property
    refine ⟨a,b,hab,?_,?_,?_⟩ <;> simp [starPages,he]
  · intro i j hij
    let e : Edge V := ⟨{i,j},by simp [hij]⟩
    refine ⟨e,by simp [starPages,e],by simp [starPages,e],?_⟩
    intro e' hi hj
    apply Subtype.ext
    have hi' : i∈e'.val := by simpa [starPages] using hi
    have hj' : j∈e'.val := by simpa [starPages] using hj
    have hsub : ({i,j} : Finset V) ⊆ e'.val := by
      intro k hk
      simp at hk
      rcases hk with rfl|rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [e'.property]; simp [hij])).symm

theorem model : IsODC (starPages (V:=Fin 4)) := stars
theorem model_size : (starPages (V:=Fin 4) 0).card=3 := by
  rw [page_size model]
  decide
#print axioms page_size
#print axioms stars
#print axioms model
#print axioms model_size
end HartmannSchumacherOrthogonalDoubleCover
