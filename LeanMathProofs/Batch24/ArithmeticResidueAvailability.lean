import Mathlib.Tactic
namespace Batch24.ArithmeticResidueAvailability
open scoped BigOperators
-- Pausinger, INTEGERS 26 (2026), A50 Lemmas 3–4: local recurrence for free/available counts.
-- Count actual pair table where a distinguished residue adds one match.
theorem solution {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (t : Finset β)
    (r : β) (hr : r∈t) (c : α→ℕ) :
    ((s.product t).filter (fun z=>c z.1+(if z.2=r then 1 else 0)=0)).card =
      (s.filter (fun a=>c a=0)).card*(t.card-1) ∧
    ((s.product t).filter (fun z=>c z.1+(if z.2=r then 1 else 0)≤1)).card =
      (s.filter (fun a=>c a=0)).card+(s.filter (fun a=>c a≤1)).card*(t.card-1) := by
  classical
  have H0 : (s.product t).filter (fun z=>c z.1+(if z.2=r then 1 else 0)=0)=
       (s.filter (fun a=>c a=0)).product (t.erase r) := by
    ext z
    rcases z with ⟨a,b⟩
    by_cases he : b=r <;> simp [he,Finset.mem_product,Finset.mem_filter] ; tauto
  rw [H0]
  constructor
  · exact (Finset.card_product _ _).trans (by rw [Finset.card_erase_of_mem hr])
  · let u := (s.filter (fun a=>c a=0)).product ({r}:Finset β)
    let v := (s.filter (fun a=>c a≤1)).product (t.erase r)
    have hd : Disjoint u v := by
      rw [Finset.disjoint_left]
      rintro ⟨a,b⟩ hu hv
      simp [u,v] at hu hv
      aesop
    have H1 : (s.product t).filter (fun z=>c z.1+(if z.2=r then 1 else 0)≤1)=u∪v := by
      ext z
      rcases z with ⟨a,b⟩
      by_cases he : b=r
      · simp [u,v,he,hr,Finset.mem_product] 
      · simp [u,v,he,hr,Finset.mem_product]; tauto
    rw [H1,Finset.card_union_of_disjoint hd]
    simp [u,v,Finset.card_erase_of_mem hr,Finset.card_product]
#print axioms solution
end Batch24.ArithmeticResidueAvailability
