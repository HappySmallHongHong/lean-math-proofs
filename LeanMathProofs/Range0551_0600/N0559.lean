import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Gomolińska–Wolski, Rough Inclusion Functions and Similarity Indices,
rif1, rif2 and optional rif6 subclass, https://ceur-ws.org/Vol-1032/paper-13.pdf#page=2 .
Finite arbitrary universe; no rough approximation or equivalence assumed.
Derive rif5 (zero exactly when disjoint for a nonempty first argument)
from the normalization and complement axiom. -/
namespace LeanMathProofs.Range0551_0600.N0559
structure RIF (X : Type) [DecidableEq X] [Fintype X] where
  inhabited : Nonempty X
  k : Finset X→Finset X→ℝ
  range : ∀ a b,0≤k a b∧k a b≤1
  exact : ∀ a b,k a b=1↔a⊆b
  mono : ∀ a b c,b⊆c→k a b≤k a c
  complement : ∀ a b,a.Nonempty→k a b+k a bᶜ=1
variable {X : Type} [DecidableEq X] [Fintype X] (R : RIF X)
theorem zeroIff (a b : Finset X) (h : a.Nonempty) : R.k a b=0↔Disjoint a b := by
  have hc:=R.complement a b h
  constructor
  · intro h0
    have h1 : R.k a bᶜ=1 := by linarith
    apply Finset.disjoint_left.mpr; intro x hx hy; exact (Finset.mem_compl.mp ((R.exact a bᶜ).mp h1 hx)) hy
  · intro hd
    have h1: R.k a bᶜ=1 := (R.exact a bᶜ).mpr (fun x hx=>Finset.mem_compl.mpr (fun hy=>Finset.disjoint_left.mp hd hx hy))
    linarith
noncomputable def standard {X : Type} [DecidableEq X] (a b : Finset X) : ℝ :=
  if a=∅ then 1 else ((a∩b).card : ℝ)/a.card
noncomputable def model : RIF Bool where
  inhabited:=⟨true⟩
  k:=standard
  range:=by
    intro a b; unfold standard; split
    · exact ⟨zero_le_one,le_rfl⟩
    · rename_i h
      have hc : 0<(a.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hc),(div_le_iff₀ hc).mpr (by rw [one_mul]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left)⟩
  exact:=by
    intro a b; unfold standard; by_cases h:a=∅
    · simp [h]
    · rw [if_neg h]
      have hc : 0<(a.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      constructor
      · intro e
        have hn : (a∩b).card=a.card := by
          have hh: ((a∩b).card:ℝ)=a.card := by have he: ((a∩b).card:ℝ)=1*a.card := (div_eq_iff (ne_of_gt hc)).mp e; simpa using he
          exact_mod_cast hh
        have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq hn.symm)
        exact he ▸ Finset.inter_subset_right
      · intro e; rw [Finset.inter_eq_left.mpr e,div_self (ne_of_gt hc)]
  mono:=by
    intro a b c h
    unfold standard
    split
    · exact le_rfl
    · have hs : (a∩b).card≤(a∩c).card := Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl h)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (Nat.cast_nonneg _)
  complement:=by
    intro a b ha
    unfold standard
    simp only [if_neg (Finset.nonempty_iff_ne_empty.mp ha)]
    have hp : (a∩b).card+(a∩bᶜ).card=a.card := by
      rw [←Finset.card_union_of_disjoint]
      · congr 1; ext x; simp; tauto
      · exact Finset.disjoint_left.mpr (by intro x h k; have hb: x∈b:= (Finset.mem_inter.mp h).2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp k).2) hb)
    have hc : (a.card:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr ha)
    rw [←add_div]
    have he : ((a∩b).card:ℝ)+((a∩bᶜ).card:ℝ)=a.card := by exact_mod_cast hp
    rw [he,div_self hc]
#print axioms zeroIff
#print axioms model
end LeanMathProofs.Range0551_0600.N0559
