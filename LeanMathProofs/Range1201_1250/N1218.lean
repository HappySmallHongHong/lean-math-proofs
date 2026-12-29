import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Nagy, On the Number of k-Dominating Independent Sets, J Graph Theory
DOI 10.1002/jgt.22042, Proposition 3.1(iii), p.4 of author preprint
https://arxiv.org/pdf/1504.03224#page=4.
A finite connected triangle-free graph with ≥3 vertices has a complement
with no k-dominating independent set for k>1.
The vertex-count condition is equivalent to ≥2 edges among connected graphs. -/
namespace LeanMathProofs.Range1201_1250.N1218
open Finset
variable {V : Type*} [Fintype V]

theorem blocked_complement (G : V → V → Prop) [DecidableRel G]
    (_hirr : ∀ a, ¬G a a) (hsym : Symmetric G)
    (hc : ∀ u v : V, Relation.ReflTransGen G u v)
    (ht : ∀ a b c : V, G a b → G a c → G b c → False)
    (hv : 2<Fintype.card V) (k : ℕ) (hk : 1<k) (D : Finset V)
    (hind : ∀ a∈D, ∀ b∈D, a≠b → G a b) :
    ¬(∀ v : V, v∉D → k≤(D.filter (fun u => ¬G v u)).card) := by
  classical
  intro hdom
  have hD : D.card≤2 := by
    by_contra H
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp (by omega : 2<D.card)
    exact ht a b c (hind a ha b hb hab) (hind a ha c hc hac) (hind b hb c hc hbc)
  have ho : ∃ v : V, v∉D := by
    by_contra! H
    have E : D=Finset.univ := Finset.eq_univ_of_forall H
    rw [E,Finset.card_univ] at hD
    omega
  obtain ⟨v,hvD⟩ := ho
  have hD2 : 2≤D.card := by
    have H := (card_le_card (filter_subset (fun u => ¬G v u) D))
    have H' := hdom v hvD
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<D.card)
  have hcut : ∀ v : V, v∉D → ∀ u∈D, ¬G v u := by
    intro w hw u hu
    have H := hdom w hw
    have H' : D.filter (fun z => ¬G w z) = D := by
      apply (Finset.eq_of_subset_of_card_le (filter_subset _ _))
      omega
    have HH : u∈D.filter (fun z => ¬G w z) := H'.symm ▸ hu
    exact (mem_filter.mp HH).2
  have walk := hc a v
  have hpass : ∀ w : V, Relation.ReflTransGen G a w → w∈D := by
    intro w h
    induction h with
    | refl => exact ha
    | tail _ he ih =>
      by_contra H
      exact hcut _ H _ ih (hsym he)
  exact hvD (hpass v walk)

#print axioms blocked_complement
end LeanMathProofs.Range1201_1250.N1218
