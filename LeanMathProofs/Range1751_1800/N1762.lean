import Mathlib

/- FreemanDegreeCentralization — Freeman 1978/79 Centrality in social networks conceptual clarification, printed pp229–230 graph degree normalization
Finite maximum degree profile sum deficit /((n−1)(n−2)), prove range0–1 and actual SimpleGraph bridge by handshake/incidence; four-star and four-cycle realizable profiles.
https://www.cin.ufpe.br/~rbcp/taia/Freeman1979-centrality.pdf -/

namespace LeanMathProofs.Range1751_1800.N1762
noncomputable section
open scoped BigOperators
-- Freeman graph degree centralization (1978/79) normalized by (n-1)(n-2).
-- Finite degree profile of a simple graph: max degree D, handshake sum≥2D,
-- D≤n−1. No claim arbitrary profiles correspond to graphs.
def central {ι : Type*} (s : Finset ι) (D : ℝ) (deg : ι → ℝ) :=
 (∑ i ∈ s, (D - deg i))/(((s.card:ℝ)-1)*((s.card:ℝ)-2))
theorem sharp_bound {ι : Type*} (s : Finset ι) (D : ℝ) (deg : ι → ℝ)
 (hn : 2<(s.card:ℝ)) (hmax : ∀ i∈s,deg i≤D) (hD : D≤(s.card:ℝ)-1)
 (handshake : 2*D≤∑ i∈s,deg i) :
 0≤central s D deg ∧ central s D deg≤1 := by
 have hn1 : 0<(s.card:ℝ)-1 := by linarith
 have hn2 : 0<(s.card:ℝ)-2 := by linarith
 have hd : 0<((s.card:ℝ)-1)*((s.card:ℝ)-2) := mul_pos hn1 hn2
 unfold central
 constructor
 · exact div_nonneg (Finset.sum_nonneg (fun i hi=>sub_nonneg.mpr (hmax i hi))) (le_of_lt hd)
 · apply (div_le_iff₀ hd).2
   rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,one_mul]
   nlinarith [mul_nonneg (le_of_lt hn2) (sub_nonneg.mpr hD)]
-- Degree profile of star on four vertices and four-cycle.
theorem star_and_cycle : central (Finset.univ:Finset (Fin 4)) 3 (fun i=>if i=0 then 3 else 1)=1 ∧
 central (Finset.univ:Finset (Fin 4)) 2 (fun _=>2)=0 := by
 norm_num [central,Fin.sum_univ_succ]
theorem graph_bound {V : Type*} [Fintype V] [DecidableEq V]
 (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
 (hn : 2<Fintype.card V) (hm : ∀ w, G.degree w≤G.degree v) :
 0≤central Finset.univ (G.degree v:ℝ) (fun w=>(G.degree w:ℝ)) ∧
 central Finset.univ (G.degree v:ℝ) (fun w=>(G.degree w:ℝ))≤1 := by
 apply sharp_bound
 · simpa only [Finset.card_univ] using (show (2:ℝ)<(Fintype.card V:ℝ) by exact_mod_cast hn)
 · intro w hw; exact_mod_cast hm w
 · have hh := G.degree_lt_card_verts v
   simp only [Finset.card_univ]
   have hh' : G.degree v+1≤Fintype.card V := by omega
   have hr : (G.degree v:ℝ)+1≤(Fintype.card V:ℝ) := by exact_mod_cast hh'
   linarith
 · have he : G.degree v≤G.edgeFinset.card := by
     rw [←G.card_incidenceFinset_eq_degree v]
     exact Finset.card_le_card (show G.incidenceFinset v ⊆ G.edgeFinset by simp [SimpleGraph.incidenceFinset,SimpleGraph.incidenceSet_subset])
   have hs := G.sum_degrees_eq_twice_card_edges
   have ht : 2*G.degree v ≤ ∑ w,G.degree w := by rw [hs];omega
   exact_mod_cast ht
#print axioms graph_bound
#print axioms sharp_bound
#print axioms star_and_cycle
end
end LeanMathProofs.Range1751_1800.N1762
