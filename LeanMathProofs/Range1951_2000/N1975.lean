import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1975
open BigOperators

/-! BMO Round 1 2026 Nov Q1, bijective interval with one internal missing red label. -/
def triples : List (ℕ×ℕ×ℕ) := (List.range 26).flatMap fun a=>(List.range 26).flatMap fun b=>(List.range 26).filterMap fun c=>if a<b∧b<c then some (a,b,c) else none
def redSet (a b c:ℕ):Finset ℕ := (Finset.Icc a c).erase b
theorem red_card (a b c:ℕ) (hab:a<b) (hbc:b<c) : (redSet a b c).card=c-a := by
 have hm:b∈Finset.Icc a c:=by simp;omega
 rw [redSet,Finset.card_erase_of_mem hm,Nat.card_Icc];omega
theorem red_endpoints (a b c:ℕ) (hab:a<b) (hbc:b<c) : a∈redSet a b c ∧ c∈redSet a b c := by
 simp [redSet];omega
theorem unique_gap (a c:ℕ) (s:Finset ℕ) (ha:a∈s) (hc:c∈s) (hs:s⊆Finset.Icc a c)
 (hcard:s.card=c-a) (hac:a+1<c) : ∃ b, a<b∧b<c∧s=redSet a b c := by
 have h:((Finset.Icc a c)\s).card=1 := by rw [Finset.card_sdiff hs,Nat.card_Icc,hcard];omega
 obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h
 have hm:b∈(Finset.Icc a c)\s := by rw [hb];simp
 have hm':=Finset.mem_sdiff.mp hm
 have hi:=Finset.mem_Icc.mp hm'.1
 have hbne1:b≠a:=fun he=>hm'.2 (he ▸ ha)
 have hbne2:b≠c:=fun he=>hm'.2 (he ▸ hc)
 refine ⟨b,by omega,by omega,?_⟩
 ext x
 simp only [redSet,Finset.mem_erase,Finset.mem_Icc]
 constructor
 · intro hx
   have := Finset.mem_Icc.mp (hs hx)
   exact ⟨fun he=>hm'.2 (he ▸ hx),this⟩
 · rintro ⟨hne,hi⟩
   by_cases hxs:x∈s
   · exact hxs
   exfalso
   have h':x∈(Finset.Icc a c)\s := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hi,hxs⟩
   rw [hb] at h'
   exact hne (Finset.mem_singleton.mp h')
theorem encoding_injective (a b c a' b' c':ℕ) (hab:a<b) (hbc:b<c) (hab':a'<b') (hbc':b'<c') (h:redSet a b c=redSet a' b' c') : a=a'∧b=b'∧c=c' := by
 have h1:=red_endpoints a b c hab hbc
 have h2:=red_endpoints a' b' c' hab' hbc'
 rw [h] at h1
 rw [←h] at h2
 simp only [redSet,Finset.mem_erase,Finset.mem_Icc] at h1 h2
 have ha:a=a':=by omega
 have hc:c=c':=by omega
 subst a';subst c'
 by_cases hb:b=b'
 · simp[hb]
 · have hm:b∈redSet a b' c:=by simp [redSet,hb];omega
   rw[←h] at hm
   simp[redSet] at hm

theorem unordered_triple_count : ((Finset.range 26).powersetCard 3).card=2600 := by
 rw [Finset.card_powersetCard,Finset.card_range]
 decide
theorem sorted_triple (s:Finset ℕ) (hs:s.card=3) : ∃ a b c:ℕ,a<b∧b<c∧s={a,b,c} := by
 obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.mp hs
 by_cases h1:a<b <;> by_cases h2:b<c <;> by_cases h3:a<c
 · exact ⟨a,b,c,h1,h2,rfl⟩
 · omega
 · exact ⟨a,c,b,by omega,by omega,by ext x;simp;tauto⟩
 · exact ⟨c,a,b,by omega,by omega,by ext x;simp;tauto⟩
 · exact ⟨b,a,c,by omega,by omega,by ext x;simp;tauto⟩
 · exact ⟨b,c,a,by omega,by omega,by ext x;simp;tauto⟩
 · omega
 · exact ⟨c,b,a,by omega,by omega,by ext x;simp;tauto⟩
theorem sorted_set_count (a b c:ℕ) (h1:a<b) (h2:b<c) (hc:c<26) : ({a,b,c}:Finset ℕ)∈(Finset.range 26).powersetCard 3 := by
 rw [Finset.mem_powersetCard]
 constructor
 · intro x hx;simp at hx ⊢;omega
 · apply Finset.card_eq_three.mpr;exact ⟨a,b,c,by omega,by omega,by omega,rfl⟩
#print axioms red_card
#print axioms red_endpoints
#print axioms unique_gap
#print axioms encoding_injective
#print axioms unordered_triple_count
#print axioms sorted_triple
#print axioms sorted_set_count
end LeanMathProofs.Range1951_2000.N1975
