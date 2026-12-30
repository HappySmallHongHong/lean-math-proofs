import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1976
open BigOperators

/-! BMO Round 1 2026 Nov Q2. Product identifiability for all m-element subsets. -/
theorem ratio_constant (n m:ℕ) (hm:0 < m) (hn:m < n) (a b:Fin n → ℝ)
 (hb:∀ i,b i≠0) (ha:∀ i,a i≠0)
 (h:∀ S:Finset (Fin n),S.card=m→ ∏ i∈S,a i = ∏ i∈S,b i)
 (i j:Fin n) : a i/b i=a j/b j := by
 classical
 by_cases hij:i=j
 · simp [hij]
 let U := (Finset.univ.erase i).erase j
 have hji:j∈Finset.univ.erase i:=by simp [Ne.symm hij]
 have hcard:U.card=n-2 := by simp [U,Finset.card_erase_of_mem hji];omega
 have hle:m-1≤U.card := by omega
 obtain ⟨S,hSU,hSc⟩:=Finset.exists_subset_card_eq hle
 have hi:i∉S := fun hmem=>by have z:=hSU hmem; simp[U] at z
 have hj:j∉S := fun hmem=>by have z:=hSU hmem; simp[U] at z
 have hiC:(insert i S).card=m := by rw[Finset.card_insert_of_not_mem hi,hSc];omega
 have hjC:(insert j S).card=m := by rw[Finset.card_insert_of_not_mem hj,hSc];omega
 have H1:=h _ hiC;have H2:=h _ hjC
 rw[Finset.prod_insert hi,Finset.prod_insert hi] at H1
 rw[Finset.prod_insert hj,Finset.prod_insert hj] at H2
 have hsA: (∏ k∈S,a k)≠0:=Finset.prod_ne_zero_iff.mpr fun k _=>ha k
 apply (div_eq_div_iff (hb i) (hb j)).2
 apply mul_right_cancel₀ hsA
 calc
  a i*b j*(∏ k∈S,a k) = b j*(a i*(∏ k∈S,a k)) := by ring
  _ = b j*(b i*(∏ k∈S,b k)) := by rw[H1]
  _ = b i*(b j*(∏ k∈S,b k)) := by ring
  _ = b i*(a j*(∏ k∈S,a k)) := by rw[H2]
  _ = a j*b i*(∏ k∈S,a k) := by ring
theorem unique_odd (n m:ℕ) (hm:0 < m) (hn:m < n) (hod:Odd m) (a b:Fin n → ℝ)
 (hb:∀ i,b i≠0) (ha:∀ i,a i≠0)
 (h:∀ S:Finset (Fin n),S.card=m→ ∏ i∈S,a i = ∏ i∈S,b i) : a=b := by
 classical
 let j:Fin n:=⟨0,by omega⟩
 let c:=a j/b j
 have hc:∀ i,a i=c*b i := by
  intro i
  exact (div_eq_iff (hb i)).1 (ratio_constant n m hm hn a b hb ha h i j)
 have hcU:m≤(Finset.univ:Finset (Fin n)).card := by simp;omega
 obtain ⟨S,_hS,hSc⟩:=Finset.exists_subset_card_eq hcU
 have H:=h S hSc
 have hh:(∏ i∈S,a i)=c^m*(∏ i∈S,b i) := by simp only[hc,Finset.prod_mul_distrib,Finset.prod_const,hSc]
 rw[hh] at H
 have hB: (∏ i∈S,b i)≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hb i
 have hp:c^m=1 := mul_right_cancel₀ hB (by simpa using H)
 have h1:c=1 := hod.pow_injective (by simpa using hp)
 funext i;rw[hc,h1,one_mul]
theorem even_ambiguity (n m:ℕ) (hn:0 < n) (he:Even m) :
 ∃ a b:Fin n → ℝ, (∀ i,a i≠0 ∧ b i≠0) ∧ a≠b ∧ ∀ S:Finset (Fin n),S.card=m→ ∏ i∈S,a i=∏ i∈S,b i := by
 refine ⟨fun _=>1,fun _=> -1,by simp,?_,?_⟩
 · intro h; have h':(1:ℝ)=-1:=congrFun h ⟨0,hn⟩;norm_num at h'
 · intro S hS
   simp [Finset.prod_const,hS,he.neg_pow]
#print axioms ratio_constant
#print axioms unique_odd
#print axioms even_ambiguity
end LeanMathProofs.Range1951_2000.N1976
