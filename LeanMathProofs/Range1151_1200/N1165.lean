import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! EJC 21(1) (2014), #P1.21, Lemma 6 p.3;
https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i1p21/pdf/
r-value counts ordered pairs in an arithmetic progression whose sum lies
in that progression. Formula triangular when initial term is a multiple of
the positive common difference, zero otherwise. -/
namespace LeanMathProofs.Range1151_1200.N1165
open Finset
open scoped BigOperators

noncomputable def pairSet (x a s : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact ((range s) ×ˢ (range s)).filter fun p =>
    ∃ k : ℕ, k<s ∧ (x+a*p.1)+(x+a*p.2)=x+a*k

theorem sum_index (x a i j k : ℕ)
    (h : (x+a*i)+(x+a*j)=x+a*k) : x+a*(i+j)=a*k := by
  rw [mul_add]
  omega

theorem zero_of_not_dvd (x a s : ℕ) (h : ¬ a∣x) : (pairSet x a s).card=0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨_,k,hk,hEq⟩ := Finset.mem_filter.mp hp
  have E := sum_index _ _ _ _ _ hEq
  have H : a∣x+a*(p.1+p.2) := by rw [E]; exact dvd_mul_right _ _
  exact h ((Nat.dvd_add_iff_left (dvd_mul_right a (p.1+p.2))).mpr H)

def triangle (m : ℕ) : Finset (ℕ×ℕ) :=
  ((range m) ×ˢ (range m)).filter fun p => p.1+p.2<m

theorem pairSet_mul (a γ s : ℕ) (ha : 0<a) :
    pairSet (γ*a) a s = triangle (s-γ) := by
  classical
  ext p
  rcases p with ⟨i,j⟩
  unfold pairSet triangle
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨⟨hi,hj⟩,k,hk,h⟩
    have E : a*(γ+i+j)=a*k := by
      have HH := sum_index _ _ _ _ _ h
      calc a*(γ+i+j)=γ*a+a*(i+j) := by ring
           _=a*k := HH
    have Ek := Nat.eq_of_mul_eq_mul_left ha E
    omega
  · rintro ⟨⟨hi,hj⟩,hij⟩
    refine ⟨⟨by omega,by omega⟩,γ+i+j,by omega,?_⟩
    ring

theorem triangle_count (m : ℕ) : (triangle m).card=m*(m+1)/2 := by
  classical
  have H : (triangle m).card=((range m).sigma (fun n => range (n+1))).card := by
    refine Finset.card_bij' (fun (p : ℕ×ℕ) _ => (⟨p.1+p.2,p.1⟩ : Σ _ : ℕ, ℕ)) (fun z _ => (z.2,z.1-z.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [triangle,mem_filter,mem_product,mem_range] at hp
      simp only [mem_sigma,mem_range]
      exact ⟨hp.2,by omega⟩
    · intro z hz
      simp only [mem_sigma,mem_range] at hz
      simp only [triangle,mem_filter,mem_product,mem_range]
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · intro p _
      simp
    · intro z hz
      rcases z with ⟨n,i⟩
      simp only [mem_sigma,mem_range] at hz
      have E : i+(n-i)=n := by omega
      simp [E]
  rw [H,Finset.card_sigma]
  simp only [Finset.card_range]
  apply Nat.eq_div_of_mul_eq_left (by decide : 2≠0)
  rw [Finset.sum_add_distrib,add_mul,Finset.sum_range_id_mul_two]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  cases m with
  | zero => simp
  | succ m => simp; ring

theorem mul_count (a γ s : ℕ) (ha : 0<a) :
    (pairSet (γ*a) a s).card=(s-γ)*(s-γ+1)/2 := by
  rw [pairSet_mul a γ s ha,triangle_count]

def progression (x a s : ℕ) : Finset ℕ := (range s).image (fun i => x+a*i)

def rValue (P : Finset ℕ) : ℕ := ((P ×ˢ P).filter (fun p => p.1+p.2∈P)).card

theorem exact_r_value (x a s : ℕ) (ha : 0<a) :
    (pairSet x a s).card=rValue (progression x a s) := by
  classical
  unfold rValue
  refine Finset.card_bij (fun p _ => (x+a*p.1,x+a*p.2)) ?_ ?_ ?_
  · intro p hp
    unfold pairSet at hp
    obtain ⟨hpij,k,hk,hEq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hpij
    simp only [progression,mem_filter,mem_product,mem_image]
    exact ⟨⟨⟨p.1,hi,rfl⟩,⟨p.2,hj,rfl⟩⟩,⟨k,mem_range.mpr hk,hEq.symm⟩⟩
  · intro p _ q _ H
    have H₁ := congrArg Prod.fst H
    have H₂ := congrArg Prod.snd H
    simp only at H₁ H₂
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel H₁))
      (Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel H₂))
  · intro z hz
    simp only [progression,mem_filter,mem_product,mem_image] at hz
    obtain ⟨⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩,⟨k,hk,hk'⟩⟩ := hz
    refine ⟨(i,j),?_,Prod.ext hi' hj'⟩
    unfold pairSet
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,k,mem_range.mp hk,?_⟩
    dsimp
    rw [hi',hj',hk']

theorem r_value_of_mul (a γ s : ℕ) (ha : 0<a) :
    rValue (progression (γ*a) a s)=(s-γ)*(s-γ+1)/2 := by
  rw [← exact_r_value _ _ _ ha,mul_count _ _ _ ha]

theorem r_value_not_dvd (x a s : ℕ) (ha : 0<a) (h : ¬a∣x) :
    rValue (progression x a s)=0 := by
  rw [← exact_r_value _ _ _ ha,zero_of_not_dvd _ _ _ h]

#print axioms sum_index
#print axioms zero_of_not_dvd
#print axioms pairSet_mul
#print axioms triangle_count
#print axioms mul_count
#print axioms exact_r_value
#print axioms r_value_of_mul
#print axioms r_value_not_dvd
end LeanMathProofs.Range1151_1200.N1165
