import Mathlib.Tactic
/-! CMS COMC 2022 C4(a,b), official solutions pp.14–15.
https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=14
Encode sorted dimension triple by first two dimensions (third = volume/(x*y)).
Part c, general formula, not claimed. -/
namespace LeanMathProofs.Range0901_0950.N0935
open Finset
def containers (n : ℕ) : Finset (ℕ×ℕ) :=
    ((Icc 1 7) ×ˢ (Icc 1 15)).filter
      (fun p => p.1 ≤ p.2 ∧ p.2 ≤ n/(p.1*p.2) ∧ p.1*p.2 ∣ n)
theorem complete (n x y z : ℕ) (hn : 0<n ∧ n≤210) :
    (0<x ∧ x≤y ∧ y≤z ∧ x*y*z=n) ↔
    ((x,y)∈containers n ∧ z=n/(x*y)) := by
  constructor
  · rintro ⟨hx,hxy,hyz,hvol⟩
    have hy : 0<y := lt_of_lt_of_le hx hxy
    have hz : 0<z := lt_of_lt_of_le hy hyz
    have hxypos : 0<x*y := by positivity
    have hx3 : x*x*x ≤ x*y*z := by
      gcongr
      exact le_trans hxy hyz
    have hy2 : y*y ≤ x*y*z := by nlinarith [Nat.mul_le_mul_left y hyz, Nat.mul_le_mul_right (y*z) (show 1≤x by omega)]
    have hx7 : x≤7 := by
      by_contra! h
      have hh : 8*8*8 ≤ x*x*x := by gcongr <;> omega
      omega
    have hy15 : y≤15 := by
      by_contra! h
      have hh : 16*16 ≤ y*y := by gcongr <;> omega
      omega
    have he : z=n/(x*y) := by rw [←hvol,Nat.mul_div_cancel_left z hxypos]
    refine ⟨?_,he⟩
    rw [containers,mem_filter,mem_product,mem_Icc,mem_Icc]
    exact ⟨⟨⟨by omega,hx7⟩,⟨by omega,hy15⟩⟩,hxy,he ▸ hyz,⟨z,hvol.symm⟩⟩
  · rintro ⟨h,hz⟩
    rw [containers,mem_filter,mem_product,mem_Icc,mem_Icc] at h
    rcases h with ⟨⟨⟨hx,_⟩,_⟩,hxy,hyz,hd⟩
    change y≤n/(x*y) at hyz
    refine ⟨by omega,hxy,by omega,?_⟩
    rw [hz,Nat.mul_div_cancel' hd]
def sticks (n : ℕ) := (containers n).filter fun p => p.1=1 ∧ p.2=1
def flats (n : ℕ) := (containers n).filter fun p => p.1=1 ∧ p.2>1
def boxes (n : ℕ) := (containers n).filter fun p => p.1>1
theorem parts_ab : (sticks 36).card=1 ∧ (flats 36).card=4 ∧ (boxes 36).card=3 ∧
    (flats 210).card=7 ∧ (boxes 210).card=6 := by decide
#print axioms complete
#print axioms parts_ab
end LeanMathProofs.Range0901_0950.N0935
