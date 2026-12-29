import Mathlib.Tactic
/-! Andy Liu, Mathematics Competitions 30(1) (2017), Spring 2017 P4 p60,
https://www.wfnmc.org/Journal%202017%201.pdf#page=65 .
Positive, noninteger weights; every integer 1..40 as subset sum.
-/
namespace LeanMathProofs.Range1051_1100.N1093
open Finset
def Fits {m : ℕ} (w : Fin m→ℝ) : Prop :=
  (∀ i,0<w i) ∧ (∀ i (z:ℤ),w i≠z) ∧
  ∀ i:Fin 40, ∃ S:Finset (Fin m), (∑ x∈S,w x)=(i.val:ℝ)+1

theorem lower {m:ℕ} (hm:0<m) (w:Fin m→ℝ) (h:Fits w) : 7≤m := by
  classical
  let z : Fin m := ⟨0,hm⟩
  obtain ⟨_,hNI,hcovers⟩:=h
  choose S hS using hcovers
  let f (i:Fin 40):= (S i).erase z
  have hinj : Function.Injective f := by
    intro i j hij
    have hsum : ∑ x∈f i,w x = ∑ x∈f j,w x := by rw [hij]
    have hp (i:Fin 40) : ∑ x∈f i,w x = (i.val:ℝ)+1-(if z∈S i then w z else 0) := by
      by_cases hz : z∈S i
      · have hs:=Finset.sum_erase_add (S i) w hz
        simp [f,hS i,hz] at hs ⊢
      · simp [f,Finset.erase_eq_of_not_mem hz,hS i,hz]
    rw [hp i,hp j] at hsum
    apply Fin.ext
    by_cases hi:z∈S i <;> by_cases hj:z∈S j <;> simp [hi,hj] at hsum
    · exact_mod_cast hsum
    · have hz : w z = (((i.val:ℤ)-(j.val:ℤ)):ℝ) := by push_cast; linarith
      exact False.elim (hNI z ((i.val:ℤ)-(j.val:ℤ)) (by push_cast; exact hz))
    · have hz : w z = (((j.val:ℤ)-(i.val:ℤ)):ℝ) := by push_cast; linarith
      exact False.elim (hNI z ((j.val:ℤ)-(i.val:ℤ)) (by push_cast; exact hz))
    · exact_mod_cast hsum
  have hc : (univ : Finset (Fin 40)).card≤((univ.erase z).powerset).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      apply Finset.mem_powerset.mpr
      intro x hx
      simp [f] at hx ⊢
      exact hx.1
    · exact hinj.injOn
  simp [Finset.card_erase_of_mem (Finset.mem_univ z)] at hc
  by_contra hlt
  have hlt2 : m<7 := lt_of_not_ge hlt
  have hpow : 2^(m-1)≤2^5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def W (i:Fin 7) : ℕ := ![1,1,3,5,11,21,43] i
noncomputable def w (i:Fin 7) : ℝ := (W i : ℝ)/2

theorem witness_sum (S:Finset (Fin 7)) (t:ℕ) (h:∑ x∈S,W x=2*t) :
    ∑ x∈S,w x=(t:ℝ) := by
  unfold w
  rw [← Finset.sum_div,← Nat.cast_sum,h]
  push_cast
  ring

theorem witness : Fits w := by
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [w,W]
  · intro i z h
    fin_cases i
    · have hh : (2:ℝ)*z=1 := by rw [←h]; norm_num [w,W]
      have hz : (2:ℤ)*z=1 := by exact_mod_cast hh
      omega
    · have hh : (2:ℝ)*z=1 := by rw [←h]; norm_num [w,W]
      have hz : (2:ℤ)*z=1 := by exact_mod_cast hh
      omega
    · have hh : (2:ℝ)*z=3 := by rw [←h]; norm_num [w,W]
      have hz : (2:ℤ)*z=3 := by exact_mod_cast hh
      omega
    · have hh : (2:ℝ)*z=5 := by rw [←h]; norm_num [w,W]
      have hz : (2:ℤ)*z=5 := by exact_mod_cast hh
      omega
    · have hh : (2:ℝ)*z=11 := by rw [←h]; norm_num [w,W]
      have hz : (2:ℤ)*z=11 := by exact_mod_cast hh
      omega
    · have hh : (2:ℝ)*z=21 := by rw [←h]; norm_num [w,W]
      have hz : (2:ℤ)*z=21 := by exact_mod_cast hh
      omega
    · have hh : (2:ℝ)*z=43 := by rw [←h]; norm_num [w,W]
      have hz : (2:ℤ)*z=43 := by exact_mod_cast hh
      omega
  · intro i
    fin_cases i
    · exact ⟨{0,1},by convert witness_sum {0,1} 1 (by decide) using 1; norm_num⟩
    · exact ⟨{0,2},by convert witness_sum {0,2} 2 (by decide) using 1; norm_num⟩
    · exact ⟨{0,3},by convert witness_sum {0,3} 3 (by decide) using 1; norm_num⟩
    · exact ⟨{2,3},by convert witness_sum {2,3} 4 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,3},by convert witness_sum {0,1,2,3} 5 (by decide) using 1; norm_num⟩
    · exact ⟨{0,4},by convert witness_sum {0,4} 6 (by decide) using 1; norm_num⟩
    · exact ⟨{2,4},by convert witness_sum {2,4} 7 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,4},by convert witness_sum {0,1,2,4} 8 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,3,4},by convert witness_sum {0,1,3,4} 9 (by decide) using 1; norm_num⟩
    · exact ⟨{0,2,3,4},by convert witness_sum {0,2,3,4} 10 (by decide) using 1; norm_num⟩
    · exact ⟨{0,5},by convert witness_sum {0,5} 11 (by decide) using 1; norm_num⟩
    · exact ⟨{2,5},by convert witness_sum {2,5} 12 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,5},by convert witness_sum {0,1,2,5} 13 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,3,5},by convert witness_sum {0,1,3,5} 14 (by decide) using 1; norm_num⟩
    · exact ⟨{0,2,3,5},by convert witness_sum {0,2,3,5} 15 (by decide) using 1; norm_num⟩
    · exact ⟨{4,5},by convert witness_sum {4,5} 16 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,4,5},by convert witness_sum {0,1,4,5} 17 (by decide) using 1; norm_num⟩
    · exact ⟨{0,2,4,5},by convert witness_sum {0,2,4,5} 18 (by decide) using 1; norm_num⟩
    · exact ⟨{0,3,4,5},by convert witness_sum {0,3,4,5} 19 (by decide) using 1; norm_num⟩
    · exact ⟨{2,3,4,5},by convert witness_sum {2,3,4,5} 20 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,3,4,5},by convert witness_sum {0,1,2,3,4,5} 21 (by decide) using 1; norm_num⟩
    · exact ⟨{0,6},by convert witness_sum {0,6} 22 (by decide) using 1; norm_num⟩
    · exact ⟨{2,6},by convert witness_sum {2,6} 23 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,6},by convert witness_sum {0,1,2,6} 24 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,3,6},by convert witness_sum {0,1,3,6} 25 (by decide) using 1; norm_num⟩
    · exact ⟨{0,2,3,6},by convert witness_sum {0,2,3,6} 26 (by decide) using 1; norm_num⟩
    · exact ⟨{4,6},by convert witness_sum {4,6} 27 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,4,6},by convert witness_sum {0,1,4,6} 28 (by decide) using 1; norm_num⟩
    · exact ⟨{0,2,4,6},by convert witness_sum {0,2,4,6} 29 (by decide) using 1; norm_num⟩
    · exact ⟨{0,3,4,6},by convert witness_sum {0,3,4,6} 30 (by decide) using 1; norm_num⟩
    · exact ⟨{2,3,4,6},by convert witness_sum {2,3,4,6} 31 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,3,4,6},by convert witness_sum {0,1,2,3,4,6} 32 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,5,6},by convert witness_sum {0,1,5,6} 33 (by decide) using 1; norm_num⟩
    · exact ⟨{0,2,5,6},by convert witness_sum {0,2,5,6} 34 (by decide) using 1; norm_num⟩
    · exact ⟨{0,3,5,6},by convert witness_sum {0,3,5,6} 35 (by decide) using 1; norm_num⟩
    · exact ⟨{2,3,5,6},by convert witness_sum {2,3,5,6} 36 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,3,5,6},by convert witness_sum {0,1,2,3,5,6} 37 (by decide) using 1; norm_num⟩
    · exact ⟨{0,4,5,6},by convert witness_sum {0,4,5,6} 38 (by decide) using 1; norm_num⟩
    · exact ⟨{2,4,5,6},by convert witness_sum {2,4,5,6} 39 (by decide) using 1; norm_num⟩
    · exact ⟨{0,1,2,4,5,6},by convert witness_sum {0,1,2,4,5,6} 40 (by decide) using 1; norm_num⟩
theorem minimum {m : ℕ} (w : Fin m→ℝ) (h : Fits w) : 7≤m := by
  by_cases hm : 0<m
  · exact lower hm w h
  · have hz : m=0 := by omega
    subst m
    obtain ⟨S,hs⟩:=h.2.2 (0:Fin 40)
    have he : S=∅ := by
      ext x; exact Fin.elim0 x
    simp [he] at hs
#print axioms lower
#print axioms witness_sum
#print axioms minimum
#print axioms witness
end LeanMathProofs.Range1051_1100.N1093
