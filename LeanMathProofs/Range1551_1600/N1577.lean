import Mathlib
open BigOperators
namespace LeanMathProofs.Range1551_1600.N1577
noncomputable def incidence {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) (i : ι) : ℝ :=
  ∑ C ∈ S, if i∈C then 1 else 0
noncomputable def publicGood {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) (i : ι) : ℝ :=
  incidence S i / (∑ C ∈ S, (C.card:ℝ))
noncomputable def deeganPackel {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) (i : ι) : ℝ :=
  (∑ C ∈ S, (if i∈C then (1:ℝ)/C.card else 0)) / S.card
theorem equalCardinalityAgreement {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι))
    (i : ι) (k : ℕ) (hk : k≠0) (hS : S.Nonempty)
    (he : ∀ C∈S, C.card=k) : publicGood S i = deeganPackel S i := by
  unfold publicGood deeganPackel incidence
  have hsum : (∑ C ∈ S, (C.card:ℝ)) = (S.card:ℝ)*k := by
    calc
      _ = ∑ _C ∈ S, (k:ℝ) := Finset.sum_congr rfl (by intro C hC; rw [he C hC])
      _ = _ := by simp
  rw [hsum]
  have hsum' : (∑ C ∈ S, (if i∈C then (1:ℝ)/C.card else 0)) =
      (∑ C ∈ S, (if i∈C then (1:ℝ) else 0))/k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro C hC
    rw [he C hC]
    by_cases h : i∈C <;> simp [h]
  rw [hsum']
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hs' : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  field_simp
  exact Or.inl (mul_comm _ _)
theorem unequalSizeExample :
    publicGood ({({0,1}:Finset (Fin 4)),({0,2,3}:Finset (Fin 4))}:Finset (Finset (Fin 4))) 1 = (1:ℝ)/5 ∧
    deeganPackel ({({0,1}:Finset (Fin 4)),({0,2,3}:Finset (Fin 4))}:Finset (Finset (Fin 4))) 1 = (1:ℝ)/4 := by
  let A : Finset (Fin 4) := {0,1}
  let B : Finset (Fin 4) := {0,2,3}
  have hAB : A∉({B}:Finset (Finset (Fin 4))) := by decide
  have h1 : (1:Fin 4)∈A := by decide
  have h2 : (1:Fin 4)∉B := by decide
  have hA : A.card=2 := by decide
  have hB : B.card=3 := by decide
  have hC : ({A,B}:Finset (Finset (Fin 4))).card=2 := by decide
  change publicGood {A,B} 1=1/5 ∧ deeganPackel {A,B} 1=1/4
  unfold publicGood deeganPackel incidence
  simp only [Finset.sum_insert hAB, Finset.sum_singleton,h1,h2,hA,hB,hC,if_true,if_false,Nat.cast_ofNat]
  norm_num
#print axioms equalCardinalityAgreement
#print axioms unequalSizeExample
end LeanMathProofs.Range1551_1600.N1577
