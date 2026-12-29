import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0566
def Consecutive (n : ℕ) : Prop :=
  let a := n/1000
  let b := n/100%10
  let c := n/10%10
  let d := n%10
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
  max (max a b) (max c d) = min (min a b) (min c d)+3
instance (n : ℕ) : Decidable (Consecutive n) := by unfold Consecutive; infer_instance
def good (n : ℕ) := Consecutive n ∧ n%3=0
instance (n : ℕ) : Decidable (good n) := by unfold good; infer_instance
def block (k : ℕ) : Finset ℕ := (Finset.range 1000).filter fun j => good (1000*k+j)
def count (k : ℕ) := (block k).card
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma counts : ∀ k : Fin 9, count (k.val+1) =
    ([6,6,12,6,6,12,6,6,6] : List ℕ)[k.val]! := by
  intro k
  fin_cases k <;> decide
/-- Count via partition by the thousands digit; no sampling. -/
def numbers : Finset ℕ := (Finset.Icc 1000 9999).filter good
lemma block_image (k : ℕ) :
    ((Finset.Ico (1000*k) (1000*(k+1))).filter good).card = count k := by
  have he : ((Finset.Ico (1000*k) (1000*(k+1))).filter good) =
      (block k).image (fun j => 1000*k+j) := by
    ext n
    simp [block]
    constructor
    · rintro ⟨⟨hl,hu⟩,hg⟩
      exact ⟨n-1000*k, ⟨by omega, by convert hg using 1; omega⟩,by omega⟩
    · rintro ⟨j,⟨hj,hg⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,hg⟩
  rw [he, Finset.card_image_of_injective _ (by intro a b h; change 1000*k+a=1000*k+b at h; omega)]
  rfl
lemma sum_count (m : ℕ) :
    ((Finset.Ico 1000 (1000*(m+1))).filter good).card =
      ∑ k ∈ Finset.range m, count (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ← block_image (m+1)]
    have he : (Finset.Ico 1000 (1000*(m+1+1))).filter good =
        ((Finset.Ico 1000 (1000*(m+1))).filter good) ∪
        ((Finset.Ico (1000*(m+1)) (1000*(m+1+1))).filter good) := by
      ext n
      simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_union,Nat.succ_eq_add_one]
      constructor
      · rintro ⟨⟨hl,hu⟩,hg⟩
        by_cases hh : n<1000*(m+1)
        · exact Or.inl ⟨⟨hl,hh⟩,hg⟩
        · exact Or.inr ⟨⟨by omega,by omega⟩,hg⟩
      · rintro (⟨⟨hl,hu⟩,hg⟩|⟨⟨hl,hu⟩,hg⟩) <;>
          exact ⟨⟨by omega,by omega⟩,hg⟩
    rw [he, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (by intro a ha hb; simp at ha hb; omega)
theorem solution : numbers.card=66 := by
  have he : numbers = (Finset.Ico 1000 (1000*(9+1))).filter good := by ext n; simp [numbers]; omega
  rw [he,sum_count]
  norm_num [Finset.sum_range_succ]
  have h0 := counts ⟨0,by decide⟩
  have h1 := counts ⟨1,by decide⟩
  have h2 := counts ⟨2,by decide⟩
  have h3 := counts ⟨3,by decide⟩
  have h4 := counts ⟨4,by decide⟩
  have h5 := counts ⟨5,by decide⟩
  have h6 := counts ⟨6,by decide⟩
  have h7 := counts ⟨7,by decide⟩
  have h8 := counts ⟨8,by decide⟩
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega
#print axioms solution
end LeanMathProofs.Range0551_0600.N0566
