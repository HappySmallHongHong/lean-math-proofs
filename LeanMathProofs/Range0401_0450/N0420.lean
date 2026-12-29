import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0420

def allowed : Finset ℕ := {2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,21,22,24,25}

def good (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ a∈l, 1≤a ∧ a≤25) ∧ l.Chain' (fun a b => 1<Nat.gcd a b)

private theorem endpoints (a b : ℕ) (ha : 1≤a ∧ a≤25) (hb : 1≤b ∧ b≤25)
    (hne : a≠b) (hg : 1<Nat.gcd a b) : a∈allowed ∧ b∈allowed := by
  have H : ∀ x y : Fin 25, x ≠ y → 1<Nat.gcd (x.val+1) (y.val+1) →
      x.val+1∈allowed ∧ y.val+1∈allowed := by decide +kernel
  let x : Fin 25 := ⟨a-1,by omega⟩
  let y : Fin 25 := ⟨b-1,by omega⟩
  have hx : x.val+1=a := by dsimp [x]; omega
  have hy : y.val+1=b := by dsimp [y]; omega
  have hn : x≠y := by intro e; rw [←hx,←hy,e] at hne; contradiction
  simpa only [hx,hy] using H x y hn (by rwa [hx,hy])

theorem all_allowed (l : List ℕ) (hl : 2≤l.length) (hg : good l) :
    ∀ a∈l, a∈allowed := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      obtain ⟨hn,hbd,hc⟩ := hg
      have hab : a≠b := by
        intro e
        have hh := (List.nodup_cons.mp hn).1
        apply hh
        simp [e]
      have hpair := endpoints a b (hbd a (by simp)) (hbd b (by simp)) hab
        (List.chain'_cons.mp hc).1
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpair.1
      cases l with
      | nil =>
        simp at hx
        simpa [hx] using hpair.2
      | cons c l =>
        apply ih (by simp) ⟨(List.nodup_cons.mp hn).2,
          fun y hy => hbd y (List.mem_cons_of_mem a hy), (List.chain'_cons.mp hc).2⟩ x hx

theorem upper_bound (l : List ℕ) (hg : good l) : l.length ≤ 20 := by
  by_cases h : 2≤l.length
  · have hs : l.toFinset ⊆ allowed := by
      intro a ha
      exact all_allowed l h hg a (List.mem_toFinset.mp ha)
    have hc := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup hg.1] at hc
    exact le_trans hc (by decide)
  · omega

-- A fresh explicit witness can also be checked directly.
def witness : List ℕ := [11,22,2,16,12,8,6,9,24,20,4,10,25,5,15,18,3,21,14,7]

theorem attained : good witness ∧ witness.length=20 := by
  refine ⟨⟨by decide +kernel,?_,by decide +kernel⟩,by decide⟩
  intro a ha
  simp [witness] at ha
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

#print axioms all_allowed
#print axioms upper_bound
#print axioms attained
end LeanMathProofs.Range0401_0450.N0420
