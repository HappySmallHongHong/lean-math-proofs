import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0708
def Fantastic (n : ℕ) (xs : List ℕ) : Prop :=
  xs.Perm (List.range' 1 n) ∧ ∀ k, 1≤k → k≤n → k∣(xs.take k).sum
lemma rangeSum (n : ℕ) : 2*(List.range' 1 n).sum=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat,List.sum_append,List.sum_singleton]
    nlinarith
theorem part_a : ¬ ∃ xs, Fantastic 2000 xs := by
  rintro ⟨xs,hp,hd⟩
  have hl : xs.length=2000 := by simpa using hp.length_eq
  have hs := hp.sum_eq
  have ht := rangeSum 2000
  have hh := hd 2000 (by decide) (by decide)
  rw [List.take_of_length_le (by omega)] at hh
  omega
theorem part_b : ¬ ∃ xs, Fantastic 2001 xs := by
  rintro ⟨xs,hp,hd⟩
  have hl : xs.length=2001 := by simpa using hp.length_eq
  have hs := hp.sum_eq
  have ht := rangeSum 2001
  have hs' : xs.sum=2003001 := by omega
  have hlast : 2000<xs.length := by omega
  have hprev : 1999<xs.length := by omega
  let a := xs[2000]
  let b := xs[1999]
  have ha : a∈xs := List.getElem_mem hlast
  have hb : b∈xs := List.getElem_mem hprev
  rw [hp.mem_iff] at ha hb
  have ha' : 1≤a ∧ a≤2001 := by
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp ha
    omega
  have hb' : 1≤b ∧ b≤2001 := by
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hb
    omega
  have h1 : xs.sum=(xs.take 2000).sum+a := by
    calc
      xs.sum = (xs.take 2001).sum := by rw [List.take_of_length_le (by omega)]
      _ = (xs.take 2000).sum+a := List.sum_take_succ xs 2000 hlast
  have h2 : (xs.take 2000).sum=(xs.take 1999).sum+b := List.sum_take_succ xs 1999 hprev
  have hd1 := hd 2000 (by decide) (by decide)
  have hd2 := hd 1999 (by decide) (by decide)
  have haeq : a=1001 := by omega
  have hbeq : b=1001 := by omega
  have hnodup : xs.Nodup := hp.nodup_iff.mpr List.nodup_range'
  have he : xs[2000]=xs[1999] := haeq.trans hbeq.symm
  have he' := hnodup.getElem_inj_iff.mp he
  omega
#print axioms part_a
#print axioms part_b
end LeanMathProofs.Range0701_0750.N0708
