import Mathlib.Data.List.Lemmas
import Mathlib.Tactic.NormNum

/-! Crux 51(8), pp.368–369, MA314; USAMTS 2000–01 R1 P1. -/
namespace LeanMathProofs.Range0151_0200.N0154

def digits (n : ℕ) : List ℕ := [n/10000%10,n/1000%10,n/100%10,n/10%10,n%10]
def good (n : ℕ) : Prop :=
  10000≤n ∧ n<50000 ∧ ∀ d : Fin 10, d.val ∈ digits n ++ digits (2*n)

def containsAll (n : ℕ) : Bool :=
  (List.range 10).all (fun d => (digits n ++ digits (2*n)).contains d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem excluded_range : ∀ k : Fin 3485, containsAll (10000+k.val)=false := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower (n : ℕ) (h : good n) : 13485≤n := by
  by_contra hn
  have hpos := h.1
  have hlt : n-10000<3485 := by omega
  let k : Fin 3485 := ⟨n-10000,hlt⟩
  have he : 10000+k.val=n := by dsimp [k]; omega
  have hh := excluded_range k
  rw [he] at hh
  have hp : containsAll n=true := by
    unfold containsAll
    rw [List.all_eq_true]
    intro d hd
    have hlt := List.mem_range.mp hd
    exact List.contains_iff_mem.mpr (h.2.2 ⟨d,hlt⟩)
  rw [hp] at hh
  exact Bool.noConfusion hh

set_option maxRecDepth 10000 in
theorem attained : good 13485 := by unfold good digits; decide +kernel
end LeanMathProofs.Range0151_0200.N0154
#print axioms LeanMathProofs.Range0151_0200.N0154.lower
#print axioms LeanMathProofs.Range0151_0200.N0154.attained
