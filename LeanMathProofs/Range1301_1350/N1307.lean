import Mathlib.Tactic
/-! Griggs–Yeh (1992), Labelling graphs with a condition at distance 2.
Integral L(2,1) model restricted to paths, normalized labels in 0..k. -/
namespace LeanMathProofs.Range1301_1350.N1307
def Label {n k : ℕ} (f : Fin n → Fin (k+1)) : Prop :=
  (∀ i j : Fin n, i.val+1=j.val →
    (f i).val+2≤(f j).val ∨ (f j).val+2≤(f i).val) ∧
  (∀ i j : Fin n, i.val+2=j.val → f i≠f j)
instance {n k : ℕ} (f : Fin n → Fin (k+1)) : Decidable (Label f) := by
  unfold Label; infer_instance
theorem five_path_span_gt_three : ∀ f : Fin 5 → Fin 4, ¬ Label (k:=3) f := by
  intro f hf
  have h01 := hf.1 0 1 (by decide)
  have h12 := hf.1 1 2 (by decide)
  have h23 := hf.1 2 3 (by decide)
  have h34 := hf.1 3 4 (by decide)
  have h02 : (f 0).val≠(f 2).val := by intro h; exact hf.2 0 2 (by decide) (Fin.ext h)
  have h13 : (f 1).val≠(f 3).val := by intro h; exact hf.2 1 3 (by decide) (Fin.ext h)
  have h24 : (f 2).val≠(f 4).val := by intro h; exact hf.2 2 4 (by decide) (Fin.ext h)
  have h₀ := (f 0).isLt
  have h₁ := (f 1).isLt
  have h₂ := (f 2).isLt
  have h₃ := (f 3).isLt
  have h₄ := (f 4).isLt
  omega

theorem five_path_span_four :
    Label (k:=4) (![0,2,4,0,2] : Fin 5 → Fin 5) := by decide

theorem four_path_span_three :
    Label (k:=3) (![1,3,0,2] : Fin 4 → Fin 4) := by decide

theorem four_path_span_gt_two :
    ∀ f : Fin 4 → Fin 3, ¬ Label (k:=2) f := by
  intro f hf
  have h01 := hf.1 0 1 (by decide)
  have h12 := hf.1 1 2 (by decide)
  have h02 : (f 0).val≠(f 2).val := by intro h; exact hf.2 0 2 (by decide) (Fin.ext h)
  have h₀ := (f 0).isLt
  have h₁ := (f 1).isLt
  have h₂ := (f 2).isLt
  omega
#print axioms five_path_span_gt_three
#print axioms five_path_span_four
#print axioms four_path_span_three
#print axioms four_path_span_gt_two
end LeanMathProofs.Range1301_1350.N1307
