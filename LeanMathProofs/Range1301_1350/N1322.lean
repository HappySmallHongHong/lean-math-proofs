import Mathlib.Tactic
/-! Hopcroft–Krishnamoorthy (1983), On the harmonious coloring
of graphs. Every adjacent color pair appears on at most one edge.
Specialization to cycles; edge labels are sorted color pairs. -/
namespace LeanMathProofs.Range1301_1350.N1322
def pair {n k : ℕ} [NeZero n] (f : Fin n → Fin k) (i : Fin n) :=
  (min (f i) (f (i+1)),max (f i) (f (i+1)))
def Harmonious {n k : ℕ} [NeZero n] (f : Fin n → Fin k) : Prop :=
  (∀ i, f i≠f (i+1)) ∧ Function.Injective (pair f)
instance {n k : ℕ} [NeZero n] (f : Fin n → Fin k) : Decidable (Harmonious f) := by
  unfold Harmonious Function.Injective; infer_instance

private theorem sum_pair_inj : ∀ a b c d : Fin 3, a≠b → c≠d →
    a.val+b.val=c.val+d.val → (min a b,max a b)=(min c d,max c d) := by decide

theorem cycle_cardinal_bound {n : ℕ} [NeZero n] {f : Fin n → Fin 3}
    (hf : Harmonious f) : n≤3 := by
  let g : Fin n → Fin 3 := fun i => ⟨(f i).val+(f (i+1)).val-1, by
    have h₁ := (f i).isLt
    have h₂ := (f (i+1)).isLt
    have hn : (f i).val≠(f (i+1)).val := by intro h; exact hf.1 i (Fin.ext h)
    omega⟩
  have hg : Function.Injective g := by
    intro i j h
    have hv := congrArg Fin.val h
    change (f i).val+(f (i+1)).val-1=(f j).val+(f (j+1)).val-1 at hv
    apply hf.2
    unfold pair
    have h₁ := (f i).isLt
    have h₂ := (f (i+1)).isLt
    have h₃ := (f j).isLt
    have h₄ := (f (j+1)).isLt
    have hn : (f i).val≠(f (i+1)).val := by intro h; exact hf.1 i (Fin.ext h)
    have hnj : (f j).val≠(f (j+1)).val := by intro h; exact hf.1 j (Fin.ext h)
    apply sum_pair_inj _ _ _ _ (hf.1 i) (hf.1 j)
    omega
  simpa using Fintype.card_le_of_injective g hg
theorem cycle4_no_three (f : Fin 4 → Fin 3) : ¬ Harmonious f := by
  intro h
  have hh := cycle_cardinal_bound h
  omega
theorem cycle4_four : Harmonious (fun i : Fin 4 => i) := by decide
theorem cycle3_three : Harmonious (fun i : Fin 3 => i) := by decide
theorem cycle5_no_three (f : Fin 5 → Fin 3) : ¬ Harmonious f := by
  intro h
  have hh := cycle_cardinal_bound h
  omega
#print axioms cycle_cardinal_bound
#print axioms cycle4_no_three
#print axioms cycle4_four
#print axioms cycle3_three
#print axioms cycle5_no_three
end LeanMathProofs.Range1301_1350.N1322
