import Mathlib.Tactic
/-! Chung–Salehi–Wei optical orthogonal codes (1989), difference
packing formulation for correlation bound 1, constant weight 3.
All six directed nonzero modular differences across words distinct. -/
namespace LeanMathProofs.Range1351_1400.N1391
def differences {v : ℕ} [NeZero v] (f : Fin 3 → Fin v) (i : Fin 6) : Fin v :=
  (![f 0-f 1,f 0-f 2,f 1-f 0,f 1-f 2,f 2-f 0,f 2-f 1] : Fin 6→Fin v) i
def Packing {m v : ℕ} [NeZero v] (f : Fin m → Fin 3 → Fin v) : Prop :=
  (∀ p : Fin m × Fin 6, differences (f p.1) p.2≠0) ∧
  Function.Injective (fun p : Fin m × Fin 6 => differences (f p.1) p.2)

theorem size_bound {m v : ℕ} [NeZero v] {f : Fin m → Fin 3 → Fin v}
    (h : Packing f) : m*6≤v-1 := by
  let g : Fin m × Fin 6 → Fin (v-1) := fun p =>
    ⟨(differences (f p.1) p.2).val-1,by
      have h₁ := (differences (f p.1) p.2).isLt
      have hn := h.1 p
      have hp : (differences (f p.1) p.2).val≠0 := by
        intro he
        apply hn
        apply Fin.ext
        simpa using he
      omega⟩
  have hg : Function.Injective g := by
    intro p q he
    have hv := congrArg Fin.val he
    change (differences (f p.1) p.2).val-1=(differences (f q.1) q.2).val-1 at hv
    apply h.2
    apply Fin.ext
    change (differences (f p.1) p.2).val=(differences (f q.1) q.2).val
    have hp : (differences (f p.1) p.2).val≠0 := by
      intro he
      exact h.1 p (Fin.ext (by simpa using he))
    have hq : (differences (f q.1) q.2).val≠0 := by
      intro he
      exact h.1 q (Fin.ext (by simpa using he))
    omega
  simpa using Fintype.card_le_of_injective g hg

theorem length13_two_words :
    Packing (![![0,1,4],![0,2,7]] : Fin 2 → Fin 3 → Fin 13) := by
  unfold Packing Function.Injective
  decide
theorem length13_no_three (f : Fin 3 → Fin 3 → Fin 13) : ¬ Packing f := by
  intro h
  have h' := size_bound h
  omega
#print axioms size_bound
#print axioms length13_two_words
#print axioms length13_no_three
end LeanMathProofs.Range1351_1400.N1391
