import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0201_0250.N0228
-- Coefficients of powers 7^0,7^1,..., arbitrary finite length (leading zero categories allowed).
def value : List ℕ → ℕ
| [] => 0
| d::ds => d+7*value ds
def Valid (ds : List ℕ) : Prop := ∀ d∈ds, d≤6

private theorem zero_value (ds : List ℕ) (h : value ds=0) : ds.sum=0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [value] at h
    have hd:d=0 := by omega
    have ht:value ds=0 := by omega
    simp [hd,ih ht]

-- Any two finite base-seven representations of the same amount give the same total coefficient sum.
theorem sum_unique (ds es : List ℕ) (hd : Valid ds) (he : Valid es)
    (h : value ds = value es) : ds.sum = es.sum := by
  induction ds generalizing es with
  | nil => simpa using (zero_value es (by simpa [value] using h.symm)).symm
  | cons d ds ih =>
    cases es with
    | nil => exact zero_value _ (by simpa [value] using h)
    | cons e es =>
      have hd0 := hd d (by simp)
      have he0 := he e (by simp)
      simp only [value] at h
      have heq : d=e := by omega
      have ht : value ds=value es := by omega
      have hs := ih es (fun x hx => hd x (by simp [hx])) (fun x hx => he x (by simp [hx])) ht
      simp [heq,hs]

theorem awards (ds : List ℕ) (hd : Valid ds) (h : value ds=777777) : ds.sum=21 := by
  have hw : Valid [0,0,4,6,1,4,6] := by simp [Valid]
  have hv : value [0,0,4,6,1,4,6]=777777 := by decide
  have hs := sum_unique ds [0,0,4,6,1,4,6] hd hw (h.trans hv.symm)
  simpa using hs
theorem attained : ∃ ds, Valid ds ∧ value ds=777777 ∧ ds.sum=21 := by
  refine ⟨[0,0,4,6,1,4,6], ?_, by decide, by decide⟩
  simp [Valid]
end LeanMathProofs.Range0201_0250.N0228
#print axioms LeanMathProofs.Range0201_0250.N0228.sum_unique
#print axioms LeanMathProofs.Range0201_0250.N0228.awards
#print axioms LeanMathProofs.Range0201_0250.N0228.attained
