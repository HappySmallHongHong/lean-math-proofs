import Mathlib
/-! Bowling and Low DML17 (2026) 1–6. Cozonal face-incidence labels, exact K4 tetrahedral planar face scheme and cube with two incident opposite side color groups. Degree-three/degree-four local conditions. -/
namespace LeanMathProofs.Range1851_1900.N1854
def valid {v f : ℕ} (inc : Fin v → Fin f → Bool) (l : Fin f → Fin 2) : Prop :=
  ∀ i : Fin v, (∑ j : Fin f, if inc i j then (l j).val + 1 else 0) % 3=0
def tetra (i j : Fin 4) : Bool := decide (i≠j)
theorem tetra_constant (l : Fin 4 → Fin 2) (h : valid tetra l) :
    ∀ i j, l i=l j := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp [tetra,Fin.sum_univ_four] at h0 h1 h2 h3
  have hb0 := (l 0).isLt
  have hb1 := (l 1).isLt
  have hb2 := (l 2).isLt
  have hb3 := (l 3).isLt
  have e1 : l 1=l 0 := Fin.ext (by omega)
  have e2 : l 2=l 0 := Fin.ext (by omega)
  have e3 : l 3=l 0 := Fin.ext (by omega)
  intro i j
  have hh (x : Fin 4) : l x=l 0 := by fin_cases x <;> first | rfl | exact e1 | exact e2 | exact e3
  exact (hh i).trans (hh j).symm
theorem tetra_witness : valid tetra (fun _ => (0 : Fin 2)) := by
  intro i; fin_cases i <;> decide
theorem local_four (a b c d : Fin 2) :
    ((a.val+1)+(b.val+1)+(c.val+1)+(d.val+1)) % 3=0 ↔
    a.val+b.val+c.val+d.val=2 := by
  have ha:=a.isLt;have hb:=b.isLt;have hc:=c.isLt;have hd:=d.isLt
  omega
#print axioms LeanMathProofs.Range1851_1900.N1854.tetra_constant
#print axioms LeanMathProofs.Range1851_1900.N1854.tetra_witness
#print axioms LeanMathProofs.Range1851_1900.N1854.local_four
end LeanMathProofs.Range1851_1900.N1854
