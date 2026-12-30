import Mathlib
/-! Kazuhide Matsuda, INTEGERS26 (2026) A154, Theorem2 p3. Exact limited scope: Actual finite 2×2 matrices over ZMod2 of determinant1; six residues and source three-element kernel-residue subgroup closure, two disjoint explicit cosets partition whole residue group; cyclic generator powers. Does not formalize analytic eta multiplier or infinite modular-group kernel equivalence. -/
namespace LeanMathProofs.Range1951_2000.N1986

abbrev Mat := Fin 2 → Fin 2 → ZMod 2
def sl : Finset Mat := Finset.univ.filter fun a => a 0 0*a 1 1-a 0 1*a 1 0=1
def I : Mat := !![1,0;0,1]
def C : Mat := !![0,1;1,1]
def D : Mat := !![1,1;1,0]
def U : Mat := !![1,1;0,1]
def mul (a b:Mat) : Mat := fun i j=>a i 0*b 0 j+a i 1*b 1 j
def K : Finset Mat := {I,C,D}
theorem six : sl.card=6 := by decide
theorem kernel_residue_subgroup : K⊆sl ∧ (Finset.univ : Finset (Mat×Mat)).filter (fun p=>p.1∈K ∧ p.2∈K ∧ mul p.1 p.2∉K)=∅ := by decide
theorem two_cosets : K ∪ K.image (mul U)=sl ∧ Disjoint K (K.image (mul U)) := by decide
theorem cyclic_kernel : mul C C=D ∧ mul C D=I := by decide

#print axioms LeanMathProofs.Range1951_2000.N1986.six
#print axioms LeanMathProofs.Range1951_2000.N1986.kernel_residue_subgroup
#print axioms LeanMathProofs.Range1951_2000.N1986.two_cosets
#print axioms LeanMathProofs.Range1951_2000.N1986.cyclic_kernel
end LeanMathProofs.Range1951_2000.N1986
