import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Dales–Polyakov, multi-normed spaces, A1–A4, real-scalar version,
https://arxiv.org/abs/1112.5148 and https://eprints.whiterose.ac.uk/id/eprint/83379/1/1304.2096v1.pdf#page=16 .
Positive arities; include the canonical zero norm on arity zero.
Prepending zero or duplicating first coordinate is equivalent by
permutation to the source's appending formulation. -/
namespace LeanMathProofs.Range0451_0500.N0491
def headCons {V : Type} {n : Nat} (a : V) (x : Fin n→V) : Fin (n+1)→V := Fin.cases a x
structure MN (V : Type) [AddCommGroup V] [Module ℝ V] where
  p : (n : Nat)→(Fin n→V)→ℝ
  nonneg : ∀ n x,0≤p n x
  sep : ∀ n x,p n x=0↔∀ i,x i=0
  tri : ∀ n (x y : Fin n→V),p n (fun i=>x i+y i)≤p n x+p n y
  hom : ∀ n (a : ℝ) x,p n (fun i=>a • x i)= |a| * p n x
  perm : ∀ n (e : Fin n≃Fin n) x,p n (x∘e)=p n x
  diagonal : ∀ n (a : Fin n→ℝ) x M,0≤M→(∀ i,|a i|≤M)→p n (fun i=>a i • x i)≤M*p n x
  pad : ∀ n x,p (n+1) (headCons 0 x)=p n x
  dup : ∀ n (a : V) (x : Fin n→V),p (n+2) (headCons a (headCons a x))=p (n+1) (headCons a x)
variable {V : Type} [AddCommGroup V] [Module ℝ V] (M : MN V)
theorem contraction (n : Nat) (a : Fin n→ℝ) (x : Fin n→V) (h : ∀ i, |a i|≤1) :
    M.p n (fun i=>a i • x i)≤M.p n x := by simpa using M.diagonal n a x 1 zero_le_one h
theorem suppress (n : Nat) (keep : Fin n→Bool) (x : Fin n→V) :
    M.p n (fun i=>if keep i then x i else 0)≤M.p n x := by
  have h : ∀ i, |(if keep i then (1:ℝ) else 0)|≤1 := by
    intro i; cases hi : keep i <;> simp [hi]
  have hh:=contraction M n (fun i=>if keep i then 1 else 0) x h
  have e : (fun i=>(if keep i then (1:ℝ) else 0) • x i)=(fun i=>if keep i then x i else 0) := by
    funext i; cases hi : keep i <;> simp [hi]
  rw [← e]; exact hh
noncomputable def supNorm : (n : Nat)→(Fin n→ℝ)→ℝ
  | 0,_=>0
  | n+1,x=>max |x 0| (supNorm n (fun i=>x i.succ))
theorem supNonneg (n : Nat) (x : Fin n→ℝ) : 0≤supNorm n x := by
  cases n with
  | zero=>rfl
  | succ n=> exact (abs_nonneg _).trans (le_max_left _ _)
theorem supBound (n : Nat) (x : Fin n→ℝ) (t : ℝ) (ht : 0≤t) :
    supNorm n x≤t ↔ ∀ i,|x i|≤t := by
  induction n with
  | zero=>constructor; intros; exact Fin.elim0 ‹Fin 0›; intro _; exact ht
  | succ n ih=>
    change max |x 0| (supNorm n (fun i=>x i.succ))≤t ↔ _
    rw [max_le_iff,ih (fun i=>x i.succ)]
    constructor
    · rintro ⟨h,k⟩ i; exact Fin.cases h k i
    · intro h; exact ⟨h 0,fun i=>h i.succ⟩
theorem coordBound (n : Nat) (x : Fin n→ℝ) (i : Fin n) : |x i|≤supNorm n x :=
  (supBound n x _ (supNonneg n x)).mp le_rfl i
noncomputable def model : MN ℝ where
  p:=supNorm
  nonneg:=supNonneg
  sep:=by
    intro n x; constructor
    · intro h i; exact abs_eq_zero.mp (le_antisymm (by simpa [h] using coordBound n x i) (abs_nonneg _))
    · intro h
      apply le_antisymm _ (supNonneg n x)
      apply (supBound n x 0 le_rfl).mpr
      intro i; simp [h i]
  tri:=by
    intro n x y
    apply (supBound n _ _ (add_nonneg (supNonneg n x) (supNonneg n y))).mpr
    intro i; exact (abs_add_le _ _).trans (add_le_add (coordBound n x i) (coordBound n y i))
  hom:=by
    intro n a x
    induction n with
    | zero=>simp [supNorm]
    | succ n ih=>
      change max |a*x 0| (supNorm n (fun i=>a • x i.succ))=|a| * max |x 0| (supNorm n (fun i=>x i.succ))
      rw [ih (fun i=>x i.succ),abs_mul,mul_max_of_nonneg _ _ (abs_nonneg a)]
  perm:=by
    intro n e x
    apply le_antisymm
    · exact (supBound n _ _ (supNonneg n x)).mpr (fun i=>coordBound n x (e i))
    · apply (supBound n _ _ (supNonneg n (x∘e))).mpr
      intro i
      simpa using coordBound n (x∘e) (e.symm i)
  diagonal:=by
    intro n a x M hM h
    apply (supBound n _ _ (mul_nonneg hM (supNonneg n x))).mpr
    intro i
    change |a i*x i|≤M*supNorm n x
    rw [abs_mul]
    exact mul_le_mul (h i) (coordBound n x i) (abs_nonneg _) hM
  pad:=by
    intro n x
    change max |(0:ℝ)| (supNorm n x)=supNorm n x
    rw [abs_zero,max_eq_right (supNonneg n x)]
  dup:=by
    intro n a x
    change max |a| (max |a| (supNorm n x))=max |a| (supNorm n x)
    rw [← max_assoc,max_self]
#print axioms contraction
#print axioms suppress
#print axioms coordBound
#print axioms model
end LeanMathProofs.Range0451_0500.N0491
