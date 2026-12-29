import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Basic
/- Wehrung, A solution to Dilworth's congruence lattice problem, §2,
https://arxiv.org/pdf/math/0601059 and lecture definition
https://wehrungf.users.lmno.cnrs.fr/fichiers/07CLP_Pres.pdf#page=49 .
Weak distributivity at every point, modified Schmidt definition.
-/
namespace LeanMathProofs.Range1151_1200.N1161
variable {S T U : Type*} [SemilatticeSup S] [SemilatticeSup T] [SemilatticeSup U]
def JoinPreserving (f : S → T) : Prop := ∀ a b, f (a⊔b)=f a⊔f b
def Weak (f : S → T) : Prop := JoinPreserving f ∧ ∀ x y z, f x≤y⊔z →
    ∃ u v, x≤u⊔v ∧ f u≤y ∧ f v≤z
theorem monotone {f : S→T} (hf : JoinPreserving f) : Monotone f := by
  intro a b h
  have he := hf a b
  rw [sup_eq_right.mpr h] at he
  exact he ▸ le_sup_left
theorem comp {f : S→T} {g : T→U} (hf : Weak f) (hg : Weak g) : Weak (g ∘ f) := by
  refine ⟨?_,?_⟩
  · intro a b
    change g (f (a⊔b))=g (f a)⊔g (f b)
    rw [hf.1,hg.1]
  · intro x y z h
    obtain ⟨a,b,hab,ha,hb⟩ := hg.2 (f x) y z h
    obtain ⟨u,v,huv,hu,hv⟩ := hf.2 x a b hab
    exact ⟨u,v,huv,((monotone hg.1) hu).trans ha,((monotone hg.1) hv).trans hb⟩
theorem projection : Weak (fun x : Bool×Bool => x.1) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro x y z h
  refine ⟨(y,x.2),(z,x.2),?_,le_rfl,le_rfl⟩
  exact ⟨h,le_sup_left⟩
theorem diagonal_counterexample : ¬ Weak (fun b : Bool => (b,b)) := by
  intro h
  obtain ⟨u,v,hh,hu,hv⟩ := h.2 true (true,false) (false,true) (by decide)
  cases u <;> cases v <;> contradiction
#print axioms comp
#print axioms projection
#print axioms diagonal_counterexample
end LeanMathProofs.Range1151_1200.N1161
