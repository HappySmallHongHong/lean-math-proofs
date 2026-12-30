import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2023-nov-gutsQ22.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2023/nov/guts/problems.pdf#page=4
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2023/nov/guts/solutions.pdf#page=11
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1837
open BigOperators

abbrev Mask := Fin 6→Bool
abbrev Grid := Fin 6→Fin 6→Bool
def nonzero (m:Mask) : Prop := ∃ i,m i=true
instance (m:Mask):Decidable (nonzero m):=by unfold nonzero; infer_instance
def masks : Finset Mask := Finset.univ.filter nonzero
def grid (p:Mask×Mask):Grid := fun i j=>p.1 i && p.2 j
def off : Grid := fun _ _=>false
theorem inj (p q:Mask×Mask) (hp:p∈masks.product masks) (hq:q∈masks.product masks) (h:grid p=grid q) : p=q := by
  have hp':nonzero p.1 ∧ nonzero p.2 := by simpa [masks] using hp
  have hq':nonzero q.1 ∧ nonzero q.2 := by simpa [masks] using hq
  rcases hp'.1 with ⟨ip,hip⟩;rcases hp'.2 with ⟨jp,hjp⟩;rcases hq'.1 with ⟨iq,hiq⟩;rcases hq'.2 with ⟨jq,hjq⟩
  have hh (i j:Fin 6):(p.1 i && p.2 j)=(q.1 i && q.2 j) := congrFun (congrFun h i) j
  have e:=hh ip jp; rw [hip,hjp] at e
  have eqp : q.1 ip=true ∧ q.2 jp=true := by simpa using e.symm
  apply Prod.ext
  · funext i; simpa [hjp,eqp.2] using hh i jp
  · funext j; simpa [hip,eqp.1] using hh ip j
theorem nonoff (p:Mask×Mask) (hp:p∈masks.product masks) : grid p≠off := by
  have hp':nonzero p.1 ∧ nonzero p.2 := by simpa [masks] using hp
  rcases hp'.1 with ⟨i,hi⟩;rcases hp'.2 with ⟨j,hj⟩
  intro h; have e:=congrFun (congrFun h i) j; simp [grid,off,hi,hj] at e
theorem cover (p:Mask×Mask) : grid p=off ∨ p∈masks.product masks := by
  by_cases h1:nonzero p.1 <;> by_cases h2:nonzero p.2
  · right; simp [masks,h1,h2]
  all_goals left; funext i j; unfold grid off nonzero at *; push_neg at *; simp [h1,h2]
def allConfigs : Finset Grid := (Finset.univ : Finset (Mask×Mask)).image grid
theorem config_eq : allConfigs=insert off ((masks.product masks).image grid) := by
  ext g; simp only [allConfigs,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨p,rfl⟩; rcases cover p with h|h
    · exact Or.inl h
    · exact Or.inr ⟨p,h,rfl⟩
  · rintro (rfl|⟨p,h,rfl⟩)
    · exact ⟨(fun _=>false,fun _=>false),rfl⟩
    · exact ⟨p,rfl⟩
theorem answer : allConfigs.card=3970 := by
  rw [config_eq,Finset.card_insert_of_not_mem]
  · rw [Finset.card_image_of_injOn (fun p hp q hq h=>inj p q hp hq h)]
    change (masks ×ˢ masks).card+1=3970
    rw [Finset.card_product]
    have hc:masks.card=63:=by decide
    rw [hc]
  · simp only [Finset.mem_image,not_exists]; intro p hp; exact nonoff p hp.1 hp.2
#print axioms inj
#print axioms nonoff
#print axioms cover
#print axioms config_eq
#print axioms answer

end LeanMathProofs.Range1801_1850.N1837
