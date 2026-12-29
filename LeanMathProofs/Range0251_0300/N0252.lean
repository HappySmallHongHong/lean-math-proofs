import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum
/- Source: https://pure.aber.ac.uk/ws/portalfiles/portal/26591090/Manuscript.pdf#page=21
Li–Liu credibility measure: normality, monotonicity, self-duality, and
sub-half maximality on arbitrary indexed event collections. Derive
zero-union closure and full-credibility intersection closure.
-/
namespace LeanMathProofs.Range0251_0300.N0252
open scoped ENNReal
def co {α} (A : α→Prop) := fun x=>¬ A x
def un {α} {ι : Type} (A : ι→α→Prop) := fun x=>∃ i,A i x
def inter {α} {ι : Type} (A : ι→α→Prop) := fun x=>∀ i,A i x
structure CM (α : Type) where
  cr : (α→Prop)→ℝ≥0∞
  range : ∀ A,cr A≤1
  full : cr (fun _=>True)=1
  mono : ∀ A B,(∀ x,A x→B x)→cr A≤cr B
  dual : ∀ A,cr A+cr (co A)=1
  maximal : ∀ {ι : Type} (A : ι→α→Prop),(⨆ i,cr (A i))<1/2→cr (un A)=(⨆ i,cr (A i))
theorem zeroUnion {α ι : Type} (M : CM α) (A : ι→α→Prop) (h : ∀ i,M.cr (A i)=0) :
    M.cr (un A)=0 := by
  have hs : (⨆ i,M.cr (A i))=0 := le_antisymm (iSup_le (fun i=>by rw [h i])) bot_le
  rw [M.maximal A (by rw [hs,one_div]; exact ENNReal.inv_pos.mpr (by norm_num)),hs]
theorem fullInter {α ι : Type} (M : CM α) (A : ι→α→Prop) (h : ∀ i,M.cr (A i)=1) :
    M.cr (inter A)=1 := by
  have hh : ∀ i,M.cr (co (A i))=0 := by
    intro i
    have hd:=M.dual (A i)
    rw [h i] at hd
    have hd' : (1:ℝ≥0∞)+M.cr (co (A i))=1+0 := by simpa only [add_zero] using hd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hd'
  have e : co (inter A)=un (fun i=>co (A i)) := by
    classical
    funext x; apply propext
    simp [co,inter,un,not_forall]
  have hd:=M.dual (inter A)
  rw [e,zeroUnion M (fun i=>co (A i)) hh,add_zero] at hd
  exact hd
noncomputable def witness : CM Bool := by
  classical
  exact {
    cr := fun A=>if A true then 1 else 0
    range := by intro A; by_cases h:A true <;> simp [h]
    full := by simp
    mono := by
      intro A B h
      by_cases ha : A true
      · simp [ha,h true ha]
      · simp [ha]
    dual := by intro A; by_cases h:A true <;> simp [co,h]
    maximal := by
      intro ι A h
      have hfalse : ∀ i,¬ A i true := by
        intro i hi
        have hl := le_iSup (fun i=>if A i true then (1:ℝ≥0∞) else 0) i
        rw [if_pos hi] at hl
        have hbad := lt_of_le_of_lt hl h
        have hhalf : (1:ℝ≥0∞)/2≤1 := by rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num)
        exact (not_lt_of_ge hhalf) hbad
      have hU : ¬ un A true := by intro hx; obtain ⟨i,hi⟩:=hx; exact hfalse i hi
      have hs : (⨆ i,if A i true then (1:ℝ≥0∞) else 0)=0 :=
        le_antisymm (iSup_le (fun i=>by rw [if_neg (hfalse i)])) bot_le
      simp [hU,hs]
  }
#print axioms zeroUnion
#print axioms fullInter
#print axioms witness
end LeanMathProofs.Range0251_0300.N0252
