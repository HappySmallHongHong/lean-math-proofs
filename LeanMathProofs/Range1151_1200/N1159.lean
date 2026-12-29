import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Uniquely weakly nil-clean rings, Proposition 2.18, p.185.
https://dergipark.org.tr/tr/download/article-file/281315#page=6
For weak nil-clean index at most 2, every idempotent e satisfies
2*e*s*(1-e)=0 for all s. Index is expressed by the pigeonhole condition
on idempotents in weakly nil-clean representations. -/
namespace LeanMathProofs.Range1151_1200.N1159
variable {R : Type*} [Ring R]

def Witness (a e : R) : Prop :=
  IsIdempotentElem e ∧ (IsNilpotent (a-e) ∨ IsNilpotent (a+e))

def IndexLETwo : Prop :=
  ∀ a e f g : R, Witness a e → Witness a f → Witness a g →
    e=f ∨ e=g ∨ f=g

theorem peirce_witness {e : R} (he : IsIdempotentElem e) (s : R) :
    Witness e (e-e*s*(1-e)) := by
  change e*e=e at he
  let p := e*s*(1-e)
  have hp : p*p=0 := by
    dsimp [p]
    calc
      _ = e*s*(e-e*e)*s*(1-e) := by noncomm_ring
      _ = 0 := by rw [he,sub_self]; simp
  have hpe : p*e=0 := by
    dsimp [p]
    calc
      _ = e*s*(e-e*e) := by noncomm_ring
      _ = 0 := by rw [he,sub_self,mul_zero]
  have hep : e*p=p := by dsimp [p]; rw [← mul_assoc,← mul_assoc,he]
  change Witness e (e-p)
  constructor
  · change (e-p)*(e-p)=e-p
    rw [sub_mul,mul_sub,mul_sub,he,hep,hpe,hp]; simp
  · left
    rw [sub_sub_cancel]
    exact ⟨2, by rw [pow_two,hp]⟩

theorem peirce_double_zero (h : IndexLETwo (R := R))
    {e : R} (he : IsIdempotentElem e) (s : R) :
    (2:R)*e*s*(1-e)=0 := by
  let p := e*s*(1-e)
  have w0 : Witness e e := ⟨he, Or.inl (by rw [sub_self]; exact ⟨1, by simp⟩)⟩
  have w1 := peirce_witness he s
  have w2 := peirce_witness he (s+s)
  have H : e*(s+s)*(1-e)=p+p := by dsimp [p]; noncomm_ring
  rw [H] at w2
  change Witness e (e-p) at w1
  have hzero : p+p=0 := by
    rcases h e e (e-p) (e-(p+p)) w0 w1 w2 with h1 | h2 | h3
    · have h0 : p=0 := calc
        p = e-(e-p) := by abel
        _ = 0 := by rw [← h1,sub_self]
      simp [h0]
    · calc
        p+p = e-(e-(p+p)) := by abel
        _ = 0 := by rw [← h2,sub_self]
    · have h0 : p=0 := calc
        p = (e-p)-(e-(p+p)) := by abel
        _ = 0 := by rw [h3,sub_self]
      simp [h0]
  calc
    _ = p+p := by dsimp [p]; noncomm_ring
    _ = 0 := hzero

#print axioms peirce_witness
#print axioms peirce_double_zero
end LeanMathProofs.Range1151_1200.N1159
