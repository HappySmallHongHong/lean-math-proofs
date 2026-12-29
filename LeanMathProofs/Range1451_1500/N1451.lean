import Mathlib.Tactic

namespace LeanMathProofs.Range1451_1500.N1451
/-! UKMT Junior Mathematical Olympiad 2024 B3. Arrange integers 1..n around circle, adjacent numbers have opposite parity and never differ by 1. Represent cyclic ordering by a bijective labeling on Fin n (label = value+1).
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Questions.pdf#page=3 -/
def good (a b : ℕ) : Prop := a%2≠b%2 ∧ a+1≠b ∧ b+1≠a
instance (a b : ℕ) : Decidable (good a b) := by unfold good; infer_instance
def valid {n : ℕ} [NeZero n] (f : Fin n → Fin n) : Prop :=
    Function.Bijective f ∧ ∀ i : Fin n, good (f i).val (f (i+1)).val
theorem min_bound (n : ℕ) [NeZero n] (hn : 2≤n) (f : Fin n → Fin n) (h : valid f) : 8≤n := by
  have hgood := h.2
  by_cases htwo : n=2
  · subst n
    have hh := hgood (0 : Fin 2)
    have hne : f 0≠f 1 := h.1.1.ne (by intro he; have he' := congrArg Fin.val he; norm_num at he')
    have h0 := (f 0).isLt
    have h1 := (f 1).isLt
    change good (f 0).val (f 1).val at hh
    unfold good at hh
    have : (f 0).val ≠ (f 1).val := fun h => hne (Fin.ext h)
    omega
  have hn3 : 2<n := by omega
  obtain ⟨p,hp0⟩ := h.1.2 ⟨2,hn3⟩
  have hp : (f p).val=2 := congrArg Fin.val hp0
  let r : Fin n := p+1
  let l : Fin n := p-1
  have hlp : l+1=p := by dsimp [l]; exact sub_add_cancel p 1
  have hrl : r≠l := by
    intro he
    have hh : (p+1)+1=p := by
      calc (p+1)+1=r+1 := rfl
           _=l+1 := congrArg (fun i:Fin n=>i+1) he
           _=p := hlp
    have hz : (1 : Fin n)+1=0 := by
      apply add_left_cancel (a:=p)
      simpa [←add_assoc] using hh
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_add,Fin.val_one' n,Fin.val_zero] at hz'
    have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hz'
    have hmod2 : (1+1)%n=2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hr := hgood p
  have hl := hgood l
  rw [hlp] at hl
  change good (f p).val (f r).val at hr
  rw [hp] at hr hl
  unfold good at hr hl
  have hdiff : (f r).val≠(f l).val := fun z => hrl (h.1.1 (Fin.ext z))
  have hR := (f r).isLt
  have hL := (f l).isLt
  omega
def cycle8 (i : Fin 8) : Fin 8 := (![0,5,2,7,4,1,6,3] : Fin 8→Fin 8) i
theorem attainable : valid cycle8 := by
  unfold valid Function.Bijective Function.Injective Function.Surjective
  decide
#print axioms min_bound
#print axioms attainable
end LeanMathProofs.Range1451_1500.N1451
