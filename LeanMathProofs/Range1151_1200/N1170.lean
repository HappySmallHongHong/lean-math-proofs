import Mathlib.Tactic
/-! CMS COMC 2004 B2(c) exam p.3. Domain of the radical equation explicit;
classify exactly two real solutions.
https://cms.math.ca/wp-content/uploads/2024/06/comc2004-exam-en.pdf#page=3 -/
namespace LeanMathProofs.Range1151_1200.N1170
def valid (c x:ℝ):Prop :=
  0≤8*x^2-32*x-8*c ∧ x^2-4*x-c-Real.sqrt (8*x^2-32*x-8*c)=0
theorem reduction (c x:ℝ) : valid c x ↔ (x-2)^2=c+4 ∨ (x-2)^2=c+12 := by
  unfold valid
  constructor
  · rintro ⟨h,hq⟩
    have hs:=Real.sq_sqrt h
    have he:(x^2-4*x-c)^2=8*(x^2-4*x-c) := by
      have h' : x^2-4*x-c=Real.sqrt (8*x^2-32*x-8*c):=by linarith
      rw [h']; nlinarith [hs,h']
    have hfac:(x^2-4*x-c)*(x^2-4*x-c-8)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0|h8
    · left; nlinarith
    · right; nlinarith
  · rintro (h|h)
    · have he:8*x^2-32*x-8*c=0:=by nlinarith
      rw [he,Real.sqrt_zero];constructor <;> nlinarith
    · have he:8*x^2-32*x-8*c=64:=by nlinarith
      rw [he,show Real.sqrt 64=8 by norm_num];constructor <;> nlinarith
def exactlyTwo (c:ℝ):Prop := ∃ u v:ℝ, u≠v ∧ ∀ x, valid c x ↔ x=u∨x=v
theorem classification (c:ℝ) : exactlyTwo c ↔ -12<c ∧ c< -4 := by
  constructor
  · rintro ⟨u,v,huv,h⟩
    have hU : valid c u := (h u).mpr (Or.inl rfl)
    have hV : valid c v := (h v).mpr (Or.inr rfl)
    rw [reduction] at hU hV
    have hlo:-12<c := by
      by_contra! hh
      have hu:u=2:=by rcases hU with hU|hU <;> nlinarith [sq_nonneg (u-2)]
      have hv:v=2:=by rcases hV with hV|hV <;> nlinarith [sq_nonneg (v-2)]
      exact huv (hu.trans hv.symm)
    have hhi:c< -4 := by
      by_contra! hh
      let s:=Real.sqrt (c+12)
      let t:=Real.sqrt (c+4)
      have hs:s^2=c+12 := Real.sq_sqrt (by linarith)
      have ht:t^2=c+4 := Real.sq_sqrt (by linarith)
      have hs0:0<s := Real.sqrt_pos.2 (by linarith)
      have ht0:0≤t := Real.sqrt_nonneg _
      have hst:t<s := by
        by_contra! h'
        have he:=pow_le_pow_left₀ hs0.le h' 2
        linarith
      have h1:valid c (2+s) := (reduction c _).mpr (Or.inr (by nlinarith))
      have h2:valid c (2-s) := (reduction c _).mpr (Or.inr (by nlinarith))
      have h3:valid c (2+t) := (reduction c _).mpr (Or.inl (by nlinarith))
      rcases (h _).mp h1 with ha|ha <;>
      rcases (h _).mp h2 with hb|hb <;>
      rcases (h _).mp h3 with hc|hc <;> linarith
    exact ⟨hlo,hhi⟩
  · rintro ⟨hl,hh⟩
    let s:=Real.sqrt (c+12)
    have hs:s^2=c+12 := Real.sq_sqrt (by linarith)
    have hp:0<s := Real.sqrt_pos.2 (by linarith)
    refine ⟨2+s,2-s,by linarith,?_⟩
    intro x
    rw [reduction]
    constructor
    · rintro (he|he)
      · nlinarith [sq_nonneg (x-2)]
      · have hfac:(x-2-s)*(x-2+s)=0:=by nlinarith
        rcases mul_eq_zero.mp hfac with h0|h0
        · left;linarith
        · right;linarith
    · rintro (rfl|rfl) <;> right <;> nlinarith
#print axioms reduction
#print axioms classification
end LeanMathProofs.Range1151_1200.N1170
