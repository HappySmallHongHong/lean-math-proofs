import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Thomson, A new characterization of the proportional rule for claims
problems, composition down and self-duality,
https://www.sciencedirect.com/science/article/pii/S016517651630249X .
Two claimant specialization with all valid nonnegative claims and
estate. Derive estate monotonicity and midpoint division. -/
namespace LeanMathProofs.Range0501_0550.N0515
def valid (a b e : ℝ) := 0≤a∧0≤b∧0≤e∧e≤a+b
structure Rule where
  R : ℝ→ℝ→ℝ→ℝ×ℝ
  bounds : ∀ a b e,valid a b e→(0≤(R a b e).1∧(R a b e).1≤a) ∧ (0≤(R a b e).2∧(R a b e).2≤b)
  efficiency : ∀ a b e,valid a b e→(R a b e).1+(R a b e).2=e
  down : ∀ a b e f,valid a b e→0≤f→f≤e→R a b f=R (R a b e).1 (R a b e).2 f
  dual : ∀ a b e,valid a b e→R a b (a+b-e)=(a-(R a b e).1,b-(R a b e).2)
theorem estateMono (R : Rule) (a b e f : ℝ) (h : valid a b e) (hf : 0≤f) (hle : f≤e) :
    (R.R a b f).1≤(R.R a b e).1 ∧ (R.R a b f).2≤(R.R a b e).2 := by
  have hb:=R.bounds a b e h
  have he:=R.efficiency a b e h
  have hv : valid (R.R a b e).1 (R.R a b e).2 f := ⟨hb.1.1,hb.2.1,hf,by linarith⟩
  have ho := R.bounds _ _ _ hv
  rw [R.down a b e f h hf hle]
  exact ⟨ho.1.2,ho.2.2⟩
theorem halfEstate (R : Rule) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    R.R a b ((a+b)/2)=(a/2,b/2) := by
  have h : valid a b ((a+b)/2) := ⟨ha,hb,by linarith,by linarith⟩
  have e : a+b-(a+b)/2=(a+b)/2 := by ring
  have hd:=R.dual a b _ h
  rw [e] at hd
  apply Prod.ext
  · have hh:=congrArg Prod.fst hd; dsimp at hh; linarith
  · have hh:=congrArg Prod.snd hd; dsimp at hh; linarith
noncomputable def prop (a b e : ℝ) : ℝ×ℝ := (a*e/(a+b),b*e/(a+b))
theorem zeroClaims (a b e : ℝ) (h : valid a b e) (ht : a+b=0) : a=0∧b=0∧e=0 :=
 ⟨by linarith [h.1,h.2.1],by linarith [h.1,h.2.1],by linarith [h.2.2.1,h.2.2.2]⟩
noncomputable def model : Rule where
  R:=prop
  bounds:=by
    intro a b e h
    by_cases ht : a+b=0
    · obtain ⟨ha,hb,he⟩:=zeroClaims a b e h ht; simp [prop,ha,hb,he]
    · have hp : 0<a+b := lt_of_le_of_ne (add_nonneg h.1 h.2.1) (Ne.symm ht)
      dsimp [prop]
      refine ⟨⟨div_nonneg (mul_nonneg h.1 h.2.2.1) (le_of_lt hp),?_⟩,⟨div_nonneg (mul_nonneg h.2.1 h.2.2.1) (le_of_lt hp),?_⟩⟩
      · exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left h.2.2.2 h.1)
      · exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left h.2.2.2 h.2.1)
  efficiency:=by
    intro a b e h
    by_cases ht : a+b=0
    · obtain ⟨ha,hb,he⟩:=zeroClaims a b e h ht; simp [prop,ha,hb,he]
    · unfold prop; dsimp; field_simp [ht]; ring
  down:=by
    intro a b e f h hf hfe
    by_cases hz : e=0
    · have hzf : f=0 := by linarith
      simp [prop,hz,hzf]
    · have ht : a+b≠0 := by intro he; exact hz (zeroClaims a b e h he).2.2
      have hs : a*e/(a+b)+b*e/(a+b)=e := by field_simp [ht]; ring
      apply Prod.ext <;> dsimp [prop] <;> rw [hs] <;> field_simp [ht,hz] <;> ring
  dual:=by
    intro a b e h
    by_cases ht : a+b=0
    · obtain ⟨ha,hb,he⟩:=zeroClaims a b e h ht; simp [prop,ha,hb,he]
    · apply Prod.ext <;> dsimp [prop] <;> field_simp [ht] <;> ring
#print axioms estateMono
#print axioms halfEstate
#print axioms model
end LeanMathProofs.Range0501_0550.N0515
