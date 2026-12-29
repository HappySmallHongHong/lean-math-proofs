import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Foster–Vohra, An Axiomatic Characterization of a Class of Locations
in Tree Networks, Operations Research, pp.348–349:
https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Axiomatic-characterization.pdf#page=3
Two-customer path specialization. With TI, the location is represented
by its distance from the left endpoint; U, CS, CN and PM are imposed
on endpoint weights. Reversal of labels reverses this coordinate.
-/
namespace LeanMathProofs.Range0751_0800.N0799
def valid (a b : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b
structure Rule where
  pos : ℝ → ℝ → ℝ → ℝ
  between : ∀ d a b, 0 < d → valid a b → 0 ≤ pos d a b ∧ pos d a b ≤ d
  left : ∀ d a, 0 < d → 0 < a → pos d a 0 = 0
  right : ∀ d b, 0 < d → 0 < b → pos d 0 b = d
  reversal : ∀ d a b, 0 < d → valid a b → pos d a b + pos d b a = d
  consistency : ∀ d a b c e, 0 < d → valid a b → valid c e →
    pos d a b = pos d c e → pos d (a+c) (b+e) = pos d a b
  continuity : ∀ d, 0 < d → ContinuousOn (fun w : ℝ × ℝ => pos d w.1 w.2)
    {w | valid w.1 w.2}
  population : ∀ d a b c, 0 < d → valid a b → valid a c →
    0 < pos d a b → pos d a b < d → b < c → pos d a b < pos d a c

theorem replication (L : Rule) (d a b : ℝ) (hd : 0 < d) (hab : valid a b)
    (n : ℕ) (hn : 0 < n) : L.pos d ((n : ℝ)*a) ((n : ℝ)*b) = L.pos d a b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp
    · have hn' : 0 < n := by omega
      have hnr : 0 < (n : ℝ) := by exact_mod_cast hn'
      have hv : valid ((n : ℝ)*a) ((n : ℝ)*b) :=
        ⟨mul_nonneg hnr.le hab.1,mul_nonneg hnr.le hab.2.1,by rw [← mul_add]; exact mul_pos hnr hab.2.2⟩
      have hC := L.consistency d ((n : ℝ)*a) ((n : ℝ)*b) a b hd hv hab (ih hn')
      rw [ih hn'] at hC
      simpa [Nat.cast_succ,add_mul] using hC

noncomputable def model : Rule where
  pos d a b := d*b/(a+b)
  between := by
    intro d a b hd h
    refine ⟨div_nonneg (mul_nonneg hd.le h.2.1) h.2.2.le,?_⟩
    exact (div_le_iff₀ h.2.2).mpr (by nlinarith [mul_nonneg hd.le h.1])
  left := by intros; simp
  right := by
    intro d b hd hb
    simp [hb.ne']
  reversal := by
    intro d a b hd h
    have hh : a+b ≠ 0 := h.2.2.ne'
    have hh' : b+a ≠ 0 := by rwa [add_comm]
    field_simp [hh,hh']
    ring
  consistency := by
    intro d a b c e hd h1 h2 H
    have h3 : 0 < (a+c)+(b+e) := by linarith [h1.2.2,h2.2.2]
    have he := (div_eq_div_iff h1.2.2.ne' h2.2.2.ne').mp H
    apply (div_eq_div_iff h3.ne' h1.2.2.ne').mpr
    linear_combination -he
  continuity := by
    intro d hd
    apply ContinuousOn.div (continuous_const.mul continuous_snd).continuousOn
      (continuous_fst.add continuous_snd).continuousOn
    intro w hw
    exact hw.2.2.ne'
  population := by
    intro d a b c hd h1 h2 hp hp' hb
    have ha : 0 < a := by
      by_contra! ha
      have h0 : a = 0 := le_antisymm ha h1.1
      rw [h0,zero_add] at hp'
      have hbp : 0 < b := by linarith [h1.2.2]
      field_simp [hbp.ne'] at hp'
    apply (div_lt_div_iff₀ h1.2.2 h2.2.2).mpr
    have h := mul_pos (mul_pos hd ha) (sub_pos.mpr hb)
    nlinarith

theorem concrete : model.pos 10 1 3 = 15/2 := by norm_num [model]
#print axioms replication
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0751_0800.N0799
