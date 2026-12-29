import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Tversky, Elimination by Aspects: A Theory of Choice (1972), DOI
10.1037/h0032955, author's collected reprint, three-alternative recursion:
https://cseweb.ucsd.edu/~gary/PAPER-SUGGESTIONS/Preference%2C%20Belief%2C%20and%20Similarity%20Selected%20Writings%20%28Bradford%20Books%29.pdf#page=486 .
Three options A,B,C with unique positive aspect weights a,b,c and a
positive aspect d shared by exactly A and B. Selection of an aspect is
proportional to weight among distinguishing aspects; remove options
without it, recurse on survivors. Numerical recursion axioms on all
three pair menus and triple. We derive unique probabilities,
normalization, and a strict similarity effect violating Luce IIA.
Not the unrestricted observable-choice axiom characterization. -/
namespace LeanMathProofs.Range0951_1000.N0979
structure Aspects where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0<a
  hb : 0<b
  hc : 0<c
  hd : 0<d

structure EBA (W : Aspects) where
  ab : ℝ
  ac : ℝ
  bc : ℝ
  pa : ℝ
  pb : ℝ
  pc : ℝ
  abRule : ab=W.a/(W.a+W.b)
  acRule : ac=(W.a+W.d)/(W.a+W.d+W.c)
  bcRule : bc=(W.b+W.d)/(W.b+W.d+W.c)
  aRule : pa=(W.a+W.d*ab)/(W.a+W.b+W.c+W.d)
  bRule : pb=(W.b+W.d*(1-ab))/(W.a+W.b+W.c+W.d)
  cRule : pc=W.c/(W.a+W.b+W.c+W.d)

theorem unique (W : Aspects) (X Y : EBA W) : X=Y := by
  have hab := X.abRule.trans Y.abRule.symm
  have hac := X.acRule.trans Y.acRule.symm
  have hbc := X.bcRule.trans Y.bcRule.symm
  have ha : X.pa=Y.pa := by rw [X.aRule,hab,Y.aRule]
  have hb : X.pb=Y.pb := by rw [X.bRule,hab,Y.bRule]
  have hc := X.cRule.trans Y.cRule.symm
  cases X; cases Y; simp_all

theorem normalized (W : Aspects) (E : EBA W) : E.pa+E.pb+E.pc=1 := by
  rw [E.aRule,E.bRule,E.cRule]
  have h : 0<W.a+W.b+W.c+W.d := by linarith [W.ha,W.hb,W.hc,W.hd]
  field_simp [h.ne']
  ring

theorem sharedAspectEffect (W : Aspects) (E : EBA W) :
    E.pa/E.pc < E.ac/(1-E.ac) := by
  rw [E.aRule,E.cRule,E.acRule,E.abRule]
  have hab : 0<W.a+W.b := add_pos W.ha W.hb
  have htotal : 0<W.a+W.b+W.c+W.d := by linarith [W.ha,W.hb,W.hc,W.hd]
  have hac : 0<W.a+W.d+W.c := by linarith [W.ha,W.hc,W.hd]
  have h₁ : (W.a+W.d*(W.a/(W.a+W.b)))/(W.a+W.b+W.c+W.d) /
    (W.c/(W.a+W.b+W.c+W.d))=(W.a+W.d*(W.a/(W.a+W.b)))/W.c := by
      field_simp [W.hc.ne',htotal.ne',hab.ne']; ring
  have h₂ : 1-(W.a+W.d)/(W.a+W.d+W.c)=W.c/(W.a+W.d+W.c) := by field_simp [hac.ne']
  rw [h₁,h₂]
  have h₃ : (W.a+W.d)/(W.a+W.d+W.c)/(W.c/(W.a+W.d+W.c))=(W.a+W.d)/W.c := by
    field_simp [W.hc.ne',hac.ne']
  rw [h₃]
  apply div_lt_div_of_pos_right _ W.hc
  have h4 : W.a/(W.a+W.b)<1 := (div_lt_iff₀ hab).2 (by linarith [W.hb])
  linarith [mul_lt_mul_of_pos_left h4 W.hd]

noncomputable def model (W : Aspects) : EBA W where
  ab := W.a/(W.a+W.b)
  ac := (W.a+W.d)/(W.a+W.d+W.c)
  bc := (W.b+W.d)/(W.b+W.d+W.c)
  pa := (W.a+W.d*(W.a/(W.a+W.b)))/(W.a+W.b+W.c+W.d)
  pb := (W.b+W.d*(1-W.a/(W.a+W.b)))/(W.a+W.b+W.c+W.d)
  pc := W.c/(W.a+W.b+W.c+W.d)
  abRule := rfl
  acRule := rfl
  bcRule := rfl
  aRule := rfl
  bRule := rfl
  cRule := rfl

def unitWeights : Aspects := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem concrete : (model unitWeights).pa=3/8 ∧ (model unitWeights).pc=1/4 ∧ (model unitWeights).ac=2/3 := by
  norm_num [model,unitWeights]

#print axioms unique
#print axioms normalized
#print axioms sharedAspectEffect
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0951_1000.N0979
