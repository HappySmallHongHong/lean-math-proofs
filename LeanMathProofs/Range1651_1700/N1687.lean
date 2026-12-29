import Mathlib
namespace LeanMathProofs.Range1651_1700.N1687
noncomputable section
structure ReferencePair where
  a : ℝ
  b : ℝ
  ha : 0<a
  hb : 0<b
def exampleRef : ReferencePair := ⟨1,4,by norm_num,by norm_num⟩
def utility (u v : ℝ) :=
  (u+v)/(1+(1-u/(u+v))/(u/(u+v))+(1-v/(u+v))/(v/(u+v)))
def score (r : ReferencePair) (s : ℝ) := utility (s/r.a) (s/r.b)

theorem simplified (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    utility u v = (u+v)*u*v/(u^2+u*v+v^2) := by
  unfold utility
  have hn : u+v≠0 := ne_of_gt (by linarith)
  have hd : 0<u^2+u*v+v^2 := by positivity
  have he : 1+(1-u/(u+v))/(u/(u+v))+(1-v/(u+v))/(v/(u+v))=(u^2+u*v+v^2)/(u*v) := by
    field_simp [ne_of_gt hu,ne_of_gt hv,hn]
    ring
  rw [he,div_div_eq_mul_div]
  ring

theorem score_linear (r : ReferencePair) (s : ℝ) (hs : 0<s) :
    score r s = s*((r.a+r.b)/(r.a^2+r.a*r.b+r.b^2)) := by
  unfold score
  rw [simplified _ _ (div_pos hs r.ha) (div_pos hs r.hb)]
  have ha := ne_of_gt r.ha
  have hb := ne_of_gt r.hb
  have hden : 0 < r.a^2+r.a*r.b+r.b^2 := by
    have h1 := r.ha
    have h2 := r.hb
    positivity
  have hden2 : 0 < (s/r.a)^2+(s/r.a)*(s/r.b)+(s/r.b)^2 := by
    have h1 := r.ha
    have h2 := r.hb
    positivity
  apply (div_eq_iff (ne_of_gt hden2)).mpr
  field_simp [ha,hb,ne_of_gt hden]
  ring

theorem preserved_order (r : ReferencePair) (s t : ℝ) (hs : 0<s) (ht : 0<t) :
    score r s < score r t ↔ s<t := by
  rw [score_linear _ _ hs,score_linear _ _ ht]
  exact mul_lt_mul_right (by have ha:=r.ha; have hb:=r.hb; positivity)

#print axioms simplified
#print axioms score_linear
#print axioms preserved_order
end
end LeanMathProofs.Range1651_1700.N1687
