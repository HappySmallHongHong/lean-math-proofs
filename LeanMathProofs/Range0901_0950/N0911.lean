import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Manzini and Mariotti, Stochastic Choice and Consideration Sets,
Econometrica 82 (2014) 1153–1176, DOI 10.3982/ECTA10575.
https://www.st-andrews.ac.uk/~wwwecon/repecfiles/4/1303-ori.pdf .
Two alternatives plus always-considered default. The positivity and
asymmetric removal effect characterize the random consideration model in
this scope (menu independence for the default compares each singleton with the pair).
We prove identification, exact representation and normalized default. -/
namespace LeanMathProofs.Range0901_0950.N0911
structure Choice where
  a : ℝ
  b : ℝ
  pa : ℝ
  pb : ℝ
  apos : 0<a
  alt : a<1
  bpos : 0<b
  blt : b<1
  asymmetry : (pa=a ∧ 0<pb ∧ pb<b) ∨ (pb=b ∧ 0<pa ∧ pa<a)
  -- Default impact after removal of either item is unchanged across menus;
  -- the cross-multiplied equality for removing a is the same for b.
  defaultIndependence : (1-pa-pb) = (1-a)*(1-b)

theorem exactRepresentation (C : Choice) :
    (C.pa=C.a ∧ C.pb=(1-C.a)*C.b) ∨
    (C.pb=C.b ∧ C.pa=(1-C.b)*C.a) := by
  rcases C.asymmetry with h|h
  · exact Or.inl ⟨h.1,by nlinarith [C.defaultIndependence,h.1]⟩
  · exact Or.inr ⟨h.1,by nlinarith [C.defaultIndependence,h.1]⟩

theorem defaultProbability (C : Choice) : 0<1-C.pa-C.pb ∧ 1-C.pa-C.pb<1 := by
  rw [C.defaultIndependence]
  refine ⟨mul_pos (sub_pos.mpr C.alt) (sub_pos.mpr C.blt), ?_⟩
  nlinarith [mul_pos C.apos (sub_pos.mpr C.blt), C.bpos]

theorem revealedPreference (C : Choice) :
    C.pa=C.a ↔ C.pb<C.b := by
  rcases C.asymmetry with h|h
  · exact ⟨fun _=>h.2.2, fun _=>h.1⟩
  · constructor
    · intro ha
      linarith [h.2.2]
    · intro hb
      linarith [h.1]

noncomputable def model (a b : ℝ) (ha : 0<a) (ha' : a<1) (hb : 0<b) (hb' : b<1) : Choice where
  a := a
  b := b
  pa := a
  pb := (1-a)*b
  apos := ha
  alt := ha'
  bpos := hb
  blt := hb'
  asymmetry := Or.inl ⟨rfl,mul_pos (sub_pos.mpr ha') hb,by nlinarith [mul_pos ha hb]⟩
  defaultIndependence := by ring

theorem sample : (model (1/2) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).pb=1/6 := by
  norm_num [model]

#print axioms exactRepresentation
#print axioms defaultProbability
#print axioms revealedPreference
#print axioms model
#print axioms sample
end LeanMathProofs.Range0901_0950.N0911
