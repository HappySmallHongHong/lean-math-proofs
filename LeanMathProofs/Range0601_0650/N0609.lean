import Mathlib.Tactic
/- Nikolova and Varosanec, MIA 19 (2016), 127–143, Thm 8 Eq(3.3) p136.
   https://files.ele-math.com/articles/mia-19-10.pdf -/
namespace LeanMathProofs.Range0601_0650.N0609
-- A restricted linear functional is encoded by its total extension and its
-- linearity and positivity laws on its actual subspace of definition.
def PosLin {E : Type*} (L : Submodule ℝ (E→ℝ)) (A : (E→ℝ)→ℝ) : Prop :=
  (∀ u∈L,∀ v∈L, A (u+v)=A u+A v) ∧
  (∀ c : ℝ,∀ u∈L,A (c • u)=c*A u) ∧
  (∀ u∈L,(∀ x,0≤u x)→0≤A u)
private theorem calc6 {E : Type*} {L : Submodule ℝ (E→ℝ)} {A : (E→ℝ)→ℝ}
    (hA : PosLin L A) {a b c d e f : E→ℝ} (ha : a∈L) (hb : b∈L) (hc : c∈L) (hd : d∈L) (he : e∈L) (hf : f∈L)
    (r s t u v w : ℝ) (hp : ∀ x,0≤r*a x+s*b x+t*c x+u*d x+v*e x+w*f x) :
    0≤r*A a+s*A b+t*A c+u*A d+v*A e+w*A f := by
  have h1 := L.smul_mem r ha
  have h2 := L.smul_mem s hb
  have h3 := L.smul_mem t hc
  have h4 := L.smul_mem u hd
  have h5 := L.smul_mem v he
  have h6 := L.smul_mem w hf
  have H := hA.2.2 _ (L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem h1 h2) h3) h4) h5) h6) hp
  rw [hA.1 _ (L.add_mem (L.add_mem (L.add_mem (L.add_mem h1 h2) h3) h4) h5) _ h6,
      hA.1 _ (L.add_mem (L.add_mem (L.add_mem h1 h2) h3) h4) _ h5,
      hA.1 _ (L.add_mem (L.add_mem h1 h2) h3) _ h4,
      hA.1 _ (L.add_mem h1 h2) _ h3,
      hA.1 _ h1 _ h2,
      hA.2.1 _ _ ha,
      hA.2.1 _ _ hb,
      hA.2.1 _ _ hc,
      hA.2.1 _ _ hd,
      hA.2.1 _ _ he,
      hA.2.1 _ _ hf] at H
  exact H

noncomputable def T {E : Type*} (A B : (E→ℝ)→ℝ) (p q f g : E→ℝ) : ℝ :=
  A (p*f*g)*B q+A p*B (q*f*g)-A (p*f)*B (q*g)-A (p*g)*B (q*f)
theorem solution {E : Type*} (L : Submodule ℝ (E→ℝ)) (A B : (E→ℝ)→ℝ)
    (hA : PosLin L A) (hB : PosLin L B) (p q f g : E→ℝ)
    (hp : p∈L) (hq : q∈L) (hp0 : ∀ x,0≤p x) (hq0 : ∀ x,0≤q x)
    (hpf : p*f∈L) (hpg : p*g∈L) (hqf : q*f∈L) (hqg : q*g∈L)
    (hpfg : p*f*g∈L) (hqfg : q*f*g∈L)
    (hpff : p*f*f∈L) (hpgg : p*g*g∈L) (hqff : q*f*f∈L) (hqgg : q*g*g∈L) :
    T A B p q f g ^2≤T A B p q f f*T A B p q g g := by
  let X := T A B p q f f
  let Y := T A B p q g g
  let Z := T A B p q f g
  have H (r s : ℝ) : 0≤r^2*X+2*r*s*Z+s^2*Y := by
    have Hx (y : E) :
        0≤r^2*A (p*f*f)+2*r*s*A (p*f*g)+s^2*A (p*g*g)
           -2*r*(r*f y+s*g y)*A (p*f)-2*s*(r*f y+s*g y)*A (p*g)+(r*f y+s*g y)^2*A p := by
      have hh := calc6 hA hpff hpfg hpgg hpf hpg hp (r^2) (2*r*s) (s^2)
        (-2*r*(r*f y+s*g y)) (-2*s*(r*f y+s*g y)) ((r*f y+s*g y)^2) (fun x=>by
          simp only [Pi.mul_apply]
          nlinarith [mul_nonneg (hp0 x) (sq_nonneg (r*(f x-f y)+s*(g x-g y)))])
      linarith
    have hh := calc6 hB hq hqf hqg hqff hqfg hqgg
      (r^2*A (p*f*f)+2*r*s*A (p*f*g)+s^2*A (p*g*g))
      (-2*r*r*A (p*f)-2*r*s*A (p*g))
      (-2*r*s*A (p*f)-2*s*s*A (p*g))
      (r^2*A p) (2*r*s*A p) (s^2*A p) (fun y=>by
        simp only [Pi.mul_apply]
        nlinarith [mul_nonneg (hq0 y) (Hx y)])
    dsimp [X,Y,Z,T]
    linarith
  have hX : 0≤X := by simpa using H 1 0
  have hY : 0≤Y := by simpa using H 0 1
  change Z^2≤X*Y
  by_cases h : X=0
  · have H' := H (-(Y+1)/(2*Z)) 1
    by_cases hz : Z=0
    · simp [hz,h]
    · rw [h] at H'
      have he : (-(Y+1)/(2*Z))^2*0+2*(-(Y+1)/(2*Z))*1*Z+1^2*Y = -1 := by field_simp [hz]; ring
      rw [he] at H'
      linarith
  · have h' := lt_of_le_of_ne hX (Ne.symm h)
    have H' := H (-Z) X
    have HH : 0≤X*(X*Y-Z^2) := by nlinarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right HH h')
#print axioms solution
end LeanMathProofs.Range0601_0650.N0609
