import Mathlib.Tactic
/- Nikolova and Varosanec, MIA 19 (2016), 127–143, Thm 1 Eq(2.1) p129.
   https://files.ele-math.com/articles/mia-19-10.pdf -/
namespace LeanMathProofs.Range0601_0650.N0608
-- A restricted linear functional is encoded by its total extension and its
-- linearity and positivity laws on its actual subspace of definition.
def PosLin {E : Type*} (L : Submodule ℝ (E→ℝ)) (A : (E→ℝ)→ℝ) : Prop :=
  (∀ u∈L,∀ v∈L, A (u+v)=A u+A v) ∧
  (∀ c : ℝ,∀ u∈L,A (c • u)=c*A u) ∧
  (∀ u∈L,(∀ x,0≤u x)→0≤A u)
private theorem calc4 {E : Type*} {L : Submodule ℝ (E→ℝ)} {A : (E→ℝ)→ℝ}
    (hA : PosLin L A) {a b c d : E→ℝ} (ha : a∈L) (hb : b∈L) (hc : c∈L) (hd : d∈L)
    (r s t u : ℝ) (hp : ∀ x,0≤r*a x+s*b x+t*c x+u*d x) :
    0≤r*A a+s*A b+t*A c+u*A d := by
  have h1 := L.smul_mem r ha
  have h2 := L.smul_mem s hb
  have h3 := L.smul_mem t hc
  have h4 := L.smul_mem u hd
  have H := hA.2.2 _ (L.add_mem (L.add_mem (L.add_mem h1 h2) h3) h4) hp
  rw [hA.1 _ (L.add_mem (L.add_mem h1 h2) h3) _ h4,
    hA.1 _ (L.add_mem h1 h2) _ h3,hA.1 _ h1 _ h2,
    hA.2.1 _ _ ha,hA.2.1 _ _ hb,hA.2.1 _ _ hc,hA.2.1 _ _ hd] at H
  exact H
theorem solution {E : Type*} (L : Submodule ℝ (E→ℝ)) (A B : (E→ℝ)→ℝ)
    (hA : PosLin L A) (hB : PosLin L B) (p q f g : E→ℝ)
    (hp : p∈L) (hq : q∈L) (hp0 : ∀ x,0≤p x) (hq0 : ∀ x,0≤q x)
    (hpf : p*f∈L) (hpg : p*g∈L) (hqf : q*f∈L) (hqg : q*g∈L)
    (hpfg : p*f*g∈L) (hqfg : q*f*g∈L) :
    ((∀ x y,0≤(f x-f y)*(g x-g y)) →
      A (p*f)*B (q*g)+A (p*g)*B (q*f)≤A (p*f*g)*B q+A p*B (q*f*g)) ∧
    ((∀ x y,(f x-f y)*(g x-g y)≤0) →
      A (p*f*g)*B q+A p*B (q*f*g)≤A (p*f)*B (q*g)+A (p*g)*B (q*f)) := by
  constructor
  · intro hh
    have H (y : E) : 0≤A (p*f*g)-g y*A (p*f)-f y*A (p*g)+f y*g y*A p := by
      have H := calc4 hA hpfg hpf hpg hp 1 (-g y) (-f y) (f y*g y) (fun x=> by
        simp only [Pi.mul_apply]
        nlinarith [mul_nonneg (hp0 x) (hh x y)])
      linarith
    have K := calc4 hB hq hqg hqf hqfg (A (p*f*g)) (-A (p*f)) (-A (p*g)) (A p) (fun y=> by
      simp only [Pi.mul_apply]
      nlinarith [mul_nonneg (hq0 y) (H y)])
    linarith
  · intro hh
    have H (y : E) : 0≤-(A (p*f*g))+g y*A (p*f)+f y*A (p*g)-f y*g y*A p := by
      have H := calc4 hA hpfg hpf hpg hp (-1) (g y) (f y) (-(f y*g y)) (fun x=> by
        simp only [Pi.mul_apply]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (hp0 x) (hh x y)])
      linarith
    have K := calc4 hB hq hqg hqf hqfg (-A (p*f*g)) (A (p*f)) (A (p*g)) (-A p) (fun y=> by
      simp only [Pi.mul_apply]
      nlinarith [mul_nonneg (hq0 y) (H y)])
    linarith
#print axioms solution
end LeanMathProofs.Range0601_0650.N0608
