import Mathlib

/- KatzThreePath — Dequiedt & Zenou 2017 Eq2
Three-vertex path adjacency fixed-point system under positive attenuation and denominator condition; explicit unique center/endpoints and strict center advantage.
https://www.ifn.se/media/eqbacf02/2017-dequiedt-zenou-local-and-consistent-centrality-measures-in-parameterized-networks.pdf?v=20210427172154 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1812
def fixed (a x y z : ℝ) : Prop := x=1+a*y ∧ y=1+a*(x+z) ∧ z=1+a*y
def endpoint (a : ℝ) := (1+a)/(1-2*a^2)
def center (a : ℝ) := (1+2*a)/(1-2*a^2)
theorem unique_fixed (a x y z : ℝ) (ha : 2*a^2<1) :
 fixed a x y z ↔ x=endpoint a ∧ y=center a ∧ z=endpoint a := by
 have hden : 1-2*a^2 ≠ 0 := by linarith
 unfold fixed endpoint center
 constructor
 · rintro ⟨hx,hy,hz⟩
   have heq : x=z := hx.trans hz.symm
   have hyy : y*(1-2*a^2)=1+2*a := by
     rw [hx,hz] at hy
     nlinarith [hy]
   have hy' : y=(1+2*a)/(1-2*a^2) := (eq_div_iff hden).2 hyy
   have hx' : x=(1+a)/(1-2*a^2) := by rw [hx,hy']; field_simp; ring
   exact ⟨hx',hy',heq.symm.trans hx'⟩
 · rintro ⟨rfl,rfl,rfl⟩; constructor
   · field_simp; ring
   constructor <;> field_simp <;> ring
theorem center_higher (a : ℝ) (ha : 0<a) (hd : 2*a^2<1) : endpoint a<center a := by
 unfold endpoint center; apply (div_lt_div_iff_of_pos_right (by linarith)).2; linarith
theorem actual_witness : fixed (1/2) 3 4 3 ∧ endpoint (1/2)=3 ∧ center (1/2)=4 := by norm_num [fixed,endpoint,center]
#print axioms unique_fixed
#print axioms center_higher
#print axioms actual_witness
end LeanMathProofs.Range1801_1850.N1812
