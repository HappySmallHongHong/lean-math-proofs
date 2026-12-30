import Mathlib

/- KemenyTwoState — Hunter arXiv1208.4716 p8 two-state example
Two-state irreducible stochastic transition matrix with positive off-diagonal probabilities and at most one on each; stationary/hitting/return equations, Kemeny constant return-time convention and sharp minimum.
https://arxiv.org/pdf/1208.4716 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1813
def pi0 (a b : ℝ) := b/(a+b)
def pi1 (a b : ℝ) := a/(a+b)
def stationary (a b x y : ℝ) : Prop := x+y=1 ∧ x=x*(1-a)+y*b
def hit (p t : ℝ) : Prop := t=1+(1-p)*t
def k0 (a b : ℝ) := pi0 a b*(1/pi0 a b)+pi1 a b*(1/a)
def k1 (a b : ℝ) := pi0 a b*(1/b)+pi1 a b*(1/pi1 a b)
theorem stationary_unique (a b x y : ℝ) (ha : 0<a) (hb : 0<b) :
 stationary a b x y ↔ x=pi0 a b ∧ y=pi1 a b := by
 have hd : a+b≠0 := ne_of_gt (add_pos ha hb)
 unfold stationary pi0 pi1
 constructor
 · rintro ⟨hs,hf⟩
   have hx : x*(a+b)=b := by nlinarith [congrArg (fun t : ℝ => t*b) hs]
   have hy : y*(a+b)=a := by nlinarith [congrArg (fun t : ℝ => t*a) hs]
   exact ⟨(eq_div_iff hd).2 hx,(eq_div_iff hd).2 hy⟩
 · rintro ⟨rfl,rfl⟩; constructor <;> field_simp <;> ring
theorem hitting_unique (p t : ℝ) (hp : 0<p) : hit p t ↔ t=1/p := by
 unfold hit; rw [eq_div_iff (ne_of_gt hp)]; constructor <;> intro h <;> linarith
theorem constant_rows (a b : ℝ) (ha : 0<a) (hb : 0<b) :
 k0 a b=1+1/(a+b) ∧ k1 a b=1+1/(a+b) := by
 have hd : a+b≠0 := ne_of_gt (add_pos ha hb)
 have ha' := ne_of_gt ha
 have hb' := ne_of_gt hb
 unfold k0 k1 pi0 pi1
 constructor <;> field_simp <;> ring
theorem sharp_lower (a b : ℝ) (ha : 0<a) (hb : 0<b) (ha1 : a≤1) (hb1 : b≤1) :
 3/2 ≤ k0 a b ∧ (k0 a b=3/2 ↔ a=1 ∧ b=1) := by
 rw [(constant_rows a b ha hb).1]
 have hd : 0<a+b := add_pos ha hb
 have h : (1:ℝ)/2≤1/(a+b) := (div_le_div_iff₀ (by norm_num) hd).2 (by linarith)
 constructor
 · linarith
 · constructor
   · intro he
     have he' : (1:ℝ)/(a+b)=1/2 := by linarith
     have hm := (div_eq_div_iff (ne_of_gt hd) (by norm_num : (2:ℝ)≠0)).1 he'
     constructor <;> linarith
   · rintro ⟨rfl,rfl⟩; norm_num
theorem witness : k0 (1/2) (1/4) = 7/3 ∧ k1 (1/2) (1/4)=7/3 := by norm_num [k0,k1,pi0,pi1]
theorem return_time (a b : ℝ) (ha : 0<a) (hb : 0<b) :
 1+a*(1/b)=1/pi0 a b ∧ 1+b*(1/a)=1/pi1 a b := by
 have hd : a+b≠0:=ne_of_gt (add_pos ha hb)
 have ha' := ne_of_gt ha
 have hb' := ne_of_gt hb
 unfold pi0 pi1
 constructor
 · field_simp; ring
 · field_simp
#print axioms stationary_unique
#print axioms hitting_unique
#print axioms constant_rows
#print axioms sharp_lower
#print axioms witness

#print axioms return_time
end LeanMathProofs.Range1801_1850.N1813
