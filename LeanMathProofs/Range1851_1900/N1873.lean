import Mathlib

/- BreunigLocalOutlierLine — Breunig original defs3–7 k-distance/neighbor/reach-dist/lrd/LOF
Four ordered real points with strictly increasing gaps, actual unique nearest neighbors and reachability radii; LOF exact concrete scores and affine distance transformation, no empirical outlier claim.
https://cs.fit.edu/~pkc/ml/related/breunig00sigmod.pdf -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1873
def point (a b c : ℝ) : Fin 4 → ℝ := ![0,a,a+b,a+b+c]
def near : Fin 4 → Fin 4 := ![1,0,1,2]
def dist (x : Fin 4 → ℝ) (i j : Fin 4) := |x i-x j|
def kd (x : Fin 4 → ℝ) (i : Fin 4) := dist x i (near i)
def reach (x : Fin 4 → ℝ) (i : Fin 4) := max (kd x (near i)) (kd x i)
def lrd (x : Fin 4 → ℝ) (i : Fin 4) := 1/reach x i
def lof (x : Fin 4 → ℝ) (i : Fin 4) := lrd x (near i)/lrd x i
theorem near_values : near 0=1 ∧ near 1=0 ∧ near 2=1 ∧ near 3=2 := by decide
theorem nearest_valid (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
 ∀ i j : Fin 4, j ≠ i → j ≠ near i → dist (point a b c) i (near i) < dist (point a b c) i j := by
 intro i j h1 h2
 have hp2 : (![0,a,a+b,a+b+c]:Fin 4→ℝ) 2=a+b := rfl
 have hp3 : (![0,a,a+b,a+b+c]:Fin 4→ℝ) 3=a+b+c := rfl
 fin_cases i <;> fin_cases j <;> norm_num [near] at h1 h2 ⊢ <;> norm_num [point,near,dist,hp2,hp3] <;>
   (try contradiction) <;> (try simp only [abs_eq_max_neg,max_def]) <;> (try split_ifs) <;> linarith
theorem radii (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
 reach (point a b c) 0=a ∧ reach (point a b c) 1=a ∧ reach (point a b c) 2=b ∧ reach (point a b c) 3=c := by
 obtain ⟨h0,h1,h2,h3⟩:=near_values
 have hb : 0 < b := by linarith
 have hc : 0 < c := by linarith
 have d0 : kd (point a b c) 0=a := by
   unfold kd dist; rw [h0]; change |0-a|=a; rw [abs_of_nonpos (by linarith)]; ring
 have d1 : kd (point a b c) 1=a := by
   unfold kd dist; rw [h1]; change |a-0|=a; rw [sub_zero,abs_of_nonneg ha.le]
 have d2 : kd (point a b c) 2=b := by
   unfold kd dist; rw [h2]; change |a+b-a|=b; rw [show a+b-a=b by ring,abs_of_nonneg hb.le]
 have d3 : kd (point a b c) 3=c := by
   unfold kd dist; rw [h3]; change |a+b+c-(a+b)|=c; rw [show a+b+c-(a+b)=c by ring,abs_of_nonneg hc.le]
 simp [reach,h0,h1,h2,h3,d0,d1,d2,d3,max_eq_right hab.le,max_eq_right hbc.le]
theorem actual_lof : lof (point 1 2 7) 0=1 ∧ lof (point 1 2 7) 1=1 ∧ lof (point 1 2 7) 2=2 ∧ lof (point 1 2 7) 3=7/2 := by
 obtain ⟨h0,h1,h2,h3⟩:=near_values
 obtain ⟨d0,d1,d2,d3⟩:=radii 1 2 7 (by norm_num) (by norm_num) (by norm_num)
 norm_num [lof,lrd,h0,h1,h2,h3,d0,d1,d2,d3]
theorem shift_dist (x : Fin 4 → ℝ) (s : ℝ) (i j : Fin 4) :
 dist (fun k=>x k+s) i j=dist x i j := by unfold dist; congr 1; ring
theorem scaling_dist (x : Fin 4 → ℝ) (s : ℝ) (hs : 0 < s) (i j : Fin 4) :
 dist (fun k=>s*x k) i j=s*dist x i j := by
 unfold dist
 rw [← mul_sub,abs_mul,abs_of_nonneg hs.le]
#print axioms near_values
#print axioms nearest_valid
#print axioms radii
#print axioms actual_lof
#print axioms shift_dist
#print axioms scaling_dist
end LeanMathProofs.Range1851_1900.N1873
