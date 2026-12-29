import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/- Zuo–Han JMI20 (2026), Theorem 2.1 p325 Eqs (2.3),(2.4).
 DOI 10.7153/jmi-2026-20-20. Piecewise squared Young refinements
 with arbitrary grid m. Factoring b from the first case and a from
 the second makes the symmetry transparent. Nonnegative a,b, including zero. -/
namespace LeanMathProofs.Range1001_1050.N1042
open Real Set
noncomputable def G (a b s:ℝ):ℝ := a^(1-s)*b^s
def A (a b s:ℝ):ℝ := (1-s)*a+s*b
private theorem interp (a b u v t:ℝ) (ha:0≤a) (hb:0≤b)
    (hu:u∈Icc 0 1) (hv:v∈Icc 0 1) (ht:t∈Icc 0 1) :
    G a b ((1-t)*u+t*v)≤(1-t)*G a b u+t*G a b v := by
  have hT:0≤1-t:=by linarith [ht.2]
  have hU:0≤1-u:=by linarith [hu.2]
  have hV:0≤1-v:=by linarith [hv.2]
  have H:=Real.geom_mean_le_arith_mean2_weighted hT ht.1
    (show 0≤G a b u by unfold G; positivity) (show 0≤G a b v by unfold G;positivity)
    (by ring :1-t+t=1)
  unfold G at H ⊢
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ←Real.rpow_mul ha,←Real.rpow_mul hb,←Real.rpow_mul ha,←Real.rpow_mul hb] at H
  rw [show 1-((1-t)*u+t*v)=(1-u)*(1-t)+(1-v)*t by ring,
    show (1-t)*u+t*v=u*(1-t)+v*t by ring,
    Real.rpow_add_of_nonneg ha (mul_nonneg hU hT) (mul_nonneg hV ht.1),
    Real.rpow_add_of_nonneg hb (mul_nonneg hu.1 hT) (mul_nonneg hv.1 ht.1)]
  convert H using 1; ring
private theorem grid (a b:ℝ) (ha:0≤a) (hb:0≤b) (m i:ℕ) (hi:i<m)
    (s:ℝ) (hs:s∈Icc ((i:ℝ)/m) ((i+1:ℝ)/m)) :
    G a b s + ((m:ℝ)*s-i)*(A a b ((i+1:ℝ)/m)-G a b ((i+1:ℝ)/m))
      +(i+1-m*s)*(A a b ((i:ℝ)/m)-G a b ((i:ℝ)/m))≤A a b s := by
  have hp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hi':(i:ℝ)+1≤m:=by exact_mod_cast hi
  have hu:((i:ℝ)/m)∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩
  have hv:((i+1:ℝ)/m)∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩
  have ht:((m:ℝ)*s-i)∈Icc (0:ℝ) 1:=by
    constructor
    · have H:=(div_le_iff₀ hp).mp hs.1
      linarith
    · have H:=(le_div_iff₀ hp).mp hs.2
      linarith
  have H:=interp a b _ _ _ ha hb hu hv ht
  have E:(1-((m:ℝ)*s-i))*((i:ℝ)/m)+((m:ℝ)*s-i)*((i+1:ℝ)/m)=s:=by field_simp;ring
  rw [E] at H
  have EA: (1-((m:ℝ)*s-i))*A a b ((i:ℝ)/m)+((m:ℝ)*s-i)*A a b ((i+1:ℝ)/m)=A a b s:=by
    unfold A
    calc
      _=(1-((1-((m:ℝ)*s-i))*((i:ℝ)/m)+((m:ℝ)*s-i)*((i+1:ℝ)/m)))*a+
        ((1-((m:ℝ)*s-i))*((i:ℝ)/m)+((m:ℝ)*s-i)*((i+1:ℝ)/m))*b:=by ring
      _=_:=by rw [E]
  linarith only [H,EA]
theorem solution_left (a b v:ℝ) (ha:0≤a) (hb:0≤b) (hv:v∈Icc (0:ℝ) 1)
    (m i:ℕ) (hi:i<m) (hgrid:v∈Icc ((i:ℝ)/(2*m)) ((i+1:ℝ)/(2*m))) :
    b*G b (v*a) (2*v)+v^2*(a-b)^2+
      b*((2*(m:ℝ)*v-i)*(A b (v*a) ((i+1:ℝ)/m)-G b (v*a) ((i+1:ℝ)/m))
       +(i+1-2*(m:ℝ)*v)*(A b (v*a) ((i:ℝ)/m)-G b (v*a) ((i:ℝ)/m)))≤
        v^2*a^2+(1-v)^2*b^2 := by
  have hp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hp2:0<2*(m:ℝ):=by positivity
  have hs:2*v∈Icc ((i:ℝ)/m) ((i+1:ℝ)/m):=by
    constructor
    · apply (div_le_iff₀ hp).mpr
      have H:=(div_le_iff₀ hp2).mp hgrid.1
      linarith
    · apply (le_div_iff₀ hp).mpr
      have H:=(le_div_iff₀ hp2).mp hgrid.2
      linarith
  have H:=mul_le_mul_of_nonneg_left (grid b (v*a) hb (mul_nonneg hv.1 ha) m i hi _ hs) hb
  unfold A at H ⊢
  nlinarith only [H]
theorem solution_right (a b v:ℝ) (ha:0≤a) (hb:0≤b) (hv:v∈Icc (0:ℝ) 1)
    (m i:ℕ) (hlo:m ≤ i) (hhi:i < 2*m) (hgrid:v∈Icc ((i:ℝ)/(2*m)) ((i+1:ℝ)/(2*m))) :
    a*G a ((1-v)*b) (2*(1-v))+(1-v)^2*(a-b)^2+
      a*((2*(m:ℝ)*v-i)*(A a ((1-v)*b) (2-(i+1:ℝ)/m)-G a ((1-v)*b) (2-(i+1:ℝ)/m))
       +(i+1-2*(m:ℝ)*v)*(A a ((1-v)*b) (2-(i:ℝ)/m)-G a ((1-v)*b) (2-(i:ℝ)/m)))≤
      v^2*a^2+(1-v)^2*b^2 := by
  let j:=2*m-1-i
  have hj:j<m:=by dsimp [j];omega
  have hm:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hm2:0<2*(m:ℝ):=by positivity
  have hj':(j:ℝ)=2*m-1-i:=by
    have h: j+i+1=2*m:=by dsimp [j];omega
    have h' : (j:ℝ)+i+1=2*m := by exact_mod_cast h
    linarith
  have Hgrid:1-v∈Icc ((j:ℝ)/(2*m)) ((j+1:ℝ)/(2*m)):=by
    constructor
    · apply (div_le_iff₀ hm2).mpr
      have H:=(le_div_iff₀ hm2).mp hgrid.2
      rw [hj'];linarith
    · apply (le_div_iff₀ hm2).mpr
      have H:=(div_le_iff₀ hm2).mp hgrid.1
      rw [hj'];linarith
  have H:=solution_left b a (1-v) hb ha ⟨by linarith [hv.2],by linarith [hv.1]⟩ m j hj Hgrid
  rw [show (j+1:ℝ)/m=2-(i:ℝ)/m by rw [hj'];field_simp;ring,
      show (j:ℝ)/m=2-(i+1:ℝ)/m by rw [hj'];field_simp;ring,hj'] at H
  nlinarith only [H]
#print axioms solution_left
#print axioms solution_right
end LeanMathProofs.Range1001_1050.N1042
