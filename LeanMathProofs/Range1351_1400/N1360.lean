import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1360
-- Pain, INTEGERS 26 (2026), A125, Theorem 1 proof swapping two images.
-- This exact exchange inequality is proved for every convex cost, hence even powers.
theorem solution (φ : ℝ→ℝ) (hφ : ConvexOn ℝ Set.univ φ)
    (i j a b : ℝ) (hi : i<j) (hab : a<b) :
    φ (i-a)+φ (j-b)≤φ (i-b)+φ (j-a) := by
  let D:=j-i+b-a
  have hD : 0<D := by dsimp [D];linarith
  let u:ℝ := (j-i)/D
  let v:ℝ := (b-a)/D
  have hu : 0≤u := div_nonneg (by linarith) hD.le
  have hv : 0≤v := div_nonneg (by linarith) hD.le
  have huv : u+v=1 := by dsimp [u,v];rw [←add_div,show j-i+(b-a)=D by dsimp [D];ring,div_self hD.ne']
  have e1 : u*(i-b)+v*(j-a)=i-a := by dsimp [u,v,D];field_simp [hD.ne'];ring
  have e2 : v*(i-b)+u*(j-a)=j-b := by dsimp [u,v,D];field_simp [hD.ne'];ring
  have H1:=hφ.2 (x:=i-b) (y:=j-a) (Set.mem_univ _) (Set.mem_univ _) hu hv huv
  have H2:=hφ.2 (x:=i-b) (y:=j-a) (Set.mem_univ _) (Set.mem_univ _) hv hu (by linarith)
  simp only [smul_eq_mul] at H1 H2
  rw [e1] at H1
  rw [e2] at H2
  nlinarith [congrArg (fun x:ℝ=>x*φ (i-b)) huv,congrArg (fun x:ℝ=>x*φ (j-a)) huv]
#print axioms solution
end LeanMathProofs.Range1351_1400.N1360
