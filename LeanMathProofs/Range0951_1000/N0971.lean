import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic
/- Nikolova–Varošanec, JMI12 (2018), Theorem 4 p326–327 Eq6;
   https://files.ele-math.com/articles/jmi-12-24.pdf#page=2.
   The paper credits Dragomir (1985) Congruences and inequalities
   of Cauchy-Buniakowski-Schwarz type for the original result. -/
namespace LeanMathProofs.Range0951_1000.N0971
variable {ι:Type*} (S:Submodule ℝ (ι→ℝ))
theorem solution (A B:S→ₗ[ℝ]ℝ)
    (hA:∀ x:S,(∀ i,0≤x.val i)→0≤A x) (hB:∀ x:S,(∀ i,0≤x.val i)→0≤B x)
    (f g f2 g2 fg:S)
    (hf:∀ i,f2.val i=f.val i^2) (hg:∀ i,g2.val i=g.val i^2) (hfg:∀ i,fg.val i=f.val i*g.val i) :
    2*A fg*B fg≤A f2*B g2+A g2*B f2 := by
  have H (j:ι):0≤g.val j^2*A f2+f.val j^2*A g2-2*(f.val j*g.val j)*A fg := by
    have P:=hA ((g.val j^2) • f2+(f.val j^2) • g2-(2*(f.val j*g.val j)) • fg) (by
      intro i
      change 0≤g.val j^2*f2.val i+f.val j^2*g2.val i-2*(f.val j*g.val j)*fg.val i
      rw [hf,hg,hfg]; nlinarith only [sq_nonneg (f.val i*g.val j-f.val j*g.val i)])
    simpa [map_smul,smul_eq_mul] using P
  have P:=hB (A f2 • g2+A g2 • f2-(2*A fg) • fg) (by
    intro j
    change 0≤A f2*g2.val j+A g2*f2.val j-2*A fg*fg.val j
    rw [hf,hg,hfg]
    nlinarith only [H j])
  simp only [map_smul,map_add,map_sub,smul_eq_mul] at P
  linarith
#print axioms solution
end LeanMathProofs.Range0951_1000.N0971
