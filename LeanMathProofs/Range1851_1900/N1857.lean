import Mathlib
/-! Stanić DML17 70–74 Theorem2.1. Six-cell scalar-block case (distinct ±2 positions), exact equivalence for B²=2pI; not general block dimensional statement. Four-cell missing hypothesis handled separately. -/
namespace LeanMathProofs.Range1851_1900.N1857
open Matrix
def B (a b c d e f : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0,a,0,0,0,f; a,0,b,0,0,0; 0,b,0,c,0,0; 0,0,c,0,d,0; 0,0,0,d,0,e;f,0,0,0,e,0]
def cond (a b c d e f p : ℚ) : Prop :=
  a*a+f*f=2*p ∧ a*a+b*b=2*p ∧ b*b+c*c=2*p ∧
  c*c+d*d=2*p ∧ d*d+e*e=2*p ∧ e*e+f*f=2*p ∧
  a*b=0 ∧ b*c=0 ∧ c*d=0 ∧ d*e=0 ∧ e*f=0 ∧ f*a=0
set_option maxHeartbeats 3000000 in
theorem square_iff (a b c d e f p : ℚ) :
    B a b c d e f * B a b c d e f = (2*p) • (1 : Matrix (Fin 6) (Fin 6) ℚ) ↔ cond a b c d e f p := by
  constructor
  · intro h
    have hh (i j : Fin 6) := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℚ => M i j) h
    unfold cond
    have h00:=hh 0 0;have h11:=hh 1 1;have h22:=hh 2 2;have h33:=hh 3 3
    have h44:=hh 4 4;have h55:=hh 5 5;have h02:=hh 0 2;have h13:=hh 1 3
    have h24:=hh 2 4;have h35:=hh 3 5;have h40:=hh 4 0;have h51:=hh 5 1
    simp [B,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] at h00 h11 h22 h33 h44 h55 h02 h13 h24 h35 h40 h51
    exact ⟨h00,h11,h22,h33,h44,by linarith, mul_eq_zero.mpr h02,mul_eq_zero.mpr h13,mul_eq_zero.mpr h24,mul_eq_zero.mpr h35,mul_eq_zero.mpr h40,mul_eq_zero.mpr h51⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
    have z6:=mul_eq_zero.mp h6;have z7:=mul_eq_zero.mp h7;have z8:=mul_eq_zero.mp h8
    have z9:=mul_eq_zero.mp h9;have z10:=mul_eq_zero.mp h10;have z11:=mul_eq_zero.mp h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
      first | assumption | linarith | tauto
theorem witness : cond 1 0 1 0 1 0 (1/2) := by norm_num [cond]
#print axioms LeanMathProofs.Range1851_1900.N1857.square_iff
#print axioms LeanMathProofs.Range1851_1900.N1857.witness
end LeanMathProofs.Range1851_1900.N1857
