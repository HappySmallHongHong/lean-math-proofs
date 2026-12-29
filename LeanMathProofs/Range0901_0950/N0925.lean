import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
/-! Kunkle–Sarvate, Balanced (Part) Ternary Designs, §1.1, defining
BTD(V,B;ρ1,ρ2,R;K,Λ). A matrix with entries 0,1,2 represents indexed
multisets; duplicate blocks remain distinct indices. -/
namespace LeanMathProofs.Range0901_0950.N0925
open BigOperators
variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
structure IsBTD (M : P→B→ℕ) (r1 r2 R K lam : ℕ) : Prop where
  ternary : ∀ p b, M p b ≤ 2
  size_bound : K ≤ Fintype.card P
  block : ∀ b, ∑ p, M p b = K
  single : ∀ p, (Finset.univ.filter fun b => M p b=1).card=r1
  double : ∀ p, (Finset.univ.filter fun b => M p b=2).card=r2
  replication : ∀ p, ∑ b, M p b=R
  relation : R=r1+2*r2
  balance : ∀ p q, p≠q → ∑ b, M p b*M q b=lam

omit [DecidableEq P] [DecidableEq B] in
theorem incidence_equation {M : P→B→ℕ} {r1 r2 R K lam : ℕ}
    (h : IsBTD M r1 r2 R K lam) : Fintype.card P*R = Fintype.card B*K := by
  calc
    Fintype.card P*R = ∑ p, ∑ b, M p b := by simp [h.replication]
    _ = ∑ b, ∑ p, M p b := Finset.sum_comm
    _ = Fintype.card B*K := by simp [h.block]
omit [DecidableEq B] in
theorem gram_row_sum {M : P→B→ℕ} {r1 r2 R K lam : ℕ}
    (h : IsBTD M r1 r2 R K lam) (p : P) :
    (∑ b, M p b * M p b) + (Fintype.card P-1)*lam = R*K := by
  classical
  have hl : ∑ q, ∑ b, M p b*M q b = R*K := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h.block]
    rw [← Finset.sum_mul, h.replication]
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset P))
    (f := fun q => ∑ b, M p b*M q b) (Finset.mem_univ p)
  rw [hl] at he
  have hh : (∑ q ∈ (Finset.univ : Finset P).erase p, ∑ b, M p b*M q b) =
      (Fintype.card P-1)*lam := by
    rw [Finset.sum_congr rfl (g:=fun _=>lam) (fun q hq => h.balance p q (Finset.ne_of_mem_erase hq).symm)]
    simp
  rw [hh] at he
  change (Fintype.card P-1)*lam + (∑ b, M p b*M p b) = R*K at he
  omega

def model (p : Fin 3) (b : Fin 6) : ℕ :=
  if p.val=b.val/2 then 2 else if p.val=(b.val/2+1+b.val%2)%3 then 1 else 0
theorem model_btd : IsBTD model 2 2 6 3 4 where
  ternary := by decide
  size_bound := by decide
  block := by decide
  single := by decide
  double := by decide
  replication := by decide
  relation := by decide
  balance := by decide
#print axioms incidence_equation
#print axioms gram_row_sum
#print axioms model_btd
end LeanMathProofs.Range0901_0950.N0925
