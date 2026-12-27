import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic
/- Bin-Saad–Aown, JCA 27 DOI 10.7153/jca-2026-27-15,
 Eq(10) p211, Thm3 Eq(26) p213. Generalized binomial coefficients
 defined by the falling product. The correct version of Eq26 uses
 truncation at min(m,n); the ordinary untruncated 2F1 is not equal
 in general. Counterexample uses integer parameters, so 2F1 terminates. -/
namespace BinSaadTruncatedHypergeomErratum
open Finset
noncomputable def falling (a:ℂ) (k:ℕ):ℂ:=∏ j ∈ range k, (a-(j:ℂ))
noncomputable def rising (a:ℂ) (k:ℕ):ℂ:=∏ j ∈ range k, (a+(j:ℂ))
noncomputable def chooseC (a:ℂ) (k:ℕ):ℂ:=falling a k/(k.factorial:ℂ)
noncomputable def term (a b z:ℂ) (k:ℕ):ℂ:=
  rising a k*rising b k/((k.factorial:ℂ)^2)*z^k
noncomputable def S (α β x y τ:ℂ) (m n:ℕ):ℂ:=
  ∑ k ∈ range (min m n+1), chooseC (n+α) k*chooseC (m+β) k*(-1)^k*τ^k*x^(m-k)*y^(n-k)
private theorem rise_neg (a:ℂ) (k:ℕ):rising (-a) k=(-1)^k*falling a k:=by
  unfold rising falling
  have H:(∏ j ∈ range k,(-1:ℂ))=(-1)^k:=by simp
  rw [←H,←prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  ring

theorem corrected (α β x y τ:ℂ) (m n:ℕ) (hx:x≠0) (hy:y≠0):
    S α β x y τ m n=x^m*y^n*∑ k ∈ range (min m n+1),term (-β-m) (-α-n) (-τ/(x*y)) k:=by
  unfold S
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkk:k≤min m n:=by have H:=mem_range.mp hk;omega
  have hm:k≤m:=hkk.trans (min_le_left _ _)
  have hn:k≤n:=hkk.trans (min_le_right _ _)
  have hfact:(k.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hsign:(-1:ℂ)^k*(-1)^k=1:=by rw [←mul_pow];norm_num
  unfold term chooseC
  rw [show -β-(m:ℂ)=-(m+β) by ring,show -α-(n:ℂ)=-(n+α) by ring,rise_neg,rise_neg]
  rw [pow_sub₀ x hx hm,pow_sub₀ y hy hn,div_pow,mul_pow,neg_pow]
  field_simp [hfact,pow_ne_zero k hx,pow_ne_zero k hy]
  rw [show -τ=(-1)*τ by ring,mul_pow]
  linear_combination -(falling (↑n+α) k*falling (↑m+β) k*(-1)^k*τ^k*x^m*y^n*(↑k.factorial:ℂ)^2*(x^k*y^k))*hsign

private theorem tail_zero (k:ℕ) (hk:2≤k):term (-1) (-1) (-1) k=0:=by
  have H:rising (-1) k=0:=by
    unfold rising
    exact prod_eq_zero (mem_range.mpr (by omega:1<k)) (by norm_num)
  simp [term,H]
theorem published_counterexample :
    S 1 1 1 1 1 0 0=1 ∧
    (∑' k:ℕ,term (-1) (-1) (-1) k)=0 ∧
    S 1 1 1 1 1 0 0≠1^0*1^0*(∑' k:ℕ,term (-1) (-1) (-1) k) :=by
  have HS:S 1 1 1 1 1 0 0=1:=by norm_num [S,chooseC,falling]
  have HT:(∑' k:ℕ,term (-1) (-1) (-1) k)=0:=by
    rw [tsum_eq_sum (s:=range 2) (fun k hk=>tail_zero k (by simpa using hk))]
    norm_num [term,rising,sum_range_succ,prod_range_succ]
  rw [HS,HT]
  norm_num
#print axioms corrected
#print axioms published_counterexample
end BinSaadTruncatedHypergeomErratum
