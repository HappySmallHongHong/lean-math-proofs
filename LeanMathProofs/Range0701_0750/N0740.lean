import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/- R. Tınaztepe, JMI 17 (2023), Theorem 5 pp.1643–1644,
   https://files.ele-math.com/articles/jmi-17-107.pdf#page=5.
   Reverse negation KL lower bound in logical entropy. -/
namespace LeanMathProofs.Range0701_0750.N0740
open Set Finset
open scoped BigOperators
noncomputable def L (x : ℝ) := Real.log x-Real.log (1-x)
private theorem logit_concave : ConcaveOn ℝ (Ioc 0 (1/2)) L := by
  have hd {x : ℝ} (hx : x∈Ioc (0:ℝ) (1/2)) : HasDerivAt L (1/x+1/(1-x)) x := by
    have H := (Real.hasDerivAt_log hx.1.ne').sub ((Real.hasDerivAt_log (show 1-x≠0 by linarith [hx.2])).comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)))
    convert H using 1
    · simp [L]
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioc _ _)
  · exact fun x hx => (hd hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(hd hx').deriv,(hd hy').deriv]
    have hden : ∀ t∈Ioc (0:ℝ) (1/2), 1/t+1/(1-t)=1/(t*(1-t)) := by
      intro t ht
      field_simp [ht.1.ne',show 1-t≠0 by linarith [ht.2]]
    rw [hden x hx',hden y hy']
    apply one_div_le_one_div_of_le (mul_pos hx'.1 (by linarith [hx'.2]))
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤1-x-y by linarith [hx'.2,hy'.2])]

noncomputable def H {ι : Type*} [Fintype ι] (p : ι→ℝ) := 1-∑ i,(p i)^2
noncomputable def neg {ι : Type*} [Fintype ι] (p : ι→ℝ) (i:ι) :=
  (1-p i)/((Fintype.card ι:ℝ)-1)
noncomputable def KL {ι : Type*} [Fintype ι] (p : ι→ℝ) := ∑ i, neg p i*Real.log (neg p i/p i)
theorem solution {ι : Type*} [Fintype ι] (p : ι→ℝ) (hn : 2≤Fintype.card ι)
    (hp : ∀ i,0<p i ∧ p i≤1/2) (hs : ∑ i,p i=1) :
    Real.log (((Fintype.card ι:ℝ)-1-H p)/H p)-Real.log ((Fintype.card ι:ℝ)-1) ≤ KL p := by
  let N := (Fintype.card ι:ℝ)-1
  have hN : 0<N := by
    dsimp [N]
    have h : (2:ℝ)≤Fintype.card ι := by exact_mod_cast hn
    linarith
  let w := neg p
  have hw (i:ι) : 0<w i := div_pos (by linarith [(hp i).2]) hN
  have hwS : ∑ i,w i=1 := by
    change (∑ i,(1-p i)/N)=1
    rw [←sum_div,sum_sub_distrib,hs]
    simp [N,hN.ne']
  let M := ∑ i,w i*p i
  have hM : 0<M := by
    apply sum_pos (fun i _=>mul_pos (hw i) (hp i).1)
    exact univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega : 0<Fintype.card ι))
  have hM2 : M≤1/2 := by
    calc
      M ≤ ∑ i,w i*(1/2) := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hp i).2 (hw i).le)
      _ = _ := by rw [←sum_mul,hwS,one_mul]
  have hMH : M=H p/N := by
    unfold M H w neg
    change (∑ i,(1-p i)/N*p i)=(1-∑ i,p i^2)/N
    calc
      _ = ∑ i,(p i-p i^2)/N := by apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [←sum_div,sum_sub_distrib,hs]
  have hH : 0<H p := by rw [hMH] at hM; exact (div_pos_iff.mp hM).elim And.left (fun h=>False.elim (not_lt_of_ge hN.le h.2))
  have hHN : 0<N-H p := by
    have h := (div_le_iff₀ hN).mp (hMH ▸ hM2)
    calc
      0 < N/2 := half_pos hN
      _ ≤ N-H p := by linarith only [h]
  have hJ := logit_concave.le_map_sum (t:=univ) (w:=w) (p:=p) (fun i _=>(hw i).le) hwS (fun i _=>hp i)
  simp only [smul_eq_mul] at hJ
  change (∑ i,w i*L (p i))≤L M at hJ
  have hKL : KL p= -(∑ i,w i*L (p i))-Real.log N := by
    unfold KL
    change (∑ i,w i*Real.log (w i/p i)) = _
    calc
      _ = ∑ i,(-w i*L (p i)-w i*Real.log N) := by
        apply sum_congr rfl
        intro i _
        rw [Real.log_div (hw i).ne' (hp i).1.ne']
        change w i*(Real.log ((1-p i)/N)-Real.log (p i))=_
        rw [Real.log_div (show 1-p i≠0 by linarith [(hp i).2]) hN.ne']
        unfold L
        ring
      _ = _ := by rw [sum_sub_distrib, ←sum_mul, hwS,one_mul,←sum_neg_distrib]; congr 1; apply sum_congr rfl; intro i _; ring
  have hlog : L M = -Real.log ((N-H p)/H p) := by
    unfold L
    rw [hMH,Real.log_div hH.ne' hN.ne',show 1-H p/N=(N-H p)/N by field_simp,Real.log_div hHN.ne' hN.ne',Real.log_div hHN.ne' hH.ne']
    ring
  change Real.log ((N-H p)/H p)-Real.log N≤KL p
  rw [hKL]
  linarith
theorem uniform_equality {ι : Type*} [Fintype ι] (hn : 2≤Fintype.card ι) :
    let p : ι→ℝ := fun _=>1/(Fintype.card ι:ℝ)
    Real.log (((Fintype.card ι:ℝ)-1-H p)/H p)-Real.log ((Fintype.card ι:ℝ)-1)=KL p := by
  dsimp
  let N : ℝ := Fintype.card ι
  have hN : 2≤N := by dsimp [N]; exact_mod_cast hn
  have hn0 : N≠0 := by linarith
  have hn1 : N-1≠0 := by linarith
  have hH : H (fun _ : ι=>1/N)=(N-1)/N := by
    unfold H
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change 1-N*(1/N)^2=(N-1)/N
    field_simp
    ring
  have hneg (i : ι) : neg (fun _ : ι=>1/N) i=1/N := by
    unfold neg
    change (1-1/N)/(N-1)=1/N
    field_simp
    ring
  change Real.log ((N-1-H (fun _ : ι=>1/N))/H (fun _ : ι=>1/N))-Real.log (N-1)=KL (fun _ : ι=>1/N)
  rw [hH,show (N-1-(N-1)/N)/((N-1)/N)=N-1 by field_simp; ring,sub_self]
  unfold KL
  symm
  apply sum_eq_zero
  intro i _
  rw [hneg]
  rw [div_self (show 1/N≠0 by positivity),Real.log_one,mul_zero]
#print axioms solution
#print axioms uniform_equality
end LeanMathProofs.Range0701_0750.N0740
