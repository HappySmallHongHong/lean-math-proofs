import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic
/- DOI 10.7153/mia-2023-26-28, Theorem 7, pp.436–437, Eq.6.
   The linear class is represented as a submodule. Its functional is defined only there. -/
namespace LeanMathProofs.Range0351_0400.N0397
def Superquadratic (α : ℝ → ℝ) : Prop :=
  ∀ a ≥ 0, ∃ C : ℝ, ∀ b ≥ 0, α a + C*(b-a) + α |b-a| ≤ α b

theorem solution {E : Type*} (L : Submodule ℝ (E → ℝ)) (A : L →ₗ[ℝ] ℝ)
    (hA : ∀ v : L, (∀ e, 0 ≤ v.val e) → 0 ≤ A v)
    (α : ℝ → ℝ) (hα : Superquadratic α)
    (θ φ w f : L)
    (hθ : ∀ e, 0 ≤ θ.val e) (hφ : ∀ e, 0 ≤ φ.val e)
    (hw : ∀ e, 0 ≤ w.val e) (hf : ∀ e, 0 ≤ f.val e)
    (hs : ∀ e, θ.val e + φ.val e = 1)
    (wf θw φw θwf φwf : L)
    (hwf : ∀ e, wf.val e = w.val e * f.val e)
    (hθw : ∀ e, θw.val e = θ.val e * w.val e)
    (hφw : ∀ e, φw.val e = φ.val e * w.val e)
    (hθwf : ∀ e, θwf.val e = θ.val e * w.val e * f.val e)
    (hφwf : ∀ e, φwf.val e = φ.val e * w.val e * f.val e)
    (hAw : 0 < A w) (hAt : 0 < A θw) (hAp : 0 < A φw) :
    α (A wf/A w) ≤ A θw/A w*α (A θwf/A θw) + A φw/A w*α (A φwf/A φw) -
      A θw/A w*α |A θwf/A θw-A wf/A w| -
      A φw/A w*α |A φwf/A φw-A wf/A w| := by
  have hweight : θw + φw = w := by
    apply Subtype.ext
    funext e
    change θw.val e+φw.val e=w.val e
    rw [hθw,hφw,← add_mul,hs,one_mul]
  have hweighted : θwf + φwf = wf := by
    apply Subtype.ext
    funext e
    change θwf.val e+φwf.val e=wf.val e
    rw [hθwf,hφwf,hwf,← add_mul,← add_mul,hs,one_mul]
  have hsum : A θw+A φw=A w := by rw [← map_add,hweight]
  have hsumf : A θwf+A φwf=A wf := by rw [← map_add,hweighted]
  have hnwf := hA wf (fun e => by rw [hwf]; exact mul_nonneg (hw e) (hf e))
  have hnt := hA θwf (fun e => by rw [hθwf]; exact mul_nonneg (mul_nonneg (hθ e) (hw e)) (hf e))
  have hnp := hA φwf (fun e => by rw [hφwf]; exact mul_nonneg (mul_nonneg (hφ e) (hw e)) (hf e))
  let m := A wf/A w
  let t := A θwf/A θw
  let p := A φwf/A φw
  let u := A θw/A w
  let v := A φw/A w
  have hmn : 0 ≤ m := div_nonneg hnwf hAw.le
  have htn : 0 ≤ t := div_nonneg hnt hAt.le
  have hpn : 0 ≤ p := div_nonneg hnp hAp.le
  have hun : 0 ≤ u := div_nonneg hAt.le hAw.le
  have hvn : 0 ≤ v := div_nonneg hAp.le hAw.le
  have huv : u+v=1 := by dsimp [u,v]; rw [← add_div,hsum,div_self hAw.ne']
  have hmean : u*t+v*p=m := by
    dsimp [u,t,v,p,m]
    field_simp [hAw.ne',hAt.ne',hAp.ne']
    rw [← hsumf]
    ring
  obtain ⟨C,hC⟩ := hα m hmn
  have h1 := mul_le_mul_of_nonneg_left (hC t htn) hun
  have h2 := mul_le_mul_of_nonneg_left (hC p hpn) hvn
  change α m ≤ u*α t+v*α p-u*α |t-m|-v*α |p-m|
  have h3 : u*C*(t-m)+v*C*(p-m)=0 := by
    calc
      _ = C*(u*t+v*p-(u+v)*m) := by ring
      _ = 0 := by rw [hmean,huv]; ring
  nlinarith [show u*α m+v*α m=α m by rw [← add_mul,huv,one_mul]]
#print axioms solution
end LeanMathProofs.Range0351_0400.N0397
