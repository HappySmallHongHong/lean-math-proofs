import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
/-! André near-vector spaces, endomorphism scalars, fixed-point free
action and generating quasi-kernel; see
https://link.springer.com/article/10.1007/s13370-024-01168-7 section2.
Scalars as abstract group-with-zero action with distinguished -1 map.
No scalar addition assumed. Quasikernel addition is uniquely induced
at each nonzero vector. -/
namespace LeanMathProofs.Range0551_0600.N0552
def qker {G V : Type} [Add V] (act : G→V→V) (v : V) :=
 ∀ a b,∃ c,act a v+act b v=act c v
structure NVS (G V : Type) [GroupWithZero G] [AddCommGroup V] where
  act : G→V→V
  negOne : G
  negOneLaw : ∀ v,act negOne v= -v
  zero : ∀ v,act 0 v=0
  one : ∀ v,act 1 v=v
  additive : ∀ a x y,act a (x+y)=act a x+act a y
  assoc : ∀ a b x,act a (act b x)=act (a*b) x
  free : ∀ a b x,x≠0→act a x=act b x→a=b
  spans : ∀ v,∃ l : List V,(∀ x∈l,qker act x)∧l.sum=v
variable {G V : Type} [GroupWithZero G] [AddCommGroup V] (N : NVS G V)
theorem inducedAdditionUnique (x : V) (hx : x≠0) (h : qker N.act x) (a b : G) :
    ∃ c,N.act a x+N.act b x=N.act c x∧∀ d,N.act a x+N.act b x=N.act d x→d=c := by
  obtain ⟨c,hc⟩:=h a b
  exact ⟨c,hc,fun d hd=>N.free d c x hx (hd.symm.trans hc)⟩
theorem kernelStable (x : V) (g : G) (hg : g≠0) (h : qker N.act x) : qker N.act (N.act g x) := by
  intro a b
  obtain ⟨c,hc⟩:=h (a*g) (b*g)
  refine ⟨c*g⁻¹,?_⟩
  rw [N.assoc,N.assoc,hc,N.assoc,mul_assoc,inv_mul_cancel₀ hg,mul_one]
noncomputable def model : NVS ℝ ℝ where
  act:=fun a v=>a*v
  negOne:= -1
  negOneLaw:=by intro x; ring
  zero:=zero_mul
  one:=one_mul
  additive:=mul_add
  assoc:=by intros; ring
  free:=by intro a b x hx h; exact mul_right_cancel₀ hx h
  spans:=by
    intro v
    refine ⟨[v],?_,by simp⟩
    intro x _
    exact fun a b=>⟨a+b,by ring⟩
#print axioms inducedAdditionUnique
#print axioms kernelStable
#print axioms model
end LeanMathProofs.Range0551_0600.N0552
