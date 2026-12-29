import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026FermatContest.html
Q24. Counts a,b of grey-only and spotted-only rocks, both and neither
each m. Thus n=a+b+2m, grey:spotted = (a+m):(b+m)=5:2. All counts
natural, 100<n<300. Count distinct ordered (m,n). -/
namespace LeanMathProofs.Range0501_0550.N0544
def feasible (m n : ℕ) : Prop :=
  100<n ∧ n<300 ∧ ∃ a b : ℕ, n=a+b+2*m ∧ 2*(a+m)=5*(b+m) ∧ 0<b+m
theorem feasible_iff (m n : ℕ) : feasible m n ↔ ∃ k : ℕ, 15≤k ∧ k≤42 ∧ n=7*k ∧ m≤2*k := by
  constructor
  · rintro ⟨hl,hu,a,b,ht,hr,hb⟩
    refine ⟨(b+m)/2,?_⟩
    omega
  · rintro ⟨k,hl,hu,rfl,hm⟩
    refine ⟨by omega,by omega,5*k-m,2*k-m,?_⟩
    omega
def index : Finset (Sigma fun _ : ℕ => ℕ) :=
  (Finset.Icc 15 42).sigma (fun k => Finset.range (2*k+1))
def toPair : (Sigma fun _ : ℕ => ℕ) ↪ ℕ×ℕ where
  toFun p := (p.2,7*p.1)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [Prod.mk.injEq] at h
    have : a=c := by omega
    subst c
    have : b=d := h.1
    subst d
    rfl
def pairs := index.map toPair
theorem pair_membership (m n : ℕ) : (m,n)∈pairs ↔ feasible m n := by
  rw [feasible_iff]
  simp only [pairs,index,Finset.mem_map,Finset.mem_sigma,Finset.mem_Icc,Finset.mem_range]
  constructor
  · rintro ⟨⟨k,l⟩,⟨⟨hl,hu⟩,hm⟩,he⟩
    change 15≤k at hl
    change k≤42 at hu
    change l<2*k+1 at hm
    change (l,7*k)=(m,n) at he
    simp only [Prod.mk.injEq] at he
    exact ⟨k,hl,hu,by omega,by omega⟩
  · rintro ⟨k,hl,hu,hn,hm⟩
    refine ⟨⟨k,m⟩,⟨⟨hl,hu⟩,by change m<2*k+1; omega⟩,?_⟩
    change (m,7*k)=(m,n)
    rw [hn]
theorem pair_count : pairs.card=1624 := by
  rw [pairs,Finset.card_map,index,Finset.card_sigma]
  decide
theorem answer : pairs.card%100=24 := by rw [pair_count]
#print axioms feasible_iff
#print axioms pair_membership
#print axioms pair_count
#print axioms answer
end LeanMathProofs.Range0501_0550.N0544
