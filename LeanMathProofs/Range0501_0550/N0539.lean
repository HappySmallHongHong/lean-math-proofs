import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022FermatContest.html
Q25. Eight natural digits 1..9 around fixed middle 5 in a 3x3 grid.
All three rows, columns and two diagonals have sums divisible by5.
Residues of top-left a, top-right c uniquely determine the remaining six
residues; representatives of each residue are independently chosen. -/
namespace LeanMathProofs.Range0501_0550.N0539
def valid (a b c d e f g h : ℕ) : Prop :=
  (a+b+c)%5=0 ∧ (d+5+e)%5=0 ∧ (f+g+h)%5=0 ∧
  (a+d+f)%5=0 ∧ (b+5+g)%5=0 ∧ (c+e+h)%5=0 ∧
  (a+5+h)%5=0 ∧ (c+5+f)%5=0
def residues (a c : ℕ) : ℕ×ℕ×ℕ×ℕ×ℕ×ℕ :=
  let b := (10-a%5-c%5)%5
  let d := (5+c%5-a%5)%5
  (b,d,(5-d)%5,(5-c%5)%5,(5-b)%5,(5-a%5)%5)
theorem residue_iff (a b c d e f g h : ℕ) :
    valid a b c d e f g h ↔
      (b%5,d%5,e%5,f%5,g%5,h%5)=residues a c := by
  unfold valid residues
  simp only [Prod.mk.injEq]
  omega
def digits (r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 9).filter (fun n => n%5=r)
def ways (a c : ℕ) : ℕ :=
  let (b,d,e,f,g,h) := residues a c
  (digits a).card*(digits b).card*(digits c).card*(digits d).card*
    (digits e).card*(digits f).card*(digits g).card*(digits h).card
open scoped BigOperators in
def count : ℕ := ∑ a ∈ Finset.range 5, ∑ c ∈ Finset.range 5, ways a c

abbrev Grid := ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×ℕ
def fillings (p : ℕ×ℕ) : Finset Grid :=
  let (b,d,e,f,g,h) := residues p.1 p.2
  (digits p.1).product ((digits b).product ((digits p.2).product
    ((digits d).product ((digits e).product ((digits f).product
      ((digits g).product (digits h)))))))
def tags : Finset (Sigma fun _ : ℕ×ℕ => Grid) :=
  ((Finset.range 5).product (Finset.range 5)).sigma fillings
noncomputable def grids : Finset Grid := by classical exact tags.image Sigma.snd
theorem member_fillings (r s a b c d e f g h : ℕ) :
    (a,b,c,d,e,f,g,h)∈fillings (r,s) ↔
      a∈digits r ∧ c∈digits s ∧
      b∈digits (residues r s).1 ∧
      d∈digits (residues r s).2.1 ∧
      e∈digits (residues r s).2.2.1 ∧
      f∈digits (residues r s).2.2.2.1 ∧
      g∈digits (residues r s).2.2.2.2.1 ∧
      h∈digits (residues r s).2.2.2.2.2 := by
  simp only [fillings,residues,Finset.product_eq_sprod,Finset.mem_product]
  tauto
theorem digit_mem (r n : ℕ) : n∈digits r ↔ 1≤n ∧ n≤9 ∧ n%5=r := by
  simp [digits,and_assoc]
theorem grids_member (a b c d e f g h : ℕ) :
    (a,b,c,d,e,f,g,h)∈grids ↔
      (1≤a ∧ a≤9 ∧ 1≤b ∧ b≤9 ∧ 1≤c ∧ c≤9 ∧ 1≤d ∧ d≤9 ∧
      1≤e ∧ e≤9 ∧ 1≤f ∧ f≤9 ∧ 1≤g ∧ g≤9 ∧ 1≤h ∧ h≤9 ∧
      valid a b c d e f g h) := by
  classical
  simp only [grids,Finset.mem_image,tags,Finset.mem_sigma,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨r,s⟩,v⟩,⟨⟨hr,hs⟩,hv⟩,he⟩
    change v=(a,b,c,d,e,f,g,h) at he
    subst v
    rw [member_fillings] at hv
    simp only [digit_mem] at hv
    obtain ⟨⟨ha1,ha2,har⟩,⟨hc1,hc2,hcs⟩,⟨hb1,hb2,hbr⟩,⟨hd1,hd2,hdr⟩,
      ⟨he1,he2,her⟩,⟨hf1,hf2,hfr⟩,⟨hg1,hg2,hgr⟩,⟨hh1,hh2,hhr⟩⟩:=hv
    have hres : residues r s=residues a c := by
      rw [←har,←hcs]
      simp [residues,Nat.mod_mod]
    rw [hres] at hbr hdr her hfr hgr hhr
    exact ⟨ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2,he1,he2,hf1,hf2,hg1,hg2,hh1,hh2,
      (residue_iff a b c d e f g h).mpr (by
        rcases H : residues a c with ⟨r1,r2,r3,r4,r5,r6⟩
        simp_all)⟩
  · rintro ⟨ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2,he1,he2,hf1,hf2,hg1,hg2,hh1,hh2,hv⟩
    refine ⟨⟨(a%5,c%5),(a,b,c,d,e,f,g,h)⟩,
      ⟨⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩,?_⟩,rfl⟩
    rw [member_fillings]
    simp only [digit_mem]
    have hh := (residue_iff a b c d e f g h).mp hv
    have hres : residues (a%5) (c%5)=residues a c := by simp [residues,Nat.mod_mod]
    rw [hres,←hh]
    exact ⟨⟨ha1,ha2,True.intro⟩,⟨hc1,hc2,True.intro⟩,⟨hb1,hb2,rfl⟩,⟨hd1,hd2,rfl⟩,
      ⟨he1,he2,rfl⟩,⟨hf1,hf2,rfl⟩,⟨hg1,hg2,rfl⟩,⟨hh1,hh2,rfl⟩⟩

theorem fillings_card (r s : ℕ) : (fillings (r,s)).card=ways r s := by
  simp [fillings,residues,ways,Finset.card_product,Nat.mul_assoc]

theorem tag_inj : Set.InjOn (fun p : Sigma fun _ : ℕ×ℕ => Grid => p.2) ↑tags := by
  rintro ⟨⟨r,s⟩,⟨a,b,c,d,e,f,g,h⟩⟩ h1 ⟨⟨r',s'⟩,v⟩ h2 he
  change (a,b,c,d,e,f,g,h)=v at he
  subst v
  simp only [Finset.mem_coe,tags,Finset.mem_sigma,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range] at h1 h2
  rw [member_fillings] at h1 h2
  simp only [digit_mem] at h1 h2
  have hr : r=r' := by omega
  have hs : s=s' := by omega
  subst r'
  subst s'
  rfl

theorem grids_card : grids.card=count := by
  classical
  unfold grids
  rw [Finset.card_image_of_injOn tag_inj,tags,Finset.card_sigma,count,Finset.product_eq_sprod,Finset.sum_product]
  simp only [fillings_card]

theorem count_eq : count=3073 := by decide
theorem answer : count%100=73 := by rw [count_eq]
#print axioms residue_iff
#print axioms member_fillings
#print axioms grids_member
#print axioms fillings_card
#print axioms tag_inj
#print axioms grids_card
#print axioms count_eq
#print axioms answer
end LeanMathProofs.Range0501_0550.N0539
