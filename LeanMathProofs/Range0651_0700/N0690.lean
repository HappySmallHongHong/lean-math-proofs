import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0690
open Finset
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000
/-- Numbers of positive and negative triple products: choose the zero or two,
or respectively one or three, negative indices. -/
def positiveCount (m p : ℕ) := p.choose 3 + (m.choose 2)*p
def negativeCount (m p : ℕ) := m.choose 3 + (p.choose 2)*m
def balanced (m p : ℕ) : Prop := positiveCount m p=negativeCount m p
instance (m p : ℕ) : Decidable (balanced m p) := by unfold balanced; infer_instance
/-- Index triples can be represented by a set of selected negative positions and
a set of selected positive positions, since the negatives precede the positives. -/
def choice (m p k : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Finset.range m).powersetCard k) ×ˢ ((Finset.range p).powersetCard (3-k))
def positiveChoices (m p : ℕ) := choice m p 0 ∪ choice m p 2
def negativeChoices (m p : ℕ) := choice m p 1 ∪ choice m p 3
lemma choice_disjoint (m p i j : ℕ) (h : i≠j) : Disjoint (choice m p i) (choice m p j) := by
  apply Finset.disjoint_left.mpr
  intro q h1 h2
  unfold choice at h1 h2
  have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h1).1).2
  have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h2).1).2
  exact h (hc1.symm.trans hc2)
theorem count_positive (m p : ℕ) : (positiveChoices m p).card=positiveCount m p := by
  rw [positiveChoices,Finset.card_union_of_disjoint (choice_disjoint m p 0 2 (by decide))]
  simp [choice,positiveCount,Finset.card_product,Finset.card_powersetCard, Nat.choose_one_right]
theorem count_negative (m p : ℕ) : (negativeChoices m p).card=negativeCount m p := by
  rw [negativeChoices,Finset.card_union_of_disjoint (choice_disjoint m p 1 3 (by decide))]
  simp [choice,negativeCount,Finset.card_product,Finset.card_powersetCard, Nat.choose_one_right,
    add_comm,mul_comm]
theorem balanced_choices (m p : ℕ) :
    balanced m p ↔ (positiveChoices m p).card=(negativeChoices m p).card := by
  rw [count_positive,count_negative,balanced]
lemma choose2 (n : ℕ) : 2*(n.choose 2 : ℤ) = (n:ℤ)*((n:ℤ)-1) := by
  have h := Nat.choose_succ_right_eq n 1
  simp [Nat.choose_one_right] at h
  cases n with
  | zero => norm_num
  | succ n =>
    have hh : ((n+1).choose 2)*2=(n+1)*n := by simpa using h
    have hh' : 2*((n+1).choose 2:ℤ)=((n:ℤ)+1)*n := by exact_mod_cast (show 2*(n+1).choose 2=(n+1)*n by omega)
    simpa [Int.natCast_succ] using hh' 
lemma choose3 (n : ℕ) : 6*(n.choose 3 : ℤ) = (n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2) := by
  rcases n with _|_|n
  · norm_num
  · decide
  · have h := Nat.choose_succ_right_eq (n+1+1) 2
    have hh : ((n+1+1).choose 3:ℤ)*3=((n+1+1).choose 2:ℤ)*n := by exact_mod_cast h
    have h2 := choose2 (n+1+1)
    push_cast at hh h2 ⊢
    nlinarith [congrArg (fun t : ℤ => t*n) h2]
lemma criterion (m p : ℕ) :
  balanced m p ↔ m=p ∨ (p:ℤ)^2-2*m*p+m^2-3*p-3*m+2=0 := by
  unfold balanced positiveCount negativeCount
  have hm2 := choose2 m
  have hp2 := choose2 p
  have hm3 := choose3 m
  have hp3 := choose3 p
  have hm2' := congrArg (fun t : ℤ => 3*t*(p:ℤ)) hm2
  have hp2' := congrArg (fun t : ℤ => 3*t*(m:ℤ)) hp2
  have hpoly : 6*((p.choose 3:ℤ)+(m.choose 2:ℤ)*p-((m.choose 3:ℤ)+(p.choose 2:ℤ)*m)) =
      ((p:ℤ)-m)*((p:ℤ)^2-2*m*p+m^2-3*p-3*m+2) := by
    dsimp at hm2' hp2'
    ring_nf at hm2' hp2' hm3 hp3 ⊢
    linarith only [hm2',hp2',hm3,hp3]
  constructor
  · intro h
    have hz : (p.choose 3:ℤ)+(m.choose 2:ℤ)*p=(m.choose 3:ℤ)+(p.choose 2:ℤ)*m := by exact_mod_cast h
    have hfac : ((p:ℤ)-m)*((p:ℤ)^2-2*m*p+m^2-3*p-3*m+2)=0 := by linarith only [hpoly,hz]
    rcases mul_eq_zero.mp hfac with h|h
    · left; omega
    · exact Or.inr h
  · intro h
    have hfac : ((p:ℤ)-m)*((p:ℤ)^2-2*m*p+m^2-3*p-3*m+2)=0 := by
      rcases h with rfl|h
      · ring
      · rw [h,mul_zero]
    have hz : (p.choose 3:ℤ)+(m.choose 2:ℤ)*p=(m.choose 3:ℤ)+(p.choose 2:ℤ)*m := by linarith only [hpoly,hfac]
    exact_mod_cast hz
def goodPairs : Finset (ℕ×ℕ) :=
  ((Icc 1 1000 : Finset ℕ) ×ˢ (Icc 1 1000 : Finset ℕ)).filter
    (fun q => q.1≤q.2 ∧ 3≤q.1+q.2 ∧ balanced q.1 q.2)
def diag : Finset (ℕ×ℕ) := (Icc 2 1000).image (fun k => (k,k))
def mval (d : ℕ) := ((d-1)*(d-2))/6
def pval (d : ℕ) := mval d+d
def delta : Finset ℕ := (Icc 1 80).filter (fun d =>
  0<mval d ∧ pval d≤1000 ∧ d*d+2=3*(mval d+pval d))
def offDiag : Finset (ℕ×ℕ) := delta.image (fun d => (mval d,pval d))
lemma membership (m p : ℕ) : (m,p)∈goodPairs ↔ (m,p)∈diag∪offDiag := by
  simp only [goodPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_union,diag,offDiag,Finset.mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hm,hm'⟩,hp,hp'⟩,hle,ht,hbal⟩
    rcases (criterion m p).mp hbal with h|h
    · left
      subst p
      exact ⟨m,⟨by omega,hm'⟩,rfl,rfl⟩
    · right
      let d := p-m
      have hda : d+m=p := by dsimp [d]; omega
      have hcast : (d:ℤ)+m=p := by exact_mod_cast hda
      have hdEq : (d:ℤ)^2+2=3*((m:ℤ)+p) := by
        nlinarith [congrArg (fun t : ℤ => t^2) hcast,congrArg (fun t : ℤ => t*(m:ℤ)) hcast,hcast]
      have hdNat : d*d+2=3*(m+p) := by exact_mod_cast (show (d:ℤ)*(d:ℤ)+2=3*((m:ℤ)+p) by nlinarith only [hdEq])
      have hd0 : 0<d := by
        by_contra! hh
        have hdz : d=0 := by omega
        simp [hdz] at hdNat
        omega
      have hd80 : d≤80 := by
        by_contra! hh
        have hh' := Nat.mul_le_mul (show 81≤d by omega) (show 81≤d by omega)
        omega
      have hd2 : 2≤d := by
        by_contra! hh
        have hz : d=1 := by omega
        rw [hz] at hdNat
        omega
      have hmul : (d-1)*(d-2)=6*m := by
        have h1 : (d-1)+1=d := by omega
        have h2 : (d-2)+2=d := by omega
        nlinarith [congrArg (fun t : ℕ => t*(d-2)) h1,congrArg (fun t : ℕ => d*t) h2]
      have hmval : mval d=m := by unfold mval; rw [hmul]; omega
      have hpval : pval d=p := by unfold pval; rw [hmval]; omega
      refine ⟨d,?_,hmval,hpval⟩
      simp [delta,hmval,hpval,hd0,hd80,hdNat]
      omega
  · rintro (⟨k,⟨hk,hk'⟩,rfl,rfl⟩|⟨d,hd,rfl,rfl⟩)
    · exact ⟨⟨⟨by omega,hk'⟩,by omega,hk'⟩,le_rfl,by omega,(criterion k k).mpr (Or.inl rfl)⟩
    · simp only [delta,Finset.mem_filter,Finset.mem_Icc] at hd
      obtain ⟨⟨hd,hd'⟩,hm,hp,he⟩ := hd
      have hm' : mval d≤pval d := by unfold pval; omega
      refine ⟨⟨⟨hm,hm'.trans hp⟩,by omega,hp⟩,hm',?_,?_⟩
      · unfold pval; omega
      · apply (criterion _ _).mpr
        right
        have hh : ((d:ℤ)^2+2)=3*((mval d:ℤ)+(pval d:ℤ)) := by exact_mod_cast (show d^2+2=3*(mval d+pval d) by simpa [pow_two] using he)
        have hpp : (pval d:ℤ)=mval d+d := by unfold pval; push_cast; rfl
        rw [hpp] at hh ⊢
        nlinarith only [hh]
theorem solution : goodPairs.card=1047 := by
  have h : goodPairs=diag∪offDiag := by ext ⟨m,p⟩; exact membership m p
  have hd : Disjoint diag offDiag := by
    apply Finset.disjoint_left.mpr
    intro q hq1 hq2
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hq2
    have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    simp only [Prod.mk.injEq,pval] at he
    omega
  have h1 : diag.card=999 := by
    rw [diag,Finset.card_image_of_injective _ (by intro a b h; exact congrArg Prod.fst h),Nat.card_Icc]
  have h2 : offDiag.card=48 := by
    rw [offDiag,Finset.card_image_of_injective _]
    · decide
    · intro a b h
      simp only [Prod.mk.injEq,pval] at h
      omega
  rw [h,Finset.card_union_of_disjoint hd,h1,h2]
#print axioms balanced_choices
#print axioms solution
end LeanMathProofs.Range0651_0700.N0690
