import Mathlib.Tactic
/-! Andy Liu, Mathematics Competitions 34(1) (2021), Spring 2020 P6
pp107–108, https://www.wfnmc.org/Journal%202021%201.pdf#page=109 .
Tournament 41 Junior A-level P4. A grid side is m+1; horizontal and vertical
edges indexed separately, each once. Independent affine real labeling.
-/
namespace LeanMathProofs.Range1051_1100.N1095
abbrev Edge (m : ℕ) := (Fin (m+1)×Fin m) ⊕ (Fin m×Fin (m+1))
def coord {m : ℕ} : Edge m → ℕ×ℕ
  | .inl (i,j) => (i.val,j.val)
  | .inr (i,j) => (i.val,m+j.val)

theorem coord_inj {m : ℕ} : Function.Injective (coord : Edge m→_) := by
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨u,v⟩|⟨u,v⟩) h
  · simp [coord] at h
    have hi : i=u := Fin.ext h.1
    have hj : j=v := Fin.ext h.2
    subst i; subst j; rfl
  · have h2:=congrArg Prod.snd h
    simp [coord] at h2
    omega
  · have h2:=congrArg Prod.snd h
    simp [coord] at h2
    omega
  · simp [coord] at h
    have hi : i=u := Fin.ext h.1
    have hj : j=v := Fin.ext h.2
    subst i; subst j; rfl

theorem coord_bound {m : ℕ} (e:Edge m) :
    (coord e).2<2*m+1 ∧ (2*m+1)*(coord e).1+(coord e).2<2*m*(m+1) := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · have hi := i.isLt
    have hj := j.isLt
    change j.val<2*m+1 ∧ (2*m+1)*i.val+j.val<2*m*(m+1)
    have hmul := Nat.mul_le_mul_left (2*m+1) (show i.val≤m by omega)
    constructor
    · omega
    · nlinarith
  · have hi := i.isLt
    have hj := j.isLt
    change m+j.val<2*m+1 ∧ (2*m+1)*i.val+(m+j.val)<2*m*(m+1)
    have hmul := Nat.mul_le_mul_left (2*m+1) (show i.val+1≤m by omega)
    constructor
    · omega
    · nlinarith

def idx {m : ℕ} (e:Edge m) : Fin (2*m*(m+1)) :=
  ⟨(2*m+1)*(coord e).1+(coord e).2,(coord_bound e).2⟩

theorem idx_injective {m:ℕ} : Function.Injective (idx : Edge m→_) := by
  intro e f h
  have hval := congrArg Fin.val h
  change (2*m+1)*(coord e).1+(coord e).2=(2*m+1)*(coord f).1+(coord f).2 at hval
  have hdiv := congrArg (fun t:ℕ=>t/(2*m+1)) hval
  have hmod := congrArg (fun t:ℕ=>t%(2*m+1)) hval
  simp only [Nat.mul_add_div (by omega : 0<2*m+1),Nat.div_eq_of_lt (coord_bound e).1,
    Nat.div_eq_of_lt (coord_bound f).1, Nat.add_zero] at hdiv
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (coord_bound e).1,
    Nat.mod_eq_of_lt (coord_bound f).1] at hmod
  exact coord_inj (Prod.ext hdiv hmod)

theorem idx_bijective {m:ℕ} : Function.Bijective (idx : Edge m→_) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨idx_injective,?_⟩
  simp
  ring

noncomputable def label (m i j:ℕ) : ℝ := (((2*m+1:ℝ)*i+j)/2)+1/4
noncomputable def total {m:ℕ} : Edge m → ℝ
  | .inl (i,j) => label m i j+label m i (j.val+1)
  | .inr (i,j) => label m i j+label m (i.val+1) j

theorem exact_value {m:ℕ} (e:Edge m) : total e=(idx e).val+1 := by
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> simp [total,label,idx,coord] <;> ring

theorem exact_once {m:ℕ} (k:Fin (2*m*(m+1))) :
    ∃! e : Edge m, total e=(k.val:ℝ)+1 := by
  obtain ⟨e,he⟩:=idx_bijective.2 k
  refine ⟨e,by change total e=(k.val:ℝ)+1; rw [exact_value,he],?_⟩
  intro f hf
  change total f=(k.val:ℝ)+1 at hf
  rw [exact_value] at hf
  have hval : (idx f).val=k.val := by exact_mod_cast (add_right_cancel hf)
  exact idx_injective ((Fin.ext hval).trans he.symm)
#print axioms coord_inj
#print axioms coord_bound
#print axioms idx_injective
#print axioms idx_bijective
#print axioms exact_value
#print axioms exact_once
end LeanMathProofs.Range1051_1100.N1095
