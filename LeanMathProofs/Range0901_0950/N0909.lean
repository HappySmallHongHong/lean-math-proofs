import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
/-! Pattanaik and Xu (1990), On Ranking Opportunity Sets in Terms of Freedom
of Choice, https://ideas.repec.org/p/ctl/louvre/1990036.html .
Nonempty finite opportunity sets. Singleton indifference, strict two-versus-one
monotonicity and independence under adding a common new option.
Comparisons are only asserted on nonempty sets. We derive strict inclusion
monotonicity and equal-cardinality indifference by cancellation. -/
namespace LeanMathProofs.Range0901_0950.N0909
variable {X : Type*} [DecidableEq X]
structure Freedom (X : Type*) [DecidableEq X] where
  ge : Finset X → Finset X → Prop
  refl : ∀ s, s.Nonempty → ge s s
  trans : ∀ a b c, a.Nonempty → b.Nonempty → c.Nonempty → ge a b → ge b c → ge a c
  total : ∀ a b, a.Nonempty → b.Nonempty → ge a b ∨ ge b a
  singleton : ∀ x y, ge {x} {y}
  strictPair : ∀ x y, x≠y → ge {x,y} {x} ∧ ¬ ge {x} {x,y}
  independent : ∀ a b x, a.Nonempty → b.Nonempty → x∉a → x∉b →
    (ge (insert x a) (insert x b) ↔ ge a b)

theorem addStrict (F : Freedom X) (x : X) (s : Finset X)
    (hne : s.Nonempty) (hx : x∉s) : F.ge (insert x s) s ∧ ¬F.ge s (insert x s) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hxa : x≠a := by intro h; subst x; simp at hx
      have hxs : x∉s := fun h => hx (Finset.mem_insert_of_mem h)
      have ha' : a∉insert x s := by simp [hxa.symm,ha]
      rw [Finset.insert_comm]
      constructor
      · exact (F.independent (insert x s) s a (Finset.insert_nonempty _ _) hs ha' ha).2 (ih hs hxs).1
      · exact fun h => (ih hs hxs).2 ((F.independent s (insert x s) a hs
            (Finset.insert_nonempty _ _) ha ha').1 h)
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      have hxa : a≠x := by intro h; subst x; simp at hx
      have hpair : ({x,a} : Finset X) = {a,x} := by ext z; simp [or_comm]
      simp only [Finset.insert_empty,hpair]
      exact F.strictPair a x hxa

theorem replacement (F : Freedom X) (a b : X) (s : Finset X)
    (ha : a∉s) (hb : b∉s) : F.ge (insert a s) (insert b s) := by
  induction s using Finset.induction_on with
  | empty => simpa using F.singleton a b
  | @insert c s hc ih =>
    have hca : c≠a := by intro h; subst c; simp at ha
    have hcb : c≠b := by intro h; subst c; simp at hb
    have ha' : a∉s := fun h=>ha (Finset.mem_insert_of_mem h)
    have hb' : b∉s := fun h=>hb (Finset.mem_insert_of_mem h)
    rw [Finset.insert_comm a c,Finset.insert_comm b c]
    exact (F.independent _ _ c (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
      (by simp [hc,hca]) (by simp [hc,hcb])).2 (ih ha' hb')

theorem equalCard (F : Freedom X) (s t : Finset X) (hs : s.Nonempty)
    (ht : t.Nonempty) (hc : s.card=t.card) : F.ge s t := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hsn : s.Nonempty
    · by_cases hat : a∈t
      · have hct : s.card=(t.erase a).card := by
          rw [Finset.card_insert_of_not_mem ha] at hc
          rw [Finset.card_erase_of_mem hat]
          omega
        have htn : (t.erase a).Nonempty := by
          rw [←Finset.card_pos,←hct]
          exact Finset.card_pos.mpr hsn
        have h := (F.independent s (t.erase a) a hsn htn ha (Finset.not_mem_erase _ _)).2
          (ih (t.erase a) hsn htn hct)
        rwa [Finset.insert_erase hat] at h
      · obtain ⟨b,hbt⟩ := ht
        have hct : s.card=(t.erase b).card := by
          rw [Finset.card_insert_of_not_mem ha] at hc
          rw [Finset.card_erase_of_mem hbt]
          omega
        have htn : (t.erase b).Nonempty := by
          rw [←Finset.card_pos,←hct]
          exact Finset.card_pos.mpr hsn
        have ha' : a∉t.erase b := fun h => hat (Finset.mem_of_mem_erase h)
        have h := (F.independent s (t.erase b) a hsn htn ha ha').2
          (ih (t.erase b) hsn htn hct)
        have hrep := replacement F a b (t.erase b) ha' (Finset.not_mem_erase _ _)
        rw [Finset.insert_erase hbt] at hrep
        exact F.trans _ _ _ (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) ⟨b,hbt⟩ h hrep
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
      subst s
      have htt : t.card=1 := by simpa using hc.symm
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp htt
      subst t
      simpa using F.singleton a b

theorem strictInclusion (F : Freedom X) (s t : Finset X) (ht : t.Nonempty)
    (h : t ⊂ s) : F.ge s t ∧ ¬F.ge t s := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    obtain ⟨a,ha,hsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp h
    have he : (s.erase a).Nonempty := ht.mono hsub
    have hs : s.Nonempty := ⟨a,ha⟩
    have hstep := addStrict F a (s.erase a) he (Finset.not_mem_erase _ _)
    rw [Finset.insert_erase ha] at hstep
    by_cases ht' : t=s.erase a
    · rw [ht']
      exact hstep
    · have hh := ih (s.erase a) (Finset.erase_ssubset ha) t ht
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,ht'⟩)
      exact ⟨F.trans _ _ _ hs he ht hstep.1 hh.1,fun hge=>hstep.2 (F.trans _ _ _ he ht hs hh.1 hge)⟩

theorem cardinalRepresentation (F : Freedom X) (s t : Finset X) (hs : s.Nonempty)
    (ht : t.Nonempty) : F.ge s t ↔ t.card≤s.card := by
  have forward : ∀ (a b : Finset X), a.Nonempty → b.Nonempty → b.card≤a.card →
      F.ge a b := by
    intro a b ha hb hab
    obtain ⟨q,hqa,hq⟩ := Finset.exists_subset_card_eq hab
    have hqn : q.Nonempty := by rw [←Finset.card_pos,hq]; exact Finset.card_pos.mpr hb
    have he := equalCard F q b hqn hb hq
    by_cases heq : q=a
    · rwa [heq] at he
    · exact F.trans _ _ _ ha hqn hb
        (strictInclusion F a q hqn (Finset.ssubset_iff_subset_ne.mpr ⟨hqa,heq⟩)).1 he
  constructor
  · intro h
    by_contra! hc
    obtain ⟨q,hqt,hq⟩ := Finset.exists_subset_card_eq hc.le
    have hqn : q.Nonempty := by rw [←Finset.card_pos,hq]; exact Finset.card_pos.mpr hs
    have he := equalCard F q s hqn hs hq
    have hneq : q≠t := by intro h'; subst q; omega
    have hstrict := strictInclusion F t q hqn (Finset.ssubset_iff_subset_ne.mpr ⟨hqt,hneq⟩)
    exact hstrict.2 (F.trans _ _ _ hqn hs ht he h)
  · exact forward s t hs ht

def model : Freedom X where
  ge a b := b.card ≤ a.card
  refl := by intros; rfl
  trans := by intros; omega
  total := by intros; omega
  singleton := by simp
  strictPair := by intro x y h; simp [Finset.card_insert_of_not_mem,h]
  independent := by intro a b x ha hb hxa hxb; simp [Finset.card_insert_of_not_mem,hxa,hxb]

theorem modelConcrete : (model (X:=ℕ)).ge {0,1} {2} ∧ ¬ (model (X:=ℕ)).ge {2} {0,1} := by norm_num [model]

#print axioms addStrict
#print axioms replacement
#print axioms equalCard
#print axioms strictInclusion
#print axioms cardinalRepresentation
#print axioms model
#print axioms modelConcrete
end LeanMathProofs.Range0901_0950.N0909
