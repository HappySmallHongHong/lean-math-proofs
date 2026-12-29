import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0201_0250.N0230
def num (a b c : ℕ) := 100*a+10*b+c
def mediocre (a b c : ℕ) : Prop :=
  0<a ∧ a<10 ∧ 0<b ∧ b<10 ∧ 0<c ∧ c<10 ∧ a≠b ∧ b≠c ∧ c≠a ∧
  num a b c + num a c b + num b a c + num b c a + num c a b + num c b a = 6*num a b c
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem finite_classification : ∀ a b c : Fin 10,
  (0<a.val ∧ 0<b.val ∧ 0<c.val ∧ a≠b ∧ b≠c ∧ c≠a ∧ 7*a.val=3*b.val+4*c.val) ↔
  (a.val=4 ∧ b.val=8 ∧ c.val=1) ∨ (a.val=5 ∧ b.val=1 ∧ c.val=8) ∨
  (a.val=5 ∧ b.val=9 ∧ c.val=2) ∨ (a.val=6 ∧ b.val=2 ∧ c.val=9) := by decide +kernel

theorem classification (a b c : ℕ) : mediocre a b c ↔
  (a=4 ∧ b=8 ∧ c=1) ∨ (a=5 ∧ b=1 ∧ c=8) ∨
  (a=5 ∧ b=9 ∧ c=2) ∨ (a=6 ∧ b=2 ∧ c=9) := by
  unfold mediocre num
  constructor
  · rintro ⟨ha,ha',hb,hb',hc,hc',hab,hbc,hca,h⟩
    apply (finite_classification ⟨a,ha'⟩ ⟨b,hb'⟩ ⟨c,hc'⟩).mp
    exact ⟨ha,hb,hc,fun he => hab (congrArg Fin.val he),
      fun he => hbc (congrArg Fin.val he),fun he => hca (congrArg Fin.val he),by change 7*a=3*b+4*c; omega⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num

theorem maximum (a b c : ℕ) (h : mediocre a b c) : num a b c ≤ 629 := by
  rcases (classification a b c).mp h with h|h|h|h <;>
    obtain ⟨rfl,rfl,rfl⟩ := h <;> decide
theorem attained : mediocre 6 2 9 ∧ num 6 2 9 = 629 := by norm_num [mediocre,num]
end LeanMathProofs.Range0201_0250.N0230
#print axioms LeanMathProofs.Range0201_0250.N0230.classification
#print axioms LeanMathProofs.Range0201_0250.N0230.maximum
#print axioms LeanMathProofs.Range0201_0250.N0230.attained
