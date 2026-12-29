import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Three core clustering-quality-measure requirements (scale invariance,
consistency and richness), Ackerman & Ben-David, NeurIPS 2008:
https://proceedings.neurips.cc/paper/2008/file/beed13602b9b0e6ecb5b568ff5058f07-Paper.pdf
A partition is encoded as an equivalence relation. Dissimilarities need not
satisfy the triangle inequality (source scope). An explicit binary score
witnesses all three postulates, not an assertion of perturbation invariance.
-/
namespace LeanMathProofs.Range0551_0600.N0576
structure Dissim (X : Type*) where
  d : X → X → ℝ
  diag : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  sym : ∀ x y, d x y = d y x

def nontrivial (C : Setoid X) : Prop :=
  (∃ x y, x ≠ y ∧ C.r x y) ∧ ∃ x y, ¬ C.r x y

def separated (D : Dissim X) (C : Setoid X) : Prop :=
  ∀ a b c d, C.r a b → ¬ C.r c d → D.d a b < D.d c d

structure Quality (X : Type*) where
  val : Dissim X → Setoid X → ℝ
  nonnegative : ∀ d c, 0 ≤ val d c
  scale : ∀ d e r, 0 < r → (∀ a b, e.d a b = r*d.d a b) → ∀ c, val e c = val d c
  consistent : ∀ d e c, (∀ a b, c.r a b → e.d a b ≤ d.d a b) →
    (∀ a b, ¬ c.r a b → d.d a b ≤ e.d a b) → val d c ≤ val e c
  rich : ∀ c, nontrivial c → ∃ d, ∀ e, e ≠ c → val d e < val d c

noncomputable def witnessD (C : Setoid X) : Dissim X := by
  classical
  let f : X → X → ℝ := fun a b : X => if a = b then 0 else if C.r a b then 1 else 2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x; simp [f]
  · intro x y h; simp [f,h]; split <;> norm_num
  · intro x y
    have h : C.r x y ↔ C.r y x := ⟨C.iseqv.symm,C.iseqv.symm⟩
    by_cases he : x = y
    · subst y; simp [f]
    · simp [f, he, Ne.symm he, h]

theorem witnessSeparated (C : Setoid X) : separated (witnessD C) C := by
  classical
  intro a b c d hab hcd
  have hne : c ≠ d := fun h => hcd (h ▸ C.iseqv.refl c)
  change (if a = b then (0:ℝ) else if C.r a b then 1 else 2) <
    (if c = d then 0 else if C.r c d then 1 else 2)
  simp [hne,hab,hcd]
  split <;> norm_num

theorem separatedUnique {C E : Setoid X} (hE : nontrivial E) (hsep : separated (witnessD C) E) :
    E = C := by
  classical
  apply Setoid.ext
  intro x y
  constructor
  · intro he
    by_contra hc
    obtain ⟨a,b,hab⟩ := hE.2
    have hn : x ≠ y := fun h => hc (h ▸ C.iseqv.refl x)
    have hh := hsep x y a b he hab
    change (if x = y then (0:ℝ) else if C.r x y then 1 else 2) <
      (if a = b then 0 else if C.r a b then 1 else 2) at hh
    simp [hn,hc] at hh
    split at hh <;> norm_num at hh
    split at hh <;> norm_num at hh
  · intro hc
    by_cases he : E.r x y
    · exact he
    · exfalso
      obtain ⟨a,b,hab,hrel⟩ := hE.1
      have hn : x ≠ y := fun h => he (h ▸ E.iseqv.refl x)
      have hh := hsep a b x y hrel he
      change (if a = b then (0:ℝ) else if C.r a b then 1 else 2) <
        (if x = y then 0 else if C.r x y then 1 else 2) at hh
      simp [hab,hn,hc] at hh
      split at hh <;> norm_num at hh

noncomputable def score (D : Dissim X) (C : Setoid X) : ℝ := by
  classical
  exact if nontrivial C ∧ separated D C then 1 else 0

noncomputable def model (X : Type*) : Quality X := by
  classical
  refine ⟨score, ?_, ?_, ?_, ?_⟩
  · intro d c; unfold score; split <;> norm_num
  · intro d e r hr h c
    have heq : separated d c ↔ separated e c := by
      constructor <;> intro H a b x y h₁ h₂
      · rw [h,h]; exact mul_lt_mul_of_pos_left (H a b x y h₁ h₂) hr
      · have hh := H a b x y h₁ h₂
        rw [h,h] at hh
        exact lt_of_mul_lt_mul_left hh hr.le
    unfold score; rw [heq]
  · intro d e c h1 h2
    have hh : separated d c → separated e c := by
      intro hs a b x y h₁ h₂
      exact lt_of_le_of_lt (h1 a b h₁) (lt_of_lt_of_le (hs a b x y h₁ h₂) (h2 x y h₂))
    unfold score
    split
    · rename_i h; simp [h.1, hh h.2]
    · split <;> norm_num
  · intro c hc
    refine ⟨witnessD c, ?_⟩
    intro e hne
    have hn : ¬ (nontrivial e ∧ separated (witnessD c) e) :=
      fun ⟨ht,hs⟩ => hne (separatedUnique ht hs)
    simp [score, hc, witnessSeparated, hn]
def twoBlock : Setoid (Fin 3) where
  r a b := (a == 2) = (b == 2)
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem concretePerfectScore : (model (Fin 3)).val (witnessD twoBlock) twoBlock = 1 := by
  have h : nontrivial twoBlock := by
    refine ⟨⟨0,1,by decide,?_⟩,⟨0,2,?_⟩⟩
    · change ((0 : Fin 3) == 2) = ((1 : Fin 3) == 2)
      decide
    · change ¬ (((0 : Fin 3) == 2) = ((2 : Fin 3) == 2))
      decide
  change score (witnessD twoBlock) twoBlock = 1
  simp [score,h,witnessSeparated]
#print axioms concretePerfectScore
#print axioms witnessSeparated
#print axioms separatedUnique
#print axioms model
end LeanMathProofs.Range0551_0600.N0576
