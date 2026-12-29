import Mathlib.Tactic
/-! Irving–Manlove b-coloring model: proper coloring with a
representative of each color adjacent to every other color.
Concrete four-vertex path and five-cycle classification witnesses. -/
namespace LeanMathProofs.Range1301_1350.N1324
def BColor {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (f : Fin n → Fin k) : Prop :=
  (∀ u v, adj u v = true → f u≠f v) ∧
  (∀ c, ∃ u, f u=c ∧ ∀ d, d≠c → ∃ v, adj u v=true ∧ f v=d)
instance {n k : ℕ} (adj : Fin n → Fin n → Bool) (f : Fin n → Fin k) :
    Decidable (BColor adj f) := by
  unfold BColor; infer_instance

def path (i j : Fin 4) := decide (i.val+1=j.val ∨ j.val+1=i.val)
def cycle (i j : Fin 5) := decide (i+1=j ∨ j+1=i)

theorem path_two : BColor path (![0,1,0,1] : Fin 4 → Fin 2) := by decide
theorem path_no_three : ∀ f : Fin 4 → Fin 3, ¬ BColor path f := by
  intro f hf
  have middle (c : Fin 3) : f 1=c ∨ f 2=c := by
    obtain ⟨u,hu,hn⟩ := hf.2 c
    have h1 : c+1≠c := by fin_cases c <;> decide
    have h2 : c+2≠c := by fin_cases c <;> decide
    have h12 : c+1≠c+2 := by fin_cases c <;> decide
    obtain ⟨v,hv,hvc⟩ := hn (c+1) h1
    obtain ⟨w,hw,hwc⟩ := hn (c+2) h2
    have hne : v≠w := by
      intro h; subst w; exact h12 (hvc.symm.trans hwc)
    fin_cases u
    · exfalso
      have hV : v=1 := by fin_cases v <;> simp_all [path]
      have hW : w=1 := by fin_cases w <;> simp_all [path]
      exact hne (hV.trans hW.symm)
    · exact Or.inl hu
    · exact Or.inr hu
    · exfalso
      have hV : v=2 := by fin_cases v <;> simp_all [path]
      have hW : w=2 := by fin_cases w <;> simp_all [path]
      exact hne (hV.trans hW.symm)
  have h0 := middle 0
  have h1 := middle 1
  have h2 := middle 2
  have contradiction : ∀ a b : Fin 3, ¬ ((a=0 ∨ b=0) ∧ (a=1 ∨ b=1) ∧ (a=2 ∨ b=2)) := by decide
  exact contradiction (f 1) (f 2) ⟨h0,h1,h2⟩
theorem cycle_three : BColor cycle (![0,1,2,0,1] : Fin 5 → Fin 3) := by decide
theorem cycle_no_four : ∀ f : Fin 5 → Fin 4, ¬ BColor cycle f := by
  intro f hf
  obtain ⟨u,_,hn⟩ := hf.2 0
  obtain ⟨v,hv,hv1⟩ := hn 1 (by decide)
  obtain ⟨w,hw,hw2⟩ := hn 2 (by decide)
  obtain ⟨z,hz,hz3⟩ := hn 3 (by decide)
  have hvw : v≠w := by intro h; subst w; exact (by decide : (1:Fin 4)≠2) (hv1.symm.trans hw2)
  have hvz : v≠z := by intro h; subst z; exact (by decide : (1:Fin 4)≠3) (hv1.symm.trans hz3)
  have hwz : w≠z := by intro h; subst z; exact (by decide : (2:Fin 4)≠3) (hw2.symm.trans hz3)
  have neighbor (i j : Fin 5) (h : cycle i j=true) : j=i+1 ∨ j=i-1 := by
    fin_cases i <;> fin_cases j <;> revert h <;> decide
  rcases neighbor u v hv with h|h <;> rcases neighbor u w hw with h'|h' <;>
    rcases neighbor u z hz with h''|h''
  all_goals first | exact hvw (h.trans h'.symm) | exact hvz (h.trans h''.symm) | exact hwz (h'.trans h''.symm)
#print axioms path_two
#print axioms path_no_three
#print axioms cycle_three
#print axioms cycle_no_four
end LeanMathProofs.Range1301_1350.N1324
