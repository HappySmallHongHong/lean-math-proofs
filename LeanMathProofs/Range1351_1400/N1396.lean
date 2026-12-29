import Mathlib.Tactic
/-! Sopena oriented coloring (1997; survey 2016). Adjacent vertices
have distinct colors and no two arcs use the same color pair in
opposite direction. Generic finite vertex set; directed 2-path rule. -/
namespace LeanMathProofs.Range1351_1400.N1396
def OrientedColor {V C : Type} (arc : V → V → Prop) (f : V → C) : Prop :=
  (∀ u v, arc u v → f u≠f v) ∧
  (∀ u v x y, arc u v → arc x y → f u=f y → f v≠f x)

theorem path_two_ends {V C : Type} {arc : V→V→Prop} {f : V→C}
    (h : OrientedColor arc f) {u v w : V} (h₁ : arc u v) (h₂ : arc v w) :
    f u≠f w := by
  intro he
  exact h.2 u v v w h₁ h₂ he rfl

def directedCycle {n : ℕ} [NeZero n] (i j : Fin n) : Prop := i+1=j

theorem directed_four_injective {k : ℕ} {f : Fin 4 → Fin k}
    (h : OrientedColor directedCycle f) : Function.Injective f := by
  intro i j he
  by_contra hn
  have hr : directedCycle i j ∨ directedCycle j i ∨
      ∃ v : Fin 4, directedCycle i v ∧ directedCycle v j := by
    fin_cases i <;> fin_cases j <;> simp_all [directedCycle]
  rcases hr with h₁|h₂|⟨v,h₁,h₂⟩
  · exact h.1 i j h₁ he
  · exact h.1 j i h₂ he.symm
  · exact path_two_ends h h₁ h₂ he

theorem directed_four_requires_four {k : ℕ} {f : Fin 4 → Fin k}
    (h : OrientedColor directedCycle f) : 4≤k := by
  simpa using Fintype.card_le_of_injective f (directed_four_injective h)

theorem directed_six_three : OrientedColor directedCycle
    (fun i : Fin 6 => ⟨i.val%3,by omega⟩ : Fin 6→Fin 3) := by
  unfold OrientedColor directedCycle
  decide
#print axioms path_two_ends
#print axioms directed_four_injective
#print axioms directed_four_requires_four
#print axioms directed_six_three
end LeanMathProofs.Range1351_1400.N1396
