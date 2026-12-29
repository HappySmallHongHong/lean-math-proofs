import Lean
/- Source: https://link.springer.com/article/10.1365/s13291-023-00268-w (Def. 3.15).
Locality semigroup encoded by a total operation with specified local domain;
the laws are required only on pairwise local tuples, as in the partial product.
Prove fourfold independence/grouping. -/
namespace LeanMathProofs.Range0151_0200.N0184
structure LS (α : Type) where
  loc : α → α → Prop
  mul : α → α → α
  symm : ∀ x y, loc x y → loc y x
  polarClosed : ∀ x y z, loc x y → loc x z → loc y z → loc (mul x y) z
  assocLocal : ∀ x y z, loc x y → loc x z → loc y z → mul (mul x y) z = mul x (mul y z)
theorem grouped {α} (S : LS α) (a b c d : α)
    (hab : S.loc a b) (hac : S.loc a c) (had : S.loc a d)
    (hbc : S.loc b c) (hbd : S.loc b d) (hcd : S.loc c d) :
    S.loc (S.mul a b) (S.mul c d) := by
  have h1 := S.polarClosed a b c hab hac hbc
  have h2 := S.polarClosed a b d hab had hbd
  exact S.symm _ _ (S.polarClosed c d _ hcd (S.symm _ _ h1) (S.symm _ _ h2))
theorem reassocFour {α} (S : LS α) (a b c d : α)
    (hab : S.loc a b) (hac : S.loc a c) (had : S.loc a d)
    (hbc : S.loc b c) (hbd : S.loc b d) (hcd : S.loc c d) :
    S.mul (S.mul (S.mul a b) c) d = S.mul a (S.mul b (S.mul c d)) := by
  rw [S.assocLocal (S.mul a b) c d (S.polarClosed a b c hab hac hbc) (S.polarClosed a b d hab had hbd) hcd]
  exact S.assocLocal a b (S.mul c d) hab
    (S.symm _ _ (S.polarClosed c d a hcd (S.symm _ _ hac) (S.symm _ _ had)))
    (S.symm _ _ (S.polarClosed c d b hcd (S.symm _ _ hbc) (S.symm _ _ hbd)))
def witness : LS Bool where
  loc x y := ¬ (x = true ∧ y = true)
  mul := Bool.or
  symm := by decide
  polarClosed := by decide
  assocLocal := by decide
#print axioms grouped
#print axioms reassocFour
#print axioms witness
end LeanMathProofs.Range0151_0200.N0184
