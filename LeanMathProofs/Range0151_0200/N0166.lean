import Lean
/- Source: https://pure.hw.ac.uk/ws/portalfiles/portal/45276158/Ehresmann.pdf#page=2
ES1–ES4, Lawson. Prove least-projection characterization of star. -/
namespace LeanMathProofs.Range0151_0200.N0166
structure ES (α : Type) where
  mul : α → α → α
  U : α → Prop
  star : α → α
  plus : α → α
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  idem : ∀ a, U a → mul a a = a
  comm : ∀ a b, U a → U b → mul a b = mul b a
  closed : ∀ a b, U a → U b → U (mul a b)
  starU : ∀ a, U (star a)
  plusU : ∀ a, U (plus a)
  starFix : ∀ a, U a → star a = a
  plusFix : ∀ a, U a → plus a = a
  right : ∀ a, mul a (star a) = a
  left : ∀ a, mul (plus a) a = a
  starLaw : ∀ a b, star (mul (star a) b) = star (mul a b)
  plusLaw : ∀ a b, plus (mul a (plus b)) = plus (mul a b)
theorem leastStar {α} (S : ES α) (a e : α) (he : S.U e) (h : S.mul a e = a) :
    S.mul (S.star a) e = S.star a := by
  have hp := S.closed (S.star a) e (S.starU a) he
  have h' := S.starLaw a e
  rwa [S.starFix _ hp,h] at h'
theorem leastPlus {α} (S : ES α) (a e : α) (he : S.U e) (h : S.mul e a = a) :
    S.mul e (S.plus a) = S.plus a := by
  have hp := S.closed e (S.plus a) he (S.plusU a)
  have h' := S.plusLaw e a
  rwa [S.plusFix _ hp,h] at h'
def witness : ES Bool where
  mul := Bool.and
  U _ := True
  star := id
  plus := id
  assoc := by decide
  idem := by decide
  comm := by decide
  closed := by decide
  starU := by decide
  plusU := by decide
  starFix := by decide
  plusFix := by decide
  right := by decide
  left := by decide
  starLaw := by decide
  plusLaw := by decide
#print axioms leastStar
#print axioms leastPlus
#print axioms witness
end LeanMathProofs.Range0151_0200.N0166
