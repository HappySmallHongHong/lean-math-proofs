import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
/-! Sequential effect algebra, Gudder–Greechie, sequential product laws S1–S5,
https://link.springer.com/article/10.1007/s10773-023-05431-8#Sec15 (Def. 4.7).
Partial sum is represented by Option. The neutral sum law is included explicitly
(as an equivalent standard consequence of effect-algebra axioms).
-/
namespace LeanMathProofs.Range0601_0650.N0614
structure SEA (A : Type*) where
  zero : A
  one : A
  comp : A → A
  add : A → A → Option A
  mul : A → A → A
  addComm : ∀ a b, add a b = add b a
  addAssoc : ∀ a b c, (add a b).bind (fun u => add u c) = (add b c).bind (fun v => add a v)
  neutral : ∀ a, add a zero = some a
  compSum : ∀ a, add a (comp a) = some one
  compUnique : ∀ a b, add a b = some one → b = comp a
  noOne : ∀ a b, add one a = some b → a = zero
  distributive : ∀ a b c d, add b c = some d → add (mul a b) (mul a c) = some (mul a d)
  leftOne : ∀ a, mul one a = a
  zeroCommutes : ∀ a b, mul a b = zero → mul b a = zero
  compCommutes : ∀ a b, mul a b = mul b a → mul a (comp b) = mul (comp b) a
  assocCommutes : ∀ a b c, mul a b = mul b a → mul a (mul b c) = mul (mul a b) c
  productCommutes : ∀ c a b, mul c a = mul a c → mul c b = mul b c →
    mul c (mul a b) = mul (mul a b) c
  sumCommutes : ∀ c a b s, mul c a = mul a c → mul c b = mul b c →
    add a b = some s → mul c s = mul s c

theorem neutralForced (E : SEA A) {a b : A} (h : E.add a b = some a) : b = E.zero := by
  have h' := E.addAssoc b a (E.comp a)
  rw [E.addComm b a, h, E.compSum] at h'
  change E.add a (E.comp a) = E.add b E.one at h'
  rw [E.compSum] at h'
  have h'' : E.add E.one b = some E.one := by
    simpa [Option.bind, E.addComm b E.one] using h'.symm
  exact E.noOne b E.one h''

theorem mulZero (E : SEA A) (a : A) :
    E.mul a E.zero = E.zero ∧ E.mul E.zero a = E.zero := by
  have h := E.distributive a E.one E.zero E.one (E.neutral _)
  have hz := neutralForced E h
  exact ⟨hz, E.zeroCommutes _ _ hz⟩

theorem rightOne (E : SEA A) (a : A) : E.mul a E.one = a := by
  have hcomp : E.comp E.zero = E.one := by
    apply (E.compUnique E.zero E.one _).symm
    rw [E.addComm,E.neutral]
  have hz := mulZero E a
  have h := E.compCommutes a E.zero (hz.1.trans hz.2.symm)
  rw [hcomp,E.leftOne] at h
  exact h

abbrev B := Bool × Bool
def sumB (a b : B) : Option B :=
  if (a.1 && b.1) || (a.2 && b.2) then none else some (a.1 || b.1, a.2 || b.2)
def compB (a : B) : B := (!a.1, !a.2)
def mulB (a b : B) : B := (a.1 && b.1, a.2 && b.2)
def model : SEA B where
  zero := (false,false)
  one := (true,true)
  comp := compB
  add := sumB
  mul := mulB
  addComm := by decide
  addAssoc := by decide
  neutral := by decide
  compSum := by decide
  compUnique := by decide
  noOne := by decide
  distributive := by decide
  leftOne := by decide
  zeroCommutes := by decide
  compCommutes := by decide
  assocCommutes := by decide
  productCommutes := by decide
  sumCommutes := by decide

theorem crossZero : model.mul (true,false) (false,true) = model.zero := by decide
#print axioms neutralForced
#print axioms mulZero
#print axioms rightOne
#print axioms model
#print axioms crossZero
end LeanMathProofs.Range0601_0650.N0614
