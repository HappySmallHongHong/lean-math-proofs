import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
/-! Khani–Moretti–Öztürk, An Ordinal Banzhaf Index for Social Ranking,
IJCAI 2019, Defs.3–5 and Theorem1:
https://ijcai.org/proceedings/2019/0054.pdf#page=4
Two-player strict coalitional ranking specialization. Coalitional
anonymity reduces to equal positive marginal counts for each compared
player (two contexts; negatives determined by positives). Neutrality
swaps players. Monotonicity is one negative-to-positive flip for a
player while the other three marginal signs are unchanged.
-/
namespace LeanMathProofs.Range0751_0800.N0789
structure Profile where
  rank : Bool × Bool → ℕ
  injective : Function.Injective rank

def gain (P : Profile) (i ctx : Bool) : Bool :=
  if i then decide (P.rank (ctx,false) < P.rank (ctx,true))
  else decide (P.rank (false,ctx) < P.rank (true,ctx))

def score (P : Profile) (i : Bool) : ℕ :=
  (if gain P i false then 1 else 0) + (if gain P i true then 1 else 0)

def swap (P : Profile) : Profile where
  rank c := P.rank (c.2,c.1)
  injective := by
    intro a b h
    have e := P.injective h
    exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

theorem swapScore (P : Profile) (i : Bool) : score (swap P) i = score P (!i) := by
  cases i <;> rfl

structure Ranking where
  better : Profile → Bool → Bool → Prop
  refl : ∀ P i, better P i i
  trans : ∀ P i j k, better P i j → better P j k → better P i k
  total : ∀ P i j, better P i j ∨ better P j i
  anonymity : ∀ P Q i j, score P i = score Q i → score P j = score Q j →
    (better P i j ↔ better Q i j)
  neutrality : ∀ P i j, better (swap P) i j ↔ better P (!i) (!j)
  monotonicity : ∀ P Q i j ctx, i ≠ j → gain P i ctx = false → gain Q i ctx = true →
    (∀ k, k ≠ ctx → gain P i k = gain Q i k) →
    (∀ k, gain P j k = gain Q j k) → better P i j →
    better Q i j ∧ ¬ better Q j i

theorem equalCountsTie (R : Ranking) (P : Profile) (h : score P false = score P true) :
    R.better P false true ∧ R.better P true false := by
  have ha : R.better P false true ↔ R.better (swap P) false true :=
    R.anonymity P (swap P) false true (by rw [swapScore]; exact h) (by rw [swapScore]; exact h.symm)
  have hb := R.neutrality P false true
  have hc : R.better P false true ↔ R.better P true false := ha.trans hb
  rcases R.total P false true with h1|h1
  · exact ⟨h1,hc.mp h1⟩
  · exact ⟨hc.mpr h1,h1⟩

def model : Ranking where
  better P i j := score P j ≤ score P i
  refl := fun _ _ => le_rfl
  trans := fun _ _ _ _ h1 h2 => le_trans h2 h1
  total := fun _ _ _ => le_total _ _
  anonymity := by intro P Q i j h1 h2; simp only [h1,h2]
  neutrality := by intro P i j; simp [swapScore]
  monotonicity := by
    intro P Q i j ctx hij hP hQ hOther hJ h
    have he : score Q i = score P i + 1 := by
      cases ctx
      · have h1 := hOther true (by decide)
        simp [score,hP,hQ,h1]
        omega
      · have h1 := hOther false (by decide)
        simp [score,hP,hQ,h1]
    have hj : score P j = score Q j := by simp [score,hJ]
    constructor <;> omega

def exampleProfile : Profile where
  rank c := (if c.1 then 2 else 0)+(if c.2 then 1 else 0)
  injective := by
    intro x y h
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem concrete : model.better exampleProfile false true ∧ model.better exampleProfile true false := by
  change score exampleProfile true ≤ score exampleProfile false ∧ score exampleProfile false ≤ score exampleProfile true
  decide
#print axioms swapScore
#print axioms equalCountsTie
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0751_0800.N0789
