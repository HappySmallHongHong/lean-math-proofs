import Lean
/- Source: https://eprints.lib.hokudai.ac.jp/repo/huscap/all/43231/SR2010.pdf#page=146
Scott-Suppes semiorder: irreflexivity, intervality and semitransitivity.
Show that transitivity holds while indifference need not be transitive. -/
namespace LeanMathProofs.Range0101_0150.N0131
structure Semi (α : Type) where
  lt : α → α → Prop
  irref : ∀ x, ¬ lt x x
  interval : ∀ a b c d, lt a b → lt c d → lt a d ∨ lt c b
  semitrans : ∀ a b c d, lt a b → lt b c → lt a d ∨ lt d c
theorem trans {α} (S : Semi α) (a b c : α) (hab : S.lt a b) (hbc : S.lt b c) :
    S.lt a c := (S.interval a b b c hab hbc).elim id (fun h => False.elim (S.irref b h))
def indiff {α} (S : Semi α) (a b : α) := ¬ S.lt a b ∧ ¬ S.lt b a
def threshold : Semi Int where
  lt x y := x+1 < y
  irref := by intro; omega
  interval := by intro; omega
  semitrans := by intro; omega
theorem indiffFails : indiff threshold 0 1 ∧ indiff threshold 1 2 ∧ ¬ indiff threshold 0 2 := by
  unfold indiff threshold
  omega
#print axioms trans
#print axioms threshold
#print axioms indiffFails
end LeanMathProofs.Range0101_0150.N0131
