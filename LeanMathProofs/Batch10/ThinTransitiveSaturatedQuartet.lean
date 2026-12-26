import Lean
import Mathlib.Data.Fintype.Basic
/-! Thin, transitive and saturated binary quartet systems (only resolved
quartets), Calamai–Rubei Definition6, restricted binary tree scope,
https://www.mat.univie.ac.at/~slc/wpapers/s76calarube.pdf#page=3 .
For five distinct leaves, derive incompatibility propagation via saturation. -/
namespace Batch10.ThinTransitiveSaturatedQuartet
set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
abbrev distinct4 {A : Type} (a b c d : A) := a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d
abbrev distinct5 {A : Type} (a b c d e : A) := distinct4 a b c d∧e≠a∧e≠b∧e≠c∧e≠d
structure QS (A : Type) where
  Q : A→A→A→A→Prop
  distinct : ∀ a b c d,Q a b c d→distinct4 a b c d
  swapL : ∀ a b c d,Q a b c d↔Q b a c d
  swapR : ∀ a b c d,Q a b c d↔Q a b d c
  flip : ∀ a b c d,Q a b c d↔Q c d a b
  thin : ∀ a b c d,Q a b c d→¬Q a c b d∧¬Q a d b c
  complete : ∀ a b c d,distinct4 a b c d→Q a b c d∨Q a c b d∨Q a d b c
  saturate : ∀ a b c d e,distinct5 a b c d e→Q a b c d→Q a e c d∨Q a b c e
  trans : ∀ a b c d e,distinct5 a b c d e→Q a e c d→Q b e c d→Q a b c d
variable {A : Type} (S : QS A)
theorem incompatibleExtension (a b c d e : A) (h5 : distinct5 a b c d e)
    (h : S.Q a b c d) (hbad : S.Q a c b e) : S.Q a e c d := by
  rcases S.saturate a b c d e h5 h with yes|no
  · exact yes
  · exact False.elim ((S.thin a b c e no).1 hbad)
abbrev rel (a b c d : Fin 5) := distinct4 a b c d ∧
  ((a.val<c.val∧a.val<d.val∧b.val<c.val∧b.val<d.val)∨
   (c.val<a.val∧c.val<b.val∧d.val<a.val∧d.val<b.val))
def model : QS (Fin 5) where
  Q:=rel
  distinct:=by decide
  swapL:=by decide
  swapR:=by decide
  flip:=by decide
  thin:=by intro a b c d h; simp only [rel,distinct4,ne_eq,Fin.ext_iff] at *; omega
  complete:=by intro a b c d h; simp only [rel,distinct4,ne_eq,Fin.ext_iff] at *; omega
  saturate:=by intro a b c d e h hq; simp only [rel,distinct4,distinct5,ne_eq,Fin.ext_iff] at *; omega
  trans:=by intro a b c d e hd h1 h2; simp only [rel,distinct4,distinct5,ne_eq,Fin.ext_iff] at *; omega
#print axioms incompatibleExtension
#print axioms model
end Batch10.ThinTransitiveSaturatedQuartet
