import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0462
open scoped BigOperators

/-- Label the children in increasing order of their postcard counts, which
does not change any group restriction or the total. -/
theorem total (f : Fin 17 → ℕ) (hmono : Monotone f)
    (hsmall : 14 ≤ f 0+f 1+f 2)
    (hlarge : f 12+f 13+f 14+f 15+f 16 ≤25)
    (heven : (∑ i, f i)%2=0) : ∑ i, f i =84 := by
  have h12 : f 12≤5 := by
    have h13 := hmono (show (12:Fin 17)≤13 by decide)
    have h14 := hmono (show (12:Fin 17)≤14 by decide)
    have h15 := hmono (show (12:Fin 17)≤15 by decide)
    have h16 := hmono (show (12:Fin 17)≤16 by decide)
    omega
  have h01 := hmono (show (0:Fin 17)≤1 by decide)
  have h12' := hmono (show (1:Fin 17)≤2 by decide)
  have h2 := hmono (show (2:Fin 17)≤12 by decide)
  have h1eq : f 1=5 := by omega
  have h0range : f 0=4 ∨ f 0=5 := by omega
  have h12eq : f 12=5 := by omega
  have h16eq : f 16=5 := by
    have h13 := hmono (show (12:Fin 17)≤13 by decide)
    have h14 := hmono (show (12:Fin 17)≤14 by decide)
    have h15 := hmono (show (12:Fin 17)≤15 by decide)
    have h16 := hmono (show (12:Fin 17)≤16 by decide)
    omega
  have hall (i : Fin 17) (hi : i≠0) : f i=5 := by
    have hilo : (1:Fin 17)≤ i := by
      have hne : i.val≠0 := fun h => hi (Fin.ext h)
      omega
    have hihi : i≤(16:Fin 17) := by omega
    have hL := hmono hilo
    have hU := hmono hihi
    omega
  have hrest (i : Fin 16) : f i.succ=5 := hall i.succ (by simp)
  have hh : (∑ i, f i) = f 0+80 := by
    rw [Fin.sum_univ_succ]
    simp [hrest]
  omega

#print axioms total
end LeanMathProofs.Range0451_0500.N0462
