import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
/-! Marichal–Teheux, Barycentrically associative and preassociative functions,
arXiv:1406.4345, Definition 1.2 and related context-substitution results.
https://arxiv.org/pdf/1406.4345#page=3
B-preassociativity preserves equal values when equal-length blocks are
substituted in arbitrary left and right contexts. Unlike ordinary
preassociativity, comparisons of different arities need not be preserved.
-/
namespace LeanMathProofs.Range0651_0700.N0686
structure BPre (X Y : Type*) where
  eval : List X → Y
  substContext : ∀ x y y' z, y.length = y'.length → eval y = eval y' →
    eval (x ++ y ++ z) = eval (x ++ y' ++ z)

theorem twoBlocks (B : BPre X Y) (a b c d b' d' e : List X)
    (hb : b.length = b'.length) (hd : d.length = d'.length)
    (eb : B.eval b = B.eval b') (ed : B.eval d = B.eval d') :
    B.eval (a++b++c++d++e) = B.eval (a++b'++c++d'++e) := by
  have h1 := B.substContext a b b' (c++d++e) hb eb
  have h2 := B.substContext (a++b'++c) d d' e hd ed
  simpa only [List.append_assoc] using (show B.eval (a++b++(c++d++e)) =
      B.eval ((a++b'++c)++d'++e) from by
        rw [h1]
        simpa only [List.append_assoc] using h2)

def avg (l : List ℚ) : ℚ := l.sum / (l.length : ℚ)

theorem equalSum (u v : List ℚ) (hl : u.length = v.length)
    (he : avg u = avg v) : u.sum = v.sum := by
  by_cases hn : u.length = 0
  · have hu := List.length_eq_zero_iff.mp hn
    have hv := List.length_eq_zero_iff.mp (hl.symm.trans hn)
    simp [hu,hv]
  · have hd : (u.length : ℚ) ≠ 0 := by exact_mod_cast hn
    unfold avg at he
    rw [← hl] at he
    exact (div_left_inj' hd).mp he

def model : BPre ℚ ℚ where
  eval := avg
  substContext := by
    intro x y y' z hl he
    simp only [avg,List.sum_append,List.length_append]
    rw [hl,equalSum y y' hl he]

theorem notPreassociative :
    model.eval [1] = model.eval [1,1] ∧
    model.eval [0,1] ≠ model.eval [0,1,1] := by
  norm_num [model,avg]
#print axioms twoBlocks
#print axioms equalSum
#print axioms model
#print axioms notPreassociative
end LeanMathProofs.Range0651_0700.N0686
