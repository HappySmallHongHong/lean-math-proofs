import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0251_0300.N0289
def pal4 (a b : ℕ) : ℕ := 1001*a+110*b
def pal3 (c d : ℕ) : ℕ := 101*c+10*d
theorem unique (a b p q c d : ℕ) (_ha : 1≤a) (_ha' : a≤9) (hb:b≤9)
    (hp:1≤p) (hp':p≤9) (hq:q≤9) (hc:1≤c) (hc':c≤9) (hd:d≤9)
    (h : pal4 a b = pal4 p q + pal3 c d) : pal3 c d=121 := by
  unfold pal4 pal3 at *
  have hh : a=p ∨ a=p+1 := by omega
  rcases hh with rfl|he
  · omega
  · have hc1 : c=1 := by omega
    subst c
    omega
theorem attained : pal4 2 1 = pal4 1 9 + pal3 1 2 := by decide
end LeanMathProofs.Range0251_0300.N0289
#print axioms LeanMathProofs.Range0251_0300.N0289.unique
#print axioms LeanMathProofs.Range0251_0300.N0289.attained
