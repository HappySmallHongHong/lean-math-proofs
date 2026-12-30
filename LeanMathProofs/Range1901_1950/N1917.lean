import Mathlib
/-! Bu, DML14 (2024) pp1–2, area-weight enumerator first-return decomposition. Exact area from pre-step heights; algebraic local decomposition, not global generating function. -/
namespace LeanMathProofs.Range1901_1950.N1917
def height (h : ℤ) (xs : List ℤ) : ℤ := h+xs.sum
def area : ℤ → List ℤ → ℤ
 | _, [] => 0
 | h, a::xs => h + area (h+a) xs
theorem shift (h t : ℤ) (xs : List ℤ) : area (h+t) xs = area h xs + t*xs.length := by
 induction xs generalizing h with
 | nil => simp [area]
 | cons a xs ih =>
   simp only [area, List.length_cons, Nat.cast_add, Nat.cast_one]
   rw [show h+t+a=h+a+t by ring, ih]; ring
theorem append_area (h : ℤ) (xs ys : List ℤ) : area h (xs++ys) = area h xs + area (height h xs) ys := by
 induction xs generalizing h with
 | nil => simp [area,height]
 | cons a xs ih =>
   simp only [List.cons_append, area, ih, height, List.sum_cons]
   rw [show h+a+xs.sum=h+(a+xs.sum) by ring]; ring
theorem first_return (p q : List ℤ) (hp : p.sum=0) :
    area 0 (1::(p++(-1)::q)) = area 0 p + p.length + 1 + area 0 q := by
 simp only [area, zero_add]
 rw [append_area]
 have hs := shift 0 1 p
 norm_num at hs
 rw [hs]
 simp [height,hp,area]; ring
theorem sample : area 0 [1,1,-1,-1]=4 ∧ area 0 [1,0,-1,0]=2 ∧ area 0 [1,-1,1,-1]=2 ∧ area 0 [1,0,0,-1]=3 := by decide
#print axioms LeanMathProofs.Range1901_1950.N1917.shift
#print axioms LeanMathProofs.Range1901_1950.N1917.append_area
#print axioms LeanMathProofs.Range1901_1950.N1917.first_return
#print axioms LeanMathProofs.Range1901_1950.N1917.sample
end LeanMathProofs.Range1901_1950.N1917
