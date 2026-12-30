import Mathlib

/- TunstallBinaryExpansion — Klein/Shapira 2011 On Improving Tunstall Codes §3 classical max-probability leaf expansion
Bernoulli prefix-word product probabilities; one-leaf expansion preserves mass and increases expected length, next maximum-probability comparison, four-leaf example with expected length.
https://u.cs.biu.ac.il/~tomi/Postscripts/tunstal-final.pdf -/
namespace LeanMathProofs.Range1951_2000.N1952
def prob (p : ℚ) : List Bool → ℚ
  | [] => 1
  | b::bs => (if b then 1-p else p)*prob p bs
theorem extension (p : ℚ) (w : List Bool) (b : Bool) :
    prob p (w++[b])=prob p w*(if b then 1-p else p) := by
  induction w with
  | nil => simp [prob]
  | cons x xs ih => simp only [List.cons_append,prob,ih]; ring
theorem leaf_gain (p : ℚ) (w : List Bool) :
    prob p (w++[false])+prob p (w++[true])=prob p w ∧
    (prob p (w++[false])+prob p (w++[true]))*((w.length:ℚ)+1)-prob p w*(w.length:ℚ)=prob p w := by
  rw [extension,extension]
  simp only [Bool.false_eq_true,if_false,if_true]
  constructor <;> ring
theorem choose_second (p : ℚ) (hp : 1/2 < p) :
    p*(1-p) < p^2 ∧ (p^2 ≥ 1-p ↔ 1-p ≤ p^2) := by
  constructor
  · nlinarith [mul_pos (show 0 < p by linarith) (show 0 < 2*p-1 by linarith)]
  · rfl
theorem actual_four_leaves :
    prob (3/4) [false,false,false]+prob (3/4) [false,false,true]+prob (3/4) [false,true]+prob (3/4) [true]=1 ∧
    3*prob (3/4) [false,false,false]+3*prob (3/4) [false,false,true]+2*prob (3/4) [false,true]+prob (3/4) [true]=37/16 ∧
    (2:ℚ)<37/16 := by norm_num [prob]
def dict : List (List Bool) := [[false,false,false],[false,false,true],[false,true],[true]]
theorem prefix_free : ∀ x ∈ dict, ∀ y ∈ dict, x.isPrefixOf y=true → x=y := by
  intro x hx y hy
  simp only [dict,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> decide
#print axioms prefix_free
#print axioms extension
#print axioms leaf_gain
#print axioms choose_second
#print axioms actual_four_leaves
end LeanMathProofs.Range1951_2000.N1952
