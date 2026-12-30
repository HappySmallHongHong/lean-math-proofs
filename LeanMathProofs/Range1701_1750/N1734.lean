import Mathlib
namespace LeanMathProofs.Range1701_1750.N1734
/- Eğecioğlu and Gao, JCMCC131 (2026), Theorem2.1: prefix-sum path/cycle composition bijection. Works in arbitrary additive groups. -/
variable {G : Type*} [AddGroup G]
def walk (h : G) : List G → List G
| [] => [h]
| g::gs => h :: walk (h+g) gs
def differences : List G → List G
| x::y::xs => (-x+y)::differences (y::xs)
| _ => []
def proper : List G → Prop
| x::y::xs => x≠y ∧ proper (y::xs)
| _ => True
theorem decode (h : G) (gs : List G) : differences (walk h gs)=gs := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => simp [walk,differences]
    | cons q qs =>
      change (-h+(h+g)) :: differences (walk (h+g) (q::qs)) = g::q::qs
      rw [ih]
      simp [add_assoc]
theorem encode (h : G) (xs : List G) : walk h (differences (h::xs))=h::xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons y xs ih =>
    simp [differences,walk,← add_assoc,ih]
theorem proper_iff (h : G) (gs : List G) : proper (walk h gs) ↔ ∀ g ∈ gs, g≠0 := by
  induction gs generalizing h with
  | nil => simp [walk,proper]
  | cons g gs ih =>
    cases gs with
    | nil => simp [walk,proper,eq_comm]
    | cons q qs =>
      change (h≠h+g ∧ proper (walk (h+g) (q::qs))) ↔ ∀ x∈g::q::qs, x≠0
      rw [ih]
      simp [eq_comm,forall_eq_or_imp]
      aesop
theorem endpoint (h : G) (gs : List G) : (walk h gs).getLast? = some (h+gs.sum) := by
  induction gs generalizing h with
  | nil => simp [walk]
  | cons g gs ih =>
    cases gs with
    | nil => simp [walk]
    | cons q qs =>
      change (walk (h+g) (q::qs)).getLast? = some (h+(g+((q::qs).sum)))
      rw [ih,add_assoc]
theorem zero_endpoint (h : G) (gs : List G) :
   (walk h gs).getLast?=some h ↔ gs.sum=0 := by
  rw [endpoint]
  simp
theorem nontrivial : walk (0:ZMod 5) [1,2,2]=[0,1,3,0] := by decide
#print axioms decode
#print axioms encode
#print axioms proper_iff
#print axioms endpoint
#print axioms zero_endpoint
#print axioms nontrivial
end LeanMathProofs.Range1701_1750.N1734
