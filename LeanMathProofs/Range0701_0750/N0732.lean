import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0732
/-- A pointed binary structure with right absorption and left exchange. -/
structure PSRU (α : Type*) where
  one : α
  op : α → α → α
  absorb : ∀ x, op x one = one
  exchange : ∀ x y z, op x (op y z) = op y (op x z)

variable {α : Type*} (A : PSRU α)
def iterate (x : α) : ℕ → α → α
  | 0, z => z
  | n+1,z => A.op x (iterate x n z)
def upper (x y : α) (n : ℕ) : Set α := {z | iterate A x n (A.op y z)=A.one}
def Filter (F : Set α) : Prop := A.one∈F ∧ ∀ x y, x∈F → A.op x y∈F → y∈F
theorem iterate_one (x : α) (n : ℕ) : iterate A x n A.one=A.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate,ih,A.absorb]
theorem upper_swap (x y : α) : upper A x y 1=upper A y x 1 := by
  ext z; simp [upper,iterate,A.exchange x y z]
theorem upper_filter (F : Set α) (hF : Filter A F) (x y : α)
    (hx : x∈F) (hy : y∈F) (n : ℕ) : upper A x y n ⊆ F := by
  intro z hz
  have h : iterate A x n (A.op y z)∈F := by
    change iterate A x n (A.op y z)=A.one at hz
    rw [hz]; exact hF.1
  have aux : ∀ m, iterate A x m (A.op y z)∈F → A.op y z∈F := by
    intro m; induction m with
    | zero => exact id
    | succ m ih =>
      intro hm
      exact ih (hF.2 x _ hx hm)
  exact hF.2 y z hy (aux n h)
def related (x y : α) : Prop := A.op x y=A.one
theorem monotone_left (hd : ∀ x y z, A.op x (A.op y z)=A.op (A.op x y) (A.op x z))
    {x y : α} (h : related A x y) (z : α) : related A (A.op z x) (A.op z y) := by
  unfold related at *
  rw [← hd,h,A.absorb]
theorem transitive_relation (hd : ∀ x y z, A.op x (A.op y z)=A.op (A.op x y) (A.op x z))
    (hl : ∀ x, A.op A.one x=x) {x y z : α}
    (hxy : related A x y) (hyz : related A y z) : related A x z := by
  have h := monotone_left A hd hyz x
  unfold related at *
  simpa [hxy,hl] using h
def boolModel : PSRU Bool where
  one := true
  op := fun _ y => y
  absorb := by intro x; rfl
  exchange := by intros; rfl
theorem bool_not_BE : boolModel.op false false ≠ boolModel.one := by decide
#print axioms iterate_one
#print axioms upper_swap
#print axioms upper_filter
#print axioms monotone_left
#print axioms transitive_relation
#print axioms boolModel
#print axioms bool_not_BE
end LeanMathProofs.Range0701_0750.N0732
