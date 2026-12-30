import Mathlib
/-! Chartrand–Salehi–Zhang DML17 37–44 Theorem2.1. Friendship graph exact local proper total domination counts, witness for arbitrary number of triangles and converse in local membership variables; not graph isomorphism uniqueness assertion. -/
namespace LeanMathProofs.Range1851_1900.N1855
def proper (k : ℕ) (center : Bool) (a b : Fin k → Bool) : Prop :=
  (∀ i, (if center then (1:ℕ) else 0)+(if b i then 1 else 0)>0 ∧
         (if center then (1:ℕ) else 0)+(if a i then 1 else 0)>0) ∧
  (∀ i, (if center then (1:ℕ) else 0)+(if b i then 1 else 0) ≠ (if center then (1:ℕ) else 0)+(if a i then 1 else 0)) ∧
  (∑ i : Fin k, ((if a i then 1 else 0)+(if b i then 1 else 0))) >0 ∧
  (∀ i, (∑ j : Fin k, ((if a j then 1 else 0)+(if b j then 1 else 0))) ≠ (if center then (1:ℕ) else 0)+(if a i then 1 else 0) ∧
         (∑ j : Fin k, ((if a j then 1 else 0)+(if b j then 1 else 0))) ≠ (if center then (1:ℕ) else 0)+(if b i then 1 else 0))
theorem one_leaf (k : ℕ) (c : Bool) (a b : Fin k → Bool) (h : proper k c a b) :
    ∀ i, a i≠b i := by
  intro i hi
  exact h.2.1 i (by simp [hi])
theorem center_true (k : ℕ) (hk : 0<k) (c : Bool) (a b : Fin k → Bool)
    (h : proper k c a b) : c=true := by
  by_contra hc
  have hc' : c=false := by cases c <;> simp_all
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨h1,h2⟩:=h.1 i
  have hne := one_leaf k c a b h i
  cases ha:a i <;> cases hb:b i <;> simp_all
theorem selected_count (k : ℕ) (c : Bool) (a b : Fin k → Bool) (h : proper k c a b) :
    (∑ i : Fin k, ((if a i then (1:ℕ) else 0)+(if b i then 1 else 0)))=k := by
  have hz (i : Fin k) : ((if a i then (1:ℕ) else 0)+(if b i then 1 else 0))=1 := by
    have hne := one_leaf k c a b h i
    cases ha:a i <;> cases hb:b i <;> simp_all
  simp [hz]
theorem cardinality (k : ℕ) (hk : 0<k) (c : Bool) (a b : Fin k → Bool) (h : proper k c a b) :
    (if c then (1:ℕ) else 0)+(∑ i : Fin k, ((if a i then (1:ℕ) else 0)+(if b i then 1 else 0)))=k+1 := by
  rw [center_true k hk c a b h,selected_count k c a b h]
  simp [Nat.add_comm]
theorem witness (k : ℕ) (hk : 3≤k) :
    proper k true (fun _ => true) (fun _ => false) := by
  simp [proper]
  constructor
  · omega
  · intro i
    constructor <;> omega
#print axioms LeanMathProofs.Range1851_1900.N1855.one_leaf
#print axioms LeanMathProofs.Range1851_1900.N1855.center_true
#print axioms LeanMathProofs.Range1851_1900.N1855.selected_count
#print axioms LeanMathProofs.Range1851_1900.N1855.cardinality
#print axioms LeanMathProofs.Range1851_1900.N1855.witness
end LeanMathProofs.Range1851_1900.N1855
