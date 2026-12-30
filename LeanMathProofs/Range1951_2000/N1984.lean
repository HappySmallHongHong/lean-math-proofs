import Mathlib
/-! Setthaka–Laochaisong–Thongjunthug, INTEGERS26 (2026) A144, Lemma1 and Remark1 pp2–3. Exact limited scope: Exact nonzero-branch local equations for multiplicative rational-valued f and three-additivity on the six source pair-pentagonal values 2,3,4,6,7,8; prove f(1)..f(9)=1..9 from f(1)=1 and f(2)≠0, and identity function witness. Rational specialization, no unrestricted complex theorem or zero branch. -/
namespace LeanMathProofs.Range1951_2000.N1984

def addTriples (f:ℕ→ℚ) := ∀ x y z:ℕ, x∈([2,3,4,6,7,8]:List ℕ) → y∈([2,3,4,6,7,8]:List ℕ) → z∈([2,3,4,6,7,8]:List ℕ) → f (x+y+z)=f x+f y+f z
def mult (f:ℕ→ℚ) := ∀ a b:ℕ, Nat.Coprime a b → f (a*b)=f a*f b
theorem nonzero_branch (f:ℕ→ℚ) (h1:f 1=1) (h:addTriples f) (m:mult f) (h2:f 2≠0) :
 f 1=1 ∧ f 2=2 ∧ f 3=3 ∧ f 4=4 ∧ f 5=5 ∧ f 6=6 ∧ f 7=7 ∧ f 8=8 ∧ f 9=9 := by
  have h6:=h 2 2 2 (by decide) (by decide) (by decide)
  have h6m:=m 2 3 (by decide)
  change f 6=f 2+f 2+f 2 at h6
  change f 6=f 2*f 3 at h6m
  have f3:f 3=3 := by
    have z:f 2*(f 3-3)=0:=by nlinarith [h6,h6m]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left h2)
  have h9:=h 3 3 3 (by decide) (by decide) (by decide)
  have h7:=h 2 2 3 (by decide) (by decide) (by decide)
  have h8:=h 2 3 3 (by decide) (by decide) (by decide)
  have h18:=h 3 7 8 (by decide) (by decide) (by decide)
  have h18m:=m 2 9 (by decide)
  change f 9=f 3+f 3+f 3 at h9
  change f 7=f 2+f 2+f 3 at h7
  change f 8=f 2+f 3+f 3 at h8
  change f 18=f 3+f 7+f 8 at h18
  change f 18=f 2*f 9 at h18m
  have f9:f 9=9:=by linarith
  rw [f9] at h18m
  have f2:f 2=2:=by linarith
  have h8b:=h 2 2 4 (by decide) (by decide) (by decide)
  change f 8=f 2+f 2+f 4 at h8b
  have h15:=h 2 6 7 (by decide) (by decide) (by decide)
  have h15m:=m 3 5 (by decide)
  change f 15=f 2+f 6+f 7 at h15
  change f 15=f 3*f 5 at h15m
  rw [f3] at h15m
  exact ⟨h1,f2,f3,by linarith,by linarith,by linarith,by linarith,by linarith,f9⟩
theorem identity_witness : addTriples (fun n=>(n:ℚ)) ∧ mult (fun n=>(n:ℚ)) := by
 constructor
 · intro x y z _ _ _;push_cast;ring
 · intro a b _;push_cast;ring

#print axioms LeanMathProofs.Range1951_2000.N1984.nonzero_branch
#print axioms LeanMathProofs.Range1951_2000.N1984.identity_witness
end LeanMathProofs.Range1951_2000.N1984
