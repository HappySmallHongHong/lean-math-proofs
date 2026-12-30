import Mathlib
namespace LeanMathProofs.Range1701_1750.N1738
/- Haje, Ahmed, Izanloo, Saikia, JCMCC131 (2026), Theorem2.2: exact small ladder signed Roman domination via enumeration of all ternary vertex assignments. -/
def verts (n : ℕ) := List.range (2*n)
def adj (n i j : ℕ) : Bool :=
  (i/n==j/n && (i+1==j || j+1==i)) || (i%n==j%n && i/n != j/n)
def lab (s i : ℕ) : ℤ :=
  match (s/3^i)%3 with | 0 => -1 | 1 => 1 | _ => 2
def valid (n s : ℕ) : Bool :=
  (verts n).all (fun i =>
    decide (1 ≤ lab s i + (((verts n).filter (adj n i)).map (lab s)).sum) &&
    (lab s i != -1 || (verts n).any (fun j => adj n i j && lab s j==2)))
def weight (n s : ℕ) := ((verts n).map (lab s)).sum

def check (n b:ℕ) : Bool :=
  (List.range 9).all (fun i => !valid n (9*b+i) || decide (3≤weight n (9*b+i)))
theorem check2 (b:ℕ) (hb:b<9) : check 2 b=true := by
  interval_cases b <;> decide
theorem check3 (b:ℕ) (hb:b<81) : check 3 b=true := by
  interval_cases b <;> decide
theorem lower2 (s:ℕ) (hs:s<81) (hv:valid 2 s=true) : 3≤weight 2 s := by
  have h := List.all_eq_true.mp (check2 (s/9) (by omega)) (s%9) (List.mem_range.mpr (by omega))
  change (!valid 2 (9*(s/9)+s%9) || decide (3≤weight 2 (9*(s/9)+s%9)))=true at h
  have he : 9*(s/9)+s%9=s := by omega
  rw [he,hv] at h
  simpa using h
theorem lower3 (s:ℕ) (hs:s<729) (hv:valid 3 s=true) : 3≤weight 3 s := by
  have h := List.all_eq_true.mp (check3 (s/9) (by omega)) (s%9) (List.mem_range.mpr (by omega))
  change (!valid 3 (9*(s/9)+s%9) || decide (3≤weight 3 (9*(s/9)+s%9)))=true at h
  have he : 9*(s/9)+s%9=s := by omega
  rw [he,hv] at h
  simpa using h
theorem attain2 : valid 2 16=true ∧ weight 2 16=3 := by decide
theorem attain3 : valid 3 175=true ∧ weight 3 175=3 := by decide
#print axioms check2
#print axioms check3
#print axioms lower2
#print axioms lower3
#print axioms attain2
#print axioms attain3
end LeanMathProofs.Range1701_1750.N1738
