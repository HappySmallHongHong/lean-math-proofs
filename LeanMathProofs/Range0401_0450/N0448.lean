import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
namespace LeanMathProofs.Range0401_0450.N0448
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
-- Integer nearest to sqrt n, ties rounded upward.
def near (n : ℕ) : ℕ := (Nat.sqrt (4*n)+1)/2
def a (n : ℕ) : ℕ := n+near n
private theorem near_bounds (n : ℕ) (hn : 0<n) :
    0<near n ∧ near n^2+1≤n+near n ∧ n≤near n^2+near n := by
  let r:=near n
  let s:=Nat.sqrt (4*n)
  have hr : r=(s+1)/2 := rfl
  have hs : s^2≤4*n := by simpa [s,pow_two] using Nat.sqrt_le' (4*n)
  have hs2 : 4*n<(s+1)^2 := by simpa [s,pow_two] using Nat.lt_succ_sqrt' (4*n)
  have hs1 : 1≤s := by
    by_contra hh
    have he : s=0 := by omega
    rw [he] at hs2
    omega
  have hr1 : 0<r := by omega
  have hl : 2*r-1≤s := by omega
  have hu : s+1≤2*r+1 := by omega
  have hl2 : (2*r-1)^2≤s^2 := Nat.pow_le_pow_left hl 2
  have hu2 : (s+1)^2≤(2*r+1)^2 := Nat.pow_le_pow_left hu 2
  have hr2 : 2*r-1+1=2*r := by omega
  have he1 : (2*r-1)^2+4*r=4*r^2+1 := by
    have hh : ((2*r-1)+1)^2=(2*r)^2 := congrArg (fun x:ℕ => x^2) hr2
    nlinarith only [hh,hr2]
  have hrr : r≤r^2 := by nlinarith [Nat.mul_le_mul_left r (show 1≤r by omega)]
  change 0<r ∧ r^2+1≤n+r ∧ n≤r^2+r
  exact ⟨hr1,by omega,by nlinarith only [hs2,hu2]⟩
private theorem near_eq (n r : ℕ) (hr : 0<r) (hl : r^2+1≤n+r) (hu : n≤r^2+r) : near n=r := by
  have hrr : r≤r^2 := by nlinarith [Nat.mul_le_mul_left r (show 1≤r by omega)]
  have hn : 0<n := by omega
  obtain ⟨hs,hsl,hsu⟩:=near_bounds n hn
  have hs2 : near n≤(near n)^2 := by nlinarith [Nat.mul_le_mul_left (near n) (show 1≤near n by omega)]
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have hmul := Nat.mul_le_mul_left (r+near n) (show near n+1≤r by omega)
    nlinarith only [hmul,hl,hsu]
  · have hmul := Nat.mul_le_mul_left (r+near n) (show r+1≤near n by omega)
    nlinarith only [hmul,hu,hsl]
def rounded (n r : ℕ) : Prop := 0<r ∧ r^2+1≤n+r ∧ n≤r^2+r
def consecutive (k : ℕ) : Prop := ∃ r : ℕ, ∀ i≤2000, rounded (k+i) r
-- The source's consecutive-term condition is exactly the same rounded value throughout.
theorem correspondence (k : ℕ) (hk : 0<k) :
    (∀ i≤2000, a (k+i)=a k+i) ↔ consecutive k := by
  constructor
  · intro h
    refine ⟨near k,?_⟩
    intro i hi
    have he := h i hi
    unfold a at he
    have he' : near (k+i)=near k := by omega
    rw [←he']
    exact near_bounds _ (by omega)
  · rintro ⟨r,h⟩ i hi
    obtain ⟨hr,h1,h2⟩:=h i hi
    obtain ⟨hr',h3,h4⟩:=h 0 (by norm_num)
    simp only [Nat.add_zero] at h3 h4
    have hnear := near_eq (k+i) r hr h1 h2
    have hnear0 := near_eq k r hr' h3 h4
    unfold a
    rw [hnear,hnear0]
    omega
theorem solution :
    consecutive 1001001 ∧
    ∀ k : ℕ, 0<k → consecutive k → 1001001≤k := by
  constructor
  · refine ⟨1001,?_⟩
    intro i hi
    unfold rounded
    norm_num
    omega
  · rintro k hk ⟨r,h⟩
    obtain ⟨hr,hl,hu⟩:=h 0 (by norm_num)
    obtain ⟨_,hl',hu'⟩:=h 2000 (by norm_num)
    simp only [Nat.add_zero] at hl hu
    have hr1001 : 1001≤r := by omega
    have hmul := Nat.mul_le_mul_left (r+1000) hr1001
    nlinarith only [hl,hmul]
#print axioms correspondence
#print axioms solution
end LeanMathProofs.Range0401_0450.N0448
