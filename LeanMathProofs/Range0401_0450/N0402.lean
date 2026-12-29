import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
/-!
# CIMC 2018 B3(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018CIMC.html
Trapezoid bases WX=w, ZY=z, interior parallel section MN=m are positive
integers. Base ratio 3:4 is 4w=3z. The common segment ratio k=MZ/WM=NY/XN
is a positive integer; linear interpolation across the trapezoid gives
(k+1)m=kw+z. Total lengths w+m+z=2541. The iff below yields all m.
-/
namespace LeanMathProofs.Range0401_0450.N0402
def Config (w m z k : ℕ) : Prop :=
  0<w ∧ 0<m ∧ 0<z ∧ 0<k ∧ w<m ∧ m<z ∧
  4*w=3*z ∧ (k+1)*m=k*w+z ∧ w+m+z=2541
theorem middle_length_iff (m : ℕ) :
    (∃ w z k, Config w m z k) ↔
      m=847 ∨ m=777 ∨ m=770 ∨ m=763 := by
  constructor
  · rintro ⟨w,z,k,hw,hm,hz,hk,hwm,hmz,hbase,hinterp,hsum⟩
    let s := w/3
    have hw' : w=3*s := by dsimp [s]; omega
    have hz' : z=4*s := by omega
    have hm' : m=2541-7*s := by omega
    have hs1 : 232≤s := by omega
    have hs2 : s≤254 := by omega
    have hmul : k*(m-w)=z-m := by
      rw [Nat.mul_sub]
      rw [Nat.add_mul,one_mul] at hinterp
      omega
    have hdvd : (m-w) ∣ (z-m) := ⟨k,by rw [mul_comm]; exact hmul.symm⟩
    have hmod : (z-m)%(m-w)=0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hw',hz',hm'] at hmod
    interval_cases s <;> norm_num at hmod <;> omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨726,968,1,by unfold Config; decide⟩
    · exact ⟨756,1008,11,by unfold Config; decide⟩
    · exact ⟨759,1012,22,by unfold Config; decide⟩
    · exact ⟨762,1016,253,by unfold Config; decide⟩
#print axioms middle_length_iff
end LeanMathProofs.Range0401_0450.N0402
