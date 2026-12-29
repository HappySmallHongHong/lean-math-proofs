import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0265
set_option maxHeartbeats 2000000
private theorem finite_check :
    ∀ x : Fin 46, ∀ y : Fin 47,
      ((x.val:ℤ)-27)*((x.val:ℤ)-18)=((y.val:ℤ)-26)*((y.val:ℤ)-20) →
      ((x.val:ℤ)-27)*((x.val:ℤ)-18)= -8 ∨
      ((x.val:ℤ)-27)*((x.val:ℤ)-18)=0 ∨
      ((x.val:ℤ)-27)*((x.val:ℤ)-18)=112 := by decide
theorem solution (T : ℤ) :
    (∃ x y : ℤ, x*(x+9)=T ∧ y*(y+6)=T) ↔ T= -8 ∨ T=0 ∨ T=112 := by
  constructor
  · rintro ⟨x,y,hx,hy⟩
    have hprod : (2*x+9-(2*y+6))*(2*x+9+(2*y+6))=45 := by nlinarith
    let u := 2*x+9-(2*y+6)
    let v := 2*x+9+(2*y+6)
    have huv : u*v=45 := hprod
    have hnz : u≠0 ∧ v≠0 := by
      constructor <;> intro h <;> simp [h] at huv
    have hb : -45≤u ∧ u≤45 ∧ -45≤v ∧ v≤45 := by
      rcases lt_or_gt_of_ne hnz.1 with hu|hu <;>
        rcases lt_or_gt_of_ne hnz.2 with hv|hv
      · have h1 := mul_le_mul_of_nonneg_right (show 1≤ -v by omega) (show 0≤ -u by omega)
        have h2 := mul_le_mul_of_nonneg_right (show 1≤ -u by omega) (show 0≤ -v by omega)
        have h1' : -u≤45 := by nlinarith only [h1,huv]
        have h2' : -v≤45 := by nlinarith only [h2,huv]
        omega
      · have h1 := mul_nonpos_of_nonpos_of_nonneg (show u≤0 by omega) (show 0≤v by omega)
        omega
      · have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0≤u by omega) (show v≤0 by omega)
        omega
      · have h1 := mul_le_mul_of_nonneg_right (show 1≤v by omega) (show 0≤u by omega)
        have h2 := mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤v by omega)
        have h1' : u≤45 := by nlinarith only [h1,huv]
        have h2' : v≤45 := by nlinarith only [h2,huv]
        omega
    have hxu : u+v=4*x+18 := by dsimp [u,v]; ring
    have hyv : v-u=4*y+12 := by dsimp [u,v]; ring
    have hxb : -27≤x ∧ x≤18 := by omega
    have hyb : -26≤y ∧ y≤20 := by omega
    let X : Fin 46 := ⟨(x+27).toNat,by omega⟩
    let Y : Fin 47 := ⟨(y+26).toNat,by omega⟩
    have hX : (X.val:ℤ)=x+27 := by dsimp [X]; omega
    have hY : (Y.val:ℤ)=y+26 := by dsimp [Y]; omega
    have hh := finite_check X Y
    rw [hX,hY] at hh
    ring_nf at hh
    have hxy : x*9+x^2=y*6+y^2 := by nlinarith only [hx,hy]
    rcases hh hxy with h|h|h
    · left; nlinarith only [hx,h]
    · right; left; nlinarith only [hx,h]
    · right; right; nlinarith only [hx,h]
  · rintro (rfl|rfl|rfl)
    · exact ⟨-1,-2,by decide,by decide⟩
    · exact ⟨0,0,by decide,by decide⟩
    · exact ⟨7,8,by decide,by decide⟩
#print axioms solution
end LeanMathProofs.Range0251_0300.N0265
