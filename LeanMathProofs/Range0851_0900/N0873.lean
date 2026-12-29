import Mathlib.Tactic
/-! COMC 2016 B1 p.4. https://cms.math.ca/wp-content/uploads/2024/06/comc2016-official-solutions-en.pdf#page=4
Factorization into three linear factors with positive integer roots (multiplicity allowed). -/
namespace LeanMathProofs.Range0851_0900.N0873
def HasRoots (P : ℝ) : Prop :=
  ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ ∀ x : ℝ,
    x^3-10*x^2+P*x-30=(x-a)*(x-b)*(x-c)
theorem classification (P : ℝ) : HasRoots P ↔ P=31 := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    have hp : (a:ℝ)*b*c=30 := by nlinarith only [h0]
    have hs : (a:ℝ)+b+c=10 := by nlinarith only [h0,h1,hm1]
    have he : P=(a:ℝ)*b+b*c+c*a := by nlinarith only [h0,h1,hm1]
    have hsn : a+b+c=10 := by exact_mod_cast hs
    have hpn : a*b*c=30 := by exact_mod_cast hp
    have hab : a≤8 := by omega
    have hbb : b≤8 := by omega
    have hcb : c≤8 := by omega
    have hc' : c=10-a-b := by omega
    subst c
    clear h h0 h1 hm1 hp hs
    interval_cases a <;> interval_cases b <;> norm_num at * <;> exact he
  · rintro rfl
    exact ⟨2,3,5,by decide,by decide,by decide,fun x => by push_cast; ring⟩
#print axioms classification
end LeanMathProofs.Range0851_0900.N0873
