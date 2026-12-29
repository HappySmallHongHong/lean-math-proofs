import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1231
/-! CMS COMC 1997 B2. GP terms ar through ar^10. Oppositely indexed
terms multiply to c=a²r^11; hence c times sum of reciprocals is the sum.
The product of the ten terms equals c^5. -/
theorem product (a r : ℝ) (ha : a≠0) (hr : r≠0)
    (hs : a*r+a*r^2+a*r^3+a*r^4+a*r^5+a*r^6+a*r^7+a*r^8+a*r^9+a*r^10=18)
    (hi : 1/(a*r)+1/(a*r^2)+1/(a*r^3)+1/(a*r^4)+1/(a*r^5)+
     1/(a*r^6)+1/(a*r^7)+1/(a*r^8)+1/(a*r^9)+1/(a*r^10)=6) :
    (a*r)*(a*r^2)*(a*r^3)*(a*r^4)*(a*r^5)*(a*r^6)*(a*r^7)*(a*r^8)*(a*r^9)*(a*r^10)=243 := by
  have he : a^2*r^11*(1/(a*r)+1/(a*r^2)+1/(a*r^3)+1/(a*r^4)+1/(a*r^5)+
      1/(a*r^6)+1/(a*r^7)+1/(a*r^8)+1/(a*r^9)+1/(a*r^10)) =
      a*r+a*r^2+a*r^3+a*r^4+a*r^5+a*r^6+a*r^7+a*r^8+a*r^9+a*r^10 := by
    field_simp
    ring
  rw [hs,hi] at he
  have hc : a^2*r^11=3 := by linarith
  calc
    _ = (a^2*r^11)^5 := by ring
    _ = _ := by rw [hc]; norm_num
#print axioms product
end LeanMathProofs.Range1201_1250.N1231
