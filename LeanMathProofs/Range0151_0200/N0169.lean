import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Euclid 2015 Q8(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2015/2015EuclidContest.html
The isosceles triangle has equal sides a and base b<2a. Its half-angle
sine at the apex is b/(2a), as seen by its altitude. Both circle centers
lie on the internal angle bisector: their distances dR,dr from the apex
satisfy 2a*R=b*dR and 2a*r=b*dr (perpendicular distances to each equal side).
The smaller circle is between apex and incircle, so external tangency gives
dR-dr=R+r. The incircle touches the base at height H for dR+R=H;
H²+(b/2)²=a². These are the full metric constraints.
-/
namespace LeanMathProofs.Range0151_0200.N0169
theorem radius_ratio (a b R r dR dr H : ℝ)
    (_ha : 0<a) (_hb : 0<b) (hb2 : b<2*a)
    (_hR : 0<R) (hr : 0<r) (_hdR : 0<dR) (_hdr : 0<dr)
    (_hH : 0<H) (_hheight : H^2+(b/2)^2=a^2) (_hbase : dR+R=H)
    (hlarge : 2*a*R=b*dR) (hsmall : 2*a*r=b*dr)
    (htouch : dR-dr=R+r) :
    R/r=(2*a+b)/(2*a-b) := by
  have hc : (2*a-b)*R=(2*a+b)*r := by
    have ht : b*(dR-dr)=b*(R+r) := congrArg (fun t : ℝ => b*t) htouch
    linarith only [hlarge,hsmall,ht]
  have hd : 0<2*a-b := by linarith
  field_simp [ne_of_gt hr,ne_of_gt hd]
  linarith
#print axioms radius_ratio
end LeanMathProofs.Range0151_0200.N0169
