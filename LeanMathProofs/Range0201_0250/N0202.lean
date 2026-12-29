import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Xu, Sun, Chen (2026), New Shafer-Fink type inequalities, Lemma 4.
https://doiserbia.nb.rs/img/doi/1452-8630/2026%20OnLine-First/1452-86302600010X.pdf#page=2
The text says negative on [0,1] and G(1)=0; use the consistent strict interval [0,1).
-/
namespace LeanMathProofs.Range0201_0250.N0202
def G (t : ℝ) : ℝ := 5*t^43-218*t^30+720*t^17-455*t^13-52
theorem solution (t : ℝ) (ht : 0≤t) (hT : t<1) : G t<0 := by
  have h41 : t^12≤1 := by exact pow_le_one₀ ht hT.le
  have h40 : t^11≤1 := by exact pow_le_one₀ ht hT.le
  have h39 : t^10≤1 := by exact pow_le_one₀ ht hT.le
  have h38 : t^9≤1 := by exact pow_le_one₀ ht hT.le
  have h37 : t^8≤1 := by exact pow_le_one₀ ht hT.le
  have h36 : t^7≤1 := by exact pow_le_one₀ ht hT.le
  have h35 : t^6≤1 := by exact pow_le_one₀ ht hT.le
  have h34 : t^5≤1 := by exact pow_le_one₀ ht hT.le
  have h33 : t^4≤1 := by exact pow_le_one₀ ht hT.le
  have h32 : t^3≤1 := by exact pow_le_one₀ ht hT.le
  have h31 : t^2≤1 := by exact pow_le_one₀ ht hT.le
  have h30 : t^1≤1 := by exact pow_le_one₀ ht hT.le
  have h29 : t^0≤1 := by exact pow_le_one₀ ht hT.le
  have hp : 5*t^12+10*t^11+15*t^10+20*t^9+25*t^8+30*t^7+35*t^6+40*t^5+45*t^4+50*t^3+55*t^2+60*t^1+65*t^0≤455 := by linarith only [h41,h40,h39,h38,h37,h36,h35,h34,h33,h32,h31,h30,h29]
  have hpow : t^29≤t^13 := by
    have hi : t^16≤1 := pow_le_one₀ ht hT.le
    have h := mul_le_mul_of_nonneg_left hi (show 0≤t^13 by positivity)
    calc
      t^29 = t^13*t^16 := by ring
      _ ≤ t^13*1 := h
      _ = t^13 := by ring
  have hpos : 0≤t^29 := by positivity
  have hm := mul_le_mul_of_nonneg_left hp hpos
  have hn : 0≤148*t^28+361*t^27+574*t^26+787*t^25+1000*t^24+1213*t^23+1426*t^22+1639*t^21+1852*t^20+2065*t^19+2278*t^18+2491*t^17+2704*t^16+2197*t^15+1690*t^14+676*t^12+624*t^11+572*t^10+520*t^9+468*t^8+416*t^7+364*t^6+312*t^5+260*t^4+208*t^3+156*t^2+104*t^1 := by positivity
  have hQ : t^29*(5*t^12+10*t^11+15*t^10+20*t^9+25*t^8+30*t^7+35*t^6+40*t^5+45*t^4+50*t^3+55*t^2+60*t^1+65*t^0)-1183*t^13-52-(148*t^28+361*t^27+574*t^26+787*t^25+1000*t^24+1213*t^23+1426*t^22+1639*t^21+1852*t^20+2065*t^19+2278*t^18+2491*t^17+2704*t^16+2197*t^15+1690*t^14+676*t^12+624*t^11+572*t^10+520*t^9+468*t^8+416*t^7+364*t^6+312*t^5+260*t^4+208*t^3+156*t^2+104*t^1)<0 := by
    have h13 : 0≤t^13 := by positivity
    linarith only [hm,hpow,hn,h13]
  have hR : G t=(t-1)^2*(t^29*(5*t^12+10*t^11+15*t^10+20*t^9+25*t^8+30*t^7+35*t^6+40*t^5+45*t^4+50*t^3+55*t^2+60*t^1+65*t^0)-1183*t^13-52-(148*t^28+361*t^27+574*t^26+787*t^25+1000*t^24+1213*t^23+1426*t^22+1639*t^21+1852*t^20+2065*t^19+2278*t^18+2491*t^17+2704*t^16+2197*t^15+1690*t^14+676*t^12+624*t^11+572*t^10+520*t^9+468*t^8+416*t^7+364*t^6+312*t^5+260*t^4+208*t^3+156*t^2+104*t^1)) := by
    unfold G
    ring
  rw [hR]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hT.ne)) hQ

theorem endpoint : G 1=0 := by norm_num [G]
#print axioms solution
#print axioms endpoint
end LeanMathProofs.Range0201_0250.N0202
