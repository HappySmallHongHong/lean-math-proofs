import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1960
open BigOperators

/-! HMMT November 2026 Guts Q16. Divisor-count closure: forced divisibility chain and exact witness. -/
def tau (n:ℕ):ℕ := n.divisors.card
def closed (n:ℕ):Prop := ∀ k:ℕ,k∣n→tau k∣n
theorem taus : tau 2026=4 ∧ tau 4=3 ∧ tau 6078=8 ∧ tau 24312=16 ∧ tau 16=5 ∧ tau 121560=32 := by
 unfold tau
 constructor
 · decide
 constructor
 · decide
 constructor
 · norm_num [show (6078:ℕ)=2*3*1013 by decide, Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (2*3) 1013),Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 2 3)]
   decide
 constructor
 · rw [show (24312:ℕ)=8*(3*1013) by decide,Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 8 (3*1013)),Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 3 1013)]
   decide
 constructor
 · decide
 · rw [show (121560:ℕ)=8*(3*(5*1013)) by decide,Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 8 (3*(5*1013))),Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 3 (5*1013)),Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 5 1013)]
   decide
theorem forced (n:ℕ) (h:2026∣n) (hc:closed n) : 486240∣n := by
 obtain ⟨h1,h2,h3,h4,h5,h6⟩:=taus
 have d4:=hc _ h;rw [h1] at d4
 have d3:=hc _ d4;rw [h2] at d3
 have d6078:6078∣n := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2026 3) h d3
 have d8:=hc _ d6078;rw [h3] at d8
 have d3039:3039∣n := dvd_trans (by decide : 3039∣6078) d6078
 have d24312:24312∣n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 8 3039) d8 d3039
 have d16:=hc _ d24312;rw [h4] at d16
 have d5:=hc _ d16;rw [h5] at d5
 have d121560:121560∣n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 24312 5) d24312 d5
 have d32:=hc _ d121560;rw [h6] at d32
 have d15195:15195∣n := dvd_trans (by decide : 15195∣121560) d121560
 exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 32 15195) d32 d15195
theorem exponent_certificate : ∀ a:Fin 6,∀ b c d:Fin 2, (a.val+1)*(b.val+1)*(c.val+1)*(d.val+1)∣486240 := by decide
theorem quotient : 486240/2026=240 := by decide


theorem prime_divisor_choices (p k:ℕ) (hp:p.Prime) (h:k∣p) : k=1∨k=p := (Nat.dvd_prime hp).mp h
theorem closure_witness : closed 486240 := by
 intro k hk
 have h0:486240=32*(3*(5*1013)) := by decide
 rw [h0] at hk
 obtain ⟨q,w,hq,hw,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul hk
 obtain ⟨r,v,hr,hv,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul hw
 obtain ⟨s,t,hs,ht,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul hv
 have hqpow : q∣(2:ℕ)^5 := hq
 obtain ⟨a,ha,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hqpow
 have c1:Nat.Coprime (2^a) (r*(s*t)) := Nat.Coprime.of_dvd hqpow (mul_dvd_mul hr (mul_dvd_mul hs ht)) (by decide : Nat.Coprime 32 (3*(5*1013)))
 have c2:Nat.Coprime r (s*t) := Nat.Coprime.of_dvd hr (mul_dvd_mul hs ht) (by decide : Nat.Coprime 3 (5*1013))
 have c3:Nat.Coprime s t := Nat.Coprime.of_dvd hs ht (by decide : Nat.Coprime 5 1013)
 unfold tau
 rw [Nat.Coprime.card_divisors_mul c1,Nat.Coprime.card_divisors_mul c2,Nat.Coprime.card_divisors_mul c3,Nat.divisors_prime_pow (by decide : Nat.Prime 2)]
 simp only [Finset.card_map,Finset.card_range]
 rcases prime_divisor_choices 3 r (by decide) hr with rfl|rfl <;>
 rcases prime_divisor_choices 5 s (by decide) hs with rfl|rfl <;>
 rcases prime_divisor_choices 1013 t (by decide) ht with rfl|rfl <;>
 simp only [Nat.Prime.divisors (by decide : Nat.Prime 3),Nat.Prime.divisors (by decide : Nat.Prime 5),Nat.Prime.divisors (by decide : Nat.Prime 1013),Nat.divisors_one] <;> norm_num <;> interval_cases a <;> decide
theorem least (n:ℕ) (hn:0<n) (h:2026∣n) (hc:closed n) : 486240≤n := Nat.le_of_dvd hn (forced n h hc)
#print axioms taus
#print axioms forced
#print axioms exponent_certificate
#print axioms quotient
#print axioms prime_divisor_choices
#print axioms closure_witness
#print axioms least
end LeanMathProofs.Range1951_2000.N1960
