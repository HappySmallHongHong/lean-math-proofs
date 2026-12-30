import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1957
/-! HMMT November 2025 Guts Q32. Least positive self-power ending in decimal 123.
    Exact residue derivation modulo 8,40,200,1000; no bounded search assumption.
    The official solution's last congruence printed mod25 there should be mod125. -/
theorem power_period {M:ℕ} (x:ZMod M) (d n:ℕ) (h:x^d=1) : x^n=x^(n%d) := by
 conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, h, one_pow, mul_one]
theorem transfer (n:ℕ) (h:n^n%1000=123) (M:ℕ) (hM:M∣1000) : (n:ZMod M)^n=(123:ℕ) := by
 rw [←Nat.cast_pow]
 apply (ZMod.natCast_eq_natCast_iff' _ _ _).2
 rw [← Nat.mod_mod_of_dvd (n^n) hM,h]
theorem nonzero_residue (n:ℕ) (hn:0<n) (p:ℕ) (h:(n:ZMod p)^n=(123:ℕ)) (h123:(123:ZMod p)≠0) : n%p≠0 := by
 intro h0
 have hz:(n:ZMod p)=0 := by rw [←ZMod.natCast_mod n p,h0,Nat.cast_zero]
 rw [hz,zero_pow (Nat.ne_of_gt hn)] at h
 exact h123 h.symm
theorem odd_square : ∀ a:Fin 8,a.val%2=1→ (a.val:ZMod 8)^2=1 := by decide
theorem residue8 (n:ℕ) (hn:0<n) (h:n^n%1000=123) : n%8=3 := by
 have h2:=transfer n h 2 (by decide)
 have hodd:=nonzero_residue n hn 2 h2 (by decide)
 have hnodd:n%2=1 := by omega
 let a:Fin 8:=⟨n%8,Nat.mod_lt _ (by decide)⟩
 have ha:a.val%2=1 := by dsimp[a];omega
 have hsq:=odd_square a ha
 change ((n%8:ℕ):ZMod 8)^2=1 at hsq
 rw [ZMod.natCast_mod] at hsq
 have hp:=power_period (n:ZMod 8) 2 n hsq
 rw [hnodd,pow_one] at hp
 have hh: (n:ZMod 8)=3 := by rw [←hp];exact transfer n h 8 (by decide)
 exact (ZMod.natCast_eq_natCast_iff' n 3 8).mp hh
theorem euler_period (n M d:ℕ) (hc:Nat.Coprime n M) (hφ:M.totient=d) : (n:ZMod M)^d=1 := by
 have he:=Nat.ModEq.pow_totient hc
 rw [hφ] at he
 rw [←Nat.cast_pow]
 simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 he
theorem coprime5 (n:ℕ) (hn:0<n) (h:n^n%1000=123) : Nat.Coprime n 5 := by
 have hh:=nonzero_residue n hn 5 (transfer n h 5 (by decide)) (by decide)
 apply Nat.Coprime.symm
 exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 (fun hd=>hh (Nat.dvd_iff_mod_eq_zero.mp hd))
theorem residue40 (n:ℕ) (hn:0<n) (h:n^n%1000=123) : n%40=27 := by
 have h8:=residue8 n hn h
 have h4:n%4=3 := by omega
 have hpow:=power_period (n:ZMod 5) 4 n (euler_period n 5 4 (coprime5 n hn h) (by decide))
 rw [h4] at hpow
 have hh:(n:ZMod 5)^3=3 := by rw [←hpow];exact transfer n h 5 (by decide)
 have hc : ∀ a:Fin 5,(a.val:ZMod 5)^3=3→a.val=2 := by decide
 let a:Fin 5:=⟨n%5,Nat.mod_lt _ (by decide)⟩
 have ha:(a.val:ZMod 5)^3=3 := by change ((n%5:ℕ):ZMod 5)^3=3;rw [ZMod.natCast_mod];exact hh
 have h5:n%5=2 := hc a ha
 omega
theorem residue200 (n:ℕ) (hn:0<n) (h:n^n%1000=123) : n%200=67 := by
 have h40:=residue40 n hn h
 have h20:n%20=7 := by omega
 have hc:Nat.Coprime n 25 := by
  change Nat.Coprime n (5^2)
  exact (coprime5 n hn h).pow_right 2
 have he:=euler_period n 25 20 hc (by decide)
 have hp:=power_period (n:ZMod 25) 20 n he
 rw [h20] at hp
 have hh:(n:ZMod 25)^7=23 := by
  rw [←hp]
  have ht:=transfer n h 25 (by decide)
  simpa using ht
 have hcube:=congrArg (fun x:ZMod 25=>x^3) hh
 change ((n:ZMod 25)^7)^3=(23:ZMod 25)^3 at hcube
 rw [←pow_mul] at hcube
 have h21:(n:ZMod 25)^21=(n:ZMod 25) := by simpa using power_period (n:ZMod 25) 20 21 he
 change (n:ZMod 25)^21=(23:ZMod 25)^3 at hcube
 rw [h21] at hcube
 have hv:(23:ZMod 25)^3=17 := by decide
 rw [hv] at hcube
 have h25:n%25=17 := (ZMod.natCast_eq_natCast_iff' n 17 25).mp hcube
 omega
theorem residue1000 (n:ℕ) (hn:0<n) (h:n^n%1000=123) : n%1000=867 := by
 have h200:=residue200 n hn h
 have h100:n%100=67 := by omega
 have hc:Nat.Coprime n 125 := by
  change Nat.Coprime n (5^3)
  exact (coprime5 n hn h).pow_right 3
 have he:=euler_period n 125 100 hc (by decide)
 have hp:=power_period (n:ZMod 125) 100 n he
 rw [h100] at hp
 have hh:(n:ZMod 125)^67=123 := by rw [←hp];exact transfer n h 125 (by decide)
 have hcube:=congrArg (fun x:ZMod 125=>x^3) hh
 change ((n:ZMod 125)^67)^3=(123:ZMod 125)^3 at hcube
 rw [←pow_mul] at hcube
 have h201:(n:ZMod 125)^201=(n:ZMod 125) := by simpa using power_period (n:ZMod 125) 100 201 he
 change (n:ZMod 125)^201=(123:ZMod 125)^3 at hcube
 rw [h201] at hcube
 have hv:(123:ZMod 125)^3=117 := by decide
 rw [hv] at hcube
 have h125:n%125=117 := (ZMod.natCast_eq_natCast_iff' n 117 125).mp hcube
 omega
theorem lower (n:ℕ) (hn:0<n) (h:n^n%1000=123) : 867≤n := by
 have hh:=residue1000 n hn h
 exact hh ▸ Nat.mod_le n 1000
theorem witness : (867:ℕ)^867%1000=123 := by
 have hx:(867:ZMod 1000)^100=1 := by decide
 have hh:=power_period (867:ZMod 1000) 100 867 hx
 change (867:ZMod 1000)^867=(867:ZMod 1000)^67 at hh
 have hc:(867:ZMod 1000)^67=123 := by decide
 rw [hc] at hh
 exact (ZMod.natCast_eq_natCast_iff' (867^867) 123 1000).mp (by simpa only [Nat.cast_pow] using hh)
theorem least : IsLeast {n:ℕ | 0<n ∧ n^n%1000=123} 867 := ⟨⟨by decide,witness⟩,fun n hn=>lower n hn.1 hn.2⟩
#print axioms power_period
#print axioms transfer
#print axioms nonzero_residue
#print axioms odd_square
#print axioms residue8
#print axioms euler_period
#print axioms coprime5
#print axioms residue40
#print axioms residue200
#print axioms residue1000
#print axioms lower
#print axioms witness
#print axioms least
end LeanMathProofs.Range1951_2000.N1957
