import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
/-! CMS COMC 2025 C3(a,b), official pp.17–19.
https://cms.math.ca/wp-content/uploads/2026/03/COMC2025-official-solutions-final.pdf#page=17
A shifty number N has positive prefix and suffix lengths b,a; both blocks have
their stated decimal lengths. Rotating nonempty prefix to end yields d*N, d>1.
The positive suffix-leading digit is forced by d*N>N. Parts a,b only. -/
namespace LeanMathProofs.Range0951_1000.N0996
def Shifty (N : ℕ) : Prop :=
  ∃ a b u v d : ℕ,
    0<a ∧ 0<b ∧ 10^(b-1)≤u ∧ u<10^b ∧
    10^(a-1)≤v ∧ v<10^a ∧ 1<d ∧
    N=u*10^a+v ∧ d*N=v*10^b+u

theorem bounds (N a b u v d : ℕ) (_ha : 0<a) (hb : 0<b)
    (hu : 10^(b-1)≤u) (hu' : u<10^b) (hv' : v<10^a)
    (hN : N=u*10^a+v) (hd : d*N=v*10^b+u) :
    0<N ∧ N<10^(a+b) ∧ d<10 := by
  have hpow : 10^(a+b) = 10^a*10^b := pow_add _ _ _
  have hpow2 : 10^(a+b) = 10*(10^(b-1)*10^a) := by
    have he : a+b=(b-1)+a+1 := by omega
    rw [he,pow_succ,pow_add]
    ring
  have hpos : 0<10^(b-1)*10^a := by positivity
  have hlow : 10^(b-1)*10^a≤N := by
    have hh := Nat.mul_le_mul_right (10^a) hu
    omega
  have hupper : N<10^(a+b) := by
    rw [hpow]
    have hh := Nat.mul_le_mul_right (10^a) (show u+1≤10^b by omega)
    nlinarith
  have hdu : d*N<10^(a+b) := by
    rw [hd,hpow]
    have hh := Nat.mul_le_mul_right (10^b) (show v+1≤10^a by omega)
    nlinarith
  refine ⟨by omega,hupper,?_⟩
  by_contra! hh
  have hh2 := Nat.mul_le_mul_right N hh
  omega

theorem part_a (N : ℕ) (h : Shifty N) : 3∣N := by
  rcases h with ⟨a,b,u,v,d,ha,hb,hu,hu',hv,hv',hd,hN,hDN⟩
  have bd := bounds N a b u v d ha hb hu hu' hv' hN hDN
  have hcastN : (N:ZMod 9)=(u:ZMod 9)+(v:ZMod 9) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 9)) hN
    push_cast at h
    rw [show (10:ZMod 9)=1 by decide,one_pow,mul_one] at h
    exact h
  have hcastD : (d:ZMod 9)*(N:ZMod 9)=(v:ZMod 9)+(u:ZMod 9) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 9)) hDN
    push_cast at h
    rw [show (10:ZMod 9)=1 by decide,one_pow,mul_one] at h
    exact h
  have hsub : ((d-1:ℕ):ZMod 9)*(N:ZMod 9)=0 := by
    push_cast [show 1≤d by omega]
    linear_combination hcastD-hcastN
  have hmod : 9 ∣ (d-1)*N := by
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact hsub
  have hdl : d<10 := bd.2.2
  interval_cases d <;> norm_num at hmod <;> omega

theorem extend (N : ℕ) (h : Shifty N) :
    ∃ M, Shifty M ∧ N∣M ∧ N<M := by
  rcases h with ⟨a,b,u,v,d,ha,hb,hu,hu',hv,hv',hd,hN,hDN⟩
  have bd := bounds N a b u v d ha hb hu hu' hv' hN hDN
  let q := 10^(a+b)
  let M := N*q+N
  have hq : 0<q := by dsimp [q]; positivity
  refine ⟨M,?_,⟨q+1,by dsimp [M]; ring⟩,?_⟩
  · refine ⟨a+(a+b),b,u,v*q+N,d,by omega,hb,hu,hu',?_,?_,hd,?_,?_⟩
    · have he : a+(a+b)-1 = (a-1)+(a+b) := by omega
      rw [he,pow_add]
      exact le_trans (Nat.mul_le_mul_right q hv) (by omega)
    · rw [pow_add]
      change v*q+N < 10^a*q
      have hh := Nat.mul_le_mul_right q (show v+1≤10^a by omega)
      have hh' : N<q := bd.2.1
      nlinarith
    · rw [pow_add]
      change N*q+N=u*(10^a*q)+(v*q+N)
      calc
        N*q+N=(u*10^a+v)*q+N := by rw [←hN]
        _=_ := by ring
    · change d*(N*q+N)=(v*q+N)*10^b+u
      have h1 : N*10^b = u*q+v*10^b := by
        rw [hN]
        dsimp [q]
        rw [pow_add]
        ring
      have h2 : d*N*q=(v*10^b+u)*q := congrArg (fun x=>x*q) hDN
      nlinarith
  · change N<N*q+N
    have hpos : 0<N*q := Nat.mul_pos bd.1 hq
    omega

theorem part_b (N : ℕ) (h : Shifty N) :
    ∀ bound : ℕ, ∃ M, Shifty M ∧ N∣M ∧ bound<M := by
  intro bound
  induction bound with
  | zero =>
    obtain ⟨M,hM,hd,hl⟩ := extend N h
    exact ⟨M,hM,hd,by omega⟩
  | succ k ih =>
    obtain ⟨M,hM,hd,hl⟩ := ih
    obtain ⟨L,hL,hd',hl'⟩ := extend M hM
    exact ⟨L,hL,dvd_trans hd hd',by omega⟩
#print axioms part_a
#print axioms part_b
end LeanMathProofs.Range0951_1000.N0996
