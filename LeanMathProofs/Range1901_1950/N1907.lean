import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-nov-gutsQ19. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=4
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=11 -/
namespace LeanMathProofs.Range1901_1950.N1907
open BigOperators

def productMeasure (a b c:ℕ):ℕ :=
 let A:=a*b*c
 let B:=(720/a)*(108/b)*(250/c)
 let g:=Nat.gcd A B
 (A/g)*(B/g)
def t720:List ℕ := [1, 5, 9, 16, 45, 80, 144, 720]
theorem c720_0 : ∀ x:Fin 64,0<0+x.val→0+x.val∣720→Nat.Coprime (0+x.val) (720/(0+x.val))→0+x.val∈t720 := by decide
theorem c720_64 : ∀ x:Fin 64,0<64+x.val→64+x.val∣720→Nat.Coprime (64+x.val) (720/(64+x.val))→64+x.val∈t720 := by decide
theorem c720_128 : ∀ x:Fin 64,0<128+x.val→128+x.val∣720→Nat.Coprime (128+x.val) (720/(128+x.val))→128+x.val∈t720 := by decide
theorem c720_192 : ∀ x:Fin 64,0<192+x.val→192+x.val∣720→Nat.Coprime (192+x.val) (720/(192+x.val))→192+x.val∈t720 := by decide
theorem c720_256 : ∀ x:Fin 64,0<256+x.val→256+x.val∣720→Nat.Coprime (256+x.val) (720/(256+x.val))→256+x.val∈t720 := by decide
theorem c720_320 : ∀ x:Fin 64,0<320+x.val→320+x.val∣720→Nat.Coprime (320+x.val) (720/(320+x.val))→320+x.val∈t720 := by decide
theorem c720_384 : ∀ x:Fin 64,0<384+x.val→384+x.val∣720→Nat.Coprime (384+x.val) (720/(384+x.val))→384+x.val∈t720 := by decide
theorem c720_448 : ∀ x:Fin 64,0<448+x.val→448+x.val∣720→Nat.Coprime (448+x.val) (720/(448+x.val))→448+x.val∈t720 := by decide
theorem c720_512 : ∀ x:Fin 64,0<512+x.val→512+x.val∣720→Nat.Coprime (512+x.val) (720/(512+x.val))→512+x.val∈t720 := by decide
theorem c720_576 : ∀ x:Fin 64,0<576+x.val→576+x.val∣720→Nat.Coprime (576+x.val) (720/(576+x.val))→576+x.val∈t720 := by decide
theorem c720_640 : ∀ x:Fin 64,0<640+x.val→640+x.val∣720→Nat.Coprime (640+x.val) (720/(640+x.val))→640+x.val∈t720 := by decide
theorem c720_704 : ∀ x:Fin 17,0<704+x.val→704+x.val∣720→Nat.Coprime (704+x.val) (720/(704+x.val))→704+x.val∈t720 := by decide
theorem table720 (a:ℕ) (ha:0<a) (hd:a∣720) (hc:Nat.Coprime a (720/a)) : a∈t720 := by
  have ha':a≤720:=Nat.le_of_dvd (by decide) hd
  by_cases h0:a<64
  · have ex:0+(a-0)=a:=by omega
    have hh:=c720_0 ⟨a-0,by omega⟩ (by change 0<0+(a-0); omega) (by change 0+(a-0)∣720; rwa [ex]) (by change Nat.Coprime (0+(a-0)) (720/(0+(a-0))); rwa [ex])
    change 0+(a-0)∈t720 at hh
    rwa [ex] at hh
  by_cases h64:a<128
  · have ex:64+(a-64)=a:=by omega
    have hh:=c720_64 ⟨a-64,by omega⟩ (by change 0<64+(a-64); omega) (by change 64+(a-64)∣720; rwa [ex]) (by change Nat.Coprime (64+(a-64)) (720/(64+(a-64))); rwa [ex])
    change 64+(a-64)∈t720 at hh
    rwa [ex] at hh
  by_cases h128:a<192
  · have ex:128+(a-128)=a:=by omega
    have hh:=c720_128 ⟨a-128,by omega⟩ (by change 0<128+(a-128); omega) (by change 128+(a-128)∣720; rwa [ex]) (by change Nat.Coprime (128+(a-128)) (720/(128+(a-128))); rwa [ex])
    change 128+(a-128)∈t720 at hh
    rwa [ex] at hh
  by_cases h192:a<256
  · have ex:192+(a-192)=a:=by omega
    have hh:=c720_192 ⟨a-192,by omega⟩ (by change 0<192+(a-192); omega) (by change 192+(a-192)∣720; rwa [ex]) (by change Nat.Coprime (192+(a-192)) (720/(192+(a-192))); rwa [ex])
    change 192+(a-192)∈t720 at hh
    rwa [ex] at hh
  by_cases h256:a<320
  · have ex:256+(a-256)=a:=by omega
    have hh:=c720_256 ⟨a-256,by omega⟩ (by change 0<256+(a-256); omega) (by change 256+(a-256)∣720; rwa [ex]) (by change Nat.Coprime (256+(a-256)) (720/(256+(a-256))); rwa [ex])
    change 256+(a-256)∈t720 at hh
    rwa [ex] at hh
  by_cases h320:a<384
  · have ex:320+(a-320)=a:=by omega
    have hh:=c720_320 ⟨a-320,by omega⟩ (by change 0<320+(a-320); omega) (by change 320+(a-320)∣720; rwa [ex]) (by change Nat.Coprime (320+(a-320)) (720/(320+(a-320))); rwa [ex])
    change 320+(a-320)∈t720 at hh
    rwa [ex] at hh
  by_cases h384:a<448
  · have ex:384+(a-384)=a:=by omega
    have hh:=c720_384 ⟨a-384,by omega⟩ (by change 0<384+(a-384); omega) (by change 384+(a-384)∣720; rwa [ex]) (by change Nat.Coprime (384+(a-384)) (720/(384+(a-384))); rwa [ex])
    change 384+(a-384)∈t720 at hh
    rwa [ex] at hh
  by_cases h448:a<512
  · have ex:448+(a-448)=a:=by omega
    have hh:=c720_448 ⟨a-448,by omega⟩ (by change 0<448+(a-448); omega) (by change 448+(a-448)∣720; rwa [ex]) (by change Nat.Coprime (448+(a-448)) (720/(448+(a-448))); rwa [ex])
    change 448+(a-448)∈t720 at hh
    rwa [ex] at hh
  by_cases h512:a<576
  · have ex:512+(a-512)=a:=by omega
    have hh:=c720_512 ⟨a-512,by omega⟩ (by change 0<512+(a-512); omega) (by change 512+(a-512)∣720; rwa [ex]) (by change Nat.Coprime (512+(a-512)) (720/(512+(a-512))); rwa [ex])
    change 512+(a-512)∈t720 at hh
    rwa [ex] at hh
  by_cases h576:a<640
  · have ex:576+(a-576)=a:=by omega
    have hh:=c720_576 ⟨a-576,by omega⟩ (by change 0<576+(a-576); omega) (by change 576+(a-576)∣720; rwa [ex]) (by change Nat.Coprime (576+(a-576)) (720/(576+(a-576))); rwa [ex])
    change 576+(a-576)∈t720 at hh
    rwa [ex] at hh
  by_cases h640:a<704
  · have ex:640+(a-640)=a:=by omega
    have hh:=c720_640 ⟨a-640,by omega⟩ (by change 0<640+(a-640); omega) (by change 640+(a-640)∣720; rwa [ex]) (by change Nat.Coprime (640+(a-640)) (720/(640+(a-640))); rwa [ex])
    change 640+(a-640)∈t720 at hh
    rwa [ex] at hh
  by_cases h704:a<721
  · have ex:704+(a-704)=a:=by omega
    have hh:=c720_704 ⟨a-704,by omega⟩ (by change 0<704+(a-704); omega) (by change 704+(a-704)∣720; rwa [ex]) (by change Nat.Coprime (704+(a-704)) (720/(704+(a-704))); rwa [ex])
    change 704+(a-704)∈t720 at hh
    rwa [ex] at hh
  omega
def t108:List ℕ := [1, 4, 27, 108]
theorem c108_0 : ∀ x:Fin 64,0<0+x.val→0+x.val∣108→Nat.Coprime (0+x.val) (108/(0+x.val))→0+x.val∈t108 := by decide
theorem c108_64 : ∀ x:Fin 45,0<64+x.val→64+x.val∣108→Nat.Coprime (64+x.val) (108/(64+x.val))→64+x.val∈t108 := by decide
theorem table108 (a:ℕ) (ha:0<a) (hd:a∣108) (hc:Nat.Coprime a (108/a)) : a∈t108 := by
  have ha':a≤108:=Nat.le_of_dvd (by decide) hd
  by_cases h0:a<64
  · have ex:0+(a-0)=a:=by omega
    have hh:=c108_0 ⟨a-0,by omega⟩ (by change 0<0+(a-0); omega) (by change 0+(a-0)∣108; rwa [ex]) (by change Nat.Coprime (0+(a-0)) (108/(0+(a-0))); rwa [ex])
    change 0+(a-0)∈t108 at hh
    rwa [ex] at hh
  by_cases h64:a<109
  · have ex:64+(a-64)=a:=by omega
    have hh:=c108_64 ⟨a-64,by omega⟩ (by change 0<64+(a-64); omega) (by change 64+(a-64)∣108; rwa [ex]) (by change Nat.Coprime (64+(a-64)) (108/(64+(a-64))); rwa [ex])
    change 64+(a-64)∈t108 at hh
    rwa [ex] at hh
  omega
def t250:List ℕ := [1, 2, 125, 250]
theorem c250_0 : ∀ x:Fin 64,0<0+x.val→0+x.val∣250→Nat.Coprime (0+x.val) (250/(0+x.val))→0+x.val∈t250 := by decide
theorem c250_64 : ∀ x:Fin 64,0<64+x.val→64+x.val∣250→Nat.Coprime (64+x.val) (250/(64+x.val))→64+x.val∈t250 := by decide
theorem c250_128 : ∀ x:Fin 64,0<128+x.val→128+x.val∣250→Nat.Coprime (128+x.val) (250/(128+x.val))→128+x.val∈t250 := by decide
theorem c250_192 : ∀ x:Fin 59,0<192+x.val→192+x.val∣250→Nat.Coprime (192+x.val) (250/(192+x.val))→192+x.val∈t250 := by decide
theorem table250 (a:ℕ) (ha:0<a) (hd:a∣250) (hc:Nat.Coprime a (250/a)) : a∈t250 := by
  have ha':a≤250:=Nat.le_of_dvd (by decide) hd
  by_cases h0:a<64
  · have ex:0+(a-0)=a:=by omega
    have hh:=c250_0 ⟨a-0,by omega⟩ (by change 0<0+(a-0); omega) (by change 0+(a-0)∣250; rwa [ex]) (by change Nat.Coprime (0+(a-0)) (250/(0+(a-0))); rwa [ex])
    change 0+(a-0)∈t250 at hh
    rwa [ex] at hh
  by_cases h64:a<128
  · have ex:64+(a-64)=a:=by omega
    have hh:=c250_64 ⟨a-64,by omega⟩ (by change 0<64+(a-64); omega) (by change 64+(a-64)∣250; rwa [ex]) (by change Nat.Coprime (64+(a-64)) (250/(64+(a-64))); rwa [ex])
    change 64+(a-64)∈t250 at hh
    rwa [ex] at hh
  by_cases h128:a<192
  · have ex:128+(a-128)=a:=by omega
    have hh:=c250_128 ⟨a-128,by omega⟩ (by change 0<128+(a-128); omega) (by change 128+(a-128)∣250; rwa [ex]) (by change Nat.Coprime (128+(a-128)) (250/(128+(a-128))); rwa [ex])
    change 128+(a-128)∈t250 at hh
    rwa [ex] at hh
  by_cases h192:a<251
  · have ex:192+(a-192)=a:=by omega
    have hh:=c250_192 ⟨a-192,by omega⟩ (by change 0<192+(a-192); omega) (by change 192+(a-192)∣250; rwa [ex]) (by change Nat.Coprime (192+(a-192)) (250/(192+(a-192))); rwa [ex])
    change 192+(a-192)∈t250 at hh
    rwa [ex] at hh
  omega

theorem cert : ∀ a∈t720,∀ b∈t108,∀ c∈t250,150≤productMeasure a b c := by decide
theorem normalization (A B:ℕ) (_hA:0<A) (hB:0<B) : ((A:ℚ)/B).num.natAbs*((A:ℚ)/B).den=(A/Nat.gcd A B)*(B/Nat.gcd A B) := by
  let g:=Nat.gcd A B
  let u:=A/g
  let v:=B/g
  have hg:0<g:=Nat.gcd_pos_of_pos_right _ hB
  have hv:0<v:=Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right A B)) hg
  have eu:u*g=A:=Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have ev:v*g=B:=Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have eq:((A:ℚ)/B)=((u:ℚ)/v):=by
    apply (div_eq_div_iff (by exact_mod_cast (Nat.ne_of_gt hB)) (by exact_mod_cast (Nat.ne_of_gt hv))).2
    have eu':(u:ℚ)*g=A:=by exact_mod_cast eu
    have ev':(v:ℚ)*g=B:=by exact_mod_cast ev
    rw [←eu',←ev']; ring
  have co:Nat.Coprime u v:=Nat.coprime_div_gcd_div_gcd hg
  have hnum := Rat.num_div_eq_of_coprime (a:=(u:ℤ)) (b:=(v:ℤ)) (by exact_mod_cast hv) (by simpa using co)
  have hden := Rat.den_div_eq_of_coprime (a:=(u:ℤ)) (b:=(v:ℤ)) (by exact_mod_cast hv) (by simpa using co)
  push_cast at hnum hden
  rw [eq,hnum,Int.natAbs_natCast]
  have hden':((u:ℚ)/v).den=v:=by exact_mod_cast hden
  rw [hden']
theorem lower (a A b B c C:ℕ) (ha:0<a) (hb:0<b) (hc:0<c)
 (h1:a*A=720) (h2:b*B=108) (h3:c*C=250) (hA:Nat.Coprime a A) (hB:Nat.Coprime b B) (hC:Nat.Coprime c C) :
 150≤( ( (a:ℚ)/A*((b:ℚ)/B)*((c:ℚ)/C) ).num.natAbs )*((a:ℚ)/A*((b:ℚ)/B)*((c:ℚ)/C)).den := by
  have ea:720/a=A:=by rw [←h1,Nat.mul_div_cancel_left _ ha]
  have eb:108/b=B:=by rw [←h2,Nat.mul_div_cancel_left _ hb]
  have ec:250/c=C:=by rw [←h3,Nat.mul_div_cancel_left _ hc]
  have ta:a∈t720:=table720 a ha ⟨A,h1.symm⟩ (ea.symm ▸ hA)
  have tb:b∈t108:=table108 b hb ⟨B,h2.symm⟩ (eb.symm ▸ hB)
  have tc:c∈t250:=table250 c hc ⟨C,h3.symm⟩ (ec.symm ▸ hC)
  have h:=cert a ta b tb c tc
  have hpA:0<A:=by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at h1
  have hpB:0<B:=by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at h2
  have hpC:0<C:=by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at h3
  have eq: (a:ℚ)/A*((b:ℚ)/B)*((c:ℚ)/C)=((a*b*c:ℕ):ℚ)/(A*B*C:ℕ):=by
    simp only [div_mul_div_comm,Nat.cast_mul]
  rw [eq,normalization _ _ (by positivity) (by positivity)]
  simpa [productMeasure,ea,eb,ec] using h
theorem witness : productMeasure 1 108 250=150 := by decide

#print axioms c720_0
#print axioms c720_64
#print axioms c720_128
#print axioms c720_192
#print axioms c720_256
#print axioms c720_320
#print axioms c720_384
#print axioms c720_448
#print axioms c720_512
#print axioms c720_576
#print axioms c720_640
#print axioms c720_704
#print axioms table720
#print axioms c108_0
#print axioms c108_64
#print axioms table108
#print axioms c250_0
#print axioms c250_64
#print axioms c250_128
#print axioms c250_192
#print axioms table250
#print axioms cert
#print axioms normalization
#print axioms lower
#print axioms witness
end LeanMathProofs.Range1901_1950.N1907
