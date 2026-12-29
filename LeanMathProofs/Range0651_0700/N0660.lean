import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019FermatContest.html
Q25. QT=m, TS=n, 0<m<n. Angle bisector gives QR:RS=m:n.
Write s=m+n, d=n-m, d*q=s. Other sides km,kn, base s.
Strict triangle inequalities equivalent to 1<k and kd<s.
Perimeter p=(1+k)s. Integer feasibility and count proved below. -/
namespace LeanMathProofs.Range0651_0700.N0660
def possible (m n p : ℕ) : Prop :=
  ∃ k : ℝ, 1<k ∧ k*((n-m:ℕ):ℝ)<(m+n:ℕ) ∧ (p:ℝ)=(1+k)*(m+n:ℕ)
theorem triangle_conditions (m n : ℕ) (k : ℝ) (hm : 0<m) (hn : m<n) :
    (0<k*(m:ℝ) ∧ 0<k*(n:ℝ) ∧
      (m:ℝ)+n<k*m+k*n ∧ k*m<k*n+((m:ℝ)+n) ∧
      k*n<k*m+((m:ℝ)+n)) ↔ 1<k ∧ k*((n-m:ℕ):ℝ)<(m+n:ℕ) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hnR : (m:ℝ)<n := by exact_mod_cast hn
  have hsub : ((n-m:ℕ):ℝ)=(n:ℝ)-m := Nat.cast_sub hn.le
  have hsum : ((m+n:ℕ):ℝ)=(m:ℝ)+n := Nat.cast_add _ _
  rw [hsub,hsum]
  constructor
  · rintro ⟨_,_,h1,_,h3⟩
    constructor
    · by_contra hh
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show k-1≤0 by linarith)
        (show 0≤(m:ℝ)+n by linarith)]
    · nlinarith
  · rintro ⟨hk,hkd⟩
    have hp : 0<k := by linarith
    refine ⟨mul_pos hp hmR,mul_pos hp (lt_trans hmR hnR),?_,?_,?_⟩
    · nlinarith [mul_pos (show 0<k-1 by linarith) (show 0<(m:ℝ)+n by linarith)]
    · nlinarith [mul_pos hp (sub_pos.mpr hnR)]
    · nlinarith
theorem ratio_scale (a b : ℝ) (m n : ℕ) (hm : 0<m) :
    a*(n:ℝ)=b*(m:ℝ) ↔ ∃ k : ℝ, a=k*m ∧ b=k*n := by
  have hmR : (m:ℝ)≠0 := ne_of_gt (by exact_mod_cast hm : (0:ℝ)<m)
  constructor
  · intro h
    refine ⟨a/m,?_,?_⟩
    · field_simp
    · field_simp
      nlinarith
  · rintro ⟨k,rfl,rfl⟩
    ring
theorem perimeter_iff (m n q p : ℕ) (hm : 0<m) (hn : m<n) (hq : (n-m)*q=m+n) :
    possible m n p ↔ 2*(m+n)<p ∧ p<(q+1)*(m+n) := by
  have hd : (0:ℝ)<((n-m:ℕ):ℝ) := by exact_mod_cast (show 0<n-m by omega)
  have hs : (0:ℝ)<((m+n:ℕ):ℝ) := by exact_mod_cast (show 0<m+n by omega)
  have hqR : ((n-m:ℕ):ℝ)*(q:ℝ)=((m+n:ℕ):ℝ) := by exact_mod_cast hq
  constructor
  · rintro ⟨k,hk,hkd,hp⟩
    have hkq : k<(q:ℝ) := by
      by_contra h
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) hd.le]
    have hlow : (2:ℝ)*(m+n:ℕ)<(p:ℝ) := by nlinarith [mul_pos (sub_pos.mpr hk) hs]
    have hhigh : ((p:ℝ))<((q:ℝ)+1)*(m+n:ℕ) := by nlinarith [mul_pos (sub_pos.mpr hkq) hs]
    exact ⟨by exact_mod_cast hlow,by exact_mod_cast hhigh⟩
  · rintro ⟨hl,hu⟩
    have hlR : (2:ℝ)*(m+n:ℕ)<(p:ℝ) := by exact_mod_cast hl
    have huR : (p:ℝ)<((q:ℝ)+1)*(m+n:ℕ) := by exact_mod_cast hu
    let k : ℝ := (p:ℝ)/(m+n:ℕ)-1
    have hk : 1<k := by
      dsimp [k]
      have := (lt_div_iff₀ hs).mpr hlR
      linarith
    have hkq : k<(q:ℝ) := by
      dsimp [k]
      have := (div_lt_iff₀ hs).mpr huR
      linarith
    refine ⟨k,hk,?_,?_⟩
    · nlinarith [mul_pos (sub_pos.mpr hkq) hd]
    · dsimp [k]
      field_simp
def perimeters (m n q : ℕ) : Finset ℕ := Finset.Ioo (2*(m+n)) ((q+1)*(m+n))
theorem members (m n q p : ℕ) (hm : 0<m) (hn : m<n) (hq : (n-m)*q=m+n) :
    p∈perimeters m n q ↔ possible m n p := by
  rw [perimeter_iff m n q p hm hn hq]
  simp [perimeters]
theorem gap (m n q : ℕ) (hm : 0<m) (hn : m<n) (hq : (n-m)*q=m+n)
    (hc : (perimeters m n q).card=m^2+2*m-1) : n-m=4 := by
  have hd : 0<n-m := by omega
  have hadd : (n-m)+m=n := by omega
  have hq2 : 2≤q := by
    by_contra H
    have hh : q≤1 := by omega
    have hh2 := Nat.mul_le_mul_left (n-m) hh
    rw [hq,Nat.mul_one] at hh2
    omega
  have hcard : (perimeters m n q).card=(q+1)*(m+n)-(2*(m+n)+1) := by
    simp only [perimeters,Nat.card_Ioo]
    omega
  have hsub : 2*(m+n)+1≤(q+1)*(m+n) := by
    nlinarith [Nat.mul_le_mul_right (m+n) hq2]
  have hA : m^2+2*m≥1 := by nlinarith
  have h0 := (Nat.sub_eq_iff_eq_add hsub).mp (hcard.symm.trans hc)
  have h01 : (q+1)*(m+n)=m^2+2*m+2*(m+n) := by omega
  have hq1 : (q-1)+1=q := by omega
  have hqsum : (q-1)*(m+n)+2*(m+n)=(q+1)*(m+n) := by
    calc
      _ = ((q-1)+1+1)*(m+n) := by ring
      _ = _ := by rw [hq1]
  have he : (q-1)*(m+n)=m*(m+2) := by nlinarith only [h01,hqsum]
  have hqd : (q-1)*(n-m)+(n-m)=(n-m)*q := by
    calc
      _ = (n-m)*((q-1)+1) := by ring
      _ = _ := by rw [hq1]
  have hqdiff : (q-1)*(n-m)=2*m := by omega
  have hprod : (2*m)*(m+n)=m*(m+2)*(n-m) := by
    calc
      _ = ((q-1)*(n-m))*(m+n) := by rw [hqdiff]
      _ = ((q-1)*(m+n))*(n-m) := by ring
      _ = _ := by rw [he]
  have he2 : 2*(m+n)=(m+2)*(n-m) := by
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      _ = 2*m*(m+n) := by ring
      _ = m*(m+2)*(n-m) := hprod
      _ = _ := by ring
  have hgap : m*4=m*(n-m) := by nlinarith only [he2,hadd]
  exact (Nat.eq_of_mul_eq_mul_left hm hgap).symm

theorem attainable : (6-2:ℕ)=4 ∧ (6-2)*2=2+6 ∧ (perimeters 2 6 2).card=2^2+2*2-1 := by decide
#print axioms triangle_conditions
#print axioms ratio_scale
#print axioms perimeter_iff
#print axioms members
#print axioms gap
#print axioms attainable
end LeanMathProofs.Range0651_0700.N0660
