import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0151_0200.N0196
private theorem classification (n d : ℕ) (hn : 2≤n) (hd : d∣n)
    (h : n=n.minFac^2+d^2) : n=8∨n=20 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p∣n := Nat.minFac_dvd _
  have hp2 : 2≤p := hp.two_le
  have hpd2 : p∣d^2 := by
    rw [h] at hpn
    exact (Nat.dvd_add_iff_right (show p∣p^2 from ⟨p,by ring⟩)).mpr hpn
  obtain ⟨t,ht⟩ := hp.dvd_of_dvd_pow hpd2
  have hdpos : 0<d := Nat.pos_of_dvd_of_pos hd (by omega)
  have htpos : 0<t := by
    by_contra! hh
    simp [show t=0 by omega] at ht
    omega
  have htd : t∣n := dvd_trans ⟨p,by nlinarith⟩ hd
  obtain ⟨u,hu⟩ := hd
  have hnt : n=p^2*(1+t^2) := by change n=p^2+d^2 at h; rw [h,ht]; ring
  have he : p*(t*u)=p*(p*(1+t^2)) := by rw [ht] at hu; nlinarith
  have htdiv : t∣p*(1+t^2) := ⟨u,(Nat.eq_of_mul_eq_mul_left hp.pos he).symm⟩
  have htp : t∣p := by
    have he2 : p*(1+t^2)=t*(p*t)+p := by ring
    rw [he2] at htdiv
    exact (Nat.dvd_add_iff_right (show t∣t*(p*t) from ⟨_,rfl⟩)).mpr htdiv
  have htc := (Nat.dvd_prime hp).mp htp
  have hpeven : p=2 := by
    rcases hp.eq_two_or_odd with he|ho
    · exact he
    · have hodd : p%2=1 := by omega
      have htodd : t%2=1 := by rcases htc with rfl|rfl <;> omega
      have hpmod : p^2%2=1 := by rw [Nat.pow_mod,hodd]
      have htmod : t^2%2=1 := by rw [Nat.pow_mod,htodd]
      have hs : n%2=0 := by
        rw [hnt,Nat.mul_mod,Nat.add_mod,hpmod,htmod]
      have hd2 : 2∣n := Nat.dvd_iff_mod_eq_zero.mpr hs
      have hh := Nat.minFac_le_of_dvd (by decide : 2≤2) hd2
      change p≤2 at hh
      omega
  rcases htc with he|he
  · left; simp [hpeven,he] at hnt; omega
  · right; simp [hpeven,he] at hnt; omega
theorem swiss2019_n2 (n : ℕ) (hn : 2≤n) :
    (∃ d : ℕ, d∣n ∧ n=n.minFac^2+d^2) ↔ n=8∨n=20 := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact classification n d hn hd h
  · rintro (rfl|rfl)
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
#print axioms swiss2019_n2
end LeanMathProofs.Range0151_0200.N0196
