import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0201_0250.N0206
theorem austrian2022_final_p1 (f : ℤ→ℤ) (hf : ∀ x, 0<x → 0<f x) :
    (∀ a b, 0<a → 0<b → a-f b∣a*f a-b*f b) ↔
      ∀ a, 0<a → f a=a := by
  constructor
  · intro h
    have hinv (x : ℤ) (hx : 0<x) : f (f x)=x := by
      have hh := h (f x) x (hf x hx) hx
      rw [sub_self,zero_dvd_iff] at hh
      have he : f x*(f (f x)-x)=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt (hf x hx)))
    have hi (a b : ℤ) (ha : 0<a) (hb : 0<b) (hab : f a=f b) : a=b := by
      rw [←hinv a ha,←hinv b hb,hab]
    have hd (a : ℤ) (ha : 0<a) : a-1∣f a-f 1 := by
      have hh := h a (f 1) ha (hf 1 (by decide))
      rw [hinv 1 (by decide)] at hh
      obtain ⟨k,hk⟩ := hh
      refine ⟨k-f a,?_⟩
      nlinarith
    have hd' (a : ℤ) (ha : 0<a) : f a-1∣a-f 1 := by
      have hh := hd (f a) (hf a ha)
      rwa [hinv a ha] at hh
    have h1 : f 1=1 := by
      by_contra hne
      have hf1 : 1<f 1 := by have hpos := hf 1 (by decide); omega
      have hpos : 0<f 1+1 := by omega
      have hd1 := hd' (f 1+1) hpos
      rw [show f 1+1-f 1=1 by ring] at hd1
      have hfnot : f (f 1+1)≠1 := by
        intro he
        have hh := hinv (f 1+1) hpos
        rw [he] at hh
        omega
      have hpos2 : 0<f (f 1+1)-1 := by have hh := hf (f 1+1) hpos; omega
      have hle := Int.le_of_dvd (by decide : 0<(1:ℤ)) hd1
      have ht : f (f 1+1)=2 := by omega
      have h2 := hinv (f 1+1) hpos
      rw [ht] at h2
      have hd2 := hd' 2 (by decide)
      rw [h2] at hd2
      have hdiv : f 1∣(2:ℤ) := by
        obtain ⟨k,hk⟩ := hd2
        exact ⟨k+1,by nlinarith⟩
      have hl := Int.le_of_dvd (by decide : 0<(2:ℤ)) hdiv
      have he : f 1=2 := by omega
      have hh := hinv 1 (by decide)
      rw [he] at hh
      omega
    intro a ha
    by_cases he : a=1
    · simpa [he] using h1
    · have hgt : 1<a := by omega
      have hfgt : 1<f a := by
        have hpos := hf a ha
        by_contra! hnot
        have hh : f a=f 1 := by omega
        exact he (hi a 1 ha (by decide) hh)
      have hda := hd a ha
      have hdf := hd' a ha
      rw [h1] at hda hdf
      have hle1 := Int.le_of_dvd (by omega : 0<f a-1) hda
      have hle2 := Int.le_of_dvd (by omega : 0<a-1) hdf
      omega
  · intro h a b ha hb
    rw [h a ha,h b hb]
    exact ⟨a+b,by ring⟩
#print axioms austrian2022_final_p1
end LeanMathProofs.Range0201_0250.N0206
