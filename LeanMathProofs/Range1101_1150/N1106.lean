import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Data.ZMod.Basic
/- Badawi–Darani, On weakly 2-absorbing ideals of commutative rings,
Houston J. Math. 39 (2013), https://ayman-badawi.com/FILES/WAI%20as%20in%20Houston%20J.pdf .
Triple-zero annihilation theorem.
-/
namespace LeanMathProofs.Range1101_1150.N1106
variable {R : Type*} [CommRing R]
def Weak (I : Ideal R) : Prop := I ≠ ⊤ ∧ ∀ a b c : R,
    a*b*c ≠ 0 → a*b*c∈I → a*b∈I ∨ a*c∈I ∨ b*c∈I
def Absorbing (I : Ideal R) : Prop := I ≠ ⊤ ∧ ∀ a b c : R,
    a*b*c∈I → a*b∈I ∨ a*c∈I ∨ b*c∈I
theorem triple_zero_annihilates {I : Ideal R} (h : Weak I)
    {a b c : R} (hz : a*b*c=0) (hab : a*b∉I) (hac : a*c∉I) (hbc : b*c∉I)
    {i : R} (hi : i∈I) : a*b*i=0 := by
  by_contra hn
  have hprod : a*b*(c+i)=a*b*i := by rw [mul_add,hz,zero_add]
  have hm : a*b*(c+i)∈I := by rw [hprod]; exact I.mul_mem_left _ hi
  rcases h.2 a b (c+i) (by rwa [hprod]) hm with hh|hh|hh
  · exact hab hh
  · apply hac
    rw [mul_add] at hh
    have := I.sub_mem hh (I.mul_mem_left a hi)
    rwa [add_sub_cancel_right] at this
  · apply hbc
    rw [mul_add] at hh
    have := I.sub_mem hh (I.mul_mem_left b hi)
    rwa [add_sub_cancel_right] at this
theorem triple_zero_double {I : Ideal R} (h : Weak I)
    {a b c : R} (hz : a*b*c=0) (hab : a*b∉I) (hac : a*c∉I) (hbc : b*c∉I)
    {i j : R} (hi : i∈I) (hj : j∈I) : a*i*j=0 := by
  have habj := triple_zero_annihilates h hz hab hac hbc hj
  have haci := triple_zero_annihilates h (a:=a) (b:=c) (c:=b) (by simpa [mul_comm, mul_left_comm, mul_assoc] using hz) hac hab (by simpa [mul_comm] using hbc) hi
  have hprod : a*(b+i)*(c+j)=a*i*j := by
    calc
      _ = a*b*c + a*b*j + a*c*i + a*i*j := by ring
      _ = _ := by rw [hz,habj,haci]; simp
  have hpair : ∀ x y u v : R, x*y∉I → u∈I → v∈I → (x+u)*(y+v)∉I := by
    intro x y u v hxy hu hv hh
    apply hxy
    have he : (x+u)*(y+v)- (x*v+y*u+u*v)=x*y := by ring
    rw [←he]
    exact I.sub_mem hh (I.add_mem (I.add_mem (I.mul_mem_left _ hv) (I.mul_mem_left _ hu)) (I.mul_mem_left _ hv))
  by_contra hn
  have hm : a*(b+i)*(c+j)∈I := by rw [hprod]; exact I.mul_mem_left _ hj
  rcases h.2 a (b+i) (c+j) (by rwa [hprod]) hm with hh|hh|hh
  · exact hpair a b 0 i hab I.zero_mem hi (by simpa using hh)
  · exact hpair a c 0 j hac I.zero_mem hj (by simpa using hh)
  · exact hpair b c i j hbc hi hj hh
theorem triple_zero_cube {I : Ideal R} (h : Weak I)
    {a b c : R} (hz : a*b*c=0) (hab : a*b∉I) (hac : a*c∉I) (hbc : b*c∉I)
    {i j k : R} (hi : i∈I) (hj : j∈I) (hk : k∈I) : i*j*k=0 := by
  have hz1 := triple_zero_annihilates h hz hab hac hbc hk
  have hz2 := triple_zero_annihilates h (a:=a) (b:=c) (c:=b) (by simpa [mul_comm,mul_left_comm,mul_assoc] using hz) hac hab (by simpa [mul_comm] using hbc) hj
  have hz3 := triple_zero_annihilates h (a:=b) (b:=c) (c:=a) (by simpa [mul_comm,mul_left_comm,mul_assoc] using hz) hbc (by simpa [mul_comm] using hab) (by simpa [mul_comm] using hac) hi
  have hz4 := triple_zero_double h hz hab hac hbc hj hk
  have hz5 := triple_zero_double h (a:=b) (b:=a) (c:=c) (by simpa [mul_comm,mul_left_comm,mul_assoc] using hz) (by simpa [mul_comm] using hab) hbc hac hi hk
  have hz6 := triple_zero_double h (a:=c) (b:=a) (c:=b) (by simpa [mul_comm,mul_left_comm,mul_assoc] using hz) (by simpa [mul_comm] using hac) (by simpa [mul_comm] using hbc) hab hi hj
  have hprod : (a+i)*(b+j)*(c+k)=i*j*k := by
    calc
      _ = a*b*c+a*b*k+a*c*j+b*c*i+a*j*k+b*i*k+c*i*j+i*j*k := by ring
      _ = _ := by rw [hz,hz1,hz2,hz3,hz4,hz5,hz6]; simp
  have hpair : ∀ x y u v : R, x*y∉I → u∈I → v∈I → (x+u)*(y+v)∉I := by
    intro x y u v hxy hu hv hh
    apply hxy
    have he : (x+u)*(y+v)-(x*v+y*u+u*v)=x*y := by ring
    rw [←he]
    exact I.sub_mem hh (I.add_mem (I.add_mem (I.mul_mem_left _ hv) (I.mul_mem_left _ hu)) (I.mul_mem_left _ hv))
  by_contra hn
  have hm : (a+i)*(b+j)*(c+k)∈I := by rw [hprod]; exact I.mul_mem_left _ hk
  rcases h.2 (a+i) (b+j) (c+k) (by rwa [hprod]) hm with hh|hh|hh
  · exact hpair a b i j hab hi hj hh
  · exact hpair a c i k hac hi hk hh
  · exact hpair b c j k hbc hj hk hh
theorem cube_zero_if_not_absorbing {I : Ideal R} (h : Weak I) (hn : ¬ Absorbing I)
    {i j k : R} (hi : i∈I) (hj : j∈I) (hk : k∈I) : i*j*k=0 := by
  classical
  by_contra hz
  apply hn
  refine ⟨h.1,?_⟩
  intro a b c hmem
  by_contra hpair
  push_neg at hpair
  have hp : a*b*c=0 := by
    by_contra hne
    exact (h.2 a b c hne hmem).elim hpair.1 (fun e => e.elim hpair.2.1 hpair.2.2)
  exact hz (triple_zero_cube h hp hpair.1 hpair.2.1 hpair.2.2 hi hj hk)
theorem zero_weak [Nontrivial R] : Weak (⊥ : Ideal R) := by
  refine ⟨bot_ne_top,?_⟩
  intro a b c hn hm
  exact (hn (Ideal.mem_bot.mp hm)).elim
theorem zero_not_absorbing : ¬ Absorbing (⊥ : Ideal (ZMod 8)) := by
  intro h
  have hh := h.2 2 2 2 (by apply Ideal.mem_bot.mpr; decide)
  exact (by decide : (2 : ZMod 8)*2 ≠ 0) (Ideal.mem_bot.mp (hh.elim id (fun h => h.elim id id)))
#print axioms triple_zero_annihilates
#print axioms triple_zero_double
#print axioms triple_zero_cube
#print axioms cube_zero_if_not_absorbing
#print axioms zero_weak
#print axioms zero_not_absorbing
end LeanMathProofs.Range1101_1150.N1106
