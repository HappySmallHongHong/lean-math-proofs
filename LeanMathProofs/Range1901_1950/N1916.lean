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
/-! Official HMMT 2026-nov-thmQ9. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/solutions.pdf#page=7 -/
namespace LeanMathProofs.Range1901_1950.N1916
open BigOperators

def possible (l:ℕ):Prop := 1<l ∧ l-1∣6300 ∧ l+1∣7474
instance(l:ℕ):Decidable (possible l) := by unfold possible; infer_instance
theorem chunk0 : ∀ t:Fin 64,possible (0+t.val)→0+t.val=36 := by decide
theorem chunk64 : ∀ t:Fin 64,possible (64+t.val)→64+t.val=36 := by decide
theorem chunk128 : ∀ t:Fin 64,possible (128+t.val)→128+t.val=36 := by decide
theorem chunk192 : ∀ t:Fin 64,possible (192+t.val)→192+t.val=36 := by decide
theorem chunk256 : ∀ t:Fin 64,possible (256+t.val)→256+t.val=36 := by decide
theorem chunk320 : ∀ t:Fin 64,possible (320+t.val)→320+t.val=36 := by decide
theorem chunk384 : ∀ t:Fin 64,possible (384+t.val)→384+t.val=36 := by decide
theorem chunk448 : ∀ t:Fin 64,possible (448+t.val)→448+t.val=36 := by decide
theorem chunk512 : ∀ t:Fin 64,possible (512+t.val)→512+t.val=36 := by decide
theorem chunk576 : ∀ t:Fin 11,possible (576+t.val)→576+t.val=36 := by decide
theorem l_class (l:ℕ) (hl:l<587) (h:possible l) : l=36 := by
  by_cases h0:l<64
  · have e:0+(l-0)=l:=by omega
    have hh:=chunk0 ⟨l-0,by omega⟩ (by change possible (0+(l-0)); rwa [e])
    change 0+(l-0)=36 at hh
    omega
  by_cases h64:l<128
  · have e:64+(l-64)=l:=by omega
    have hh:=chunk64 ⟨l-64,by omega⟩ (by change possible (64+(l-64)); rwa [e])
    change 64+(l-64)=36 at hh
    omega
  by_cases h128:l<192
  · have e:128+(l-128)=l:=by omega
    have hh:=chunk128 ⟨l-128,by omega⟩ (by change possible (128+(l-128)); rwa [e])
    change 128+(l-128)=36 at hh
    omega
  by_cases h192:l<256
  · have e:192+(l-192)=l:=by omega
    have hh:=chunk192 ⟨l-192,by omega⟩ (by change possible (192+(l-192)); rwa [e])
    change 192+(l-192)=36 at hh
    omega
  by_cases h256:l<320
  · have e:256+(l-256)=l:=by omega
    have hh:=chunk256 ⟨l-256,by omega⟩ (by change possible (256+(l-256)); rwa [e])
    change 256+(l-256)=36 at hh
    omega
  by_cases h320:l<384
  · have e:320+(l-320)=l:=by omega
    have hh:=chunk320 ⟨l-320,by omega⟩ (by change possible (320+(l-320)); rwa [e])
    change 320+(l-320)=36 at hh
    omega
  by_cases h384:l<448
  · have e:384+(l-384)=l:=by omega
    have hh:=chunk384 ⟨l-384,by omega⟩ (by change possible (384+(l-384)); rwa [e])
    change 384+(l-384)=36 at hh
    omega
  by_cases h448:l<512
  · have e:448+(l-448)=l:=by omega
    have hh:=chunk448 ⟨l-448,by omega⟩ (by change possible (448+(l-448)); rwa [e])
    change 448+(l-448)=36 at hh
    omega
  by_cases h512:l<576
  · have e:512+(l-512)=l:=by omega
    have hh:=chunk512 ⟨l-512,by omega⟩ (by change possible (512+(l-512)); rwa [e])
    change 512+(l-512)=36 at hh
    omega
  by_cases h576:l<587
  · have e:576+(l-576)=l:=by omega
    have hh:=chunk576 ⟨l-576,by omega⟩ (by change possible (576+(l-576)); rwa [e])
    change 576+(l-576)=36 at hh
    omega
  omega

theorem unique (b e l:ℕ) (hb:0<b) (he:0<e) (hl:0<l)
 (h1:b*e*l+l+e=6886) (h2:b*e+l+l*e=586): b=19∧e=10∧l=36 := by
  have hlt:l<587:=by omega
  have hgt:1<l:=by
    by_contra! hn
    have h0:l=1:=by omega
    rw [h0] at h1 h2
    nlinarith
  have _hbg:1<b:=by
    by_contra! hn
    have h0:b=1:=by omega
    rw [h0] at h1 h2
    nlinarith
  have eb:(b:ℤ)-1=↑(b-1):=by omega
  have el:(l:ℤ)-1=↑(l-1):=by omega
  have h1' : (b:ℤ)*e*l+l+e=6886:=by exact_mod_cast h1
  have h2' : (b:ℤ)*e+l+l*e=586:=by exact_mod_cast h2
  have d1:e*(b-1)*(l-1)=6300:=by
    have h:(e:ℤ)*((b:ℤ)-1)*((l:ℤ)-1)=6300:=by linear_combination h1'-h2'
    rw [eb,el] at h
    exact_mod_cast h
  have d2:((b+1)*e+2)*(l+1)=7474:=by nlinarith [h1,h2]
  have hp:possible l:=⟨hgt,⟨e*(b-1),by rw [←d1]; ring⟩,⟨(b+1)*e+2,by rw [←d2]; ring⟩⟩
  have eq:=l_class l hlt hp
  subst l
  have hBE : b*e=190:=by nlinarith
  have heq:e=10:=by nlinarith
  rw [heq] at hBE
  omega
theorem witness : 19*10*36+36+10=6886 ∧ 19*10+36+36*10=586 := by decide

#print axioms chunk0
#print axioms chunk64
#print axioms chunk128
#print axioms chunk192
#print axioms chunk256
#print axioms chunk320
#print axioms chunk384
#print axioms chunk448
#print axioms chunk512
#print axioms chunk576
#print axioms l_class
#print axioms unique
#print axioms witness
end LeanMathProofs.Range1901_1950.N1916
