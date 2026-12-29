import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic
/-! Edward Tutaj's problem in Krzysztof Ciesielski, Olympiad problems of
outstanding beauty (II), Mathematics Competitions 34(1) (2021), problem 3,
pp11–12, https://www.wfnmc.org/Journal%202021%201.pdf#page=13 .
Zero-based index of source sequence (first three terms 1).
-/
namespace LeanMathProofs.Range1001_1050.N1035

def step {R : Type*} [Ring R] (s : R×R×R) : R×R×R :=
  (s.2.1,s.2.2,s.1+s.2.1*s.2.2)

theorem step_inj {R : Type*} [Ring R] : Function.Injective (step : (R×R×R) → _) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  unfold step at h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hb,hc,ha⟩:=h
  subst e; subst f
  exact ⟨add_right_cancel ha,rfl,rfl⟩

theorem cancel_time {R : Type*} [Ring R] (s : ℕ→R×R×R)
    (hs : ∀ n, s (n+1)=step (s n)) (i j : ℕ) :
    s (i+j)=s i → s j=s 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    apply ih
    rw [show i+1+j=i+j+1 by omega,hs,hs] at h
    exact step_inj h

theorem return_zero {R : Type*} [Ring R] [Finite R] (s : ℕ→R×R×R)
    (hs : ∀ n, s (n+1)=step (s n)) : ∃ k : ℕ, 0<k ∧ s k=s 0 := by
  obtain ⟨i,j,hij,h⟩:=Finite.exists_ne_map_eq_of_infinite s
  by_cases hlt : i<j
  · refine ⟨j-i,by omega,cancel_time s hs i (j-i) ?_⟩
    rw [show i+(j-i)=j by omega]; exact h.symm
  · refine ⟨i-j,by omega,cancel_time s hs j (i-j) ?_⟩
    rw [show j+(i-j)=i by omega]; exact h

theorem multiple (x : ℕ→ℕ) (h0:x 0=1) (h1:x 1=1) (h2:x 2=1)
    (hx : ∀ n, x (n+3)=x n+x (n+1)*x (n+2)) (p : ℕ) (hp:0<p) :
    ∃ n, p ∣ x n := by
  letI : NeZero p := ⟨by omega⟩
  let s : ℕ → ZMod p × ZMod p × ZMod p
    | 0 => (0,1,1)
    | n+1 => (x n,x (n+1),x (n+2))
  have hs : ∀ n, s (n+1)=step (s n) := by
    intro n
    cases n with
    | zero => simp [s,step,h0,h1,h2]
    | succ n => simp [s,step,hx,Nat.cast_add,Nat.cast_mul]
  obtain ⟨k,hk,heq⟩:=return_zero s hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have h := congrArg Prod.fst heq
  exact ⟨n,(ZMod.natCast_zmod_eq_zero_iff_dvd (x n) p).mp h⟩

#print axioms step_inj
#print axioms cancel_time
#print axioms return_zero
#print axioms multiple
end LeanMathProofs.Range1001_1050.N1035
