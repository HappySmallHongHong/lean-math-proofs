import Mathlib.Tactic
/-! COMC 2019 C1 a,b,c, p.7 https://cms.math.ca/wp-content/uploads/2024/06/comc2019-official-solutions-en.pdf#page=7. -/
namespace LeanMathProofs.Range0851_0900.N0876
-- Extend the source recurrence, restricted to positive inputs, by f(0)=0.
def Recurrence (b : ℕ) (f : ℕ→ℕ) : Prop :=
  f 1=1 ∧ ∀ n, 2≤n → f n = if b ∣ n then f (n/b) else f (n-1)+1
private theorem digitStep (b : ℕ) (hb : 2≤b) (f : ℕ→ℕ) (h : Recurrence b f)
    (h0 : f 0=0) (n : ℕ) : f n=f (n/b)+n%b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<2
    · interval_cases n
      · simp
      · have hb1 : 1<b := by omega
        rw [Nat.div_eq_of_lt hb1,Nat.mod_eq_of_lt hb1,h0,h.1]
    · rw [h.2 n (by omega)]
      split_ifs with hd
      · simp [Nat.mod_eq_zero_of_dvd hd]
      · have hmod : 0<n%b := by
          apply Nat.pos_of_ne_zero
          exact fun hh => hd (Nat.dvd_of_mod_eq_zero hh)
        have hp : (n-1)/b=n/b ∧ (n-1)%b=n%b-1 := by
          apply (Nat.div_mod_unique (show 0<b by omega)).mpr
          have hsum := Nat.mod_add_div n b
          have hlt := Nat.mod_lt n (show 0<b by omega)
          omega
        rw [ih (n-1) (by omega),hp.1,hp.2]
        omega
private theorem extend (b : ℕ) (hb : 2≤b) (f : ℕ→ℕ) (h : Recurrence b f) :
    Recurrence b (fun n => if n=0 then 0 else f n) := by
  refine ⟨by simpa using h.1,?_⟩
  intro n hn
  have hn0 : n≠0 := by omega
  simp only [if_neg hn0]
  rw [h.2 n hn]
  by_cases hd : b∣n
  · have hq : n/b≠0 := by
      obtain ⟨k,hk⟩ := hd
      have hk0 : k≠0 := by intro e; simp [e] at hk; omega
      rw [hk,Nat.mul_div_cancel_left _ (by omega : 0<b)]
      exact hk0
    simp [hd,hq]
  · simp [hd,show n-1≠0 by omega]
theorem decimal (f : ℕ→ℕ) (h : Recurrence 10 f) :
    f 2019=12 ∧ (∀ n, 1≤n → n≤2019 → f n≤28) ∧ f 1999=28 := by
  let F := fun n => if n=0 then 0 else f n
  have hr : Recurrence 10 F := extend 10 (by decide) f h
  have hz : F 0=0 := rfl
  have hs := digitStep 10 (by decide) F hr hz
  have hf (n : ℕ) (hn : n≤2019) :
      F n=n%10+(n/10)%10+(n/100)%10+n/1000 := by
    rw [hs n,hs (n/10),hs (n/10/10),hs (n/10/10/10)]
    have hh : n/10/10/10/10=0 := by omega
    rw [hh,hz]
    omega
  have h1 := hf 2019 (by decide)
  have h2 := hf 1999 (by decide)
  change f 2019=12 ∧ _ ∧ f 1999=28
  simp [F] at h1 h2
  refine ⟨h1,?_,h2⟩
  intro n hn hn'
  have hh := hf n hn'
  have hn0 : n≠0 := by omega
  simp [F,hn0] at hh
  omega
theorem ternary (g : ℕ→ℕ) (h : Recurrence 3 g) :
    (∀ n,1≤n → n≤100 → g n≤8) ∧ g 80=8 := by
  let G := fun n => if n=0 then 0 else g n
  have hr : Recurrence 3 G := extend 3 (by decide) g h
  have hz : G 0=0 := rfl
  have hs := digitStep 3 (by decide) G hr hz
  have hg (n : ℕ) (hn : n≤100) :
      G n=n%3+(n/3)%3+(n/9)%3+(n/27)%3+n/81 := by
    rw [hs n,hs (n/3),hs (n/3/3),hs (n/3/3/3),hs (n/3/3/3/3)]
    have hh : n/3/3/3/3/3=0 := by omega
    rw [hh,hz]
    omega
  have h80 := hg 80 (by decide)
  simp [G] at h80
  refine ⟨?_,h80⟩
  intro n hn hn'
  have he := hg n hn'
  simp [G,show n≠0 by omega] at he
  have h1 : n%3≤2 := by omega
  have h2 : (n/3)%3≤2 := by omega
  have h3 : (n/9)%3≤2 := by omega
  have h4 : (n/27)%3≤2 := by omega
  by_cases h80 : n≤80
  · have h5 : n/81=0 := by omega
    omega
  · have h5 : n/81=1 := by omega
    have h6 : n/27=3 := by omega
    have h7 : (n/27)%3=0 := by rw [h6]
    omega
#print axioms decimal
#print axioms ternary
end LeanMathProofs.Range0851_0900.N0876
