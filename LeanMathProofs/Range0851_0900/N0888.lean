import Mathlib.Data.List.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0888
/-- All legal positive pin counts, and legal moves of at most four adjacent items. -/
def Pins (l : List ℕ) : Prop := ∀ a∈l, 1≤a ∧ a≤3

inductive Removable : List ℕ → Prop
  | nil : Removable []
  | step (a b : List ℕ) : 2≤a.sum → a.sum≤4 → Removable b → Removable (a++b)

inductive Bad : List ℕ → Prop
  | one : Bad [1]
  | more {l} : Bad l → Bad (1::3::l)

theorem bad_head {l : List ℕ} (h : Bad l) : ∃ r, l=1::r ∧ ¬ Bad r := by
  cases h with
  | one => exact ⟨[],rfl,by intro h; cases h⟩
  | more h => exact ⟨3::_,rfl,by intro h; cases h⟩

theorem split_of_removable {l : List ℕ} (h : Removable l) (hne : l≠[]) :
    ∃ a b, l=a++b ∧ 2≤a.sum ∧ a.sum≤4 ∧ Removable b := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | step a b hlo hhi hr => exact ⟨a,b,rfl,hlo,hhi,hr⟩

theorem bad_not_removable {l : List ℕ} (hb : Bad l) : ¬ Removable l := by
  induction hb with
  | one =>
    intro hr
    obtain ⟨a,b,he,hlo,hhi,hr⟩ := split_of_removable hr (by simp)
    have h : a.sum+b.sum=1 := by simpa using congrArg List.sum he.symm
    omega
  | @more l hb ih =>
    intro hr
    obtain ⟨a,b,he,hlo,hhi,hr⟩ := split_of_removable hr (by simp)
    obtain ⟨r,hrl,hrbad⟩ := bad_head hb
    rw [hrl] at he
    rcases a with _|⟨x,a⟩
    · simp at hlo
    rcases a with _|⟨y,a⟩
    · simp at he hlo
      omega
    rcases a with _|⟨z,a⟩
    · simp at he
      have hb' : l=b := hrl.trans he.2.2
      rw [← hb'] at hr
      exact ih hr
    · simp at he hhi
      omega

/-- If every pin count is 1,2,3, every non-bad word admits a legal partition. -/
theorem good_bounded (n : ℕ) : ∀ l : List ℕ, l.length≤n → Pins l → ¬ Bad l → Removable l := by
  induction n with
  | zero =>
    intro l hl _ _
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    rw [he]
    exact Removable.nil
  | succ n ih =>
    intro l hl hp hb
    rcases l with _|⟨a,l⟩
    · exact Removable.nil
    have ha := hp a (by simp)
    rcases l with _|⟨b,r⟩
    · have hae : a≠1 := by intro he; subst a; exact hb Bad.one
      exact Removable.step [a] [] (by simp; omega) (by simp; omega) Removable.nil
    have hbb := hp b (by simp)
    have hpr : Pins r := by intro c hc; exact hp c (by simp [hc])
    have hpt : Pins (b::r) := by intro c hc; exact hp c (by simp [hc])
    by_cases ha1 : a=1
    · subst a
      by_cases hr : Bad r
      · obtain ⟨s,hs,hns⟩ := bad_head hr
        subst r
        have hb3 : b≠3 := by intro he; subst b; exact hb (Bad.more hr)
        have hps : Pins s := by intro c hc; exact hp c (by simp [hc])
        exact Removable.step [1,b,1] s (by simp; omega) (by simp; omega)
          (ih s (by simp at hl; omega) hps hns)
      · exact Removable.step [1,b] r (by simp; omega) (by simp; omega)
          (ih r (by simp at hl; omega) hpr hr)
    · by_cases ht : Bad (b::r)
      · obtain ⟨s,hs,hns⟩ := bad_head ht
        simp at hs
        obtain ⟨rfl,rfl⟩ := hs
        exact Removable.step [a,1] r (by simp; omega) (by simp; omega)
          (ih r (by simp at hl; omega) hpr hns)
      · exact Removable.step [a] (b::r) (by simp; omega) (by simp; omega)
          (ih (b::r) (by simp at hl ⊢; omega) hpt ht)

theorem good_of_not_bad (l : List ℕ) (hp : Pins l) (hb : ¬ Bad l) : Removable l :=
  good_bounded l.length l le_rfl hp hb

theorem classification (l : List ℕ) (hp : Pins l) : Removable l ↔ ¬ Bad l := by
  constructor
  · intro h hb
    exact bad_not_removable hb h
  · exact good_of_not_bad l hp
#print axioms bad_head
#print axioms split_of_removable
#print axioms bad_not_removable
#print axioms good_bounded
#print axioms good_of_not_bad
#print axioms classification
end LeanMathProofs.Range0851_0900.N0888
