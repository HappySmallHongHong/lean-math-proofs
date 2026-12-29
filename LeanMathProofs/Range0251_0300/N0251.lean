import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic.NormNum
/- Source: https://link.springer.com/article/10.1186/s13663-015-0312-7
Jleli–Samet generalized metric D1–D3, extended nonnegative distance.
Unfold limsup as infimum of tail suprema; prove limits unique.
-/
namespace LeanMathProofs.Range0251_0300.N0251
open scoped ENNReal
def conv {α} (D : α→α→ℝ≥0∞) (s : Nat→α) (x : α) :=
  ∀ e : ℝ≥0∞, 0<e→∃ N,∀ n,N≤n→D (s n) x<e
noncomputable def limSup (f : Nat→ℝ≥0∞) :=
  ⨅ N : Nat, ⨆ n : {n : Nat // N≤n}, f n
structure JS (α : Type) where
  d : α→α→ℝ≥0∞
  C : ℝ≥0∞
  Cpos : 0<C
  Cfinite : C≠⊤
  sep : ∀ x y,d x y=0→x=y
  symm : ∀ x y,d x y=d y x
  limBound : ∀ x y s,conv d s x→d x y≤C*limSup (fun n=>d (s n) y)
theorem limSupZero {α} (D : α→α→ℝ≥0∞) (s : Nat→α) (x : α) (h : conv D s x) :
    limSup (fun n=>D (s n) x)=0 := by
  apply le_antisymm _ bot_le
  by_contra! hp
  obtain ⟨e,he,hlt⟩ := exists_between hp
  obtain ⟨N,hN⟩:=h e he
  have ht : (⨆ n : {n : Nat // N≤n}, D (s n) x)≤e :=
    iSup_le (fun n=>le_of_lt (hN n n.property))
  exact (not_lt_of_ge (le_trans (iInf_le _ N) ht)) hlt
theorem uniqueLimit {α} (M : JS α) (s : Nat→α) (x y : α) (hx : conv M.d s x) (hy : conv M.d s y) :
    x=y := by
  apply M.sep
  have h:=M.limBound x y s hx
  rw [limSupZero M.d s y hy,mul_zero] at h
  exact le_antisymm h bot_le
def disc (x y : Bool) : ℝ≥0∞ := if x=y then 0 else 1
noncomputable def witness : JS Bool where
  d := disc
  C := 1
  Cpos := by norm_num
  Cfinite := by simp
  sep := by intro x y h; by_cases he:x=y
            · exact he
            · simp [disc,he] at h
  symm := by intro x y; by_cases he:x=y
             · simp [disc,he]
             · simp [disc,he,Ne.symm he]
  limBound := by
    intro x y s h
    obtain ⟨N,hN⟩:=h 1 (by norm_num)
    have he : ∀ n,N≤n→s n=x := by
      intro n hn
      have hh:=hN n hn
      by_cases h':s n=x
      · exact h'
      · simp [disc,h'] at hh
    simp only [one_mul]
    apply le_iInf
    intro M
    let k : {n : Nat // M≤n}:=⟨max M N,Nat.le_max_left M N⟩
    have hk:=le_iSup (fun n : {n : Nat // M≤n}=>disc (s n) y) k
    have h' : s k=x := he _ (Nat.le_max_right M N)
    simpa only [h'] using hk
#print axioms limSupZero
#print axioms uniqueLimit
#print axioms witness
end LeanMathProofs.Range0251_0300.N0251
