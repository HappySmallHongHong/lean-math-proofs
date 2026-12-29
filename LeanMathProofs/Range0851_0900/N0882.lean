import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0882
/-- Index of the first prime in a finite list dividing n, or its length if none. -/
def code : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p::ps,n => if p∣n then 0 else 1+code ps n

theorem code_bound (ps : List ℕ) (n : ℕ) : code ps n≤ps.length := by
  induction ps with
  | nil => simp [code]
  | cons p ps ih => simp only [code,List.length_cons]; split <;> omega

theorem closed_classes (ps : List ℕ) (hprime : ∀ p∈ps, Nat.Prime p)
    (a b : ℕ) (he : code ps a=code ps b) : code ps (a*b)=code ps a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hprime p (by simp)
    by_cases ha : p∣a <;> by_cases hb : p∣b
    · simp [code,ha,hb,hp.dvd_mul.mpr (Or.inl ha)]
    · simp [code,ha,hb] at he; omega
    · simp [code,ha,hb] at he
    · have hnot : ¬ p∣a*b := by rw [hp.dvd_mul]; simp [ha,hb]
      simp [code,ha,hb,hnot] at he ⊢
      exact ih (fun q hq => hprime q (by simp [hq])) he

def primes : List ℕ := [2,3,5,7,11,13]

def colour (n : ℕ) : Fin 7 := ⟨code primes n,by have h := code_bound primes n; change code primes n ≤ 6 at h; omega⟩

theorem seven_colours_positive : ∀ c : Fin 7, ∃ n : ℕ, 0<n ∧ colour n=c := by
  intro c
  fin_cases c
  · exact ⟨2,by decide,by decide⟩
  · exact ⟨3,by decide,by decide⟩
  · exact ⟨5,by decide,by decide⟩
  · exact ⟨7,by decide,by decide⟩
  · exact ⟨11,by decide,by decide⟩
  · exact ⟨13,by decide,by decide⟩
  · exact ⟨1,by decide,by decide⟩

theorem seven_colours : Function.Surjective colour := by
  intro c
  obtain ⟨n,_,hn⟩ := seven_colours_positive c
  exact ⟨n,hn⟩

theorem multiplication (a b : ℕ) (h : colour a=colour b) : colour (a*b)=colour a := by
  apply Fin.ext
  have hp : ∀ p∈primes, Nat.Prime p := by
    intro p hp
    simp [primes] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact closed_classes primes hp a b (congrArg Fin.val h)

theorem solution : ∃ c : ℕ → Fin 7, Function.Surjective c ∧
    ∀ a b, c a=c b → c (a*b)=c a := ⟨colour,seven_colours,multiplication⟩
#print axioms code_bound
#print axioms closed_classes
#print axioms seven_colours_positive
#print axioms seven_colours
#print axioms multiplication
#print axioms solution
end LeanMathProofs.Range0851_0900.N0882
