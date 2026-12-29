import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0626
set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
lemma certificateBlocks (k : Fin 25) : ∀ j : Fin 25,
  let u := 25*k.val+j.val
  200<u → u<605 → 366025%u=0 → u=275 := by
  fin_cases k <;> decide
lemma certificate (u : ℕ) (h0 : 200<u) (h1 : u<605) (hs : 366025%u=0) : u=275 := by
  let k : Fin 25 := ⟨u/25,by omega⟩
  let j : Fin 25 := ⟨u%25,by omega⟩
  have he : 25*k.val+j.val=u := by dsimp [k,j]; omega
  have h := certificateBlocks k j
  dsimp only at h
  rw [he] at h
  exact h h0 h1 hs
theorem classification (a c : ℕ) (ha : 0<a) (ha' : a<605) (hc : 605<c) :
  a^2+605^2=c^2 ↔ a=528 ∧ c=803 := by
  constructor
  · intro h
    have hc' : c<856 := by nlinarith
    let u := c-a
    have hca : a≤c := by omega
    have hu : u+a=c := by dsimp [u]; omega
    have hp : u*(c+a)=366025 := by
      nlinarith [congrArg (fun t : ℕ => t*(c+a)) hu]
    have h0 : 200<u := by
      by_contra! hh
      have hm := Nat.mul_le_mul hh (show c+a≤1460 by omega)
      nlinarith
    have h1 : u<605 := by
      by_contra! hh
      have hm := Nat.mul_le_mul hh (show 606≤c+a by omega)
      nlinarith
    have hd : u∣366025 := ⟨c+a,hp.symm⟩
    have hv := certificate u h0 h1 (Nat.mod_eq_zero_of_dvd hd)
    have he : c+a=1331 := by rw [hv] at hp; omega
    omega
  · rintro ⟨rfl,rfl⟩
    decide
theorem solution : (∃ c : ℕ, 605<c ∧ 528^2+605^2=c^2) ∧
    ∀ a c : ℕ, 0<a → a<605 → 605<c → a^2+605^2=c^2 → a≤528 := by
  refine ⟨⟨803,by decide,by decide⟩,?_⟩
  intro a c ha ha' hc h
  exact ((classification a c ha ha' hc).mp h).1.le
#print axioms classification
#print axioms solution
end LeanMathProofs.Range0601_0650.N0626
