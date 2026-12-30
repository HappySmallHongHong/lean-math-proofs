import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-feb-gutsQ8.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=2
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=5
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1839
open BigOperators

def table : List ℕ := [2, 4, 6, 9, 12, 15, 20, 25, 30, 35, 42, 49, 56, 63, 70, 77, 88, 99, 110, 121, 132, 143, 156, 169, 182, 195, 208, 221, 238, 255, 272, 289, 306, 323, 342, 361, 380, 399, 418, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 667, 696, 725, 754, 783, 812, 841, 870, 899, 930, 961, 992, 1023, 1054, 1085, 1116, 1147, 1184, 1221, 1258, 1295, 1332, 1369, 1406, 1443, 1480, 1517, 1558, 1599, 1640, 1681, 1722, 1763, 1806, 1849, 1892, 1935, 1978, 2021, 2068]
def factors : List (List ℕ) := [[2], [2, 2], [2, 3], [3, 3], [2, 2, 3], [3, 5], [2, 2, 5], [5, 5], [2, 3, 5], [5, 7], [2, 3, 7], [7, 7], [2, 2, 2, 7], [3, 3, 7], [2, 5, 7], [7, 11], [2, 2, 2, 11], [3, 3, 11], [2, 5, 11], [11, 11], [2, 2, 3, 11], [11, 13], [2, 2, 3, 13], [13, 13], [2, 7, 13], [3, 5, 13], [2, 2, 2, 2, 13], [13, 17], [2, 7, 17], [3, 5, 17], [2, 2, 2, 2, 17], [17, 17], [2, 3, 3, 17], [17, 19], [2, 3, 3, 19], [19, 19], [2, 2, 5, 19], [3, 7, 19], [2, 11, 19], [19, 23], [2, 2, 5, 23], [3, 7, 23], [2, 11, 23], [23, 23], [2, 2, 2, 3, 23], [5, 5, 23], [2, 13, 23], [3, 3, 3, 23], [2, 2, 7, 23], [23, 29], [2, 2, 2, 3, 29], [5, 5, 29], [2, 13, 29], [3, 3, 3, 29], [2, 2, 7, 29], [29, 29], [2, 3, 5, 29], [29, 31], [2, 3, 5, 31], [31, 31], [2, 2, 2, 2, 2, 31], [3, 11, 31], [2, 17, 31], [5, 7, 31], [2, 2, 3, 3, 31], [31, 37], [2, 2, 2, 2, 2, 37], [3, 11, 37], [2, 17, 37], [5, 7, 37], [2, 2, 3, 3, 37], [37, 37], [2, 19, 37], [3, 13, 37], [2, 2, 2, 5, 37], [37, 41], [2, 19, 41], [3, 13, 41], [2, 2, 2, 5, 41], [41, 41], [2, 3, 7, 41], [41, 43], [2, 3, 7, 43], [43, 43], [2, 2, 11, 43], [3, 3, 5, 43], [2, 23, 43], [43, 47]]
def primes : List ℕ := [2, 2, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 17, 17, 17, 17, 17, 17, 19, 19, 19, 19, 19, 19, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 29, 29, 29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31, 31, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 47]
def IsLargestPrime (p n:ℕ) : Prop := Nat.Prime p ∧ p∣n ∧ ∀ q,Nat.Prime q→q∣n→q≤p
theorem factor_bound (l:List ℕ) (p q:ℕ) (hl:∀ r∈l,Nat.Prime r∧r≤p) (hq:Nat.Prime q) (hd:q∣l.prod) : q≤p := by
  induction l with
  | nil => simp at hd; exact False.elim (hq.ne_one hd)
  | cons r rs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · have hh:=hl r (by simp)
      have e:q=r:=(Nat.dvd_prime hh.1).mp hd |>.resolve_left hq.ne_one
      rw [e]; exact hh.2
    · exact ih (fun r hr=>hl r (by simp [hr])) hd
theorem cert : ∀ j:Fin 88, factors[j.val]!.prod=table[j.val]! ∧ primes[j.val]!∈factors[j.val]! ∧ (∀ r∈factors[j.val]!,Nat.Prime r∧r≤primes[j.val]!) ∧ table[j.val+1]! = table[j.val]!+primes[j.val]! := by decide
theorem largest (j:Fin 88) : IsLargestPrime primes[j.val]! table[j.val]! := by
  have h:=cert j
  refine ⟨(h.2.2.1 _ h.2.1).1,?_,?_⟩
  · rw [←h.1]
    have helper (l:List ℕ) (p:ℕ) (hm:p∈l):p∣l.prod:=by
      induction l with
      | nil => simp at hm
      | cons a l ih =>
        rw [List.prod_cons]
        rcases List.mem_cons.mp hm with he|he
        · rw [he]; exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (ih he) _
    exact helper _ _ h.2.1
  · intro q hq hd; exact factor_bound _ _ _ h.2.2.1 hq (h.1.symm ▸ hd)
theorem prefix_eq (a:ℕ→ℕ) (h0:a 0=2) (hr:∀ n,∃ p,IsLargestPrime p (a n) ∧ a (n+1)=a n+p) : ∀ n,n<89→a n=table[n]! := by
  intro n; induction n with
  | zero => intro _; simpa [table] using h0
  | succ n ih =>
    intro hn
    have hprev:=ih (by omega)
    rcases hr n with ⟨p,hp,he⟩
    let j:Fin 88:=⟨n,by omega⟩
    have hl:=largest j
    change IsLargestPrime primes[n]! table[n]! at hl
    have e:p=primes[n]!:=le_antisymm (hl.2.2 p hp.1 (hprev ▸ hp.2.1)) (hp.2.2 _ hl.1 (hprev.symm ▸ hl.2.1))
    have hc:= (cert j).2.2.2
    change table[n+1]! = table[n]!+primes[n]! at hc
    rw [he,hprev,e,←hc]
theorem answer (a:ℕ→ℕ) (h0:a 0=2) (hr:∀ n,∃ p,IsLargestPrime p (a n) ∧ a (n+1)=a n+p) : a 88=2068 ∧ ∀ n,2026<a n→2068≤a n := by
  have hpre:=prefix_eq a h0 hr
  have h88 : a 88=2068:=by rw [hpre 88 (by decide)]; decide
  refine ⟨h88,?_⟩
  intro n hn
  have mono : Monotone a := monotone_nat_of_le_succ (fun j=>by rcases hr j with ⟨p,_,e⟩; omega)
  by_cases hb:n<88
  · have hsmall : ∀ j:Fin 88,table[j.val]!≤2026 := by decide
    rw [hpre n (by omega)] at hn; exact False.elim (not_lt_of_ge (hsmall ⟨n,hb⟩) hn)
  · have hh:=mono (show 88≤n by omega); omega
#print axioms factor_bound
#print axioms cert
#print axioms largest
#print axioms prefix_eq
#print axioms answer

end LeanMathProofs.Range1801_1850.N1839
