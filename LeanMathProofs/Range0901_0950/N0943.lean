import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
/-! CEMC Fryer 2015 Q4(c). The three allowed hex lattice directions,
in axial coordinates, are (1,0), (0,1), (-1,1).
Different words are distinct paths, equal endpoints are the same hexagon. -/
namespace LeanMathProofs.Range0901_0950.N0943
def paths : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => ([0,1,2] : List (Fin 3)).flatMap fun d => (paths n).map (d :: ·)

theorem paths_exact (n : ℕ) (w : List (Fin 3)) : w∈paths n ↔ w.length=n := by
  induction n generalizing w with
  | zero => cases w <;> simp [paths]
  | succ n ih =>
    cases w with
    | nil => simp [paths]
    | cons a w =>
      have ha : a=0 ∨ a=1 ∨ a=2 := by omega
      simp [paths,ih]
      tauto

def endpoint : List (Fin 3) → ℤ × ℤ
  | [] => (0,0)
  | d::w =>
    let (x,y) := endpoint w
    if d=0 then (x+1,y) else if d=1 then (x,y+1) else (x-1,y+1)

def endpoints := (paths 5).map endpoint
def qualified := endpoints.eraseDups.filter fun p => endpoints.count p≥20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem answer : qualified.length=6 ∧ (paths 5).Nodup := by decide
#print axioms paths_exact
#print axioms answer
end LeanMathProofs.Range0901_0950.N0943
