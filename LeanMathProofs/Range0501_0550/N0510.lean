import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0510
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem residues :
    ∀ a : Fin 1000, a.val^2%1000=444 ↔ a.val=38∨a.val=462∨a.val=538∨a.val=962 := by decide
private theorem no16 : ∀ a : Fin 16, a.val^2%16≠12 := by decide
theorem all_roots (n : ℕ) :
    n^2%1000=444 ↔ n%1000=38∨n%1000=462∨n%1000=538∨n%1000=962 := by
  let a : Fin 1000:=⟨n%1000,Nat.mod_lt _ (by decide)⟩
  have he : Nat.ModEq 1000 n a.val := by simp [Nat.ModEq,a]
  have hh := he.pow 2
  change n^2%1000=a.val^2%1000 at hh
  rw [hh]
  exact residues a
theorem solution :
    38^2%1000=444∧
    (∀ n : ℕ, 0<n → n^2%1000=444 → 38≤n)∧
    (∀ n : ℕ, n^2%10000≠4444) := by
  refine ⟨by decide,?_,?_⟩
  · intro n hn h
    have hh := (all_roots n).mp h
    have hle := Nat.mod_le n 1000
    omega
  · intro n h
    have he : n^2%16=12 := by omega
    let a : Fin 16:=⟨n%16,Nat.mod_lt _ (by decide)⟩
    have hmod : Nat.ModEq 16 n a.val := by simp [Nat.ModEq,a]
    have hh := hmod.pow 2
    change n^2%16=a.val^2%16 at hh
    exact no16 a (by rw [←hh]; exact he)
#print axioms all_roots
#print axioms solution
end LeanMathProofs.Range0501_0550.N0510
