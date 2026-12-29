import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0509
def f (n : ℕ) :=
    let a:=n/100
    let b:=n/10%10
    let c:=n%10
    a+b+c+a*b+b*c+c*a+a*b*c
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem finiteCheck :
    ∀ n : Fin 1000, 100≤n.val → (f n.val=n.val ↔ n.val%100=99) := by
  unfold f
  decide
theorem solution :
    f 625=125∧625/f 625=5∧
    ∀ n : ℕ, 100≤n→n<1000→(f n=n ↔ n%100=99) :=
    ⟨by decide,by decide,fun n hn hn' => finiteCheck ⟨n,hn'⟩ hn⟩
#print axioms solution
end LeanMathProofs.Range0501_0550.N0509
