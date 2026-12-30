import Mathlib.Tactic
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1972
open BigOperators

/-! UKMT MOG 2026 Q3(a), exact independent labeled-box distributions of two colors. Q3(b) not claimed. -/
def two (n:ℕ) := (List.range (n+1)).map fun a=>(a,n-a)
def three (n:ℕ) := ((List.range (n+1)).flatMap fun a=> (List.range (n+1)).filterMap fun b=>if a+b≤n ∧ (a=0∨b=0∨a+b=n) then some (a,b,n-a-b) else none)
theorem two_spec (n a b:ℕ) : (a,b)∈two n ↔ a+b=n := by
 simp only [two,List.mem_map,List.mem_range,Prod.mk.injEq];constructor
 · rintro ⟨x,hx,rfl,rfl⟩;omega
 · intro h;exact ⟨a,by omega,rfl,by omega⟩
theorem three_spec (n a b c:ℕ) : (a,b,c)∈three n ↔ a+b+c=n∧(a=0∨b=0∨c=0) := by
 simp only [three,List.mem_flatMap,List.mem_filterMap,List.mem_range]
 constructor
 · rintro ⟨x,hx,y,hy,h⟩
   split at h
   · rename_i hh;cases h;omega
   · contradiction
 · intro h;refine ⟨a,by omega,b,by omega,?_⟩;simp [show a+b≤n from by omega,show a=0∨b=0∨a+b=n from by omega,show n-a-b=c from by omega]
theorem counts : (two 3).length*(two 4).length=20 ∧ (three 3).length*(three 4).length=108 := by decide
theorem distinct : (two 3).Nodup ∧ (two 4).Nodup ∧ (three 3).Nodup ∧ (three 4).Nodup := by decide
#print axioms two_spec
#print axioms three_spec
#print axioms counts
#print axioms distinct
end LeanMathProofs.Range1951_2000.N1972
