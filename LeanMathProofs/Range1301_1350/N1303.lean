import Mathlib.Tactic
/-! On edge irregularity strength of graphs, AMC 243 (2014),
vertex labels 1..k, weights on edges are endpoint sums,
all edge weights distinct. Paths with n+1 vertices. -/
namespace LeanMathProofs.Range1301_1350.N1303
def edgeWeight {n k : ℕ} (f : Fin (n+1) → Fin k) (i : Fin n) : ℕ :=
  (f i.castSucc).val+1+(f i.succ).val+1
def Irregular {n k : ℕ} (f : Fin (n+1) → Fin k) : Prop :=
  Function.Injective (edgeWeight f)
instance {n k : ℕ} (f : Fin (n+1) → Fin k) : Decidable (Irregular f) := by
  unfold Irregular Function.Injective; infer_instance

theorem edge_count_bound {n k : ℕ} (hk : 0<k)
    {f : Fin (n+1) → Fin k} (hf : Irregular f) : n≤2*k-1 := by
  let g : Fin n → Fin (2*k-1) := fun i =>
    ⟨edgeWeight f i-2, by
      unfold edgeWeight
      have h₁ := (f i.castSucc).isLt
      have h₂ := (f i.succ).isLt
      omega⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h := congrArg Fin.val hij
    change edgeWeight f i-2=edgeWeight f j-2 at h
    apply hf
    unfold edgeWeight at h ⊢
    omega
  simpa using Fintype.card_le_of_injective g hg

theorem path4_model : Irregular (![0,0,1,1] : Fin 4 → Fin 2) := by decide
theorem path5_model : Irregular (![0,0,1,1,2] : Fin 5 → Fin 3) := by decide
theorem path5_no_two : ∀ f : Fin 5 → Fin 2, ¬ Irregular (n:=4) f := by decide
#print axioms edge_count_bound
#print axioms path4_model
#print axioms path5_model
#print axioms path5_no_two
end LeanMathProofs.Range1301_1350.N1303
