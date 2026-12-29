import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0754
def outputs (a b c : ℕ) := [a,b,c,a+b,b+c,a+2*b+c]
def legal (a b c : ℕ) : Prop :=
  (outputs a b c).Nodup ∧ a+2*b+c<10
def listed : List (ℕ×ℕ×ℕ) :=
  [(2,1,4),(4,1,2),(2,1,5),(5,1,2),(1,2,4),(4,2,1),(1,3,2),(2,3,1)]
theorem classification (a b c : Fin 10) :
    legal a.val b.val c.val ↔ (a.val,b.val,c.val)∈listed := by
  have h : ∀ a b c : Fin 10, legal a.val b.val c.val ↔ (a.val,b.val,c.val)∈listed := by
    unfold legal outputs listed
    decide +kernel
  exact h a b c
theorem six_digit_classification (a b c d e f : ℕ) (ha : a<10) (hb : b<10) (hc : c<10)
    (h : a+b=d) (h' : b+c=e) (h'' : d+e=f) :
    ([a,b,c,d,e,f].Nodup ∧ f<10) ↔ (a,b,c)∈listed := by
  have hd : d=a+b := h.symm
  have he : e=b+c := h'.symm
  have hf : f=a+2*b+c := by omega
  rw [hd,he,hf]
  exact classification ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
#print axioms classification
#print axioms six_digit_classification
end LeanMathProofs.Range0751_0800.N0754
