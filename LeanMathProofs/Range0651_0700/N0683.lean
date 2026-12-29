import Mathlib.Tactic
import Mathlib.Data.Fin.Rev
/- Abdellaoui, Mebarki, Dahmani and Sarikaya, MIA 27 (2024), Theorem 6,
   p.177, https://files.ele-math.com/articles/mia-27-13.pdf#page=5.
   The proof generalizes the reversal involution and two interval bounds;
   `solution` recovers the exact central and endpoint bounds. -/
namespace LeanMathProofs.Range0651_0700.N0683
open Finset
open scoped BigOperators
private theorem core {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (he : ∀ i, e (e i)=i) (a p : ι→ℝ) (l u : ℝ)
    (hp : ∀ i, 0≤p i+p (e i))
    (hbal : (∑ i,a i*p i) = ∑ i,a i*p (e i))
    (hlo : ∀ i,l≤(a i+a (e i))/2) (hhi : ∀ i,(a i+a (e i))/2≤u) :
    l*(∑ i,p i) ≤ (∑ i,a i*p i) ∧ (∑ i,a i*p i) ≤ u*(∑ i,p i) := by
  have hP : (∑ i,p (e i)) = ∑ i,p i := Equiv.sum_comp e p
  have hAP : (∑ i,a (e i)*p (e i)) = ∑ i,a i*p i := Equiv.sum_comp e (fun i=>a i*p i)
  have hcross : (∑ i,a (e i)*p i) = ∑ i,a i*p (e i) := by
    have h := Equiv.sum_comp e (fun i=>a (e i)*p i)
    simpa [he] using h.symm
  have hlow : (∑ i,l*(p i+p (e i))) ≤ ∑ i,((a i+a (e i))/2)*(p i+p (e i)) :=
    sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hlo i) (hp i))
  have hhigh : (∑ i,((a i+a (e i))/2)*(p i+p (e i))) ≤ ∑ i,u*(p i+p (e i)) :=
    sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hhi i) (hp i))
  have H : (∑ i,((a i+a (e i))/2)*(p i+p (e i))) = 2*(∑ i,a i*p i) := by
    calc
      _ = (∑ i,(a i*p i+a i*p (e i)+a (e i)*p i+a (e i)*p (e i))/2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [←sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, hAP,hcross,←hbal]
        ring
  rw [H, ←mul_sum, sum_add_distrib,hP] at hlow hhigh
  constructor <;> linarith

theorem solution (n : ℕ) (a p : Fin (n+1)→ℝ)
    (hp : ∀ i,0≤p i+p i.rev)
    (hbal : (∑ i,a i*p i) = ∑ i,a i*p i.rev) :
    let s : Fin (n+1) := ⟨n/2,by omega⟩
    let l := (a s+a s.rev)/2
    let u := (a 0+a (0:Fin (n+1)).rev)/2
    ((∀ i,l≤(a i+a i.rev)/2 ∧ (a i+a i.rev)/2≤u) →
      l*(∑ i,p i) ≤ (∑ i,a i*p i) ∧ (∑ i,a i*p i) ≤ u*(∑ i,p i)) ∧
    ((∀ i,u≤(a i+a i.rev)/2 ∧ (a i+a i.rev)/2≤l) →
      u*(∑ i,p i) ≤ (∑ i,a i*p i) ∧ (∑ i,a i*p i) ≤ l*(∑ i,p i)) := by
  dsimp
  constructor
  · intro h
    exact core Fin.revPerm Fin.rev_rev a p _ _ hp hbal (fun i=>(h i).1) (fun i=>(h i).2)
  · intro h
    exact core Fin.revPerm Fin.rev_rev a p _ _ hp hbal (fun i=>(h i).1) (fun i=>(h i).2)
#print axioms solution
end LeanMathProofs.Range0651_0700.N0683
