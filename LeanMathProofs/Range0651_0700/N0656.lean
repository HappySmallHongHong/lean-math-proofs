import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019FermatContest.html
Q14. A=0,B=1,C=2,D=3,E=4. Grid rows and columns injective, hence
each is a permutation of five symbols. Fixed cells as source. -/
namespace LeanMathProofs.Range0651_0700.N0656
abbrev Grid := Fin 5 → Fin 5 → Fin 5
def valid (g : Grid) : Prop :=
  (∀ i,Function.Injective (g i)) ∧ (∀ j,Function.Injective (fun i => g i j)) ∧
  g 0 0=0 ∧ g 0 4=4 ∧ g 1 2=2 ∧ g 1 3=0 ∧ g 2 0=4 ∧ g 2 2=1 ∧ g 2 3=2 ∧ g 4 0=1 ∧ g 4 3=3
theorem forced (g : Grid) (hv : valid g) : g 3 1=1 := by
  obtain ⟨hr,hc,h00,h04,h12,h13,h20,h22,h23,h40,h43⟩:=hv
  have h02 : g 0 2=3 := by
    have hn0 : g 0 2≠0 := by
      intro h
      have he : g 0 2=g 0 0 := h.trans h00.symm
      exact (by decide : (2:Fin 5)≠0) (hr 0 he)
    have hn1 : g 0 2≠1 := by
      intro h
      have he : g 0 2=g 2 2 := h.trans h22.symm
      exact (by decide : (0:Fin 5)≠2) (hc 2 he)
    have hn2 : g 0 2≠2 := by
      intro h
      have he : g 0 2=g 1 2 := h.trans h12.symm
      exact (by decide : (0:Fin 5)≠1) (hc 2 he)
    have hn4 : g 0 2≠4 := by
      intro h
      have he : g 0 2=g 0 4 := h.trans h04.symm
      exact (by decide : (2:Fin 5)≠4) (hr 0 he)
    omega
  have h03 : g 0 3=1 := by
    have hn0 : g 0 3≠0 := by
      intro h
      have he : g 0 3=g 0 0 := h.trans h00.symm
      exact (by decide : (3:Fin 5)≠0) (hr 0 he)
    have hn2 : g 0 3≠2 := by
      intro h
      have he : g 0 3=g 2 3 := h.trans h23.symm
      exact (by decide : (0:Fin 5)≠2) (hc 3 he)
    have hn3 : g 0 3≠3 := by
      intro h
      have he : g 0 3=g 4 3 := h.trans h43.symm
      exact (by decide : (0:Fin 5)≠4) (hc 3 he)
    have hn4 : g 0 3≠4 := by
      intro h
      have he : g 0 3=g 0 4 := h.trans h04.symm
      exact (by decide : (3:Fin 5)≠4) (hr 0 he)
    omega
  have h10 : g 1 0=3 := by
    have hn0 : g 1 0≠0 := by
      intro h
      have he : g 1 0=g 0 0 := h.trans h00.symm
      exact (by decide : (1:Fin 5)≠0) (hc 0 he)
    have hn1 : g 1 0≠1 := by
      intro h
      have he : g 1 0=g 4 0 := h.trans h40.symm
      exact (by decide : (1:Fin 5)≠4) (hc 0 he)
    have hn2 : g 1 0≠2 := by
      intro h
      have he : g 1 0=g 1 2 := h.trans h12.symm
      exact (by decide : (0:Fin 5)≠2) (hr 1 he)
    have hn4 : g 1 0≠4 := by
      intro h
      have he : g 1 0=g 2 0 := h.trans h20.symm
      exact (by decide : (1:Fin 5)≠2) (hc 0 he)
    omega
  have h01 : g 0 1=2 := by
    have hn0 : g 0 1≠0 := by
      intro h
      have he : g 0 1=g 0 0 := h.trans h00.symm
      exact (by decide : (1:Fin 5)≠0) (hr 0 he)
    have hn1 : g 0 1≠1 := by
      intro h
      have he : g 0 1=g 0 3 := h.trans h03.symm
      exact (by decide : (1:Fin 5)≠3) (hr 0 he)
    have hn3 : g 0 1≠3 := by
      intro h
      have he : g 0 1=g 0 2 := h.trans h02.symm
      exact (by decide : (1:Fin 5)≠2) (hr 0 he)
    have hn4 : g 0 1≠4 := by
      intro h
      have he : g 0 1=g 0 4 := h.trans h04.symm
      exact (by decide : (1:Fin 5)≠4) (hr 0 he)
    omega
  have h14 : g 1 4=1 := by
    have hn0 : g 1 4≠0 := by
      intro h
      have he : g 1 4=g 1 3 := h.trans h13.symm
      exact (by decide : (4:Fin 5)≠3) (hr 1 he)
    have hn2 : g 1 4≠2 := by
      intro h
      have he : g 1 4=g 1 2 := h.trans h12.symm
      exact (by decide : (4:Fin 5)≠2) (hr 1 he)
    have hn3 : g 1 4≠3 := by
      intro h
      have he : g 1 4=g 1 0 := h.trans h10.symm
      exact (by decide : (4:Fin 5)≠0) (hr 1 he)
    have hn4 : g 1 4≠4 := by
      intro h
      have he : g 1 4=g 0 4 := h.trans h04.symm
      exact (by decide : (1:Fin 5)≠0) (hc 4 he)
    omega
  have h30 : g 3 0=2 := by
    have hn0 : g 3 0≠0 := by
      intro h
      have he : g 3 0=g 0 0 := h.trans h00.symm
      exact (by decide : (3:Fin 5)≠0) (hc 0 he)
    have hn1 : g 3 0≠1 := by
      intro h
      have he : g 3 0=g 4 0 := h.trans h40.symm
      exact (by decide : (3:Fin 5)≠4) (hc 0 he)
    have hn3 : g 3 0≠3 := by
      intro h
      have he : g 3 0=g 1 0 := h.trans h10.symm
      exact (by decide : (3:Fin 5)≠1) (hc 0 he)
    have hn4 : g 3 0≠4 := by
      intro h
      have he : g 3 0=g 2 0 := h.trans h20.symm
      exact (by decide : (3:Fin 5)≠2) (hc 0 he)
    omega
  have h33 : g 3 3=4 := by
    have hn0 : g 3 3≠0 := by
      intro h
      have he : g 3 3=g 1 3 := h.trans h13.symm
      exact (by decide : (3:Fin 5)≠1) (hc 3 he)
    have hn1 : g 3 3≠1 := by
      intro h
      have he : g 3 3=g 0 3 := h.trans h03.symm
      exact (by decide : (3:Fin 5)≠0) (hc 3 he)
    have hn2 : g 3 3≠2 := by
      intro h
      have he : g 3 3=g 2 3 := h.trans h23.symm
      exact (by decide : (3:Fin 5)≠2) (hc 3 he)
    have hn3 : g 3 3≠3 := by
      intro h
      have he : g 3 3=g 4 3 := h.trans h43.symm
      exact (by decide : (3:Fin 5)≠4) (hc 3 he)
    omega
  have h11 : g 1 1=4 := by
    have hn0 : g 1 1≠0 := by
      intro h
      have he : g 1 1=g 1 3 := h.trans h13.symm
      exact (by decide : (1:Fin 5)≠3) (hr 1 he)
    have hn1 : g 1 1≠1 := by
      intro h
      have he : g 1 1=g 1 4 := h.trans h14.symm
      exact (by decide : (1:Fin 5)≠4) (hr 1 he)
    have hn2 : g 1 1≠2 := by
      intro h
      have he : g 1 1=g 1 2 := h.trans h12.symm
      exact (by decide : (1:Fin 5)≠2) (hr 1 he)
    have hn3 : g 1 1≠3 := by
      intro h
      have he : g 1 1=g 1 0 := h.trans h10.symm
      exact (by decide : (1:Fin 5)≠0) (hr 1 he)
    omega
  have h32 : g 3 2=0 := by
    have hn1 : g 3 2≠1 := by
      intro h
      have he : g 3 2=g 2 2 := h.trans h22.symm
      exact (by decide : (3:Fin 5)≠2) (hc 2 he)
    have hn2 : g 3 2≠2 := by
      intro h
      have he : g 3 2=g 1 2 := h.trans h12.symm
      exact (by decide : (3:Fin 5)≠1) (hc 2 he)
    have hn3 : g 3 2≠3 := by
      intro h
      have he : g 3 2=g 0 2 := h.trans h02.symm
      exact (by decide : (3:Fin 5)≠0) (hc 2 he)
    have hn4 : g 3 2≠4 := by
      intro h
      have he : g 3 2=g 3 3 := h.trans h33.symm
      exact (by decide : (2:Fin 5)≠3) (hr 3 he)
    omega
  have h34 : g 3 4=3 := by
    have hn0 : g 3 4≠0 := by
      intro h
      have he : g 3 4=g 3 2 := h.trans h32.symm
      exact (by decide : (4:Fin 5)≠2) (hr 3 he)
    have hn1 : g 3 4≠1 := by
      intro h
      have he : g 3 4=g 1 4 := h.trans h14.symm
      exact (by decide : (3:Fin 5)≠1) (hc 4 he)
    have hn2 : g 3 4≠2 := by
      intro h
      have he : g 3 4=g 3 0 := h.trans h30.symm
      exact (by decide : (4:Fin 5)≠0) (hr 3 he)
    have hn4 : g 3 4≠4 := by
      intro h
      have he : g 3 4=g 0 4 := h.trans h04.symm
      exact (by decide : (3:Fin 5)≠0) (hc 4 he)
    omega
  have h41 : g 4 1=0 := by
    have hn1 : g 4 1≠1 := by
      intro h
      have he : g 4 1=g 4 0 := h.trans h40.symm
      exact (by decide : (1:Fin 5)≠0) (hr 4 he)
    have hn2 : g 4 1≠2 := by
      intro h
      have he : g 4 1=g 0 1 := h.trans h01.symm
      exact (by decide : (4:Fin 5)≠0) (hc 1 he)
    have hn3 : g 4 1≠3 := by
      intro h
      have he : g 4 1=g 4 3 := h.trans h43.symm
      exact (by decide : (1:Fin 5)≠3) (hr 4 he)
    have hn4 : g 4 1≠4 := by
      intro h
      have he : g 4 1=g 1 1 := h.trans h11.symm
      exact (by decide : (4:Fin 5)≠1) (hc 1 he)
    omega
  have h42 : g 4 2=4 := by
    have hn0 : g 4 2≠0 := by
      intro h
      have he : g 4 2=g 3 2 := h.trans h32.symm
      exact (by decide : (4:Fin 5)≠3) (hc 2 he)
    have hn1 : g 4 2≠1 := by
      intro h
      have he : g 4 2=g 2 2 := h.trans h22.symm
      exact (by decide : (4:Fin 5)≠2) (hc 2 he)
    have hn2 : g 4 2≠2 := by
      intro h
      have he : g 4 2=g 1 2 := h.trans h12.symm
      exact (by decide : (4:Fin 5)≠1) (hc 2 he)
    have hn3 : g 4 2≠3 := by
      intro h
      have he : g 4 2=g 4 3 := h.trans h43.symm
      exact (by decide : (2:Fin 5)≠3) (hr 4 he)
    omega
  have h21 : g 2 1=3 := by
    have hn0 : g 2 1≠0 := by
      intro h
      have he : g 2 1=g 4 1 := h.trans h41.symm
      exact (by decide : (2:Fin 5)≠4) (hc 1 he)
    have hn1 : g 2 1≠1 := by
      intro h
      have he : g 2 1=g 2 2 := h.trans h22.symm
      exact (by decide : (1:Fin 5)≠2) (hr 2 he)
    have hn2 : g 2 1≠2 := by
      intro h
      have he : g 2 1=g 2 3 := h.trans h23.symm
      exact (by decide : (1:Fin 5)≠3) (hr 2 he)
    have hn4 : g 2 1≠4 := by
      intro h
      have he : g 2 1=g 2 0 := h.trans h20.symm
      exact (by decide : (1:Fin 5)≠0) (hr 2 he)
    omega
  have h24 : g 2 4=0 := by
    have hn1 : g 2 4≠1 := by
      intro h
      have he : g 2 4=g 2 2 := h.trans h22.symm
      exact (by decide : (4:Fin 5)≠2) (hr 2 he)
    have hn2 : g 2 4≠2 := by
      intro h
      have he : g 2 4=g 2 3 := h.trans h23.symm
      exact (by decide : (4:Fin 5)≠3) (hr 2 he)
    have hn3 : g 2 4≠3 := by
      intro h
      have he : g 2 4=g 3 4 := h.trans h34.symm
      exact (by decide : (2:Fin 5)≠3) (hc 4 he)
    have hn4 : g 2 4≠4 := by
      intro h
      have he : g 2 4=g 0 4 := h.trans h04.symm
      exact (by decide : (2:Fin 5)≠0) (hc 4 he)
    omega
  have h31 : g 3 1=1 := by
    have hn0 : g 3 1≠0 := by
      intro h
      have he : g 3 1=g 3 2 := h.trans h32.symm
      exact (by decide : (1:Fin 5)≠2) (hr 3 he)
    have hn2 : g 3 1≠2 := by
      intro h
      have he : g 3 1=g 0 1 := h.trans h01.symm
      exact (by decide : (3:Fin 5)≠0) (hc 1 he)
    have hn3 : g 3 1≠3 := by
      intro h
      have he : g 3 1=g 3 4 := h.trans h34.symm
      exact (by decide : (1:Fin 5)≠4) (hr 3 he)
    have hn4 : g 3 1≠4 := by
      intro h
      have he : g 3 1=g 3 3 := h.trans h33.symm
      exact (by decide : (1:Fin 5)≠3) (hr 3 he)
    omega
  have h44 : g 4 4=2 := by
    have hn0 : g 4 4≠0 := by
      intro h
      have he : g 4 4=g 4 1 := h.trans h41.symm
      exact (by decide : (4:Fin 5)≠1) (hr 4 he)
    have hn1 : g 4 4≠1 := by
      intro h
      have he : g 4 4=g 4 0 := h.trans h40.symm
      exact (by decide : (4:Fin 5)≠0) (hr 4 he)
    have hn3 : g 4 4≠3 := by
      intro h
      have he : g 4 4=g 4 3 := h.trans h43.symm
      exact (by decide : (4:Fin 5)≠3) (hr 4 he)
    have hn4 : g 4 4≠4 := by
      intro h
      have he : g 4 4=g 0 4 := h.trans h04.symm
      exact (by decide : (4:Fin 5)≠0) (hc 4 he)
    omega
  exact h31
def witness : Grid := fun i j =>
  ![![0,2,3,1,4],![3,4,2,0,1],![4,3,1,2,0],![2,1,0,4,3],![1,0,4,3,2]] i j
theorem attainable : valid witness := by
  unfold valid Function.Injective
  decide
#print axioms forced
#print axioms attainable
end LeanMathProofs.Range0651_0700.N0656
