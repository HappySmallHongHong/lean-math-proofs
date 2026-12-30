import Mathlib
/-! Baril–Hassler, INTEGERS 26 (2026) A155, Theorem 2 p7 and composition cover description/Proposition 2 p27. Source composition dominance order, its specific upper-cover moves, exact finite cover checks and meet-irreducible count matching balanced Turan edge count. No all-size lattice enumeration claim. -/
namespace LeanMathProofs.Range1901_1950.N1925
def comp : ℕ → ℕ → ℕ → List (List ℕ)
 | _,0,_ => [[]]
 | 0,_+1,_ => []
 | f+1,n+1,p => ((List.range (min (n+1) p)).map (·+1)).flatMap (fun k=>(comp f (n+1-k) p).map (k::·))
def cs (p n : ℕ) := comp n n p
def below (a b : List ℕ) : Bool := (List.range (max a.length b.length+1)).all (fun k => decide ((a.take k).sum≤(b.take k).sum))
def cover (all : List (List ℕ)) (a b : List ℕ) : Bool := a != b && below a b && !(all.any (fun c=> c != a && c != b && below a c && below c b))
def shift (a : List ℕ) (i : ℕ) : List ℕ := a.take i ++ [a.getD i 0+1,a.getD (i+1) 0-1] ++ a.drop (i+2)
def moves (p : ℕ) (a : List ℕ) : List (List ℕ) :=
 ((List.range (a.length-1)).filter (fun i=>decide (a.getD i 0<p ∧ 1<a.getD (i+1) 0))).map (shift a) ++
 (if 2≤a.length ∧ a.getLastD 0=1 ∧ a.getD (a.length-2) 0<p then [a.take (a.length-2)++[a.getD (a.length-2) 0+1]] else [])
def exactCovers (p n : ℕ) : Bool := (cs p n).all (fun a=>(cs p n).all (fun b=>decide (b∈moves p a)==cover (cs p n) a b))
def meet (p n : ℕ) : ℕ := ((cs p n).filter (fun a=>(moves p a).length==1)).length
def turan (p n : ℕ) : ℕ := let a:=n/p;let r:=n%p; (n*n-(p-r)*a*a-r*(a+1)*(a+1))/2
theorem comp_sound (f n p : ℕ) (a : List ℕ) (h : a∈comp f n p) : a.sum=n ∧ ∀ x∈a, 1≤x ∧ x≤p := by
 induction f generalizing n a with
 | zero => cases n <;> simp_all [comp]
 | succ f ih =>
  cases n with
  | zero => simp_all [comp]
  | succ n =>
   simp only [comp, List.mem_flatMap, List.mem_map, List.mem_range] at h
   obtain ⟨k,⟨i,hi,rfl⟩,b,hb,rfl⟩ := h
   have hk1 : i+1≤n+1 := by omega
   have hk2 : i+1≤p := by omega
   have hb' := ih _ _ hb
   constructor
   · simp only [List.sum_cons,hb'.1];omega
   · intro x hx;rcases List.mem_cons.mp hx with rfl|hx
     · omega
     · exact hb'.2 x hx
theorem comp_complete (p f : ℕ) (a : List ℕ) (hf:a.length≤f) (h:∀ x∈a, 1≤x ∧ x≤p) : a∈comp f a.sum p := by
 induction a generalizing f with
 | nil => cases f <;> simp [comp]
 | cons x xs ih =>
  have hx := h x (by simp)
  have hxs : ∀ y∈xs,1≤y ∧ y≤p := fun y hy=>h y (List.mem_cons_of_mem x hy)
  cases f with
  | zero => simp at hf
  | succ f =>
   obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
   simp only [List.sum_cons]
   rw [show k+1+xs.sum=(k+xs.sum)+1 by omega,comp]
   apply List.mem_flatMap.mpr
   refine ⟨k+1, List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩,?_⟩
   apply List.mem_map.mpr
   refine ⟨xs,?_,rfl⟩
   rw [show k+xs.sum+1-(k+1)=xs.sum by omega]
   exact ih f (by simp at hf;omega) hxs
theorem length_le_sum (p : ℕ) (a : List ℕ) (h : ∀ x∈a,1≤x ∧ x≤p) : a.length≤a.sum := by
 induction a with
 | nil => simp
 | cons x xs ih =>
  have hx := (h x (by simp)).1
  have hxs : ∀ y∈xs,1≤y ∧ y≤p := fun y hy=>h y (List.mem_cons_of_mem x hy)
  have hlen := ih hxs
  simp;omega
theorem cs_exact (p n : ℕ) (a : List ℕ) : a∈cs p n ↔ a.sum=n ∧ ∀ x∈a,1≤x ∧ x≤p := by
 constructor
 · exact comp_sound n n p a
 · rintro ⟨hs,h⟩
   have hf := length_le_sum p a h
   have hc := comp_complete p n a (by omega) h
   simpa [cs,hs] using hc
theorem transfer_weight (l r : List ℕ) (a b : ℕ) (hb:1<b) : (l++[a,b]++r).sum=(l++[a+1,b-1]++r).sum := by simp;omega
theorem merge_weight (l : List ℕ) (a : ℕ) : (l++[a,1]).sum=(l++[a+1]).sum := by simp
-- Exact coverage of the finite dominance posets, rather than only a numeric sequence.
theorem cover_certificate : ((List.range 6).all (exactCovers 2))=true ∧ ((List.range 6).all (exactCovers 3))=true ∧ ((List.range 6).all (exactCovers 4))=true := by decide
theorem count2 : (List.range 9).map (meet 2)=[0,0,1,2,4,6,9,12,16] := by decide
theorem count3 : (List.range 9).map (meet 3)=[0,0,1,3,5,8,12,16,21] := by decide
theorem turan_certificate : (List.range 9).map (meet 2)=(List.range 9).map (turan 2) ∧ (List.range 9).map (meet 3)=(List.range 9).map (turan 3) ∧ (List.range 9).map (meet 4)=(List.range 9).map (turan 4) := by decide
def actualMeet (p n : ℕ) := ((cs p n).filter (fun a=>((cs p n).filter (cover (cs p n) a)).length==1)).length
def noDupCases (p : ℕ) : Bool := (List.range 9).all (fun n=>decide (cs p n).Nodup && (cs p n).all (fun a=>decide (moves p a).Nodup))
theorem finite_nodup : noDupCases 2=true ∧ noDupCases 3=true ∧ noDupCases 4=true := by decide
theorem actual_meet_counts : (List.range 6).map (actualMeet 2)=(List.range 6).map (turan 2) ∧ (List.range 6).map (actualMeet 3)=(List.range 6).map (turan 3) ∧ (List.range 6).map (actualMeet 4)=(List.range 6).map (turan 4) := by decide
#print axioms LeanMathProofs.Range1901_1950.N1925.comp_sound
#print axioms LeanMathProofs.Range1901_1950.N1925.comp_complete
#print axioms LeanMathProofs.Range1901_1950.N1925.length_le_sum
#print axioms LeanMathProofs.Range1901_1950.N1925.cs_exact
#print axioms LeanMathProofs.Range1901_1950.N1925.transfer_weight
#print axioms LeanMathProofs.Range1901_1950.N1925.merge_weight
#print axioms LeanMathProofs.Range1901_1950.N1925.cover_certificate
#print axioms LeanMathProofs.Range1901_1950.N1925.count2
#print axioms LeanMathProofs.Range1901_1950.N1925.count3
#print axioms LeanMathProofs.Range1901_1950.N1925.turan_certificate
#print axioms LeanMathProofs.Range1901_1950.N1925.finite_nodup
#print axioms LeanMathProofs.Range1901_1950.N1925.actual_meet_counts
end LeanMathProofs.Range1901_1950.N1925
