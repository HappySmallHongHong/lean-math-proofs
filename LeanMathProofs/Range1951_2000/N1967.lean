import Mathlib.Data.List.Permutation
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1967
open List
/-! HMMT November 2026 Team Q7. All bijective assignments with exactly one strict exceedance. Joint original proof of enumeration bridge and count. -/

def exceeds (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (if i<x then 1 else 0) + exceeds (i+1) xs

def count : ℕ→ℕ→ℕ→List ℕ→ℕ
 | 0,_i,k,l=>if l=[] ∧ k=1 then 1 else 0
 | f+1,i,k,l=>if k>1 then 0 else (l.map fun x=>count f (i+1) (k+(if i<x then 1 else 0)) (l.erase x)).sum

def enum : ℕ→ℕ→ℕ→List ℕ→List (List ℕ)
 | 0,_i,k,l=>if l=[] ∧ k=1 then [[]] else []
 | f+1,i,k,l=>if k>1 then [] else l.flatMap (fun x=>(enum f (i+1) (k+(if i<x then 1 else 0)) (l.erase x)).map (List.cons x))

theorem enum_length (f i k : ℕ) (l : List ℕ) :
  (enum f i k l).length = count f i k l := by
  induction f generalizing i k l with
  | zero => simp [enum,count]; split <;> simp_all
  | succ f ih =>
    simp only [enum,count]
    split
    · rfl
    · simp [List.length_flatMap, ih, Function.comp_def]

theorem enum_mem (f i k : ℕ) (l p : List ℕ) (hl : l.length = f) :
  p ∈ enum f i k l ↔ p.Perm l ∧ k + exceeds i p = 1 := by
  induction f generalizing i k l p with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp hl
    subst l
    cases p <;> simp [enum,exceeds]
  | succ f ih =>
    simp only [enum]
    split
    next hk =>
      simp only [List.not_mem_nil, false_iff, not_and]
      intro _ h
      omega
    next hk =>
      simp only [List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨x,hx,q,hq,rfl⟩
        have he : (l.erase x).length = f := by
          rw [List.length_erase_of_mem hx, hl]
          omega
        have ⟨hp,hk'⟩ := (ih _ _ _ _ he).mp hq
        exact ⟨(hp.cons x).trans (List.perm_cons_erase hx).symm, by simp only [exceeds]; omega⟩
      · rintro ⟨hp,hk'⟩
        cases p with
        | nil =>
          have := hp.length_eq
          simp at this
          omega
        | cons x q =>
          have hx : x ∈ l := hp.mem_iff.mp (by simp)
          have he : (l.erase x).length = f := by
            rw [List.length_erase_of_mem hx, hl]
            omega
          have hq : q.Perm (l.erase x) := (hp.trans (List.perm_cons_erase hx)).cons_inv
          refine ⟨x,hx,q,(ih _ _ _ _ he).mpr ⟨hq,?_⟩,rfl⟩
          simp only [exceeds] at hk'
          omega

theorem enum_nodup (f i k : ℕ) (l : List ℕ) (hl : l.Nodup) :
  (enum f i k l).Nodup := by
  induction f generalizing i k l with
  | zero =>
    simp only [enum]
    split <;> simp
  | succ f ih =>
    simp only [enum]
    split
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro x hx
        apply List.Nodup.map
        · exact fun _ _ h => (List.cons.inj h).2
        · exact ih _ _ _ (hl.erase x)
      · refine hl.imp ?_
        intro a b hab q ha hb
        rcases List.mem_map.1 ha with ⟨u,_,rfl⟩
        rcases List.mem_map.1 hb with ⟨v,_,hv⟩
        exact hab ((List.cons.inj hv).1.symm)

theorem enum_perm_filter (f i k : ℕ) (l : List ℕ) (h : l.length = f) (hl : l.Nodup) :
   (enum f i k l).Perm (l.permutations.filter (fun p => k + exceeds i p = 1)) := by
  apply (List.perm_ext_iff_of_nodup (enum_nodup _ _ _ _ hl) ((List.nodup_permutations l hl).filter _)).mpr
  intro p
  simp [enum_mem f i k l p h,List.mem_permutations]

theorem count_permutations (f i k : ℕ) (l : List ℕ) (h : l.length = f) (hl : l.Nodup) :
    (l.permutations.filter (fun p => k + exceeds i p = 1)).length = count f i k l :=
  (enum_perm_filter f i k l h hl).length_eq.symm.trans (enum_length f i k l)


theorem answer : count 8 0 0 (List.range 8)=247 := by decide
theorem principal : ((List.range 8).permutations.filter (fun p=>exceeds 0 p=1)).length=247 := by
 have h:=count_permutations 8 0 0 (List.range 8) (by simp) List.nodup_range
 simp only [Nat.zero_add] at h
 exact h.trans answer
#print axioms enum_length
#print axioms enum_mem
#print axioms enum_nodup
#print axioms enum_perm_filter
#print axioms count_permutations
#print axioms answer
#print axioms principal
end LeanMathProofs.Range1951_2000.N1967
