import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1964
open BigOperators

/-! HMMT Nov 2026 Team Q1: finite power relation and both projections nonunique. -/
def rel (j s:ℕ):Bool := (List.range 6).any fun e=>2≤e && s^e==j
def js (s:ℕ) : List ℕ := (List.range 51).filter fun j=>2≤j && rel j s
def ss (j:ℕ) : List ℕ := (List.range 51).filter fun s=>2≤s && rel j s
theorem exponent_bound (j s e:ℕ) (hs:2≤s) (hj:j≤50) (he:j=s^e) : e≤5 := by
 by_contra h
 have hl:6≤e := by omega
 have hp:2^6≤s^e := le_trans (Nat.pow_le_pow_left hs 6) (Nat.pow_le_pow_right (by omega) hl)
 omega
theorem relation_exact (j s:ℕ) (hs:2≤s) (hj:j≤50) : rel j s=true ↔ ∃ e:ℕ,2≤e ∧ j=s^e := by
 simp only [rel,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
 constructor
 · rintro ⟨e,_,he,h⟩;exact ⟨e,he,h.symm⟩
 · rintro ⟨e,he,h⟩;exact ⟨e,by have := exponent_bound j s e hs hj h;omega,he,h.symm⟩
def candidates : List (ℕ×ℕ) := (List.range 51).flatMap fun j=>(ss j).filterMap fun s=>if 1<(ss j).length ∧ 1<(js s).length then some (j,s) else none
theorem exact_candidates : candidates=[(16,2)] := by decide
theorem answer : candidates.map (fun (j,s)=>j+s)=[18] := by rw [exact_candidates];rfl

theorem js_spec (s j:ℕ) : j∈js s ↔ j≤50∧2≤j∧rel j s=true := by
 simp [js,List.mem_filter,List.mem_range,Bool.and_eq_true];omega
theorem ss_spec (j s:ℕ) : s∈ss j ↔ s≤50∧2≤s∧rel j s=true := by
 simp [ss,List.mem_filter,List.mem_range,Bool.and_eq_true];omega
theorem candidates_spec (j s:ℕ) : (j,s)∈candidates ↔ j≤50∧s∈ss j∧1<(ss j).length∧1<(js s).length := by
 simp only [candidates,List.mem_flatMap,List.mem_filterMap,List.mem_range]
 constructor
 · rintro ⟨a,ha,b,hb,h⟩
   split at h
   · rename_i hh;cases h;exact ⟨by omega,hb,hh⟩
   · contradiction
 · rintro ⟨hj,hs,hs',hj'⟩
   refine ⟨j,by omega,s,hs,?_⟩;simp [hs',hj']
theorem unique_ambiguity (j s:ℕ) (h:j≤50) (hs:s∈ss j) (ha:1<(ss j).length) (hb:1<(js s).length) : j=16∧s=2 := by
 have hm:=(candidates_spec j s).2 ⟨h,hs,ha,hb⟩
 rw [exact_candidates] at hm
 simpa using hm

#print axioms exponent_bound
#print axioms relation_exact
#print axioms exact_candidates
#print axioms answer
#print axioms js_spec
#print axioms ss_spec
#print axioms candidates_spec
#print axioms unique_ambiguity
end LeanMathProofs.Range1951_2000.N1964
