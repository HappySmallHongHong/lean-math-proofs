import Mathlib
namespace LeanMathProofs.Corrections.C0064
/- Oo, Klamsakul, Songsuwan, Kaemawichanurat, JCMCC131 (2026), Thm2.1.
The printed generating function counts five factors for the 2×4 grid, but
the definition on p410 counts distinct vertex sets admitting a factor.
Encode edges in order: four rungs 0–3, three top edges 4–6, bottom 7–9. -/
def bit (m i : ℕ) : ℕ := if m.testBit i then 1 else 0
def deg (m v:ℕ) : ℕ :=
  match v with
  | 0=>bit m 0+bit m 4
  | 1=>bit m 1+bit m 4+bit m 5
  | 2=>bit m 2+bit m 5+bit m 6
  | 3=>bit m 3+bit m 6
  | 4=>bit m 0+bit m 7
  | 5=>bit m 1+bit m 7+bit m 8
  | 6=>bit m 2+bit m 8+bit m 9
  | _=>bit m 3+bit m 9
def nb (v:ℕ) : List ℕ := match v with
  | 0=>[1,4] | 1=>[0,2,5] | 2=>[1,3,6] | 3=>[2,7]
  | 4=>[0,5] | 5=>[1,4,6] | 6=>[2,5,7] | _=>[3,6]
def selected (m v:ℕ) : Bool := deg m v==2
def factor (m:ℕ) : Bool :=
  (List.range 8).all (fun v => (deg m v==0 || selected m v) &&
    (selected m v || (nb v).any (selected m)))
def support (m:ℕ) : ℕ :=
  ((List.range 8).map (fun v=>if selected m v then 2^v else 0)).sum
def listed (m:ℕ) : Bool := m==294 || m==437 || m==735 || m==874 || m==1017
def block (b:ℕ) : Bool := (List.range 16).all (fun k=>factor (16*b+k)==listed (16*b+k))
theorem block_exact (b:ℕ) (hb:b<64) : block b=true := by
  interval_cases b <;> decide
theorem all_masks_exact (m:ℕ) (hm:m<1024) : factor m=listed m := by
  have h := List.all_eq_true.mp (block_exact (m/16) (by omega)) (m%16) (List.mem_range.mpr (by omega))
  change (factor (16*(m/16)+m%16)==listed (16*(m/16)+m%16))=true at h
  have he : 16*(m/16)+m%16=m := by omega
  rw [he] at h
  exact beq_iff_eq.mp h
theorem five_factors : [294,437,735,874,1017].filter factor = [294,437,735,874,1017] := by decide
theorem supports_five : [294,437,735,874,1017].map support = [102,119,255,238,255] := by decide
theorem distinct_sets :
    ([294,437,735,874,1017].map support).eraseDups.length=4 := by decide
theorem exact_supports (s:ℕ) :
    (∃ m<1024, factor m=true ∧ support m=s) ↔ s=102 ∨ s=119 ∨ s=238 ∨ s=255 := by
  constructor
  · rintro ⟨m,hm,hf,rfl⟩
    rw [all_masks_exact m hm] at hf
    simp [listed] at hf
    have hh : m=294 ∨ m=437 ∨ m=735 ∨ m=874 ∨ m=1017 := by simpa [or_assoc] using hf
    rcases hh with h|h|h|h|h <;> subst m <;> decide
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨294,by decide,by decide,by decide⟩
    · exact ⟨437,by decide,by decide,by decide⟩
    · exact ⟨874,by decide,by decide,by decide⟩
    · exact ⟨735,by decide,by decide,by decide⟩
theorem duplicated_full_set : 735≠1017 ∧ factor 735=true ∧ factor 1017=true ∧ support 735=255 ∧ support 1017=255 := by decide
theorem printed_coefficient_four : (1:ℕ)+3+1=5 ∧ ([294,437,735,874,1017].map support).eraseDups.length≠5 := by decide
#print axioms printed_coefficient_four
#print axioms block_exact
#print axioms all_masks_exact
#print axioms five_factors
#print axioms supports_five
#print axioms distinct_sets
#print axioms exact_supports
#print axioms duplicated_full_set
end LeanMathProofs.Corrections.C0064
