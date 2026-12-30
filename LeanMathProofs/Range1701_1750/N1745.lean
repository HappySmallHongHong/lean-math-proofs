import Mathlib
namespace LeanMathProofs.Range1701_1750.N1745
/- Ogandzhanyants, Sadov, Kondratieva JCMCC131 (2026), Theorem2.1(i). Projected residue multiplicity after removing zero from Z_(3m), source strong-starter vertex-cover step. -/
def fibres (m r:ℕ) := (Finset.Ico 1 (3*m)).filter (fun x=>x%m=r)
theorem fiber_zero (m:ℕ) (hm:0 < m) : fibres m 0={m,2*m} := by
  ext x
  simp only [fibres,Finset.mem_filter,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hx,hx'⟩,hmod⟩
    have hdecomp:=Nat.mod_add_div x m
    rw [hmod,zero_add] at hdecomp
    have hd : x/m<3 := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hx')
    interval_cases hq:x/m <;> simp_all
    all_goals omega
  · rintro (rfl|rfl) <;> constructor <;> first | omega | simp
theorem fiber_nonzero (m r:ℕ) (hr:0<r) (hrm:r < m) :
    fibres m r={r,r+m,r+2*m} := by
  have hm:0 < m := by omega
  ext x
  simp only [fibres,Finset.mem_filter,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hx,hx'⟩,hmod⟩
    have hd : x/m<3 := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hx')
    have hdecomp:=Nat.mod_add_div x m
    rw [hmod] at hdecomp
    interval_cases hq:x/m <;> simp_all
    all_goals omega
  · rintro (rfl|rfl|rfl) <;> constructor
    · omega
    · exact Nat.mod_eq_of_lt hrm
    · omega
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hrm]
    · omega
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hrm]
theorem zero_count (m:ℕ) (hm:0 < m) : (fibres m 0).card=2 := by
  rw [fiber_zero m hm]
  simp [show m≠2*m by omega]
theorem nonzero_count (m r:ℕ) (hr:0<r) (hrm:r < m) : (fibres m r).card=3 := by
  rw [fiber_nonzero m r hr hrm]
  have h1 : r≠r+m := by omega
  have h2 : r≠r+2*m := by omega
  have h3 : r+m≠r+2*m := by omega
  rw [Finset.card_insert_of_not_mem]
  · rw [Finset.card_insert_of_not_mem]
    · simp
    · simpa using h3
  · simp [h1,h2]
#print axioms fiber_zero
#print axioms fiber_nonzero
#print axioms zero_count
#print axioms nonzero_count
end LeanMathProofs.Range1701_1750.N1745
