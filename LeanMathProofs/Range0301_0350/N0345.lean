import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# CIMC 2025 A6
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CIMC.html
Determine how many integers n∈[1,2025] are floor(2x)+floor(3x)+
floor(5x)+floor(7x) for a real x>0. Integer shifts add 17. On [0,1)
the sum lies in [0,13]; rational witnesses show each residue is attained
in (0,1). Thus the exact attainable criterion is n mod 17≤13.
-/
namespace LeanMathProofs.Range0301_0350.N0345
noncomputable def floorSum (x : ℝ) : ℤ :=
  ⌊2*x⌋+⌊3*x⌋+⌊5*x⌋+⌊7*x⌋

theorem period (u : ℝ) (k : ℤ) :
    floorSum (u+(k:ℝ))=floorSum u+17*k := by
  unfold floorSum
  have h2 : 2*(u+(k:ℝ))=2*u+((2*k:ℤ):ℝ) := by push_cast; ring
  have h3 : 3*(u+(k:ℝ))=3*u+((3*k:ℤ):ℝ) := by push_cast; ring
  have h5 : 5*(u+(k:ℝ))=5*u+((5*k:ℤ):ℝ) := by push_cast; ring
  have h7 : 7*(u+(k:ℝ))=7*u+((7*k:ℤ):ℝ) := by push_cast; ring
  simp only [h2,h3,h5,h7,Int.floor_add_intCast]
  omega

theorem fractional_bounds (u : ℝ) (h0 : 0≤u) (h1 : u<1) :
    0≤floorSum u ∧ floorSum u≤13 := by
  have h2 : 0≤⌊2*u⌋ := Int.floor_nonneg.mpr (by positivity)
  have h3 : 0≤⌊3*u⌋ := Int.floor_nonneg.mpr (by positivity)
  have h5 : 0≤⌊5*u⌋ := Int.floor_nonneg.mpr (by positivity)
  have h7 : 0≤⌊7*u⌋ := Int.floor_nonneg.mpr (by positivity)
  have h2' : ⌊2*u⌋<2 := Int.floor_lt.mpr (by norm_num; linarith)
  have h3' : ⌊3*u⌋<3 := Int.floor_lt.mpr (by norm_num; linarith)
  have h5' : ⌊5*u⌋<5 := Int.floor_lt.mpr (by norm_num; linarith)
  have h7' : ⌊7*u⌋<7 := Int.floor_lt.mpr (by norm_num; linarith)
  unfold floorSum
  omega

theorem fractional_witness (r : ℤ) (h0 : 0≤r) (h13 : r≤13) :
    ∃ u : ℝ, 0<u ∧ u<1 ∧ floorSum u=r := by
  interval_cases r
  · refine ⟨1/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(1/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(1/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(1/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(1/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨30/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(30/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(30/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(30/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(30/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨42/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(42/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(42/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(42/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(42/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨60/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(60/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(60/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(60/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(60/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨70/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(70/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(70/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(70/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(70/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨84/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(84/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(84/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(84/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(84/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨90/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(90/210:ℝ)⌋=0 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(90/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(90/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(90/210:ℝ)⌋=3 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨105/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(105/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(105/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(105/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(105/210:ℝ)⌋=3 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨120/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(120/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(120/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(120/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(120/210:ℝ)⌋=4 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨126/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(126/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(126/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(126/210:ℝ)⌋=3 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(126/210:ℝ)⌋=4 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨140/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(140/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(140/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(140/210:ℝ)⌋=3 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(140/210:ℝ)⌋=4 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨150/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(150/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(150/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(150/210:ℝ)⌋=3 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(150/210:ℝ)⌋=5 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨168/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(168/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(168/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(168/210:ℝ)⌋=4 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(168/210:ℝ)⌋=5 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num
  · refine ⟨180/210,by norm_num,by norm_num,?_⟩
    unfold floorSum
    have h2 : ⌊2*(180/210:ℝ)⌋=1 := Int.floor_eq_iff.mpr (by norm_num)
    have h3 : ⌊3*(180/210:ℝ)⌋=2 := Int.floor_eq_iff.mpr (by norm_num)
    have h5 : ⌊5*(180/210:ℝ)⌋=4 := Int.floor_eq_iff.mpr (by norm_num)
    have h7 : ⌊7*(180/210:ℝ)⌋=6 := Int.floor_eq_iff.mpr (by norm_num)
    rw [h2,h3,h5,h7]
    norm_num

theorem reachable_iff (n : ℤ) (hn : 0<n) :
    (∃ x : ℝ, 0<x ∧ floorSum x=n) ↔ n%17≤13 := by
  constructor
  · rintro ⟨x,hx,he⟩
    let k : ℤ := ⌊x⌋
    let u : ℝ := x-(k:ℝ)
    have hu0 : 0≤u := by change 0≤Int.fract x; exact Int.fract_nonneg x
    have hu1 : u<1 := by change Int.fract x<1; exact Int.fract_lt_one x
    have hx' : x=u+(k:ℝ) := by dsimp [u]; ring
    rw [hx',period] at he
    have hb := fractional_bounds u hu0 hu1
    omega
  · intro hmod
    obtain ⟨u,hu,hu',huf⟩ := fractional_witness (n%17) (by omega) hmod
    have hk : 0≤n/17 := by omega
    refine ⟨u+((n/17:ℤ):ℝ),by positivity,?_⟩
    rw [period,huf]
    omega

def qualifying : Finset ℤ := (Finset.Icc 1 2025).filter fun n => n%17≤13
theorem qualifying_spec (n : ℤ) :
    n∈qualifying ↔ 1≤n ∧ n≤2025 ∧ ∃ x : ℝ, 0<x ∧ floorSum x=n := by
  simp only [qualifying,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1,h2⟩,hm⟩
    exact ⟨h1,h2,(reachable_iff n (by omega)).mpr hm⟩
  · rintro ⟨h1,h2,hx⟩
    exact ⟨⟨h1,h2⟩,(reachable_iff n (by omega)).mp hx⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem count : qualifying.card=1668 := by decide
#print axioms period
#print axioms fractional_bounds
#print axioms fractional_witness
#print axioms reachable_iff
#print axioms qualifying_spec
#print axioms count
end LeanMathProofs.Range0301_0350.N0345
