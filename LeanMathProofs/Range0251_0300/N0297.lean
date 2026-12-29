import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0251_0300.N0297
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
def nbr (x : V) : Finset V := Finset.univ.filter (R x)
def excluded (x y : V) : Finset V := (nbr R x).erase y
variable (symm : ∀ x y, R x y → R y x)
variable (triangle : ∀ x y z, R x y → R x z → R y z → False)
variable (two : ∀ x y, x≠y → ¬R x y →
  ∃ u v : V, u≠v ∧ R x u ∧ R y u ∧ R x v ∧ R y v ∧
  ∀ w, R x w → R y w → w=u∨w=v)
include symm triangle two
private theorem edge_le (x y : V) (hxy : R x y) :
    (excluded R x y).card ≤ (excluded R y x).card := by
  classical
  have hpartner : ∀ z ∈ excluded R x y, ∃ w ∈ excluded R y x, R z w := by
    intro z hz
    have hz' := Finset.mem_erase.mp hz
    have hxz : R x z := (Finset.mem_filter.mp hz'.2).2
    have hn : ¬R z y := fun hzy => triangle x y z hxy hxz (symm z y hzy)
    obtain ⟨u,v,huv,hzu,hyu,hzv,hyv,hall⟩ := two z y hz'.1 hn
    by_cases hux : u=x
    · refine ⟨v,Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyv⟩⟩,hzv⟩
      intro hvx
      exact huv (hux.trans hvx.symm)
    · exact ⟨u,Finset.mem_erase.mpr ⟨hux,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyu⟩⟩,hzu⟩
  let f : V → V := fun z => if hz : z∈excluded R x y then Classical.choose (hpartner z hz) else x
  have hf : ∀ z ∈ excluded R x y, f z∈excluded R y x ∧ R z (f z) := by
    intro z hz
    simpa [f,hz] using Classical.choose_spec (hpartner z hz)
  apply Finset.card_le_card_of_injOn f (fun z hz => (hf z hz).1)
  intro z hz t ht he
  have hzw := hf z hz
  have htw := hf t ht
  rw [←he] at htw
  have hw' := Finset.mem_erase.mp hzw.1
  have hyw : R y (f z) := (Finset.mem_filter.mp hw'.2).2
  have hxn : ¬R x (f z) := fun hn => triangle y x (f z) (symm x y hxy) hyw hn
  obtain ⟨u,v,huv,hxu,hwu,hxv,hwv,hall⟩ := two x (f z) hw'.1.symm hxn
  have hyuv := hall y hxy (symm _ _ hyw)
  have hzuv := hall z (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2 (symm _ _ hzw.2)
  have htuv := hall t (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2 (symm _ _ htw.2)
  have hzy := (Finset.mem_erase.mp hz).1
  have hty := (Finset.mem_erase.mp ht).1
  rcases hyuv with hy|hy <;> rcases hzuv with hzv|hzv <;> rcases htuv with htv|htv <;>
    subst_vars <;> simp_all
private theorem equal_adjacent (x y : V) (hxy : R x y) :
    (nbr R x).card=(nbr R y).card := by
  have h1:=edge_le R symm triangle two x y hxy
  have h2:=edge_le R symm triangle two y x (symm x y hxy)
  unfold excluded at h1 h2
  have hy : y∈nbr R x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩
  have hx : x∈nbr R y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,symm x y hxy⟩
  rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx] at h1 h2
  have hpos : 0<(nbr R x).card := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩⟩
  have hpos' : 0<(nbr R y).card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,symm x y hxy⟩⟩
  omega

theorem regular (x y : V) : (nbr R x).card=(nbr R y).card := by
  by_cases hxy:x=y
  · subst y; rfl
  by_cases hadj:R x y
  · exact equal_adjacent R symm triangle two x y hadj
  · obtain ⟨u,v,huv,hxu,hyu,_,_,_⟩ := two x y hxy hadj
    exact (equal_adjacent R symm triangle two x u hxu).trans
      (equal_adjacent R symm triangle two y u hyu).symm
end LeanMathProofs.Range0251_0300.N0297
#print axioms LeanMathProofs.Range0251_0300.N0297.regular
