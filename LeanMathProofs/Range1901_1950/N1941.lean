import Mathlib

/- OjalaUniformCyclicBits — Ojala/Pietikainen/Maenpaa 2002 Section2, Eq rotation invariant uniform operator U and LBPriu2
Pure abstract Fin8 cyclic binary words, wrap transitions, rotation invariant riu2 labels, 58 of 256 uniform words and all ten labels; distinct words equal ones count but distinct transitions. No imagery or operational use.
https://dev.ipol.im/~reyotero/bib/bib_all/2002_Ojala_Pietakainen_multiresolution_texture_classification.pdf -/
namespace LeanMathProofs.Range1901_1950.N1941
def U (w : Fin 8 → Bool) : ℕ := (Finset.univ.filter fun i => w i ≠ w (i+1)).card
def ones (w : Fin 8 → Bool) : ℕ := (Finset.univ.filter fun i => w i=true).card
def riu (w : Fin 8 → Bool) := if U w ≤ 2 then ones w else 9
def word (n : Fin 256) : Fin 8 → Bool := fun i => n.val.testBit i.val
theorem uniform_count : (Finset.univ.filter fun n : Fin 256 => U (word n) ≤ 2).card = 58 := by decide
theorem actual_same_count : ones (word 3)=ones (word 5) ∧ U (word 3)=2 ∧ U (word 5)=4 ∧ riu (word 3)=2 ∧ riu (word 5)=9 := by decide
theorem all_labels : ∀ j : Fin 10, ∃ n : Fin 256, riu (word n)=j.val := by
  intro j
  fin_cases j
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨7,by decide⟩
  · exact ⟨15,by decide⟩
  · exact ⟨31,by decide⟩
  · exact ⟨63,by decide⟩
  · exact ⟨127,by decide⟩
  · exact ⟨255,by decide⟩
  · exact ⟨5,by decide⟩
theorem rotate (w : Fin 8 → Bool) :
    U (fun i => w (i+1))=U w ∧ ones (fun i => w (i+1))=ones w := by
  constructor
  · unfold U
    rw [← Finset.card_map (f := (Equiv.addRight (1:Fin 8)).toEmbedding)]
    congr 1
    ext i
    simp [Equiv.addRight]
  · unfold ones
    rw [← Finset.card_map (f := (Equiv.addRight (1:Fin 8)).toEmbedding)]
    congr 1
    ext i
    simp [Equiv.addRight]
#print axioms uniform_count
#print axioms actual_same_count
#print axioms all_labels
#print axioms rotate
end LeanMathProofs.Range1901_1950.N1941
