import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026FermatContest.html
Q19. Balls represented as pairs (colour,pattern), 7×4. Conditional on
any first ball, ordered distinct remaining draws are equally likely.
Trial pairs: 27×27 minus 27 repeated-ball diagonal. Favourable pairs:
same colour, different pattern (3 choices), and same pattern,
different colour (6 choices), in either order. -/
namespace LeanMathProofs.Range0501_0550.N0540
abbrev Ball := Fin 7 × Fin 4
def others (a : Ball) : Finset Ball := Finset.univ.erase a
def diag (a : Ball) : Finset (Ball × Ball) := (others a).image (fun x => (x,x))
def trials (a : Ball) : Finset (Ball × Ball) :=
  ((others a).product (others a)) \ diag a
def colorMatches (a : Ball) : Finset Ball :=
  ({a.1}:Finset (Fin 7)).product (Finset.univ.erase a.2)
def patternMatches (a : Ball) : Finset Ball :=
  (Finset.univ.erase a.1).product ({a.2}:Finset (Fin 4))
def good (a : Ball) : Finset (Ball × Ball) :=
  ((colorMatches a).product (patternMatches a)) ∪
  ((patternMatches a).product (colorMatches a))
theorem trials_mem (a b c : Ball) : (b,c)∈trials a ↔ b≠a ∧ c≠a ∧ b≠c := by
  simp only [trials,others,diag,Finset.mem_sdiff,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_erase,Finset.mem_univ,
    and_true,Finset.mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hb,hc⟩,hn⟩
    refine ⟨hb,hc,?_⟩
    intro h
    exact hn ⟨b,hb,rfl,h⟩
  · rintro ⟨hb,hc,hbc⟩
    refine ⟨⟨hb,hc⟩,?_⟩
    rintro ⟨x,_,rfl,h⟩
    exact hbc h
theorem good_mem (a b c : Ball) : (b,c)∈good a ↔
    (b,c)∈trials a ∧ ((b.1=a.1 ∧ c.2=a.2) ∨ (c.1=a.1 ∧ b.2=a.2)) := by
  rcases a with ⟨u,v⟩
  rcases b with ⟨x,y⟩
  rcases c with ⟨z,w⟩
  simp only [good,colorMatches,patternMatches,Finset.mem_union,Finset.product_eq_sprod,Finset.mem_product,
    Finset.mem_singleton,Finset.mem_erase,Finset.mem_univ,and_true,trials_mem,
    ne_eq,Prod.mk.injEq]
  have h1 : x=u → z≠u → x≠z := by intro h hz he; exact hz (he.symm.trans h)
  have h2 : z=u → x≠u → x≠z := by intro h hx he; exact hx (he.trans h)
  tauto
theorem others_card (a : Ball) : (others a).card=27 := by
  rw [others,Finset.card_erase_of_mem (Finset.mem_univ _)]
  all_goals decide
theorem trial_count (a : Ball) : (trials a).card=702 := by
  have hsub : diag a ⊆ (others a).product (others a) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x,hx,rfl⟩
    exact Finset.mem_product.mpr ⟨hx,hx⟩
  have hc : (diag a).card=(others a).card := by
    unfold diag
    apply Finset.card_image_of_injective
    intro x y h
    exact congrArg Prod.fst h
  have hu := Finset.card_union_of_disjoint (s:=((others a).product (others a)) \ diag a)
      (t:=diag a) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hsub] at hu
  simp only [Finset.product_eq_sprod,Finset.card_product,hc,others_card] at hu
  simp only [trials,Finset.product_eq_sprod]
  omega
theorem good_count (a : Ball) : (good a).card=36 := by
  have hc : (colorMatches a).card=3 := by
    rw [colorMatches,Finset.product_eq_sprod,Finset.card_product,Finset.card_singleton,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hp : (patternMatches a).card=6 := by
    rw [patternMatches,Finset.product_eq_sprod,Finset.card_product,Finset.card_singleton,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hd : Disjoint ((colorMatches a).product (patternMatches a))
      ((patternMatches a).product (colorMatches a)) := by
    rw [Finset.disjoint_left]
    rintro ⟨b,c⟩ hb hq
    simp only [colorMatches,patternMatches,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_singleton,
      Finset.mem_erase,Finset.mem_univ,and_true] at hb hq
    exact hq.1.1 hb.1.1
  rw [good,Finset.card_union_of_disjoint hd]
  simp only [Finset.product_eq_sprod,Finset.card_product,hc,hp]
theorem probability (a : Ball) : ((good a).card:ℚ)/(trials a).card=2/39 := by
  rw [good_count,trial_count]
  norm_num
#print axioms trials_mem
#print axioms good_mem
#print axioms others_card
#print axioms trial_count
#print axioms good_count
#print axioms probability
end LeanMathProofs.Range0501_0550.N0540
