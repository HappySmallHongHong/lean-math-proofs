import Mathlib
namespace LeanMathProofs.Range1701_1750.N1739
/- Daaga and Farrell, JCMCC128 (2026), Theorem2.3 (iii),(iv): rooted source and sink star choices with isolates. -/
variable {V : Type*} [Fintype V] [DecidableEq V]
def choices (N : V→Finset V) (r : ℕ) : ℕ :=
  ∑ v, ((N v).powersetCard r).card
omit [DecidableEq V] in
theorem rooted_star_count (N : V→Finset V) (r : ℕ) :
   choices N r=∑ v, (N v).card.choose r := by
  unfold choices
  simp only [Finset.card_powersetCard]
def outN (R:V→V→Bool) (v:V) := Finset.univ.filter (fun w => R v w)
def inN (R:V→V→Bool) (v:V) := Finset.univ.filter (fun w => R w v)
omit [DecidableEq V] in
theorem reverse_switch (R : V→V→Bool) (r:ℕ) :
    choices (outN (fun v w=>R w v)) r = choices (inN R) r := rfl
def sample (i j:Fin 4) : Bool := i==0 && j != 0
theorem source_sink_example : choices (outN sample) 2=3 ∧ choices (inN sample) 2=0 := by
  rw [rooted_star_count,rooted_star_count]
  decide
def starEdges (v:V) (S:Finset V) : Finset (V×V) := S.image (fun w=>(v,w))
omit [Fintype V] in
theorem star_encode_inj {v u:V} {S T:Finset V} (hn:S.Nonempty) (he:starEdges v S=starEdges u T) :
    v=u ∧ S=T := by
  rcases hn with ⟨a,ha⟩
  have hx : (v,a)∈starEdges u T := by rw [←he]; exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  rcases Finset.mem_image.mp hx with ⟨b,hb,h⟩
  have hv : v=u := congrArg Prod.fst h.symm
  subst u
  refine ⟨rfl,?_⟩
  ext w
  constructor
  · intro hw
    have hp : (v,w)∈starEdges v T := by rw [←he]; exact Finset.mem_image.mpr ⟨w,hw,rfl⟩
    rcases Finset.mem_image.mp hp with ⟨t,ht,htw⟩
    have heq : t=w := congrArg Prod.snd htw
    exact heq ▸ ht
  · intro hw
    have hp : (v,w)∈starEdges v S := by rw [he]; exact Finset.mem_image.mpr ⟨w,hw,rfl⟩
    rcases Finset.mem_image.mp hp with ⟨t,ht,htw⟩
    have heq : t=w := congrArg Prod.snd htw
    exact heq ▸ ht
#print axioms star_encode_inj
#print axioms rooted_star_count
#print axioms reverse_switch
#print axioms source_sink_example
end LeanMathProofs.Range1701_1750.N1739
