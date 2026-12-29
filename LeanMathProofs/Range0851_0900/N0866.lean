import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Abel
/-! Anti-Pasch (quadrilateral-free) Steiner triple systems:
https://grannell.net/Papers/qfsts2.pdf, §1, and
https://dml.cz/bitstream/handle/10338.dmlcz/148663/CommentatMathUnivCarolRetro_61-2020-4_10.pdf .
Every distinct point pair belongs to a unique unordered triple, with
the six-distinct-point Pasch configuration forbidden. The affine
additive exponent-three construction is verified in general.
-/
namespace LeanMathProofs.Range0851_0900.N0866
variable {P : Type*}
structure IsAntiPasch (T : P→P→P→Prop) : Prop where
  nonempty : Nonempty P
  distinct : ∀ a b c, T a b c → a≠b ∧ b≠c ∧ c≠a
  symmetric : ∀ a b c, T a b c → T b a c ∧ T b c a
  pair : ∀ a b, a≠b → ∃ c, T a b c ∧ ∀ c', T a b c' → c'=c
  noPasch : ∀ a b c d e f, [a,b,c,d,e,f].Nodup →
    T a b c → T a d e → T f b d → ¬ T f c e

section Additive
variable [AddCommGroup P]
def affine (a b c : P) : Prop := a≠b ∧ b≠c ∧ c≠a ∧ a+b+c=0

theorem affine_antiPasch (h3 : ∀ a : P, a+a+a=0) : IsAntiPasch (affine (P:=P)) := by
  refine ⟨⟨0⟩,?_,?_,?_,?_⟩
  · intro a b c h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro a b c h
    obtain ⟨hab,hbc,hca,hs⟩ := h
    exact ⟨⟨hab.symm,hca.symm,hbc.symm,by rw [add_comm b a,hs]⟩,
      ⟨hbc,hca,hab,by calc b+c+a = a+b+c := by abel
                             _ = 0 := hs⟩⟩
  · intro a b hab
    let c := -(a+b)
    have hsum : a+b+c=0 := by dsimp [c]; abel
    have hbc : b≠c := by
      intro he
      rw [← he] at hsum
      have heq : a+b+b=b+b+b := hsum.trans (h3 b).symm
      exact hab (add_right_cancel (add_right_cancel heq))
    have hca : c≠a := by
      intro he
      rw [he] at hsum
      have heq : a+b+a=a+a+a := hsum.trans (h3 a).symm
      exact hab ((add_left_cancel (add_right_cancel heq)).symm)
    refine ⟨c,⟨hab,hbc,hca,hsum⟩,?_⟩
    intro c' hc'
    exact add_left_cancel (hc'.2.2.2.trans hsum.symm)
  · intro a b c d e f hn h1 h2 h3' h4
    have haf : a≠f := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      exact hn.1.2.2.2.2
    have hs1 : a+a= -(b+c+d+e) := by
      calc
        _ = (a+b+c)+(a+d+e)-(b+c+d+e) := by abel
        _ = _ := by rw [h1.2.2.2,h2.2.2.2]; simp
    have hs2 : f+f= -(b+c+d+e) := by
      calc
        _ = (f+b+d)+(f+c+e)-(b+c+d+e) := by abel
        _ = _ := by rw [h3'.2.2.2,h4.2.2.2]; simp
    have ha : a= -(a+a) := by
      calc
        _ = a-(a+a+a) := by rw [h3 a,sub_zero]
        _ = _ := by abel
    have hf : f= -(f+f) := by
      calc
        _ = f-(f+f+f) := by rw [h3 f,sub_zero]
        _ = _ := by abel
    exact haf (ha.trans ((congrArg Neg.neg (hs1.trans hs2.symm)).trans hf.symm))
end Additive

-- AG(2,3): nine points, with affine lines encoded by sum zero.
theorem model : IsAntiPasch (affine (P:=ZMod 3 × ZMod 3)) := by
  apply affine_antiPasch
  decide
#print axioms affine_antiPasch
#print axioms model
end LeanMathProofs.Range0851_0900.N0866
