import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

/-! Călugăreanu, Rings with Lattices of Idempotents, Commun. Algebra 38 (2010),
1050–1056, Proposition 11(a),(e), p.1055. DOI 10.1080/00927870902897921.
Generalized pairwise commuting idempotents iff every idempotent is central. -/
namespace LeanMathProofs.Range1151_1200.N1196
def CentralIdempotents (R : Type*) [Ring R] : Prop :=
  ∀ e : R, e*e=e → ∀ r : R, e*r=r*e

def Generalized (R : Type*) [Ring R] : Prop :=
  ∀ e f : R, e*e=e → f*f=f → ∃ n : ℕ, 0<n ∧ ((e*f)^n=(f*e)^n ∨ (e*f)^n*e=(f*e)^n*f)

theorem idem_power {R : Type*} [Ring R] (e : R) (he : e*e=e) (n : ℕ) :
    e^(n+1)=e := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,he]

theorem equivalence {R : Type*} [Ring R] :
    Generalized R ↔ CentralIdempotents R := by
  constructor
  · intro H e he r
    let f := e+e*r*(1-e)
    let g := e+(1-e)*r*e
    have ef : e*f=f := by
      dsimp [f]
      calc e*(e+e*r*(1-e)) = e*e+(e*e)*r*(1-e) := by noncomm_ring
           _ = e+e*r*(1-e) := by rw [he]
    have fe : f*e=e := by
      dsimp [f]
      have hu : (1-e)*e=0 := by rw [sub_mul,one_mul,he,sub_self]
      calc (e+e*r*(1-e))*e = e*e+e*r*((1-e)*e) := by noncomm_ring
           _ = e := by rw [he,hu,mul_zero,add_zero]
    have ff : f*f=f := by
      dsimp [f]
      have hu : (1-e)*e=0 := by rw [sub_mul,one_mul,he,sub_self]
      calc (e+e*r*(1-e))*(e+e*r*(1-e)) =
        e*e+(e*e)*r*(1-e)+e*r*((1-e)*e)+e*r*((1-e)*e)*r*(1-e) := by noncomm_ring
      _ = e+e*r*(1-e) := by simp [he,hu]
    have eg : e*g=e := by
      dsimp [g]
      have hu : e*(1-e)=0 := by rw [mul_sub,mul_one,he,sub_self]
      calc e*(e+(1-e)*r*e)=e*e+e*(1-e)*r*e := by noncomm_ring
           _=e := by simp [he,hu]
    have ge : g*e=g := by
      dsimp [g]
      calc (e+(1-e)*r*e)*e=e*e+(1-e)*r*(e*e) := by noncomm_ring
           _=e+(1-e)*r*e := by rw [he]
    have gg : g*g=g := by
      dsimp [g]
      have hu : e*(1-e)=0 := by rw [mul_sub,mul_one,he,sub_self]
      calc (e+(1-e)*r*e)*(e+(1-e)*r*e) =
        e*e+e*(1-e)*r*e+(1-e)*r*(e*e)+(1-e)*r*(e*(1-e))*r*e := by noncomm_ring
      _=e+(1-e)*r*e := by simp [he,hu]
    obtain ⟨n,hn,hn'⟩ := H e f he ff
    obtain ⟨m,hm,hm'⟩ := H e g he gg
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm)
    have hf_eq : f=e := by
      rcases hn' with H|H
      · rwa [ef,fe,idem_power f ff,idem_power e he] at H
      · rw [ef,fe,idem_power f ff,idem_power e he,fe,ef] at H
        exact H.symm
    have hg_eq : e=g := by
      rcases hm' with H|H
      · rwa [eg,ge,idem_power e he,idem_power g gg] at H
      · rwa [eg,ge,idem_power e he,idem_power g gg,he,gg] at H
    have h1 : e*r*(1-e)=0 := by
      have E : e+e*r*(1-e)=e+0 := by simpa [f] using hf_eq
      exact add_left_cancel E
    have h2 : (1-e)*r*e=0 := by
      have E : e+(1-e)*r*e=e+0 := by simpa [g] using hg_eq.symm
      exact add_left_cancel E
    calc e*r = e*r*e+e*r*(1-e) := by noncomm_ring
         _ = e*r*e := by rw [h1,add_zero]
         _ = e*r*e+(1-e)*r*e := by rw [h2,add_zero]
         _ = r*e := by noncomm_ring
  · intro H e f he hf
    exact ⟨1,by decide,Or.inl (by simpa using H e he f)⟩

#print axioms idem_power
#print axioms equivalence
end LeanMathProofs.Range1151_1200.N1196
