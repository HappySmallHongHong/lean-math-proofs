import Mathlib.Tactic
/- Kumar, Napoleon, Deka and Helen, Quasi-k-normal ring,
DOI 10.22199/issn.0717-6279-4849, definition and corner characterization.
-/
namespace LeanMathProofs.Range1151_1200.N1153
variable {R : Type*} [Ring R]
def Quasi (k : ℕ) : Prop := ∀ a e : R, (∃ n : ℕ, a^n=0) →
    e^k=e → a*e=0 → ∀ r : R, e*a*r*e=0
theorem power_corner {k : ℕ} (hk : 2 ≤ k) : Quasi (R:=R) k ↔
    ∀ e : R, e^k=e → ∀ r s : R, e*r*(1-e^(k-1))*s*e=0 := by
  constructor
  · intro h e he r s
    have h1 : e^(k-1)*e=e := by rw [←pow_succ, show k-1+1=k by omega, he]
    let a := e*r*(1-e^(k-1))
    have hae : a*e=0 := by dsimp [a]; rw [mul_assoc (e*r),sub_mul,one_mul,h1,sub_self,mul_zero]
    have hnil : ∃ n : ℕ, a^n=0 := by
      refine ⟨2,?_⟩
      rw [pow_two]
      change a*(e*r*(1-e^(k-1)))=0
      rw [←mul_assoc,←mul_assoc,hae,zero_mul,zero_mul]
    have hz := h a e hnil he hae s
    have hp : e^(k-2)*e*e=e := by rw [←pow_succ, ←pow_succ, show k-2+1+1=k by omega, he]
    have hz' := congrArg (fun x => e^(k-2)*x) hz
    dsimp [a] at hz'
    calc
      e*r*(1-e^(k-1))*s*e = (e^(k-2)*e*e)*r*(1-e^(k-1))*s*e := by rw [hp]
      _ = 0 := by simpa only [mul_assoc,mul_zero] using hz'
  · intro h a e _ he hae r
    have hp : a*e^(k-1)=0 := by
      obtain ⟨n,hn⟩ : ∃ n : ℕ, k-1=n+1 := ⟨k-2,by omega⟩
      rw [hn,pow_succ',←mul_assoc,hae,zero_mul]
    have ha : a*(1-e^(k-1))=a := by rw [mul_sub,mul_one,hp,sub_zero]
    have hz := h e he a r
    rw [mul_assoc e a,ha] at hz
    exact hz
theorem commutative_model {S : Type*} [CommRing S] (k : ℕ) : Quasi (R:=S) k := by
  intro a e _ _ h r
  calc
    e*a*r*e=a*e*(r*e) := by ring
    _=0 := by rw [h,zero_mul]
#print axioms power_corner
theorem integer_model : Quasi (R:=ℤ) 3 := commutative_model 3
#print axioms integer_model
#print axioms commutative_model
end LeanMathProofs.Range1151_1200.N1153
