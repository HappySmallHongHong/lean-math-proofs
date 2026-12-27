import Mathlib.Tactic
namespace Batch24.CloseFactorsPellObstruction
-- INTEGERS 26 (2026), A141, Lemma 10, mod-p nonsquare obstruction.
theorem solution (p K M τ : ℤ) (hp : Prime p) (hM : ¬p∣M)
    (h : ∀ t : ℤ,¬p∣t^2-K*τ) :
    ¬ ∃ x y : ℤ,p*K*x^2-M*y^2=p*τ := by
  rintro ⟨x,y,he⟩
  have hy2 : p∣M*y^2 := by
    refine ⟨K*x^2-τ,?_⟩
    nlinarith
  have hy : p∣y := by
    have hy2' := (hp.dvd_mul.mp hy2).resolve_left hM
    rw [pow_two] at hy2'
    exact (hp.dvd_mul.mp hy2').elim id id
  obtain ⟨z,hz⟩:=hy
  rw [hz] at he
  have H : p*(K*x^2-M*p*z^2-τ)=0 := by nlinarith
  have H' := (mul_eq_zero.mp H).resolve_left hp.ne_zero
  apply h (K*x)
  refine ⟨K*M*z^2,?_⟩
  nlinarith [congrArg (fun t : ℤ=>K*t) H']
#print axioms solution
end Batch24.CloseFactorsPellObstruction
