import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0412

/-- No base-ten assignment of letter values (even allowing different letters to share a value) can realize the addition. -/
theorem no_assignment (t w e n y c r i k : ℤ)
    (ht : 0 < t ∧ t < 10) (hw : 0 ≤ w ∧ w < 10)
    (he : 0 ≤ e ∧ e < 10) (hn : 0 ≤ n ∧ n < 10)
    (hy : 0 ≤ y ∧ y < 10) (hc : 0 < c ∧ c < 10)
    (hr : 0 ≤ r ∧ r < 10) (hi : 0 ≤ i ∧ i < 10)
    (hk : 0 ≤ k ∧ k < 10)
    (h : 2*(100000*t+10000*w+1000*e+100*n+10*t+y) =
      1000000*c+100000*r+10000*i+1000*c+100*k+10*e+t) : False := by
  have hc1 : c = 1 := by
    have hc2 : c<2 := by linarith
    clear h
    omega
  have ht5 : 5 ≤ t := by
    by_contra! hbad
    linarith
  have hunitDiv : 10 ∣ 2*y-t :=
    ⟨100000*c+10000*r+1000*i+100*c+10*k+e-20000*t-2000*w-200*e-20*n-2*t,by linarith⟩
  obtain ⟨u,hu⟩ := hunitDiv
  have huRange : 0≤u ∧ u≤1 := by clear h; omega
  have htenDiv : 10 ∣ 2*t+u-e :=
    ⟨10000*c+1000*r+100*i+10*c+k-2000*t-200*w-20*e-2*n,by linarith⟩
  obtain ⟨v,hv⟩ := htenDiv
  have hvRange : 0≤v ∧ v≤1 := by clear h; omega
  have hhundDiv : 10 ∣ 2*n+v-k :=
    ⟨1000*c+100*r+10*i+c-200*t-20*w-2*e,by linarith⟩
  obtain ⟨z,hz⟩ := hhundDiv
  have hzRange : 0≤z ∧ z≤1 := by clear h; omega
  have hthouDiv : 10 ∣ 2*e+z-c :=
    ⟨100*c+10*r+i-20*t-2*w,by linarith⟩
  obtain ⟨s,hs⟩ := hthouDiv
  clear h
  have hsRange : 0≤s ∧ s≤1 := by omega
  have htEven : t%2=0 := by omega
  have he05 : e=0 ∨ e=5 := by omega
  rcases he05 with h0|h5 <;> omega

#print axioms no_assignment
end LeanMathProofs.Range0401_0450.N0412
