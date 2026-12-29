import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
/-! CMS COMC 2005 B3(b,c), exam p.3. The source part (a) establishes the
inner/outer ratio; formalize both ensuing arithmetic subparts.
https://cms.math.ca/wp-content/uploads/2024/06/comc2005-exam-en.pdf#page=3 -/
namespace LeanMathProofs.Range1151_1200.N1173
def ratio (N a b:ℕ):Prop := 0<b ∧ b<a ∧ (a+b)^2=N*(a-b)^2
theorem squareRatio (N a b:ℕ) (h:ratio N a b) :
    ∃ k:ℕ, N=k^2 ∧ a+b=k*(a-b) := by
  rcases h with ⟨hb,hab,he⟩
  have hd:0<a-b:=by omega
  have hdQ:(0:ℚ)<(a-b:ℕ):=by exact_mod_cast hd
  have heQ : ((a+b:ℕ):ℚ)^2=(N:ℚ)*((a-b:ℕ):ℚ)^2 := by exact_mod_cast he
  have hsq:IsSquare (N:ℚ) := by
    refine ⟨((a+b:ℕ):ℚ)/((a-b:ℕ):ℚ),?_⟩
    field_simp
    simp only [Nat.cast_add] at heQ
    nlinarith [heQ]
  obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hsq
  have hk':N=k^2 := by simpa [pow_two] using hk
  have he2:(a+b)^2=(k*(a-b))^2 := by rw [he,hk'];ring
  exact ⟨k,hk',Nat.pow_left_injective (by decide : 2≠0) he2⟩
theorem primeMinimum : (∃ a b, a.Prime ∧ b.Prime ∧ ratio 16 a b) ∧
  ∀ N a b, a.Prime → b.Prime → ratio N a b → 16≤N := by
  constructor
  · exact ⟨5,3,by decide,by decide,by norm_num [ratio]⟩
  · intro N a b ha hb h
    obtain ⟨k,hN,hs⟩:=squareRatio N a b h
    rcases h with ⟨hbp,hab,_⟩
    have hk:4≤k := by
      by_contra! hlt
      have hbound:k≤3 := by omega
      have hbd:b∣a := by
        interval_cases k
        · omega
        · simp at hs; omega
        · have h':a=3*b := by omega
          exact ⟨3,by omega⟩
        · have h':a=2*b := by omega
          exact ⟨2,by omega⟩
      have hEq: b=a := (Nat.prime_dvd_prime_iff_eq hb ha).mp hbd
      omega
    rw [hN]
    have hh:=Nat.mul_le_mul hk hk
    simpa [pow_two] using hh
theorem oddClassify (N:ℕ) :
    (∃ a b:ℕ, Odd a ∧ Odd b ∧ ratio N a b) ↔
      ∃ m:ℕ,0<m ∧ N=(2*m)^2 := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    obtain ⟨k,hN,hs⟩:=squareRatio N a b h
    rcases h with ⟨hbp,hab,_⟩
    obtain ⟨A,hA⟩:=ha
    obtain ⟨B,hB⟩:=hb
    have hd:a-b=2*(A-B) := by omega
    have heven:k%2=0 := by
      by_contra! hh
      have hk:k=2*(k/2)+1 := by omega
      have hsum:=hs
      rw [hd,hk] at hsum
      have hadd:a=b+2*(A-B) := by omega
      have hbEven : b=2*((k/2)*(A-B)) := by nlinarith [hsum,hadd]
      omega
    have hkpos:0<k/2 := by
      by_contra! hz
      have hk0:k=0 := by omega
      rw [hk0,zero_mul] at hs
      omega
    refine ⟨k/2,hkpos,?_⟩
    have hk:k=2*(k/2):=by omega
    rw [←hk]
    exact hN
  · rintro ⟨m,hm,rfl⟩
    let a:=2*m+1
    let b:=2*m-1
    have hb:0<b := by dsimp [b];omega
    have hab:b<a := by dsimp [a,b];omega
    have hd:a-b=2 := by dsimp [a,b];omega
    have hsum:a+b=4*m := by dsimp [a,b];omega
    refine ⟨a,b,⟨m,rfl⟩,⟨m-1,by dsimp [b];omega⟩,hb,hab,?_⟩
    rw [hd,hsum];ring
#print axioms squareRatio
#print axioms primeMinimum
#print axioms oddClassify
end LeanMathProofs.Range1151_1200.N1173
