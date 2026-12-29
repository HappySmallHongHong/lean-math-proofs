import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Jenică Crînganu, Journal of Mathematics 2026, article 5073580,
   DOI 10.1155/jom/5073580, Corollary 1 Eq.(31), pp.3–4.
   Normalize i/k to arbitrary real a in (0,1), a stronger domain. -/
namespace LeanMathProofs.Range0501_0550.N0521
open Real Finset
open scoped BigOperators
noncomputable def P (a : ℝ) (n : ℕ) := ∏ j∈range n,(a+(j:ℝ))/((j:ℝ)+1)
private theorem Ppos {a : ℝ} (ha : 0<a) (n : ℕ) : 0<P a n :=
  prod_pos fun j _=>div_pos (by positivity) (by positivity)
private theorem gamma_eq {a : ℝ} (ha : 0<a) (n : ℕ) :
    P a n=Gamma ((n:ℝ)+a)/(Gamma a*Gamma ((n:ℝ)+1)) := by
  induction n with
  | zero => simp [P,Gamma_one,(Gamma_pos_of_pos ha).ne']
  | succ n ih =>
      unfold P at *
      rw [prod_range_succ,ih]
      push_cast
      rw [show (n:ℝ)+1+a=(n:ℝ)+a+1 by ring,Gamma_add_one (show (n:ℝ)+a≠0 by positivity),
          Gamma_add_one (show (n:ℝ)+1≠0 by positivity)]
      field_simp [(Gamma_pos_of_pos ha).ne',(Gamma_pos_of_pos (show 0<(n:ℝ)+1 by positivity)).ne']
      ring

private theorem gamma_upper {a n : ℝ} (ha : 0<a) (ha1 : a<1) (hn : 0<n) :
    Gamma (n+a)≤Gamma n*n^a := by
  have H := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hn (show 0<n+1 by positivity)
    (sub_pos.mpr ha1) ha (by ring : (1-a)+a=1)
  rw [show (1-a)*n+a*(n+1)=n+a by ring,Gamma_add_one hn.ne',
      mul_rpow hn.le (Gamma_pos_of_pos hn).le] at H
  have he : Gamma n^(1-a)*(n^a*Gamma n^a)=Gamma n*n^a := by
    calc
      _ = (Gamma n^(1-a)*Gamma n^a)*n^a := by ring
      _ = _ := by rw [← rpow_add (Gamma_pos_of_pos hn),sub_add_cancel,rpow_one]
  rwa [he] at H

private theorem gamma_lower {a n : ℝ} (ha : 0<a) (ha1 : a<1) (hn : 0<n) :
    Gamma (n+1)≤Gamma (n+a)*(n+a)^(1-a) := by
  have H := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (show 0<n+a by positivity)
    (show 0<n+a+1 by positivity) ha (sub_pos.mpr ha1) (by ring : a+(1-a)=1)
  rw [show a*(n+a)+(1-a)*(n+a+1)=n+1 by ring,
    Gamma_add_one (show n+a≠0 by positivity),mul_rpow (by positivity : 0≤n+a) (Gamma_pos_of_pos (show 0<n+a by positivity)).le] at H
  have he : Gamma (n+a)^a*((n+a)^(1-a)*Gamma (n+a)^(1-a))=Gamma (n+a)*(n+a)^(1-a) := by
    calc
      _ = (Gamma (n+a)^a*Gamma (n+a)^(1-a))*(n+a)^(1-a) := by ring
      _ = _ := by rw [← rpow_add (Gamma_pos_of_pos (show 0<n+a by positivity)),show a+(1-a)=1 by ring,rpow_one]
  rwa [he] at H

noncomputable def scaled (a : ℝ) (n : ℕ) := P a n*(n:ℝ)^(1-a)
private theorem scaled_lt_succ {a : ℝ} (ha : 0<a) (ha1 : a<1) {n : ℕ} (hn : 0<n) :
    scaled a n<scaled a (n+1) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 0<(n:ℝ)+1 := by positivity
  have hh := rpow_one_add_lt_one_add_mul_self (s := 1/(n:ℝ))
    (by linarith [show 0<1/(n:ℝ) by positivity] : -1≤1/(n:ℝ)) (by positivity : 1/(n:ℝ)≠0) ha ha1
  have heq : (1+1/(n:ℝ))^a=((n:ℝ)+1)^a/(n:ℝ)^a := by
    rw [show 1+1/(n:ℝ)=((n:ℝ)+1)/(n:ℝ) by field_simp,div_rpow hn1.le hn0.le]
  rw [heq] at hh
  have hA := (div_lt_iff₀ (rpow_pos_of_pos hn0 a)).mp hh
  have hB : ((n:ℝ)+1)^a*(n:ℝ)<((n:ℝ)+a)*(n:ℝ)^a := by
    have H := mul_lt_mul_of_pos_right hA hn0
    have he : (1+a*(1/(n:ℝ)))*(n:ℝ)^a*(n:ℝ)=((n:ℝ)+a)*(n:ℝ)^a := by field_simp
    rwa [he] at H
  have h1 : (n:ℝ)^(1-a)=(n:ℝ)/(n:ℝ)^a := by rw [rpow_sub hn0,rpow_one]
  have h2 : ((n:ℝ)+1)^(1-a)=((n:ℝ)+1)/((n:ℝ)+1)^a := by rw [rpow_sub hn1,rpow_one]
  unfold scaled
  rw [h1]
  push_cast
  rw [h2]
  have hrec : P a (n+1)=P a n*(a+(n:ℝ))/((n:ℝ)+1) := by unfold P; rw [prod_range_succ]; ring
  rw [hrec]
  have hC : (n:ℝ)/(n:ℝ)^a<(a+(n:ℝ))/((n:ℝ)+1)^a := (div_lt_div_iff₀ (rpow_pos_of_pos hn0 a) (rpow_pos_of_pos hn1 a)).mpr (by linarith)
  have H := mul_lt_mul_of_pos_left hC (Ppos ha n)
  convert H using 1
  field_simp [(rpow_pos_of_pos hn1 a).ne']

private theorem upper_weak {a : ℝ} (ha : 0<a) (ha1 : a<1) {n : ℕ} (hn : 0<n) :
    scaled a n≤1/Gamma a := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have g0 := Gamma_pos_of_pos hn0
  have ga := Gamma_pos_of_pos ha
  have H := gamma_upper ha ha1 hn0
  unfold scaled
  rw [gamma_eq ha,Gamma_add_one hn0.ne']
  have he : (n:ℝ)^a*(n:ℝ)^(1-a)=n := by rw [← rpow_add hn0,show a+(1-a)=1 by ring,rpow_one]
  have H' := mul_le_mul_of_nonneg_right H (rpow_nonneg hn0.le (1-a))
  have hh : Gamma (↑n+a)*(n:ℝ)^(1-a)≤Gamma n*n := by nlinarith
  apply (le_div_iff₀ ga).mpr
  have hD : 0<Gamma a*((n:ℝ)*Gamma n) := by positivity
  have he' : Gamma (↑n+a)/(Gamma a*((n:ℝ)*Gamma n))*(n:ℝ)^(1-a)*Gamma a=
    (Gamma (↑n+a)*(n:ℝ)^(1-a))/((n:ℝ)*Gamma n) := by field_simp [ga.ne',hn0.ne',g0.ne']; ring
  rw [he']
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem solution {a : ℝ} (ha : 0<a) (ha1 : a<1) {n : ℕ} (hn : 0<n) :
    a/(n:ℝ)^(1-a)≤P a n ∧ P a n<(1/Gamma a)/(n:ℝ)^(1-a) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hpow := rpow_pos_of_pos hn0 (1-a)
  have hlow : a≤scaled a n := by
    clear hpow hn0
    induction n with
    | zero => omega
    | succ n ih =>
        by_cases H : n=0
        · subst n; simp [scaled,P]
        · have hn' : 0<n := Nat.pos_of_ne_zero H
          exact (ih hn').trans (scaled_lt_succ ha ha1 hn').le
  have hhigh := (scaled_lt_succ ha ha1 hn).trans_le (upper_weak ha ha1 (by omega : 0<n+1))
  exact ⟨(div_le_iff₀ hpow).mpr hlow,(lt_div_iff₀ hpow).mpr hhigh⟩

theorem sharp {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    (∀ A : ℝ, (∀ n:ℕ, 0<n → A/(n:ℝ)^(1-a)≤P a n) → A≤a) ∧
    (∀ B : ℝ, (∀ n:ℕ, 0<n → P a n≤B/(n:ℝ)^(1-a)) → 1/Gamma a≤B) := by
  refine ⟨?_,?_⟩
  · intro A H
    simpa [P] using H 1 (by norm_num)
  · intro B H
    by_contra! hB
    have ga := Gamma_pos_of_pos ha
    have hpos : 0<1-B*Gamma a := by
      have h := (lt_div_iff₀ ga).mp hB
      linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (max (1:ℝ) (B*Gamma a*a/(1-B*Gamma a)))
    have hn0 : 0<(n:ℝ) := (by norm_num : (0:ℝ)<1).trans ((le_max_left _ _).trans_lt hn)
    have hn' : 0<n := by exact_mod_cast hn0
    have g1 := Gamma_pos_of_pos (show 0<(n:ℝ)+1 by positivity)
    have g2 := Gamma_pos_of_pos (show 0<(n:ℝ)+a by positivity)
    have hbound := gamma_lower ha ha1 hn0
    have hUb := H n hn'
    have hp := rpow_pos_of_pos hn0 (1-a)
    have h1 := (le_div_iff₀ hp).mp hUb
    rw [gamma_eq ha] at h1
    have hD : 0<Gamma a*Gamma ((n:ℝ)+1) := mul_pos ga g1
    have h2 : Gamma (↑n+a)*(n:ℝ)^(1-a)≤B*(Gamma a*Gamma ((n:ℝ)+1)) := by
      rw [div_mul_eq_mul_div] at h1
      exact (div_le_iff₀ hD).mp h1
    have hB0 : 0≤B := (le_of_lt (mul_pos g2 hp)).trans h2 |> fun h=>nonneg_of_mul_nonneg_left h hD
    have h3 := mul_le_mul_of_nonneg_left hbound (mul_nonneg hB0 ga.le)
    have h4 : (n:ℝ)^(1-a)≤B*Gamma a*((n:ℝ)+a)^(1-a) := by
      have H' : Gamma (↑n+a)*(n:ℝ)^(1-a)≤Gamma (↑n+a)*(B*Gamma a*((n:ℝ)+a)^(1-a)) := by nlinarith
      exact (mul_le_mul_left g2).mp H'
    have h5 : ((n:ℝ)/((n:ℝ)+a))^(1-a)≤B*Gamma a := by
      rw [div_rpow hn0.le (by positivity)]
      exact (div_le_iff₀ (rpow_pos_of_pos (by positivity : 0<(n:ℝ)+a) _)).mpr h4
    have htpos : 0<(n:ℝ)/((n:ℝ)+a) := by positivity
    have ht1 : (n:ℝ)/((n:ℝ)+a)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h6 := rpow_le_rpow_of_exponent_ge htpos ht1 (show 1-a≤1 by linarith)
    rw [rpow_one] at h6
    have h7 := (div_le_iff₀ (by positivity : 0<(n:ℝ)+a)).mp (h6.trans h5)
    have h8 := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hn)
    nlinarith

theorem source_statement {k i n : ℕ} (hk : 2≤k) (hi : 0 < i) (hik : i < k) (hn : 0 < n) :
    let a := (i:ℝ)/(k:ℝ)
    a/(n:ℝ)^(1-a)≤(∏ j∈range n,((i:ℝ)+(j:ℝ)*k)/((j+1:ℕ):ℝ)/k) ∧
    (∏ j∈range n,((i:ℝ)+(j:ℝ)*k)/((j+1:ℕ):ℝ)/k)<(1/Gamma a)/(n:ℝ)^(1-a) := by
  dsimp
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hi0 : 0<(i:ℝ) := by exact_mod_cast hi
  have hik' : (i:ℝ)<k := by exact_mod_cast hik
  have H := solution (a := (i:ℝ)/k) (div_pos hi0 hk0) ((div_lt_iff₀ hk0).mpr (by simpa using hik')) hn
  have he : (∏ j∈range n,((i:ℝ)+(j:ℝ)*k)/((j+1:ℕ):ℝ)/k)=P ((i:ℝ)/k) n := by
    unfold P
    apply prod_congr rfl
    intro j _
    push_cast
    field_simp [hk0.ne']
    ring_nf; simp
  rwa [he]
#print axioms solution
#print axioms sharp
#print axioms source_statement
end LeanMathProofs.Range0501_0550.N0521
