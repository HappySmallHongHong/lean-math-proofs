import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1205
/-! Jian Liu, JMI 8 (2014), 597–611, Lemma 1 p598. Exact six polynomials. -/
noncomputable def M1 (m z : ℝ) : ℝ := 44555*m^4 - 125593*m^3*z - 798340*m^2*z^2 + 1415488*m*z^3 + 19044344*z^4
private theorem M1_0_4 (m z : ℝ) (hz : 0<z) (ha : 0*z≤m) (hb : m≤4*z) : 0<M1 m z := by
  let u := m-0*z
  let v := 4*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=4*z := by dsimp [u,v]; ring
  have he : (256:ℝ)*M1 m z = 15300984*u^4 + 59578400*u^3*v + 118478480*u^2*v^2 + 81839328*u*v^3 + 19044344*v^4 := by dsimp [u,v,M1]; ring
  have hp : 0 < 15300984*u^4 + 59578400*u^3*v + 118478480*u^2*v^2 + 81839328*u*v^3 + 19044344*v^4 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M1_tail (m z : ℝ) (hz : 0<z) (hm : 4*z≤m) : 0<M1 m z := by
  let u := m-4*z
  have hu : 0≤u := by dsimp [u]; linarith
  have he : M1 m z = 44555*u^4 + 587287*u^3*z + 1971824*u^2*z^2 + 406384*u*z^3 + 15300984*z^4 := by dsimp [u,M1]; ring
  rw [he]
  positivity
theorem M1_positive (m z : ℝ) (hz : 0<z) (hm : 0≤m) : 0<M1 m z := by
  by_cases h4 : m≤4*z
  · exact M1_0_4 m z hz (by linarith) h4
  · exact M1_tail m z hz (by linarith)
#print axioms M1_positive
noncomputable def M2 (m z : ℝ) : ℝ := 26979*m^6 + 152952*m^5*z - 421680*m^4*z^2 - 5325584*m^3*z^3 - 10605706*m^2*z^4 + 41740408*m*z^5 + 300352248*z^6
private theorem M2_0_4 (m z : ℝ) (hz : 0<z) (ha : 0*z≤m) (hb : m≤4*z) : 0<M2 m z := by
  let u := m-0*z
  let v := 4*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=4*z := by dsimp [u,v]; ring
  have he : (4096:ℝ)*M2 m z = 115963960*u^6 + 876367024*u^5*v + 4026290056*u^4*v^2 + 6657058720*u^3*v^3 + 5170400584*u^2*v^4 + 1969075120*u*v^5 + 300352248*v^6 := by dsimp [u,v,M2]; ring
  have hp : 0 < 115963960*u^6 + 876367024*u^5*v + 4026290056*u^4*v^2 + 6657058720*u^3*v^3 + 5170400584*u^2*v^4 + 1969075120*u*v^5 + 300352248*v^6 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M2_4_5 (m z : ℝ) (hz : 0<z) (ha : 4*z≤m) (hb : m≤5*z) : 0<M2 m z := by
  let u := m-4*z
  let v := 5*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=1*z := by dsimp [u,v]; ring
  have he : (1:ℝ)*M2 m z = 214185513*u^6 + 975857280*u^5*v + 1956880364*u^4*v^2 + 2260732600*u^3*v^3 + 1600224966*u^2*v^4 + 650637944*u*v^5 + 115963960*v^6 := by dsimp [u,v,M2]; ring
  have hp : 0 < 214185513*u^6 + 975857280*u^5*v + 1956880364*u^4*v^2 + 2260732600*u^3*v^3 + 1600224966*u^2*v^4 + 650637944*u*v^5 + 115963960*v^6 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M2_tail (m z : ℝ) (hz : 0<z) (hm : 5*z≤m) : 0<M2 m z := by
  let u := m-5*z
  have hu : 0≤u := by dsimp [u]; linarith
  have he : M2 m z = 26979*u^6 + 962322*u^5*z + 13519245*u^4*z^2 + 91926316*u^3*z^3 + 290376659*u^2*z^4 + 309255798*u*z^5 + 214185513*z^6 := by dsimp [u,M2]; ring
  rw [he]
  positivity
theorem M2_positive (m z : ℝ) (hz : 0<z) (hm : 0≤m) : 0<M2 m z := by
  by_cases h4 : m≤4*z
  · exact M2_0_4 m z hz (by linarith) h4
  ·
    by_cases h5 : m≤5*z
    · exact M2_4_5 m z hz (by linarith) h5
    · exact M2_tail m z hz (by linarith)
#print axioms M2_positive
noncomputable def M3 (m z : ℝ) : ℝ := 722046*m^5 - 797331*m^4*z - 17119560*m^3*z^2 - 26912392*m^2*z^3 + 223896576*m*z^4 + 1396689296*z^5
private theorem M3_0_5 (m z : ℝ) (hz : 0<z) (ha : 0*z≤m) (hb : m≤5*z) : 0<M3 m z := by
  let u := m-0*z
  let v := 5*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=5*z := by dsimp [u,v]; ring
  have he : (3125:ℝ)*M3 m z = 1461479251*u^5 + 4664726725*u^4*v + 16525415840*u^3*v^2 + 17772014680*u^2*v^3 + 8102929360*u*v^4 + 1396689296*v^5 := by dsimp [u,v,M3]; ring
  have hp : 0 < 1461479251*u^5 + 4664726725*u^4*v + 16525415840*u^3*v^2 + 17772014680*u^2*v^3 + 8102929360*u*v^4 + 1396689296*v^5 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M3_tail (m z : ℝ) (hz : 0<z) (hm : 5*z≤m) : 0<M3 m z := by
  let u := m-5*z
  have hu : 0≤u := by dsimp [u]; linarith
  have he : M3 m z = 722046*u^5 + 17253819*u^4*z + 147445320*u^3*z^2 + 499252058*u^2*z^3 + 528533906*u*z^4 + 1461479251*z^5 := by dsimp [u,M3]; ring
  rw [he]
  positivity
theorem M3_positive (m z : ℝ) (hz : 0<z) (hm : 0≤m) : 0<M3 m z := by
  by_cases h5 : m≤5*z
  · exact M3_0_5 m z hz (by linarith) h5
  · exact M3_tail m z hz (by linarith)
#print axioms M3_positive
noncomputable def M4 (m z : ℝ) : ℝ := 474139*m^4 - 1231480*m^3*z - 4724964*m^2*z^2 + 11167712*m*z^3 + 98418928*z^4
private theorem M4_0_3 (m z : ℝ) (hz : 0<z) (ha : 0*z≤m) (hb : m≤3*z) : 0<M4 m z := by
  let u := m-0*z
  let v := 3*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=3*z := by dsimp [u,v]; ring
  have he : (81:ℝ)*M4 m z = 94552687*u^4 + 375885808*u^3*v + 648498300*u^2*v^2 + 427178848*u*v^3 + 98418928*v^4 := by dsimp [u,v,M4]; ring
  have hp : 0 < 94552687*u^4 + 375885808*u^3*v + 648498300*u^2*v^2 + 427178848*u*v^3 + 98418928*v^4 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M4_tail (m z : ℝ) (hz : 0<z) (hm : 3*z≤m) : 0<M4 m z := by
  let u := m-3*z
  have hu : 0≤u := by dsimp [u]; linarith
  have he : M4 m z = 474139*u^4 + 4458188*u^3*z + 9795222*u^2*z^2 + 774980*u*z^3 + 94552687*z^4 := by dsimp [u,M4]; ring
  rw [he]
  positivity
theorem M4_positive (m z : ℝ) (hz : 0<z) (hm : 0≤m) : 0<M4 m z := by
  by_cases h3 : m≤3*z
  · exact M4_0_3 m z hz (by linarith) h3
  · exact M4_tail m z hz (by linarith)
#print axioms M4_positive
noncomputable def M5 (m z : ℝ) : ℝ := 26979*m^7 + 198312*m^6*z + 48348*m^5*z^2 - 3964592*m^4*z^3 - 14665190*m^3*z^4 - 2975032*m^2*z^5 + 131398056*m*z^6 + 498482560*z^7
private theorem M5_0_4 (m z : ℝ) (hz : 0<z) (ha : 0*z≤m) (hb : m≤4*z) : 0<M5 m z := by
  let u := m-0*z
  let v := 4*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=4*z := by dsimp [u,v]; ring
  have he : (16384:ℝ)*M5 m z = 326784800*u^7 + 517136064*u^6*v + 9249280736*u^5*v^2 + 22713504768*u^4*v^3 + 24154198240*u^3*v^4 + 13574086592*u^2*v^5 + 4014970144*u*v^6 + 498482560*v^7 := by dsimp [u,v,M5]; ring
  have hp : 0 < 326784800*u^7 + 517136064*u^6*v + 9249280736*u^5*v^2 + 22713504768*u^4*v^3 + 24154198240*u^3*v^4 + 13574086592*u^2*v^5 + 4014970144*u*v^6 + 498482560*v^7 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M5_tail (m z : ℝ) (hz : 0<z) (hm : 4*z≤m) : 0<M5 m z := by
  let u := m-4*z
  have hu : 0≤u := by dsimp [u]; linarith
  have he : M5 m z = 26979*u^7 + 953724*u^6*z + 13872780*u^5*z^2 + 105030208*u^4*z^3 + 425208218*u^3*z^4 + 813059072*u^2*z^5 + 442589384*u*z^6 + 326784800*z^7 := by dsimp [u,M5]; ring
  rw [he]
  positivity
theorem M5_positive (m z : ℝ) (hz : 0<z) (hm : 0≤m) : 0<M5 m z := by
  by_cases h4 : m≤4*z
  · exact M5_0_4 m z hz (by linarith) h4
  · exact M5_tail m z hz (by linarith)
#print axioms M5_positive
noncomputable def M6 (m z : ℝ) : ℝ := 897006*m^5 + 970953*m^4*z - 12745032*m^3*z^2 - 50438152*m^2*z^3 + 8937856*m*z^4 + 592608848*z^5
private theorem M6_0_3 (m z : ℝ) (hz : 0<z) (ha : 0*z≤m) (hb : m≤3*z) : 0<M6 m z := by
  let u := m-0*z
  let v := 3*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=3*z := by dsimp [u,v]; ring
  have he : (243:ℝ)*M6 m z = 117982835*u^5 + 1098883873*u^4*v + 4381023920*u^3*v^2 + 5579399384*u^2*v^3 + 2989857808*u*v^4 + 592608848*v^5 := by dsimp [u,v,M6]; ring
  have hp : 0 < 117982835*u^5 + 1098883873*u^4*v + 4381023920*u^3*v^2 + 5579399384*u^2*v^3 + 2989857808*u*v^4 + 592608848*v^5 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M6_3_4 (m z : ℝ) (hz : 0<z) (ha : 3*z≤m) (hb : m≤4*z) : 0<M6 m z := by
  let u := m-3*z
  let v := 4*z-m
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv : u+v=1*z := by dsimp [u,v]; ring
  have he : (1:ℝ)*M6 m z = 172765904*u^5 + 473426768*u^4*v + 629964824*u^3*v^2 + 630681728*u^2*v^3 + 420257609*u*v^4 + 117982835*v^5 := by dsimp [u,v,M6]; ring
  have hp : 0 < 172765904*u^5 + 473426768*u^4*v + 629964824*u^3*v^2 + 630681728*u^2*v^3 + 420257609*u*v^4 + 117982835*v^5 := by
    by_cases hu0 : 0<u
    · positivity
    · have hv0 : 0<v := by linarith
      positivity
  rw [← he] at hp
  nlinarith only [hp]
private theorem M6_tail (m z : ℝ) (hz : 0<z) (hm : 4*z≤m) : 0<M6 m z := by
  let u := m-4*z
  have hu : 0≤u := by dsimp [u]; linarith
  have he : M6 m z = 897006*u^5 + 18911073*u^4*z + 146311176*u^3*z^2 + 463916792*u^2*z^3 + 390402752*u*z^4 + 172765904*z^5 := by dsimp [u,M6]; ring
  rw [he]
  positivity
theorem M6_positive (m z : ℝ) (hz : 0<z) (hm : 0≤m) : 0<M6 m z := by
  by_cases h3 : m≤3*z
  · exact M6_0_3 m z hz (by linarith) h3
  ·
    by_cases h4 : m≤4*z
    · exact M6_3_4 m z hz (by linarith) h4
    · exact M6_tail m z hz (by linarith)
#print axioms M6_positive
theorem lemma_one (m z n : ℝ) (hz : 0<z) (hm : 0≤m) (_hn : 0≤n) :
    0<M1 m z ∧ 0<M2 m z ∧ 0<M3 m z ∧ 0<M4 m z ∧ 0<M5 m z ∧ 0<M6 m z :=
  ⟨M1_positive m z hz hm,M2_positive m z hz hm,M3_positive m z hz hm,M4_positive m z hz hm,M5_positive m z hz hm,M6_positive m z hz hm⟩
#print axioms lemma_one
end LeanMathProofs.Range1201_1250.N1205
