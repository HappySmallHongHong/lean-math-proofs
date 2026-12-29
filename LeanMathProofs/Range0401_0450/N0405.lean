import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# CIMC 2019 B3(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019CIMC.html
Chocolate amounts for left, middle, right tables are 9,19,25.
If current occupancies are (a,b,c), next person's potential shares
are 9/(a+1),19/(b+1),25/(c+1); ties go to the leftmost.
Cross multiplication by positive denominators exactly represents the
same rational comparison. Start empty, update for each earlier person,
then determine where person 2019 sits.
-/
namespace LeanMathProofs.Range0401_0450.N0405
abbrev State := ℕ×ℕ×ℕ
def choice (s : State) : ℕ :=
  let (a,b,c) := s
  if 19*(a+1)≤9*(b+1) ∧ 25*(a+1)≤9*(c+1) then 0
  else if 25*(b+1)≤19*(c+1) then 1 else 2
def step (s : State) : State :=
  let (a,b,c) := s
  if choice s=0 then (a+1,b,c)
  else if choice s=1 then (a,b+1,c) else (a,b,c+1)
def advance : ℕ → State → State
  | 0,s => s
  | n+1,s => advance n (step s)

theorem advance_add (m n : ℕ) (s : State) :
    advance (m+n) s=advance n (advance m s) := by
  induction m generalizing s with
  | zero => simp [advance]
  | succ m ih => rw [Nat.succ_add,advance,advance,ih]

theorem cross_compare (m n a b : ℕ) :
    n*(a+1)≤m*(b+1) ↔ (n:ℚ)/((b:ℚ)+1)≤(m:ℚ)/((a:ℚ)+1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show n*(a+1)≤m*(b+1) ↔ n*(a+1)≤m*(b+1) from Iff.rfl)

theorem rational_choice (a b c : ℕ) :
    choice (a,b,c) =
    (if (19:ℚ)/((b:ℚ)+1) ≤ 9/((a:ℚ)+1) ∧
        (25:ℚ)/((c:ℚ)+1) ≤ 9/((a:ℚ)+1) then 0
     else if (25:ℚ)/((c:ℚ)+1) ≤ 19/((b:ℚ)+1) then 1 else 2) := by
  change (if 19*(a+1)≤9*(b+1) ∧ 25*(a+1)≤9*(c+1) then (0:ℕ)
      else if 25*(b+1)≤19*(c+1) then 1 else 2) = _
  simp only [cross_compare 9 19 a b,cross_compare 9 25 a c,cross_compare 19 25 b c]
  norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem state_before_2019 : advance 2018 (0,0,0)=(342,724,952) := by
  have h0 : advance 50 (0,0,0)=(8,18,24) := by decide
  have h1 : advance 50 (8,18,24)=(17,36,47) := by decide
  have h2 : advance 50 (17,36,47)=(25,54,71) := by decide
  have h3 : advance 50 (25,54,71)=(34,72,94) := by decide
  have h4 : advance 50 (34,72,94)=(42,90,118) := by decide
  have h5 : advance 50 (42,90,118)=(51,107,142) := by decide
  have h6 : advance 50 (51,107,142)=(59,126,165) := by decide
  have h7 : advance 50 (59,126,165)=(68,143,189) := by decide
  have h8 : advance 50 (68,143,189)=(76,161,213) := by decide
  have h9 : advance 50 (76,161,213)=(85,179,236) := by decide
  have h10 : advance 50 (85,179,236)=(93,197,260) := by decide
  have h11 : advance 50 (93,197,260)=(102,215,283) := by decide
  have h12 : advance 50 (102,215,283)=(110,233,307) := by decide
  have h13 : advance 50 (110,233,307)=(119,251,330) := by decide
  have h14 : advance 50 (119,251,330)=(127,269,354) := by decide
  have h15 : advance 50 (127,269,354)=(136,287,377) := by decide
  have h16 : advance 50 (136,287,377)=(144,305,401) := by decide
  have h17 : advance 50 (144,305,401)=(153,323,424) := by decide
  have h18 : advance 50 (153,323,424)=(161,341,448) := by decide
  have h19 : advance 50 (161,341,448)=(170,358,472) := by decide
  have h20 : advance 50 (170,358,472)=(178,376,496) := by decide
  have h21 : advance 50 (178,376,496)=(187,394,519) := by decide
  have h22 : advance 50 (187,394,519)=(195,412,543) := by decide
  have h23 : advance 50 (195,412,543)=(204,430,566) := by decide
  have h24 : advance 50 (204,430,566)=(212,448,590) := by decide
  have h25 : advance 50 (212,448,590)=(221,466,613) := by decide
  have h26 : advance 50 (221,466,613)=(229,484,637) := by decide
  have h27 : advance 50 (229,484,637)=(237,502,661) := by decide
  have h28 : advance 50 (237,502,661)=(246,520,684) := by decide
  have h29 : advance 50 (246,520,684)=(254,538,708) := by decide
  have h30 : advance 50 (254,538,708)=(263,556,731) := by decide
  have h31 : advance 50 (263,556,731)=(271,574,755) := by decide
  have h32 : advance 50 (271,574,755)=(280,592,778) := by decide
  have h33 : advance 50 (280,592,778)=(288,610,802) := by decide
  have h34 : advance 50 (288,610,802)=(297,627,826) := by decide
  have h35 : advance 50 (297,627,826)=(306,645,849) := by decide
  have h36 : advance 50 (306,645,849)=(314,663,873) := by decide
  have h37 : advance 50 (314,663,873)=(322,681,897) := by decide
  have h38 : advance 50 (322,681,897)=(331,699,920) := by decide
  have h39 : advance 50 (331,699,920)=(339,717,944) := by decide
  have h40 : advance 18 (339,717,944)=(342,724,952) := by decide
  calc
    _ = advance 1968 (8,18,24) := by simpa only [h0] using (advance_add 50 1968 (0,0,0))
    _ = advance 1918 (17,36,47) := by simpa only [h1] using (advance_add 50 1918 (8,18,24))
    _ = advance 1868 (25,54,71) := by simpa only [h2] using (advance_add 50 1868 (17,36,47))
    _ = advance 1818 (34,72,94) := by simpa only [h3] using (advance_add 50 1818 (25,54,71))
    _ = advance 1768 (42,90,118) := by simpa only [h4] using (advance_add 50 1768 (34,72,94))
    _ = advance 1718 (51,107,142) := by simpa only [h5] using (advance_add 50 1718 (42,90,118))
    _ = advance 1668 (59,126,165) := by simpa only [h6] using (advance_add 50 1668 (51,107,142))
    _ = advance 1618 (68,143,189) := by simpa only [h7] using (advance_add 50 1618 (59,126,165))
    _ = advance 1568 (76,161,213) := by simpa only [h8] using (advance_add 50 1568 (68,143,189))
    _ = advance 1518 (85,179,236) := by simpa only [h9] using (advance_add 50 1518 (76,161,213))
    _ = advance 1468 (93,197,260) := by simpa only [h10] using (advance_add 50 1468 (85,179,236))
    _ = advance 1418 (102,215,283) := by simpa only [h11] using (advance_add 50 1418 (93,197,260))
    _ = advance 1368 (110,233,307) := by simpa only [h12] using (advance_add 50 1368 (102,215,283))
    _ = advance 1318 (119,251,330) := by simpa only [h13] using (advance_add 50 1318 (110,233,307))
    _ = advance 1268 (127,269,354) := by simpa only [h14] using (advance_add 50 1268 (119,251,330))
    _ = advance 1218 (136,287,377) := by simpa only [h15] using (advance_add 50 1218 (127,269,354))
    _ = advance 1168 (144,305,401) := by simpa only [h16] using (advance_add 50 1168 (136,287,377))
    _ = advance 1118 (153,323,424) := by simpa only [h17] using (advance_add 50 1118 (144,305,401))
    _ = advance 1068 (161,341,448) := by simpa only [h18] using (advance_add 50 1068 (153,323,424))
    _ = advance 1018 (170,358,472) := by simpa only [h19] using (advance_add 50 1018 (161,341,448))
    _ = advance 968 (178,376,496) := by simpa only [h20] using (advance_add 50 968 (170,358,472))
    _ = advance 918 (187,394,519) := by simpa only [h21] using (advance_add 50 918 (178,376,496))
    _ = advance 868 (195,412,543) := by simpa only [h22] using (advance_add 50 868 (187,394,519))
    _ = advance 818 (204,430,566) := by simpa only [h23] using (advance_add 50 818 (195,412,543))
    _ = advance 768 (212,448,590) := by simpa only [h24] using (advance_add 50 768 (204,430,566))
    _ = advance 718 (221,466,613) := by simpa only [h25] using (advance_add 50 718 (212,448,590))
    _ = advance 668 (229,484,637) := by simpa only [h26] using (advance_add 50 668 (221,466,613))
    _ = advance 618 (237,502,661) := by simpa only [h27] using (advance_add 50 618 (229,484,637))
    _ = advance 568 (246,520,684) := by simpa only [h28] using (advance_add 50 568 (237,502,661))
    _ = advance 518 (254,538,708) := by simpa only [h29] using (advance_add 50 518 (246,520,684))
    _ = advance 468 (263,556,731) := by simpa only [h30] using (advance_add 50 468 (254,538,708))
    _ = advance 418 (271,574,755) := by simpa only [h31] using (advance_add 50 418 (263,556,731))
    _ = advance 368 (280,592,778) := by simpa only [h32] using (advance_add 50 368 (271,574,755))
    _ = advance 318 (288,610,802) := by simpa only [h33] using (advance_add 50 318 (280,592,778))
    _ = advance 268 (297,627,826) := by simpa only [h34] using (advance_add 50 268 (288,610,802))
    _ = advance 218 (306,645,849) := by simpa only [h35] using (advance_add 50 218 (297,627,826))
    _ = advance 168 (314,663,873) := by simpa only [h36] using (advance_add 50 168 (306,645,849))
    _ = advance 118 (322,681,897) := by simpa only [h37] using (advance_add 50 118 (314,663,873))
    _ = advance 68 (331,699,920) := by simpa only [h38] using (advance_add 50 68 (322,681,897))
    _ = advance 18 (339,717,944) := by simpa only [h39] using (advance_add 50 18 (331,699,920))
    _ = advance 0 (342,724,952) := by simpa only [h40] using (advance_add 18 0 (339,717,944))
    _ = _ := rfl
theorem next_table : choice (advance 2018 (0,0,0))=0 := by
  rw [state_before_2019]
  decide
#print axioms advance_add
#print axioms cross_compare
#print axioms rational_choice
#print axioms state_before_2019
#print axioms next_table
end LeanMathProofs.Range0401_0450.N0405
