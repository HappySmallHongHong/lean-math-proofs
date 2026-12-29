import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0513
def reverse4 (n : ℕ) := 1000*(n%10)+100*((n/10)%10)+10*((n/100)%10)+n/1000
private theorem digits (a b c d : ℕ) (ha : 1≤a) (ha9 : a≤9)
    (hb9 : b≤9) (hc9 : c≤9) (hd : 1≤d) (hd9 : d≤9)
    (he : 1000*d+100*c+10*b+a=4*(1000*a+100*b+10*c+d)+3) :
    a=1∧b=9∧c=9∧d=7 := by
  have ha2 : a≤2 := by omega
  have haodd : a%2=1 := by omega
  have haeq : a=1 := by omega
  have hd4 : 4≤d := by omega
  have hdeq : d=7 := by omega
  have hb9' : b=9 := by omega
  have hc9' : c=9 := by omega
  exact ⟨haeq,hb9',hc9',hdeq⟩
theorem solution (n : ℕ) (hn : 1000≤n) (hn' : n<10000) (h0 : n%10≠0) :
    reverse4 n=4*n+3 ↔ n=1997 := by
  constructor
  · intro h
    let a:=n/1000
    let b:=(n/100)%10
    let c:=(n/10)%10
    let d:=n%10
    have hnd : n=1000*a+100*b+10*c+d := by dsimp [a,b,c,d]; omega
    have ha1 : 1≤a := by dsimp [a]; omega
    have ha9 : a≤9 := by dsimp [a]; omega
    have hb9 : b≤9 := by dsimp [b]; omega
    have hc9 : c≤9 := by dsimp [c]; omega
    have hd1 : 1≤d := by dsimp [d]; omega
    have hd9 : d≤9 := by dsimp [d]; omega
    have he : 1000*d+100*c+10*b+a=4*n+3 := h
    have hf : 1000*d+100*c+10*b+a=4*(1000*a+100*b+10*c+d)+3 := by
      rw [←hnd]; exact he
    obtain ⟨h1,h2,h3,h4⟩:=digits a b c d ha1 ha9 hb9 hc9 hd1 hd9 hf
    rw [h1,h2,h3,h4] at hnd
    exact hnd
  · rintro rfl; decide
#print axioms solution
end LeanMathProofs.Range0501_0550.N0513
