import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0351_0400.N0361
-- Zero-based digits a,...,f correspond to decimal digits a+1,...,f+1.
abbrev Digits := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6
def rank (d : Digits) : ℕ :=
  let (a,b,c,e,f,g) := d
  a.val*7776+b.val*1296+c.val*216+e.val*36+f.val*6+g.val
def number (d : Digits) : ℕ :=
  let (a,b,c,e,f,g) := d
  (a.val+1)*100000+(b.val+1)*10000+(c.val+1)*1000+
  (e.val+1)*100+(f.val+1)*10+g.val+1
theorem rank_bound (d : Digits) : rank d<46656 := by
  obtain ⟨a,b,c,e,f,g⟩ := d
  simp [rank]
  have := a.isLt; have := b.isLt; have := c.isLt
  have := e.isLt; have := f.isLt; have := g.isLt
  omega
theorem rank_order (p q : Digits) : rank p<rank q ↔ number p<number q := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  obtain ⟨g,h,i,j,k,l⟩ := q
  simp [rank,number]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := e.isLt; have := f.isLt
  have := g.isLt; have := h.isLt; have := i.isLt; have := j.isLt; have := k.isLt; have := l.isLt
  omega
theorem rank_surj (r : ℕ) (hr : r<46656) : ∃ d : Digits, rank d=r := by
  refine ⟨(⟨r/7776,by omega⟩,⟨r/1296%6,by omega⟩,
    ⟨r/216%6,by omega⟩,⟨r/36%6,by omega⟩,⟨r/6%6,by omega⟩,⟨r%6,by omega⟩),?_⟩
  simp [rank]
  omega
theorem result : ∃ d : Digits, rank d=2017 ∧ number d=124312 := by
  exact ⟨(0,1,3,2,0,1),by decide,by decide⟩
theorem unique (d : Digits) (h : rank d=2017) : number d=124312 := by
  obtain ⟨e,he,hn⟩:=result
  have h₁ : ¬number d<number e := by rw [← rank_order,h,he]; omega
  have h₂ : ¬number e<number d := by rw [← rank_order,h,he]; omega
  omega
end LeanMathProofs.Range0351_0400.N0361
#print axioms LeanMathProofs.Range0351_0400.N0361.rank_bound
#print axioms LeanMathProofs.Range0351_0400.N0361.rank_order
#print axioms LeanMathProofs.Range0351_0400.N0361.rank_surj
#print axioms LeanMathProofs.Range0351_0400.N0361.result
#print axioms LeanMathProofs.Range0351_0400.N0361.unique
