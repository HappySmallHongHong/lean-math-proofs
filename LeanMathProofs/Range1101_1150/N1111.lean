import Mathlib.Tactic
/-! CMS COMC 2007 A5, exam p.2, official solution pp.3–4.
https://cms.math.ca/wp-content/uploads/2024/06/comc2007-official-solutions-en.pdf#page=3
The list permutation directly represents the nine grid entries in row-major order. -/
namespace LeanMathProofs.Range1101_1150.N1111
def grand (a b c d e f g h k:ℕ) : ℕ :=
    (a+b+c)+(d+e+f)+(g+h+k)+(a+d+g)+(b+e+h)+(c+f+k)+(a+e+k)+(c+e+g)
private theorem edge_lower (b d f h:ℕ) (hb:1≤b) (hd:1≤d) (hf:1≤f) (hh:1≤h)
    (hbd:b≠d) (hbf:b≠f) (hbh:b≠h) (hdf:d≠f) (hdh:d≠h) (hfh:f≠h) :
    10≤b+d+f+h := by omega
private theorem value_bounds (x:ℕ) (hx:x∈[1,2,3,4,5,6,7,8,9]) : 1≤x ∧ x≤9 := by
  simp at hx
  omega
theorem upper (a b c d e f g h k:ℕ)
    (hp:List.Perm [a,b,c,d,e,f,g,h,k] [1,2,3,4,5,6,7,8,9]) :
    grand a b c d e f g h k≤134 := by
  have hs:=hp.sum_eq
  norm_num at hs
  have hn : ([a,b,c,d,e,f,g,h,k]:List ℕ).Nodup := hp.nodup_iff.mpr (by decide)
  simp at hn
  have mem (x:ℕ) (hx:x∈[a,b,c,d,e,f,g,h,k]) : 1≤x ∧ x≤9 := by
    exact value_bounds x (hp.mem_iff.mp hx)
  have hb:=mem b (by simp)
  have hd:=mem d (by simp)
  have hf:=mem f (by simp)
  have hh:=mem h (by simp)
  have he:=mem e (by simp)
  have hbd:b≠d := by tauto
  have hbf:b≠f := by tauto
  have hbh:b≠h := by tauto
  have hdf:d≠f := by tauto
  have hdh:d≠h := by tauto
  have hfh:f≠h := by tauto
  have hm := edge_lower b d f h hb.1 hd.1 hf.1 hh.1 hbd hbf hbh hdf hdh hfh
  clear hn hbd hbf hbh hdf hdh hfh
  unfold grand
  omega
theorem attained :
    List.Perm ([5,1,6,2,9,3,7,4,8]:List ℕ) [1,2,3,4,5,6,7,8,9] ∧
    grand 5 1 6 2 9 3 7 4 8=134 := by decide
#print axioms upper
#print axioms attained
end LeanMathProofs.Range1101_1150.N1111
