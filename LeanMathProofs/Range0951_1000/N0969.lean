import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic
/- Nikolova–Varošanec, JMI12 (2018), Theorem 7 Eq(15)–(16) p331,
   https://files.ele-math.com/articles/jmi-12-24.pdf#page=7.
   Cross-functional Pólya–Szegő with pointwise variable bounds. -/
namespace LeanMathProofs.Range0951_1000.N0969
variable {ι:Type*} (S:Submodule ℝ (ι→ℝ))
def Positive (A:S→ₗ[ℝ]ℝ) := ∀ x:S,(∀ i,0≤x.val i)→0≤A x
theorem solution (A B:S→ₗ[ℝ]ℝ) (hA:Positive S A) (hB:Positive S B)
    (f2 g2 pp qq pf1 pf2 qg1 qg2:S) (f g p1 p2 q1 q2:ι→ℝ)
    (h:∀ i,0<p1 i∧p1 i≤f i∧f i≤p2 i∧0<q1 i∧q1 i≤g i∧g i≤q2 i)
    (hf:∀ i,f2.val i=f i^2) (hg:∀ i,g2.val i=g i^2)
    (hpp:∀ i,pp.val i=p1 i*p2 i) (hqq:∀ i,qq.val i=q1 i*q2 i)
    (hp1:∀ i,pf1.val i=p1 i*f i) (hp2:∀ i,pf2.val i=p2 i*f i)
    (hq1:∀ i,qg1.val i=q1 i*g i) (hq2:∀ i,qg2.val i=q2 i*g i) :
    A f2*B qq*B g2*A pp≤(A pf1*B qg1+A pf2*B qg2)^2/4 := by
  have K (j:ι):0≤q1 j*g j*A pf1+q2 j*g j*A pf2-q1 j*q2 j*A f2-g j^2*A pp := by
    have P:=hA ((q1 j*g j) • pf1+(q2 j*g j) • pf2-(q1 j*q2 j) • f2-(g j^2) • pp) (by
      intro i
      change 0≤q1 j*g j*pf1.val i+q2 j*g j*pf2.val i-q1 j*q2 j*f2.val i-g j^2*pp.val i
      rw [hp1,hp2,hf,hpp]
      rcases h i with ⟨hp,hl,hu,_,_,_⟩
      rcases h j with ⟨_,_,_,hq,gl,gu⟩
      have hp2:0≤p2 i:=hp.le.trans (hl.trans hu)
      have hq2:0≤q2 j:=hq.le.trans (gl.trans gu)
      have P:0≤p2 i*g j-q1 j*f i:=sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu hq.le).trans (by rw [mul_comm (q1 j)]; exact mul_le_mul_of_nonneg_left gl hp2))
      have Q:0≤q2 j*f i-p1 i*g j:=sub_nonneg.mpr ((mul_le_mul_of_nonneg_left gu hp.le).trans (by rw [mul_comm (p1 i)]; exact mul_le_mul_of_nonneg_left hl hq2))
      nlinarith only [mul_nonneg P Q])
    simpa [map_smul,smul_eq_mul] using P
  have P:=hB (A pf1 • qg1+A pf2 • qg2-A f2 • qq-A pp • g2) (by
    intro j
    change 0≤A pf1*qg1.val j+A pf2*qg2.val j-A f2*qq.val j-A pp*g2.val j
    rw [hq1,hq2,hqq,hg]; nlinarith only [K j])
  simp only [map_smul,map_add,map_sub,smul_eq_mul] at P
  have X:0≤A f2*B qq:=mul_nonneg (hA _ (by intro i; rw [hf]; positivity)) (hB _ (by intro i;rw [hqq]; exact mul_nonneg (h i).2.2.2.1.le ((h i).2.2.2.1.le.trans ((h i).2.2.2.2.1.trans (h i).2.2.2.2.2))))
  have Y:0≤A pp*B g2:=mul_nonneg (hA _ (by intro i;rw [hpp];exact mul_nonneg (h i).1.le ((h i).1.le.trans ((h i).2.1.trans (h i).2.2.1)))) (hB _ (by intro i;rw [hg];positivity))
  nlinarith [sq_nonneg (A f2*B qq-A pp*B g2)]
theorem constant_bounds (A B:S→ₗ[ℝ]ℝ) (hA:Positive S A) (hB:Positive S B)
    (one f g f2 g2:S) (m M n N:ℝ)
    (h:∀ i,m≤f.val i∧f.val i≤M∧n≤g.val i∧g.val i≤N)
    (hm:0<m) (hn:0<n)
    (h1:∀ i,one.val i=1) (hf:∀ i,f2.val i=f.val i^2) (hg:∀ i,g2.val i=g.val i^2) :
    A f2*B one*B g2*A one≤(m*n+M*N)^2/(4*m*n*M*N)*(A f)^2*(B g)^2 := by
  by_cases hi:Nonempty ι
  · obtain ⟨i⟩:=hi
    have hM:0<M:=hm.trans_le ((h i).1.trans (h i).2.1)
    have hN:0<N:=hn.trans_le ((h i).2.2.1.trans (h i).2.2.2)
    have P:=solution S A B hA hB f2 g2 ((m*M) • one) ((n*N) • one) (m • f) (M • f) (n • g) (N • g)
      f.val g.val (fun _=>m) (fun _=>M) (fun _=>n) (fun _=>N) (by intro j; exact ⟨hm,(h j).1,(h j).2.1,hn,(h j).2.2.1,(h j).2.2.2⟩) hf hg
      (by intro j;change m*M*one.val j=m*M;rw [h1,mul_one])
      (by intro j;change n*N*one.val j=n*N;rw [h1,mul_one])
      (by intro j;rfl) (by intro j;rfl) (by intro j;rfl) (by intro j;rfl)
    simp only [map_smul,smul_eq_mul] at P
    have K:0<4*m*n*M*N:=by positivity
    -- Rearrange positive factors without division on the target.
    have R:(m*n+M*N)^2/(4*m*n*M*N)*(A f)^2*(B g)^2=((m*n+M*N)^2*(A f)^2*(B g)^2)/(4*m*n*M*N) := by ring
    rw [R,le_div_iff₀ K]
    nlinarith only [P]
  · haveI : IsEmpty ι := not_nonempty_iff.mp hi
    have Z (x:S):x=0 := by ext i; exact isEmptyElim i
    simp [Z]
#print axioms solution
#print axioms constant_bounds
end LeanMathProofs.Range0951_1000.N0969
