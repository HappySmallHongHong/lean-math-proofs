import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/- Horváth, JMI20 (2026), Lemma4 pp1113–1114.
 DOI 10.7153/jmi-2026-20-66. Uniform convergence when a strictly
 increasing map is iterated by averaging it with its pseudo-inverse.
 The pseudo-inverse graph relation is equivalent to the printed
 sup{ψ(s)<t} ≤ χ(t) ≤ inf{ψ(s)>t} (empty sets use endpoints). -/
namespace LeanMathProofs.Range1101_1150.N1131
open Set Filter
def PInv (a b:ℝ) (f g:ℝ→ℝ):Prop :=
  ∀ x∈Icc a b,∀ t∈Icc a b,(f x<t→x≤g t)∧(t<f x→g t≤x)
private theorem antitoneGraph (a b:ℝ) (f g:ℝ→ℝ) (h:PInv a b f g)
    (hG:MapsTo g (Icc a b) (Icc a b)):MonotoneOn g (Icc a b):=by
  intro x hx y hy hxy
  by_contra! H
  have hxy':x<y:=lt_of_le_of_ne hxy (by intro e;subst y;linarith)
  let s:=(g x+g y)/2
  have hs:s∈Icc a b:=by
    have P:=hG hx
    have Q:=hG hy
    exact ⟨by dsimp [s];linarith [P.1,Q.1],by dsimp [s];linarith [P.2,Q.2]⟩
  have L:f s≤x:=by
    by_contra! K
    have O:=(h s hs x hx).2 K
    dsimp [s] at O
    linarith
  have U:y≤f s:=by
    by_contra! K
    have O:=(h s hs y hy).1 K
    dsimp [s] at O
    linarith
  linarith
private theorem reverse_between (a b:ℝ) (f g p q:ℝ→ℝ)
    (hfg:PInv a b f g) (hpq:PInv a b p q)
    (hf:MapsTo f (Icc a b) (Icc a b)) (hg:MapsTo g (Icc a b) (Icc a b))
    (hq:MapsTo q (Icc a b) (Icc a b)) (hp:StrictMonoOn p (Icc a b))
    (hbetween:∀ t∈Icc a b,min (f t) (g t)≤p t∧p t≤max (f t) (g t)):
    ∀ t∈Icc a b,min (f t) (g t)≤q t∧q t≤max (f t) (g t):=by
  intro t ht
  have A:=hf ht
  have B:=hg ht
  have Q:=hq ht
  constructor
  · by_contra! h
    let s:=(q t+min (f t) (g t))/2
    let r:=(q t+2*min (f t) (g t))/3
    have Hmin:min (f t) (g t)∈Icc a b:=⟨le_min A.1 B.1,(min_le_left _ _).trans A.2⟩
    have hs:s∈Icc a b:=⟨by dsimp [s];linarith [Q.1,Hmin.1],by dsimp [s];linarith [Q.2,Hmin.2]⟩
    have hr:r∈Icc a b:=⟨by dsimp [r];linarith [Q.1,Hmin.1],by dsimp [r];linarith [Q.2,Hmin.2]⟩
    have hsr:s<r:=by dsimp [s,r];linarith
    have L:t≤p s:=by
      by_contra! E
      have H:=(hpq s hs t ht).1 E
      dsimp [s] at H
      linarith
    have hRf:r<f t:=(show r<min (f t) (g t) by dsimp [r];linarith).trans_le (min_le_left _ _)
    have hRg:r<g t:=(show r<min (f t) (g t) by dsimp [r];linarith).trans_le (min_le_right _ _)
    have F:f r≤t:=by by_contra! K;exact (not_le_of_gt hRg) ((hfg r hr t ht).2 K)
    have G:g r≤t:=(hfg t ht r hr).2 hRf
    have U: p r≤t:=(hbetween r hr).2.trans (max_le F G)
    exact (not_lt_of_ge (U.trans L)) (hp hs hr hsr)
  · by_contra! h
    let s:=(q t+2*max (f t) (g t))/3
    let r:=(q t+max (f t) (g t))/2
    have Hmax:max (f t) (g t)∈Icc a b:=⟨A.1.trans (le_max_left _ _),max_le A.2 B.2⟩
    have hs:s∈Icc a b:=⟨by dsimp [s];linarith [Q.1,Hmax.1],by dsimp [s];linarith [Q.2,Hmax.2]⟩
    have hr:r∈Icc a b:=⟨by dsimp [r];linarith [Q.1,Hmax.1],by dsimp [r];linarith [Q.2,Hmax.2]⟩
    have hsr:s<r:=by dsimp [s,r];linarith
    have U:p r≤t:=by
      by_contra! E
      have H:=(hpq r hr t ht).2 E
      dsimp [r] at H
      linarith
    have hSf:f t<s:=(le_max_left _ _).trans_lt (show max (f t) (g t)<s by dsimp [s];linarith)
    have hSg:g t<s:=(le_max_right _ _).trans_lt (show max (f t) (g t)<s by dsimp [s];linarith)
    have F:t≤f s:=by by_contra! K;exact (not_le_of_gt hSg) ((hfg s hs t ht).1 K)
    have G:t≤g s:=(hfg t ht s hs).1 hSf
    have L:t≤p s:=(le_min F G).trans (hbetween s hs).1
    exact (not_lt_of_ge (U.trans L)) (hp hs hr hsr)
theorem solution (a b:ℝ) (hab:a<b) (f g:ℕ→ℝ→ℝ)
    (hf:∀ n,MapsTo (f n) (Icc a b) (Icc a b))
    (hg:∀ n,MapsTo (g n) (Icc a b) (Icc a b))
    (h0:StrictMonoOn (f 0) (Icc a b))
    (hinv:∀ n,PInv a b (f n) (g n))
    (hrec:∀ (n:ℕ) (t:ℝ),t∈Icc a b→f (n+1) t=(f n t+g n t)/2):
    (∀ (n:ℕ) (t:ℝ),t∈Icc a b→|f n t-t|≤(b-a)*(1/2:ℝ)^n∧|g n t-t|≤(b-a)*(1/2:ℝ)^n) ∧
    (∀ ε>0,∃ N:ℕ,∀ n≥N,∀ t∈Icc a b,|f n t-t|<ε∧|g n t-t|<ε) :=by
  have hs (n:ℕ):StrictMonoOn (f n) (Icc a b):=by
    induction n with
    | zero=>exact h0
    | succ n ih=>
      intro x hx y hy hxy
      rw [hrec n x hx,hrec n y hy]
      linarith [ih hx hy hxy,antitoneGraph a b (f n) (g n) (hinv n) (hg n) hx hy hxy.le]
  have H (n:ℕ) (t:ℝ) (ht:t∈Icc a b): |f n t-g n t|≤(b-a)*(1/2:ℝ)^n:=by
    induction n with
    | zero=>
      rw [pow_zero,mul_one,abs_le]
      have F:=hf 0 ht
      have G:=hg 0 ht
      exact ⟨by linarith [F.1,G.2],by linarith [F.2,G.1]⟩
    | succ n ih=>
      have P:∀ t∈Icc a b,min (f n t) (g n t)≤f (n+1) t∧f (n+1) t≤max (f n t) (g n t):=by
        intro s hss
        rw [hrec n s hss]
        rcases le_total (f n s) (g n s) with H|H
        · rw [min_eq_left H,max_eq_right H];constructor <;> linarith
        · rw [min_eq_right H,max_eq_left H];constructor <;> linarith
      have Q:=reverse_between a b (f n) (g n) (f (n+1)) (g (n+1)) (hinv n) (hinv (n+1))
        (hf n) (hg n) (hg (n+1)) (hs (n+1)) P t ht
      rw [hrec n t ht,pow_succ,abs_le]
      rw [abs_le] at ih
      rcases le_total (f n t) (g n t) with K|K
      · rw [min_eq_left K,max_eq_right K] at Q
        constructor <;> linarith [Q.1,Q.2,ih.1,ih.2]
      · rw [min_eq_right K,max_eq_left K] at Q
        constructor <;> linarith [Q.1,Q.2,ih.1,ih.2]
  have K (n:ℕ) (t:ℝ) (ht:t∈Icc a b):
      |f n t-t|≤(b-a)*(1/2:ℝ)^n∧|g n t-t|≤(b-a)*(1/2:ℝ)^n:=by
    have hh:=H n t ht
    rcases lt_trichotomy (f n t) t with l|e|u
    · have q:= (hinv n t ht t ht).1 l
      rw [abs_of_nonpos (sub_nonpos.mpr (l.le.trans q))] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr l.le),abs_of_nonneg (sub_nonneg.mpr q)]
      exact ⟨by linarith,by linarith⟩
    · rw [e] at hh ⊢
      simp only [sub_self,abs_zero]
      exact ⟨mul_nonneg (sub_nonneg.mpr hab.le) (by positivity),by simpa [abs_sub_comm] using hh⟩
    · have q:= (hinv n t ht t ht).2 u
      rw [abs_of_nonneg (sub_nonneg.mpr (q.trans u.le))] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr u.le),abs_of_nonpos (sub_nonpos.mpr q)]
      exact ⟨by linarith,by linarith⟩
  refine ⟨K,?_⟩
  intro ε hε
  have L: Tendsto (fun n:ℕ=>(b-a)*(1/2:ℝ)^n) atTop (nhds 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num: (1/2:ℝ)<1)).const_mul (b-a)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (L.eventually (gt_mem_nhds hε))
  exact ⟨N,fun n hn t ht=>⟨(K n t ht).1.trans_lt (hN n hn),(K n t ht).2.trans_lt (hN n hn)⟩⟩
#print axioms solution
end LeanMathProofs.Range1101_1150.N1131
