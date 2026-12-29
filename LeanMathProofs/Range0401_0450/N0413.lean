import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0413

/-- Normalized angles, increasing counterclockwise from a fixed cut. -/
def configuration {n : ℕ} (f : Fin n → ℝ) : Prop :=
  StrictMono f ∧ (∀ i, 0≤f i ∧ f i<1) ∧
    ∀ i j, f j-f i ≠ 1/2

def onMinorArc {n : ℕ} (f : Fin n → ℝ) (a b k : Fin n) : Prop :=
  (f b-f a<1/2 ∧ a<k ∧ k<b) ∨
  (1/2<f b-f a ∧ (k<a ∨ b<k))

def hasThree {n : ℕ} (f : Fin n → ℝ) : Prop :=
  ∃ a b u v w : Fin n, a<b ∧ u≠v ∧ v≠w ∧ u≠w ∧
    onMinorArc f a b u ∧ onMinorArc f a b v ∧ onMinorArc f a b w

theorem eight_suffice (f : Fin 8 → ℝ) (h : configuration f) : hasThree f := by
  rcases lt_or_gt_of_ne (h.2.2 0 4) with hlt|hgt
  · exact ⟨0,4,1,2,3,by decide,by decide,by decide,by decide,
      Or.inl ⟨hlt,by decide,by decide⟩,Or.inl ⟨hlt,by decide,by decide⟩,
      Or.inl ⟨hlt,by decide,by decide⟩⟩
  · exact ⟨0,4,5,6,7,by decide,by decide,by decide,by decide,
      Or.inr ⟨hgt,Or.inr (by decide)⟩,Or.inr ⟨hgt,Or.inr (by decide)⟩,
      Or.inr ⟨hgt,Or.inr (by decide)⟩⟩

noncomputable def regularSubset (n : ℕ) : Fin n → ℝ := fun i => (i.val:ℝ)/7

theorem smaller_fail (n : ℕ) (hn : n<8) :
    configuration (regularSubset n) ∧ ¬ hasThree (regularSubset n) := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro i j hij
      dsimp [regularSubset]
      have hh : (i.val:ℝ)<j.val := by exact_mod_cast hij
      linarith
    · intro i
      dsimp [regularSubset]
      have hi : (i.val:ℝ)<7 := by
        exact_mod_cast (show i.val<7 by have htmp := i.isLt; omega)
      constructor <;> linarith [show (0:ℝ)≤ i.val by positivity]
    · intro i j h
      dsimp [regularSubset] at h
      have hh : (2*(j.val:ℤ)-2*(i.val:ℤ):ℝ)=7 := by push_cast; linarith
      have hI : 2*(j.val:ℤ)-2*(i.val:ℤ)=7 := by exact_mod_cast hh
      omega
  · rintro ⟨a,b,u,v,w,hab,huv,hvw,huw,ha,hb,hc⟩
    unfold onMinorArc regularSubset at ha hb hc
    have hab' : a.val<b.val := hab
    have h1 : a.val<7 := by have htmp := a.isLt; omega
    have h2 : b.val<7 := by have htmp := b.isLt; omega
    have h3 : u.val<7 := by have htmp := u.isLt; omega
    have h4 : v.val<7 := by have htmp := v.isLt; omega
    have h5 : w.val<7 := by have htmp := w.isLt; omega
    have hne1 : u.val≠v.val := fun e => huv (Fin.ext e)
    have hne2 : v.val≠w.val := fun e => hvw (Fin.ext e)
    have hne3 : u.val≠w.val := fun e => huw (Fin.ext e)
    have convert (k : Fin n) (hk :
        ((b.val:ℝ)/7-(a.val:ℝ)/7<1/2 ∧ a<k ∧ k<b) ∨
        (1/2<(b.val:ℝ)/7-(a.val:ℝ)/7 ∧ (k<a ∨ b<k))) :
        (b.val≤a.val+3 ∧ a.val<k.val ∧ k.val<b.val) ∨
        (a.val+4≤b.val ∧ (k.val<a.val ∨ b.val<k.val)) := by
      rcases hk with ⟨hg,hx,hy⟩|⟨hg,hx⟩
      · left
        have hh : (2*b.val:ℝ)<2*a.val+7 := by linarith
        have hh' : 2*b.val<2*a.val+7 := by exact_mod_cast hh
        exact ⟨by omega,hx,hy⟩
      · right
        have hh : (2*a.val:ℝ)+7<2*b.val := by linarith
        have hh' : 2*a.val+7<2*b.val := by exact_mod_cast hh
        exact ⟨by omega,hx⟩
    have ha' := convert u ha
    have hb' := convert v hb
    have hc' := convert w hc
    omega

#print axioms eight_suffice
#print axioms smaller_fail
end LeanMathProofs.Range0401_0450.N0413
