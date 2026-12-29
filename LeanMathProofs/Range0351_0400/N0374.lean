import Lean
/-! Lambrinos, Quasi proximal continuity (1973), axioms P1–P4,
https://doi.org/10.1017/S000497270004291X .
No symmetry. Singleton-nearness defines an idempotent closure.
A two-point order induces a genuinely asymmetric model.
-/
namespace LeanMathProofs.Range0351_0400.N0374
abbrev Pred (A : Type) := A → Prop
def empty {A : Type} : Pred A := fun _ => False
def singleton {A : Type} (x : A) : Pred A := fun y => y=x
def union {A : Type} (U V : Pred A) : Pred A := fun x => U x ∨ V x
def compl {A : Type} (U : Pred A) : Pred A := fun x => ¬ U x
def subset {A : Type} (U V : Pred A) := ∀ x, U x → V x

structure QP (X : Type) where
  nonempty : Nonempty X
  near : Pred X → Pred X → Prop
  emptyL : ∀ a, ¬ near empty a
  emptyR : ∀ a, ¬ near a empty
  point : ∀ x, near (singleton x) (singleton x)
  unionL : ∀ a b c, near (union a b) c ↔ near a c ∨ near b c
  unionR : ∀ a b c, near a (union b c) ↔ near a b ∨ near a c
  separation : ∀ a b, ¬ near a b → ∃ e, ¬ near a e ∧ ¬ near (compl e) b

variable {X : Type} (Q : QP X)
theorem monoL (a b c : Pred X) (hab : subset a b) (h : Q.near a c) : Q.near b c := by
  have e : union a b = b := by
    funext x
    apply propext
    exact ⟨fun h => h.elim (hab x) id,Or.inr⟩
  rw [← e]
  exact (Q.unionL a b c).mpr (Or.inl h)

theorem monoR (a b c : Pred X) (hbc : subset b c) (h : Q.near a b) : Q.near a c := by
  have e : union b c = c := by
    funext x
    apply propext
    exact ⟨fun h => h.elim (hbc x) id,Or.inr⟩
  rw [← e]
  exact (Q.unionR a b c).mpr (Or.inl h)

def closure (a : Pred X) : Pred X := fun x => Q.near (singleton x) a

theorem extensive (a : Pred X) : subset a (closure Q a) := by
  intro x hx
  apply monoR Q (singleton x) (singleton x) a _ (Q.point x)
  intro y hy
  exact hy.symm ▸ hx

theorem idempotent (a : Pred X) : closure Q (closure Q a)=closure Q a := by
  classical
  funext x
  apply propext
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    obtain ⟨e,h1,h2⟩ := Q.separation (singleton x) a h'
    have hs : subset (closure Q a) e := by
      intro y hy
      apply Classical.byContradiction
      intro hy'
      apply h2
      exact monoL Q (singleton y) (compl e) a (fun z hz => hz.symm ▸ hy') hy
    exact h1 (monoR Q (singleton x) (closure Q a) e hs h)
  · intro h
    exact extensive Q (closure Q a) x h

abbrev bLe (x y : Bool) := x=false ∨ y=true
def bNear (a b : Pred Bool) : Prop := ∃ x y, a x ∧ b y ∧ bLe x y

def model : QP Bool where
  nonempty := ⟨false⟩
  near := bNear
  emptyL := by intro a h; obtain ⟨x,y,hx,_,_⟩ := h; exact hx
  emptyR := by intro a h; obtain ⟨x,y,_,hy,_⟩ := h; exact hy
  point := by intro x; exact ⟨x,x,rfl,rfl,by cases x <;> decide⟩
  unionL := by
    intro a b c
    constructor
    · rintro ⟨x,y,hx,hy,hxy⟩
      exact hx.elim (fun h => Or.inl ⟨x,y,h,hy,hxy⟩) (fun h => Or.inr ⟨x,y,h,hy,hxy⟩)
    · rintro (⟨x,y,hx,hy,hxy⟩|⟨x,y,hx,hy,hxy⟩)
      · exact ⟨x,y,Or.inl hx,hy,hxy⟩
      · exact ⟨x,y,Or.inr hx,hy,hxy⟩
  unionR := by
    intro a b c
    constructor
    · rintro ⟨x,y,hx,hy,hxy⟩
      exact hy.elim (fun h => Or.inl ⟨x,y,hx,h,hxy⟩) (fun h => Or.inr ⟨x,y,hx,h,hxy⟩)
    · rintro (⟨x,y,hx,hy,hxy⟩|⟨x,y,hx,hy,hxy⟩)
      · exact ⟨x,y,hx,Or.inl hy,hxy⟩
      · exact ⟨x,y,hx,Or.inr hy,hxy⟩
  separation := by
    classical
    intro a b h
    let e : Pred Bool := fun y => ¬ ∃ x, a x ∧ bLe x y
    refine ⟨e,?_,?_⟩
    · rintro ⟨x,y,hx,hy,hxy⟩
      exact hy ⟨x,hx,hxy⟩
    · rintro ⟨x,y,hx,hy,hxy⟩
      have h' : ∃ u, a u ∧ bLe u x := Classical.byContradiction hx
      obtain ⟨u,hu,hux⟩ := h'
      apply h
      refine ⟨u,y,hu,hy,?_⟩
      cases u <;> cases x <;> cases y <;> simp_all

theorem notSymm : model.near (singleton false) (singleton true) ∧
    ¬ model.near (singleton true) (singleton false) := by
  constructor
  · exact ⟨false,true,rfl,rfl,by decide⟩
  · rintro ⟨x,y,hx,hy,hxy⟩
    change x=true at hx
    change y=false at hy
    subst x; subst y
    exact (by decide : ¬ bLe true false) hxy

/-! Supplemental finite counterexample to the already-known false
neighbourhood assertion cited by Lambrinos (1973), Remark I and Theorem 6.
The earlier claim is that a diagonal-containing mixed-open subset
(product of a quasi-uniform topology and its inverse) always has forward
neighbourhood sections. Lambrinos disproved it on ℝ. Here the two-point
order gives an independently checked finite countermodel, not a new
discovery of the error. Downsets and upsets are the forward and inverse
topologies of the principal downward quasi-uniformity.
-/
def mixedOpen (G : Bool → Bool → Prop) :=
  ∀ x y x' y', G x y → bLe x' x → bLe y y' → G x' y'

def forwardNeighbourhood (x : Bool) (S : Pred Bool) :=
  ∀ y, bLe y x → S y

abbrev Gdiag (x y : Bool) := bLe x y

theorem correctedSection (G : Bool → Bool → Prop) (h : mixedOpen G) :
    ∀ x y z, G x y → bLe y z → G x z := by
  intro x y z hxy hyz
  exact h x y x z hxy (by cases x <;> decide) hyz

theorem finiteFalseNeighbourhood :
    (∀ x, Gdiag x x) ∧ mixedOpen Gdiag ∧
      ¬ forwardNeighbourhood true (Gdiag true) := by
  refine ⟨by decide,?_,?_⟩
  · unfold mixedOpen
    change ∀ x y x' y' : Bool, bLe x y → bLe x' x → bLe y y' → bLe x' y'
    decide
  · intro h
    have hf := h false (by decide)
    exact (by decide : ¬ bLe true false) hf

#print axioms correctedSection
#print axioms finiteFalseNeighbourhood
#print axioms monoL
#print axioms monoR
#print axioms extensive
#print axioms idempotent
#print axioms model
#print axioms notSymm
end LeanMathProofs.Range0351_0400.N0374
