import Lean
/- Source: https://www.jams.jp/scm/contents/Vol-4-7/4-61.pdf#page=2
Kondo hyper-BCK HK1–HK4. Prove exchange of the lifted hyperproduct on
arbitrary subsets and closure under nonempty hyperproducts.
-/
namespace LeanMathProofs.Range0201_0250.N0250
abbrev sing {α : Type} [DecidableEq α] (a : α) : α → Prop := fun x => x=a
abbrev prod {α : Type} (op : α→α→α→Prop) (A B : α→Prop) (c : α) :=
  ∃ a b, A a ∧ B b ∧ op a b c
abbrev dominates {α : Type} (op : α→α→α→Prop) (z : α) (A B : α→Prop) :=
  ∀ a, A a → ∃ b, B b ∧ op a b z
structure HB (α : Type) [DecidableEq α] where
  op : α → α → α → Prop
  z : α
  nonempty : ∀ a b, ∃ c, op a b c
  hk1 : ∀ x y w, dominates op z (prod op (op x w) (op y w)) (op x y)
  hk2 : ∀ x y w c, prod op (op x y) (sing w) c ↔ prod op (op x w) (sing y) c
  hk3 : ∀ x, dominates op z (prod op (sing x) (fun _=>True)) (sing x)
  hk4 : ∀ x y, op x y z → op y x z → x=y
theorem liftExchange {α} [DecidableEq α] (H : HB α) (A B C : α→Prop) :
    prod H.op (prod H.op A B) C = prod H.op (prod H.op A C) B := by
  funext p; apply propext
  constructor
  · rintro ⟨t,c,⟨a,b,ha,hb,h1⟩,hc,h2⟩
    have h := (H.hk2 a b c p).mp ⟨t,c,h1,rfl,h2⟩
    obtain ⟨u,j,hu,hj,hm⟩ := h
    subst j
    exact ⟨u,b,⟨a,c,ha,hc,hu⟩,hb,hm⟩
  · rintro ⟨t,b,⟨a,c,ha,hc,h1⟩,hb,h2⟩
    have h := (H.hk2 a c b p).mp ⟨t,b,h1,rfl,h2⟩
    obtain ⟨u,j,hu,hj,hm⟩ := h
    subst j
    exact ⟨u,c,⟨a,b,ha,hb,hu⟩,hc,hm⟩
theorem liftNonempty {α} [DecidableEq α] (H : HB α) (A B : α→Prop)
    (ha : ∃ x,A x) (hb : ∃ y,B y) : ∃ z, prod H.op A B z := by
  obtain ⟨a,ha⟩ := ha; obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := H.nonempty a b
  exact ⟨c,a,b,ha,hb,hc⟩
def witness : HB Bool where
  op x y c := c=(x && !y)
  z := false
  nonempty := by decide
  hk1 := by decide
  hk2 := by decide
  hk3 := by decide
  hk4 := by decide
#print axioms liftExchange
#print axioms liftNonempty
#print axioms witness
end LeanMathProofs.Range0201_0250.N0250
