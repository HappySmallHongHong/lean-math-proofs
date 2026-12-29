import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
/-! Marcus, Contextual Grammars (1969), pp.1–4, definition (1) and
conditions alpha,beta, Propositions3–5:
https://aclanthology.org/C69-4801.pdf
Finite initial words, finite pairs of context words, language is the least
set containing the former and closed under wrapping by the latter.
Printed p.4 proof of Prop.3 uses base {a}, context (empty,b); this actually
generates a b^n (n≥0), not a b^n (n≥1) as stated on p.3.
Correct Prop.3 by using base {ab} and context (empty,b).
Prop.4 is a separate balanced language a^n b^n (n≥1), with base {ab} and context (a,b).
-/
namespace LeanMathProofs.Corrections.C0020
structure Grammar (A : Type*) [DecidableEq A] [Fintype A] where
  base : Finset (List A)
  contexts : Finset (List A × List A)

variable {A : Type*} [DecidableEq A] [Fintype A]
inductive Generated (G : Grammar A) : List A → Prop
  | base {w} : w ∈ G.base → Generated G w
  | wrap {u v w} : (u,v) ∈ G.contexts → Generated G w → Generated G (u++w++v)

theorem least (G : Grammar A) (L : Set (List A)) (hb : ∀ w ∈ G.base, w ∈ L)
    (hc : ∀ u v, (u,v) ∈ G.contexts → ∀ w ∈ L, u++w++v ∈ L)
    (w : List A) (h : Generated G w) : w ∈ L := by
  induction h with
  | base h => exact hb _ h
  | wrap h _ ih => exact hc _ _ h _ ih

def iterWrap (u v w : List A) : ℕ → List A
  | 0 => w
  | n+1 => u++iterWrap u v w n++v

theorem grows (G : Grammar A) (w u v : List A) (hw : w ∈ G.base)
    (hc : (u,v) ∈ G.contexts) (h : 0 < u.length + v.length) :
    Function.Injective (iterWrap u v w) ∧ ∀ n, Generated G (iterWrap u v w n) := by
  have len (n : ℕ) : (iterWrap u v w n).length = w.length+n*(u.length+v.length) := by
    induction n with
    | zero => simp [iterWrap]
    | succ n ih => simp [iterWrap,ih,Nat.succ_mul]; omega
  refine ⟨?_,?_⟩
  · intro n m hm
    have hh := congrArg List.length hm
    rw [len,len] at hh
    exact Nat.eq_of_mul_eq_mul_right h (Nat.add_left_cancel hh)
  · intro n
    induction n with
    | zero => exact Generated.base hw
    | succ n ih => exact Generated.wrap hc ih

def printed : Grammar Bool := ⟨{[true]},{([], [false])}⟩
def corrected : Grammar Bool := ⟨{[true,false]},{([], [false])}⟩
def balanced : Grammar Bool := ⟨{[true,false]},{([true],[false])}⟩

theorem printedLanguage (w : List Bool) :
    Generated printed w ↔ ∃ n : ℕ, w = true :: List.replicate n false := by
  constructor
  · intro h
    induction h with
    | @base word h =>
      have e : word = ([true] : List Bool) := by simpa [printed] using h
      exact ⟨0,e⟩
    | @wrap u v w h _ ih =>
      have e : (u,v) = ([],[false]) := by simpa [printed] using h
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨n,rfl⟩ := ih
      refine ⟨n+1,?_⟩
      simp [List.replicate_succ']
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact Generated.base (by decide)
    | succ n ih =>
      have h := Generated.wrap (G := printed) (u := []) (v := [false]) (by decide) ih
      simpa [List.replicate_succ'] using h

theorem correctedLanguage (w : List Bool) :
    Generated corrected w ↔ ∃ n : ℕ, w = true :: List.replicate (n+1) false := by
  constructor
  · intro h
    induction h with
    | @base word h =>
      have e : word = ([true,false] : List Bool) := by simpa [corrected] using h
      exact ⟨0,e⟩
    | @wrap u v w h _ ih =>
      have e : (u,v) = ([],[false]) := by simpa [corrected] using h
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨n,rfl⟩ := ih
      refine ⟨n+1,?_⟩
      simp [List.replicate_succ']
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact Generated.base (by decide)
    | succ n ih =>
      have h := Generated.wrap (G := corrected) (u := []) (v := [false]) (by decide) ih
      simpa [List.replicate_succ'] using h

theorem balancedLanguage (w : List Bool) :
    Generated balanced w ↔ ∃ n : ℕ, w = List.replicate (n+1) true ++ List.replicate (n+1) false := by
  constructor
  · intro h
    induction h with
    | @base word h =>
      have e : word = ([true,false] : List Bool) := by simpa [balanced] using h
      exact ⟨0,e⟩
    | @wrap u v w h _ ih =>
      have e : (u,v) = ([true],[false]) := by simpa [balanced] using h
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨n,rfl⟩ := ih
      refine ⟨n+1,?_⟩
      rw [List.replicate_succ (n := n+1) (a := true), List.replicate_succ' (n := n+1) (a := false)]
      simp [List.append_assoc]
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact Generated.base (by decide)
    | succ n ih =>
      have h := Generated.wrap (G := balanced) (u := [true]) (v := [false]) (by decide) ih
      rw [List.replicate_succ, List.replicate_succ' (n := n+1) (a := false)]
      simpa [List.append_assoc] using h

theorem printedCounterexample : Generated printed [true] ∧ ¬ Generated corrected [true] := by
  constructor
  · exact Generated.base (by decide)
  · intro h
    obtain ⟨n,hn⟩ := (correctedLanguage _).mp h
    have he := congrArg List.length hn
    simp at he
#print axioms least
#print axioms grows
#print axioms printedLanguage
#print axioms correctedLanguage
#print axioms balancedLanguage
#print axioms printedCounterexample
end LeanMathProofs.Corrections.C0020
