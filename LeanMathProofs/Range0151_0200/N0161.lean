import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Lemmas
import Mathlib.Tactic.NormNum

/-! Crux Mathematicorum 52(6), MA380. -/
namespace LeanMathProofs.Range0151_0200.N0161

def grows (a b : ℕ) : List ℕ → Prop
  | [] => True
  | c::cs => a+b<c ∧ grows b c cs

def valid (l : List ℕ) : Prop :=
  (∀ x∈l, 1≤x ∧ x≤8) ∧
  match l with
  | a::b::c::cs => a<b ∧ grows a b (c::cs)
  | _ => False

def digits : List ℕ := [1,2,3,4,5,6,7,8]
def triples : List (List ℕ) :=
  digits.flatMap (fun a => digits.flatMap (fun b => digits.map (fun c => [a,b,c])))
def quadruples : List (List ℕ) :=
  digits.flatMap (fun a => digits.flatMap (fun b =>
    digits.flatMap (fun c => digits.map (fun d => [a,b,c,d]))))

def goodTriple (l : List ℕ) : Bool :=
  match l with
  | [a,b,c] => decide (a<b ∧ a+b<c)
  | _ => false
def goodQuad (l : List ℕ) : Bool :=
  match l with
  | [a,b,c,d] => decide (a<b ∧ a+b<c ∧ b+c<d)
  | _ => false

def solutions : Finset (List ℕ) := ((triples.filter goodTriple) ++
  (quadruples.filter goodQuad)).toFinset

theorem complete (l : List ℕ) : l∈solutions ↔ valid l := by
  constructor
  · intro h
    simp only [solutions,List.mem_toFinset,List.mem_append,List.mem_filter] at h
    rcases h with ⟨ht,hg⟩|⟨hq,hg⟩
    · simp only [triples,List.mem_flatMap,List.mem_map] at ht
      obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := ht
      simp [digits,goodTriple,grows,valid] at ha hb hc hg ⊢
      omega
    · simp only [quadruples,List.mem_flatMap,List.mem_map] at hq
      obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hq
      simp [digits,goodQuad,grows,valid] at ha hb hc hd hg ⊢
      omega
  · rintro ⟨hbound,hg⟩
    match l with
    | [] => exact False.elim hg
    | [a] => exact False.elim hg
    | [a,b] => exact False.elim hg
    | [a,b,c] =>
      have ha := hbound a (by simp)
      have hb := hbound b (by simp)
      have hc := hbound c (by simp)
      simp [valid,grows] at hg
      simp only [solutions,List.mem_toFinset,List.mem_append,List.mem_filter]
      left
      refine ⟨?_,by simp [goodTriple,hg,grows]⟩
      simp only [triples,List.mem_flatMap,List.mem_map]
      exact ⟨a,by simp [digits]; omega,b,by simp [digits]; omega,
        c,by simp [digits]; omega,rfl⟩
    | [a,b,c,d] =>
      have ha := hbound a (by simp)
      have hb := hbound b (by simp)
      have hc := hbound c (by simp)
      have hd := hbound d (by simp)
      simp [valid,grows] at hg
      simp only [solutions,List.mem_toFinset,List.mem_append,List.mem_filter]
      right
      refine ⟨?_,by simp [goodQuad,hg,grows]⟩
      simp only [quadruples,List.mem_flatMap,List.mem_map]
      exact ⟨a,by simp [digits]; omega,b,by simp [digits]; omega,
        c,by simp [digits]; omega,d,by simp [digits]; omega,rfl⟩
    | a::b::c::d::e::xs =>
      have ha := hbound a (by simp)
      have hb := hbound b (by simp)
      have hc := hbound c (by simp)
      have hd := hbound d (by simp)
      have he := hbound e (by simp)
      simp [valid,grows] at hg
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem solution : solutions.card=25 := by decide +kernel
end LeanMathProofs.Range0151_0200.N0161
#print axioms LeanMathProofs.Range0151_0200.N0161.complete
#print axioms LeanMathProofs.Range0151_0200.N0161.solution
