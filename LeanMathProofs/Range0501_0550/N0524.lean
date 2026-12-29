import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0524

abbrev Quint := ℕ × ℕ × ℕ × ℕ × ℕ

def pairs : Finset (ℕ×ℕ) :=
  (Finset.Icc 1 5 ×ˢ Finset.Icc 1 7).filter (fun p => p.2≠p.1 ∧ p.2≠p.1+2)

def quints : Finset Quint := pairs.image (fun p => (p.1+2,p.2,p.1,9,8))

def valid (a b c x y : ℕ) : Prop :=
    1≤a ∧ a≤9 ∧ 1≤b ∧ b≤9 ∧ 1≤c ∧ c≤9 ∧ 1≤x ∧ x≤9 ∧ 1≤y ∧ y≤9 ∧
    [a,b,c,x,y].Nodup ∧
    100*a+10*b+c=100*c+10*b+a+100+10*x+y

theorem characterization (a b c x y : ℕ) : (a,b,c,x,y)∈quints ↔ valid a b c x y := by
  constructor
  · intro h
    simp only [quints,Finset.mem_image,pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    obtain ⟨⟨p,q⟩,⟨⟨hp,hq⟩,hneq,hneq'⟩,he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    simp [valid,List.nodup_cons] at *
    omega
  · intro h
    unfold valid at h
    rcases h with ⟨ha,ha',hb,hb',hc,hc',hx,hx',hy,hy',hn,he⟩
    have hac : a=c+2 := by omega
    have hh : a=c+2 ∧ x=9 ∧ y=8 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := hh
    simp [List.nodup_cons] at hn
    simp only [quints,Finset.mem_image,pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    refine ⟨(c,b),?_,rfl⟩
    simp
    omega

theorem count : quints.card=25 := by decide +kernel

#print axioms characterization
#print axioms count
end LeanMathProofs.Range0501_0550.N0524
