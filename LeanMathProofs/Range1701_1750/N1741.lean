import Mathlib
namespace LeanMathProofs.Range1701_1750.N1741
/- Cichacz and Zuazua, JCMCC129 (2026), Theorem2.5: small complete graphs K2,K3 impossible and K4 constructive, Observation2.4 weight width. -/
def lab (k s i:ℕ) := (s/k^i)%k+1
def edges (n:ℕ) := (List.range n).flatMap (fun i => ((List.range n).filter (i<·)).map (fun j=>(i,j)))
def counts (n k s:ℕ) := (List.range k).map (fun a=>((List.range (n+(edges n).length)).filter (fun i=>lab k s i==a+1)).length)
def w (n k s i:ℕ) := lab k s i + ((((edges n).zipIdx).filter (fun e=>e.1.1==i || e.1.2==i)).map (fun e=>lab k s (n+e.2))).sum
def valid (n k s:ℕ) : Bool :=
  let cs:=counts n k s
  cs.all (fun a=>cs.all (fun b=>decide (a≤b+1))) &&
  decide (((List.range n).map (w n k s)).Nodup)
theorem impossible2 : (List.range 1).all (fun s => !(valid 2 1 s))=true := by decide
theorem impossible3 : (List.range 64).all (fun s => !(valid 3 2 s))=true := by decide
def witnessCode : ℕ := ([(1:ℕ),1,1,2,1,2,2,3,3,3].zipIdx.map (fun x=>(x.1-1)*3^x.2)).sum
theorem witness4 : valid 4 3 witnessCode=true ∧ (List.range 4).map (w 4 3 witnessCode)=[6,8,9,10] := by decide
theorem width_bound (k:ℕ) (s:Finset ℕ) (hs:∀ x∈s,k+1≤x ∧ x≤k*(k+1)) :
    s.card≤k^2 := by
  have hsub : s⊆Finset.Icc (k+1) (k*(k+1)) := by
    intro x hx; exact Finset.mem_Icc.mpr (hs x hx)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have h : k*(k+1)+1 = k^2+(k+1) := by ring
  rw [h,Nat.add_sub_cancel] at hc
  exact hc
#print axioms impossible2
#print axioms impossible3
#print axioms witness4
#print axioms width_bound
end LeanMathProofs.Range1701_1750.N1741
