import Lean
/-! Fréchet convergence axioms for sequences, sequential envelope,
https://dml.cz/bitstream/handle/10338.dmlcz/700911/Toposym_01-1961-1_70.pdf#page=2 .
Use the two axiom relation rather than topological convergence itself.
Sequentially open sets are stable under arbitrary unions and finite
intersections. Model discrete eventual constancy. -/
namespace LeanMathProofs.Range0451_0500.N0496
def Increasing (f : Nat→Nat) := ∀ n m,n<m→f n<f m
structure SC (X : Type) where
  lim : (Nat→X)→X→Prop
  const : ∀ x,lim (fun _=>x) x
  subseq : ∀ s x f, lim s x→Increasing f→lim (s∘f) x
variable {X : Type} (S : SC X)
def seqOpen (U : X→Prop) := ∀ s x,S.lim s x→U x→∃ N,∀ n,N≤n→U (s n)
theorem unionOpen {I : Type} (U : I→X→Prop) (h : ∀ i,seqOpen S (U i)) :
    seqOpen S (fun x=>∃ i,U i x) := by
  intro s x hs hx
  obtain ⟨i,hi⟩ := hx
  obtain ⟨N,hN⟩ := h i s x hs hi
  exact ⟨N,fun n hn=>⟨i,hN n hn⟩⟩
theorem interOpen (U V : X→Prop) (h : seqOpen S U) (k : seqOpen S V) :
    seqOpen S (fun x=>U x∧V x) := by
  intro s x hs hx
  obtain ⟨N,hN⟩ := h s x hs hx.1
  obtain ⟨M,hM⟩ := k s x hs hx.2
  exact ⟨max N M,fun n hn=>⟨hN n (Nat.le_trans (Nat.le_max_left _ _) hn),hM n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩
theorem geId (f : Nat→Nat) (h : Increasing f) : ∀ n,n≤f n := by
  intro n; induction n with
  | zero=>omega
  | succ n ih=>have hh:=h n (n+1) (by omega); omega
def model : SC Bool where
  lim := fun s x=>∃ N,∀ n,N≤n→s n=x
  const := fun x=>⟨0,by intros; rfl⟩
  subseq := by
    intro s x f h hf
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun n hn=>hN _ (Nat.le_trans hn (geId f hf n))⟩
#print axioms unionOpen
#print axioms interOpen
#print axioms model
end LeanMathProofs.Range0451_0500.N0496
