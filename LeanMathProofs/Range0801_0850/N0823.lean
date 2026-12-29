import Mathlib.Data.List.Nodup
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0823
abbrev Pair := ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ
/-- A diagonal of lattice points a+b=s. -/
def diag (s : ℕ) : List Pair := (List.range (s+1)).map fun a => (a,s-a)

theorem diag_mem (s : ℕ) (p : Pair) : p ∈ diag s ↔ p.1+p.2=s := by
  rcases p with ⟨a,b⟩
  simp [diag,List.mem_map]
  omega

theorem diag_nodup (s : ℕ) : (diag s).Nodup := by
  unfold diag
  exact List.Nodup.map (fun a b h => congrArg Prod.fst h) List.nodup_range

/-- All ordered nonnegative pairs whose sum is at most s, without repetitions. -/
def pairs : ℕ → List Pair
  | 0 => diag 0
  | s+1 => pairs s ++ diag (s+1)

theorem pairs_mem (s : ℕ) (p : Pair) : p∈pairs s ↔ p.1+p.2≤s := by
  induction s with
  | zero => rw [pairs,diag_mem]; omega
  | succ s ih => rw [pairs,List.mem_append,ih,diag_mem]; omega

theorem pairs_nodup (s : ℕ) : (pairs s).Nodup := by
  induction s with
  | zero => exact diag_nodup 0
  | succ s ih =>
    rw [pairs,List.nodup_append]
    refine ⟨ih,diag_nodup _,?_⟩
    intro p hp hq
    have := (pairs_mem _ _).mp hp
    have := (diag_mem _ _).mp hq
    omega

theorem twice_length (s : ℕ) : 2*(pairs s).length=(s+1)*(s+2) := by
  induction s with
  | zero => decide
  | succ s ih => rw [pairs,List.length_append]; simp [diag]; nlinarith

/-- The first two coordinates freely determine the third nonnegative coordinate. -/
def triples (s : ℕ) : List Triple :=
  (pairs s).map fun p => (p.1,p.2,s-p.1-p.2)

theorem triples_mem (s : ℕ) (t : Triple) :
    t∈triples s ↔ t.1+t.2.1+t.2.2=s := by
  rcases t with ⟨a,b,c⟩
  change (a,b,c)∈triples s ↔ a+b+c=s
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hp,he⟩ := List.mem_map.mp h
    have hs : i+j≤s := (pairs_mem s (i,j)).mp hp
    change (i,j,s-i-j)=(a,b,c) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    omega
  · intro h
    apply List.mem_map.mpr
    refine ⟨(a,b),(pairs_mem _ _).mpr ?_,?_⟩
    · change a+b≤s
      omega
    · change (a,b,s-a-b)=(a,b,c)
      simp
      omega

theorem triples_nodup (s : ℕ) : (triples s).Nodup := by
  apply List.Nodup.map _ (pairs_nodup s)
  intro a b h
  have h1 : a.1=b.1 := congrArg (fun t : Triple => t.1) h
  have h2 : a.2=b.2 := congrArg (fun t : Triple => t.2.1) h
  exact Prod.ext h1 h2

def allCuts (k : ℕ) : List Triple :=
  (triples (2*k-2)).map fun t => (t.1+1,t.2.1+1,t.2.2+1)

def goodCuts (k : ℕ) : List Triple :=
  (triples (k-1)).map fun t => (k-t.1,k-t.2.1,k-t.2.2)

theorem all_mem (k : ℕ) (hk : 0<k) (a b c : ℕ) :
    (a,b,c)∈allCuts k ↔ 0<a ∧ 0<b ∧ 0<c ∧ a+b+c=2*k+1 := by
  constructor
  · intro h
    obtain ⟨⟨i,j,l⟩,ht,he⟩ := List.mem_map.mp h
    have hs := (triples_mem _ _).mp ht
    simp at he hs
    omega
  · intro h
    apply List.mem_map.mpr
    exact ⟨(a-1,b-1,c-1),(triples_mem _ _).mpr (by simp; omega),by simp; omega⟩

theorem good_mem (k : ℕ) (hk : 0<k) (a b c : ℕ) :
    (a,b,c)∈goodCuts k ↔
      0<a ∧ 0<b ∧ 0<c ∧ a+b+c=2*k+1 ∧ a<b+c ∧ b<a+c ∧ c<a+b := by
  constructor
  · intro h
    obtain ⟨⟨i,j,l⟩,ht,he⟩ := List.mem_map.mp h
    have hs := (triples_mem _ _).mp ht
    simp at he hs
    omega
  · intro h
    apply List.mem_map.mpr
    exact ⟨(k-a,k-b,k-c),(triples_mem _ _).mpr (by simp; omega),by simp; omega⟩

theorem all_nodup (k : ℕ) : (allCuts k).Nodup := by
  apply List.Nodup.map _ (triples_nodup _)
  intro t u he
  rcases t with ⟨a,b,c⟩
  rcases u with ⟨i,j,l⟩
  simp at he ⊢
  omega

theorem good_nodup (k : ℕ) : (goodCuts k).Nodup := by
  unfold goodCuts
  apply List.Nodup.map_on _ (triples_nodup _)
  intro t ha u hb he
  have h1 := (triples_mem _ _).mp ha
  have h2 := (triples_mem _ _).mp hb
  rcases t with ⟨a,b,c⟩
  rcases u with ⟨i,j,l⟩
  simp at he h1 h2 ⊢
  omega

theorem probability (k : ℕ) (hk : 0<k) :
    ((goodCuts k).length:ℚ)/(allCuts k).length=((k:ℚ)+1)/(2*(2*k-1)) := by
  have hgood := twice_length (k-1)
  have hall := twice_length (2*k-2)
  have hkk : k-1+1=k := by omega
  have hk2 : 2*k-2+1=2*k-1 := by omega
  have hk3 : 2*k-2+2=2*k := by omega
  rw [hkk,show k-1+2=k+1 by omega] at hgood
  rw [hk2,hk3] at hall
  have hpos : 0<(pairs (2*k-2)).length := by
    have hp := (pairs_mem (2*k-2) (0,0)).mpr (by simp)
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hp)
  have hgood' : (2:ℚ)*(pairs (k-1)).length=(k:ℚ)*(k+1) := by exact_mod_cast hgood
  have hall' : (2:ℚ)*(pairs (2*k-2)).length=(2*(k:ℚ)-1)*(2*k) := by
    have hh : (2:ℚ)*(pairs (2*k-2)).length=((2*k-1:ℕ):ℚ)*((2*k:ℕ):ℚ) := by exact_mod_cast hall
    push_cast [Nat.cast_sub (show 1≤2*k by omega)] at hh
    exact hh
  simp only [goodCuts,allCuts,triples,List.length_map]
  have hkq : (0:ℚ)<k := by exact_mod_cast hk
  have hposq : (0:ℚ)<(pairs (2*k-2)).length := by exact_mod_cast hpos
  have hkone : (1:ℚ)≤k := by exact_mod_cast hk
  have hd : (2:ℚ)*(2*k-1)≠0 := by linarith
  apply (div_eq_div_iff hposq.ne' hd).mpr
  nlinarith [congrArg (fun z : ℚ => z*(2*(k:ℚ)-1)) hgood',
    congrArg (fun z : ℚ => z*((k:ℚ)+1)) hall']

theorem length11 : ((goodCuts 5).length:ℚ)/(allCuts 5).length=1/3 := by rw [probability 5 (by decide)]; norm_num
#print axioms diag_mem
#print axioms diag_nodup
#print axioms pairs_mem
#print axioms pairs_nodup
#print axioms twice_length
#print axioms triples_mem
#print axioms triples_nodup
#print axioms all_mem
#print axioms good_mem
#print axioms all_nodup
#print axioms good_nodup
#print axioms probability
#print axioms length11
end LeanMathProofs.Range0801_0850.N0823
