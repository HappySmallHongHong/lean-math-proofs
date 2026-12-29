import Mathlib.Data.List.Range
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0351_0400.N0359
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
def dist (a b : ℕ) := max a b-min a b
def step : List ℕ → List ℕ
| [] => []
| [_] => []
| a::b::xs => dist a b::step (b::xs)
def run : ℕ → List ℕ → List ℕ
| 0,l => l
| k+1,l => run k (step l)
private theorem dist_bound (a b lo hi : ℕ) (ha:lo≤a∧a≤hi) (hb:lo≤b∧b≤hi) :
    dist a b≤hi-lo := by unfold dist; omega
private theorem dist_pos (a b : ℕ) (h:a≠b) : 0<dist a b := by unfold dist; omega
private theorem step_bound (l : List ℕ) (lo hi : ℕ)
    (h : ∀ x∈l,lo≤x∧x≤hi) : ∀ y∈step l,y≤hi-lo := by
  induction l with
  | nil => simp [step]
  | cons a l ih =>
    cases l with
    | nil => simp [step]
    | cons b t =>
      intro y hy
      rw [step] at hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact dist_bound a b lo hi (h a (by simp)) (h b (by simp))
      · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy
private theorem step_pos (l : List ℕ) (h : l.Nodup) : ∀ y∈step l,1≤y := by
  induction l with
  | nil => simp [step]
  | cons a l ih =>
    cases l with
    | nil => simp [step]
    | cons b t =>
      intro y hy
      rw [step] at hy
      rcases List.mem_cons.mp hy with rfl|hy
      · have hh : a≠b := by
          intro he; exact (List.nodup_cons.mp h).1 (by simp [he])
        exact dist_pos a b hh
      · exact ih (List.nodup_cons.mp h).2 y hy
private theorem run_bound (k : ℕ) (l : List ℕ) (B : ℕ) (h : ∀ x∈l,x≤B) :
    ∀ y∈run k l,y≤B := by
  induction k generalizing l with
  | zero => exact h
  | succ k ih =>
    rw [run]
    exact ih (step l) (fun y hy => by simpa using step_bound l 0 B (fun x hx => ⟨by omega,h x hx⟩) y hy)
theorem upper (l : List ℕ) (h : l.Perm (List.range' 1 2012))
    (v : ℕ) (hv : run 2011 l=[v]) : v≤2010 := by
  have hh : ∀ x∈l,1≤x∧x≤2012 := by
    intro x hx
    have hp := List.mem_range'.mp (h.mem_iff.mp hx)
    omega
  have nd : l.Nodup := h.nodup_iff.mpr (List.nodup_range')
  have hstep : ∀ x∈step l,1≤x∧x≤2011 :=
    fun x hx => ⟨step_pos l nd x hx,by simpa using step_bound l 1 2012 hh x hx⟩
  have hstep2 : ∀ x∈step (step l),x≤2010 :=
    fun x hx => by simpa using step_bound (step l) 1 2011 hstep x hx
  rw [show 2011=2009+1+1 by decide,run,run] at hv
  exact run_bound 2009 _ 2010 hstep2 v (by simp [hv])

private theorem step_range' (n a : ℕ) :
    step (List.range' a (n+1))=List.replicate n 1 := by
  induction n generalizing a with
  | zero => simp [List.range',step]
  | succ n ih =>
    change step (a::(a+1)::List.range' (a+1+1) n)=_
    rw [step]
    have h : dist a (a+1)=1 := by unfold dist; omega
    rw [h]
    change 1::step (List.range' (a+1) (n+1))=_
    rw [ih,List.replicate_succ]
private theorem step_ones (n : ℕ) :
    step (List.replicate (n+1) 1)=List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (1::1::List.replicate n 1)=_
    rw [step]
    change 0::step (List.replicate (n+1) 1)=_
    rw [ih,List.replicate_succ]
private theorem step_zeros (n : ℕ) :
    step (List.replicate (n+1) 0)=List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (0::0::List.replicate n 0)=_
    rw [step]
    change 0::step (List.replicate (n+1) 0)=_
    rw [ih,List.replicate_succ]
private theorem run_zeros (n a : ℕ) :
    run n (a::List.replicate n 0)=[a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run]
    change run n (step (a::0::List.replicate n 0))=_
    rw [step]
    have hd : dist a 0=a := by simp [dist]
    rw [hd]
    change run n (a::step (List.replicate (n+1) 0))=_
    rw [step_zeros,ih]
def witness := 2012::List.range' 1 2011
theorem witness_perm : witness.Perm (List.range' 1 2012) := by
  rw [show List.range' 1 2012=List.range' 1 2011++[2012] by
    rw [List.range'_concat]]
  change ([2012] ++ List.range' 1 2011).Perm (List.range' 1 2011 ++ [2012])
  exact List.perm_append_comm
theorem witness_value : run 2011 witness=[2010] := by
  have h1 : step witness=2011::List.replicate 2010 1 := by
    change step (2012::1::List.range' 2 2010)=_
    rw [step]
    change 2011::step (List.range' 1 2011)=_
    rw [step_range']
  have h2 : step (step witness)=2010::List.replicate 2009 0 := by
    rw [h1]
    change step (2011::1::List.replicate 2009 1)=_
    rw [step]
    change 2010::step (List.replicate 2010 1)=_
    rw [step_ones]
  rw [show 2011=2009+1+1 by decide,run,run,h2,run_zeros]
theorem step_length (l : List ℕ) : (step l).length=l.length-1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      rw [step,List.length_cons,ih]
      simp
theorem run_length (k : ℕ) (l : List ℕ) : (run k l).length=l.length-k := by
  induction k generalizing l with
  | zero => simp [run]
  | succ k ih => rw [run,ih,step_length]; omega
theorem terminates (l : List ℕ) (h : l.Perm (List.range' 1 2012)) :
    ∃ v, run 2011 l=[v] := by
  have hl : l.length=2012 := by simpa using h.length_eq
  have hr : (run 2011 l).length=1 := by rw [run_length,hl]
  exact List.length_eq_one_iff.mp hr
end LeanMathProofs.Range0351_0400.N0359
#print axioms LeanMathProofs.Range0351_0400.N0359.upper
#print axioms LeanMathProofs.Range0351_0400.N0359.witness_perm
#print axioms LeanMathProofs.Range0351_0400.N0359.witness_value

#print axioms LeanMathProofs.Range0351_0400.N0359.step_length
#print axioms LeanMathProofs.Range0351_0400.N0359.run_length
#print axioms LeanMathProofs.Range0351_0400.N0359.terminates
