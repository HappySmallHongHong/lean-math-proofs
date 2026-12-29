import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
/-! Falmagne–Ovchinnikov media theory, as in Ovchinnikov, A Primer on Media
Theory (2007), §§2–3, axioms M1,M2:
https://upcommons.upc.edu/bitstream/handle/2099/10602/04_Ovchi.pdf%3Bsequence%3D1#page=3
A token system has distinct nonidentity transformations and mutual reverses.
A medium has concise messages between distinct states, and stepwise
effective return messages are vacuous (tokens pair into mutual reverses).
We explicitly include reverse map and its elementary laws.
-/
namespace LeanMathProofs.Range0751_0800.N0798
def run {S T : Type*} (act : T → S → S) (s : S) (m : List T) : S :=
  m.foldl (fun s t => act t s) s

def effective {S T : Type*} (act : T → S → S) : S → List T → Prop
  | _, [] => True
  | s, t::m => act t s ≠ s ∧ effective act (act t s) m

def vacuous {T : Type*} (rev : T → T) (m : List T) : Prop :=
  ∃ p : List T, m.Perm (p.flatMap fun t => [t,rev t])

structure Medium (S T : Type*) where
  distinctStates : ∃ s t : S, s ≠ t
  act : T → S → S
  tokenDistinct : Function.Injective act
  tokenNonidentity : ∀ t, ∃ s, act t s ≠ s
  rev : T → T
  revInvol : ∀ t, rev (rev t) = t
  revNe : ∀ t, rev t ≠ t
  reverseLaw : ∀ t s v, s ≠ v → (act t s = v ↔ act (rev t) v = s)
  concise : ∀ s v, s ≠ v → ∃ m : List T, run act s m = v ∧ effective act s m ∧
    m.Nodup ∧ (∀ t ∈ m, rev t ∉ m)
  returnVacuous : ∀ s m, effective act s m → run act s m = s → vacuous rev m

theorem pairLength {T : Type*} (rev : T → T) (p : List T) :
    (p.flatMap fun t => [t,rev t]).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons t p ih => simp [ih]; omega

theorem pairVacuous {T : Type*} (rev : T → T) (hv : ∀ t, rev (rev t) = t)
    (hn : ∀ t, rev t ≠ t) (a b : T) (h : vacuous rev [a,b]) : b = rev a := by
  obtain ⟨p,hp⟩ := h
  have hl := hp.length_eq
  rw [pairLength] at hl
  have hp' : p.length = 1 := by simp at hl; omega
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hp'
  have ha : a = t ∨ a = rev t := by
    simpa using hp.mem_iff.mp (show a ∈ [a,b] by simp)
  have hb : b = t ∨ b = rev t := by
    simpa using hp.mem_iff.mp (show b ∈ [a,b] by simp)
  have hNd : ([a,b] : List T).Nodup := hp.nodup_iff.mpr (by simp [hn,Ne.symm (hn t)])
  have hab : a ≠ b := by simpa using hNd
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · contradiction
  · rfl
  · simp [hv]
  · contradiction

theorem uniqueToken (M : Medium S T) (s v : S) (t u : T)
    (h : s ≠ v) (ht : M.act t s = v) (hu : M.act u s = v) : t = u := by
  have hr := (M.reverseLaw u s v h).mp hu
  have he : effective M.act s [t,M.rev u] := by simp [effective,ht,hr,h,Ne.symm h]
  have hh : run M.act s [t,M.rev u] = s := by simp [run,ht,hr]
  have hv := M.returnVacuous s [t,M.rev u] he hh
  have e := pairVacuous M.rev M.revInvol M.revNe t (M.rev u) hv
  have e' := congrArg M.rev e
  simpa [M.revInvol] using e'.symm

def boolAct (t _s : Bool) : Bool := t

theorem boolReturn (s : Bool) (m : List Bool) (h : effective boolAct s m)
    (hr : run boolAct s m = s) : vacuous Bool.not m := by
  cases m with
  | nil => exact ⟨[],List.Perm.nil⟩
  | cons a rest =>
    cases rest with
    | nil =>
      simp [run,boolAct] at hr
      exact False.elim (h.1 hr)
    | cons b m =>
      have ha : a ≠ s := h.1
      have hb : b ≠ a := h.2.1
      have he : b = s := by cases a <;> cases b <;> cases s <;> simp_all
      have hba : b = !a := by cases a <;> cases b <;> simp_all
      have hm : effective boolAct s m := he ▸ h.2.2
      have hrm : run boolAct s m = s := by simpa [run,boolAct,he] using hr
      obtain ⟨p,hp⟩ := boolReturn s m hm hrm
      refine ⟨a::p,?_⟩
      rw [hba]
      exact List.Perm.cons _ (List.Perm.cons _ hp)
termination_by m.length

def model : Medium Bool Bool where
  distinctStates := ⟨true,false,by decide⟩
  act := boolAct
  tokenDistinct := fun a b h => congrFun h true
  tokenNonidentity t := ⟨!t,by cases t <;> decide⟩
  rev := Bool.not
  revInvol := by decide
  revNe := by decide
  reverseLaw := by decide
  concise := by
    intro s v h
    refine ⟨[v],rfl,by simp [effective,boolAct,h,Ne.symm h],by simp,?_⟩
    intro t ht
    simp at ht
    subst t
    cases v <;> decide
  returnVacuous := boolReturn

theorem concrete : model.act true false = true ∧ model.act false true = false := by decide
#print axioms pairLength
#print axioms pairVacuous
#print axioms boolReturn
#print axioms uniqueToken
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0751_0800.N0798
