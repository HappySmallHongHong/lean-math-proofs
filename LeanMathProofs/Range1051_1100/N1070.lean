import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-! Gower (1971), A General Coefficient of Similarity and Some of Its
Properties, DOI10.2307/2528823, §2 eq (1), nominal character scoring.
https://cbio.mines-paristech.fr/~jvert/svn/bibli/local/Gower1971general.pdf
Three equally weighted, symmetric nominal binary attributes, potentially
missing values. Comparison contributes only if both values are recorded;
the dissimilarity is the complementary Gower coefficient. -/
namespace LeanMathProofs.Range1051_1100.N1070
def valid : Option Bool → Option Bool → ℝ
  | some _, some _ => 1
  | _,_ => 0
def mismatch : Option Bool → Option Bool → ℝ
  | some a, some b => if a=b then 0 else 1
  | _,_ => 0
theorem componentBounds (a b : Option Bool) :
    0≤mismatch a b ∧ mismatch a b≤valid a b := by
  cases a with
  | none => cases b <;> norm_num [mismatch,valid]
  | some a =>
    cases b with
    | none => norm_num [mismatch,valid]
    | some b => cases a <;> cases b <;> norm_num [mismatch,valid]
structure Record where
  first : Option Bool
  second : Option Bool
  third : Option Bool
def support (a b : Record) :=
  valid a.first b.first+valid a.second b.second+valid a.third b.third
def numerator (a b : Record) :=
  mismatch a.first b.first+mismatch a.second b.second+mismatch a.third b.third
noncomputable def distance (a b : Record) := numerator a b/support a b
theorem bounds (a b : Record) (h:0<support a b) :
    0≤distance a b ∧ distance a b≤1 := by
  have h1:=componentBounds a.first b.first
  have h2:=componentBounds a.second b.second
  have h3:=componentBounds a.third b.third
  constructor
  · exact div_nonneg (by unfold numerator; linarith) h.le
  · apply (div_le_one h).2
    unfold numerator support
    linarith
theorem booleanTriangle (a b c : Bool) :
    mismatch (some a) (some c) ≤ mismatch (some a) (some b)+mismatch (some b) (some c) := by
  cases a <;> cases b <;> cases c <;> norm_num [mismatch]
def full (a b c : Bool) : Record := ⟨some a,some b,some c⟩
theorem completeTriangle (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : Bool) :
    distance (full a₁ a₂ a₃) (full c₁ c₂ c₃) ≤
    distance (full a₁ a₂ a₃) (full b₁ b₂ b₃) +
    distance (full b₁ b₂ b₃) (full c₁ c₂ c₃) := by
  have h1:=booleanTriangle a₁ b₁ c₁
  have h2:=booleanTriangle a₂ b₂ c₂
  have h3:=booleanTriangle a₃ b₃ c₃
  unfold distance numerator support full
  simp only [valid]
  linarith
def sampleA : Record := ⟨some false,none,some false⟩
def sampleB : Record := ⟨some false,some false,none⟩
def sampleC : Record := ⟨none,some false,some true⟩
theorem pairwiseComparable :
    support sampleA sampleB=1 ∧ support sampleB sampleC=1 ∧ support sampleA sampleC=1 := by
  norm_num [support,valid,sampleA,sampleB,sampleC]
theorem missingTriangleFails :
    distance sampleA sampleB=0 ∧ distance sampleB sampleC=0 ∧ distance sampleA sampleC=1 := by
  norm_num [distance,numerator,support,mismatch,valid,sampleA,sampleB,sampleC]
#print axioms componentBounds
#print axioms bounds
#print axioms completeTriangle
#print axioms pairwiseComparable
#print axioms missingTriangleFails
end LeanMathProofs.Range1051_1100.N1070
