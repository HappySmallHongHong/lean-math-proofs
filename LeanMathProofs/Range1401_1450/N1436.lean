import Mathlib
noncomputable section
namespace LeanMathProofs.Range1401_1450.N1436

def cp (rss σ2 p n : ℝ) := rss/σ2+2*p-n
def fStatistic (rssP rssK σ2 p k : ℝ) := (rssP-rssK)/((k-p)*σ2)

theorem full_model_relation (rssP rssK σ2 p k n : ℝ)
    (hσ : 0 < σ2) (hkp : p < k) (hfull : rssK = (n-k)*σ2) :
    cp rssP σ2 p n-p=(k-p)*(fStatistic rssP rssK σ2 p k-1) := by
  have hd : k-p ≠ 0 := ne_of_gt (sub_pos.mpr hkp)
  unfold cp fStatistic
  rw [hfull]
  field_simp [ne_of_gt hσ,hd]
  ring

theorem selection_threshold (rssP rssQ σ2 p q n : ℝ) (hσ : 0 < σ2) :
    cp rssQ σ2 q n < cp rssP σ2 p n ↔ 2*(q-p)*σ2 < rssP-rssQ := by
  unfold cp
  constructor <;> intro h
  · have hh := mul_lt_mul_of_pos_right h hσ
    field_simp [ne_of_gt hσ] at hh
    nlinarith only [hh]
  · by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn (le_of_lt hσ)
    field_simp [ne_of_gt hσ] at hh
    nlinarith only [hh,h]

theorem penalty_witness :
    cp 90 10 4 20 > cp 100 10 3 20 ∧ cp 70 10 4 20 < cp 100 10 3 20 := by
  norm_num [cp]
#print axioms full_model_relation
#print axioms selection_threshold
#print axioms penalty_witness
end LeanMathProofs.Range1401_1450.N1436
