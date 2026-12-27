# Replacement NadarayaWatsonLOOCV (locked before Lean proof)
Source Nadaraya (1964), On Estimating Regression, DOI 10.1137/1109020 pp.141–142; fixed row weights of normalized kernel estimator; actual renormalized leave-one-out residual identity stated in Larry Wasserman's NonparRegression §9.1 Thm9 eq(28) and author research Kernel Regression in the Presence of Correlated Errors §3.1.
For finite index set S, i∈S, weights w : ι→ℝ, outcome y : ι→ℝ, assume positive row weight w(i) and positive remaining sum. Define fit(S) = sum(w_j y_j)/sum(w_j), leverage(i)=w_i/sum(w_j). Prove:
1. 0<leverage<1 and exact held-out residual identity y_i−fit(S\{i})=(y_i−fit(S))/(1−leverage).
2. Strict training residual shrinkage for y_i≠fit(S\{i}).
3. Sum of squared held-out residuals equals sum of squared diagonal-corrected fitted residuals under the assumptions for every index.
4. Explicit 3-observation positive-weight witness and zero remaining-weight contrast explaining that the exclusion is necessary. This is algebra for fixed weights only, not statistical inference or kernel selection.
