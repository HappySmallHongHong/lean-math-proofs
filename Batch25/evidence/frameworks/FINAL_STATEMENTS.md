## AitkenDeltaSquared

theorem geometric_exact (L a r : ℝ) (ha : a≠0) (hr : r≠1) : transform (L+a) (L+a*r) (L+a*r^2)=L

theorem non_geometric_contrast : transform 1 2 4=0 ∧ transform 1 2 5=1/2

## BayerDiaconisRiffle

theorem three_card_two_shuffle : probability 2 3 1 = 1/2 ∧ probability 2 3 2=1/8 ∧ probability 2 3 3=0 ∧ probability 2 3 1+4*probability 2 3 2+probability 2 3 3=1

theorem three_card_four_shuffle : probability 4 3 1 = 5/16 ∧ probability 4 3 2=5/32 ∧ probability 4 3 3=1/16 ∧ probability 4 3 1+4*probability 4 3 2+probability 4 3 3=1

theorem one_shuffle_not_uniform : probability 2 3 1 > 1/6 ∧ probability 2 3 3 < 1/6

theorem probability_antitone_rising (a n r s : ℕ) (h : r ≤ s) :
    probability a n s ≤ probability a n r

theorem exact_variation_improves : tvThree 2=1/3 ∧ tvThree 4=7/48 ∧ tvThree 4<tvThree 2

## BevertonHoltRecurrence

theorem unique_positive_equilibrium (r K x : ℝ) (hr : 1 < r) (hK : 0 < K) (hx : 0 < x) : step r K x=x ↔ x=K

theorem reciprocal_linearization (r K x : ℝ) (hr : 1 < r) (hK : 0 < K) (hx : 0 < x) : 1/step r K x-1/K=(1/r)*(1/x-1/K)

theorem valid_model : step 2 10 5=20/3 ∧ step 2 10 10=10

## BrysMedcoupleKernel

theorem bounded_and_affine_invariance (l m u a b : ℝ) (hl : l ≤ m) (hu : m ≤ u) (hlu : l < u) (ha : 0 < a) : -1 ≤ kernel l m u ∧ kernel l m u ≤ 1 ∧ kernel (a*l+b) (a*m+b) (a*u+b)=kernel l m u

theorem reflection (l m u : ℝ) (_h : l < u) : kernel (-u) (-m) (-l) = -kernel l m u

theorem asymmetry_witness : kernel 0 1 4=1/2 ∧ kernel (-4) (-1) 0= -1/2

## DunnClusterSeparation

theorem wellSeparated_preferred (a g b : ℝ) (ha : 0 < a) (_hb : 0 < b)
    (hg : max a b < g) : crossed a g b < 1 ∧ 1 < contiguous a g b

theorem separated_witness : contiguous 1 4 2=2 ∧ crossed 1 4 2=1/6

theorem weak_separation_contrast : contiguous 2 1 3 < 1

## EfficientOpenDomination

theorem four_period (f : ℕ → Bool) (h : efficient f) (n : ℕ) : f (n+4) = f n

theorem period_four_model : efficient (fun n => decide (n % 4 < 2))

theorem no_period_two (f : ℕ → Bool) (h : efficient f) : ¬ (∀ n, f (n+2) = f n)

theorem periodic_reduction (f : ℕ → Bool) (h : efficient f) (n : ℕ) :
    f n = f (n%4)

theorem cycle_criterion (k : ℕ) :
    (∃ f : ℕ → Bool, efficient f ∧ ∀ n, f (n+k)=f n) ↔ k%4=0

## FertinStarColoringCycle

theorem no_three_colors : ¬ ∃ f : Fin 5 → Fin 3, starThree f

theorem four_colors : ∃ f : Fin 5 → Fin 4, starFive f

## GatelyDisruption

theorem equal_disruptions_and_efficiency (s₁ s₂ s₃ g₁ g₂ g₃ V : ℝ) (h₁ : 0 < g₁) (h₂ : 0 < g₂) (h₃ : 0 < g₃) (hV : s₁+s₂+s₃ < V) (t : ℝ) (ht : t=(V-(s₁+s₂+s₃))/(g₁+g₂+g₃)) : allocation s₁ t g₁+allocation s₂ t g₂+allocation s₃ t g₃=V ∧ disruption s₁ g₁ (allocation s₁ t g₁)=disruption s₂ g₂ (allocation s₂ t g₂) ∧ allocation s₃ t g₃ > s₃

theorem three_player_model : allocation 1 (1/2) 2+allocation 2 (1/2) 4+allocation 3 (1/2) 6=12 ∧ disruption 1 2 2=disruption 2 4 4

theorem degenerate_propensity (s x : ℝ) (h : s < x) : disruption s 0 x = -1

theorem source_example_nonunique :
    (4:ℝ)+9/2+11/2=14 ∧ (7/2:ℝ)+5+11/2=14 ∧
    disruption 3 0 4= -1 ∧ disruption 4 0 (9/2)= -1 ∧ disruption 5 0 (11/2)= -1 ∧
    disruption 3 0 (7/2)= -1 ∧ disruption 4 0 5= -1 ∧ disruption 5 0 (11/2)= -1

## GneitingSphericalScore

theorem strict_squared_propriety (p q : ℝ) (h : p ≠ q) : score p q ^ 2 < norm2 p

theorem truth_is_exact (p : ℝ) : score p p ^ 2 = norm2 p

theorem distinct_forecast : score (1/4) (3/4)^2 < norm2 (1/4)

theorem proper_binary_score (p q : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : p ≠ q) :
    score p q < score p p

## GuttmanLambdaTwo

theorem lambda2_ge_lambda3 (D a b c : ℝ) (hD : 0 < D) : lambda3 D a b c ≤ lambda2 D a b c

theorem equal_covariances : lambda2 15 1 1 1 = lambda3 15 1 1 1

## HuntingtonHillPriority

theorem priority_comparison (p q n m : ℝ) (hn : 0 < n) (hm : 0 < m) : prioritySq p n < prioritySq q m ↔ p^2*m*(m+1) < q^2*n*(n+1)

theorem strict_priority_decay (p n : ℝ) (hp : 0 < p) (hn : 0 < n) : prioritySq p (n+1) < prioritySq p n

theorem seat_reversal_witness : prioritySq 100 2 > prioritySq 80 2 ∧ prioritySq 100 3 < prioritySq 80 2

## IntervalEdgeCycle

theorem parity_alternates (c : ℕ → ℕ) (h : intervalAdjacent c) (n : ℕ) : c n % 2 = (c 0+n)%2

theorem even_period (c : ℕ → ℕ) (h : intervalAdjacent c) (k : ℕ) (hp : c k=c 0) : k%2=0

theorem two_color_model : intervalAdjacent (fun n => 1+n%2)

## JainFairness

theorem range_and_equality (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < a^2+b^2+c^2) : 1/3 ≤ index a b c ∧ index a b c ≤ 1 ∧ (index a b c=1 ↔ a=b ∧ b=c)

theorem edge_and_equal : index 1 0 0=1/3 ∧ index 2 2 2=1 ∧ index 1 2 3=6/7

## MallowsCp

theorem full_model_relation (rssP rssK σ2 p k n : ℝ)
    (hσ : 0 < σ2) (hkp : p < k) (hfull : rssK = (n-k)*σ2) :
    cp rssP σ2 p n-p=(k-p)*(fStatistic rssP rssK σ2 p k-1)

theorem selection_threshold (rssP rssQ σ2 p q n : ℝ) (hσ : 0 < σ2) :
    cp rssQ σ2 q n < cp rssP σ2 p n ↔ 2*(q-p)*σ2 < rssP-rssQ

theorem penalty_witness :
    cp 90 10 4 20 > cp 100 10 3 20 ∧ cp 70 10 4 20 < cp 100 10 3 20

## NadarayaWatsonLOOCV

theorem exact_loo {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w y : ι → ℝ) (i : ι) (hi : i ∈ S)
    (hw : 0 < w i) (hrest : 0 < ∑ j ∈ S.erase i, w j) :
    0 < leverage S w i ∧ leverage S w i < 1 ∧
    y i-fit (S.erase i) w y=(y i-fit S w y)/(1-leverage S w i)

theorem strict_training_shrinkage {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w y : ι → ℝ) (i : ι) (hi : i ∈ S)
    (hw : 0 < w i) (hrest : 0 < ∑ j ∈ S.erase i, w j)
    (hne : y i ≠ fit (S.erase i) w y) :
    |y i-fit S w y| < |y i-fit (S.erase i) w y|

theorem summed_loo {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ι → ℝ) (y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i i)
    (hrest : ∀ i ∈ S, 0 < ∑ j ∈ S.erase i, w i j) :
    (∑ i ∈ S, (y i-fit (S.erase i) (w i) y)^2) =
      (∑ i ∈ S, ((y i-fit S (w i) y)/(1-leverage S (w i) i))^2)

theorem three_point_witness :
    fit ({0,1,2}:Finset ℕ) (fun _ => 1) (fun i => 4*(i:ℝ))=4 ∧
    fit (({0,1,2}:Finset ℕ).erase 0) (fun _ => 1) (fun i => 4*(i:ℝ))=6 ∧
    leverage ({0,1,2}:Finset ℕ) (fun _ => 1) 0=1/3

theorem zero_rest_contrast :
    leverage ({0}:Finset ℕ) (fun _ => 1) 0=1 ∧
    (∑ _j ∈ ({0}:Finset ℕ).erase 0, (1:ℝ))=0

## NeweyPowellExpectile

theorem strict_minimum_inside (t x y m : ℝ) (ht : 0 < t) (ht1 : t < 1) (hxy : x < y) (hmx : x ≤ m) (hmy : m ≤ y) : empirical t x y m - empirical t x y ((1-t)*x+t*y) = (m-((1-t)*x+t*y))^2

theorem nondegenerate_quarter : empirical (1/4) 0 4 1 < empirical (1/4) 0 4 2

theorem global_unique_expectile (t x y m : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hxy : x < y) :
    empirical t x y ((1-t)*x+t*y) ≤ empirical t x y m ∧
    (empirical t x y ((1-t)*x+t*y)=empirical t x y m ↔ m=(1-t)*x+t*y)

## OpricovicVIKOR

theorem rank_switch (sA rA sB rB v : ℝ) (hs : sA < sB) (hr : rB < rA) : compromise v sA rA < compromise v sB rB ↔ (rA-rB)/(sB-sA+rA-rB) < v

theorem normalized_tradeoff : compromise (1/4) 0 1 > compromise (1/4) 1 0 ∧ compromise (3/4) 0 1 < compromise (3/4) 1 0

## QiLaplacianCentrality

theorem center_and_ends (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : left a b < center a b ∧ right a b < center a b ∧ (left a b < right a b ↔ a < b)

theorem asymmetric_model : left 1 2 < right 1 2 ∧ right 1 2 < center 1 2

## TukeyBiweight

theorem redescending_and_sign (x : ℝ) : (1 ≤ |x| → psi x=0) ∧ (0 < x → x < 1 → 0 < psi x) ∧ psi (-x) = -psi x

theorem interior_and_outlier : psi (1/2)=9/32 ∧ psi 2=0 ∧ psi (-1/2)= -9/32

## WebberRankBiasedOverlap

theorem nested_step (p : ℝ) (a : ℕ → ℝ) (k : ℕ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a k) (ha1 : a k ≤ 1) : lower p a k ≤ lower p a (k+1) ∧ upper p a (k+1) ≤ upper p a k

theorem exact_width (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : upper p a k - lower p a k = p^k

theorem nondegenerate_prefix : lower (1/2) (fun _ => 1/2) 1 = 1/4 ∧ upper (1/2) (fun _ => 1/2) 1 = 3/4

theorem valid_bounds (p : ℝ) (a : ℕ → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (k : ℕ) :
    0 ≤ lower p a k ∧ lower p a k ≤ upper p a k ∧ upper p a k ≤ 1
