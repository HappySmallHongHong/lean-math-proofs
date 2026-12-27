## FertinStarColoringCycle

def starFive (f : Fin 5 → Fin 4) : Prop :=
  ∀ i, f i ≠ f (i+1) ∧ (f i ≠ f (i+2) ∨ f (i+1) ≠ f (i+3))
def starThree (f : Fin 5 → Fin 3) : Prop :=
  ∀ i, f i ≠ f (i+1) ∧ (f i ≠ f (i+2) ∨ f (i+1) ≠ f (i+3))

theorem no_three_colors ¬ ∃ f : Fin 5 → Fin 3, starThree f

theorem four_colors ∃ f : Fin 5 → Fin 4, starFive f

## EfficientOpenDomination

def efficient (f : ℕ → Bool) : Prop := ∀ n, f n ≠ f (n+2)

theorem four_period (f : ℕ → Bool) (h : efficient f) (n : ℕ) : f (n+4) = f n

theorem period_four_model efficient (fun n => decide (n % 4 < 2))

theorem no_period_two (f : ℕ → Bool) (h : efficient f) : ¬ (∀ n, f (n+2) = f n)

## WebberRankBiasedOverlap

def lower (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := (1-p) * ∑ i ∈ Finset.range k, p^i * a i
def upper (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := lower p a k + p^k

theorem nested_step (p : ℝ) (a : ℕ → ℝ) (k : ℕ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a k) (ha1 : a k ≤ 1) : lower p a k ≤ lower p a (k+1) ∧ upper p a (k+1) ≤ upper p a k

theorem exact_width (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : upper p a k - lower p a k = p^k

theorem nondegenerate_prefix lower (1/2) (fun _ => 1/2) 1 = 1/4 ∧ upper (1/2) (fun _ => 1/2) 1 = 3/4

## KatzBonacichPath

def equilibrium (a x y z : ℝ) : Prop := x = 1+a*y ∧ y = 1+a*(x+z) ∧ z = 1+a*y

theorem unique_center_advantage (a x y z : ℝ) (ha : 0 < a) (hd : 0 < 1-2*a^2) (h : equilibrium a x y z) : x = (1+a)/(1-2*a^2) ∧ z=x ∧ y=(1+2*a)/(1-2*a^2) ∧ x<y

theorem valid_model equilibrium (1/4) (10/7) (12/7) (10/7)

## IntervalEdgeCycle

def intervalAdjacent (c : ℕ → ℕ) : Prop := ∀ n, c(n+1)=c n+1 ∨ c n=c(n+1)+1

theorem parity_alternates (c : ℕ → ℕ) (h : intervalAdjacent c) (n : ℕ) : c n % 2 = (c 0+n)%2

theorem even_period (c : ℕ → ℕ) (h : intervalAdjacent c) (k : ℕ) (hp : c k=c 0) : k%2=0

theorem two_color_model intervalAdjacent (fun n => 1+n%2)

## NeweyPowellExpectile

def loss (t x m : ℝ) : ℝ := if m ≤ x then t*(x-m)^2 else (1-t)*(x-m)^2
def empirical (t x y m : ℝ) : ℝ := loss t x m + loss t y m

theorem strict_minimum_inside (t x y m : ℝ) (ht : 0<t) (ht1 : t<1) (hxy : x<y) (hmx : x≤m) (hmy : m≤y) : empirical t x y m - empirical t x y ((1-t)*x+t*y) = (m-((1-t)*x+t*y))^2

theorem nondegenerate_quarter empirical (1/4) 0 4 1 < empirical (1/4) 0 4 2

## GneitingSphericalScore

def norm2 (p : ℝ) := p^2+(1-p)^2
def inner (p q : ℝ) := p*q+(1-p)*(1-q)
def score (p q : ℝ) := inner p q / Real.sqrt (norm2 q)

theorem strict_squared_propriety (p q : ℝ) (h : p ≠ q) : score p q ^ 2 < norm2 p

theorem truth_is_exact (p : ℝ) : score p p ^ 2 = norm2 p

theorem distinct_forecast score (1/4) (3/4)^2 < norm2 (1/4)

## QiLaplacianCentrality

def energy (a b : ℝ) := a^2+(a+b)^2+b^2+2*(a^2+b^2)
def left (a b : ℝ) := (energy a b-4*b^2)/energy a b
def right (a b : ℝ) := (energy a b-4*a^2)/energy a b
def center (a b : ℝ) := energy a b / energy a b

theorem center_and_ends (a b : ℝ) (ha : 0<a) (hb : 0<b) : left a b < center a b ∧ right a b < center a b ∧ (left a b < right a b ↔ a<b)

theorem asymmetric_model left 1 2 < right 1 2 ∧ right 1 2 < center 1 2

## BevertonHoltRecurrence

def step (r K x : ℝ) := r*K*x/(K+(r-1)*x)

theorem unique_positive_equilibrium (r K x : ℝ) (hr : 1<r) (hK : 0<K) (hx : 0<x) : step r K x=x ↔ x=K

theorem reciprocal_linearization (r K x : ℝ) (hr : 1<r) (hK : 0<K) (hx : 0<x) : 1/step r K x-1/K=(1/r)*(1/x-1/K)

theorem valid_model step 2 10 5=20/3 ∧ step 2 10 10=10

## BraessNetwork

def wardrop (d c x y z : ℝ) : Prop :=
 x≥0 ∧ y≥0 ∧ z≥0 ∧ x+y+z=d ∧
 (x>0 → x+z+c ≤ x+y+2*z) ∧ (y>0 → y+z+c ≤ x+y+2*z)

theorem unique_route_and_worsening (d c x y z : ℝ) (hd : 0<d) (hc : d<c) (hc2 : c<3*d/2) (h : wardrop d c x y z) : x=0 ∧ y=0 ∧ z=d ∧ c+d/2<2*d

theorem feasible_equilibrium wardrop 40 45 0 0 40 ∧ (45:ℝ)+40/2<2*40

## GatelyDisruption

def allocation (s t g : ℝ) := s+t*g
def disruption (s g x : ℝ) := (s+g-x)/(x-s)

theorem equal_disruptions_and_efficiency (s₁ s₂ s₃ g₁ g₂ g₃ V : ℝ) (h₁ : 0<g₁) (h₂ : 0<g₂) (h₃ : 0<g₃) (hV : s₁+s₂+s₃<V) (t : ℝ) (ht : t=(V-(s₁+s₂+s₃))/(g₁+g₂+g₃)) : allocation s₁ t g₁+allocation s₂ t g₂+allocation s₃ t g₃=V ∧ disruption s₁ g₁ (allocation s₁ t g₁)=disruption s₂ g₂ (allocation s₂ t g₂) ∧ allocation s₃ t g₃>s₃

theorem three_player_model allocation 1 (1/2) 2+allocation 2 (1/2) 4+allocation 3 (1/2) 6=12 ∧ disruption 1 2 2=disruption 2 4 4

## AitkenDeltaSquared

def transform (x y z : ℝ) := x-(y-x)^2/(z-2*y+x)

theorem geometric_exact (L a r : ℝ) (ha : a≠0) (hr : r≠1) : transform (L+a) (L+a*r) (L+a*r^2)=L

theorem non_geometric_contrast transform 1 2 4=0 ∧ transform 1 2 5=1/2

## TukeyBiweight

def psi (x : ℝ) := if |x|≤1 then x*(1-x^2)^2 else 0

theorem redescending_and_sign (x : ℝ) : (1≤|x| → psi x=0) ∧ (0<x → x<1 → 0<psi x) ∧ psi (-x) = -psi x

theorem interior_and_outlier psi (1/2)=9/32 ∧ psi 2=0 ∧ psi (-1/2)= -9/32

## BrysMedcoupleKernel

def kernel (l m u : ℝ) := (u+l-2*m)/(u-l)

theorem bounded_and_affine_invariance (l m u a b : ℝ) (hl : l≤m) (hu : m≤u) (hlu : l<u) (ha : 0<a) : -1≤kernel l m u ∧ kernel l m u≤1 ∧ kernel (a*l+b) (a*m+b) (a*u+b)=kernel l m u

theorem reflection (l m u : ℝ) (h : l<u) : kernel (-u) (-m) (-l) = -kernel l m u

theorem asymmetry_witness kernel 0 1 4=1/2 ∧ kernel (-4) (-1) 0= -1/2

## KemenySnellLumpability

def coarse (a b c : ℝ) := (a+b,c)
def coarseStep (p q : ℝ) (x y : ℝ) := (p*x+q*y,(1-p)*x+(1-q)*y)
def microBlock (p₁ p₂ q a b c : ℝ) := (p₁*a+p₂*b+q*c,(1-p₁)*a+(1-p₂)*b+(1-q)*c)

theorem all_initial_vectors_criterion (p₁ p₂ q : ℝ) : (∀ a b c : ℝ, a≥0 → b≥0 → c≥0 → a+b+c=1 → microBlock p₁ p₂ q a b c=coarseStep p₁ q (a+b) c) ↔ p₁=p₂

theorem nonlumpable_initial_vectors microBlock (1/4) (1/2) (3/4) 0 1 0 ≠ coarseStep (1/4) (3/4) 1 0

## BayerDiaconisRiffle

def probability (a n r : ℕ) : ℚ := (Nat.choose (a+n-r) n : ℚ)/(a:ℚ)^n

theorem three_card_two_shuffle probability 2 3 1 = 1/2 ∧ probability 2 3 2=1/8 ∧ probability 2 3 3=0 ∧ probability 2 3 1+4*probability 2 3 2+probability 2 3 3=1

theorem three_card_four_shuffle probability 4 3 1 = 5/16 ∧ probability 4 3 2=5/32 ∧ probability 4 3 3=1/16 ∧ probability 4 3 1+4*probability 4 3 2+probability 4 3 3=1

theorem one_shuffle_not_uniform probability 2 3 1 > 1/6 ∧ probability 2 3 3 < 1/6

## HuntingtonHillPriority

def prioritySq (p n : ℝ) := p^2/(n*(n+1))

theorem priority_comparison (p q n m : ℝ) (hn : 0<n) (hm : 0<m) : prioritySq p n < prioritySq q m ↔ p^2*m*(m+1)<q^2*n*(n+1)

theorem strict_priority_decay (p n : ℝ) (hp : 0<p) (hn : 0<n) : prioritySq p (n+1) < prioritySq p n

theorem seat_reversal_witness prioritySq 100 2 > prioritySq 80 2 ∧ prioritySq 100 3 < prioritySq 80 2

## OpricovicVIKOR

def compromise (v s r : ℝ) := v*s+(1-v)*r

theorem rank_switch (sA rA sB rB v : ℝ) (hs : sA<sB) (hr : rB<rA) : compromise v sA rA < compromise v sB rB ↔ (rA-rB)/(sB-sA+rA-rB)<v

theorem normalized_tradeoff compromise (1/4) 0 1 > compromise (1/4) 1 0 ∧ compromise (3/4) 0 1 < compromise (3/4) 1 0

## JainFairness

def index (a b c : ℝ) := (a+b+c)^2/(3*(a^2+b^2+c^2))

theorem range_and_equality (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0<a^2+b^2+c^2) : 1/3≤index a b c ∧ index a b c≤1 ∧ (index a b c=1 ↔ a=b ∧ b=c)

theorem edge_and_equal index 1 0 0=1/3 ∧ index 2 2 2=1 ∧ index 1 2 3=6/7

## GuttmanLambdaTwo

def lambda2 (D a b c : ℝ) := (2*(a+b+c)+Real.sqrt (3*(a^2+b^2+c^2)))/D
def lambda3 (D a b c : ℝ) := 3*(a+b+c)/D

theorem lambda2_ge_lambda3 (D a b c : ℝ) (hD : 0<D) : lambda3 D a b c ≤ lambda2 D a b c

theorem equal_covariances lambda2 15 1 1 1 = lambda3 15 1 1 1

## Replacement MallowsCp
KemenySnellLumpability excluded: public completed proof of general strong lumpability criterion surfaced, https://github.com/ilakkmanoharan/lemmalib/blob/main/reasoningtraces/universe-as-computation/UAC-022.md.
Exact revised target includes full model relation Cp-p=(k-p)(F-1) under RSS_k=(n-k)σ², positive σ² and k>p, extra-variable selection threshold, and strict penalty witnesses.

## Replacements DunnClusterSeparation and ErlangBLoss
BraessNetwork excluded because public same-topology discrete congestion proof appeared; KatzBonacichPath excluded conservatively because a separate Katz-centrality paper has hundreds of Lean theorems. New targets: Dunn split on ordered four points with adjacent intervals separated by gap g > max cluster diameter, preference over crossed split; Erlang-B stable recursion strictly increasing with positive offered load for each positive capacity, positive and bounded, exact rational witnesses.

## Independent review revision
ErlangBLoss excluded: completed public recurrence and probability bound proofs in Englib. Exact prior target identified in independent review. Replaced by source-specific NadarayaWatsonLOOCV. Locked precise declarations/assumptions in NEW_TARGET_LOCK.md before writing the Lean candidate. The other 19 source files/log pairs are unchanged from original package.
