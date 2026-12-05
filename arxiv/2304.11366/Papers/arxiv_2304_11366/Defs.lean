module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horațiu Cheval, "Rates of asymptotic
   regularity of the Tikhonov-Mann iteration for families of mappings", arXiv:2304.11366,
   https://arxiv.org/abs/2304.11366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.Basic
public import PaperLib.Geometry.Metric.ConicalBicombing.Hyperbolic

/-!
# Foundations and Recursive Bounds for the Tikhonov–Mann Iteration

This module formalizes Section 2 (`Preliminary notions`) and the foundational definitions and
recursive metric inequalities of Section 3 (`Main results`, Lemmas 3.1–3.3) of Horațiu Cheval,
*Rates of asymptotic regularity of the Tikhonov-Mann iteration for families of mappings*
(`arXiv:2304.11366`).

## Main declarations

- `Papers.arxiv_2304_11366.prop_W_derived_dist_left`,
  `Papers.arxiv_2304_11366.prop_W_derived_dist_right`,
  `Papers.arxiv_2304_11366.prop_W_derived_general`,
  `Papers.arxiv_2304_11366.prop_W_derived_common_left`: derived distance identities and segment
  comparisons in $W$-hyperbolic spaces (Proposition 2.2).
- `Papers.arxiv_2304_11366.tikhonovMannSeq`, `Papers.arxiv_2304_11366.tikhonovMannAnchorSeq`:
  the Tikhonov–Mann iteration $(x_n)$ and auxiliary anchor-interpolated sequence $(u_n)$ associated
  to a family of mappings $(T_n)$ (Eqs. (4)–(5)).
- `Papers.arxiv_2304_11366.CondC1q`–`Papers.arxiv_2304_11366.CondC8q`,
  `Papers.arxiv_2304_11366.CondJP2`: quantitative parameter conditions $(\mathrm{C}1_q)$–
  $(\mathrm{C}8_q)$ and the joint $(P_2)$ Lipschitz-variation condition (Eq. (9)).
- `Papers.arxiv_2304_11366.tmBound`, `Papers.arxiv_2304_11366.dist_tikhonovMannSeq_le`,
  `Papers.arxiv_2304_11366.dist_tikhonovMannSeq_anchor_le`,
  `Papers.arxiv_2304_11366.dist_tikhonovMannAnchorSeq_le`,
  `Papers.arxiv_2304_11366.dist_tikhonovMannAnchorSeq_apply_le`: uniform boundedness estimates
  (Eq. (6), Lemma 3.1).
- `Papers.arxiv_2304_11366.dist_tikhonovMannAnchorSeq_succ_le`,
  `Papers.arxiv_2304_11366.dist_tikhonovMannSeq_succ_succ_le`: recursive asymptotic regularity
  bounds (Lemma 3.2).
- `Papers.arxiv_2304_11366.dist_tikhonovMannAnchorSeq_apply_self_le`,
  `Papers.arxiv_2304_11366.dist_tikhonovMannSeq_apply_self_le`,
  `Papers.arxiv_2304_11366.mul_dist_tikhonovMannSeq_apply_self_le`: recursive $(T_n)$-asymptotic
  regularity bounds (Lemma 3.3).

## Source correspondence

- `main.tex`:
  - Definition 2.1 (axioms (W1)–(W4)): `Metric.WHyperbolicSpace`.
  - Proposition 2.2: `prop_W_derived_dist_left`, `prop_W_derived_dist_right`,
    `prop_W_derived_general`, `prop_W_derived_common_left`.
  - Eqs. (4)–(5): `tikhonovMannSeq`, `tikhonovMannAnchorSeq`.
  - Lemma 3.1 and Eq. (6): `tmBound`, `dist_tikhonovMannSeq_le`,
    `dist_tikhonovMannSeq_anchor_le`, `dist_tikhonovMannAnchorSeq_le`,
    `dist_tikhonovMannAnchorSeq_apply_le`.
  - Lemma 3.2 (Eqs. (7)–(8)): `dist_tikhonovMannAnchorSeq_succ_le`,
    `dist_tikhonovMannSeq_succ_succ_le`.
  - Lemma 3.3: `dist_tikhonovMannAnchorSeq_apply_self_le`,
    `dist_tikhonovMannSeq_apply_self_le`, `mul_dist_tikhonovMannSeq_apply_self_le`.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators

namespace Papers.arxiv_2304_11366

/-! ### 1. Derived Identities in $W$-Hyperbolic Spaces -/

section WDerived

variable {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)

/-- Distance from the left endpoint along a $W$-combination segment:
`dist x ((1 - lam) x ⊕ lam y) = lam * dist x y` for `lam ∈ [0, 1]`. -/
theorem prop_W_derived_dist_left (x y : X) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    dist x (W x y lam) = lam * dist x y :=
  W.dist_source_apply x y hlam

/-- Distance from the right endpoint along a $W$-combination segment:
`dist y ((1 - lam) x ⊕ lam y) = (1 - lam) * dist x y` for `lam ∈ [0, 1]`. -/
theorem prop_W_derived_dist_right (x y : X) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    dist y (W x y lam) = (1 - lam) * dist x y := by
  rw [dist_comm]
  exact W.dist_apply_target x y hlam

/-- General segment comparison between $W$-combinations at parameters `lam, theta ∈ [0, 1]`. -/
theorem prop_W_derived_general (x y z w : X) {lam theta : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (htheta : theta ∈ Icc (0 : ℝ) 1) :
    dist (W x z lam) (W y w theta) ≤
      (1 - lam) * dist x y + lam * dist z w + |lam - theta| * dist y w :=
  W.dist_conical_hetero hlam htheta

/-- Segment comparison between $W$-combinations sharing a common left endpoint `x` at
parameters `lam, theta ∈ [0, 1]`. -/
theorem prop_W_derived_common_left (x z w : X) {lam theta : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (htheta : theta ∈ Icc (0 : ℝ) 1) :
    dist (W x z lam) (W x w theta) ≤
      lam * dist z w + |lam - theta| * dist x w := by
  simpa only [dist_self, mul_zero, zero_add] using
    W.dist_conical_hetero (x := x) (y := x) hlam htheta

end WDerived

/-! ### 2. Tikhonov–Mann Iteration and Quantitative Conditions -/

section IterationDef

variable {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)

/-- The Tikhonov–Mann iterate sequence $(x_n)_{n \ge 0}$ associated to a family of mappings
$(T_n)_{n \ge 0}$, parameter sequences $(\lambda_n), (\beta_n)$, anchor point $u$, and initial
point $x_0$:
$u_n = (1 - \beta_n) u \oplus \beta_n x_n$ and
$x_{n+1} = (1 - \lambda_n) u_n \oplus \lambda_n T_n(u_n)$. -/
def tikhonovMannSeq (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    let xₙ := tikhonovMannSeq T lam beta u x₀ n
    let uₙ := W u xₙ (beta n)
    W uₙ (T n uₙ) (lam n)

/-- The anchor-interpolated intermediate sequence
$u_n = (1 - \beta_n) u \oplus \beta_n x_n$ of the Tikhonov–Mann iteration. -/
def tikhonovMannAnchorSeq (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ : X) (n : ℕ) : X :=
  W u (tikhonovMannSeq W T lam beta u x₀ n) (beta n)

/-- Initial value of `tikhonovMannSeq`. -/
@[simp, grind =]
theorem tikhonovMannSeq_zero (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ : X) :
    tikhonovMannSeq W T lam beta u x₀ 0 = x₀ := rfl

/-- One-step recurrence for `tikhonovMannSeq`. -/
@[simp, grind =]
theorem tikhonovMannSeq_succ (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ : X) (n : ℕ) :
    tikhonovMannSeq W T lam beta u x₀ (n + 1) =
      W (tikhonovMannAnchorSeq W T lam beta u x₀ n)
        (T n (tikhonovMannAnchorSeq W T lam beta u x₀ n)) (lam n) := rfl

/-- Evaluation formula for `tikhonovMannAnchorSeq`. -/
@[simp, grind =]
theorem tikhonovMannAnchorSeq_apply (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ : X) (n : ℕ) :
    tikhonovMannAnchorSeq W T lam beta u x₀ n =
      W u (tikhonovMannSeq W T lam beta u x₀ n) (beta n) := rfl

end IterationDef

section Conditions

/-- Condition $(\mathrm{C}1_q)$: $\prod_{n=0}^\infty \beta_{n+1} = 0$ with rate of convergence
$\sigma$. -/
def CondC1q (beta : ℕ → ℝ) (sigma : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ ∏ i ∈ Finset.range (n + 1), beta (i + 1)) 0 sigma

/-- Definitional unfolding of `CondC1q`. -/
theorem condC1q_def (beta : ℕ → ℝ) (sigma : ℕ → ℕ) :
    CondC1q beta sigma =
      IsRateOfConvergence (fun n ↦ ∏ i ∈ Finset.range (n + 1), beta (i + 1)) 0 sigma := rfl

/-- Characterization of `CondC1q`. -/
@[simp, grind =]
theorem condC1q_iff {beta : ℕ → ℝ} {sigma : ℕ → ℕ} :
    CondC1q beta sigma ↔
      IsRateOfConvergence (fun n ↦ ∏ i ∈ Finset.range (n + 1), beta (i + 1)) 0 sigma :=
  Iff.rfl

/-- Condition $(\mathrm{C}2_q)$: $\sum_{n=0}^\infty |\beta_{n+1} - \beta_n|$ is convergent with
Cauchy modulus $\chi_\beta$. -/
def CondC2q (beta : ℕ → ℝ) (chiBeta : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun i ↦ |beta (i + 1) - beta i|) chiBeta

/-- Definitional unfolding of `CondC2q`. -/
theorem condC2q_def (beta : ℕ → ℝ) (chiBeta : ℕ → ℕ) :
    CondC2q beta chiBeta =
      IsSeriesCauchyModulus (fun i ↦ |beta (i + 1) - beta i|) chiBeta := rfl

/-- Characterization of `CondC2q`. -/
@[simp, grind =]
theorem condC2q_iff {beta : ℕ → ℝ} {chiBeta : ℕ → ℕ} :
    CondC2q beta chiBeta ↔
      IsSeriesCauchyModulus (fun i ↦ |beta (i + 1) - beta i|) chiBeta := Iff.rfl

/-- Condition $(\mathrm{C}3_q)$: $\sum_{n=0}^\infty |\lambda_{n+1} - \lambda_n|$ is convergent
with Cauchy modulus $\chi_\lambda$. -/
def CondC3q (lam : ℕ → ℝ) (chiLam : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun i ↦ |lam (i + 1) - lam i|) chiLam

/-- Definitional unfolding of `CondC3q`. -/
theorem condC3q_def (lam : ℕ → ℝ) (chiLam : ℕ → ℕ) :
    CondC3q lam chiLam =
      IsSeriesCauchyModulus (fun i ↦ |lam (i + 1) - lam i|) chiLam := rfl

/-- Characterization of `CondC3q`. -/
@[simp, grind =]
theorem condC3q_iff {lam : ℕ → ℝ} {chiLam : ℕ → ℕ} :
    CondC3q lam chiLam ↔
      IsSeriesCauchyModulus (fun i ↦ |lam (i + 1) - lam i|) chiLam := Iff.rfl

/-- Condition $(\mathrm{C}4_q)$: $\lim_{n \to \infty} \beta_n = 1$ with rate of convergence
$\eta$. -/
def CondC4q (beta : ℕ → ℝ) (eta : ℕ → ℕ) : Prop :=
  IsRateOfConvergence beta 1 eta

/-- Definitional unfolding of `CondC4q`. -/
theorem condC4q_def (beta : ℕ → ℝ) (eta : ℕ → ℕ) :
    CondC4q beta eta = IsRateOfConvergence beta 1 eta := rfl

/-- Characterization of `CondC4q`. -/
@[simp, grind =]
theorem condC4q_iff {beta : ℕ → ℝ} {eta : ℕ → ℕ} :
    CondC4q beta eta ↔ IsRateOfConvergence beta 1 eta := Iff.rfl

/-- Quantitative consequence of $(\mathrm{C}4_q)$ when $\beta_n \le 1$:
$1 - \beta_n \le \frac{1}{k + 1}$ for all $n \ge \eta(k)$. -/
theorem one_sub_le_of_condC4q {beta : ℕ → ℝ} {eta : ℕ → ℕ} (hC4 : CondC4q beta eta)
    (hbeta_le : ∀ n, beta n ≤ 1) {k n : ℕ} (hn : eta k ≤ n) :
    1 - beta n ≤ 1 / ((k : ℝ) + 1) := by
  have h := (isRateOfConvergence_iff.1 hC4) k n hn
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hbeta_le n))] at h
  exact h

/-- Condition $(\mathrm{C}5_q)$: $\Lambda \in \mathbb{N}^*$ and $N_\Lambda \in \mathbb{N}$ satisfy
$\lambda_n \ge \frac{1}{\Lambda}$ for all $n \ge N_\Lambda$. -/
def CondC5q (lam : ℕ → ℝ) (Lambda NLambda : ℕ) : Prop :=
  0 < Lambda ∧ ∀ n, NLambda ≤ n → 1 / (Lambda : ℝ) ≤ lam n

/-- Definitional unfolding of `CondC5q`. -/
theorem condC5q_def (lam : ℕ → ℝ) (Lambda NLambda : ℕ) :
    CondC5q lam Lambda NLambda = (0 < Lambda ∧ ∀ n, NLambda ≤ n → 1 / (Lambda : ℝ) ≤ lam n) := rfl

/-- Characterization of `CondC5q`. -/
@[simp, grind =]
theorem condC5q_iff {lam : ℕ → ℝ} {Lambda NLambda : ℕ} :
    CondC5q lam Lambda NLambda ↔ 0 < Lambda ∧ ∀ n, NLambda ≤ n → 1 / (Lambda : ℝ) ≤ lam n :=
  Iff.rfl

/-- Condition $(\mathrm{C}6_q)$: $\sum_{n=0}^\infty d(T_{n+1} u_n, T_n u_n)$ is convergent with
Cauchy modulus $\chi_T$. -/
def CondC6q {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)
    (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ : X) (chiT : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus
    (fun i ↦ dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
      (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)))
    chiT

/-- Definitional unfolding of `CondC6q`. -/
theorem condC6q_def {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)
    (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ : X) (chiT : ℕ → ℕ) :
    CondC6q W T lam beta u x₀ chiT =
      IsSeriesCauchyModulus
        (fun i ↦ dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
          (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)))
        chiT := rfl

/-- Characterization of `CondC6q`. -/
@[simp, grind =]
theorem condC6q_iff {X : Type*} [MetricSpace X] {W : Metric.WHyperbolicSpace X}
    {T : ℕ → X → X} {lam beta : ℕ → ℝ} {u x₀ : X} {chiT : ℕ → ℕ} :
    CondC6q W T lam beta u x₀ chiT ↔
      IsSeriesCauchyModulus
        (fun i ↦ dist (T (i + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ i))
          (T i (tikhonovMannAnchorSeq W T lam beta u x₀ i)))
        chiT := Iff.rfl

/-- Condition $(\mathrm{C}7_q)$: $\sum_{n=0}^\infty |\gamma_{n+1} - \gamma_n|$ is convergent
with Cauchy modulus $\chi_\gamma$. -/
def CondC7q (gamma : ℕ → ℝ) (chiGamma : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun i ↦ |gamma (i + 1) - gamma i|) chiGamma

/-- Definitional unfolding of `CondC7q`. -/
theorem condC7q_def (gamma : ℕ → ℝ) (chiGamma : ℕ → ℕ) :
    CondC7q gamma chiGamma =
      IsSeriesCauchyModulus (fun i ↦ |gamma (i + 1) - gamma i|) chiGamma := rfl

/-- Characterization of `CondC7q`. -/
@[simp, grind =]
theorem condC7q_iff {gamma : ℕ → ℝ} {chiGamma : ℕ → ℕ} :
    CondC7q gamma chiGamma ↔
      IsSeriesCauchyModulus (fun i ↦ |gamma (i + 1) - gamma i|) chiGamma := Iff.rfl

/-- Condition $(\mathrm{C}8_q)$: $\Gamma \in \mathbb{N}^*$ and $N_\Gamma \in \mathbb{N}$ satisfy
$\gamma_n \ge \frac{1}{\Gamma}$ for all $n \ge N_\Gamma$. -/
def CondC8q (gamma : ℕ → ℝ) (Gamma NGamma : ℕ) : Prop :=
  0 < Gamma ∧ ∀ n, NGamma ≤ n → 1 / (Gamma : ℝ) ≤ gamma n

/-- Definitional unfolding of `CondC8q`. -/
theorem condC8q_def (gamma : ℕ → ℝ) (Gamma NGamma : ℕ) :
    CondC8q gamma Gamma NGamma =
      (0 < Gamma ∧ ∀ n, NGamma ≤ n → 1 / (Gamma : ℝ) ≤ gamma n) := rfl

/-- Characterization of `CondC8q`. -/
@[simp, grind =]
theorem condC8q_iff {gamma : ℕ → ℝ} {Gamma NGamma : ℕ} :
    CondC8q gamma Gamma NGamma ↔ 0 < Gamma ∧ ∀ n, NGamma ≤ n → 1 / (Gamma : ℝ) ≤ gamma n :=
  Iff.rfl

/-- Step-size variation condition (`\label{eq:jP2-consequence}`, Condition $(C1)$ of
Leuștean–Nicolae–Sipoș): for all $x \in X$ and $m, n \in \mathbb{N}$,
$d(T_m x, T_n x) \le \frac{|\gamma_m - \gamma_n|}{\gamma_n} d(T_n x, x)$. -/
def CondJP2 {X : Type*} [PseudoMetricSpace X] (T : ℕ → X → X) (gamma : ℕ → ℝ) : Prop :=
  ∀ (x : X) (m n : ℕ), dist (T m x) (T n x) ≤ |gamma m - gamma n| / gamma n * dist (T n x) x

/-- Definitional unfolding of `CondJP2`. -/
theorem condJP2_def {X : Type*} [PseudoMetricSpace X] (T : ℕ → X → X) (gamma : ℕ → ℝ) :
    CondJP2 T gamma =
      (∀ (x : X) (m n : ℕ),
        dist (T m x) (T n x) ≤ |gamma m - gamma n| / gamma n * dist (T n x) x) := rfl

/-- Characterization of `CondJP2`. -/
@[simp, grind =]
theorem condJP2_iff {X : Type*} [PseudoMetricSpace X] {T : ℕ → X → X} {gamma : ℕ → ℝ} :
    CondJP2 T gamma ↔
      ∀ (x : X) (m n : ℕ),
        dist (T m x) (T n x) ≤ |gamma m - gamma n| / gamma n * dist (T n x) x := Iff.rfl

end Conditions

/-! ### 3. Uniform Upper Bounds (Lemma 3.1) -/

section BoundConstant

variable {X : Type*} [MetricSpace X]

/-- The uniform integer upper bound $M = \lceil \max\{d(x_0, p), d(u, p)\} \rceil$ defined in
`\eqref{eq:dfn-max}`. -/
noncomputable def tmBound (x₀ u p : X) : ℕ :=
  ⌈max (dist x₀ p) (dist u p)⌉₊

/-- Definitional unfolding of `tmBound`. -/
theorem tmBound_def (x₀ u p : X) :
    tmBound x₀ u p = ⌈max (dist x₀ p) (dist u p)⌉₊ := rfl

/-- `dist x₀ p ≤ tmBound x₀ u p`. -/
theorem dist_left_le_tmBound (x₀ u p : X) : dist x₀ p ≤ (tmBound x₀ u p : ℝ) :=
  (le_max_left _ _).trans (Nat.le_ceil _)

/-- `dist u p ≤ tmBound x₀ u p`. -/
theorem dist_right_le_tmBound (x₀ u p : X) : dist u p ≤ (tmBound x₀ u p : ℝ) :=
  (le_max_right _ _).trans (Nat.le_ceil _)

end BoundConstant

section BasicBounds

variable {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)

private lemma dist_wComb_anchor_le_of_le_tmBound {u x p : X} {b : ℝ} {M : ℕ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hu : dist u p ≤ (M : ℝ)) (hx : dist x p ≤ (M : ℝ)) :
    dist (W u x b) p ≤ (M : ℝ) := by
  rw [dist_comm]
  have h1 := W.dist_le_convex_comb (z := p) (x := u) (y := x) hb
  rw [dist_comm p u, dist_comm p x] at h1
  nlinarith [hb.1, hb.2]

/-- **Lemma 3.1.(i), first bound**: for a common fixed point $p$
of $(T_n)$, $d(x_n, p) \le M$ for all $n \in \mathbb{N}$. -/
theorem dist_tikhonovMannSeq_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ p : X)
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannSeq W T lam beta u x₀ n) p ≤ (tmBound x₀ u p : ℝ) := by
  induction n with
  | zero => exact dist_left_le_tmBound x₀ u p
  | succ n ih =>
    rw [tikhonovMannSeq_succ, tikhonovMannAnchorSeq_apply]
    set uₙ := W u (tikhonovMannSeq W T lam beta u x₀ n) (beta n)
    have huₙ : dist uₙ p ≤ (tmBound x₀ u p : ℝ) :=
      dist_wComb_anchor_le_of_le_tmBound W (hbeta n) (dist_right_le_tmBound x₀ u p) ih
    have hTuₙ : dist (T n uₙ) p ≤ (tmBound x₀ u p : ℝ) := by
      calc dist (T n uₙ) p = dist (T n uₙ) (T n p) := by rw [hp n]
        _ ≤ 1 * dist uₙ p := by simpa using (hT n).dist_le_mul uₙ p
        _ = dist uₙ p := one_mul _
        _ ≤ (tmBound x₀ u p : ℝ) := huₙ
    exact dist_wComb_anchor_le_of_le_tmBound W (hlam n) huₙ hTuₙ

/-- **Lemma 3.1.(i), second bound**: $d(x_n, u) \le 2M$ for all
$n \in \mathbb{N}$. -/
theorem dist_tikhonovMannSeq_anchor_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ p : X)
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannSeq W T lam beta u x₀ n) u ≤ 2 * (tmBound x₀ u p : ℝ) := by
  have hx := dist_tikhonovMannSeq_le W u x₀ p hT hp hlam hbeta n
  have hu := dist_right_le_tmBound x₀ u p
  have htri := dist_triangle (tikhonovMannSeq W T lam beta u x₀ n) p u
  rw [dist_comm p u] at htri
  linarith

/-- **Lemma 3.1.(ii), first bound**: $d(u_n, p) \le M$ for all
$n \in \mathbb{N}$. -/
theorem dist_tikhonovMannAnchorSeq_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ p : X)
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannAnchorSeq W T lam beta u x₀ n) p ≤ (tmBound x₀ u p : ℝ) := by
  rw [tikhonovMannAnchorSeq_apply]
  exact dist_wComb_anchor_le_of_le_tmBound W (hbeta n) (dist_right_le_tmBound x₀ u p)
    (dist_tikhonovMannSeq_le W u x₀ p hT hp hlam hbeta n)

/-- **Lemma 3.1.(ii), second bound**: $d(u_n, T_n u_n) \le 2M$
for all $n \in \mathbb{N}$. -/
theorem dist_tikhonovMannAnchorSeq_apply_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ p : X)
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannAnchorSeq W T lam beta u x₀ n)
      (T n (tikhonovMannAnchorSeq W T lam beta u x₀ n)) ≤ 2 * (tmBound x₀ u p : ℝ) := by
  have huₙ := dist_tikhonovMannAnchorSeq_le W u x₀ p hT hp hlam hbeta n
  set uₙ := tikhonovMannAnchorSeq W T lam beta u x₀ n
  have hTuₙ : dist p (T n uₙ) ≤ (tmBound x₀ u p : ℝ) := by
    rw [dist_comm]
    calc dist (T n uₙ) p = dist (T n uₙ) (T n p) := by rw [hp n]
      _ ≤ 1 * dist uₙ p := by simpa using (hT n).dist_le_mul uₙ p
      _ = dist uₙ p := one_mul _
      _ ≤ (tmBound x₀ u p : ℝ) := huₙ
  have htri := dist_triangle uₙ p (T n uₙ)
  linarith

/-- Uniform step bound $d(x_n, x_{n+1}) \le 2M$ for all $n \in \mathbb{N}$. -/
theorem dist_tikhonovMannSeq_succ_le_two_mul_tmBound {T : ℕ → X → X} {lam beta : ℕ → ℝ}
    (u x₀ p : X) (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannSeq W T lam beta u x₀ n) (tikhonovMannSeq W T lam beta u x₀ (n + 1)) ≤
      2 * (tmBound x₀ u p : ℝ) := by
  have h1 := dist_tikhonovMannSeq_le W u x₀ p hT hp hlam hbeta n
  have h2 := dist_tikhonovMannSeq_le W u x₀ p hT hp hlam hbeta (n + 1)
  have htri := dist_triangle (tikhonovMannSeq W T lam beta u x₀ n) p
    (tikhonovMannSeq W T lam beta u x₀ (n + 1))
  rw [dist_comm p (tikhonovMannSeq W T lam beta u x₀ (n + 1))] at htri
  linarith

end BasicBounds

/-! ### 4. Recursive Inequalities for Asymptotic Regularity (Lemmas 3.2 and 3.3) -/

section RecursiveBounds

variable {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)

/-- **Lemma 3.2.(1)**:
$d(u_{n+1}, u_n) \le \beta_{n+1} d(x_{n+1}, x_n) + 2M |\beta_{n+1} - \beta_n|$. -/
theorem dist_tikhonovMannAnchorSeq_succ_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ p : X)
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannAnchorSeq W T lam beta u x₀ (n + 1))
      (tikhonovMannAnchorSeq W T lam beta u x₀ n) ≤
      beta (n + 1) *
        dist (tikhonovMannSeq W T lam beta u x₀ (n + 1)) (tikhonovMannSeq W T lam beta u x₀ n) +
        2 * (tmBound x₀ u p : ℝ) * |beta (n + 1) - beta n| := by
  have h2 := dist_tikhonovMannSeq_anchor_le W u x₀ p hT hp hlam hbeta n
  rw [tikhonovMannAnchorSeq_apply, tikhonovMannAnchorSeq_apply]
  have h1 := prop_W_derived_common_left W u (tikhonovMannSeq W T lam beta u x₀ (n + 1))
    (tikhonovMannSeq W T lam beta u x₀ n) (hbeta (n + 1)) (hbeta n)
  rw [dist_comm u (tikhonovMannSeq W T lam beta u x₀ n)] at h1
  have habs : 0 ≤ |beta (n + 1) - beta n| := abs_nonneg _
  nlinarith

/-- **Lemma 3.2.(2)**:
$d(x_{n+2}, x_{n+1}) \le \beta_{n+1} d(x_{n+1}, x_n) + d(T_{n+1} u_n, T_n u_n) +
2M (|\lambda_{n+1} - \lambda_n| + |\beta_{n+1} - \beta_n|)$. -/
theorem dist_tikhonovMannSeq_succ_succ_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ p : X)
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannSeq W T lam beta u x₀ (n + 2))
      (tikhonovMannSeq W T lam beta u x₀ (n + 1)) ≤
      beta (n + 1) *
        dist (tikhonovMannSeq W T lam beta u x₀ (n + 1)) (tikhonovMannSeq W T lam beta u x₀ n) +
        dist (T (n + 1) (tikhonovMannAnchorSeq W T lam beta u x₀ n))
          (T n (tikhonovMannAnchorSeq W T lam beta u x₀ n)) +
        2 * (tmBound x₀ u p : ℝ) * (|lam (n + 1) - lam n| + |beta (n + 1) - beta n|) := by
  have hTuₙ := dist_tikhonovMannAnchorSeq_apply_le W u x₀ p hT hp hlam hbeta n
  have hu_step := dist_tikhonovMannAnchorSeq_succ_le W u x₀ p hT hp hlam hbeta n
  set uₙ := tikhonovMannAnchorSeq W T lam beta u x₀ n
  set uₙ₁ := tikhonovMannAnchorSeq W T lam beta u x₀ (n + 1)
  have hgen := prop_W_derived_general W uₙ₁ uₙ (T (n + 1) uₙ₁) (T n uₙ)
    (hlam (n + 1)) (hlam n)
  have htri : dist (T (n + 1) uₙ₁) (T n uₙ) ≤ dist uₙ₁ uₙ + dist (T (n + 1) uₙ) (T n uₙ) := by
    have hTlip : dist (T (n + 1) uₙ₁) (T (n + 1) uₙ) ≤ dist uₙ₁ uₙ := by
      simpa using (hT (n + 1)).dist_le_mul uₙ₁ uₙ
    linarith [dist_triangle (T (n + 1) uₙ₁) (T (n + 1) uₙ) (T n uₙ)]
  have hlam_n0 : 0 ≤ lam n := (hlam n).1
  have hlam_n1 : lam n ≤ 1 := (hlam n).2
  have hlam_n1_0 : 0 ≤ lam (n + 1) := (hlam (n + 1)).1
  have hlam_n1_1 : lam (n + 1) ≤ 1 := (hlam (n + 1)).2
  have hdT_nonneg : 0 ≤ dist (T (n + 1) uₙ) (T n uₙ) := dist_nonneg
  have hmul1 : lam (n + 1) * dist (T (n + 1) uₙ₁) (T n uₙ) ≤
      lam (n + 1) * (dist uₙ₁ uₙ + dist (T (n + 1) uₙ) (T n uₙ)) :=
    mul_le_mul_of_nonneg_left htri hlam_n1_0
  have hmul2 : lam (n + 1) * dist (T (n + 1) uₙ) (T n uₙ) ≤
      1 * dist (T (n + 1) uₙ) (T n uₙ) :=
    mul_le_mul_of_nonneg_right hlam_n1_1 hdT_nonneg
  have hmul3 : |lam (n + 1) - lam n| * dist uₙ (T n uₙ) ≤
      |lam (n + 1) - lam n| * (2 * (tmBound x₀ u p : ℝ)) :=
    mul_le_mul_of_nonneg_left hTuₙ (abs_nonneg _)
  change dist (W uₙ₁ (T (n + 1) uₙ₁) (lam (n + 1))) (W uₙ (T n uₙ) (lam n)) ≤ _
  linarith

/-- **Lemma 3.3.(i)**:
$d(u_n, T_n x_n) \le (1 - \beta_n) d(u, T_n x_n) + \beta_n d(x_n, T_n x_n)$. -/
theorem dist_tikhonovMannAnchorSeq_apply_self_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ : X)
    (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannAnchorSeq W T lam beta u x₀ n)
      (T n (tikhonovMannSeq W T lam beta u x₀ n)) ≤
      (1 - beta n) * dist u (T n (tikhonovMannSeq W T lam beta u x₀ n)) +
        beta n * dist (tikhonovMannSeq W T lam beta u x₀ n)
          (T n (tikhonovMannSeq W T lam beta u x₀ n)) := by
  set xₙ := tikhonovMannSeq W T lam beta u x₀ n
  set w := W u (T n xₙ) (beta n)
  have htri := dist_triangle (W u xₙ (beta n)) w (T n xₙ)
  have hright := prop_W_derived_dist_right W u (T n xₙ) (hbeta n)
  rw [dist_comm] at hright
  have hw4 := W.dist_conical (x := u) (y := xₙ) (x' := u) (y' := T n xₙ) (hbeta n)
  rw [dist_self, mul_zero, zero_add] at hw4
  rw [tikhonovMannAnchorSeq_apply]
  linarith

/-- **Lemma 3.3.(ii)**:
$d(x_n, T_n x_n) \le d(x_n, x_{n+1}) + (1 - \beta_n) d(u, x_n) +
(1 - \lambda_n) d(x_n, T_n x_n)$. -/
theorem dist_tikhonovMannSeq_apply_self_le {T : ℕ → X → X} {lam beta : ℕ → ℝ}
    (u x₀ : X) (hT : ∀ n, LipschitzWith 1 (T n)) (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
    (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (tikhonovMannSeq W T lam beta u x₀ n)
      (T n (tikhonovMannSeq W T lam beta u x₀ n)) ≤
      dist (tikhonovMannSeq W T lam beta u x₀ n) (tikhonovMannSeq W T lam beta u x₀ (n + 1)) +
        (1 - beta n) * dist u (tikhonovMannSeq W T lam beta u x₀ n) +
        (1 - lam n) *
          dist (tikhonovMannSeq W T lam beta u x₀ n)
            (T n (tikhonovMannSeq W T lam beta u x₀ n)) := by
  have huTx := dist_tikhonovMannAnchorSeq_apply_self_le W (T := T) (lam := lam) (beta := beta)
    u x₀ hbeta n
  have hux : dist (tikhonovMannAnchorSeq W T lam beta u x₀ n)
      (tikhonovMannSeq W T lam beta u x₀ n) =
      (1 - beta n) * dist u (tikhonovMannSeq W T lam beta u x₀ n) := by
    rw [tikhonovMannAnchorSeq_apply, dist_comm]
    exact prop_W_derived_dist_right W u _ (hbeta n)
  set xₙ := tikhonovMannSeq W T lam beta u x₀ n
  set uₙ := tikhonovMannAnchorSeq W T lam beta u x₀ n
  have htri1 := dist_triangle xₙ (tikhonovMannSeq W T lam beta u x₀ (n + 1)) (T n xₙ)
  have hw1 : dist (tikhonovMannSeq W T lam beta u x₀ (n + 1)) (T n xₙ) ≤
      (1 - lam n) * dist uₙ (T n xₙ) + lam n * dist (T n uₙ) (T n xₙ) := by
    rw [tikhonovMannSeq_succ, dist_comm]
    have h := W.dist_le_convex_comb (z := T n xₙ) (x := uₙ) (y := T n uₙ) (hlam n)
    rwa [dist_comm (T n xₙ) uₙ, dist_comm (T n xₙ) (T n uₙ)] at h
  have hTlip : dist (T n uₙ) (T n xₙ) ≤ dist uₙ xₙ := by
    simpa using (hT n).dist_le_mul uₙ xₙ
  have htri2 := dist_triangle u xₙ (T n xₙ)
  have h1lam : 0 ≤ 1 - lam n := sub_nonneg.2 (hlam n).2
  have h1beta : 0 ≤ 1 - beta n := sub_nonneg.2 (hbeta n).2
  have hlam0 : 0 ≤ lam n := (hlam n).1
  have huTx' : dist uₙ (T n xₙ) ≤ (1 - beta n) * dist u xₙ + dist xₙ (T n xₙ) := by
    have := mul_le_mul_of_nonneg_left htri2 h1beta
    linarith
  have hmul1 : (1 - lam n) * dist uₙ (T n xₙ) ≤
      (1 - lam n) * ((1 - beta n) * dist u xₙ + dist xₙ (T n xₙ)) :=
    mul_le_mul_of_nonneg_left huTx' h1lam
  have hmul2 : lam n * dist (T n uₙ) (T n xₙ) ≤ lam n * ((1 - beta n) * dist u xₙ) :=
    mul_le_mul_of_nonneg_left (hTlip.trans_eq hux) hlam0
  linarith

/-- **Lemma 3.3.(iii)**:
$\lambda_n d(x_n, T_n x_n) \le d(x_n, x_{n+1}) + 2M (1 - \beta_n)$. -/
theorem mul_dist_tikhonovMannSeq_apply_self_le {T : ℕ → X → X} {lam beta : ℕ → ℝ} (u x₀ p : X)
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    lam n * dist (tikhonovMannSeq W T lam beta u x₀ n) (T n (tikhonovMannSeq W T lam beta u x₀ n)) ≤
      dist (tikhonovMannSeq W T lam beta u x₀ n) (tikhonovMannSeq W T lam beta u x₀ (n + 1)) +
        2 * (tmBound x₀ u p : ℝ) * (1 - beta n) := by
  have h1 := dist_tikhonovMannSeq_apply_self_le W u x₀ hT hlam hbeta n
  have h2 := dist_tikhonovMannSeq_anchor_le W u x₀ p hT hp hlam hbeta n
  rw [dist_comm] at h2
  have h1beta : 0 ≤ 1 - beta n := sub_nonneg.2 (hbeta n).2
  nlinarith

end RecursiveBounds

end Papers.arxiv_2304_11366
