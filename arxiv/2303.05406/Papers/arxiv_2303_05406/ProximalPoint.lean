module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horaţiu Cheval, Laurenţiu Leuştean, "Linear
   rates of asymptotic regularity for Halpern-type iterations", arXiv:2303.05406 (v3),
   https://arxiv.org/abs/2303.05406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05406.Preliminaries
public import PaperLib.Geometry.Metric.JostResolvent
public import PaperLib.Optimization.MonotoneOperator.JointResolvent

/-!
# Linear Rates of Asymptotic Regularity for Halpern-Type Proximal Point Algorithms

This module formalizes Sections 3.4--3.6 of Horațiu Cheval and Laurențiu Leuștean,
*Linear rates of asymptotic regularity for Halpern-type iterations* (`arXiv:2303.05406v3`,
`main.tex`), covering the Halpern-type abstract proximal point
algorithm (HAPPA) in $W$-hyperbolic spaces, the Halpern-type proximal point algorithm (HPPA) for
maximally monotone operators on real Hilbert spaces, and the proximal point algorithm with Jost
resolvents for proper, geodesically convex, lower semicontinuous functionals on complete
$\mathrm{CAT}(0)$ spaces. All declarations are placed inside `namespace Papers.arxiv_2303_05406`.

Using the Sabach--Shtern recurrence lemma (`sabachShtern_le`) together with condition `(C1)`
(`Metric.IsConditionC1`), we establish $O(1 / (n + 2))$ quantitative estimates and explicit linear
rates of asymptotic regularity, $(T_n)$-asymptotic regularity, and $T_m$-asymptotic regularity for
$\alpha_n = 1 - \frac{2}{n + 2}$ and $\gamma_n = \frac{n + 2}{n + 1}$.

## Main declarations (`namespace Papers.arxiv_2303_05406`)

- **HAPPA**: `happaSeq`, `happaSeq_def`, `happaSeq_zero`, `happaSeq_succ`,
  `isJointlyP2_isConditionC1`, `isJointlyFirmlyNonexpansive_isJointlyP2`,
  `isJointlyFirmlyNonexpansive_isConditionC1`, `happaSeq_dist_fixedPt_le`,
  `happaSeq_dist_apply_le_two_mul`, `happaSeq_dist_anchor_apply_le_two_mul`,
  `happaSeq_dist_succ_le`, `happaSeq_dist_apply_le`, `happaSeq_dist_apply_other_le`,
  `happaSeq_dist_succ_le_div`, `happaSeq_dist_apply_le_div`, `happaSeq_dist_apply_other_le_div`,
  `happaSeq_rates`.
- **HPPA**: `hppaSeq`, `hppaSeq_def`, `hppaSeq_zero`, `hppaSeq_succ`, `hppaSeq_alpha_one_succ`,
  `hppaSeq_gamma_const_eq_halpernSeq`, `hppaSeq_gamma_const_succ`, `hppaSeq_bounds`,
  `hppaSeq_rates`.
- **Jost resolvent HAPPA**: `jostHappaSeq`, `jostHappaSeq_def`, `jostHappaSeq_zero`,
  `jostHappaSeq_succ`, `jostHappaSeq_bounds`, `jostHappaSeq_rates`.
- **Witnesses**: `exists_hppaSeq_rates_euclidean_two`, `exists_jostHappaSeq_rates_euclidean_two`,
  `exists_happaSeq_not_asymptoticallyRegular_without_fixedPt`.

## Source correspondence

Anchored to `main.tex` (Sections 3.4--3.6, lines 348--516):
- Section 3.4 (Halpern-type abstract proximal point algorithm):
  - `\label{eq:happa}`: `happaSeq`, `happaSeq_def`, `happaSeq_zero`, `happaSeq_succ`.
  - `\label{prop:happa-bounds}`: `happaSeq_dist_fixedPt_le`, `happaSeq_dist_apply_le_two_mul`,
    `happaSeq_dist_anchor_apply_le_two_mul`.
  - `\label{main-ineq-HPPA}` & CAT(0) condition `(C1)` recalls (lines 373--378):
    `isJointlyP2_isConditionC1`, `isJointlyFirmlyNonexpansive_isJointlyP2`,
    `isJointlyFirmlyNonexpansive_isConditionC1`.
  - `\label{eq:happa-main-ineq}`: `happaSeq_dist_succ_le`.
  - `\label{prop:T-as-reg-ineq}` (`\eqref{Tn-as-reg-ineq}`, `\eqref{Tm-as-reg-ineq}`):
    `happaSeq_dist_apply_le`, `happaSeq_dist_apply_other_le`.
  - `\label{happa-main}`: `happaSeq_dist_succ_le_div`, `happaSeq_dist_apply_le_div`,
    `happaSeq_dist_apply_other_le_div`.
  - `\label{linear-rates-HAPP}` & `\label{linear-rates-HAPPA}`: `happaSeq_rates`.
- Section 3.5 (Halpern-type proximal point algorithm, lines 464--493):
  - `\label{eq:hppa}`: `hppaSeq`, `hppaSeq_def`, `hppaSeq_zero`, `hppaSeq_succ`.
  - Special cases (`\alpha_n = 1` and constant `\gamma_n = \gamma`, lines 481--482):
    `hppaSeq_alpha_one_succ`, `hppaSeq_gamma_const_eq_halpernSeq`, `hppaSeq_gamma_const_succ`.
  - Quantitative bounds and linear rates: `hppaSeq_bounds`, `hppaSeq_rates`.
- Section 3.6 (Minimizers of proper convex lsc functions, lines 494--515):
  - Jost resolvent iteration: `jostHappaSeq`, `jostHappaSeq_def`, `jostHappaSeq_zero`,
    `jostHappaSeq_succ`.
  - Quantitative bounds and linear rates: `jostHappaSeq_bounds`, `jostHappaSeq_rates`.

## Source Note

Minor typographical slip in `main.tex` lines 358 and 479 writing
$x, u \in C$ where the domain of $(T_n)$ and $A$ is the ambient space $X$; formalized directly on
the ambient space $X$ (convex subsets are covered via `Metric.WHyperbolicSpace.subtype`).
-/

public section

namespace Papers.arxiv_2303_05406

open Set Metric Metric.WHyperbolicSpace

/-! ### 1. Halpern-Type Abstract Proximal Point Algorithm (HAPPA) -/

section ConditionC1

/-- Section 3.4 (`\eqref{main-ineq-HPPA}`): any jointly $(P_2)$ family satisfies condition
`(C1)`. -/
theorem isJointlyP2_isConditionC1 {ι X : Type*} [PseudoMetricSpace X] {T : ι → X → X}
    {γ : ι → ℝ} (h : IsJointlyP2 T γ) : IsConditionC1 T γ :=
  h.isConditionC1

/-- Section 3.4 (`main.tex` lines 373--378): on a $\mathrm{CAT}(0)$ space, any jointly firmly
nonexpansive family with respect to `ofCATZeroSpace X` is jointly $(P_2)$. -/
theorem isJointlyFirmlyNonexpansive_isJointlyP2 {ι X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {T : ι → X → X} {γ : ι → ℝ}
    (h : (ofCATZeroSpace X).IsJointlyFirmlyNonexpansive T γ) : IsJointlyP2 T γ :=
  h.isJointlyP2

/-- Section 3.4 (`main.tex` lines 375--378): on any $W$-hyperbolic space, any jointly firmly
nonexpansive family satisfies condition `(C1)`. -/
theorem isJointlyFirmlyNonexpansive_isConditionC1 {ι X : Type*} [PseudoMetricSpace X]
    {W : WHyperbolicSpace X} {T : ι → X → X} {γ : ι → ℝ}
    (h : W.IsJointlyFirmlyNonexpansive T γ) : IsConditionC1 T γ :=
  h.isConditionC1

end ConditionC1

section HAPPA

variable {X : Type*} [PseudoMetricSpace X]

/-- The Halpern-type abstract proximal point algorithm (HAPPA) sequence in a $W$-hyperbolic space
`W`: starting from `x`, step `n + 1` forms the convex combination `W u (T n (x_n)) (α n)` between
the anchor `u` and `T n (x_n)`. -/
def happaSeq (W : WHyperbolicSpace X) (T : ℕ → X → X) (α : ℕ → ℝ) (u x : X) : ℕ → X
  | 0 => x
  | n + 1 => W u (T n (happaSeq W T α u x n)) (α n)

/-- Definitional `Nat.rec` representation of `happaSeq`. -/
theorem happaSeq_def (W : WHyperbolicSpace X) (T : ℕ → X → X) (α : ℕ → ℝ) (u x : X) :
    happaSeq W T α u x = Nat.rec x (fun n y ↦ W u (T n y) (α n)) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [happaSeq, ih]

/-- Initial term of the HAPPA iteration. -/
@[simp, grind =]
theorem happaSeq_zero (W : WHyperbolicSpace X) (T : ℕ → X → X) (α : ℕ → ℝ) (u x : X) :
    happaSeq W T α u x 0 = x := by
  rfl

/-- Successor step of the HAPPA iteration. -/
@[simp, grind =]
theorem happaSeq_succ (W : WHyperbolicSpace X) (T : ℕ → X → X) (α : ℕ → ℝ) (u x : X) (n : ℕ) :
    happaSeq W T α u x (n + 1) = W u (T n (happaSeq W T α u x n)) (α n) := by
  rfl

private lemma dist_fixedPt_apply_le {T : X → X} {p y : X} {M : ℝ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hy : dist y p ≤ M) :
    dist p (T y) ≤ M := by
  calc
    dist p (T y) = dist (T y) (T p) := by rw [dist_comm, hp]
    _ ≤ dist y p := by simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul y p
    _ ≤ M := hy

/-- Uniform distance bound to a common fixed point along the HAPPA sequence: if each `T n` is
$1$-Lipschitz, `α n ∈ [0, 1]`, `p` is a common fixed point of `(T n)`, and both `dist x p ≤ M` and
`dist u p ≤ M`, then `dist (happaSeq W T α u x n) p ≤ M` for all `n : ℕ`. -/
theorem happaSeq_dist_fixedPt_le (W : WHyperbolicSpace X) {T : ℕ → X → X} {α : ℕ → ℝ}
    {u x p : X} (hT : ∀ n, LipschitzWith 1 (T n)) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hp : ∀ n, Function.IsFixedPt (T n) p) {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M)
    (n : ℕ) :
    dist (happaSeq W T α u x n) p ≤ M := by
  induction n with
  | zero => simpa only [happaSeq_zero] using hxM
  | succ n ih =>
    have hTn := dist_fixedPt_apply_le (hT n) (hp n) ih
    have hpu : dist p u ≤ M := by rwa [dist_comm]
    have hconv := W.dist_le_convex_comb (z := p) (x := u)
      (y := T n (happaSeq W T α u x n)) (hα n)
    rw [happaSeq_succ, dist_comm]
    calc
      dist p (W u (T n (happaSeq W T α u x n)) (α n))
          ≤ (1 - α n) * dist p u + α n * dist p (T n (happaSeq W T α u x n)) := hconv
      _ ≤ (1 - α n) * M + α n * M := add_le_add
          (mul_le_mul_of_nonneg_left hpu (sub_nonneg.2 (hα n).2))
          (mul_le_mul_of_nonneg_left hTn (hα n).1)
      _ = M := by ring

/-- Residual bound `dist (x_n) (T n (x_n)) ≤ 2 * M` along the HAPPA sequence under the common
fixed-point ball hypothesis. -/
theorem happaSeq_dist_apply_le_two_mul (W : WHyperbolicSpace X) {T : ℕ → X → X} {α : ℕ → ℝ}
    {u x p : X} (hT : ∀ n, LipschitzWith 1 (T n)) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hp : ∀ n, Function.IsFixedPt (T n) p) {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M)
    (n : ℕ) :
    dist (happaSeq W T α u x n) (T n (happaSeq W T α u x n)) ≤ 2 * M := by
  have hxnp := happaSeq_dist_fixedPt_le W hT hα hp hxM huM n
  have hTn := dist_fixedPt_apply_le (hT n) (hp n) hxnp
  linarith [dist_triangle (happaSeq W T α u x n) p (T n (happaSeq W T α u x n))]

/-- Anchor-to-image distance bound `dist u (T n (x_n)) ≤ 2 * M` along the HAPPA sequence under the
common fixed-point ball hypothesis. -/
theorem happaSeq_dist_anchor_apply_le_two_mul (W : WHyperbolicSpace X) {T : ℕ → X → X} {α : ℕ → ℝ}
    {u x p : X} (hT : ∀ n, LipschitzWith 1 (T n)) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hp : ∀ n, Function.IsFixedPt (T n) p) {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M)
    (n : ℕ) :
    dist u (T n (happaSeq W T α u x n)) ≤ 2 * M := by
  have hTn := dist_fixedPt_apply_le (hT n) (hp n)
    (happaSeq_dist_fixedPt_le W hT hα hp hxM huM n)
  linarith [dist_triangle u p (T n (happaSeq W T α u x n))]

/-- Recursive step-distance inequality for the HAPPA sequence under condition `(C1)`:
`dist (x_{n+2}) (x_{n+1}) ≤ α (n + 1) * dist (x_{n+1}) (x_n) +`
`(2 * M * α (n + 1) * |γ n - γ (n + 1)|) / γ n + 2 * M * |α (n + 1) - α n|`. -/
theorem happaSeq_dist_succ_le (W : WHyperbolicSpace X) {T : ℕ → X → X} {α γ : ℕ → ℝ}
    {u x p : X} (hT : ∀ n, LipschitzWith 1 (T n)) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hC1 : IsConditionC1 T γ) (hp : ∀ n, Function.IsFixedPt (T n) p)
    {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M) (n : ℕ) :
    dist (happaSeq W T α u x (n + 2)) (happaSeq W T α u x (n + 1)) ≤
      α (n + 1) * dist (happaSeq W T α u x (n + 1)) (happaSeq W T α u x n) +
        (2 * M * α (n + 1) * |γ n - γ (n + 1)|) / γ n +
        2 * M * |α (n + 1) - α n| := by
  set s := happaSeq W T α u x
  have hα1 : 0 ≤ α (n + 1) := (hα (n + 1)).1
  have hhet : dist (s (n + 2)) (s (n + 1)) ≤
      α (n + 1) * dist (T (n + 1) (s (n + 1))) (T n (s n)) +
        |α (n + 1) - α n| * dist u (T n (s n)) := by
    have h := W.dist_conical_hetero (x := u) (y := u) (z := T (n + 1) (s (n + 1)))
      (w := T n (s n)) (hα (n + 1)) (hα n)
    simpa only [s, happaSeq_succ, dist_self, mul_zero, zero_add] using h
  have hlip : dist (T (n + 1) (s (n + 1))) (T (n + 1) (s n)) ≤ dist (s (n + 1)) (s n) := by
    simpa only [NNReal.coe_one, one_mul] using (hT (n + 1)).dist_le_mul (s (n + 1)) (s n)
  have hc1 : dist (T (n + 1) (s n)) (T n (s n)) ≤
      |γ n - γ (n + 1)| / γ n * dist (s n) (T n (s n)) := by
    rw [dist_comm]; exact hC1.dist_le n (n + 1) (s n)
  have hTdiff : dist (T (n + 1) (s (n + 1))) (T n (s n)) ≤
      dist (s (n + 1)) (s n) + |γ n - γ (n + 1)| / γ n * dist (s n) (T n (s n)) :=
    (dist_triangle _ (T (n + 1) (s n)) _).trans (add_le_add hlip hc1)
  have hres := happaSeq_dist_apply_le_two_mul W hT hα hp hxM huM n
  have hanc := happaSeq_dist_anchor_apply_le_two_mul W hT hα hp hxM huM n
  have hcoeff : 0 ≤ α (n + 1) * (|γ n - γ (n + 1)| / γ n) :=
    mul_nonneg hα1 (div_nonneg (abs_nonneg _) (hC1.pos n).le)
  have h1 := mul_le_mul_of_nonneg_left hTdiff hα1
  have h2 := mul_le_mul_of_nonneg_left hres hcoeff
  have h3 := mul_le_mul_of_nonneg_left hanc (abs_nonneg (α (n + 1) - α n))
  have hrw : (α (n + 1) * (|γ n - γ (n + 1)| / γ n)) * (2 * M) =
      (2 * M * α (n + 1) * |γ n - γ (n + 1)|) / γ n := by ring
  linarith

/-- Comparison between the residual `dist (x_n) (T n (x_n))` and the consecutive step distance
`dist (x_n) (x_{n+1})` along the HAPPA sequence. -/
theorem happaSeq_dist_apply_le (W : WHyperbolicSpace X) {T : ℕ → X → X} {α : ℕ → ℝ}
    {u x p : X} (hT : ∀ n, LipschitzWith 1 (T n)) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (hp : ∀ n, Function.IsFixedPt (T n) p) {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M)
    (n : ℕ) :
    dist (happaSeq W T α u x n) (T n (happaSeq W T α u x n)) ≤
      dist (happaSeq W T α u x n) (happaSeq W T α u x (n + 1)) + 2 * M * (1 - α n) := by
  have hanc := happaSeq_dist_anchor_apply_le_two_mul W hT hα hp hxM huM n
  have htri := dist_triangle (happaSeq W T α u x n) (happaSeq W T α u x (n + 1))
    (T n (happaSeq W T α u x n))
  rw [happaSeq_succ, W.dist_apply_target u (T n (happaSeq W T α u x n)) (hα n)] at htri
  have hmul := mul_le_mul_of_nonneg_left hanc (sub_nonneg.2 (hα n).2)
  rw [happaSeq_succ]
  linarith

/-- Comparison between the fixed-index residual `dist (x_n) (T m (x_n))` and the diagonal residual
`dist (x_n) (T n (x_n))` under condition `(C1)`. -/
theorem happaSeq_dist_apply_other_le (W : WHyperbolicSpace X) {T : ℕ → X → X} {α γ : ℕ → ℝ}
    (u x : X) (hC1 : IsConditionC1 T γ) (m n : ℕ) :
    dist (happaSeq W T α u x n) (T m (happaSeq W T α u x n)) ≤
      dist (happaSeq W T α u x n) (T n (happaSeq W T α u x n)) +
        |γ n - γ m| / γ n * dist (happaSeq W T α u x n) (T n (happaSeq W T α u x n)) :=
  hC1.dist_le_add n m (happaSeq W T α u x n)

private lemma alpha_mem_Icc (n : ℕ) : (1 - 2 / ((n : ℝ) + 2)) ∈ Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle : (2 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
    (div_le_one hpos).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨sub_nonneg.2 hle, sub_le_self _ (by positivity)⟩

/-- Explicit $O(1 / (n + 2))$ consecutive step-distance bound for the HAPPA sequence with
$\alpha_n = 1 - \frac{2}{n + 2}$ and $\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem happaSeq_dist_succ_le_div (W : WHyperbolicSpace X) {T : ℕ → X → X} {u x p : X}
    (hT : ∀ n, LipschitzWith 1 (T n))
    (hC1 : IsConditionC1 T (fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)))
    (hp : ∀ n, Function.IsFixedPt (T n) p)
    {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M) (n : ℕ) :
    dist (happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x (n + 1))
        (happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x n) ≤
      6 * M / ((n : ℝ) + 2) := by
  let α : ℕ → ℝ := fun k ↦ 1 - 2 / ((k : ℝ) + 2)
  let γ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)
  let a : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 2)
  let c : ℕ → ℝ := fun k ↦ M * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 2 * M
  let xSeq : ℕ → X := happaSeq W T α u x
  let s : ℕ → ℝ := fun k ↦ dist (xSeq (k + 1)) (xSeq k)
  have hM : 0 ≤ M := dist_nonneg.trans hxM
  have hs0 : s 0 ≤ 3 * M := by
    have h1 := happaSeq_dist_fixedPt_le W hT alpha_mem_Icc hp hxM huM 1
    have h0 := happaSeq_dist_fixedPt_le W hT alpha_mem_Icc hp hxM huM 0
    have htri := dist_triangle (xSeq 1) p (xSeq 0)
    rw [dist_comm p (xSeq 0)] at htri
    linarith
  have hc : ∀ k, c k ≤ 3 * M := fun k ↦ by
    dsimp only [c]
    have hfrac : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hfrac hM
    linarith [show M * ((k : ℝ) + 1) / ((k : ℝ) + 2) =
      M * (((k : ℝ) + 1) / ((k : ℝ) + 2)) by ring]
  have hs_rec : ∀ k, s (k + 1) ≤ (1 - 1 * a (k + 1)) * s k + (a k - a (k + 1)) * c k := by
    intro k
    have hstep := happaSeq_dist_succ_le W hT alpha_mem_Icc hC1 hp hxM huM k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hα_diff : 0 ≤ α (k + 1) - α k := by
      dsimp only [α]; push_cast
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hk2 (by linarith :
        (k : ℝ) + 2 ≤ (k : ℝ) + 1 + 2)]
    have hγ_diff : 0 ≤ γ k - γ (k + 1) := by
      dsimp only [γ]; push_cast
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) hk1]; nlinarith
    have hid : α (k + 1) * s k + (2 * M * α (k + 1) * |γ k - γ (k + 1)|) / γ k +
        2 * M * |α (k + 1) - α k| =
        (1 - 1 * a (k + 1)) * s k + (a k - a (k + 1)) * c k := by
      rw [abs_of_nonneg hγ_diff, abs_of_nonneg hα_diff]
      dsimp only [α, γ, a, c]; push_cast; field_simp [hk1.ne', hk2.ne', hk3.ne']; ring
    exact hstep.trans_eq hid
  have hss := sabachShtern_le (L := 3 * M) (J := 2) (N := 2) (γ := 1)
    (by linarith) le_rfl le_rfl zero_lt_one le_rfl
    (fun k ↦ by dsimp only [a]; rw [one_mul]) hc hs0 hs_rec n
  exact hss.trans_eq (by ring)

/-- Explicit $O(1 / (n + 2))$ diagonal residual bound `dist (x_n) (T n (x_n)) ≤ 10 * M / (n + 2)`
for the HAPPA sequence with $\alpha_n = 1 - \frac{2}{n + 2}$ and
$\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem happaSeq_dist_apply_le_div (W : WHyperbolicSpace X) {T : ℕ → X → X} {u x p : X}
    (hT : ∀ n, LipschitzWith 1 (T n))
    (hC1 : IsConditionC1 T (fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)))
    (hp : ∀ n, Function.IsFixedPt (T n) p)
    {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M) (n : ℕ) :
    dist (happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x n)
        (T n (happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x n)) ≤
      10 * M / ((n : ℝ) + 2) := by
  have h1 := happaSeq_dist_apply_le W hT alpha_mem_Icc hp hxM huM n
  have h2 := happaSeq_dist_succ_le_div W hT hC1 hp hxM huM n
  rw [dist_comm] at h2
  linarith [show 6 * M / ((n : ℝ) + 2) + 2 * M * (1 - (1 - 2 / ((n : ℝ) + 2))) =
    10 * M / ((n : ℝ) + 2) by ring]

/-- Explicit $O(1 / (n + 2))$ fixed-index residual bound
`dist (x_n) (T m (x_n)) ≤ 20 * M / (n + 2)` for the HAPPA sequence with
$\alpha_n = 1 - \frac{2}{n + 2}$ and $\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem happaSeq_dist_apply_other_le_div (W : WHyperbolicSpace X) {T : ℕ → X → X} {u x p : X}
    (hT : ∀ n, LipschitzWith 1 (T n))
    (hC1 : IsConditionC1 T (fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)))
    (hp : ∀ n, Function.IsFixedPt (T n) p)
    {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M) (m n : ℕ) :
    dist (happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x n)
        (T m (happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x n)) ≤
      20 * M / ((n : ℝ) + 2) := by
  let γ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)
  have hratio : |γ n - γ m| / γ n ≤ 1 := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiff : γ n - γ m = ((m : ℝ) - (n : ℝ)) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by
      dsimp only [γ]; field_simp [hn1.ne', hm1.ne']; ring
    have heq : |γ n - γ m| / γ n = |(m : ℝ) - (n : ℝ)| / (((m : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [hdiff, abs_div, abs_of_pos (mul_pos hn1 hm1)]
      dsimp only [γ]; field_simp [hn1.ne', hn2.ne', hm1.ne']
    rw [heq, div_le_one (mul_pos hm1 hn2), abs_le]
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n],
      by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]⟩
  have h1 := happaSeq_dist_apply_other_le W (α := fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x hC1 m n
  have h2 := happaSeq_dist_apply_le_div W hT hC1 hp hxM huM n
  have h3 := mul_le_mul_of_nonneg_right hratio
    (dist_nonneg (x := happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x n)
      (y := T n (happaSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u x n)))
  dsimp only [γ] at h3
  linarith [show 2 * (10 * M / ((n : ℝ) + 2)) = 20 * M / ((n : ℝ) + 2) by ring]

/-- Explicit linear rates of asymptotic regularity, $(T_n)$-asymptotic regularity, and
$T_m$-asymptotic regularity for the HAPPA sequence with $\alpha_n = 1 - \frac{2}{n + 2}$ and
$\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem happaSeq_rates (W : WHyperbolicSpace X) {T : ℕ → X → X} {u x p : X}
    (hT : ∀ n, LipschitzWith 1 (T n))
    (hC1 : IsConditionC1 T (fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)))
    (hp : ∀ n, Function.IsFixedPt (T n) p)
    {M : ℕ} (hM : 1 ≤ M) (hxM : dist x p ≤ (M : ℝ)) (huM : dist u p ≤ (M : ℝ)) :
    let xSeq := happaSeq W T (fun n ↦ 1 - 2 / ((n : ℝ) + 2)) u x
    (IsConvergenceRate (fun n ↦ dist (xSeq n) (xSeq (n + 1))) (fun k ↦ 6 * M * (k + 1) - 2) ∧
      IsAsymptoticallyRegular xSeq) ∧
    (IsConvergenceRate (fun n ↦ dist (xSeq n) (T n (xSeq n))) (fun k ↦ 10 * M * (k + 1) - 2) ∧
      IsFamilyAsymptoticallyRegular T xSeq) ∧
    (∀ m : ℕ,
      IsConvergenceRate (fun n ↦ dist (xSeq n) (T m (xSeq n))) (fun k ↦ 20 * M * (k + 1) - 2) ∧
        IsMapAsymptoticallyRegular (T m) xSeq) := by
  intro xSeq
  have hr1 : IsConvergenceRate (fun n ↦ dist (xSeq n) (xSeq (n + 1)))
      (fun k ↦ 6 * M * (k + 1) - 2) :=
    isConvergenceRate_nat_sub (N₀ := 0) (K := 6 * M) (D := 2) (by omega) (by omega) fun n _ ↦ by
      have h := happaSeq_dist_succ_le_div W hT hC1 hp hxM huM n
      rw [dist_comm] at h; simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hr2 : IsConvergenceRate (fun n ↦ dist (xSeq n) (T n (xSeq n)))
      (fun k ↦ 10 * M * (k + 1) - 2) :=
    isConvergenceRate_nat_sub (N₀ := 0) (K := 10 * M) (D := 2) (by omega) (by omega) fun n _ ↦ by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        happaSeq_dist_apply_le_div W hT hC1 hp hxM huM n
  have hr3 : ∀ m : ℕ, IsConvergenceRate (fun n ↦ dist (xSeq n) (T m (xSeq n)))
      (fun k ↦ 20 * M * (k + 1) - 2) := fun m ↦
    isConvergenceRate_nat_sub (N₀ := 0) (K := 20 * M) (D := 2) (by omega) (by omega) fun n _ ↦ by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        happaSeq_dist_apply_other_le_div W hT hC1 hp hxM huM m n
  exact ⟨⟨hr1, hr1.isAsymptoticallyRegular⟩, ⟨hr2, hr2.isFamilyAsymptoticallyRegular⟩,
    fun m ↦ ⟨hr3 m, (hr3 m).isMapAsymptoticallyRegular⟩⟩

end HAPPA

/-! ### 2. Halpern-Type Proximal Point Algorithm (HPPA) for Maximally Monotone Operators -/

section HPPADef

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- The Halpern-type proximal point algorithm (HPPA) sequence for a set-valued operator
`A : H → Set H` with parameters `α, γ : ℕ → ℝ`, anchor `u`, and initial point `x`, defined as
`happaSeq` with the affine $W$-hyperbolic structure and resolvent family
`fun n ↦ MonotoneOperator.resolvent A (γ n)`. -/
noncomputable def hppaSeq (A : H → Set H) (α γ : ℕ → ℝ) (u x : H) : ℕ → H :=
  happaSeq (ofNormedSpace H) (fun n ↦ MonotoneOperator.resolvent A (γ n)) α u x

/-- Definitional equality expressing `hppaSeq` as an instance of `happaSeq`. -/
theorem hppaSeq_def (A : H → Set H) (α γ : ℕ → ℝ) (u x : H) :
    hppaSeq A α γ u x =
      happaSeq (ofNormedSpace H) (fun n ↦ MonotoneOperator.resolvent A (γ n)) α u x := by
  rfl

/-- Initial term of the HPPA iteration. -/
@[simp, grind =]
theorem hppaSeq_zero (A : H → Set H) (α γ : ℕ → ℝ) (u x : H) :
    hppaSeq A α γ u x 0 = x := by
  rw [hppaSeq_def, happaSeq_zero]

/-- Successor step of the HPPA iteration:
`x_{n+1} = (1 - α n) • u + α n • J_{γ_n A} (x_n)`. -/
@[simp, grind =]
theorem hppaSeq_succ (A : H → Set H) (α γ : ℕ → ℝ) (u x : H) (n : ℕ) :
    hppaSeq A α γ u x (n + 1) =
      (1 - α n) • u + α n • MonotoneOperator.resolvent A (γ n) (hppaSeq A α γ u x n) := by
  rw [hppaSeq_def, happaSeq_succ, ofNormedSpace_apply]

/-- Special case `α ≡ 1`: HPPA reduces to the classical proximal point algorithm
`x_{n+1} = J_{γ_n A} (x_n)`. -/
theorem hppaSeq_alpha_one_succ (A : H → Set H) (γ : ℕ → ℝ) (u x : H) (n : ℕ) :
    hppaSeq A (fun _ ↦ 1) γ u x (n + 1) =
      MonotoneOperator.resolvent A (γ n) (hppaSeq A (fun _ ↦ 1) γ u x n) := by
  rw [hppaSeq_succ, sub_self, zero_smul, one_smul, zero_add]

/-- Special case of constant step size `γ ≡ γ₀` (`main.tex` lines 481--482): HPPA coincides with
the Halpern iteration for the single resolvent `J_{γ₀ A}`. -/
theorem hppaSeq_gamma_const_eq_halpernSeq (A : H → Set H) (α : ℕ → ℝ) (γ₀ : ℝ) (u x : H) :
    hppaSeq A α (fun _ ↦ γ₀) u x =
      halpernSeq (ofNormedSpace H) (MonotoneOperator.resolvent A γ₀) α u x := by
  funext n
  induction n with
  | zero => rw [hppaSeq_zero, halpernSeq_zero]
  | succ n ih => rw [hppaSeq_succ, halpernSeq_succ, ofNormedSpace_apply, ih]

/-- Special case of constant step size `γ ≡ γ₀`: successor step of HPPA for the single
resolvent `J_{γ₀ A}`. -/
theorem hppaSeq_gamma_const_succ (A : H → Set H) (α : ℕ → ℝ) (γ₀ : ℝ) (u x : H) (n : ℕ) :
    hppaSeq A α (fun _ ↦ γ₀) u x (n + 1) =
      (1 - α n) • u + α n • MonotoneOperator.resolvent A γ₀ (hppaSeq A α (fun _ ↦ γ₀) u x n) :=
  hppaSeq_succ A α (fun _ ↦ γ₀) u x n

end HPPADef

section HPPAHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quantitative $O(1 / (n + 2))$ bounds on consecutive step norms and resolvent residuals for the
HPPA sequence of a maximally monotone operator `A` on a real Hilbert space with
$\alpha_n = 1 - \frac{2}{n + 2}$ and $\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem hppaSeq_bounds {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {u x p : H} (hp : p ∈ MonotoneOperator.zeroSet A)
    {M : ℝ} (hxM : ‖x - p‖ ≤ M) (huM : ‖u - p‖ ≤ M) :
    let α : ℕ → ℝ := fun n ↦ 1 - 2 / ((n : ℝ) + 2)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    let xSeq := hppaSeq A α γ u x
    (∀ n : ℕ, ‖xSeq (n + 1) - xSeq n‖ ≤ 6 * M / ((n : ℝ) + 2)) ∧
    (∀ n : ℕ,
      ‖xSeq n - MonotoneOperator.resolvent A (γ n) (xSeq n)‖ ≤ 10 * M / ((n : ℝ) + 2)) ∧
    (∀ m n : ℕ,
      ‖xSeq n - MonotoneOperator.resolvent A (γ m) (xSeq n)‖ ≤ 20 * M / ((n : ℝ) + 2)) := by
  intro α γ xSeq
  have hγ : ∀ n : ℕ, 0 < γ n := fun n ↦ by dsimp only [γ]; positivity
  have hT := fun n ↦ hA.lipschitzWith_one_resolvent (hγ n)
  have hC1 := hA.isConditionC1_resolvent hγ
  have hp' := fun n ↦ (hA.isFixedPt_resolvent_iff (hγ n)).2 hp
  have hxM' : dist x p ≤ M := by rwa [dist_eq_norm]
  have huM' : dist u p ≤ M := by rwa [dist_eq_norm]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun m n ↦ ?_⟩
  · simpa only [xSeq, hppaSeq_def, dist_eq_norm] using
      happaSeq_dist_succ_le_div (ofNormedSpace H) hT hC1 hp' hxM' huM' n
  · simpa only [xSeq, hppaSeq_def, dist_eq_norm] using
      happaSeq_dist_apply_le_div (ofNormedSpace H) hT hC1 hp' hxM' huM' n
  · simpa only [xSeq, hppaSeq_def, dist_eq_norm] using
      happaSeq_dist_apply_other_le_div (ofNormedSpace H) hT hC1 hp' hxM' huM' m n

/-- Explicit linear rates of asymptotic regularity, $(J_{\gamma_n A})$-asymptotic regularity, and
$J_{\gamma_m A}$-asymptotic regularity for the HPPA sequence of a maximally monotone operator `A`
on a real Hilbert space with $\alpha_n = 1 - \frac{2}{n + 2}$ and
$\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem hppaSeq_rates {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {u x p : H} (hp : p ∈ MonotoneOperator.zeroSet A)
    {M : ℕ} (hM : 1 ≤ M) (hxM : ‖x - p‖ ≤ (M : ℝ)) (huM : ‖u - p‖ ≤ (M : ℝ)) :
    let α : ℕ → ℝ := fun n ↦ 1 - 2 / ((n : ℝ) + 2)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    let xSeq := hppaSeq A α γ u x
    (IsConvergenceRate (fun n ↦ ‖xSeq n - xSeq (n + 1)‖) (fun k ↦ 6 * M * (k + 1) - 2) ∧
      IsAsymptoticallyRegular xSeq) ∧
    (IsConvergenceRate (fun n ↦ ‖xSeq n - MonotoneOperator.resolvent A (γ n) (xSeq n)‖)
        (fun k ↦ 10 * M * (k + 1) - 2) ∧
      IsFamilyAsymptoticallyRegular (fun n ↦ MonotoneOperator.resolvent A (γ n)) xSeq) ∧
    (∀ m : ℕ,
      IsConvergenceRate (fun n ↦ ‖xSeq n - MonotoneOperator.resolvent A (γ m) (xSeq n)‖)
          (fun k ↦ 20 * M * (k + 1) - 2) ∧
        IsMapAsymptoticallyRegular (MonotoneOperator.resolvent A (γ m)) xSeq) := by
  intro α γ xSeq
  have hγ : ∀ n : ℕ, 0 < γ n := fun n ↦ by dsimp only [γ]; positivity
  have hT := fun n ↦ hA.lipschitzWith_one_resolvent (hγ n)
  have hC1 := hA.isConditionC1_resolvent hγ
  have hp' := fun n ↦ (hA.isFixedPt_resolvent_iff (hγ n)).2 hp
  have hxM' : dist x p ≤ (M : ℝ) := by rwa [dist_eq_norm]
  have huM' : dist u p ≤ (M : ℝ) := by rwa [dist_eq_norm]
  simpa only [xSeq, hppaSeq_def, dist_eq_norm] using
    happaSeq_rates (ofNormedSpace H) hT hC1 hp' hM hxM' huM'

end HPPAHilbert

/-! ### 3. Jost Resolvent HAPPA for Proper Convex LSC Functionals on Complete CAT(0) Spaces -/

section JostHAPPADef

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- The Halpern-type proximal point algorithm with Jost resolvents for an extended-real functional
`f : X → EReal` on a $\mathrm{CAT}(0)$ metric space, defined as `happaSeq` with the canonical
$\mathrm{CAT}(0)$ $W$-hyperbolic structure and resolvent family
`fun n ↦ Metric.jostResolvent f (γ n)`. -/
noncomputable def jostHappaSeq (f : X → EReal) (α γ : ℕ → ℝ) (u x : X) : ℕ → X :=
  happaSeq (ofCATZeroSpace X) (fun n ↦ Metric.jostResolvent f (γ n)) α u x

/-- Definitional equality expressing `jostHappaSeq` as an instance of `happaSeq`. -/
theorem jostHappaSeq_def (f : X → EReal) (α γ : ℕ → ℝ) (u x : X) :
    jostHappaSeq f α γ u x =
      happaSeq (ofCATZeroSpace X) (fun n ↦ Metric.jostResolvent f (γ n)) α u x := by
  rfl

/-- Initial term of the Jost-resolvent HAPPA iteration. -/
@[simp, grind =]
theorem jostHappaSeq_zero (f : X → EReal) (α γ : ℕ → ℝ) (u x : X) :
    jostHappaSeq f α γ u x 0 = x := by
  rw [jostHappaSeq_def, happaSeq_zero]

/-- Successor step of the Jost-resolvent HAPPA iteration along the unique $\mathrm{CAT}(0)$
geodesic from `u` to `Metric.jostResolvent f (γ n) (x_n)`. -/
@[simp, grind =]
theorem jostHappaSeq_succ (f : X → EReal) (α γ : ℕ → ℝ) (u x : X) (n : ℕ) :
    jostHappaSeq f α γ u x (n + 1) =
      TauCeti.catZeroGeodesic u (Metric.jostResolvent f (γ n) (jostHappaSeq f α γ u x n))
        (α n) := by
  rw [jostHappaSeq_def, happaSeq_succ, ofCATZeroSpace_apply]

end JostHAPPADef

section JostHAPPAComplete

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- Quantitative $O(1 / (n + 2))$ bounds on consecutive step distances and Jost resolvent residuals
for a proper, $0$-geodesically convex, lower semicontinuous functional `f` on a complete
$\mathrm{CAT}(0)$ space with $\alpha_n = 1 - \frac{2}{n + 2}$ and
$\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem jostHappaSeq_bounds {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {u x p : X} (hp : IsMinOn f univ p)
    {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M) :
    let α : ℕ → ℝ := fun n ↦ 1 - 2 / ((n : ℝ) + 2)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    let xSeq := jostHappaSeq f α γ u x
    (∀ n : ℕ, dist (xSeq (n + 1)) (xSeq n) ≤ 6 * M / ((n : ℝ) + 2)) ∧
    (∀ n : ℕ, dist (xSeq n) (Metric.jostResolvent f (γ n) (xSeq n)) ≤ 10 * M / ((n : ℝ) + 2)) ∧
    (∀ m n : ℕ,
      dist (xSeq n) (Metric.jostResolvent f (γ m) (xSeq n)) ≤ 20 * M / ((n : ℝ) + 2)) := by
  intro α γ xSeq
  have hγ : ∀ n : ℕ, 0 < γ n := fun n ↦ by dsimp only [γ]; positivity
  have hT := fun n ↦ lipschitzWith_one_jostResolvent hf hconv hlsc (hγ n)
  have hC1 := isConditionC1_jostResolvent hf hconv hlsc hγ
  have hp' := fun n ↦ (isFixedPt_jostResolvent_iff_isMinOn hf hconv hlsc (hγ n) p).2 hp
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun m n ↦ ?_⟩
  · simpa only [xSeq, jostHappaSeq_def] using
      happaSeq_dist_succ_le_div (ofCATZeroSpace X) hT hC1 hp' hxM huM n
  · simpa only [xSeq, jostHappaSeq_def] using
      happaSeq_dist_apply_le_div (ofCATZeroSpace X) hT hC1 hp' hxM huM n
  · simpa only [xSeq, jostHappaSeq_def] using
      happaSeq_dist_apply_other_le_div (ofCATZeroSpace X) hT hC1 hp' hxM huM m n

/-- Explicit linear rates of asymptotic regularity, $(J_{\gamma_n f})$-asymptotic regularity, and
$J_{\gamma_m f}$-asymptotic regularity for the Jost-resolvent HAPPA sequence of a proper,
$0$-geodesically convex, lower semicontinuous functional `f` on a complete $\mathrm{CAT}(0)$ space
with $\alpha_n = 1 - \frac{2}{n + 2}$ and $\gamma_n = \frac{n + 2}{n + 1}$. -/
theorem jostHappaSeq_rates {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {u x p : X} (hp : IsMinOn f univ p)
    {M : ℕ} (hM : 1 ≤ M) (hxM : dist x p ≤ (M : ℝ)) (huM : dist u p ≤ (M : ℝ)) :
    let α : ℕ → ℝ := fun n ↦ 1 - 2 / ((n : ℝ) + 2)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    let xSeq := jostHappaSeq f α γ u x
    (IsConvergenceRate (fun n ↦ dist (xSeq n) (xSeq (n + 1))) (fun k ↦ 6 * M * (k + 1) - 2) ∧
      IsAsymptoticallyRegular xSeq) ∧
    (IsConvergenceRate (fun n ↦ dist (xSeq n) (Metric.jostResolvent f (γ n) (xSeq n)))
        (fun k ↦ 10 * M * (k + 1) - 2) ∧
      IsFamilyAsymptoticallyRegular (fun n ↦ Metric.jostResolvent f (γ n)) xSeq) ∧
    (∀ m : ℕ,
      IsConvergenceRate (fun n ↦ dist (xSeq n) (Metric.jostResolvent f (γ m) (xSeq n)))
          (fun k ↦ 20 * M * (k + 1) - 2) ∧
        IsMapAsymptoticallyRegular (Metric.jostResolvent f (γ m)) xSeq) := by
  intro α γ xSeq
  have hγ : ∀ n : ℕ, 0 < γ n := fun n ↦ by dsimp only [γ]; positivity
  have hT := fun n ↦ lipschitzWith_one_jostResolvent hf hconv hlsc (hγ n)
  have hC1 := isConditionC1_jostResolvent hf hconv hlsc hγ
  have hp' := fun n ↦ (isFixedPt_jostResolvent_iff_isMinOn hf hconv hlsc (hγ n) p).2 hp
  simpa only [xSeq, jostHappaSeq_def] using
    happaSeq_rates (ofCATZeroSpace X) hT hC1 hp' hM hxM huM

end JostHAPPAComplete

/-! ### 4. Joint Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Joint non-vacuity witness for HPPA on the nontrivial real Hilbert space
`EuclideanSpace ℝ (Fin 2)`: for `A = MonotoneOperator.ofFun id`, `p = 0`, nonzero unit vector `v`,
and `M = 1`, all hypotheses and conclusions of `hppaSeq_rates` hold simultaneously and the
iteration genuinely moves (`xSeq 2 ≠ xSeq 1`). -/
theorem exists_hppaSeq_rates_euclidean_two :
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      MonotoneOperator.ofFun id
    let α : ℕ → ℝ := fun n ↦ 1 - 2 / ((n : ℝ) + 2)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    ∃ v : EuclideanSpace ℝ (Fin 2),
      let xSeq := hppaSeq A α γ v v
      v ≠ 0 ∧
      MonotoneOperator.IsMaximalMonotone A ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet A ∧
      ‖v - 0‖ ≤ (1 : ℕ) ∧
      xSeq 2 ≠ xSeq 1 ∧
      (IsConvergenceRate (fun n ↦ ‖xSeq n - xSeq (n + 1)‖) (fun k ↦ 6 * 1 * (k + 1) - 2) ∧
        IsAsymptoticallyRegular xSeq) ∧
      (IsConvergenceRate (fun n ↦ ‖xSeq n - MonotoneOperator.resolvent A (γ n) (xSeq n)‖)
          (fun k ↦ 10 * 1 * (k + 1) - 2) ∧
        IsFamilyAsymptoticallyRegular (fun n ↦ MonotoneOperator.resolvent A (γ n)) xSeq) ∧
      (∀ m : ℕ,
        IsConvergenceRate (fun n ↦ ‖xSeq n - MonotoneOperator.resolvent A (γ m) (xSeq n)‖)
            (fun k ↦ 20 * 1 * (k + 1) - 2) ∧
          IsMapAsymptoticallyRegular (MonotoneOperator.resolvent A (γ m)) xSeq) := by
  intro A α γ
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet A := by simp [A]
  have hv_le : ‖v - 0‖ ≤ ((1 : ℕ) : ℝ) := by rw [sub_zero, hv_norm]; norm_num
  have hmove : hppaSeq A α γ v v 2 ≠ hppaSeq A α γ v v 1 := by
    have hx1 : hppaSeq A α γ v v 1 = v := by
      rw [hppaSeq_succ, show α 0 = 0 by norm_num [α]]; simp
    have hx2 : hppaSeq A α γ v v 2 = (4 / 5 : ℝ) • v := by
      rw [hppaSeq_succ, hx1, MonotoneOperator.resolvent_ofFun_id (by norm_num [γ]),
        show α 1 = 1 / 3 by norm_num [α], show (1 + γ 1)⁻¹ = (2 / 5 : ℝ) by norm_num [γ],
        smul_smul, ← add_smul]
      norm_num
    intro heq
    rw [hx1, hx2] at heq
    have hsub : ((4 / 5 : ℝ) - 1) • v = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hv_ne ((smul_eq_zero.1 hsub).resolve_left (by norm_num))
  have hrates := hppaSeq_rates hA h0 (M := 1) le_rfl hv_le hv_le
  exact ⟨v, hv_ne, hA, h0, hv_le, hmove, hrates.1, hrates.2.1, hrates.2.2⟩

/-- Joint non-vacuity witness for Jost-resolvent HAPPA on the complete $\mathrm{CAT}(0)$ space
`EuclideanSpace ℝ (Fin 2)`: for the quadratic energy `f y = ((‖y‖ ^ 2 / 2 : ℝ) : EReal)`,
global minimizer `p = 0`, nonzero unit vector `v`, and `M = 1`, all hypotheses and conclusions of
`jostHappaSeq_rates` hold simultaneously and the iteration genuinely moves
(`xSeq 2 ≠ xSeq 1`). -/
theorem exists_jostHappaSeq_rates_euclidean_two :
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    let α : ℕ → ℝ := fun n ↦ 1 - 2 / ((n : ℝ) + 2)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    ∃ v : EuclideanSpace ℝ (Fin 2),
      let xSeq := jostHappaSeq f α γ v v
      v ≠ 0 ∧
      TauCeti.IsProper f ∧
      TauCeti.GeodesicallyConvex 0 f ∧
      LowerSemicontinuous f ∧
      IsMinOn f univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      dist v 0 ≤ (1 : ℕ) ∧
      xSeq 2 ≠ xSeq 1 ∧
      (IsConvergenceRate (fun n ↦ dist (xSeq n) (xSeq (n + 1))) (fun k ↦ 6 * 1 * (k + 1) - 2) ∧
        IsAsymptoticallyRegular xSeq) ∧
      (IsConvergenceRate (fun n ↦ dist (xSeq n) (Metric.jostResolvent f (γ n) (xSeq n)))
          (fun k ↦ 10 * 1 * (k + 1) - 2) ∧
        IsFamilyAsymptoticallyRegular (fun n ↦ Metric.jostResolvent f (γ n)) xSeq) ∧
      (∀ m : ℕ,
        IsConvergenceRate (fun n ↦ dist (xSeq n) (Metric.jostResolvent f (γ m) (xSeq n)))
            (fun k ↦ 20 * 1 * (k + 1) - 2) ∧
          IsMapAsymptoticallyRegular (Metric.jostResolvent f (γ m)) xSeq) := by
  intro f α γ
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hf : TauCeti.IsProper f := TauCeti.isProper_half_norm_sq
  have hconv : TauCeti.GeodesicallyConvex 0 f := geodesicallyConvex_half_norm_sq
  have hlsc : LowerSemicontinuous f := TauCeti.lowerSemicontinuous_half_norm_sq
  have hmin : IsMinOn f univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [isMinOn_univ_iff]; intro y
    simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_le_coe_iff]; positivity
  have hv_le : dist v 0 ≤ ((1 : ℕ) : ℝ) := by rw [dist_zero_right, hv_norm]; norm_num
  have hmove : jostHappaSeq f α γ v v 2 ≠ jostHappaSeq f α γ v v 1 := by
    have hx1 : jostHappaSeq f α γ v v 1 = v := by
      rw [jostHappaSeq_def, happaSeq_succ, show α 0 = 0 by norm_num [α], apply_zero]
    have hstep : jostHappaSeq f α γ v v 2 =
        (ofCATZeroSpace (EuclideanSpace ℝ (Fin 2))) v
          (Metric.jostResolvent f (γ 1) v) (α 1) := by
      rw [jostHappaSeq_def, happaSeq_succ, ← jostHappaSeq_def, hx1]
    have hdist : dist v (jostHappaSeq f α γ v v 2) = 1 / 5 := by
      rw [hstep, (ofCATZeroSpace (EuclideanSpace ℝ (Fin 2))).dist_source_apply _ _
          (show α 1 ∈ Icc (0 : ℝ) 1 from alpha_mem_Icc 1),
        jostResolvent_half_norm_sq (by norm_num [γ]),
        show α 1 = 1 / 3 by norm_num [α], show (1 + γ 1)⁻¹ = (2 / 5 : ℝ) by norm_num [γ],
        dist_eq_norm,
        show v - (2 / 5 : ℝ) • v = (3 / 5 : ℝ) • v by
          rw [show (3 / 5 : ℝ) = 1 - 2 / 5 by norm_num, sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by norm_num), hv_norm]
      norm_num
    intro heq; rw [heq, hx1, dist_self] at hdist; norm_num at hdist
  have hrates := jostHappaSeq_rates hf hconv hlsc hmin (M := 1) le_rfl hv_le hv_le
  exact ⟨v, hv_ne, hf, hconv, hlsc, hmin, hv_le, hmove, hrates.1, hrates.2.1, hrates.2.2⟩

/-- Negative sharpness witness showing the common-fixed-point hypothesis is essential for
`happaSeq_rates`: on `ℝ`, the constant translation family `T n y = y + 1` is $1$-Lipschitz and
satisfies condition `(C1)` for `γ n = (n + 2) / (n + 1)`, yet has no fixed points, and its HAPPA
sequence has constant residual `1`, so it is neither `(T n)`-asymptotically regular nor admits any
convergence rate towards `0`. -/
theorem exists_happaSeq_not_asymptoticallyRegular_without_fixedPt :
    let T : ℕ → ℝ → ℝ := fun _ y ↦ y + 1
    let α : ℕ → ℝ := fun n ↦ 1 - 2 / ((n : ℝ) + 2)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    let xSeq := happaSeq (ofNormedSpace ℝ) T α 0 0
    (∀ n, LipschitzWith 1 (T n)) ∧
    IsConditionC1 T γ ∧
    (∀ n p, ¬ Function.IsFixedPt (T n) p) ∧
    (∀ n, dist (xSeq n) (T n (xSeq n)) = 1) ∧
    ¬ IsFamilyAsymptoticallyRegular T xSeq ∧
    (∀ φ : ℕ → ℕ, ¬ IsConvergenceRate (fun n ↦ dist (xSeq n) (T n (xSeq n))) φ) := by
  intro T α γ xSeq
  have hT : ∀ n, LipschitzWith 1 (T n) := fun _ ↦
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [T, Real.dist_eq]
  have hC1 : IsConditionC1 T γ := by
    refine ⟨fun n ↦ by dsimp only [γ]; positivity, fun n m y ↦ ?_⟩
    have hγn : 0 < γ n := by dsimp only [γ]; positivity
    simp only [T, dist_self]
    exact mul_nonneg (div_nonneg (abs_nonneg _) hγn.le) dist_nonneg
  have hnofix : ∀ n p, ¬ Function.IsFixedPt (T n) p := fun _ p hp ↦ by
    dsimp only [Function.IsFixedPt, T] at hp; linarith
  have hres : ∀ n, dist (xSeq n) (T n (xSeq n)) = 1 := fun n ↦ by simp [T]
  have hconst : (fun n ↦ dist (xSeq n) (T n (xSeq n))) = fun _ ↦ (1 : ℝ) := funext hres
  have hnorate : ∀ φ : ℕ → ℕ, ¬ IsConvergenceRate (fun n ↦ dist (xSeq n) (T n (xSeq n))) φ := by
    intro φ hφ; rw [hconst] at hφ; exact not_isConvergenceRate_const_one φ hφ
  have hnotreg : ¬ IsFamilyAsymptoticallyRegular T xSeq := by
    rw [isFamilyAsymptoticallyRegular_iff, hconst]
    intro htend
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at h10
  exact ⟨hT, hC1, hnofix, hres, hnotreg, hnorate⟩

end Witnesses

end Papers.arxiv_2303_05406
