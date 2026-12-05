module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Junjie Shi, "An
   exponentially shrinking problem", arXiv:2302.10379, https://arxiv.org/abs/2302.10379v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2302_10379.Defs

import Papers.arxiv_2302_10379.AdditiveShrinking
import Papers.arxiv_2302_10379.CantorFrostman
import Papers.arxiv_2302_10379.MultiplicativeCover

/-!
# Hausdorff Dimension Bounds for Multiplicative Exponentially Shrinking Diophantine Sets

This module combines the one-dimensional simultaneous shrinking Hausdorff dimension formulas from
`AdditiveShrinking` with the coordinate-cylinder lower bounds and dyadic hyperbolic covering upper
bound from `MultiplicativeCover` to establish the two-sided Hausdorff dimension bounds for the
multiplicative inhomogeneous exponentially shrinking Diophantine set
$\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ in Section 3 of *An exponentially shrinking problem* by
Mumtaz Hussain and Junjie Shi (`arXiv:2302.10379v1`):

1. **Consecutive logarithmic growth index-shift identity**: shifting the ratio index by one step
   identifies $\liminf_{j \to \infty} \frac{\log q_j}{\log q_{j-1}}$ with
   `Papers.arxiv_2302_10379.logGrowthLiminf`.
2. **Unconditional homogeneous multiplicative Hausdorff dimension bounds**: for every dimension
   $d \ge 1$, exponent $\tau > 0$, and positive denominator sequence $(q_j)_{j \ge 1}$ with
   $\tau + 1 < \mathrm{logGrowthLiminf}(q)$,
   $$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q)}{\tau + 1}
     \le \dim_H\bigl(\mathcal{M}_d^{\mathbf{0}}(\tau)\bigr)
     \le d - 1 + \frac{1}{\tau + 1},$$
   specializing to `Papers.arxiv_2302_10379.cumLogRatioLiminf` whenever
   `Papers.arxiv_2302_10379.cumLogRatio` converges.
3. **Inhomogeneous multiplicative Hausdorff dimension bounds under rapid step growth**: when
   $\theta_i \in [0, 1)$, $q_1 \ge 4$, $q_1^\tau > 2$, and $4 q_j^{\tau + 1} \le q_{j+1}$ for all
   $j \ge 1$,
   $$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q)}{\tau + 1}
     \le \dim_H\bigl(\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)\bigr)
     \le d - 1 + \frac{1}{\tau + 1},$$
   again specializing to `Papers.arxiv_2302_10379.cumLogRatioLiminf` whenever
   `Papers.arxiv_2302_10379.cumLogRatio` converges.
4. **Intended-domain benchmark witness**: for $d = 2$, $\boldsymbol{\theta} = (1 / 3, 1 / 5)$,
   $\tau = 1$, and $q_j = 16^{3^{j-1}}$, all hypotheses hold simultaneously with
   $\mathrm{logGrowthLiminf}(q) = 3$ and $\lim_{j \to \infty} \mathrm{cumLogRatio}(q, j) = 1 / 2$,
   yielding $\dim_H(\Lambda_2^{\boldsymbol{\theta}}(1)) = 1 / 2$ and
   $5 / 4 \le \dim_H(\mathcal{M}_2^{\boldsymbol{\theta}}(1)) \le 3 / 2$.

## Main declarations

- `Papers.arxiv_2302_10379.liminf_log_div_pred_eq_logGrowthLiminf`: index-shift identity
  $\liminf_{j \to \infty} \frac{\log q_j}{\log q_{j-1}} = \mathrm{logGrowthLiminf}(q)$.
- `Papers.arxiv_2302_10379.le_dimH_multShrinkingSet_zero`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_zero_bounds`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_zero_bounds_liminf_of_tendsto`: unconditional
  lower and two-sided Hausdorff dimension bounds for the homogeneous multiplicative shrinking set
  $\mathcal{M}_d^{\mathbf{0}}(\tau)$.
- `Papers.arxiv_2302_10379.le_dimH_multShrinkingSet_of_growth`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_bounds_of_growth`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_bounds_liminf_of_growth_of_tendsto`: lower and
  two-sided Hausdorff dimension bounds for $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ under rapid
  step growth.
- `Papers.arxiv_2302_10379.cubicTowerSeq`, `Papers.arxiv_2302_10379.inhomShiftPair`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_cubicTowerSeq`,
  `Papers.arxiv_2302_10379.tendsto_cumLogRatio_cubicTowerSeq`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf_cubicTowerSeq`,
  `Papers.arxiv_2302_10379.cumLogRatioLimsup_cubicTowerSeq`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_cubicTowerSeq_inhomShiftPair`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_cubicTowerSeq_inhomShiftPair_bounds`: concrete
  two-dimensional inhomogeneous doubly-exponential benchmark witness and evaluated dimension
  formulas/bounds.

## Source correspondence

- `main.tex` (Section 3, line 786):
  `Papers.arxiv_2302_10379.liminf_log_div_pred_eq_logGrowthLiminf`.
- `main.tex` (, lines 785--800):
  `Papers.arxiv_2302_10379.le_dimH_multShrinkingSet_zero`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_zero_bounds`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_zero_bounds_liminf_of_tendsto`,
  `Papers.arxiv_2302_10379.le_dimH_multShrinkingSet_of_growth`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_bounds_of_growth`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_bounds_liminf_of_growth_of_tendsto`.

## Formalization Notes

Three points apply to  (`main.tex`, lines 785--800):

1. **Notation typo in **: line 799 writes $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$
   in place of $\dim_H \mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ between the real dimension bounds.
2. **Cumulative growth exponent (`\limsup` vs `\liminf`)**: the lower bound reduces to
   $d - 1 + \dim_H \Lambda_1^{\theta_1}(\tau)$, where the unconditional one-dimensional Hausdorff
   dimension formula uses `Papers.arxiv_2302_10379.cumLogRatioLimsup` and specializes to
   `Papers.arxiv_2302_10379.cumLogRatioLiminf` when `Papers.arxiv_2302_10379.cumLogRatio`
   converges.
3. **Inhomogeneous early-stage emptiness**: for general $\boldsymbol{\theta} \ne \mathbf{0}$ (even
   in dimension $d \ge 2$), unseparated initial denominators can make
   $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ empty (`dimH = 0 < d - 1`). In the homogeneous case
   $\boldsymbol{\theta} = \mathbf{0}$, no extra growth hypothesis is needed; in the inhomogeneous
   case, rapid step growth ($q_1 \ge 4$, $q_1^\tau > 2$, $\theta_i \in [0, 1)$, and
   $4 q_j^{\tau + 1} \le q_{j+1}$ for $j \ge 1$) guarantees nonemptiness and the full lower bound.
-/

@[expose] public section

namespace Papers.arxiv_2302_10379

/-! ### Consecutive logarithmic growth index-shift identity -/

/-- Shifting the index by one step identifies
$\liminf_{j \to \infty} \frac{\log q_j}{\log q_{j-1}}$ with
`Papers.arxiv_2302_10379.logGrowthLiminf`. -/
theorem liminf_log_div_pred_eq_logGrowthLiminf (q : ℕ → ℕ) :
    Filter.liminf (fun j : ℕ ↦ ((Real.log (q j) / Real.log (q (j - 1)) : ℝ) : EReal))
      Filter.atTop = logGrowthLiminf q := by
  rw [logGrowthLiminf_def]
  exact (Filter.liminf_nat_add
    (fun j : ℕ ↦ ((Real.log (q j) / Real.log (q (j - 1)) : ℝ) : EReal)) 1).symm

/-! ### Cylinder reduction from one-dimensional simultaneous shrinking -/

section CylinderHelpers

private lemma isometry_toLp_fin_one :
    Isometry (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]

private lemma image_toLp_fin_one_eq_expShrinkingSet (q : ℕ → ℕ) (ϑ τ : ℝ) :
    (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) ''
      {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ j : ℕ, 1 ≤ j → Real.distInt ((q j : ℝ) * y - ϑ) < (q j : ℝ) ^ (-τ)} =
      expShrinkingSet 1 q (WithLp.toLp 2 (fun _ : Fin 1 ↦ ϑ)) τ := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy_Ico, hy_dist⟩, rfl⟩
    rw [mem_expShrinkingSet, mem_unitHalfOpenCube]
    exact ⟨fun _ ↦ hy_Ico, fun j hj _ ↦ hy_dist j hj⟩
  · intro hx
    rw [mem_expShrinkingSet, mem_unitHalfOpenCube] at hx
    refine ⟨x 0, ⟨hx.1 0, fun j hj ↦ hx.2 j hj 0⟩, ?_⟩
    ext i
    fin_cases i
    rfl

private lemma le_dimH_multShrinkingSet_of_expShrinkingSet_one
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin d)} {τ t : ℝ}
    (hne : (expShrinkingSet 1 q (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ ⟨0, hd⟩)) τ).Nonempty)
    (ht : 0 ≤ t)
    (hdim : ENNReal.ofReal t ≤
      dimH (expShrinkingSet 1 q (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ ⟨0, hd⟩)) τ)) :
    ENNReal.ofReal ((d : ℝ) - 1 + t) ≤ dimH (multShrinkingSet d q θ τ) := by
  let ϑ : ℝ := θ ⟨0, hd⟩
  let C₀ : Set ℝ :=
    {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j : ℕ, 1 ≤ j → Real.distInt ((q j : ℝ) * y - ϑ) < (q j : ℝ) ^ (-τ)}
  have himg :
      (fun u : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ u) : EuclideanSpace ℝ (Fin 1))) '' C₀ =
        expShrinkingSet 1 q (WithLp.toLp 2 (fun _ : Fin 1 ↦ ϑ)) τ :=
    image_toLp_fin_one_eq_expShrinkingSet q ϑ τ
  have hC₀_ne : C₀.Nonempty := by
    rw [← himg] at hne
    exact hne.of_image
  have hdim_C₀ : ENNReal.ofReal t ≤ dimH C₀ := by
    rwa [← himg, isometry_toLp_fin_one.dimH_image] at hdim
  refine ofReal_add_le_dimH_pi_Ioo_of_subset hd hC₀_ne ht hdim_C₀
    (a := fun _ ↦ 0) (b := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) ?_
  refine Set.Subset.trans (fun x ⟨hx0, hxi⟩ ↦ ?_) (cylinder_multShrinkingSet_one_subset hd q θ τ)
  refine ⟨?_, fun i hi ↦ Set.Ioo_subset_Ico_self (hxi i hi)⟩
  rw [multShrinkingSet_one_eq_expShrinkingSet, ← himg]
  exact ⟨x ⟨0, hd⟩, hx0, rfl⟩

end CylinderHelpers

/-! ### Unconditional homogeneous Hausdorff dimension bounds -/

/-- For every dimension $d \ge 1$, exponent $\tau > 0$, and positive integer sequence
$(q_j)_{j \ge 1}$ with $\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the homogeneous multiplicative
shrinking set $\mathcal{M}_d^{\mathbf{0}}(\tau)$ satisfies
$$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q)}{\tau + 1}
  \le \dim_H\bigl(\mathcal{M}_d^{\mathbf{0}}(\tau)\bigr).$$ -/
theorem le_dimH_multShrinkingSet_zero
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    ENNReal.ofReal ((d : ℝ) - 1 + (1 - τ * cumLogRatioLimsup q) / (τ + 1)) ≤
      dimH (multShrinkingSet d q 0 τ) := by
  have hzero1 :
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) :
        EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext i
    simp
  have ht : 0 ≤ (1 - τ * cumLogRatioLimsup q) / (τ + 1) :=
    div_nonneg (pos_one_sub_mul_cumLogRatioLimsup hτ hq hh).le (by linarith)
  refine le_dimH_multShrinkingSet_of_expShrinkingSet_one hd ?_ ht ?_
  · rw [hzero1]
    exact expShrinkingSet_zero_nonempty hq
  · rw [hzero1, dimH_expShrinkingSet_zero 1 hτ hq hh, Nat.cast_one, one_mul]

/-- Two-sided Hausdorff dimension bounds for the homogeneous multiplicative shrinking set
$\mathcal{M}_d^{\mathbf{0}}(\tau)$ under $d \ge 1$, $\tau > 0$, $q_j \ge 1$ ($j \ge 1$), and
$\tau + 1 < \mathrm{logGrowthLiminf}(q)$:
$$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q)}{\tau + 1}
  \le \dim_H\bigl(\mathcal{M}_d^{\mathbf{0}}(\tau)\bigr)
  \le d - 1 + \frac{1}{\tau + 1}.$$ -/
theorem dimH_multShrinkingSet_zero_bounds
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    ENNReal.ofReal ((d : ℝ) - 1 + (1 - τ * cumLogRatioLimsup q) / (τ + 1)) ≤
        dimH (multShrinkingSet d q 0 τ) ∧
      dimH (multShrinkingSet d q 0 τ) ≤ ENNReal.ofReal ((d : ℝ) - 1 + 1 / (τ + 1)) :=
  ⟨le_dimH_multShrinkingSet_zero hd hτ hq hh, dimH_multShrinkingSet_le hd hτ hq hh⟩

/-- Convergent-ratio companion to `Papers.arxiv_2302_10379.dimH_multShrinkingSet_zero_bounds`:
when `Papers.arxiv_2302_10379.cumLogRatio` converges to $a \in \mathbb{R}$, under $d \ge 1$,
$\tau > 0$, $q_j \ge 1$ ($j \ge 1$), and $\tau + 1 < \mathrm{logGrowthLiminf}(q)$,
$$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLiminf}(q)}{\tau + 1}
  \le \dim_H\bigl(\mathcal{M}_d^{\mathbf{0}}(\tau)\bigr)
  \le d - 1 + \frac{1}{\tau + 1}.$$ -/
theorem dimH_multShrinkingSet_zero_bounds_liminf_of_tendsto
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} {τ a : ℝ}
    (hτ : 0 < τ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (ha : Filter.Tendsto (cumLogRatio q) Filter.atTop (nhds a)) :
    ENNReal.ofReal ((d : ℝ) - 1 + (1 - τ * cumLogRatioLiminf q) / (τ + 1)) ≤
        dimH (multShrinkingSet d q 0 τ) ∧
      dimH (multShrinkingSet d q 0 τ) ≤ ENNReal.ofReal ((d : ℝ) - 1 + 1 / (τ + 1)) := by
  obtain ⟨hliminf, hlimsup⟩ := cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto ha
  rw [hliminf, ← hlimsup]
  exact dimH_multShrinkingSet_zero_bounds hd hτ hq hh

/-! ### Inhomogeneous Hausdorff dimension bounds under rapid step growth -/

/-- For every dimension $d \ge 1$, shift vector $\boldsymbol{\theta} \in [0, 1)^d$, exponent
$\tau > 0$, and denominator sequence $(q_j)_{j \ge 1}$ satisfying $q_1 \ge 4$, $q_1^\tau > 2$,
$4 q_j^{\tau + 1} \le q_{j+1}$ for all $j \ge 1$, and $\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the
inhomogeneous multiplicative shrinking set $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ satisfies
$$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q)}{\tau + 1}
  \le \dim_H\bigl(\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)\bigr).$$ -/
theorem le_dimH_multShrinkingSet_of_growth
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} (θ : EuclideanSpace ℝ (Fin d)) {τ : ℝ}
    (hq1 : 4 ≤ q 1) (hq1τ : 2 < (q 1 : ℝ) ^ τ)
    (hθ : ∀ i : Fin d, θ i ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    ENNReal.ofReal ((d : ℝ) - 1 + (1 - τ * cumLogRatioLimsup q) / (τ + 1)) ≤
      dimH (multShrinkingSet d q θ τ) := by
  have hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j := one_le_of_growth_step hτ hq1τ hstep
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ θ ⟨0, hd⟩)
  have hθ₀ : ∀ i : Fin 1, θ₀ i ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ hθ ⟨0, hd⟩
  have ht : 0 ≤ (1 - τ * cumLogRatioLimsup q) / (τ + 1) :=
    div_nonneg (pos_one_sub_mul_cumLogRatioLimsup hτ hq hh).le (by linarith)
  refine le_dimH_multShrinkingSet_of_expShrinkingSet_one hd
    (expShrinkingSet_nonempty_of_growth hq1 hq1τ hθ₀ hτ hstep) ht ?_
  rw [dimH_expShrinkingSet_of_growth 1 θ₀ hq1 hq1τ hθ₀ hτ hstep hh, Nat.cast_one, one_mul]

/-- Two-sided Hausdorff dimension bounds for the inhomogeneous multiplicative shrinking set
$\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ under $d \ge 1$, $\theta_i \in [0, 1)$, $\tau > 0$,
$q_1 \ge 4$, $q_1^\tau > 2$, $4 q_j^{\tau + 1} \le q_{j+1}$ ($j \ge 1$), and
$\tau + 1 < \mathrm{logGrowthLiminf}(q)$:
$$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q)}{\tau + 1}
  \le \dim_H\bigl(\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)\bigr)
  \le d - 1 + \frac{1}{\tau + 1}.$$ -/
theorem dimH_multShrinkingSet_bounds_of_growth
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} (θ : EuclideanSpace ℝ (Fin d)) {τ : ℝ}
    (hq1 : 4 ≤ q 1) (hq1τ : 2 < (q 1 : ℝ) ^ τ)
    (hθ : ∀ i : Fin d, θ i ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    ENNReal.ofReal ((d : ℝ) - 1 + (1 - τ * cumLogRatioLimsup q) / (τ + 1)) ≤
        dimH (multShrinkingSet d q θ τ) ∧
      dimH (multShrinkingSet d q θ τ) ≤ ENNReal.ofReal ((d : ℝ) - 1 + 1 / (τ + 1)) :=
  ⟨le_dimH_multShrinkingSet_of_growth hd θ hq1 hq1τ hθ hτ hstep hh,
    dimH_multShrinkingSet_le hd hτ (one_le_of_growth_step hτ hq1τ hstep) hh⟩

/-- Convergent-ratio companion to
`Papers.arxiv_2302_10379.dimH_multShrinkingSet_bounds_of_growth`: when
`Papers.arxiv_2302_10379.cumLogRatio` converges to $a \in \mathbb{R}$, under $d \ge 1$,
$\theta_i \in [0, 1)$, $\tau > 0$, $q_1 \ge 4$, $q_1^\tau > 2$, $4 q_j^{\tau + 1} \le q_{j+1}$
($j \ge 1$), and $\tau + 1 < \mathrm{logGrowthLiminf}(q)$,
$$d - 1 + \frac{1 - \tau \cdot \mathrm{cumLogRatioLiminf}(q)}{\tau + 1}
  \le \dim_H\bigl(\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)\bigr)
  \le d - 1 + \frac{1}{\tau + 1}.$$ -/
theorem dimH_multShrinkingSet_bounds_liminf_of_growth_of_tendsto
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} (θ : EuclideanSpace ℝ (Fin d)) {τ a : ℝ}
    (hq1 : 4 ≤ q 1) (hq1τ : 2 < (q 1 : ℝ) ^ τ)
    (hθ : ∀ i : Fin d, θ i ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (ha : Filter.Tendsto (cumLogRatio q) Filter.atTop (nhds a)) :
    ENNReal.ofReal ((d : ℝ) - 1 + (1 - τ * cumLogRatioLiminf q) / (τ + 1)) ≤
        dimH (multShrinkingSet d q θ τ) ∧
      dimH (multShrinkingSet d q θ τ) ≤ ENNReal.ofReal ((d : ℝ) - 1 + 1 / (τ + 1)) := by
  obtain ⟨hliminf, hlimsup⟩ := cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto ha
  rw [hliminf, ← hlimsup]
  exact dimH_multShrinkingSet_bounds_of_growth hd θ hq1 hq1τ hθ hτ hstep hh

/-! ### Intended-domain benchmark witness ($d = 2$, $\boldsymbol{\theta} = (1 / 3, 1 / 5)$,
$\tau = 1$, $q_j = 16^{3^{j-1}}$) -/

/-- Doubly-exponential denominator sequence $q_j = 16^{3^{j-1}}$ with consecutive logarithmic
growth $h = 3$ and cumulative logarithmic ratio limit $\alpha = 1 / 2$. -/
def cubicTowerSeq (j : ℕ) : ℕ :=
  16 ^ (3 ^ (j - 1))

/-- Definitional equality for `Papers.arxiv_2302_10379.cubicTowerSeq`. -/
theorem cubicTowerSeq_def :
    cubicTowerSeq = fun j : ℕ ↦ 16 ^ (3 ^ (j - 1)) := rfl

@[simp, grind =]
theorem cubicTowerSeq_apply (j : ℕ) :
    cubicTowerSeq j = 16 ^ (3 ^ (j - 1)) := rfl

/-- Two-dimensional inhomogeneous shift pair $\boldsymbol{\theta} = (1 / 3, 1 / 5) \in [0, 1)^2$. -/
noncomputable def inhomShiftPair : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i.1 = 0 then (1 / 3 : ℝ) else (1 / 5 : ℝ)

/-- Definitional equality for `Papers.arxiv_2302_10379.inhomShiftPair`. -/
theorem inhomShiftPair_def :
    inhomShiftPair =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i.1 = 0 then (1 / 3 : ℝ) else (1 / 5 : ℝ) := rfl

/-- Coordinate formula for `Papers.arxiv_2302_10379.inhomShiftPair`. -/
theorem inhomShiftPair_apply (i : Fin 2) :
    inhomShiftPair i = if i.1 = 0 then (1 / 3 : ℝ) else (1 / 5 : ℝ) := rfl

@[simp, grind =]
theorem inhomShiftPair_zero : inhomShiftPair 0 = 1 / 3 := rfl

@[simp, grind =]
theorem inhomShiftPair_one : inhomShiftPair 1 = 1 / 5 := rfl

section BenchmarkHelpers

private lemma log_cubicTowerSeq (j : ℕ) :
    Real.log (cubicTowerSeq j) = (3 : ℝ) ^ (j - 1) * Real.log 16 := by
  rw [cubicTowerSeq_apply, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

private lemma sum_range_three_pow (m : ℕ) :
    (∑ k ∈ Finset.range m, (3 : ℝ) ^ k) = ((3 : ℝ) ^ m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma cumLogRatio_cubicTowerSeq (j : ℕ) :
    cumLogRatio cubicTowerSeq j = 1 / 2 - (1 / 2) / (3 : ℝ) ^ (j - 1) := by
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hpow_pos : 0 < (3 : ℝ) ^ (j - 1) := by positivity
  rw [cumLogRatio_def, Finset.sum_Ico_eq_sum_range, log_cubicTowerSeq]
  have hsum :
      (∑ k ∈ Finset.range (j - 1), Real.log (cubicTowerSeq (1 + k))) =
        (((3 : ℝ) ^ (j - 1) - 1) / 2) * Real.log 16 := by
    have hcongr :
        (∑ k ∈ Finset.range (j - 1), Real.log (cubicTowerSeq (1 + k))) =
          ∑ k ∈ Finset.range (j - 1), (3 : ℝ) ^ k * Real.log 16 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [log_cubicTowerSeq, Nat.add_sub_cancel_left]
    rw [hcongr, ← Finset.sum_mul, sum_range_three_pow]
  rw [hsum]
  field_simp [hpow_pos.ne', hlog16_pos.ne']

private lemma inhomShiftPair_mem_Ico (i : Fin 2) :
    inhomShiftPair i ∈ Set.Ico (0 : ℝ) 1 := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, inhomShiftPair_zero, inhomShiftPair_one, Set.mem_Ico] <;>
    norm_num

private lemma step_growth_cubicTowerSeq {j : ℕ} (hj : 1 ≤ j) :
    4 * (cubicTowerSeq j : ℝ) ^ ((1 : ℝ) + 1) ≤ (cubicTowerSeq (j + 1) : ℝ) := by
  let k : ℕ := j - 1
  have hkj : j - 1 = k := rfl
  have hj1 : j + 1 - 1 = k + 1 := by omega
  have h16_ge : 4 ≤ 16 ^ (3 ^ k) :=
    le_trans (by norm_num : 4 ≤ 16 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow k 3 (by norm_num)))
  have hnat : 4 * (16 ^ (3 ^ k)) ^ 2 ≤ 16 ^ (3 ^ (k + 1)) := by
    calc 4 * (16 ^ (3 ^ k)) ^ 2
        ≤ 16 ^ (3 ^ k) * (16 ^ (3 ^ k)) ^ 2 := Nat.mul_le_mul_right _ h16_ge
      _ = (16 ^ (3 ^ k)) ^ 3 := by ring
      _ = 16 ^ (3 ^ k * 3) := (Nat.pow_mul 16 (3 ^ k) 3).symm
      _ = 16 ^ (3 ^ (k + 1)) := by rw [Nat.pow_succ]
  rw [cubicTowerSeq_apply, cubicTowerSeq_apply, hkj, hj1,
    show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast hnat

end BenchmarkHelpers

/-- The consecutive logarithmic growth exponent of $q_j = 16^{3^{j-1}}$ equals $3$. -/
theorem logGrowthLiminf_cubicTowerSeq :
    logGrowthLiminf cubicTowerSeq = 3 := by
  rw [logGrowthLiminf_def]
  have hev :
      (fun j : ℕ ↦
        ((Real.log (cubicTowerSeq (j + 1)) / Real.log (cubicTowerSeq j) : ℝ) : EReal))
        =ᶠ[Filter.atTop] fun _ : ℕ ↦ (3 : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have hpow_pos : 0 < (3 : ℝ) ^ (j - 1) := by positivity
    have hj_pow : (3 : ℝ) ^ j = 3 * (3 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    rw [log_cubicTowerSeq, log_cubicTowerSeq, Nat.add_sub_cancel, hj_pow, mul_assoc,
      mul_div_cancel_right₀ 3 (mul_pos hpow_pos hlog16_pos).ne']
    rfl
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- The cumulative logarithmic denominator ratios of $q_j = 16^{3^{j-1}}$ converge to $1 / 2$. -/
theorem tendsto_cumLogRatio_cubicTowerSeq :
    Filter.Tendsto (cumLogRatio cubicTowerSeq) Filter.atTop (nhds (1 / 2)) := by
  have hpow : Filter.Tendsto (fun j : ℕ ↦ (3 : ℝ) ^ (j - 1)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp
      (Filter.tendsto_sub_atTop_nat 1)
  have hdiv : Filter.Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) / (3 : ℝ) ^ (j - 1))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  rw [funext cumLogRatio_cubicTowerSeq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiv

/-- Lower cumulative logarithmic ratio $\mathrm{cumLogRatioLiminf}$ for $q_j = 16^{3^{j-1}}$. -/
theorem cumLogRatioLiminf_cubicTowerSeq :
    cumLogRatioLiminf cubicTowerSeq = 1 / 2 :=
  (cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto tendsto_cumLogRatio_cubicTowerSeq).1

/-- Upper cumulative logarithmic ratio $\mathrm{cumLogRatioLimsup}$ for $q_j = 16^{3^{j-1}}$. -/
theorem cumLogRatioLimsup_cubicTowerSeq :
    cumLogRatioLimsup cubicTowerSeq = 1 / 2 :=
  (cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto tendsto_cumLogRatio_cubicTowerSeq).2

/-- Concrete two-dimensional inhomogeneous simultaneous shrinking Hausdorff dimension for
$q_j = 16^{3^{j-1}}$, $\boldsymbol{\theta} = (1 / 3, 1 / 5)$, and $\tau = 1$:
$\dim_H(\Lambda_2^{\boldsymbol{\theta}}(1)) = 1 / 2$. -/
theorem dimH_expShrinkingSet_cubicTowerSeq_inhomShiftPair :
    dimH (expShrinkingSet 2 cubicTowerSeq inhomShiftPair 1) = ENNReal.ofReal (1 / 2) := by
  have hq1 : 4 ≤ cubicTowerSeq 1 := by simp
  have hq1τ : 2 < (cubicTowerSeq 1 : ℝ) ^ (1 : ℝ) := by norm_num [cubicTowerSeq_apply]
  have hh : (((1 : ℝ) + 1 : ℝ) : EReal) < logGrowthLiminf cubicTowerSeq := by
    rw [logGrowthLiminf_cubicTowerSeq]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  rw [dimH_expShrinkingSet_eq_liminf_of_growth_of_tendsto 2 inhomShiftPair hq1 hq1τ
    inhomShiftPair_mem_Ico one_pos (fun _ hj ↦ step_growth_cubicTowerSeq hj) hh
    tendsto_cumLogRatio_cubicTowerSeq, cumLogRatioLiminf_cubicTowerSeq]
  norm_num

/-- Concrete two-dimensional inhomogeneous multiplicative shrinking Hausdorff dimension bounds for
$q_j = 16^{3^{j-1}}$, $\boldsymbol{\theta} = (1 / 3, 1 / 5)$, and $\tau = 1$:
$5 / 4 \le \dim_H(\mathcal{M}_2^{\boldsymbol{\theta}}(1)) \le 3 / 2$. -/
theorem dimH_multShrinkingSet_cubicTowerSeq_inhomShiftPair_bounds :
    ENNReal.ofReal (5 / 4) ≤ dimH (multShrinkingSet 2 cubicTowerSeq inhomShiftPair 1) ∧
      dimH (multShrinkingSet 2 cubicTowerSeq inhomShiftPair 1) ≤ ENNReal.ofReal (3 / 2) := by
  have hq1 : 4 ≤ cubicTowerSeq 1 := by simp
  have hq1τ : 2 < (cubicTowerSeq 1 : ℝ) ^ (1 : ℝ) := by norm_num [cubicTowerSeq_apply]
  have hh : (((1 : ℝ) + 1 : ℝ) : EReal) < logGrowthLiminf cubicTowerSeq := by
    rw [logGrowthLiminf_cubicTowerSeq]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hb := dimH_multShrinkingSet_bounds_liminf_of_growth_of_tendsto (by omega : 1 ≤ 2)
    inhomShiftPair hq1 hq1τ inhomShiftPair_mem_Ico one_pos
    (fun _ hj ↦ step_growth_cubicTowerSeq hj) hh tendsto_cumLogRatio_cubicTowerSeq
  rw [cumLogRatioLiminf_cubicTowerSeq] at hb
  norm_num at hb
  exact hb

end Papers.arxiv_2302_10379
