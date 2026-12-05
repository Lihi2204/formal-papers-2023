module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade E. Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15788.Acquisition
public import Papers.arxiv_2310_15788.GaussianBand
public import Papers.arxiv_2310_15788.PosteriorAnalysis

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# High-Probability Posterior Concentration and Pareto Frontier Approximation

This module formalizes the high-probability $\ell^\infty$ posterior concentration bounds,
end-to-end GP posterior regression convergence, and Pareto frontier stability results from Section 3
and Appendix A of Renganathan and Carlson, *qPOTS: Efficient Batch Multiobjective Bayesian
Optimization via Pareto Optimal Thompson Sampling* (`preprint.tex`,
`arXiv:2310.15788`):

- **Repaired Theorem 3.4 (High-probability $\ell^\infty$ convergence)**:
  combining the discrete-grid simultaneous confidence band (`GaussianBand.lean`) on an $h$-net
  $\tilde{\mathcal{X}} \subseteq \mathcal{X}$ with:
  1. a uniform sample-path Lipschitz tail bound
     $\mathbb{P}(\exists k,\, \exists x \in \mathcal{X},\,
     |f_k(x) - f_k(\pi(x))| > L \|x - \pi(x)\|) \le \delta_1$ (replacing the pairwise marginal
     bound of Assumption 3.2, which does not control an uncountable union; see
     `Counterexamples.lean` and `README.md#formalization-notes`), and
  2. the convergence rate $a_n \sigma_{k,n}(\tilde{x}) \to 0$ on $\tilde{\mathcal{X}}$,
  we prove the nearest-grid-point $\ell^\infty$ convergence theorem
  (`prob_eventually_nearest_grid_linf_le_ge`) for posterior means at resolution $\varepsilon > L h$,
  the reparameterized posterior sample-path version (`prob_eventually_sample_path_grid_linf_le_ge`)
  for $Y_{k,n}(\tilde{x}) = \mu_{k,n}(\tilde{x}) + \sigma_{k,n}(\tilde{x}) Z_{k,n}(\tilde{x})$,
  and continuum $\ell^\infty$ convergence (`prob_eventually_uniform_linf_le_ge`) when the posterior
  paths also satisfy a uniform Lipschitz modulus $L'$ on $\mathcal{X}$.
- **End-to-end GP posterior convergence (`section EndToEndGPConvergence`)**: instantiating the
  Gaussian calibration hypotheses directly on `gpPosteriorMean`, `gpPosteriorVar`,
  `IsCovarianceKernel`, and `IsGaussianProcess` yields the finite-sample band
  (`prob_forall_gpPosteriorMean_nearest_grid_le_ge`), $\ell^\infty$ convergence
  (`prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge`), and the noiseless grid-visited
  specialization (`prob_eventually_gpPosteriorMean_grid_evaluated_linf_le_ge`).
- **Pareto frontier approximation and Hausdorff stability (lines 525 and 745)**:
  transfer from uniform $\ell^\infty$ objective error $\le \varepsilon$ to $2\varepsilon$-additive
  Pareto non-dominance of every predicted Pareto point
  (`not_paretoDominates_add_two_mul_of_mem_paretoSet`), Hausdorff distance
  `Metric.hausdorffEDist (f '' X) (fHat '' X) ≤ ENNReal.ofReal ε` on objective images
  (`hausdorffEDist_image_le_of_linf_le`), and dominated hypervolume-region containment
  (`dominatedRegion_paretoFrontier_subset_shift`).

## Main declarations

- `Papers.arxiv_2310_15788.linfObjDist`,
  `Papers.arxiv_2310_15788.prob_eventually_nearest_grid_linf_le_ge`,
  `Papers.arxiv_2310_15788.prob_eventually_sample_path_grid_linf_le_ge`,
  `Papers.arxiv_2310_15788.prob_eventually_uniform_linf_le_ge`: repaired high-probability
  $\ell^\infty$ convergence theorems (Theorem `thm:ass_consistency`).
- `Papers.arxiv_2310_15788.prob_forall_gpPosteriorMean_nearest_grid_le_ge`,
  `Papers.arxiv_2310_15788.prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge`,
  `Papers.arxiv_2310_15788.prob_eventually_gpPosteriorMean_grid_evaluated_linf_le_ge`:
  end-to-end GP posterior mean confidence band and $\ell^\infty$ convergence theorems.
- `Papers.arxiv_2310_15788.not_paretoDominates_add_two_mul_of_mem_paretoSet`,
  `Papers.arxiv_2310_15788.hausdorffEDist_image_le_of_linf_le`,
  `Papers.arxiv_2310_15788.dominatedRegion_paretoFrontier_subset_shift`: Pareto frontier
  stability and dominated hypervolume-region inclusion under uniform $\ell^\infty$ approximation.

## Source correspondence

All references are to `preprint.tex`:
- Section 3 & Appendix A (`\label{ass:lipschitz}`, lines 451–475 and
  661–746): `prob_eventually_nearest_grid_linf_le_ge`,
  `prob_eventually_sample_path_grid_linf_le_ge`, `prob_eventually_uniform_linf_le_ge`,
  `prob_forall_gpPosteriorMean_nearest_grid_le_ge`,
  `prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge`,
  `prob_eventually_gpPosteriorMean_grid_evaluated_linf_le_ge`.
- Section 3 & Appendix A (lines 525 and 745, Pareto frontier convergence):
  `not_paretoDominates_add_two_mul_of_mem_paretoSet`, `hausdorffEDist_image_le_of_linf_le`,
  `dominatedRegion_paretoFrontier_subset_shift`.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in Theorem `thm:ass_consistency`
($\varepsilon = 0$ on a fixed finite grid, parenthesis placement in $a_n$, two-sided vs. one-sided
Gaussian factor, uniform vs. pairwise Lipschitz hypothesis, $a_n \sigma_{n-1} \to 0$ rate
requirement, and $K$-objective union scaling).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_15788

private lemma measureReal_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcompl : P Eᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real E := by
  have h1 : (1 : ℝ≥0∞) ≤ P E + P Eᶜ := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ P E + P Eᶜ := measure_union_le E Eᶜ
  have h2 : (1 : ℝ≥0∞) ≤ P E + ENNReal.ofReal δ :=
    h1.trans (add_le_add_right hcompl (P E))
  have hsub : ENNReal.ofReal (1 - δ) ≤ P E := by
    have htsub : (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ P E := tsub_le_iff_right.mpr h2
    have h1eq : (1 : ℝ≥0∞) - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hδ0]
    rwa [← h1eq]
  rw [measureReal_def]
  have hfin : P E ≠ ⊤ := measure_ne_top P E
  have := ENNReal.toReal_mono hfin hsub
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)] at this

/-! ### Repaired Theorem 3.4: High-Probability Uniform `ℓ^∞` Convergence -/

section HighProbConvergence

/-- Objective-space `ℓ^∞` distance `‖u - v‖_∞ = sup_k |u k - v k|` on `Fin K → ℝ`. -/
def linfObjDist {K : ℕ} (u v : Fin K → ℝ) : ℝ :=
  ‖u - v‖

/-- Definitional unfolding of `linfObjDist`. -/
theorem linfObjDist_def {K : ℕ} (u v : Fin K → ℝ) :
    linfObjDist u v = ‖u - v‖ := rfl

/-- `linfObjDist u v ≤ r` (`0 ≤ r`) iff `|u k - v k| ≤ r` for every objective `k : Fin K`. -/
theorem linfObjDist_le_iff {K : ℕ} {u v : Fin K → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    linfObjDist u v ≤ r ↔ ∀ k : Fin K, |u k - v k| ≤ r := by
  rw [linfObjDist_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- **Repaired Theorem 3.4 (Nearest-grid posterior mean high-probability convergence)**:
let `X ⊆ ℝ^d` be a domain covered by a nonempty finite `h`-net `XGrid` via a nearest-grid map
`proj` (`proj x ∈ XGrid` and `dist x (proj x) ≤ h` for all `x ∈ X`). Suppose:
1. *(Uniform sample-path Lipschitz regularity)* With outer probability at most `δ₁`, `f` violates
   the Lipschitz bound `L ≥ 0` between points `x ∈ X` and their nearest grid points `proj x`.
2. *(Discrete-grid Gaussian posterior calibration)* At each round `n`, objective `k`, and grid
   point `x̃ ∈ XGrid`, `f k x̃ - μ n k x̃` is centered Gaussian with variance at most
   `(σ n k x̃)^2`, where `b n > 0`, `∑' n, 1 / b n ≤ 1`, and `δ₂ ∈ (0, 2]`.
3. *(Asymptotic variance vanishing at the `a_n` rate)* For every `k : Fin K` and `x̃ ∈ XGrid`,
   `gridScaleFactor δ₂ K XGrid.card (b n) * σ n k x̃ → 0` as `n → ∞`.
Then for every `ε > L * h`, with probability at least `1 - (δ₁ + δ₂ / 2)`, eventually for all
sufficiently large `n` and simultaneously for all `x ∈ X`, `‖f(x) - μ_n(proj x)‖_∞ ≤ ε`.
In particular, setting `δ₁ = δ₂ = δ / 2` yields probability `≥ 1 - 3δ/4`, or setting `δ₁ = δ / 2`
and `δ₂ = δ` yields probability `≥ 1 - δ` matching Eq. (17) in Appendix A.2. -/
theorem prob_eventually_nearest_grid_linf_le_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} (hK : 0 < K)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {XGrid : Finset (EuclideanSpace ℝ (Fin d))} (hGrid : XGrid.Nonempty)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {h L : ℝ}
    (hproj_mem : ∀ x ∈ X, proj x ∈ XGrid)
    (hproj_dist : ∀ x ∈ X, dist x (proj x) ≤ h) (hL : 0 ≤ L) (hh : 0 ≤ h)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 < δ₂) (hδ₂2 : δ₂ ≤ 2) (hδsum : δ₁ + δ₂ / 2 ≤ 1)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {μ : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {σ : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : P {ω | ∀ k : Fin K, ∀ x ∈ X,
      |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}ᶜ ≤ ENNReal.ofReal δ₁)
    (hσ : ∀ n k, ∀ x ∈ XGrid, 0 ≤ σ n k x)
    (hgauss : ∀ n k, ∀ x ∈ XGrid, HasGaussianLaw (fun ω ↦ f k x ω - μ n k x ω) P)
    (hmean : ∀ n k, ∀ x ∈ XGrid, P[fun ω ↦ f k x ω - μ n k x ω] = 0)
    (hvar : ∀ n k, ∀ x ∈ XGrid, Var[fun ω ↦ f k x ω - μ n k x ω; P] ≤ (σ n k x) ^ 2)
    (hrate : ∀ k : Fin K, ∀ x ∈ XGrid,
      Tendsto (fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n) * σ n k x) atTop (𝓝 0))
    {ε : ℝ} (hε : L * h < ε) :
    1 - (δ₁ + δ₂ / 2) ≤ P.real {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
      linfObjDist (fun k ↦ f k x ω) (fun k ↦ μ n k (proj x) ω) ≤ ε} := by
  let a : ℕ → ℝ := fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n)
  let goodGrid : Set Ω := {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
    |f k x ω - μ n k x ω| ≤ a n * σ n k x}
  let goodLip : Set Ω := {ω | ∀ k : Fin K, ∀ x ∈ X,
    |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}
  let target : Set Ω := {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
    linfObjDist (fun k ↦ f k x ω) (fun k ↦ μ n k (proj x) ω) ≤ ε}
  have hgap : 0 < ε - L * h := sub_pos.mpr hε
  have hev_pt : ∀ k : Fin K, ∀ x : XGrid, ∀ᶠ n in atTop, a n * σ n k x.1 < ε - L * h := by
    intro k x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hrate k x.1 x.2) (ε - L * h) hgap
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (gridScaleFactor_nonneg _ _ _ _)
      (hσ n k x.1 x.2))] at this
    exact this
  have hev_all : ∀ᶠ n in atTop, ∀ k : Fin K, ∀ x ∈ XGrid, a n * σ n k x ≤ ε - L * h := by
    have h1 : ∀ᶠ n in atTop, ∀ k : Fin K, ∀ x : XGrid, a n * σ n k x.1 < ε - L * h :=
      eventually_all.mpr fun k ↦ eventually_all.mpr fun x ↦ hev_pt k x
    exact h1.mono fun n hn k x hx ↦ (hn k ⟨x, hx⟩).le
  have hsub : goodLip ∩ goodGrid ⊆ target := by
    rintro ω ⟨hLω, hGω⟩
    refine hev_all.mono fun n hn x hx ↦ ?_
    have hε_nn : 0 ≤ ε := (mul_nonneg hL hh).trans hε.le
    rw [linfObjDist_le_iff hε_nn]
    intro k
    have h1 : |f k x ω - f k (proj x) ω| ≤ L * h :=
      (hLω k x hx).trans (mul_le_mul_of_nonneg_left (hproj_dist x hx) hL)
    have h2 : |f k (proj x) ω - μ n k (proj x) ω| ≤ ε - L * h :=
      (hGω n k (proj x) (hproj_mem x hx)).trans (hn k (proj x) (hproj_mem x hx))
    calc |f k x ω - μ n k (proj x) ω|
        = |(f k x ω - f k (proj x) ω) + (f k (proj x) ω - μ n k (proj x) ω)| := by ring_nf
      _ ≤ |f k x ω - f k (proj x) ω| + |f k (proj x) ω - μ n k (proj x) ω| := abs_add_le _ _
      _ ≤ L * h + (ε - L * h) := add_le_add h1 h2
      _ = ε := by ring
  have hbadGrid := measure_compl_grid_abs_sub_le hK hGrid hδ₂0 hδ₂2 hb_pos hb_sum hb_le_one
    hσ hgauss hmean hvar
  have hcompl_le : P targetᶜ ≤ ENNReal.ofReal (δ₁ + δ₂ / 2) := by
    have hc_sub : targetᶜ ⊆ goodLipᶜ ∪ goodGridᶜ := by
      rw [← Set.compl_inter]
      exact Set.compl_subset_compl.mpr hsub
    calc P targetᶜ
        ≤ P (goodLipᶜ ∪ goodGridᶜ) := measure_mono hc_sub
      _ ≤ P goodLipᶜ + P goodGridᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal (δ₂ / 2) := add_le_add hlip hbadGrid
      _ = ENNReal.ofReal (δ₁ + δ₂ / 2) := (ENNReal.ofReal_add hδ₁ (by linarith)).symm
  exact measureReal_ge_one_sub_of_compl_le (by linarith) hδsum hcompl_le

/-- **Repaired Theorem 3.4 (Posterior sample-path reparameterization on the nearest grid)**:
under the hypotheses of `prob_eventually_nearest_grid_linf_le_ge`, let
`Y n k x̃ ω = μ n k x̃ ω + σ n k x̃ * Z n k x̃ ω` be the reparameterized GP posterior draw at
round `n` where each `Z n k x̃` is standard normal (`HasGaussianLaw (Z n k x̃) P`,
`P[Z n k x̃] = 0`, `Var[Z n k x̃; P] ≤ 1`). Then with probability at least `1 - (δ₁ + δ₂)`,
eventually for all sufficiently large `n` and simultaneously for all `x ∈ X`,
`‖f(x) - Y_n(proj x)‖_∞ ≤ ε`. -/
theorem prob_eventually_sample_path_grid_linf_le_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} (hK : 0 < K)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {XGrid : Finset (EuclideanSpace ℝ (Fin d))} (hGrid : XGrid.Nonempty)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {h L : ℝ}
    (hproj_mem : ∀ x ∈ X, proj x ∈ XGrid)
    (hproj_dist : ∀ x ∈ X, dist x (proj x) ≤ h) (hL : 0 ≤ L) (hh : 0 ≤ h)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 < δ₂) (hδ₂2 : δ₂ ≤ 2) (hδsum : δ₁ + δ₂ ≤ 1)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {μ Z : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {σ : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : P {ω | ∀ k : Fin K, ∀ x ∈ X,
      |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}ᶜ ≤ ENNReal.ofReal δ₁)
    (hσ : ∀ n k, ∀ x ∈ XGrid, 0 ≤ σ n k x)
    (hgauss : ∀ n k, ∀ x ∈ XGrid, HasGaussianLaw (fun ω ↦ f k x ω - μ n k x ω) P)
    (hmean : ∀ n k, ∀ x ∈ XGrid, P[fun ω ↦ f k x ω - μ n k x ω] = 0)
    (hvar : ∀ n k, ∀ x ∈ XGrid, Var[fun ω ↦ f k x ω - μ n k x ω; P] ≤ (σ n k x) ^ 2)
    (hZ_gauss : ∀ n k, ∀ x ∈ XGrid, HasGaussianLaw (Z n k x) P)
    (hZ_mean : ∀ n k, ∀ x ∈ XGrid, P[Z n k x] = 0)
    (hZ_var : ∀ n k, ∀ x ∈ XGrid, Var[Z n k x; P] ≤ 1)
    (hrate : ∀ k : Fin K, ∀ x ∈ XGrid,
      Tendsto (fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n) * σ n k x) atTop (𝓝 0))
    {ε : ℝ} (hε : L * h < ε) :
    1 - (δ₁ + δ₂) ≤ P.real {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
      linfObjDist (fun k ↦ f k x ω)
        (fun k ↦ μ n k (proj x) ω + σ n k (proj x) * Z n k (proj x) ω) ≤ ε} := by
  let a : ℕ → ℝ := fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n)
  let goodMean : Set Ω := {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
    |f k x ω - μ n k x ω| ≤ a n * σ n k x}
  let goodZ : Set Ω := {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
    |σ n k x * Z n k x ω| ≤ a n * σ n k x}
  let goodLip : Set Ω := {ω | ∀ k : Fin K, ∀ x ∈ X,
    |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}
  let target : Set Ω := {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
    linfObjDist (fun k ↦ f k x ω)
      (fun k ↦ μ n k (proj x) ω + σ n k (proj x) * Z n k (proj x) ω) ≤ ε}
  have hgap : 0 < (ε - L * h) / 2 := half_pos (sub_pos.mpr hε)
  have hev_pt : ∀ k : Fin K, ∀ x : XGrid, ∀ᶠ n in atTop,
      a n * σ n k x.1 < (ε - L * h) / 2 := by
    intro k x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hrate k x.1 x.2) ((ε - L * h) / 2) hgap
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (gridScaleFactor_nonneg _ _ _ _)
      (hσ n k x.1 x.2))] at this
    exact this
  have hev_all : ∀ᶠ n in atTop, ∀ k : Fin K, ∀ x ∈ XGrid,
      a n * σ n k x ≤ (ε - L * h) / 2 := by
    have h1 : ∀ᶠ n in atTop, ∀ k : Fin K, ∀ x : XGrid, a n * σ n k x.1 < (ε - L * h) / 2 :=
      eventually_all.mpr fun k ↦ eventually_all.mpr fun x ↦ hev_pt k x
    exact h1.mono fun n hn k x hx ↦ (hn k ⟨x, hx⟩).le
  have hsub : goodLip ∩ (goodMean ∩ goodZ) ⊆ target := by
    rintro ω ⟨hLω, hMω, hZω⟩
    refine hev_all.mono fun n hn x hx ↦ ?_
    have hε_nn : 0 ≤ ε := (mul_nonneg hL hh).trans hε.le
    rw [linfObjDist_le_iff hε_nn]
    intro k
    have h1 : |f k x ω - f k (proj x) ω| ≤ L * h :=
      (hLω k x hx).trans (mul_le_mul_of_nonneg_left (hproj_dist x hx) hL)
    have h2 : |f k (proj x) ω - μ n k (proj x) ω| ≤ (ε - L * h) / 2 :=
      (hMω n k (proj x) (hproj_mem x hx)).trans (hn k (proj x) (hproj_mem x hx))
    have h3 : |σ n k (proj x) * Z n k (proj x) ω| ≤ (ε - L * h) / 2 :=
      (hZω n k (proj x) (hproj_mem x hx)).trans (hn k (proj x) (hproj_mem x hx))
    calc |f k x ω - (μ n k (proj x) ω + σ n k (proj x) * Z n k (proj x) ω)|
        = |(f k x ω - f k (proj x) ω) +
            ((f k (proj x) ω - μ n k (proj x) ω) - σ n k (proj x) * Z n k (proj x) ω)| := by ring_nf
      _ ≤ |f k x ω - f k (proj x) ω| +
            |(f k (proj x) ω - μ n k (proj x) ω) - σ n k (proj x) * Z n k (proj x) ω| :=
          abs_add_le _ _
      _ ≤ |f k x ω - f k (proj x) ω| +
            (|f k (proj x) ω - μ n k (proj x) ω| + |σ n k (proj x) * Z n k (proj x) ω|) :=
          add_le_add le_rfl (abs_sub _ _)
      _ ≤ L * h + ((ε - L * h) / 2 + (ε - L * h) / 2) := add_le_add h1 (add_le_add h2 h3)
      _ = ε := by ring
  have hbadMean := measure_compl_grid_abs_sub_le hK hGrid hδ₂0 hδ₂2 hb_pos hb_sum hb_le_one
    hσ hgauss hmean hvar
  have hbadZ : P goodZᶜ ≤ ENNReal.ofReal (δ₂ / 2) := by
    refine measure_compl_grid_abs_sub_le hK hGrid hδ₂0 hδ₂2 hb_pos hb_sum hb_le_one hσ
      (fun n k x hx ↦ (hZ_gauss n k x hx).fun_smul (σ n k x))
      (fun n k x hx ↦ ?_) (fun n k x hx ↦ ?_)
    · change ∫ ω, σ n k x * Z n k x ω ∂P = 0
      rw [integral_const_mul, hZ_mean n k x hx, mul_zero]
    · rw [variance_const_mul]
      exact mul_le_of_le_one_right (sq_nonneg _) (hZ_var n k x hx)
  have hcompl_le : P targetᶜ ≤ ENNReal.ofReal (δ₁ + δ₂) := by
    have hc_sub : targetᶜ ⊆ goodLipᶜ ∪ (goodMeanᶜ ∪ goodZᶜ) := by
      rw [← Set.compl_inter, ← Set.compl_inter]
      exact Set.compl_subset_compl.mpr hsub
    calc P targetᶜ
        ≤ P (goodLipᶜ ∪ (goodMeanᶜ ∪ goodZᶜ)) := measure_mono hc_sub
      _ ≤ P goodLipᶜ + P (goodMeanᶜ ∪ goodZᶜ) := measure_union_le _ _
      _ ≤ P goodLipᶜ + (P goodMeanᶜ + P goodZᶜ) := add_le_add le_rfl (measure_union_le _ _)
      _ ≤ ENNReal.ofReal δ₁ + (ENNReal.ofReal (δ₂ / 2) + ENNReal.ofReal (δ₂ / 2)) :=
          add_le_add hlip (add_le_add hbadMean hbadZ)
      _ = ENNReal.ofReal (δ₁ + δ₂) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves,
            ← ENNReal.ofReal_add hδ₁ hδ₂0.le]
  exact measureReal_ge_one_sub_of_compl_le (by linarith) hδsum hcompl_le

/-- **Repaired Theorem 3.4 (Continuum pointwise evaluation `Y_n(x)` under posterior Lipschitz
regularity)**: if in addition to the hypotheses of `prob_eventually_nearest_grid_linf_le_ge`, the
posterior surrogates `Y n k` are uniformly `L'`-Lipschitz between `x ∈ X` and `proj x` outside an
event of outer measure `≤ δ₃`, then for every `ε > (L + L') * h`, with probability at least
`1 - (δ₁ + δ₂ / 2 + δ₃)`, eventually for all `n` and simultaneously for all `x ∈ X`,
`‖f(x) - Y_n(x)‖_∞ ≤ ε`. -/
theorem prob_eventually_uniform_linf_le_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} (hK : 0 < K)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {XGrid : Finset (EuclideanSpace ℝ (Fin d))} (hGrid : XGrid.Nonempty)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {h L L' : ℝ}
    (hproj_mem : ∀ x ∈ X, proj x ∈ XGrid)
    (hproj_dist : ∀ x ∈ X, dist x (proj x) ≤ h)
    (hL : 0 ≤ L) (hL' : 0 ≤ L') (hh : 0 ≤ h)
    {δ₁ δ₂ δ₃ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 < δ₂) (hδ₂2 : δ₂ ≤ 2) (hδ₃ : 0 ≤ δ₃)
    (hδsum : δ₁ + δ₂ / 2 + δ₃ ≤ 1)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Y : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {σ : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip_f : P {ω | ∀ k : Fin K, ∀ x ∈ X,
      |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}ᶜ ≤ ENNReal.ofReal δ₁)
    (hlip_Y : P {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ X,
      |Y n k (proj x) ω - Y n k x ω| ≤ L' * dist x (proj x)}ᶜ ≤ ENNReal.ofReal δ₃)
    (hσ : ∀ n k, ∀ x ∈ XGrid, 0 ≤ σ n k x)
    (hgauss : ∀ n k, ∀ x ∈ XGrid, HasGaussianLaw (fun ω ↦ f k x ω - Y n k x ω) P)
    (hmean : ∀ n k, ∀ x ∈ XGrid, P[fun ω ↦ f k x ω - Y n k x ω] = 0)
    (hvar : ∀ n k, ∀ x ∈ XGrid, Var[fun ω ↦ f k x ω - Y n k x ω; P] ≤ (σ n k x) ^ 2)
    (hrate : ∀ k : Fin K, ∀ x ∈ XGrid,
      Tendsto (fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n) * σ n k x) atTop (𝓝 0))
    {ε : ℝ} (hε : (L + L') * h < ε) :
    1 - (δ₁ + δ₂ / 2 + δ₃) ≤ P.real {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
      linfObjDist (fun k ↦ f k x ω) (fun k ↦ Y n k x ω) ≤ ε} := by
  let a : ℕ → ℝ := fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n)
  let goodGrid : Set Ω := {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
    |f k x ω - Y n k x ω| ≤ a n * σ n k x}
  let goodLipF : Set Ω := {ω | ∀ k : Fin K, ∀ x ∈ X,
    |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}
  let goodLipY : Set Ω := {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ X,
    |Y n k (proj x) ω - Y n k x ω| ≤ L' * dist x (proj x)}
  let target : Set Ω := {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
    linfObjDist (fun k ↦ f k x ω) (fun k ↦ Y n k x ω) ≤ ε}
  have hgap : 0 < ε - (L + L') * h := sub_pos.mpr hε
  have hev_pt : ∀ k : Fin K, ∀ x : XGrid, ∀ᶠ n in atTop,
      a n * σ n k x.1 < ε - (L + L') * h := by
    intro k x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hrate k x.1 x.2) (ε - (L + L') * h) hgap
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (gridScaleFactor_nonneg _ _ _ _)
      (hσ n k x.1 x.2))] at this
    exact this
  have hev_all : ∀ᶠ n in atTop, ∀ k : Fin K, ∀ x ∈ XGrid,
      a n * σ n k x ≤ ε - (L + L') * h := by
    have h1 : ∀ᶠ n in atTop, ∀ k : Fin K, ∀ x : XGrid, a n * σ n k x.1 < ε - (L + L') * h :=
      eventually_all.mpr fun k ↦ eventually_all.mpr fun x ↦ hev_pt k x
    exact h1.mono fun n hn k x hx ↦ (hn k ⟨x, hx⟩).le
  have hsub : goodLipF ∩ (goodGrid ∩ goodLipY) ⊆ target := by
    rintro ω ⟨hFω, hGω, hYω⟩
    refine hev_all.mono fun n hn x hx ↦ ?_
    have hε_nn : 0 ≤ ε := (mul_nonneg (add_nonneg hL hL') hh).trans hε.le
    rw [linfObjDist_le_iff hε_nn]
    intro k
    have h1 : |f k x ω - f k (proj x) ω| ≤ L * h :=
      (hFω k x hx).trans (mul_le_mul_of_nonneg_left (hproj_dist x hx) hL)
    have h2 : |f k (proj x) ω - Y n k (proj x) ω| ≤ ε - (L + L') * h :=
      (hGω n k (proj x) (hproj_mem x hx)).trans (hn k (proj x) (hproj_mem x hx))
    have h3 : |Y n k (proj x) ω - Y n k x ω| ≤ L' * h :=
      (hYω n k x hx).trans (mul_le_mul_of_nonneg_left (hproj_dist x hx) hL')
    calc |f k x ω - Y n k x ω|
        = |(f k x ω - f k (proj x) ω) +
            ((f k (proj x) ω - Y n k (proj x) ω) + (Y n k (proj x) ω - Y n k x ω))| := by ring_nf
      _ ≤ |f k x ω - f k (proj x) ω| +
            |(f k (proj x) ω - Y n k (proj x) ω) + (Y n k (proj x) ω - Y n k x ω)| := abs_add_le _ _
      _ ≤ |f k x ω - f k (proj x) ω| +
            (|f k (proj x) ω - Y n k (proj x) ω| + |Y n k (proj x) ω - Y n k x ω|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ ≤ L * h + ((ε - (L + L') * h) + L' * h) := add_le_add h1 (add_le_add h2 h3)
      _ = ε := by ring
  have hbadGrid := measure_compl_grid_abs_sub_le hK hGrid hδ₂0 hδ₂2 hb_pos hb_sum hb_le_one
    hσ hgauss hmean hvar
  have hcompl_le : P targetᶜ ≤ ENNReal.ofReal (δ₁ + δ₂ / 2 + δ₃) := by
    have hc_sub : targetᶜ ⊆ goodLipFᶜ ∪ (goodGridᶜ ∪ goodLipYᶜ) := by
      rw [← Set.compl_inter, ← Set.compl_inter]
      exact Set.compl_subset_compl.mpr hsub
    calc P targetᶜ
        ≤ P (goodLipFᶜ ∪ (goodGridᶜ ∪ goodLipYᶜ)) := measure_mono hc_sub
      _ ≤ P goodLipFᶜ + P (goodGridᶜ ∪ goodLipYᶜ) := measure_union_le _ _
      _ ≤ P goodLipFᶜ + (P goodGridᶜ + P goodLipYᶜ) := add_le_add le_rfl (measure_union_le _ _)
      _ ≤ ENNReal.ofReal δ₁ + (ENNReal.ofReal (δ₂ / 2) + ENNReal.ofReal δ₃) :=
          add_le_add hlip_f (add_le_add hbadGrid hlip_Y)
      _ = ENNReal.ofReal (δ₁ + δ₂ / 2 + δ₃) := by
          rw [← ENNReal.ofReal_add (by linarith) hδ₃,
            ← ENNReal.ofReal_add hδ₁ (by linarith), add_assoc]
  exact measureReal_ge_one_sub_of_compl_le (by linarith) hδsum hcompl_le

end HighProbConvergence

/-! ### End-to-End GP Posterior Regression Convergence -/

section EndToEndGPConvergence

/-- **Finite-sample simultaneous GP posterior confidence band**: for centered Gaussian processes
`f k` with covariance kernels `kern k` and nugget-regularized Gram matrices positive definite at
every round, with probability at least `1 - (δ₁ + δ₂ / 2)`, simultaneously for all rounds `n`,
objectives `k`, and points `x ∈ X`, the error `|f k x - μ_{k,n}(proj x)|` is bounded by
`gridScaleFactor δ₂ K |XGrid| (b n) * √(gpPosteriorVar ...) + L * dist x (proj x)`. -/
theorem prob_forall_gpPosteriorMean_nearest_grid_le_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} (hK : 0 < K)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {XGrid : Finset (EuclideanSpace ℝ (Fin d))} (hGrid : XGrid.Nonempty)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hproj_mem : ∀ x ∈ X, proj x ∈ XGrid)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 < δ₂) (hδ₂2 : δ₂ ≤ 2) (hδsum : δ₁ + δ₂ / 2 ≤ 1)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {kern : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hkern : ∀ k, IsCovarianceKernel (kern k)) (hGP : ∀ k, IsGaussianProcess (f k) P)
    (hf_mean : ∀ k x, P[f k x] = 0) (hf_cov : ∀ k x y, cov[f k x, f k y; P] = kern k x y)
    (hlip : P {ω | ∀ k : Fin K, ∀ x ∈ X,
      |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}ᶜ ≤ ENNReal.ofReal δ₁)
    {seq : ℕ → EuclideanSpace ℝ (Fin d)} {τSq : ℝ} (hτ : 0 ≤ τSq)
    (hpd : ∀ n : ℕ, ∀ k : Fin K,
      (nuggetMatrix (kernelGramMatrix (kern k) (fun i : Fin (n + 1) ↦ seq i)) τSq).PosDef) :
    1 - (δ₁ + δ₂ / 2) ≤ P.real {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ X,
      |f k x ω - gpPosteriorMean (kern k) (fun i : Fin (n + 1) ↦ seq i)
        (fun i ↦ f k (seq i) ω) τSq (proj x)| ≤
        gridScaleFactor δ₂ K XGrid.card (b n) *
          √(gpPosteriorVar (kern k) (fun i : Fin (n + 1) ↦ seq i) τSq (proj x)) +
          L * dist x (proj x)} := by
  let μ : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun n k x ω ↦
    gpPosteriorMean (kern k) (fun i : Fin (n + 1) ↦ seq i) (fun i ↦ f k (seq i) ω) τSq x
  let σ : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun n k x ↦
    √(gpPosteriorVar (kern k) (fun i : Fin (n + 1) ↦ seq i) τSq x)
  let goodGrid : Set Ω := {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ XGrid,
    |f k x ω - μ n k x ω| ≤ gridScaleFactor δ₂ K XGrid.card (b n) * σ n k x}
  let goodLip : Set Ω := {ω | ∀ k : Fin K, ∀ x ∈ X,
    |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}
  let target : Set Ω := {ω | ∀ n : ℕ, ∀ k : Fin K, ∀ x ∈ X,
    |f k x ω - μ n k (proj x) ω| ≤
      gridScaleFactor δ₂ K XGrid.card (b n) * σ n k (proj x) + L * dist x (proj x)}
  have hsub : goodLip ∩ goodGrid ⊆ target := by
    rintro ω ⟨hLω, hGω⟩ n k x hx
    calc |f k x ω - μ n k (proj x) ω|
        = |(f k x ω - f k (proj x) ω) + (f k (proj x) ω - μ n k (proj x) ω)| := by ring_nf
      _ ≤ |f k x ω - f k (proj x) ω| + |f k (proj x) ω - μ n k (proj x) ω| := abs_add_le _ _
      _ ≤ L * dist x (proj x) + gridScaleFactor δ₂ K XGrid.card (b n) * σ n k (proj x) :=
          add_le_add (hLω k x hx) (hGω n k (proj x) (hproj_mem x hx))
      _ = gridScaleFactor δ₂ K XGrid.card (b n) * σ n k (proj x) + L * dist x (proj x) :=
          add_comm _ _
  have hbadGrid : P goodGridᶜ ≤ ENNReal.ofReal (δ₂ / 2) :=
    measure_compl_grid_abs_sub_le hK hGrid hδ₂0 hδ₂2 hb_pos hb_sum hb_le_one
      (fun _ _ _ _ ↦ Real.sqrt_nonneg _)
      (fun _ k x _ ↦ hasGaussianLaw_sub_gpPosteriorMean (hGP k) _ τSq x)
      (fun _ k x _ ↦ integral_sub_gpPosteriorMean (hGP k) (hf_mean k) _ τSq x)
      (fun n k x _ ↦ (variance_sub_gpPosteriorMean_le (hGP k) (hf_cov k) hτ (hpd n k) x).trans_eq
        (Real.sq_sqrt (gpPosteriorVar_nonneg (hkern k) hτ (hpd n k) x)).symm)
  have hcompl_le : P targetᶜ ≤ ENNReal.ofReal (δ₁ + δ₂ / 2) := by
    have hc_sub : targetᶜ ⊆ goodLipᶜ ∪ goodGridᶜ := by
      rw [← Set.compl_inter]
      exact Set.compl_subset_compl.mpr hsub
    calc P targetᶜ
        ≤ P (goodLipᶜ ∪ goodGridᶜ) := measure_mono hc_sub
      _ ≤ P goodLipᶜ + P goodGridᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal (δ₂ / 2) := add_le_add hlip hbadGrid
      _ = ENNReal.ofReal (δ₁ + δ₂ / 2) := (ENNReal.ofReal_add hδ₁ (by linarith)).symm
  exact measureReal_ge_one_sub_of_compl_le (by linarith) hδsum hcompl_le

/-- **End-to-end repaired high-probability `ℓ^∞` convergence for GP posterior means**: under the
GP regression hypotheses and the `a_n`-weighted posterior variance decay rate on the `h`-net
`XGrid`, for every `ε > L * h`, with probability at least `1 - (δ₁ + δ₂ / 2)`, eventually for all
sufficiently large `n` and simultaneously for all `x ∈ X`, `‖f(x) - μ_n(proj x)‖_∞ ≤ ε`. -/
theorem prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} (hK : 0 < K)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {XGrid : Finset (EuclideanSpace ℝ (Fin d))} (hGrid : XGrid.Nonempty)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {h L : ℝ}
    (hproj_mem : ∀ x ∈ X, proj x ∈ XGrid)
    (hproj_dist : ∀ x ∈ X, dist x (proj x) ≤ h) (hL : 0 ≤ L) (hh : 0 ≤ h)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 < δ₂) (hδ₂2 : δ₂ ≤ 2) (hδsum : δ₁ + δ₂ / 2 ≤ 1)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {kern : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hkern : ∀ k, IsCovarianceKernel (kern k)) (hGP : ∀ k, IsGaussianProcess (f k) P)
    (hf_mean : ∀ k x, P[f k x] = 0) (hf_cov : ∀ k x y, cov[f k x, f k y; P] = kern k x y)
    (hlip : P {ω | ∀ k : Fin K, ∀ x ∈ X,
      |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}ᶜ ≤ ENNReal.ofReal δ₁)
    {seq : ℕ → EuclideanSpace ℝ (Fin d)} {τSq : ℝ} (hτ : 0 ≤ τSq)
    (hpd : ∀ n : ℕ, ∀ k : Fin K,
      (nuggetMatrix (kernelGramMatrix (kern k) (fun i : Fin (n + 1) ↦ seq i)) τSq).PosDef)
    (hrate : ∀ k : Fin K, ∀ x ∈ XGrid,
      Tendsto (fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n) *
        √(gpPosteriorVar (kern k) (fun i : Fin (n + 1) ↦ seq i) τSq x)) atTop (𝓝 0))
    {ε : ℝ} (hε : L * h < ε) :
    1 - (δ₁ + δ₂ / 2) ≤ P.real {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
      linfObjDist (fun k ↦ f k x ω)
        (fun k ↦ gpPosteriorMean (kern k) (fun i : Fin (n + 1) ↦ seq i)
          (fun i ↦ f k (seq i) ω) τSq (proj x)) ≤ ε} :=
  prob_eventually_nearest_grid_linf_le_ge hK hGrid hproj_mem hproj_dist hL hh
    hδ₁ hδ₂0 hδ₂2 hδsum hb_pos hb_sum hb_le_one hlip
    (fun _ _ _ _ ↦ Real.sqrt_nonneg _)
    (fun _ k x _ ↦ hasGaussianLaw_sub_gpPosteriorMean (hGP k) _ τSq x)
    (fun _ k x _ ↦ integral_sub_gpPosteriorMean (hGP k) (hf_mean k) _ τSq x)
    (fun n k x _ ↦ (variance_sub_gpPosteriorMean_le (hGP k) (hf_cov k) hτ (hpd n k) x).trans_eq
      (Real.sq_sqrt (gpPosteriorVar_nonneg (hkern k) hτ (hpd n k) x)).symm)
    hrate hε

/-- **Noiseless grid-evaluated specialization**: when observations are noiseless (`τSq = 0`), the
prefix Gram matrices are positive definite, and `seq` visits every point of the `h`-net `XGrid`,
the posterior variance at each grid point vanishes in finite time and high-probability `ℓ^∞`
convergence holds unconditionally without an asymptotic rate hypothesis. -/
theorem prob_eventually_gpPosteriorMean_grid_evaluated_linf_le_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} (hK : 0 < K)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {XGrid : Finset (EuclideanSpace ℝ (Fin d))} (hGrid : XGrid.Nonempty)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {h L : ℝ}
    (hproj_mem : ∀ x ∈ X, proj x ∈ XGrid)
    (hproj_dist : ∀ x ∈ X, dist x (proj x) ≤ h) (hL : 0 ≤ L) (hh : 0 ≤ h)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 < δ₂) (hδ₂2 : δ₂ ≤ 2) (hδsum : δ₁ + δ₂ / 2 ≤ 1)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_sum : Summable (fun n ↦ 1 / b n))
    (hb_le_one : (∑' n, 1 / b n) ≤ 1)
    {kern : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hkern : ∀ k, IsCovarianceKernel (kern k)) (hGP : ∀ k, IsGaussianProcess (f k) P)
    (hf_mean : ∀ k x, P[f k x] = 0) (hf_cov : ∀ k x y, cov[f k x, f k y; P] = kern k x y)
    (hlip : P {ω | ∀ k : Fin K, ∀ x ∈ X,
      |f k x ω - f k (proj x) ω| ≤ L * dist x (proj x)}ᶜ ≤ ENNReal.ofReal δ₁)
    {seq : ℕ → EuclideanSpace ℝ (Fin d)}
    (heval : ∀ x ∈ XGrid, ∃ m : ℕ, seq m = x)
    (hpd : ∀ n : ℕ, ∀ k : Fin K,
      (kernelGramMatrix (kern k) (fun i : Fin (n + 1) ↦ seq i)).PosDef)
    {ε : ℝ} (hε : L * h < ε) :
    1 - (δ₁ + δ₂ / 2) ≤ P.real {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
      linfObjDist (fun k ↦ f k x ω)
        (fun k ↦ gpPosteriorMean (kern k) (fun i : Fin (n + 1) ↦ seq i)
          (fun i ↦ f k (seq i) ω) 0 (proj x)) ≤ ε} := by
  have hpd' : ∀ n : ℕ, ∀ k : Fin K,
      (nuggetMatrix (kernelGramMatrix (kern k) (fun i : Fin (n + 1) ↦ seq i)) 0).PosDef := by
    intro n k; rw [nuggetMatrix_zero]; exact hpd n k
  have hrate : ∀ k : Fin K, ∀ x ∈ XGrid,
      Tendsto (fun n ↦ gridScaleFactor δ₂ K XGrid.card (b n) *
        √(gpPosteriorVar (kern k) (fun i : Fin (n + 1) ↦ seq i) 0 x)) atTop (𝓝 0) := by
    intro k x hx
    obtain ⟨m, rfl⟩ := heval x hx
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
    simp [gpPosteriorVar_at_site_zero (hpd n k) ⟨m, by omega⟩]
  exact prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge hK hGrid hproj_mem hproj_dist hL hh
    hδ₁ hδ₂0 hδ₂2 hδsum hb_pos hb_sum hb_le_one hkern hGP hf_mean hf_cov hlip le_rfl hpd' hrate hε

end EndToEndGPConvergence

/-! ### Pareto Frontier Stability Under Uniform `ℓ^∞` Approximation (Lines 525 & 745) -/

section ParetoStability

/-- **`2ε`-additive Pareto efficiency of surrogate Pareto optima**: if `‖f(x) - fHat(x)‖_∞ ≤ ε`
(`0 ≤ ε`) for every `x ∈ X`, and `xStar ∈ paretoSet X fHat` is Pareto optimal for the surrogate
objective `fHat`, then no point `x' ∈ X` Pareto-dominates `f(xStar) + 2ε · 1` under the true
objective `f`. -/
theorem not_paretoDominates_add_two_mul_of_mem_paretoSet {α : Type*} {K : ℕ}
    {X : Set α} {f fHat : α → Fin K → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hunif : ∀ x ∈ X, linfObjDist (f x) (fHat x) ≤ ε)
    {xStar : α} (hxStar : xStar ∈ paretoSet X fHat) :
    ∀ x' ∈ X, ¬ ParetoDominates (f x') (fun k ↦ f xStar k + 2 * ε) := by
  rcases mem_paretoSet_iff.mp hxStar with ⟨hxStarX, hnd⟩
  intro x' hx' ⟨hle, k₀, hlt⟩
  apply hnd x' hx'
  have herr_star := (linfObjDist_le_iff hε).mp (hunif xStar hxStarX)
  have herr_x' := (linfObjDist_le_iff hε).mp (hunif x' hx')
  refine ⟨fun k ↦ ?_, k₀, ?_⟩
  · have h1 := (abs_le.mp (herr_star k)).1
    have h2 := (abs_le.mp (herr_x' k)).2
    have h3 : f xStar k + 2 * ε ≤ f x' k := hle k
    linarith
  · have h1 := (abs_le.mp (herr_star k₀)).1
    have h2 := (abs_le.mp (herr_x' k₀)).2
    have h3 : f xStar k₀ + 2 * ε < f x' k₀ := hlt
    linarith

/-- **Objective image Hausdorff stability**: if `‖f(x) - fHat(x)‖_∞ ≤ ε` for all `x ∈ X`,
then the Hausdorff extended distance `Metric.hausdorffEDist (f '' X) (fHat '' X)` in `Fin K → ℝ`
is at most `ENNReal.ofReal ε`. -/
theorem hausdorffEDist_image_le_of_linf_le {α : Type*} {K : ℕ}
    {X : Set α} {f fHat : α → Fin K → ℝ} {ε : ℝ}
    (hunif : ∀ x ∈ X, linfObjDist (f x) (fHat x) ≤ ε) :
    Metric.hausdorffEDist (f '' X) (fHat '' X) ≤ ENNReal.ofReal ε := by
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fHat x, ⟨x, hx, rfl⟩, ?_⟩
    rw [edist_dist, dist_eq_norm, ← linfObjDist_def]
    exact ENNReal.ofReal_le_ofReal (hunif x hx)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    rw [edist_dist, dist_comm, dist_eq_norm, ← linfObjDist_def]
    exact ENNReal.ofReal_le_ofReal (hunif x hx)

/-- On any compact domain `X` with continuous objectives `f · k`, every point `x₀ ∈ X` is
componentwise dominated (`≤`) by a Pareto optimal point `x* ∈ paretoSet X f`. -/
theorem exists_mem_paretoSet_ge_of_isCompact {α : Type*} [TopologicalSpace α]
    {K : ℕ} {X : Set α} (hX : IsCompact X) {f : α → Fin K → ℝ}
    (hf : ∀ k : Fin K, ContinuousOn (fun x ↦ f x k) X) {x₀ : α} (hx₀ : x₀ ∈ X) :
    ∃ xStar ∈ paretoSet X f, f x₀ ≤ f xStar := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let T : Set X := {u : X | f x₀ ≤ f u.1}
  have hT_ne : T.Nonempty := ⟨⟨x₀, hx₀⟩, fun _ ↦ le_rfl⟩
  have hT_closed : IsClosed T := by
    have heq : T = ⋂ k : Fin K, {u : X | f x₀ k ≤ f u.1 k} := by
      ext u
      simp only [T, Set.mem_ofPred_eq, Set.mem_iInter, Pi.le_def]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_le continuous_const ?_
    exact (hf k).comp_continuous continuous_subtype_val fun u ↦ u.2
  have hsum_cont : ContinuousOn (fun u : X ↦ ∑ k : Fin K, f u.1 k) T := by
    have hcont : ∀ S : Finset (Fin K), Continuous (fun u : X ↦ ∑ k ∈ S, f u.1 k) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert k s hk ih =>
        have hk_cont : Continuous (fun u : X ↦ f u.1 k) :=
          (hf k).comp_continuous continuous_subtype_val fun u ↦ u.2
        have hsum_eq : (fun u : X ↦ ∑ j ∈ insert k s, f u.1 j) =
            fun u : X ↦ f u.1 k + ∑ j ∈ s, f u.1 j := by
          ext u; exact Finset.sum_insert hk
        rw [hsum_eq]
        exact hk_cont.add ih
    exact (hcont Finset.univ).continuousOn
  obtain ⟨uStar, huStarT, hmax⟩ := hT_closed.isCompact.exists_isMaxOn hT_ne hsum_cont
  refine ⟨uStar.1, ⟨uStar.2, ?_⟩, huStarT⟩
  intro x' hx' ⟨hle, k₀, hlt⟩
  have hu'T : (⟨x', hx'⟩ : X) ∈ T := fun k ↦ (huStarT k).trans (hle k)
  have hsum_le : ∑ k : Fin K, f x' k ≤ ∑ k : Fin K, f uStar.1 k := hmax hu'T
  have hsum_lt : ∑ k : Fin K, f uStar.1 k < ∑ k : Fin K, f x' k :=
    Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hlt⟩
  exact lt_irrefl _ (hsum_lt.trans_le hsum_le)

/-- **Dominated region identity on compact domains**: if `X` is compact and every objective `f · k`
is continuous on `X`, then the region dominated by the Pareto frontier `paretoFrontier X f` equals
the region dominated by the full objective image `f '' X`. -/
theorem dominatedRegion_paretoFrontier_eq_image_of_isCompact {α : Type*} [TopologicalSpace α]
    {K : ℕ} {X : Set α} (hX : IsCompact X) {f : α → Fin K → ℝ}
    (hf : ∀ k : Fin K, ContinuousOn (fun x ↦ f x k) X) (r : Fin K → ℝ) :
    dominatedRegion (paretoFrontier X f) r = dominatedRegion (f '' X) r := by
  apply Set.Subset.antisymm
  · exact dominatedRegion_mono (Set.image_mono (paretoSet_subset X f)) r
  · intro z hz
    rcases mem_dominatedRegion_iff.mp hz with ⟨_, ⟨x₀, hx₀, rfl⟩, hrz, hzx₀⟩
    obtain ⟨xStar, hxStar, hle⟩ := exists_mem_paretoSet_ge_of_isCompact hX hf hx₀
    exact mem_dominatedRegion_iff.mpr ⟨f xStar, ⟨xStar, hxStar, rfl⟩, hrz, hzx₀.trans hle⟩

/-- **Dominated region stability under uniform `ℓ^∞` approximation**: if `X` is compact, every true
objective `f · k` is continuous on `X`, and `‖f(x) - fHat(x)‖_∞ ≤ ε` (`0 ≤ ε`) on `X`, then for
every `z ∈ dominatedRegion (paretoFrontier X fHat) r`, the shifted point `z - ε • 1` belongs to
`dominatedRegion (paretoFrontier X f) (r - ε • 1)`. -/
theorem dominatedRegion_paretoFrontier_subset_shift {α : Type*} [TopologicalSpace α]
    {K : ℕ} {X : Set α} (hX : IsCompact X) {f fHat : α → Fin K → ℝ}
    (hf : ∀ k : Fin K, ContinuousOn (fun x ↦ f x k) X) {ε : ℝ} (hε : 0 ≤ ε)
    (hunif : ∀ x ∈ X, linfObjDist (f x) (fHat x) ≤ ε) (r : Fin K → ℝ)
    {z : Fin K → ℝ} (hz : z ∈ dominatedRegion (paretoFrontier X fHat) r) :
    (fun k ↦ z k - ε) ∈ dominatedRegion (paretoFrontier X f) (fun k ↦ r k - ε) := by
  rw [dominatedRegion_paretoFrontier_eq_image_of_isCompact hX hf]
  rcases mem_dominatedRegion_iff.mp hz with ⟨_, ⟨x, hxP, rfl⟩, hrz, hzf⟩
  have hxX : x ∈ X := paretoSet_subset X fHat hxP
  have herr := (linfObjDist_le_iff hε).mp (hunif x hxX)
  refine mem_dominatedRegion_iff.mpr ⟨f x, ⟨x, hxX, rfl⟩, fun k ↦ sub_le_sub_right (hrz k) ε,
    fun k ↦ ?_⟩
  have h1 := (abs_le.mp (herr k)).1
  have h2 := hzf k
  linarith

end ParetoStability

end Papers.arxiv_2310_15788
