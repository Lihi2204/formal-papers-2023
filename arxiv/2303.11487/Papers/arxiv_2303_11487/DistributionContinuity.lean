module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import Papers.arxiv_2303_11487.Defs
public import Papers.arxiv_2303_11487.WassersteinBridge

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality

/-!
# Continuity of Distribution Measures with Respect to the Mean Orbital Pseudometric

Formalizes the relationship between the finite-horizon mean orbital pseudometric $\bar{E}_n$,
the mean orbital pseudometric $\bar{E}$, the $1$-Wasserstein metric $W_1$, the Lévy--Prokhorov
metric $\rho$, and the Hausdorff distance $\rho_H$ on distribution-measure sets $\hat{\omega}_T(x)$
for dynamical systems on compact metric Borel spaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11487.meanOrbitalDistN_eq_wassersteinOneDist_occupationMeasure`,
  `Papers.arxiv_2303_11487.meanOrbitalDistN_succ_eq_wassersteinOneDist_occupationProbMeasure`:
  identification of $\bar{E}_n(x, y)$ with the $1$-Wasserstein distance between empirical
  occupation measures.
* `Papers.arxiv_2303_11487.exists_meanOrbitalDistN_lt_of_levyProkhorovDist_lt`,
  `Papers.arxiv_2303_11487.exists_meanOrbitalDistN_succ_lt_of_levyProkhorovDist_lt`,
  `Papers.arxiv_2303_11487.exists_levyProkhorovDist_lt_of_meanOrbitalDistN_lt`,
  `Papers.arxiv_2303_11487.exists_levyProkhorovDist_lt_of_meanOrbitalDistN_succ_lt`:
  uniform equivalence between $\bar{E}_n$ and the Lévy--Prokhorov distance on empirical occupation
  measures.
* `Papers.arxiv_2303_11487.exists_eventually_levyProkhorovDist_lt_of_meanOrbitalDist_lt`,
  `Papers.arxiv_2303_11487.exists_eventually_levyProkhorovDist_occ_lt_of_meanOrbitalDist_lt`:
  eventual Lévy--Prokhorov closeness of empirical occupation measures controlled by $\bar{E}$.
* `Papers.arxiv_2303_11487.uniformContinuous_distributionMeasuresCompacts_meanOrbitalDist`,
  `Papers.arxiv_2303_11487.distributionMeasures_subset_measurePreserving`:
  uniform continuity of $x \mapsto \hat{\omega}_T(x)$ with respect to $\bar{E}$ and the Hausdorff
  metric induced by the Lévy--Prokhorov metric, together with $T$-invariance of distribution
  measures when $T$ is continuous.
* `Papers.arxiv_2303_11487.distributionMeasuresCompacts_eq_of_meanOrbitalDist_eq_zero`,
  `Papers.arxiv_2303_11487.distributionMeasures_eq_of_meanOrbitalDist_eq_zero`:
  equality of distribution-measure sets at $\bar{E}$-distance zero.
* `Papers.arxiv_2303_11487.exists_meanOrbitalDist_le_of_isGenericPoint_of_dist_lt`,
  `Papers.arxiv_2303_11487.exists_dist_lt_imp_meanOrbitalDist_le_of_isGenericPoint`,
  `Papers.arxiv_2303_11487.distributionMeasures_eq_iff_meanOrbitalDist_eq_zero_of_isGenericPoint`:
  inverse Hausdorff continuity and $\bar{E}$-distance zero equivalence at generic points.
* `Papers.arxiv_2303_11487.isUniquelyErgodic_iff_forall_meanOrbitalDist_eq_zero`:
  characterization of unique ergodicity via vanishing $\bar{E}$-diameter.
* `Papers.arxiv_2303_11487.tendsto_meanOrbitalDistN_wassersteinOneDist_of_isGenericPoint`,
  `Papers.arxiv_2303_11487.tendsto_meanOrbitalDist_zero_iff_tendsto_wassersteinOneDist`:
  limiting identification $\bar{E}(x, y) = W_1(\mu, \nu)$ at generic points and convergence
  criterion for sequences of generic points.

## Source correspondence

* `main.tex` (`arXiv:2303.11487v1`, Section 3):
  * `\label{lem:En=Wasser}`, `\label{eq:En=Wasser}`:
    `Papers.arxiv_2303_11487.meanOrbitalDistN_eq_wassersteinOneDist_occupationMeasure`,
    `Papers.arxiv_2303_11487.meanOrbitalDistN_succ_eq_wassersteinOneDist_occupationProbMeasure`.
  * `\label{fn}`, `\label{cor:En-Wasser}`:
    `Papers.arxiv_2303_11487.exists_meanOrbitalDistN_lt_of_levyProkhorovDist_lt`,
    `Papers.arxiv_2303_11487.exists_meanOrbitalDistN_succ_lt_of_levyProkhorovDist_lt`,
    `Papers.arxiv_2303_11487.exists_levyProkhorovDist_lt_of_meanOrbitalDistN_lt`,
    `Papers.arxiv_2303_11487.exists_levyProkhorovDist_lt_of_meanOrbitalDistN_succ_lt`.
  * `\label{lemma:2}`:
    `Papers.arxiv_2303_11487.exists_eventually_levyProkhorovDist_lt_of_meanOrbitalDist_lt`,
    `Papers.arxiv_2303_11487.exists_eventually_levyProkhorovDist_occ_lt_of_meanOrbitalDist_lt`.
  * `\label{theorem:1}`:
    `Papers.arxiv_2303_11487.uniformContinuous_distributionMeasuresCompacts_meanOrbitalDist`,
    `Papers.arxiv_2303_11487.distributionMeasures_subset_measurePreserving`.
  * `\label{cor:fbar-0}`:
    `Papers.arxiv_2303_11487.distributionMeasuresCompacts_eq_of_meanOrbitalDist_eq_zero`,
    `Papers.arxiv_2303_11487.distributionMeasures_eq_of_meanOrbitalDist_eq_zero`.
  * `\label{thm1}`:
    `Papers.arxiv_2303_11487.exists_meanOrbitalDist_le_of_isGenericPoint_of_dist_lt`,
    `Papers.arxiv_2303_11487.exists_dist_lt_imp_meanOrbitalDist_le_of_isGenericPoint`.
  * `\label{cor:fbar0}`:
    `distributionMeasures_eq_iff_meanOrbitalDist_eq_zero_of_isGenericPoint`.
  * `\label{cor:uniquely-erogdic}`:
    `Papers.arxiv_2303_11487.isUniquelyErgodic_iff_forall_meanOrbitalDist_eq_zero`.
  * `\label{cor:erg}`:
    `Papers.arxiv_2303_11487.tendsto_meanOrbitalDistN_wassersteinOneDist_of_isGenericPoint`,
    `Papers.arxiv_2303_11487.tendsto_meanOrbitalDist_zero_iff_tendsto_wassersteinOneDist`.

## Formalization Notes

* Section 3 states that each $\bar{E}_n$ is a continuous metric on $X$. For $n \ge 2$, $\bar{E}_n$
  is only a continuous pseudometric, as witnessed by
  `Papers.arxiv_2303_11487.meanOrbitalDistN_bool_not_two_eq_zero` in
  `Papers.arxiv_2303_11487.Defs`.
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology ENNReal

section DistributionContinuity

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### Identification of $\bar{E}_n$ with $W_1$ and Lévy--Prokhorov Uniform Equivalence -/

/-- Identification of the finite-horizon mean orbital distance $\bar{E}_n(x, y)$ with the
$1$-Wasserstein distance between empirical occupation measures. -/
theorem meanOrbitalDistN_eq_wassersteinOneDist_occupationMeasure
    (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalDistN T n x y =
      wassersteinOneDist (occupationMeasure (fun j ↦ T^[j] x) n)
        (occupationMeasure (fun j ↦ T^[j] y) n) := by
  cases n with
  | zero =>
    rw [meanOrbitalDistN_zero, occupationMeasure_zero, occupationMeasure_zero,
      wassersteinOneDist_self]
  | succ k =>
    rw [wassersteinOneDist_occupationMeasure_eq_sInf_perm (Nat.succ_pos k),
      meanOrbitalDistN_def, ite_eq_right (fun h ↦ (Nat.succ_ne_zero k h).elim)]

/-- Bundled-probability-measure form of the $W_1$ empirical occupation identity at horizon
`n + 1`. -/
theorem meanOrbitalDistN_succ_eq_wassersteinOneDist_occupationProbMeasure
    (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalDistN T (n + 1) x y =
      wassersteinOneDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) := by
  rw [coe_occupationProbMeasure, coe_occupationProbMeasure]
  exact meanOrbitalDistN_eq_wassersteinOneDist_occupationMeasure T (n + 1) x y

/-- Uniform control of $\bar{E}_{n+1}$ by the Lévy--Prokhorov distance between bundled empirical
occupation probability measures. -/
theorem exists_meanOrbitalDistN_succ_lt_of_levyProkhorovDist_lt (T : X → X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : X) (n : ℕ),
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) < δ →
        meanOrbitalDistN T (n + 1) x y < ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_wassersteinOneDist_lt_of_levyProkhorovDist_lt (X := X) hε
  refine ⟨δ, hδ, fun x y n hLP ↦ ?_⟩
  rw [meanOrbitalDistN_succ_eq_wassersteinOneDist_occupationProbMeasure]
  exact hδ_imp _ _ hLP

/-- Uniform control of $\bar{E}_n$ by the Lévy--Prokhorov distance between empirical occupation
measures across all horizons `n : ℕ`. -/
theorem exists_meanOrbitalDistN_lt_of_levyProkhorovDist_lt (T : X → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : X) (n : ℕ),
      levyProkhorovDist (occupationMeasure (fun j ↦ T^[j] x) n)
        (occupationMeasure (fun j ↦ T^[j] y) n) < δ →
        meanOrbitalDistN T n x y < ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_meanOrbitalDistN_succ_lt_of_levyProkhorovDist_lt T hε
  refine ⟨δ, hδ, fun x y n hLP ↦ ?_⟩
  cases n with
  | zero => simpa only [meanOrbitalDistN_zero] using hε
  | succ k =>
    rw [← coe_occupationProbMeasure, ← coe_occupationProbMeasure] at hLP
    exact hδ_imp x y k hLP

/-- Uniform control of the Lévy--Prokhorov distance between bundled empirical occupation probability
measures by $\bar{E}_{n+1}$. -/
theorem exists_levyProkhorovDist_lt_of_meanOrbitalDistN_succ_lt (T : X → X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : X) (n : ℕ),
      meanOrbitalDistN T (n + 1) x y < δ →
        levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
          (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) < ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_levyProkhorovDist_lt_of_wassersteinOneDist_lt (X := X) hε
  refine ⟨δ, hδ, fun x y n hEn ↦ ?_⟩
  rw [meanOrbitalDistN_succ_eq_wassersteinOneDist_occupationProbMeasure] at hEn
  exact hδ_imp _ _ hEn

/-- Uniform control of the Lévy--Prokhorov distance between empirical occupation measures by
$\bar{E}_n$ across all horizons `n : ℕ`. -/
theorem exists_levyProkhorovDist_lt_of_meanOrbitalDistN_lt (T : X → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : X) (n : ℕ),
      meanOrbitalDistN T n x y < δ →
        levyProkhorovDist (occupationMeasure (fun j ↦ T^[j] x) n)
          (occupationMeasure (fun j ↦ T^[j] y) n) < ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_levyProkhorovDist_lt_of_meanOrbitalDistN_succ_lt T hε
  refine ⟨δ, hδ, fun x y n hEn ↦ ?_⟩
  cases n with
  | zero => simpa only [occupationMeasure_zero, levyProkhorovDist_self] using hε
  | succ k =>
    rw [← coe_occupationProbMeasure, ← coe_occupationProbMeasure]
    exact hδ_imp x y k hEn

/-- Small $\bar{E}$-distance implies eventual Lévy--Prokhorov closeness of empirical occupation
measures `occupationMeasure`. -/
theorem exists_eventually_levyProkhorovDist_occ_lt_of_meanOrbitalDist_lt
    (T : X → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, meanOrbitalDist T x y < δ →
      ∀ᶠ n in atTop,
        levyProkhorovDist (occupationMeasure (fun j ↦ T^[j] x) n)
          (occupationMeasure (fun j ↦ T^[j] y) n) < ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_levyProkhorovDist_lt_of_meanOrbitalDistN_lt T hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ meanOrbitalDistN T n x y) :=
    isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun n ↦ meanOrbitalDistN_le_diam T n x y⟩
  rw [meanOrbitalDist_def] at hxy
  exact (eventually_lt_of_limsup_lt hxy hbdd).mono fun n hn ↦ hδ_imp x y n hn

/-- Small $\bar{E}$-distance implies eventual Lévy--Prokhorov closeness of bundled empirical
occupation probability measures `occupationProbMeasure`. -/
theorem exists_eventually_levyProkhorovDist_lt_of_meanOrbitalDist_lt
    (T : X → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, meanOrbitalDist T x y < δ →
      ∀ᶠ n in atTop,
        levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X)
          (occupationProbMeasure (fun j ↦ T^[j] y) n : Measure X) < ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ :=
    exists_eventually_levyProkhorovDist_occ_lt_of_meanOrbitalDist_lt T hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ_imp x y hxy)
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
    simpa only [coe_occupationProbMeasure] using hN (n + 1) (by omega)⟩

/-! ### Uniform Continuity of Distribution Measures and Generic-Point Equivalence -/

private lemma exists_mem_distributionMeasures_levyProkhorovDist_le
    {T : X → X} {a b : X} {ε : ℝ} (hε : 0 < ε)
    (hevent : ∀ᶠ n in atTop,
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] a) n : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] b) n : Measure X) < ε / 6)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ distributionMeasures T a) :
    ∃ ν ∈ distributionMeasures T b,
      levyProkhorovDist (μ : Measure X) (ν : Measure X) ≤ ε / 2 := by
  obtain ⟨φ, hφ, hφ_lim⟩ := mem_distributionMeasures_iff_exists_strictMono.mp hμ
  obtain ⟨ν, ψ, hψ, hψ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] b) (φ k))
  have hν_mem : ν ∈ distributionMeasures T b :=
    mem_distributionMeasures_iff_exists_strictMono.mpr ⟨φ ∘ ψ, hφ.comp hψ, hψ_lim⟩
  have hμ_sub : Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k))) atTop
      (𝓝 μ) :=
    hφ_lim.comp hψ.tendsto_atTop
  have hLP_a : Tendsto (fun k ↦
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X)
        (μ : Measure X)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr hμ_sub
  have hLP_b : Tendsto (fun k ↦
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] b) (φ (ψ k)) : Measure X)
        (ν : Measure X)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr hψ_lim
  have hLP_ab : ∀ᶠ k in atTop,
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X)
        (occupationProbMeasure (fun j ↦ T^[j] b) (φ (ψ k)) : Measure X) < ε / 6 :=
    (hφ.comp hψ).tendsto_atTop.eventually hevent
  have hsixth : 0 < ε / 6 := by positivity
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    ((hLP_a.eventually (Iio_mem_nhds hsixth)).and
      ((hLP_b.eventually (Iio_mem_nhds hsixth)).and hLP_ab)).exists
  refine ⟨ν, hν_mem, ?_⟩
  have ht1 := levyProkhorovDist_triangle (μ : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X) (ν : Measure X)
  have ht2 := levyProkhorovDist_triangle
    (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] b) (φ (ψ k)) : Measure X) (ν : Measure X)
  rw [levyProkhorovDist_comm (μ : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] a) (φ (ψ k)) : Measure X)] at ht1
  linarith

/-- Uniform continuity of `x ↦ distributionMeasuresCompacts T x` from `(X, meanOrbitalDist T)`
into `NonemptyCompacts (LevyProkhorov (ProbabilityMeasure X))` equipped with the Hausdorff metric
induced by the Lévy--Prokhorov metric. -/
theorem uniformContinuous_distributionMeasuresCompacts_meanOrbitalDist
    (T : X → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, meanOrbitalDist T x y < δ →
      dist (distributionMeasuresCompacts T x) (distributionMeasuresCompacts T y) < ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ :=
    exists_eventually_levyProkhorovDist_lt_of_meanOrbitalDist_lt T (by positivity : 0 < ε / 6)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hxy' : meanOrbitalDist T y x < δ := by rwa [meanOrbitalDist_comm]
  rw [dist_distributionMeasuresCompacts_eq]
  refine (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨ν, hν, hdist⟩ :=
      exists_mem_distributionMeasures_levyProkhorovDist_le hε (hδ_imp x y hxy) hμ
    refine ⟨LevyProkhorov.ofMeasure ν, ⟨ν, hν, rfl⟩, ?_⟩
    rwa [LevyProkhorov.dist_probabilityMeasure_def]
  · rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨μ, hμ, hdist⟩ :=
      exists_mem_distributionMeasures_levyProkhorovDist_le hε (hδ_imp y x hxy') hν
    refine ⟨LevyProkhorov.ofMeasure μ, ⟨μ, hμ, rfl⟩, ?_⟩
    rwa [LevyProkhorov.dist_probabilityMeasure_def]

/-- When `T : X → X` is continuous on a compact metric Borel space, every distribution measure of
`x` is `T`-invariant. -/
theorem distributionMeasures_subset_measurePreserving {T : X → X} (hT : Continuous T) (x : X) :
    distributionMeasures T x ⊆ {μ | MeasurePreserving T (μ : Measure X) (μ : Measure X)} :=
  fun _ hμ ↦ measurePreserving_of_mem_distributionMeasures hT hμ

/-- Points at `meanOrbitalDist` zero have identical `distributionMeasuresCompacts`. -/
theorem distributionMeasuresCompacts_eq_of_meanOrbitalDist_eq_zero
    {T : X → X} {x y : X} (h : meanOrbitalDist T x y = 0) :
    distributionMeasuresCompacts T x = distributionMeasuresCompacts T y := by
  refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
  obtain ⟨δ, hδ, hδ_imp⟩ := uniformContinuous_distributionMeasuresCompacts_meanOrbitalDist T hε
  rw [zero_add]
  exact (hδ_imp x y (h.trans_lt hδ)).le

/-- Points at `meanOrbitalDist` zero have identical distribution-measure sets
`distributionMeasures`. -/
theorem distributionMeasures_eq_of_meanOrbitalDist_eq_zero
    {T : X → X} {x y : X} (h : meanOrbitalDist T x y = 0) :
    distributionMeasures T x = distributionMeasures T y := by
  have heq := congrArg (fun K : NonemptyCompacts (LevyProkhorov (ProbabilityMeasure X)) ↦
      (K : Set (LevyProkhorov (ProbabilityMeasure X))))
    (distributionMeasuresCompacts_eq_of_meanOrbitalDist_eq_zero h)
  simp only [coe_distributionMeasuresCompacts] at heq
  exact Set.image_injective.mpr (fun _ _ hab ↦ congrArg LevyProkhorov.toMeasure hab) heq

private lemma exists_mem_distributionMeasures_levyProkhorovDist_lt_of_dist_lt
    {T : X → X} {x y : X} {δ : ℝ}
    (hdist : dist (distributionMeasuresCompacts T x) (distributionMeasuresCompacts T y) < δ)
    {ν : ProbabilityMeasure X} (hν : ν ∈ distributionMeasures T y) :
    ∃ μ ∈ distributionMeasures T x,
      levyProkhorovDist (μ : Measure X) (ν : Measure X) < δ := by
  rw [dist_distributionMeasuresCompacts_eq] at hdist
  have hx_ne : (LevyProkhorov.ofMeasure '' distributionMeasures T x).Nonempty :=
    (distributionMeasures_nonempty T x).image _
  have hy_ne : (LevyProkhorov.ofMeasure '' distributionMeasures T y).Nonempty :=
    (distributionMeasures_nonempty T y).image _
  have hx_bdd : Bornology.IsBounded (LevyProkhorov.ofMeasure '' distributionMeasures T x) :=
    ((isCompact_distributionMeasures T x).image
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure).isBounded
  have hy_bdd : Bornology.IsBounded (LevyProkhorov.ofMeasure '' distributionMeasures T y) :=
    ((isCompact_distributionMeasures T y).image
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure).isBounded
  have hfin : Metric.hausdorffEDist
      (LevyProkhorov.ofMeasure '' distributionMeasures T x)
      (LevyProkhorov.ofMeasure '' distributionMeasures T y) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hx_ne hy_ne hx_bdd hy_bdd
  have hmem : LevyProkhorov.ofMeasure ν ∈ LevyProkhorov.ofMeasure '' distributionMeasures T y :=
    ⟨ν, hν, rfl⟩
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hμν⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' hmem hdist hfin
  rw [LevyProkhorov.dist_probabilityMeasure_def] at hμν
  exact ⟨μ, hμ, hμν⟩

/-- Uniform inverse continuity of `x ↦ distributionMeasuresCompacts T x` at generic points:
given `ε > 0`, there is `δ > 0` (independent of `x, y`) such that whenever `x` is generic and
`dist (distributionMeasuresCompacts T x) (distributionMeasuresCompacts T y) < δ`, one has
`meanOrbitalDist T x y ≤ ε`. -/
theorem exists_meanOrbitalDist_le_of_isGenericPoint_of_dist_lt (T : X → X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, (∃ μ : ProbabilityMeasure X, IsGenericPoint T x μ) →
      dist (distributionMeasuresCompacts T x) (distributionMeasuresCompacts T y) < δ →
        meanOrbitalDist T x y ≤ ε := by
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_meanOrbitalDistN_lt_of_levyProkhorovDist_lt T hε
  refine ⟨δ, hδ, fun x y ⟨μ, hx⟩ hdist ↦ ?_⟩
  by_contra! hlt
  rw [meanOrbitalDist_def] at hlt
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ meanOrbitalDistN T n x y) :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n ↦ meanOrbitalDistN_nonneg T n x y)
  obtain ⟨φ, hφ, hφ_gt⟩ := extraction_of_frequently_atTop
    ((frequently_lt_of_lt_limsup hcob hlt).and_eventually (eventually_ge_atTop 1))
  let ψ : ℕ → ℕ := fun k ↦ φ k - 1
  have hψ : StrictMono ψ := fun i j hij ↦ by
    have hi := (hφ_gt i).2; have hj := (hφ_gt j).2; have hlt' := hφ hij; dsimp [ψ]; omega
  obtain ⟨ν, ι, hι, hν_lim⟩ :=
    CompactSpace.tendsto_subseq (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] y) (ψ k))
  have hν_mem : ν ∈ distributionMeasures T y :=
    mem_distributionMeasures_iff_exists_strictMono.mpr ⟨ψ ∘ ι, hψ.comp hι, hν_lim⟩
  obtain ⟨μ', hμ', hμν⟩ :=
    exists_mem_distributionMeasures_levyProkhorovDist_lt_of_dist_lt hdist hν_mem
  have hμ_eq : μ' = μ := by
    rw [isGenericPoint_iff_distributionMeasures_eq_singleton.mp hx] at hμ'
    exact Set.mem_singleton_iff.mp hμ'
  rw [hμ_eq] at hμν
  set r : ℝ := (δ - levyProkhorovDist (μ : Measure X) (ν : Measure X)) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hμν)
  have hLP_x : Tendsto (fun k ↦
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] x) (ψ (ι k)) : Measure X)
        (μ : Measure X)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr
      ((isGenericPoint_iff.mp hx).comp (hψ.comp hι).tendsto_atTop)
  have hLP_y : Tendsto (fun k ↦
      levyProkhorovDist (occupationProbMeasure (fun j ↦ T^[j] y) (ψ (ι k)) : Measure X)
        (ν : Measure X)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure.mpr hν_lim
  obtain ⟨k, hkx, hky⟩ :=
    ((hLP_x.eventually (Iio_mem_nhds hr)).and (hLP_y.eventually (Iio_mem_nhds hr))).exists
  have htri1 := levyProkhorovDist_triangle
    (occupationProbMeasure (fun j ↦ T^[j] x) (ψ (ι k)) : Measure X)
    (μ : Measure X) (occupationProbMeasure (fun j ↦ T^[j] y) (ψ (ι k)) : Measure X)
  have htri2 := levyProkhorovDist_triangle (μ : Measure X) (ν : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] y) (ψ (ι k)) : Measure X)
  rw [levyProkhorovDist_comm (ν : Measure X)
    (occupationProbMeasure (fun j ↦ T^[j] y) (ψ (ι k)) : Measure X)] at htri2
  have hLP_xy : levyProkhorovDist
      (occupationMeasure (fun j ↦ T^[j] x) (φ (ι k)))
      (occupationMeasure (fun j ↦ T^[j] y) (φ (ι k))) < δ := by
    have hsucc : ψ (ι k) + 1 = φ (ι k) := Nat.sub_add_cancel (hφ_gt (ι k)).2
    have hr_sum : r + levyProkhorovDist (μ : Measure X) (ν : Measure X) + r = δ := by
      dsimp only [r]; ring
    rw [← hsucc, ← coe_occupationProbMeasure, ← coe_occupationProbMeasure]
    linarith
  exact lt_asymm (hφ_gt (ι k)).1 (hδ_imp x y (φ (ι k)) hLP_xy)

/-- Pointwise inverse Hausdorff continuity at a generic point `x`. -/
theorem exists_dist_lt_imp_meanOrbitalDist_le_of_isGenericPoint
    {T : X → X} {x : X} (hx : ∃ μ : ProbabilityMeasure X, IsGenericPoint T x μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : X,
      dist (distributionMeasuresCompacts T x) (distributionMeasuresCompacts T y) < δ →
        meanOrbitalDist T x y ≤ ε :=
  let ⟨δ, hδ, h⟩ := exists_meanOrbitalDist_le_of_isGenericPoint_of_dist_lt T hε
  ⟨δ, hδ, fun y hxy ↦ h x y hx hxy⟩

/-- If `x` is generic, then `distributionMeasures T x = distributionMeasures T y` holds if and
only if `meanOrbitalDist T x y = 0`. -/
theorem distributionMeasures_eq_iff_meanOrbitalDist_eq_zero_of_isGenericPoint
    {T : X → X} {x y : X} (hx : ∃ μ : ProbabilityMeasure X, IsGenericPoint T x μ) :
    distributionMeasures T x = distributionMeasures T y ↔ meanOrbitalDist T x y = 0 := by
  refine ⟨fun heq ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (meanOrbitalDist_nonneg T x y), distributionMeasures_eq_of_meanOrbitalDist_eq_zero⟩
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_dist_lt_imp_meanOrbitalDist_le_of_isGenericPoint hx hε
  have hcomp_eq : distributionMeasuresCompacts T x = distributionMeasuresCompacts T y := by
    ext p
    simp only [coe_distributionMeasuresCompacts, heq]
  rw [zero_add]
  exact hδ_imp y (by simpa [hcomp_eq] using hδ)

/-! ### Unique Ergodicity and Wasserstein Convergence at Generic Points -/

/-- A continuous map `T : X → X` on a nonempty compact metric Borel space is uniquely ergodic if
and only if `meanOrbitalDist T x y = 0` for all `x, y : X`. -/
theorem isUniquelyErgodic_iff_forall_meanOrbitalDist_eq_zero [Nonempty X]
    {T : X → X} (hT : Continuous T) :
    IsUniquelyErgodic T ↔ ∀ x y : X, meanOrbitalDist T x y = 0 := by
  constructor
  · intro hUE x y
    let μ₀ : ProbabilityMeasure X :=
      ⟨hUE.uniqueErgodicMeasure, hUE.isProbabilityMeasure_uniqueErgodicMeasure⟩
    have hgen : ∀ z : X, IsGenericPoint T z μ₀ := fun z ↦ by
      rw [isGenericPoint_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have htf :=
        (hUE.tendstoUniformly_birkhoffAverage_integral hT f.toContinuousMap).tendsto_at z
      have hshift : Tendsto (fun n ↦ birkhoffAverage ℝ T f.toContinuousMap (n + 1) z) atTop
          (𝓝 (∫ w, f w ∂(μ₀ : Measure X))) :=
        (tendsto_add_atTop_iff_nat 1).mpr htf
      refine hshift.congr fun n ↦ ?_
      rw [coe_occupationProbMeasure]
      simpa only [id_eq, Function.comp_id, BoundedContinuousFunction.coe_toContinuousMap] using
        (integral_occupationMeasure_orbit_eq_birkhoffAverage T id z (n + 1)
          f.continuous.stronglyMeasurable).symm
    have hsing : distributionMeasures T x = distributionMeasures T y := by
      rw [isGenericPoint_iff_distributionMeasures_eq_singleton.mp (hgen x),
        isGenericPoint_iff_distributionMeasures_eq_singleton.mp (hgen y)]
    exact (distributionMeasures_eq_iff_meanOrbitalDist_eq_zero_of_isGenericPoint
      ⟨μ₀, hgen x⟩).mp hsing
  · intro hzero
    obtain ⟨μ₀_meas, hErg, -, hprob⟩ :=
      MeasureTheory.exists_ergodic_regular_isProbabilityMeasure ⟨T, hT⟩
    let μ₀ : ProbabilityMeasure X := ⟨μ₀_meas, hprob⟩
    have hae : ∀ᵐ x ∂(μ₀ : Measure X), IsGenericPoint T x μ₀ :=
      ae_isGenericPoint_of_ergodic hErg
    obtain ⟨x₀, hx₀⟩ := hae.exists
    have hgen : ∀ x : X, IsGenericPoint T x μ₀ := fun x ↦ by
      rw [isGenericPoint_iff_distributionMeasures_eq_singleton,
        ← distributionMeasures_eq_of_meanOrbitalDist_eq_zero (hzero x₀ x)]
      exact isGenericPoint_iff_distributionMeasures_eq_singleton.mp hx₀
    refine (MeasureTheory.isUniquelyErgodic_iff_forall_tendsto_birkhoffAverage hT).mpr fun f ↦ ?_
    refine ⟨∫ w, f w ∂(μ₀ : Measure X), fun x ↦ ?_⟩
    have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (isGenericPoint_iff.mp (hgen x)) (BoundedContinuousFunction.mkOfCompact f)
    refine (tendsto_add_atTop_iff_nat 1).mp (hint.congr fun n ↦ ?_)
    rw [coe_occupationProbMeasure]
    simpa only [id_eq, Function.comp_id, BoundedContinuousFunction.mkOfCompact_apply] using
      integral_occupationMeasure_orbit_eq_birkhoffAverage T id x (n + 1)
        f.continuous.stronglyMeasurable

/-- If `x` and `y` are generic for probability measures `μ` and `ν`, then
`meanOrbitalDistN T n x y → wassersteinOneDist (μ : Measure X) (ν : Measure X)` and
`meanOrbitalDist T x y = wassersteinOneDist (μ : Measure X) (ν : Measure X)`. -/
theorem tendsto_meanOrbitalDistN_wassersteinOneDist_of_isGenericPoint
    {T : X → X} {x y : X} {μ ν : ProbabilityMeasure X}
    (hx : IsGenericPoint T x μ) (hy : IsGenericPoint T y ν) :
    Tendsto (fun n ↦ meanOrbitalDistN T n x y) atTop
        (𝓝 (wassersteinOneDist (μ : Measure X) (ν : Measure X))) ∧
      meanOrbitalDist T x y = wassersteinOneDist (μ : Measure X) (ν : Measure X) := by
  have hprod : Tendsto
      (fun n ↦ (occupationProbMeasure (fun j ↦ T^[j] x) n,
        occupationProbMeasure (fun j ↦ T^[j] y) n)) atTop (𝓝 (μ, ν)) :=
    (isGenericPoint_iff.mp hx).prodMk_nhds (isGenericPoint_iff.mp hy)
  have hW : Tendsto (fun n ↦ meanOrbitalDistN T (n + 1) x y) atTop
      (𝓝 (wassersteinOneDist (μ : Measure X) (ν : Measure X))) :=
    ((continuous_wassersteinOneDist.tendsto (μ, ν)).comp hprod).congr fun n ↦
      (meanOrbitalDistN_succ_eq_wassersteinOneDist_occupationProbMeasure T n x y).symm
  have hlim : Tendsto (fun n ↦ meanOrbitalDistN T n x y) atTop
      (𝓝 (wassersteinOneDist (μ : Measure X) (ν : Measure X))) :=
    (tendsto_add_atTop_iff_nat 1).mp hW
  exact ⟨hlim, by rw [meanOrbitalDist_def, hlim.limsup_eq]⟩

/-- For a continuous map `T : X → X` and a sequence of generic points `xₙ` for `μₙ`,
`meanOrbitalDist T (xₙ n) x → 0` if and only if `x` is generic for some `T`-invariant probability
measure `μ` such that `wassersteinOneDist (μₙ n : Measure X) (μ : Measure X) → 0`. -/
theorem tendsto_meanOrbitalDist_zero_iff_tendsto_wassersteinOneDist
    {T : X → X} (hT : Continuous T) {μₙ : ℕ → ProbabilityMeasure X} {xₙ : ℕ → X}
    (hxₙ : ∀ n, IsGenericPoint T (xₙ n) (μₙ n)) (x : X) :
    Tendsto (fun n ↦ meanOrbitalDist T (xₙ n) x) atTop (𝓝 0) ↔
      ∃ μ : ProbabilityMeasure X,
        MeasurePreserving T (μ : Measure X) (μ : Measure X) ∧
          IsGenericPoint T x μ ∧
          Tendsto (fun n ↦ wassersteinOneDist (μₙ n : Measure X) (μ : Measure X)) atTop (𝓝 0) := by
  constructor
  · intro hlim
    obtain ⟨μ, hμ_mem⟩ := distributionMeasures_nonempty T x
    have hμ_mp : MeasurePreserving T (μ : Measure X) (μ : Measure X) :=
      measurePreserving_of_mem_distributionMeasures hT hμ_mem
    have hsing : distributionMeasures T x = {μ} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hμ_mem, fun ν hν_mem ↦ ?_⟩
      have hdist0 : dist (LevyProkhorov.ofMeasure ν) (LevyProkhorov.ofMeasure μ) = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
        obtain ⟨δ, hδ, hδ_imp⟩ :=
          uniformContinuous_distributionMeasuresCompacts_meanOrbitalDist T (half_pos hε)
        obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hδ)).exists
        have hcomp_lt : dist (distributionMeasuresCompacts T (xₙ n))
            (distributionMeasuresCompacts T x) < ε / 2 := hδ_imp (xₙ n) x hn
        obtain ⟨η₁, hη₁, hη₁_dist⟩ :=
          exists_mem_distributionMeasures_levyProkhorovDist_lt_of_dist_lt hcomp_lt hν_mem
        obtain ⟨η₂, hη₂, hη₂_dist⟩ :=
          exists_mem_distributionMeasures_levyProkhorovDist_lt_of_dist_lt hcomp_lt hμ_mem
        have hsing_n := isGenericPoint_iff_distributionMeasures_eq_singleton.mp (hxₙ n)
        rw [hsing_n, Set.mem_singleton_iff] at hη₁ hη₂
        rw [hη₁] at hη₁_dist
        rw [hη₂] at hη₂_dist
        rw [LevyProkhorov.dist_probabilityMeasure_def, zero_add]
        dsimp only
        have htri := levyProkhorovDist_triangle (ν : Measure X) (μₙ n : Measure X) (μ : Measure X)
        rw [levyProkhorovDist_comm (ν : Measure X) (μₙ n : Measure X)] at htri
        linarith
      exact congrArg LevyProkhorov.toMeasure (eq_of_dist_eq_zero hdist0)
    have hμ_gen : IsGenericPoint T x μ :=
      isGenericPoint_iff_distributionMeasures_eq_singleton.mpr hsing
    refine ⟨μ, hμ_mp, hμ_gen, hlim.congr fun n ↦ ?_⟩
    exact (tendsto_meanOrbitalDistN_wassersteinOneDist_of_isGenericPoint (hxₙ n) hμ_gen).2
  · rintro ⟨μ, -, hμ_gen, hW_lim⟩
    exact hW_lim.congr fun n ↦
      (tendsto_meanOrbitalDistN_wassersteinOneDist_of_isGenericPoint (hxₙ n) hμ_gen).2.symm

end DistributionContinuity

end Papers.arxiv_2303_11487

end
