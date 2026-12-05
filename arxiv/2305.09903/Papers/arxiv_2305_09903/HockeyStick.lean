module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shahab Asoodeh and Mario Diaz,
"Privacy Loss of Noisy Stochastic Gradient Descent Might Converge Even for Non-Convex Losses",
arXiv:2305.09903 (v1), https://arxiv.org/abs/2305.09903.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2305.09903/README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Hockey-Stick Divergence, Contraction Coefficients, and Coupled Non-Linear DPI Recursion

This module formalizes the measure-theoretic differential privacy, hockey-stick divergence,
Markov kernel contraction coefficient, and coupled non-linear data-processing recursion
foundations of arXiv:2305.09903 (*Privacy Loss of Noisy Stochastic Gradient Descent Might
Converge Even for Non-Convex Losses* by Shahab Asoodeh and Mario Diaz):

1. **Hockey-Stick Divergence (`\label{def:HSDivergence}`) and Jordan Decomposition**
   (Section II.A, Definition 1, lines 153–158):
   the extended-nonnegative-real and real hockey-stick divergences `ennrealHockeyStickDiv` and
   `hockeyStickDiv` ($\mathsf{E}_\varepsilon(\mu \Vert \nu) =
   \sup_{A} [\mu(A) - e^\varepsilon \nu(A)]$),
   the signed measure $\mu - e^\varepsilon \nu$ (`signedDiffMeasure`), the equivalence with the
   Jordan decomposition positive-part total mass $\int \mathrm{d}(\mu - e^\varepsilon \nu)^+$
   (`toJordanDecomposition_posPart_real_univ_eq_hockeyStickDiv`), the Jordan balance identity
   $\mu + (\mu - e^\varepsilon \nu)^- = (\mu - e^\varepsilon \nu)^+ + e^\varepsilon \nu$
   (`measure_add_toJordanDecomposition_negPart_eq`), and the $\varepsilon = 0$ reduction to the
   probability-normalized total variation distance `tvDistProb`
   (`hockeyStickDiv_zero_eq_tvDistProb`).
2. **Data-Processing Inequality, Mixture Convexity, and Liu et al. Triangle Inequality**
   (Section II.B, line 170; Appendix B, lines 531–536, 572–577, 667–672, 703–711):
   Markov kernel data-processing inequality `hockeyStickDiv_comp_le`, deterministic pushforward
   data-processing inequality `hockeyStickDiv_map_le`, subadditivity and positive homogeneity
   (`hockeyStickDiv_add_le`, `hockeyStickDiv_smul`, `hockeyStickDiv_finset_sum_le`,
   `hockeyStickDiv_finset_sum_smul_le`), and Liu et al.'s triangle inequality
   (`hockeyStickDiv_add_le_hockeyStickDiv_add_exp_mul` and
   `hockeyStickDiv_le_tvDistProb_add_add_exp_mul_tvDistProb`, Eq. (26)).
3. **Neighboring Datasets and $(\varepsilon, \delta)$-Approximate Differential Privacy**
   (Section II.A, Definition 2, lines 160–162):
   characterization of the canonical `PaperLib` predicates `InformationTheory.AdjacentDatasets`,
   `InformationTheory.IsApproxIndistinguishable`, and `InformationTheory.IsDifferentiallyPrivate`
   in terms of `hockeyStickDiv` (`isApproxIndistinguishable_iff_hockeyStickDiv_le`,
   `isDifferentiallyPrivate_iff_hockeyStickDiv_le`).
4. **Contraction Coefficients (`\label{Eq:SDPI_HSDivergence}`) and Asoodeh et al. Theorem 2**
   (Section II.B, lines 170–179):
   the hockey-stick contraction coefficient `contractionCoeff` (Eq. (6)), the pairwise contraction
   coefficient `pairwiseContractionCoeff`, the input-constrained strong data-processing inequality
   `hockeyStickDiv_comp_le_of_pairwise_le`, Asoodeh et al. Theorem 2 equating
   `contractionCoeff` and `pairwiseContractionCoeff`
   (`contractionCoeff_eq_pairwiseContractionCoeff`),
   and privacy amplification by post-processing (`isDifferentiallyPrivate_postprocess_contraction`).
5. **Iterated Kernel Pushforward and Lemma 1 (`\label{Lemma:HSDivergenceRecursion}`)**
   (Section III, Lemma 1, lines 226–238, proof lines 497–511):
   the $T$-step distribution pushforward `iteratedKernelPushforward`, Lemma 1 establishing the
   coupled non-linear data-processing recursion `hockeyStickDiv_iteratedKernelPushforward_le`, and
   its constant-coefficient closed form (`sum_Icc_mul_prod_const`,
   `hockeyStickDiv_iteratedKernelPushforward_const_le`).

## Main declarations

- `Papers.«arxiv-2305.09903».ennrealHockeyStickDiv`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv`,
  `Papers.«arxiv-2305.09903».tvDistProb`,
  `Papers.«arxiv-2305.09903».signedDiffMeasure`,
  `Papers.«arxiv-2305.09903».toJordanDecomposition_posPart_real_univ_eq_hockeyStickDiv`,
  `Papers.«arxiv-2305.09903».measure_add_toJordanDecomposition_negPart_eq`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_zero_eq_tvDistProb`.
- `Papers.«arxiv-2305.09903».hockeyStickDiv_comp_le`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_map_le`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_finset_sum_le`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_le_tvDistProb_add_add_exp_mul_tvDistProb`.
- `Papers.«arxiv-2305.09903».isApproxIndistinguishable_iff_hockeyStickDiv_le`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_iff_hockeyStickDiv_le`.
- `Papers.«arxiv-2305.09903».contractionCoeff`,
  `Papers.«arxiv-2305.09903».pairwiseContractionCoeff`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_comp_le_of_pairwise_le`,
  `Papers.«arxiv-2305.09903».contractionCoeff_eq_pairwiseContractionCoeff`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_postprocess_contraction`.
- `Papers.«arxiv-2305.09903».iteratedKernelPushforward`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_iteratedKernelPushforward_le`,
  `Papers.«arxiv-2305.09903».sum_Icc_mul_prod_const`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_iteratedKernelPushforward_const_le`.

## Source correspondence

`arXiv.tex`:
- Definition 1 `\label{def:HSDivergence}` (lines 153–158): `ennrealHockeyStickDiv`,
  `hockeyStickDiv`, `signedDiffMeasure`,
  `toJordanDecomposition_posPart_real_univ_eq_hockeyStickDiv`,
  `hockeyStickDiv_zero_eq_tvDistProb`.
- Definition 2 (lines 160–162): `InformationTheory.AdjacentDatasets`,
  `InformationTheory.IsDifferentiallyPrivate`,
  `isApproxIndistinguishable_iff_hockeyStickDiv_le`,
  `isDifferentiallyPrivate_iff_hockeyStickDiv_le`.
- Equation (6) `\label{Eq:SDPI_HSDivergence}` and Section II.B (lines 170–179):
  `contractionCoeff`, `pairwiseContractionCoeff`, `hockeyStickDiv_comp_le_of_pairwise_le`,
  `contractionCoeff_eq_pairwiseContractionCoeff`, `isDifferentiallyPrivate_postprocess_contraction`.
- Lemma 1 `\label{Lemma:HSDivergenceRecursion}` (Eqs. (10)–(11), lines 226–238, proof lines
  497–511): `iteratedKernelPushforward`, `hockeyStickDiv_iteratedKernelPushforward_le`,
  `sum_Icc_mul_prod_const`, `hockeyStickDiv_iteratedKernelPushforward_const_le`.
- Equation (26) `\label{eq:LiuInequality}` (lines 703–711):
  `hockeyStickDiv_add_le_hockeyStickDiv_add_exp_mul`,
  `hockeyStickDiv_le_tvDistProb_add_add_exp_mul_tvDistProb`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2305_09903

/-! ### 1. Hockey-Stick Divergence (`\label{def:HSDivergence}`) and Jordan Decomposition -/

/-- Extended-nonnegative-real hockey-stick divergence
$\mathsf{E}_\varepsilon(\mu \Vert \nu) = \sup_{A \subseteq W\text{ measurable}}
\mathrm{ofReal}(\mu(A) - e^\varepsilon \nu(A))$ (Section II.A, Definition 1). -/
def ennrealHockeyStickDiv {W : Type*} [MeasurableSpace W] (ε : ℝ) (μ ν : Measure W) : ℝ≥0∞ :=
  ⨆ (A : Set W) (_ : MeasurableSet A), ENNReal.ofReal (μ.real A - Real.exp ε * ν.real A)

/-- Defining formula for `ennrealHockeyStickDiv`. -/
theorem ennrealHockeyStickDiv_def {W : Type*} [MeasurableSpace W] (ε : ℝ) (μ ν : Measure W) :
    ennrealHockeyStickDiv ε μ ν =
      ⨆ (A : Set W) (_ : MeasurableSet A), ENNReal.ofReal (μ.real A - Real.exp ε * ν.real A) :=
  rfl

/-- Real-valued hockey-stick divergence
$\mathsf{E}_\varepsilon(\mu \Vert \nu) = \sup_{A \subseteq W\text{ measurable}}
[\mu(A) - e^\varepsilon \nu(A)]$ (Section II.A, Definition 1, `\label{def:HSDivergence}`). -/
def hockeyStickDiv {W : Type*} [MeasurableSpace W] (ε : ℝ) (μ ν : Measure W) : ℝ :=
  (ennrealHockeyStickDiv ε μ ν).toReal

/-- Defining formula for `hockeyStickDiv`. -/
theorem hockeyStickDiv_def {W : Type*} [MeasurableSpace W] (ε : ℝ) (μ ν : Measure W) :
    hockeyStickDiv ε μ ν = (ennrealHockeyStickDiv ε μ ν).toReal :=
  rfl

/-- The hockey-stick divergence is always nonnegative. -/
theorem hockeyStickDiv_nonneg {W : Type*} [MeasurableSpace W] (ε : ℝ) (μ ν : Measure W) :
    0 ≤ hockeyStickDiv ε μ ν :=
  ENNReal.toReal_nonneg

/-- `ennrealHockeyStickDiv ε μ ν` is bounded above by the total mass `μ Set.univ`. -/
theorem ennrealHockeyStickDiv_le_measure_univ {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) :
    ennrealHockeyStickDiv ε μ ν ≤ μ Set.univ := by
  rw [ennrealHockeyStickDiv_def]
  refine iSup₂_le fun A _ ↦ ?_
  have hle : μ.real A - Real.exp ε * ν.real A ≤ μ.real A :=
    sub_le_self _ (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg)
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (ENNReal.ofReal_toReal_le.trans (measure_mono (subset_univ A)))

/-- For any finite measure $\mu$, `ennrealHockeyStickDiv ε μ ν` is finite (`≠ ⊤`). -/
theorem ennrealHockeyStickDiv_ne_top {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] :
    ennrealHockeyStickDiv ε μ ν ≠ ⊤ :=
  ((ennrealHockeyStickDiv_le_measure_univ ε μ ν).trans_lt (measure_lt_top μ Set.univ)).ne

/-- Embedding `hockeyStickDiv ε μ ν` back into `ℝ≥0∞` recovers `ennrealHockeyStickDiv ε μ ν`. -/
@[simp, grind =]
theorem ofReal_hockeyStickDiv {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] :
    ENNReal.ofReal (hockeyStickDiv ε μ ν) = ennrealHockeyStickDiv ε μ ν :=
  ENNReal.ofReal_toReal (ennrealHockeyStickDiv_ne_top ε μ ν)

/-- Eventwise excess bound: for any measurable event $A \subseteq W$,
$\mu(A) - e^\varepsilon \nu(A) \le \mathsf{E}_\varepsilon(\mu \Vert \nu)$. -/
theorem sub_exp_mul_le_hockeyStickDiv {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] {A : Set W} (hA : MeasurableSet A) :
    μ.real A - Real.exp ε * ν.real A ≤ hockeyStickDiv ε μ ν := by
  by_cases hpos : 0 ≤ μ.real A - Real.exp ε * ν.real A
  · have hle : ENNReal.ofReal (μ.real A - Real.exp ε * ν.real A) ≤ ennrealHockeyStickDiv ε μ ν :=
      le_iSup₂ (f := fun (B : Set W) (_ : MeasurableSet B) ↦
        ENNReal.ofReal (μ.real B - Real.exp ε * ν.real B)) A hA
    have hreal := ENNReal.toReal_mono (ennrealHockeyStickDiv_ne_top ε μ ν) hle
    rwa [ENNReal.toReal_ofReal hpos, ← hockeyStickDiv_def] at hreal
  · exact (le_of_not_ge hpos).trans (hockeyStickDiv_nonneg ε μ ν)

/-- Supremum characterization of `hockeyStickDiv`: for $c \ge 0$,
$\mathsf{E}_\varepsilon(\mu \Vert \nu) \le c$ if and only if
$\mu(A) - e^\varepsilon \nu(A) \le c$ for every measurable set $A \subseteq W$. -/
theorem hockeyStickDiv_le_iff {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    hockeyStickDiv ε μ ν ≤ c ↔
      ∀ A : Set W, MeasurableSet A → μ.real A - Real.exp ε * ν.real A ≤ c := by
  refine ⟨fun h A hA ↦ (sub_exp_mul_le_hockeyStickDiv ε μ ν hA).trans h, fun h ↦ ?_⟩
  rw [hockeyStickDiv_def]
  exact ENNReal.toReal_le_of_le_ofReal hc
    (iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal (h A hA))

/-- For $\varepsilon \ge 0$ and any finite measure $\mu$,
$\mathsf{E}_\varepsilon(\mu \Vert \mu) = 0$. -/
@[simp, grind =]
theorem hockeyStickDiv_self_of_nonneg {W : Type*} [MeasurableSpace W]
    {ε : ℝ} (hε : 0 ≤ ε) (μ : Measure W) [IsFiniteMeasure μ] :
    hockeyStickDiv ε μ μ = 0 := by
  refine le_antisymm ((hockeyStickDiv_le_iff ε μ μ le_rfl).mpr fun A _ ↦ ?_)
    (hockeyStickDiv_nonneg ε μ μ)
  have h1 : 1 * μ.real A ≤ Real.exp ε * μ.real A :=
    mul_le_mul_of_nonneg_right (Real.one_le_exp hε) measureReal_nonneg
  linarith

/-- Antitonicity of `hockeyStickDiv` in the privacy parameter $\varepsilon$: if
$\varepsilon_1 \le \varepsilon_2$, then
$\mathsf{E}_{\varepsilon_2}(\mu \Vert \nu) \le \mathsf{E}_{\varepsilon_1}(\mu \Vert \nu)$. -/
theorem hockeyStickDiv_anti_left {W : Type*} [MeasurableSpace W]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (μ ν : Measure W) [IsFiniteMeasure μ] :
    hockeyStickDiv ε₂ μ ν ≤ hockeyStickDiv ε₁ μ ν := by
  rw [hockeyStickDiv_le_iff ε₂ μ ν (hockeyStickDiv_nonneg ε₁ μ ν)]
  intro A hA
  have hexp : Real.exp ε₁ * ν.real A ≤ Real.exp ε₂ * ν.real A :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) measureReal_nonneg
  linarith [sub_exp_mul_le_hockeyStickDiv ε₁ μ ν hA]

/-- For any probability measure $\mu$, $\mathsf{E}_\varepsilon(\mu \Vert \nu) \le 1$. -/
theorem hockeyStickDiv_le_one {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsProbabilityMeasure μ] :
    hockeyStickDiv ε μ ν ≤ 1 := by
  rw [hockeyStickDiv_le_iff ε μ ν zero_le_one]
  intro A _
  have hA : μ.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hν : 0 ≤ Real.exp ε * ν.real A := mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg
  linarith

/-- Probability-normalized total variation distance
$\|\mu - \nu\|_{\mathrm{TV}} = \frac{1}{2} (\mathrm{etvDist}(\mu, \nu)).\mathrm{toReal}
= \sup_{A} |\mu(A) - \nu(A)|$ taking values in $[0, 1]$ on probability measures
(Section II.A, line 158). -/
def tvDistProb {W : Type*} [MeasurableSpace W] (μ ν : Measure W) : ℝ :=
  (MeasureTheory.etvDist μ ν).toReal / 2

/-- Defining formula for `tvDistProb`. -/
theorem tvDistProb_def {W : Type*} [MeasurableSpace W] (μ ν : Measure W) :
    tvDistProb μ ν = (MeasureTheory.etvDist μ ν).toReal / 2 :=
  rfl

/-- `tvDistProb` is nonnegative. -/
theorem tvDistProb_nonneg {W : Type*} [MeasurableSpace W] (μ ν : Measure W) :
    0 ≤ tvDistProb μ ν :=
  div_nonneg ENNReal.toReal_nonneg zero_le_two

/-- The total variation distance from any measure to itself is $0$. -/
@[simp, grind =]
theorem tvDistProb_self {W : Type*} [MeasurableSpace W] (μ : Measure W) :
    tvDistProb μ μ = 0 := by
  change MeasureTheory.tvDist μ μ / 2 = 0
  simp

/-- Symmetry of `tvDistProb`. -/
theorem tvDistProb_symm {W : Type*} [MeasurableSpace W] (μ ν : Measure W) :
    tvDistProb μ ν = tvDistProb ν μ := by
  change MeasureTheory.tvDist μ ν / 2 = MeasureTheory.tvDist ν μ / 2
  rw [MeasureTheory.tvDist_comm]

/-- Triangle inequality for `tvDistProb`. -/
theorem tvDistProb_triangle {W : Type*} [MeasurableSpace W]
    (μ ν ξ : Measure W) [IsFiniteMeasure ν] :
    tvDistProb μ ξ ≤ tvDistProb μ ν + tvDistProb ν ξ := by
  change MeasureTheory.tvDist μ ξ / 2 ≤
    MeasureTheory.tvDist μ ν / 2 + MeasureTheory.tvDist ν ξ / 2
  linarith [MeasureTheory.tvDist_triangle μ ν ξ]

/-- The signed difference measure $\mu - e^\varepsilon \nu$ associated with the hockey-stick
divergence (Section II.A, Definition 1, line 156). -/
def signedDiffMeasure {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : SignedMeasure W :=
  μ.toSignedMeasure - Real.exp ε • ν.toSignedMeasure

/-- Defining formula for `signedDiffMeasure`. -/
theorem signedDiffMeasure_def {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    signedDiffMeasure ε μ ν = μ.toSignedMeasure - Real.exp ε • ν.toSignedMeasure :=
  rfl

/-- Evaluation of `signedDiffMeasure ε μ ν` on a measurable set $A \subseteq W$. -/
@[simp, grind =]
theorem signedDiffMeasure_apply {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set W} (hA : MeasurableSet A) :
    signedDiffMeasure ε μ ν A = μ.real A - Real.exp ε * ν.real A := by
  rw [signedDiffMeasure_def, sub_apply, smul_apply,
    Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
    smul_eq_mul]

/-- The total mass of the positive part $(\mu - e^\varepsilon \nu)^+$ in the Jordan decomposition
of `signedDiffMeasure ε μ ν` equals `ennrealHockeyStickDiv ε μ ν`
(Section II.A, Definition 1, line 155). -/
theorem toJordanDecomposition_posPart_univ_eq_ennrealHockeyStickDiv {W : Type*}
    [MeasurableSpace W] (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart Set.univ =
      ennrealHockeyStickDiv ε μ ν := by
  rw [SignedMeasure.toJordanDecomposition_posPart_univ_eq_iSup, ennrealHockeyStickDiv_def]
  refine iSup_congr fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [signedDiffMeasure_apply ε μ ν hA, iSup_pos hA]
  · simp [hA, VectorMeasure.not_measurable _ hA]

/-- The real total mass $\int \mathrm{d}(\mu - e^\varepsilon \nu)^+$ of the Jordan positive part of
$\mu - e^\varepsilon \nu$ equals $\mathsf{E}_\varepsilon(\mu \Vert \nu) =
\sup_{A} [\mu(A) - e^\varepsilon \nu(A)]$
(Section II.A, Definition 1, `\label{def:HSDivergence}`). -/
theorem toJordanDecomposition_posPart_real_univ_eq_hockeyStickDiv {W : Type*}
    [MeasurableSpace W] (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart.real Set.univ =
      hockeyStickDiv ε μ ν := by
  rw [measureReal_def, toJordanDecomposition_posPart_univ_eq_ennrealHockeyStickDiv,
    hockeyStickDiv_def]

/-- Scalar multiplication of a finite measure by `ENNReal.ofReal c` is a finite measure. -/
scoped instance isFiniteMeasure_ofReal_smul {W : Type*} [MeasurableSpace W]
    (c : ℝ) (μ : Measure W) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) where
  measure_univ_lt_top := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

/-- Measure-level Jordan decomposition identity for $\mu - e^\varepsilon \nu$:
$$\mu + (\mu - e^\varepsilon \nu)^- = (\mu - e^\varepsilon \nu)^+ + e^\varepsilon \nu.$$ -/
theorem measure_add_toJordanDecomposition_negPart_eq {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ + (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart =
      (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart +
        ENNReal.ofReal (Real.exp ε) • ν := by
  set s := signedDiffMeasure ε μ ν
  set j := s.toJordanDecomposition
  refine Measure.ext fun A hA ↦ ?_
  have hs₁ : s A = μ.real A - Real.exp ε * ν.real A := signedDiffMeasure_apply ε μ ν hA
  have hs₂ : s A = j.posPart.real A - j.negPart.real A :=
    s.apply_eq_posPart_real_sub_negPart_real hA
  have hreal : μ.real A + j.negPart.real A = j.posPart.real A + Real.exp ε * ν.real A := by
    linarith
  have hofReal := congrArg ENNReal.ofReal hreal
  rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
    ENNReal.ofReal_add measureReal_nonneg (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg),
    ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal, ofReal_measureReal,
    ofReal_measureReal, ofReal_measureReal] at hofReal
  simpa [add_apply, smul_apply, smul_eq_mul] using hofReal

/-- The positive part $(\mu - e^\varepsilon \nu)^+$ of the Jordan decomposition is dominated by
$\mu$. -/
theorem toJordanDecomposition_posPart_le_measure {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart ≤ μ := by
  obtain ⟨S, hS, hposS, hnegSc⟩ :=
    (signedDiffMeasure ε μ ν).toJordanDecomposition.mutuallySingular
  rw [Measure.le_iff]
  intro A _
  have hA_split :
      (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart A =
        (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart (A \ S) := by
    rw [← measure_inter_add_sdiff A hS,
      measure_mono_null Set.inter_subset_right hposS, zero_add]
  have hneg_zero : (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart (A \ S) = 0 := by
    rw [Set.sdiff_eq]
    exact measure_mono_null Set.inter_subset_right hnegSc
  have hbal := congrArg (fun m : Measure W ↦ m (A \ S))
    (measure_add_toJordanDecomposition_negPart_eq ε μ ν)
  simp only [add_apply, hneg_zero, add_zero] at hbal
  calc
    (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart A =
        (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart (A \ S) := hA_split
    _ ≤ (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart (A \ S) +
          (ENNReal.ofReal (Real.exp ε) • ν) (A \ S) := le_self_add
    _ = μ (A \ S) := hbal.symm
    _ ≤ μ A := measure_mono Set.sdiff_subset

/-- The negative part $(\mu - e^\varepsilon \nu)^-$ of the Jordan decomposition is dominated by
$e^\varepsilon \nu$. -/
theorem toJordanDecomposition_negPart_le_exp_smul_measure {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart ≤
      ENNReal.ofReal (Real.exp ε) • ν := by
  obtain ⟨S, hS, hposS, hnegSc⟩ :=
    (signedDiffMeasure ε μ ν).toJordanDecomposition.mutuallySingular
  rw [Measure.le_iff]
  intro A _
  have hneg_sdiff : (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart (A \ S) = 0 := by
    rw [Set.sdiff_eq]
    exact measure_mono_null Set.inter_subset_right hnegSc
  have hA_split :
      (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart A =
        (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart (A ∩ S) := by
    rw [← measure_inter_add_sdiff A hS, hneg_sdiff, add_zero]
  have hpos_zero : (signedDiffMeasure ε μ ν).toJordanDecomposition.posPart (A ∩ S) = 0 :=
    measure_mono_null Set.inter_subset_right hposS
  have hbal := congrArg (fun m : Measure W ↦ m (A ∩ S))
    (measure_add_toJordanDecomposition_negPart_eq ε μ ν)
  simp only [add_apply, hpos_zero, zero_add] at hbal
  calc
    (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart A =
        (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart (A ∩ S) := hA_split
    _ ≤ μ (A ∩ S) + (signedDiffMeasure ε μ ν).toJordanDecomposition.negPart (A ∩ S) := le_add_self
    _ = (ENNReal.ofReal (Real.exp ε) • ν) (A ∩ S) := hbal
    _ ≤ (ENNReal.ofReal (Real.exp ε) • ν) A := measure_mono Set.inter_subset_left

/-- At $\varepsilon = 0$, the hockey-stick divergence between two probability measures reduces to
their total variation distance: $\mathsf{E}_0(\mu \Vert \nu) = \|\mu - \nu\|_{\mathrm{TV}}$
(Section II.A, line 158). -/
theorem hockeyStickDiv_zero_eq_tvDistProb {W : Type*} [MeasurableSpace W]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hockeyStickDiv 0 μ ν = tvDistProb μ ν := by
  have hetv : MeasureTheory.etvDist μ ν = 2 * ennrealHockeyStickDiv 0 μ ν := by
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp), ennrealHockeyStickDiv_def]
    congr 1
    refine iSup_congr fun A ↦ iSup_congr fun _ ↦ ?_
    rw [Real.exp_zero, one_mul, ENNReal.ofReal_sub _ measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal]
  rw [tvDistProb_def, hetv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← hockeyStickDiv_def,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- For probability measures $\mu, \nu$ and any measurable event $A \subseteq W$,
$\mu(A) - \nu(A) \le \|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem sub_le_tvDistProb {W : Type*} [MeasurableSpace W]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set W} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ tvDistProb μ ν := by
  rw [← hockeyStickDiv_zero_eq_tvDistProb]
  simpa using sub_exp_mul_le_hockeyStickDiv 0 μ ν hA

/-- For probability measures $\mu, \nu$ and any measurable event $A \subseteq W$,
$|\mu(A) - \nu(A)| \le \|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem abs_sub_le_tvDistProb {W : Type*} [MeasurableSpace W]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set W} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvDistProb μ ν := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_tvDistProb μ ν hA, ?_⟩
  rw [tvDistProb_symm]
  exact sub_le_tvDistProb ν μ hA

/-! ### 2. Data-Processing Inequality, Mixture Convexity, and Liu et al. Eq. (26) -/

/-- **Data-processing inequality for hockey-stick divergence under Markov kernels**
(Section II.B, line 170): for any finite measures $\mu, \nu$ on $W$ and Markov kernel
$\mathsf{K} : W \rightsquigarrow W'$,
$$\mathsf{E}_\varepsilon(\mathsf{K}\mu \Vert \mathsf{K}\nu) \le
  \mathsf{E}_\varepsilon(\mu \Vert \nu).$$ -/
theorem hockeyStickDiv_comp_le {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel W W') [IsMarkovKernel K] :
    hockeyStickDiv ε (K ∘ₘ μ) (K ∘ₘ ν) ≤ hockeyStickDiv ε μ ν := by
  rw [hockeyStickDiv_le_iff ε (K ∘ₘ μ) (K ∘ₘ ν) (hockeyStickDiv_nonneg ε μ ν)]
  intro A _
  set j := (signedDiffMeasure ε μ ν).toJordanDecomposition
  have hbal : (K ∘ₘ μ) + (K ∘ₘ j.negPart) =
      (K ∘ₘ j.posPart) + ENNReal.ofReal (Real.exp ε) • (K ∘ₘ ν) := by
    rw [← Measure.comp_add, measure_add_toJordanDecomposition_negPart_eq, Measure.comp_add,
      Measure.comp_smul]
  have hle_ennreal : (K ∘ₘ μ) A ≤
      ennrealHockeyStickDiv ε μ ν + ENNReal.ofReal (Real.exp ε) * (K ∘ₘ ν) A := by
    calc
      (K ∘ₘ μ) A ≤ (K ∘ₘ μ) A + (K ∘ₘ j.negPart) A := le_self_add
      _ = ((K ∘ₘ μ) + (K ∘ₘ j.negPart)) A := (add_apply _ _ _).symm
      _ = ((K ∘ₘ j.posPart) + ENNReal.ofReal (Real.exp ε) • (K ∘ₘ ν)) A := by rw [hbal]
      _ = (K ∘ₘ j.posPart) A + ENNReal.ofReal (Real.exp ε) * (K ∘ₘ ν) A := by
        simp [smul_apply, smul_eq_mul]
      _ ≤ (K ∘ₘ j.posPart) Set.univ + ENNReal.ofReal (Real.exp ε) * (K ∘ₘ ν) A :=
        add_le_add_left (measure_mono (subset_univ A)) _
      _ = ennrealHockeyStickDiv ε μ ν + ENNReal.ofReal (Real.exp ε) * (K ∘ₘ ν) A := by
        rw [Measure.comp_apply_univ, toJordanDecomposition_posPart_univ_eq_ennrealHockeyStickDiv]
  have hne_top : ennrealHockeyStickDiv ε μ ν + ENNReal.ofReal (Real.exp ε) * (K ∘ₘ ν) A ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ennrealHockeyStickDiv_ne_top ε μ ν,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (K ∘ₘ ν) A)⟩
  have hreal := ENNReal.toReal_mono hne_top hle_ennreal
  rw [ENNReal.toReal_add (ennrealHockeyStickDiv_ne_top ε μ ν)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (K ∘ₘ ν) A)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] at hreal
  change (K ∘ₘ μ).real A ≤ hockeyStickDiv ε μ ν + Real.exp ε * (K ∘ₘ ν).real A at hreal
  linarith

/-- **Data-processing inequality for deterministic measurable maps**: for any finite measure $\mu$,
measure $\nu$, and measurable map $f : W \to W'$,
$$\mathsf{E}_\varepsilon(f_* \mu \Vert f_* \nu) \le \mathsf{E}_\varepsilon(\mu \Vert \nu).$$ -/
theorem hockeyStickDiv_map_le {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (μ ν : Measure W) [IsFiniteMeasure μ] {f : W → W'} (hf : Measurable f) :
    hockeyStickDiv ε (μ.map f) (ν.map f) ≤ hockeyStickDiv ε μ ν := by
  rw [hockeyStickDiv_le_iff ε (μ.map f) (ν.map f) (hockeyStickDiv_nonneg ε μ ν)]
  intro A hA
  rw [map_measureReal_apply hf hA, map_measureReal_apply hf hA]
  exact sub_exp_mul_le_hockeyStickDiv ε μ ν (hf hA)

/-- Subadditivity of `hockeyStickDiv` with respect to measure addition. -/
theorem hockeyStickDiv_add_le {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ₁ μ₂ ν₁ ν₂ : Measure W)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    hockeyStickDiv ε (μ₁ + μ₂) (ν₁ + ν₂) ≤
      hockeyStickDiv ε μ₁ ν₁ + hockeyStickDiv ε μ₂ ν₂ := by
  rw [hockeyStickDiv_le_iff ε (μ₁ + μ₂) (ν₁ + ν₂)
    (add_nonneg (hockeyStickDiv_nonneg ε μ₁ ν₁) (hockeyStickDiv_nonneg ε μ₂ ν₂))]
  intro A hA
  rw [measureReal_add_apply, measureReal_add_apply]
  linarith [sub_exp_mul_le_hockeyStickDiv ε μ₁ ν₁ hA, sub_exp_mul_le_hockeyStickDiv ε μ₂ ν₂ hA]

/-- Positive homogeneity of `hockeyStickDiv` under scalar multiplication by $c \ge 0$. -/
theorem hockeyStickDiv_smul {W : Type*} [MeasurableSpace W]
    (ε : ℝ) {c : ℝ} (hc : 0 ≤ c) (μ ν : Measure W) [IsFiniteMeasure μ] :
    hockeyStickDiv ε (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) =
      c * hockeyStickDiv ε μ ν := by
  refine le_antisymm ?_ ?_
  · rw [hockeyStickDiv_le_iff ε _ _ (mul_nonneg hc (hockeyStickDiv_nonneg ε μ ν))]
    intro A hA
    simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc]
    calc
      c * μ.real A - Real.exp ε * (c * ν.real A) =
          c * (μ.real A - Real.exp ε * ν.real A) := by ring
      _ ≤ c * hockeyStickDiv ε μ ν :=
        mul_le_mul_of_nonneg_left (sub_exp_mul_le_hockeyStickDiv ε μ ν hA) hc
  · by_cases hc0 : c = 0
    · subst hc0
      simp [hockeyStickDiv_nonneg]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hc_pos,
        hockeyStickDiv_le_iff ε μ ν (div_nonneg (hockeyStickDiv_nonneg _ _ _) hc)]
      intro A hA
      have hA_smul := sub_exp_mul_le_hockeyStickDiv ε
        (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) hA
      simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc] at hA_smul
      rw [← measureReal_def, ← measureReal_def] at hA_smul
      rw [le_div_iff₀' hc_pos]
      linarith

/-- **Joint convexity / subadditivity of hockey-stick divergence over finite mixtures**
(Appendix B, lines 531–533, 572–574, 667–669): for any finite index set $s$ and finite measures
$\mu_i, \nu_i$,
$$\mathsf{E}_\varepsilon\!\left(\sum_{i \in s} \mu_i \,\middle\Vert\, \sum_{i \in s} \nu_i\right)
  \le \sum_{i \in s} \mathsf{E}_\varepsilon(\mu_i \Vert \nu_i).$$ -/
theorem hockeyStickDiv_finset_sum_le {W ι : Type*} [MeasurableSpace W]
    (ε : ℝ) (s : Finset ι) (μ ν : ι → Measure W)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    hockeyStickDiv ε (∑ i ∈ s, μ i) (∑ i ∈ s, ν i) ≤
      ∑ i ∈ s, hockeyStickDiv ε (μ i) (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hockeyStickDiv, ennrealHockeyStickDiv]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hockeyStickDiv_add_le ε (μ a) (∑ i ∈ s, μ i) (ν a) (∑ i ∈ s, ν i)).trans
      (add_le_add_right ih _)

/-- Weighted finite-mixture convexity of `hockeyStickDiv`: for nonnegative weights $w_i \ge 0$,
$$\mathsf{E}_\varepsilon\!\left(\sum_{i \in s} w_i \mu_i \,\middle\Vert\,
  \sum_{i \in s} w_i \nu_i\right) \le
  \sum_{i \in s} w_i \mathsf{E}_\varepsilon(\mu_i \Vert \nu_i).$$ -/
theorem hockeyStickDiv_finset_sum_smul_le {W ι : Type*} [MeasurableSpace W]
    (ε : ℝ) (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (μ ν : ι → Measure W)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    hockeyStickDiv ε (∑ i ∈ s, ENNReal.ofReal (w i) • μ i)
      (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) ≤
      ∑ i ∈ s, w i * hockeyStickDiv ε (μ i) (ν i) := by
  calc
    hockeyStickDiv ε (∑ i ∈ s, ENNReal.ofReal (w i) • μ i)
        (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) ≤
        ∑ i ∈ s, hockeyStickDiv ε (ENNReal.ofReal (w i) • μ i)
          (ENNReal.ofReal (w i) • ν i) :=
      hockeyStickDiv_finset_sum_le ε s _ _
    _ = ∑ i ∈ s, w i * hockeyStickDiv ε (μ i) (ν i) :=
      Finset.sum_congr rfl fun i hi ↦ hockeyStickDiv_smul ε (hw i hi) (μ i) (ν i)

/-- **Liu et al. triangle inequality for hockey-stick divergence**
(Appendix B, Eq. (26), `\label{eq:LiuInequality}`, lines 703–706): for any finite measures
$P, Q, S$ on $W$ and $\varepsilon_1, \varepsilon_2 \in \mathbb{R}$,
$$\mathsf{E}_{\varepsilon_1 + \varepsilon_2}(P \Vert Q) \le
  \mathsf{E}_{\varepsilon_1}(P \Vert S) +
  e^{\varepsilon_1} \mathsf{E}_{\varepsilon_2}(S \Vert Q).$$ -/
theorem hockeyStickDiv_add_le_hockeyStickDiv_add_exp_mul {W : Type*} [MeasurableSpace W]
    (ε₁ ε₂ : ℝ) (P Q S : Measure W) [IsFiniteMeasure P] [IsFiniteMeasure S] :
    hockeyStickDiv (ε₁ + ε₂) P Q ≤
      hockeyStickDiv ε₁ P S + Real.exp ε₁ * hockeyStickDiv ε₂ S Q := by
  have h_rhs_nonneg : 0 ≤ hockeyStickDiv ε₁ P S + Real.exp ε₁ * hockeyStickDiv ε₂ S Q :=
    add_nonneg (hockeyStickDiv_nonneg ε₁ P S)
      (mul_nonneg (Real.exp_nonneg ε₁) (hockeyStickDiv_nonneg ε₂ S Q))
  rw [hockeyStickDiv_le_iff (ε₁ + ε₂) P Q h_rhs_nonneg]
  intro A hA
  have h1 : P.real A - Real.exp ε₁ * S.real A ≤ hockeyStickDiv ε₁ P S :=
    sub_exp_mul_le_hockeyStickDiv ε₁ P S hA
  have h2 : S.real A - Real.exp ε₂ * Q.real A ≤ hockeyStickDiv ε₂ S Q :=
    sub_exp_mul_le_hockeyStickDiv ε₂ S Q hA
  have h2_mul : Real.exp ε₁ * (S.real A - Real.exp ε₂ * Q.real A) ≤
      Real.exp ε₁ * hockeyStickDiv ε₂ S Q :=
    mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg ε₁)
  have h_id : P.real A - Real.exp (ε₁ + ε₂) * Q.real A =
      (P.real A - Real.exp ε₁ * S.real A) +
        Real.exp ε₁ * (S.real A - Real.exp ε₂ * Q.real A) := by
    rw [Real.exp_add]
    ring
  linarith

/-- **Iterated Liu et al. coupling perturbation inequality**
(Appendix B, lines 708–711): for any probability measures $\mu, \nu, \mu', \nu'$ on $W$ and
$\varepsilon \in \mathbb{R}$,
$$\mathsf{E}_\varepsilon(\mu \Vert \nu) \le
  \|\mu - \mu'\|_{\mathrm{TV}} + \mathsf{E}_\varepsilon(\mu' \Vert \nu') +
  e^\varepsilon \|\nu - \nu'\|_{\mathrm{TV}}.$$ -/
theorem hockeyStickDiv_le_tvDistProb_add_add_exp_mul_tvDistProb {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (μ ν μ' ν' : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    hockeyStickDiv ε μ ν ≤
      tvDistProb μ μ' + hockeyStickDiv ε μ' ν' + Real.exp ε * tvDistProb ν ν' := by
  have h1 : hockeyStickDiv ε μ ν ≤ hockeyStickDiv 0 μ μ' + hockeyStickDiv ε μ' ν := by
    simpa using hockeyStickDiv_add_le_hockeyStickDiv_add_exp_mul 0 ε μ ν μ'
  have h2 : hockeyStickDiv ε μ' ν ≤
      hockeyStickDiv ε μ' ν' + Real.exp ε * hockeyStickDiv 0 ν' ν := by
    simpa using hockeyStickDiv_add_le_hockeyStickDiv_add_exp_mul ε 0 μ' ν ν'
  rw [hockeyStickDiv_zero_eq_tvDistProb μ μ'] at h1
  rw [hockeyStickDiv_zero_eq_tvDistProb ν' ν, tvDistProb_symm ν' ν] at h2
  linarith

/-! ### 3. Neighboring Datasets and Approximate DP (Definition 2) -/

/-- Characterization of canonical `InformationTheory.IsApproxIndistinguishable` in terms of
`hockeyStickDiv` on finite measures (Section II.A, Definition 2, lines 160–162): for finite
measures $\mu, \nu$ and $\delta \ge 0$, $\mu \approx_{\varepsilon, \delta} \nu$ if and only if
$\mathsf{E}_\varepsilon(\mu \Vert \nu) \le \delta$ and
$\mathsf{E}_\varepsilon(\nu \Vert \mu) \le \delta$. -/
theorem isApproxIndistinguishable_iff_hockeyStickDiv_le {W : Type*} [MeasurableSpace W]
    {ε δ : ℝ} (hδ : 0 ≤ δ) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.IsApproxIndistinguishable ε δ μ ν ↔
      hockeyStickDiv ε μ ν ≤ δ ∧ hockeyStickDiv ε ν μ ≤ δ := by
  rw [InformationTheory.isApproxIndistinguishable_iff_forall,
    hockeyStickDiv_le_iff ε μ ν hδ, hockeyStickDiv_le_iff ε ν μ hδ]
  constructor
  · intro h
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · have h1 := (h A hA).le_exp_mul_add_left
      linarith
    · have h2 := (h A hA).le_exp_mul_add_right
      linarith
  · rintro ⟨h1, h2⟩ A hA
    rw [InformationTheory.approxIndistinguishableReal_iff]
    exact ⟨by linarith [h1 A hA], by linarith [h2 A hA]⟩

/-- Characterization of canonical `InformationTheory.IsDifferentiallyPrivate` via
`hockeyStickDiv` (Section II.A, Definition 2, lines 160–162): for a finite-measure mechanism
$M : (\mathrm{Fin}\,n \to X) \to \mathrm{Measure}\,W$ and $\delta \ge 0$, $M$ is
$(\varepsilon, \delta)$-differentially private if and only if
$\mathsf{E}_\varepsilon(M(x) \Vert M(x')) \le \delta$ for all adjacent datasets $x, x'$. -/
theorem isDifferentiallyPrivate_iff_hockeyStickDiv_le {n : ℕ} {X W : Type*} [MeasurableSpace W]
    {ε δ : ℝ} (hδ : 0 ≤ δ) (M : (Fin n → X) → Measure W) [∀ x, IsFiniteMeasure (M x)] :
    InformationTheory.IsDifferentiallyPrivate M ε δ ↔
      ∀ ⦃x x' : Fin n → X⦄, InformationTheory.AdjacentDatasets x x' →
        hockeyStickDiv ε (M x) (M x') ≤ δ := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  constructor
  · intro h x x' hxx'
    exact ((isApproxIndistinguishable_iff_hockeyStickDiv_le hδ (M x) (M x')).mp (h x x' hxx')).1
  · intro h x x' hxx'
    exact (isApproxIndistinguishable_iff_hockeyStickDiv_le hδ (M x) (M x')).mpr
      ⟨h hxx', h hxx'.symm⟩

/-! ### 4. Contraction Coefficients (`\label{Eq:SDPI_HSDivergence}`) and Asoodeh et al. Theorem 2 -/

/-- Contraction coefficient $\eta_\varepsilon(\mathsf{K})$ of a Markov kernel
$\mathsf{K} : W \rightsquigarrow W'$ constrained to input domain $S \subseteq W$
(Section II.B, Eq. (6), `\label{Eq:SDPI_HSDivergence}`, lines 171–173):
$$\eta_\varepsilon(\mathsf{K}) \coloneqq
  \sup_{\substack{\mu, \nu \in \mathcal{P}(S): \\ \mathsf{E}_\varepsilon(\mu \Vert \nu) \neq 0}}
  \frac{\mathsf{E}_\varepsilon(\mathsf{K}\mu \Vert \mathsf{K}\nu)}
       {\mathsf{E}_\varepsilon(\mu \Vert \nu)}.$$ -/
def contractionCoeff {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (S : Set W) (K : Kernel W W') : ℝ :=
  ⨆ (μ : Measure W) (_ : IsProbabilityMeasure μ) (_ : μ Sᶜ = 0)
    (ν : Measure W) (_ : IsProbabilityMeasure ν) (_ : ν Sᶜ = 0)
    (_ : hockeyStickDiv ε μ ν ≠ 0),
    hockeyStickDiv ε (K ∘ₘ μ) (K ∘ₘ ν) / hockeyStickDiv ε μ ν

/-- Defining formula for `contractionCoeff`. -/
theorem contractionCoeff_def {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (S : Set W) (K : Kernel W W') :
    contractionCoeff ε S K =
      ⨆ (μ : Measure W) (_ : IsProbabilityMeasure μ) (_ : μ Sᶜ = 0)
        (ν : Measure W) (_ : IsProbabilityMeasure ν) (_ : ν Sᶜ = 0)
        (_ : hockeyStickDiv ε μ ν ≠ 0),
        hockeyStickDiv ε (K ∘ₘ μ) (K ∘ₘ ν) / hockeyStickDiv ε μ ν :=
  rfl

/-- Pairwise hockey-stick contraction coefficient
$\sup_{w_1, w_2 \in S} \mathsf{E}_\varepsilon(\mathsf{K}(w_1) \Vert \mathsf{K}(w_2))$ of a Markov
kernel $\mathsf{K} : W \rightsquigarrow W'$ on $S \subseteq W$ (Section II.B, line 177). -/
def pairwiseContractionCoeff {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (S : Set W) (K : Kernel W W') : ℝ :=
  ⨆ (w₁ ∈ S) (w₂ ∈ S), hockeyStickDiv ε (K w₁) (K w₂)

/-- Defining formula for `pairwiseContractionCoeff`. -/
theorem pairwiseContractionCoeff_def {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (S : Set W) (K : Kernel W W') :
    pairwiseContractionCoeff ε S K =
      ⨆ (w₁ ∈ S) (w₂ ∈ S), hockeyStickDiv ε (K w₁) (K w₂) :=
  rfl

/-- `pairwiseContractionCoeff` is always nonnegative. -/
theorem pairwiseContractionCoeff_nonneg {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (S : Set W) (K : Kernel W W') :
    0 ≤ pairwiseContractionCoeff ε S K :=
  Real.iSup_nonneg fun w₁ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun w₂ ↦
    Real.iSup_nonneg fun _ ↦ hockeyStickDiv_nonneg ε (K w₁) (K w₂)

/-- For any Markov kernel $\mathsf{K}$, `pairwiseContractionCoeff ε S K ≤ 1`. -/
theorem pairwiseContractionCoeff_le_one {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (S : Set W) (K : Kernel W W') [IsMarkovKernel K] :
    pairwiseContractionCoeff ε S K ≤ 1 :=
  Real.iSup_le (fun w₁ ↦ Real.iSup_le (fun _ ↦ Real.iSup_le (fun w₂ ↦
    Real.iSup_le (fun _ ↦ hockeyStickDiv_le_one ε (K w₁) (K w₂)) zero_le_one)
    zero_le_one) zero_le_one) zero_le_one

/-- For any $w_1, w_2 \in S$ and Markov kernel $\mathsf{K}$,
$\mathsf{E}_\varepsilon(\mathsf{K}(w_1) \Vert \mathsf{K}(w_2)) \le
\mathrm{pairwiseContractionCoeff}(\varepsilon, S, \mathsf{K})$. -/
theorem hockeyStickDiv_apply_le_pairwiseContractionCoeff {W W' : Type*}
    [MeasurableSpace W] [MeasurableSpace W'] (ε : ℝ) (S : Set W)
    (K : Kernel W W') [IsMarkovKernel K] {w₁ w₂ : W} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    hockeyStickDiv ε (K w₁) (K w₂) ≤ pairwiseContractionCoeff ε S K := by
  rw [pairwiseContractionCoeff_def]
  have h1 : hockeyStickDiv ε (K w₁) (K w₂) ≤
      ⨆ (_ : w₂ ∈ S), hockeyStickDiv ε (K w₁) (K w₂) :=
    le_ciSup (f := fun _ : w₂ ∈ S ↦ hockeyStickDiv ε (K w₁) (K w₂))
      ⟨1, Set.forall_mem_range.mpr fun _ ↦ hockeyStickDiv_le_one ε (K w₁) (K w₂)⟩ hw₂
  have h2 : (⨆ (_ : w₂ ∈ S), hockeyStickDiv ε (K w₁) (K w₂)) ≤
      ⨆ (u₂ : W) (_ : u₂ ∈ S), hockeyStickDiv ε (K w₁) (K u₂) :=
    le_ciSup (f := fun u₂ : W ↦ ⨆ (_ : u₂ ∈ S), hockeyStickDiv ε (K w₁) (K u₂))
      ⟨1, Set.forall_mem_range.mpr fun u₂ ↦
        Real.iSup_le (fun _ ↦ hockeyStickDiv_le_one ε (K w₁) (K u₂)) zero_le_one⟩ w₂
  have h3 : (⨆ (u₂ : W) (_ : u₂ ∈ S), hockeyStickDiv ε (K w₁) (K u₂)) ≤
      ⨆ (_ : w₁ ∈ S) (u₂ : W) (_ : u₂ ∈ S), hockeyStickDiv ε (K w₁) (K u₂) :=
    le_ciSup (f := fun _ : w₁ ∈ S ↦ ⨆ (u₂ : W) (_ : u₂ ∈ S), hockeyStickDiv ε (K w₁) (K u₂))
      ⟨1, Set.forall_mem_range.mpr fun _ ↦
        Real.iSup_le (fun u₂ ↦ Real.iSup_le
          (fun _ ↦ hockeyStickDiv_le_one ε (K w₁) (K u₂)) zero_le_one) zero_le_one⟩ hw₁
  have h4 : (⨆ (_ : w₁ ∈ S) (u₂ : W) (_ : u₂ ∈ S), hockeyStickDiv ε (K w₁) (K u₂)) ≤
      ⨆ (u₁ : W) (_ : u₁ ∈ S) (u₂ : W) (_ : u₂ ∈ S), hockeyStickDiv ε (K u₁) (K u₂) :=
    le_ciSup
      (f := fun u₁ : W ↦ ⨆ (_ : u₁ ∈ S) (u₂ : W) (_ : u₂ ∈ S), hockeyStickDiv ε (K u₁) (K u₂))
      ⟨1, Set.forall_mem_range.mpr fun u₁ ↦
        Real.iSup_le (fun _ ↦ Real.iSup_le (fun u₂ ↦ Real.iSup_le
          (fun _ ↦ hockeyStickDiv_le_one ε (K u₁) (K u₂)) zero_le_one) zero_le_one) zero_le_one⟩
      w₁
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Pairwise-to-measure strong data-processing inequality for hockey-stick divergence**
(Asoodeh et al. [22, Theorem 2], Section II.B, lines 176–179):
for $\varepsilon \ge 0$, supports $S_1, S_2 \subseteq W$, probability measures
$\mu, \nu$ with $\mu(S_1^c) = 0$ and $\nu(S_2^c) = 0$, a Markov kernel
$\mathsf{K} : W \rightsquigarrow W'$, and $c \ge 0$ such that
$\mathsf{E}_\varepsilon(\mathsf{K}(w_1) \Vert \mathsf{K}(w_2)) \le c$ for all
$w_1 \in S_1$ and $w_2 \in S_2$,
$$\mathsf{E}_\varepsilon(\mathsf{K}\mu \Vert \mathsf{K}\nu) \le
  c \, \mathsf{E}_\varepsilon(\mu \Vert \nu).$$ -/
theorem hockeyStickDiv_comp_le_of_pairwise_le {W W' : Type*}
    [MeasurableSpace W] [MeasurableSpace W'] {ε : ℝ} (hε : 0 ≤ ε)
    {S₁ S₂ : Set W}
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ S₁ᶜ = 0) (hν : ν S₂ᶜ = 0)
    (K : Kernel W W') [IsMarkovKernel K] {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ w₁ ∈ S₁, ∀ w₂ ∈ S₂, hockeyStickDiv ε (K w₁) (K w₂) ≤ c) :
    hockeyStickDiv ε (K ∘ₘ μ) (K ∘ₘ ν) ≤ c * hockeyStickDiv ε μ ν := by
  set j := (signedDiffMeasure ε μ ν).toJordanDecomposition
  set μPos := j.posPart
  set μNeg := j.negPart
  have hμPos_compl : μPos S₁ᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((toJordanDecomposition_posPart_le_measure ε μ ν S₁ᶜ).trans_eq hμ)
  have hμNeg_compl : μNeg S₂ᶜ = 0 := by
    have hle := toJordanDecomposition_negPart_le_exp_smul_measure ε μ ν S₂ᶜ
    simp only [smul_apply, hν, smul_zero, nonpos_iff_eq_zero] at hle
    exact hle
  have hbal_univ : 1 + μNeg.real Set.univ = μPos.real Set.univ + Real.exp ε := by
    have h := congrArg (fun m : Measure W ↦ m.real Set.univ)
      (measure_add_toJordanDecomposition_negPart_eq ε μ ν)
    change (μ + μNeg).real Set.univ =
      (μPos + ENNReal.ofReal (Real.exp ε) • ν).real Set.univ at h
    rw [measureReal_add_apply, measureReal_add_apply, probReal_univ,
      measureReal_def (ENNReal.ofReal (Real.exp ε) • ν), smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] at h
    exact h
  have hμPos_le_one : μPos.real Set.univ ≤ 1 := by
    rw [toJordanDecomposition_posPart_real_univ_eq_hockeyStickDiv]
    exact hockeyStickDiv_le_one ε μ ν
  have hexp_ge_one : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hmass_ineq : Real.exp ε * μPos.real Set.univ ≤ μNeg.real Set.univ := by
    have h_nonneg : 0 ≤ (Real.exp ε - 1) * (1 - μPos.real Set.univ) :=
      mul_nonneg (sub_nonneg.mpr hexp_ge_one) (sub_nonneg.mpr hμPos_le_one)
    linarith
  have hmass_ennreal : ENNReal.ofReal (Real.exp ε) * μPos Set.univ ≤ μNeg Set.univ := by
    have h := ENNReal.ofReal_le_ofReal hmass_ineq
    rwa [ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal, ofReal_measureReal] at h
  have hbal_comp : (K ∘ₘ μ) + (K ∘ₘ μNeg) =
      (K ∘ₘ μPos) + ENNReal.ofReal (Real.exp ε) • (K ∘ₘ ν) := by
    rw [← Measure.comp_add, measure_add_toJordanDecomposition_negPart_eq, Measure.comp_add,
      Measure.comp_smul]
  rw [hockeyStickDiv_le_iff ε (K ∘ₘ μ) (K ∘ₘ ν) (mul_nonneg hc (hockeyStickDiv_nonneg ε μ ν))]
  intro A hA
  have hdiff_eq : (K ∘ₘ μ).real A - Real.exp ε * (K ∘ₘ ν).real A =
      (K ∘ₘ μPos).real A - (K ∘ₘ μNeg).real A := by
    have hA_bal := congrArg (fun m : Measure W' ↦ m.real A) hbal_comp
    change ((K ∘ₘ μ) + (K ∘ₘ μNeg)).real A =
      ((K ∘ₘ μPos) + ENNReal.ofReal (Real.exp ε) • (K ∘ₘ ν)).real A at hA_bal
    rw [measureReal_add_apply, measureReal_add_apply,
      measureReal_def (ENNReal.ofReal (Real.exp ε) • (K ∘ₘ ν)), smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), ← measureReal_def] at hA_bal
    linarith
  rw [hdiff_eq, ← toJordanDecomposition_posPart_real_univ_eq_hockeyStickDiv]
  by_cases hμPos_zero : μPos Set.univ = 0
  · have hA_zero : (K ∘ₘ μPos) A = 0 := by
      have hle : (K ∘ₘ μPos) A ≤ (K ∘ₘ μPos) Set.univ := measure_mono (subset_univ A)
      rw [Measure.comp_apply_univ, hμPos_zero, nonpos_iff_eq_zero] at hle
      exact hle
    have hreal_zero : (K ∘ₘ μPos).real A = 0 := by simp [measureReal_def, hA_zero]
    have hμPos_real_zero : μPos.real Set.univ = 0 := by simp [measureReal_def, hμPos_zero]
    rw [hreal_zero, hμPos_real_zero, mul_zero]
    linarith [@measureReal_nonneg W' _ (K ∘ₘ μNeg) A]
  · have hμPos_pos : 0 < μPos.real Set.univ :=
      ENNReal.toReal_pos hμPos_zero (measure_ne_top μPos Set.univ)
    have hμNeg_pos : 0 < μNeg.real Set.univ :=
      (mul_pos (Real.exp_pos ε) hμPos_pos).trans_le hmass_ineq
    have h_step1 : ∀ w₂ ∈ S₂,
        (K ∘ₘ μPos) A ≤
          ENNReal.ofReal c * μPos Set.univ +
            (ENNReal.ofReal (Real.exp ε) * μPos Set.univ) * K w₂ A := by
      intro w₂ hw₂
      rw [Measure.bind_apply hA K.aemeasurable]
      have hae₁ : ∀ᵐ w₁ ∂μPos, w₁ ∈ S₁ := ae_iff.mpr hμPos_compl
      have hae_le : ∀ᵐ w₁ ∂μPos,
          K w₁ A ≤ ENNReal.ofReal c + ENNReal.ofReal (Real.exp ε) * K w₂ A := by
        filter_upwards [hae₁] with w₁ hw₁
        have h_real : (K w₁).real A ≤ c + Real.exp ε * (K w₂).real A := by
          linarith [sub_exp_mul_le_hockeyStickDiv ε (K w₁) (K w₂) hA, hK w₁ hw₁ w₂ hw₂]
        have h_ofReal := ENNReal.ofReal_le_ofReal h_real
        rwa [ofReal_measureReal,
          ENNReal.ofReal_add hc (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg),
          ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at h_ofReal
      calc
        ∫⁻ w₁, K w₁ A ∂μPos ≤
            ∫⁻ _w₁, (ENNReal.ofReal c + ENNReal.ofReal (Real.exp ε) * K w₂ A) ∂μPos :=
          lintegral_mono_ae hae_le
        _ = ENNReal.ofReal c * μPos Set.univ +
              (ENNReal.ofReal (Real.exp ε) * μPos Set.univ) * K w₂ A := by
          rw [lintegral_const, add_mul]
          ring
    have hae₂ : ∀ᵐ w₂ ∂μNeg, w₂ ∈ S₂ := ae_iff.mpr hμNeg_compl
    have hae_le₂ : ∀ᵐ w₂ ∂μNeg,
        (K ∘ₘ μPos) A ≤
          ENNReal.ofReal c * μPos Set.univ +
            (ENNReal.ofReal (Real.exp ε) * μPos Set.univ) * K w₂ A := by
      filter_upwards [hae₂] with w₂ hw₂ using h_step1 w₂ hw₂
    have h_step2 :
        (K ∘ₘ μPos) A * μNeg Set.univ ≤
          (ENNReal.ofReal c * μPos Set.univ) * μNeg Set.univ +
            μNeg Set.univ * (K ∘ₘ μNeg) A := by
      calc
        (K ∘ₘ μPos) A * μNeg Set.univ = ∫⁻ _w₂, (K ∘ₘ μPos) A ∂μNeg := (lintegral_const _).symm
        _ ≤ ∫⁻ w₂, (ENNReal.ofReal c * μPos Set.univ +
              (ENNReal.ofReal (Real.exp ε) * μPos Set.univ) * K w₂ A) ∂μNeg :=
          lintegral_mono_ae hae_le₂
        _ = (ENNReal.ofReal c * μPos Set.univ) * μNeg Set.univ +
              (ENNReal.ofReal (Real.exp ε) * μPos Set.univ) * (K ∘ₘ μNeg) A := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_const_mul _ (K.measurable_coe hA),
            Measure.bind_apply hA K.aemeasurable]
        _ ≤ (ENNReal.ofReal c * μPos Set.univ) * μNeg Set.univ +
              μNeg Set.univ * (K ∘ₘ μNeg) A := by
          gcongr
    have h_top1 : (ENNReal.ofReal c * μPos Set.univ) * μNeg Set.univ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μPos Set.univ))
        (measure_ne_top μNeg Set.univ)
    have h_top2 : μNeg Set.univ * (K ∘ₘ μNeg) A ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top μNeg Set.univ) (measure_ne_top (K ∘ₘ μNeg) A)
    have h_real2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_top1, h_top2⟩) h_step2
    rw [ENNReal.toReal_mul, ENNReal.toReal_add h_top1 h_top2,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
      ENNReal.toReal_mul] at h_real2
    change (K ∘ₘ μPos).real A * μNeg.real Set.univ ≤
      c * μPos.real Set.univ * μNeg.real Set.univ + μNeg.real Set.univ * (K ∘ₘ μNeg).real A
      at h_real2
    have h_div : ((K ∘ₘ μPos).real A - (K ∘ₘ μNeg).real A) * μNeg.real Set.univ ≤
        (c * μPos.real Set.univ) * μNeg.real Set.univ := by
      linarith
    exact le_of_mul_le_mul_right h_div hμNeg_pos

/-- **Strong data-processing inequality via `pairwiseContractionCoeff`**
(Section II.B, lines 176–179): for $\varepsilon \ge 0$, $S \subseteq W$, probability
measures $\mu, \nu$ supported on $S$ ($\mu(S^c) = \nu(S^c) = 0$), and Markov kernel $\mathsf{K}$,
$$\mathsf{E}_\varepsilon(\mathsf{K}\mu \Vert \mathsf{K}\nu) \le
  \left(\sup_{w_1, w_2 \in S} \mathsf{E}_\varepsilon(\mathsf{K}(w_1) \Vert \mathsf{K}(w_2))\right)
  \mathsf{E}_\varepsilon(\mu \Vert \nu).$$ -/
theorem hockeyStickDiv_comp_le_pairwiseContractionCoeff_mul {W W' : Type*}
    [MeasurableSpace W] [MeasurableSpace W'] {ε : ℝ} (hε : 0 ≤ ε)
    {S : Set W}
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0) (K : Kernel W W') [IsMarkovKernel K] :
    hockeyStickDiv ε (K ∘ₘ μ) (K ∘ₘ ν) ≤
      pairwiseContractionCoeff ε S K * hockeyStickDiv ε μ ν :=
  hockeyStickDiv_comp_le_of_pairwise_le hε μ ν hμ hν K
    (pairwiseContractionCoeff_nonneg ε S K)
    fun _ hw₁ _ hw₂ ↦ hockeyStickDiv_apply_le_pairwiseContractionCoeff ε S K hw₁ hw₂

/-- Upper bound half of Asoodeh et al. Theorem 2:
$\eta_\varepsilon(\mathsf{K}) \le
\sup_{w_1, w_2 \in S} \mathsf{E}_\varepsilon(\mathsf{K}(w_1) \Vert \mathsf{K}(w_2))$. -/
theorem contractionCoeff_le_pairwiseContractionCoeff {W W' : Type*}
    [MeasurableSpace W] [MeasurableSpace W'] {ε : ℝ} (hε : 0 ≤ ε)
    (S : Set W) (K : Kernel W W') [IsMarkovKernel K] :
    contractionCoeff ε S K ≤ pairwiseContractionCoeff ε S K := by
  have h_nonneg := pairwiseContractionCoeff_nonneg ε S K
  rw [contractionCoeff_def]
  refine Real.iSup_le (fun μ ↦ Real.iSup_le (fun hμ_prob ↦ Real.iSup_le (fun hμ_supp ↦
    Real.iSup_le (fun ν ↦ Real.iSup_le (fun hν_prob ↦ Real.iSup_le (fun hν_supp ↦
      Real.iSup_le (fun hne ↦ ?_) h_nonneg) h_nonneg) h_nonneg) h_nonneg)
    h_nonneg) h_nonneg) h_nonneg
  have hpos : 0 < hockeyStickDiv ε μ ν :=
    lt_of_le_of_ne (hockeyStickDiv_nonneg ε μ ν) (Ne.symm hne)
  rw [div_le_iff₀ hpos]
  exact hockeyStickDiv_comp_le_pairwiseContractionCoeff_mul hε μ ν hμ_supp hν_supp K

/-- `contractionCoeff` is always nonnegative. -/
theorem contractionCoeff_nonneg {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
    (ε : ℝ) (S : Set W) (K : Kernel W W') :
    0 ≤ contractionCoeff ε S K := by
  rw [contractionCoeff_def]
  exact Real.iSup_nonneg fun μ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun ν ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
      Real.iSup_nonneg fun _ ↦
        div_nonneg (hockeyStickDiv_nonneg ε (K ∘ₘ μ) (K ∘ₘ ν)) (hockeyStickDiv_nonneg ε μ ν)

/-- **Asoodeh et al. Theorem 2 (`\cite[Theorem 2]{asoodeh2020online}`, Section II.B, line 177)**:
for $\varepsilon \ge 0$, measurable $S \subseteq W$ on a measurable space with measurable
singletons, and Markov kernel $\mathsf{K} : W \rightsquigarrow W'$,
$$\eta_\varepsilon(\mathsf{K}) =
  \sup_{w_1, w_2 \in S} \mathsf{E}_\varepsilon(\mathsf{K}(w_1) \Vert \mathsf{K}(w_2)).$$ -/
theorem contractionCoeff_eq_pairwiseContractionCoeff {W W' : Type*}
    [MeasurableSpace W] [MeasurableSingletonClass W] [MeasurableSpace W']
    {ε : ℝ} (hε : 0 ≤ ε) {S : Set W} (hS : MeasurableSet S)
    (K : Kernel W W') [IsMarkovKernel K] :
    contractionCoeff ε S K = pairwiseContractionCoeff ε S K := by
  refine le_antisymm (contractionCoeff_le_pairwiseContractionCoeff hε S K) ?_
  have h_nonneg : 0 ≤ contractionCoeff ε S K := contractionCoeff_nonneg ε S K
  rw [pairwiseContractionCoeff_def]
  refine Real.iSup_le (fun w₁ ↦ Real.iSup_le (fun hw₁ ↦ Real.iSup_le (fun w₂ ↦
    Real.iSup_le (fun hw₂ ↦ ?_) h_nonneg) h_nonneg) h_nonneg) h_nonneg
  by_cases hzero : hockeyStickDiv ε (K w₁) (K w₂) = 0
  · rw [hzero]
    exact h_nonneg
  · have hwne : w₁ ≠ w₂ := by
      rintro rfl
      exact hzero (hockeyStickDiv_self_of_nonneg hε (K w₁))
    set μ := Measure.dirac w₁
    set ν := Measure.dirac w₂
    have hμ_supp : μ Sᶜ = 0 := by
      rw [Measure.dirac_apply' w₁ hS.compl, Set.indicator_of_notMem (by simpa using hw₁)]
    have hν_supp : ν Sᶜ = 0 := by
      rw [Measure.dirac_apply' w₂ hS.compl, Set.indicator_of_notMem (by simpa using hw₂)]
    have hμν_one : hockeyStickDiv ε μ ν = 1 := by
      refine le_antisymm (hockeyStickDiv_le_one ε μ ν) ?_
      have h_sing := sub_exp_mul_le_hockeyStickDiv ε μ ν (measurableSet_singleton w₁)
      have hμ_sing : μ.real {w₁} = 1 := by simp [μ]
      have hν_sing : ν.real {w₁} = 0 := by simp [ν, hwne.symm]
      rw [hμ_sing, hν_sing, mul_zero, sub_zero] at h_sing
      exact h_sing
    have hne : hockeyStickDiv ε μ ν ≠ 0 := by rw [hμν_one]; exact one_ne_zero
    have hcomp₁ : K ∘ₘ μ = K w₁ := Measure.dirac_bind K.measurable w₁
    have hcomp₂ : K ∘ₘ ν = K w₂ := Measure.dirac_bind K.measurable w₂
    have h_ratio_eq :
        hockeyStickDiv ε (K w₁) (K w₂) =
          hockeyStickDiv ε (K ∘ₘ μ) (K ∘ₘ ν) / hockeyStickDiv ε μ ν := by
      rw [hcomp₁, hcomp₂, hμν_one, div_one]
    rw [h_ratio_eq, contractionCoeff_def]
    let f (m₁ : Measure W) (hm₁ : IsProbabilityMeasure m₁) (hs₁ : m₁ Sᶜ = 0)
        (m₂ : Measure W) (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0)
        (h : hockeyStickDiv ε m₁ m₂ ≠ 0) : ℝ :=
      hockeyStickDiv ε (K ∘ₘ m₁) (K ∘ₘ m₂) / hockeyStickDiv ε m₁ m₂
    have h_f_le (m₁ : Measure W) (hm₁ : IsProbabilityMeasure m₁) (hs₁ : m₁ Sᶜ = 0)
        (m₂ : Measure W) (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0)
        (h : hockeyStickDiv ε m₁ m₂ ≠ 0) :
        f m₁ hm₁ hs₁ m₂ hm₂ hs₂ h ≤ 1 := by
      have hpos : 0 < hockeyStickDiv ε m₁ m₂ :=
        lt_of_le_of_ne (hockeyStickDiv_nonneg ε m₁ m₂) (Ne.symm h)
      dsimp [f]
      rw [div_le_iff₀ hpos, one_mul]
      exact hockeyStickDiv_comp_le ε m₁ m₂ K
    have hμ_prob : IsProbabilityMeasure μ := inferInstance
    have hν_prob : IsProbabilityMeasure ν := inferInstance
    have h1 : f μ hμ_prob hμ_supp ν hν_prob hν_supp hne ≤
        ⨆ (h : hockeyStickDiv ε μ ν ≠ 0), f μ hμ_prob hμ_supp ν hν_prob hν_supp h :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr fun h ↦ h_f_le μ hμ_prob hμ_supp ν hν_prob hν_supp h⟩
        hne
    have h2 : (⨆ (h : hockeyStickDiv ε μ ν ≠ 0), f μ hμ_prob hμ_supp ν hν_prob hν_supp h) ≤
        ⨆ (hs₂ : ν Sᶜ = 0) (h : hockeyStickDiv ε μ ν ≠ 0),
          f μ hμ_prob hμ_supp ν hν_prob hs₂ h :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr fun hs₂ ↦ Real.iSup_le
        (fun h ↦ h_f_le μ hμ_prob hμ_supp ν hν_prob hs₂ h) zero_le_one⟩ hν_supp
    have h3 : (⨆ (hs₂ : ν Sᶜ = 0) (h : hockeyStickDiv ε μ ν ≠ 0),
          f μ hμ_prob hμ_supp ν hν_prob hs₂ h) ≤
        ⨆ (hm₂ : IsProbabilityMeasure ν) (hs₂ : ν Sᶜ = 0) (h : hockeyStickDiv ε μ ν ≠ 0),
          f μ hμ_prob hμ_supp ν hm₂ hs₂ h :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr fun hm₂ ↦ Real.iSup_le (fun hs₂ ↦ Real.iSup_le
        (fun h ↦ h_f_le μ hμ_prob hμ_supp ν hm₂ hs₂ h) zero_le_one) zero_le_one⟩ hν_prob
    have h4 : (⨆ (hm₂ : IsProbabilityMeasure ν) (hs₂ : ν Sᶜ = 0) (h : hockeyStickDiv ε μ ν ≠ 0),
          f μ hμ_prob hμ_supp ν hm₂ hs₂ h) ≤
        ⨆ (m₂ : Measure W) (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0)
          (h : hockeyStickDiv ε μ m₂ ≠ 0), f μ hμ_prob hμ_supp m₂ hm₂ hs₂ h :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr fun m₂ ↦ Real.iSup_le (fun hm₂ ↦ Real.iSup_le
        (fun hs₂ ↦ Real.iSup_le (fun h ↦ h_f_le μ hμ_prob hμ_supp m₂ hm₂ hs₂ h) zero_le_one)
        zero_le_one) zero_le_one⟩ ν
    have h5 : (⨆ (m₂ : Measure W) (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0)
          (h : hockeyStickDiv ε μ m₂ ≠ 0), f μ hμ_prob hμ_supp m₂ hm₂ hs₂ h) ≤
        ⨆ (hs₁ : μ Sᶜ = 0) (m₂ : Measure W) (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0)
          (h : hockeyStickDiv ε μ m₂ ≠ 0), f μ hμ_prob hs₁ m₂ hm₂ hs₂ h :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr fun hs₁ ↦ Real.iSup_le (fun m₂ ↦ Real.iSup_le
        (fun hm₂ ↦ Real.iSup_le (fun hs₂ ↦ Real.iSup_le
          (fun h ↦ h_f_le μ hμ_prob hs₁ m₂ hm₂ hs₂ h) zero_le_one) zero_le_one)
        zero_le_one) zero_le_one⟩ hμ_supp
    have h6 : (⨆ (hs₁ : μ Sᶜ = 0) (m₂ : Measure W) (hm₂ : IsProbabilityMeasure m₂)
          (hs₂ : m₂ Sᶜ = 0) (h : hockeyStickDiv ε μ m₂ ≠ 0), f μ hμ_prob hs₁ m₂ hm₂ hs₂ h) ≤
        ⨆ (hm₁ : IsProbabilityMeasure μ) (hs₁ : μ Sᶜ = 0) (m₂ : Measure W)
          (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0) (h : hockeyStickDiv ε μ m₂ ≠ 0),
          f μ hm₁ hs₁ m₂ hm₂ hs₂ h :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr fun hm₁ ↦ Real.iSup_le (fun hs₁ ↦ Real.iSup_le
        (fun m₂ ↦ Real.iSup_le (fun hm₂ ↦ Real.iSup_le (fun hs₂ ↦ Real.iSup_le
          (fun h ↦ h_f_le μ hm₁ hs₁ m₂ hm₂ hs₂ h) zero_le_one) zero_le_one)
        zero_le_one) zero_le_one) zero_le_one⟩ hμ_prob
    have h7 : (⨆ (hm₁ : IsProbabilityMeasure μ) (hs₁ : μ Sᶜ = 0) (m₂ : Measure W)
          (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0) (h : hockeyStickDiv ε μ m₂ ≠ 0),
          f μ hm₁ hs₁ m₂ hm₂ hs₂ h) ≤
        ⨆ (m₁ : Measure W) (hm₁ : IsProbabilityMeasure m₁) (hs₁ : m₁ Sᶜ = 0) (m₂ : Measure W)
          (hm₂ : IsProbabilityMeasure m₂) (hs₂ : m₂ Sᶜ = 0) (h : hockeyStickDiv ε m₁ m₂ ≠ 0),
          f m₁ hm₁ hs₁ m₂ hm₂ hs₂ h :=
      le_ciSup ⟨1, Set.forall_mem_range.mpr fun m₁ ↦ Real.iSup_le (fun hm₁ ↦ Real.iSup_le
        (fun hs₁ ↦ Real.iSup_le (fun m₂ ↦ Real.iSup_le (fun hm₂ ↦ Real.iSup_le
          (fun hs₂ ↦ Real.iSup_le (fun h ↦ h_f_le m₁ hm₁ hs₁ m₂ hm₂ hs₂ h) zero_le_one)
          zero_le_one) zero_le_one) zero_le_one) zero_le_one) zero_le_one⟩ μ
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

/-- **Privacy amplification by post-processing with a contractive Markov kernel**
(Section II.B, lines 177–179): if $M$ is $(\varepsilon, \delta)$-differentially private with output
distributions supported on $S \subseteq W$ and $\mathsf{K} : W \rightsquigarrow W'$ is a Markov
kernel, then $x \mapsto \mathsf{K} M(x)$ is $(\varepsilon, \delta')$-differentially private with
$\delta' = \delta \sup_{w_1, w_2 \in S}
\mathsf{E}_\varepsilon(\mathsf{K}(w_1) \Vert \mathsf{K}(w_2))$. -/
theorem isDifferentiallyPrivate_postprocess_contraction {n : ℕ} {X W W' : Type*}
    [MeasurableSpace W] [MeasurableSpace W'] {ε δ : ℝ} (hε : 0 ≤ ε)
    {S : Set W}
    {M : (Fin n → X) → Measure W} [∀ x, IsProbabilityMeasure (M x)]
    (hM_supp : ∀ x, M x Sᶜ = 0) (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (K : Kernel W W') [IsMarkovKernel K] :
    InformationTheory.IsDifferentiallyPrivate (fun x ↦ K ∘ₘ M x) ε
      (δ * pairwiseContractionCoeff ε S K) := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro x x' hxx'
  have hδ : 0 ≤ δ := by
    have h0 := ((InformationTheory.isDifferentiallyPrivate_iff M ε δ).mp hM x x' hxx')
    have h1 := (h0.approxIndistinguishableReal MeasurableSet.empty).le_exp_mul_add_left
    simp only [measureReal_empty, mul_zero, zero_add] at h1
    exact h1
  have hη : 0 ≤ pairwiseContractionCoeff ε S K := pairwiseContractionCoeff_nonneg ε S K
  rw [isApproxIndistinguishable_iff_hockeyStickDiv_le (mul_nonneg hδ hη)]
  have hM' := (isDifferentiallyPrivate_iff_hockeyStickDiv_le hδ M).mp hM
  refine ⟨?_, ?_⟩
  · calc
      hockeyStickDiv ε (K ∘ₘ M x) (K ∘ₘ M x') ≤
          pairwiseContractionCoeff ε S K * hockeyStickDiv ε (M x) (M x') :=
        hockeyStickDiv_comp_le_pairwiseContractionCoeff_mul hε (M x) (M x')
          (hM_supp x) (hM_supp x') K
      _ ≤ pairwiseContractionCoeff ε S K * δ :=
        mul_le_mul_of_nonneg_left (hM' hxx') hη
      _ = δ * pairwiseContractionCoeff ε S K := mul_comm _ _
  · calc
      hockeyStickDiv ε (K ∘ₘ M x') (K ∘ₘ M x) ≤
          pairwiseContractionCoeff ε S K * hockeyStickDiv ε (M x') (M x) :=
        hockeyStickDiv_comp_le_pairwiseContractionCoeff_mul hε (M x') (M x)
          (hM_supp x') (hM_supp x) K
      _ ≤ pairwiseContractionCoeff ε S K * δ :=
        mul_le_mul_of_nonneg_left (hM' hxx'.symm) hη
      _ = δ * pairwiseContractionCoeff ε S K := mul_comm _ _

/-! ### 5. Iterated Kernel Pushforward and Lemma 1 (`\label{Lemma:HSDivergenceRecursion}`) -/

/-- $T$-step iterated distribution pushforward $\mathsf{K}_T \cdots \mathsf{K}_1 \mu_0$ for a
sequence of 1-step transition operators $M_1, M_2, \ldots$ starting from initial distribution
$\mu_0$ (Section I.A, Eq. (3); Section III, Eq. (8)). -/
def iteratedKernelPushforward {W : Type*} [MeasurableSpace W]
    (M : ℕ → Measure W → Measure W) (μ₀ : Measure W) : ℕ → Measure W
  | 0 => μ₀
  | t + 1 => M (t + 1) (iteratedKernelPushforward M μ₀ t)

/-- At $T = 0$, `iteratedKernelPushforward M μ₀ 0 = μ₀`. -/
@[simp, grind =]
theorem iteratedKernelPushforward_zero {W : Type*} [MeasurableSpace W]
    (M : ℕ → Measure W → Measure W) (μ₀ : Measure W) :
    iteratedKernelPushforward M μ₀ 0 = μ₀ :=
  rfl

/-- One-step unfolding of `iteratedKernelPushforward` at $t + 1$. -/
@[simp, grind =]
theorem iteratedKernelPushforward_succ {W : Type*} [MeasurableSpace W]
    (M : ℕ → Measure W → Measure W) (μ₀ : Measure W) (t : ℕ) :
    iteratedKernelPushforward M μ₀ (t + 1) =
      M (t + 1) (iteratedKernelPushforward M μ₀ t) :=
  rfl

/-- If $\mu_0$ is a probability measure and each step $M_t$ preserves probability measures, then
`iteratedKernelPushforward M μ₀ T` is a probability measure for all $T \in \mathbb{N}$. -/
theorem isProbabilityMeasure_iteratedKernelPushforward {W : Type*} [MeasurableSpace W]
    (M : ℕ → Measure W → Measure W)
    (hM : ∀ t (μ : Measure W), IsProbabilityMeasure μ → IsProbabilityMeasure (M t μ))
    (μ₀ : Measure W) [IsProbabilityMeasure μ₀] (T : ℕ) :
    IsProbabilityMeasure (iteratedKernelPushforward M μ₀ T) := by
  induction T with
  | zero =>
    rw [iteratedKernelPushforward_zero]
    infer_instance
  | succ t ih =>
    rw [iteratedKernelPushforward_succ]
    exact hM (t + 1) _ ih

/-- **Lemma 1 (`\label{Lemma:HSDivergenceRecursion}`, lines 226–238, proof lines 497–511)**:
if two coupled iterative processes with step operators $\{M_t\}_{t=1}^T$ and $\{M'_t\}_{t=1}^T$
satisfy the coupled non-linear data-processing inequality
$$\mathsf{E}_\varepsilon(M_t \mu_{t-1} \Vert M'_t \nu_{t-1}) \le
  a_t \mathsf{E}_\varepsilon(\mu_{t-1} \Vert \nu_{t-1}) + b_t$$
with $a_t \ge 0$ for every $t \in \{1, \ldots, T\}$, then
$$\mathsf{E}_\varepsilon(\mathsf{K}_T \cdots \mathsf{K}_1 \mu_0 \Vert
  \mathsf{K}'_T \cdots \mathsf{K}'_1 \mu'_0) \le
  \left[\prod_{t=1}^T a_t\right] \mathsf{E}_\varepsilon(\mu_0 \Vert \mu'_0) +
  \sum_{t=1}^T b_t \prod_{j=t+1}^T a_j.$$ -/
theorem hockeyStickDiv_iteratedKernelPushforward_le {W : Type*} [MeasurableSpace W]
    (ε : ℝ) (M M' : ℕ → Measure W → Measure W) (μ₀ μ₀' : Measure W)
    (a b : ℕ → ℝ) (T : ℕ) (ha : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t)
    (hrec : ∀ t ∈ Finset.Icc 1 T,
      hockeyStickDiv ε (M t (iteratedKernelPushforward M μ₀ (t - 1)))
        (M' t (iteratedKernelPushforward M' μ₀' (t - 1))) ≤
        a t * hockeyStickDiv ε (iteratedKernelPushforward M μ₀ (t - 1))
          (iteratedKernelPushforward M' μ₀' (t - 1)) + b t) :
    hockeyStickDiv ε (iteratedKernelPushforward M μ₀ T) (iteratedKernelPushforward M' μ₀' T) ≤
      (∏ t ∈ Finset.Icc 1 T, a t) * hockeyStickDiv ε μ₀ μ₀' +
        ∑ t ∈ Finset.Icc 1 T, b t * ∏ j ∈ Finset.Icc (t + 1) T, a j := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    have ha_sub : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t := fun t ht ↦
      ha t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans
        (Nat.le_succ T)⟩)
    have hrec_sub : ∀ t ∈ Finset.Icc 1 T,
        hockeyStickDiv ε (M t (iteratedKernelPushforward M μ₀ (t - 1)))
          (M' t (iteratedKernelPushforward M' μ₀' (t - 1))) ≤
          a t * hockeyStickDiv ε (iteratedKernelPushforward M μ₀ (t - 1))
            (iteratedKernelPushforward M' μ₀' (t - 1)) + b t := fun t ht ↦
      hrec t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans
        (Nat.le_succ T)⟩)
    have h_ih := ih ha_sub hrec_sub
    have hT1_mem : T + 1 ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have h_step := hrec (T + 1) hT1_mem
    simp only [Nat.add_sub_cancel] at h_step
    have ha_T1 : 0 ≤ a (T + 1) := ha (T + 1) hT1_mem
    have h_prod : ∏ t ∈ Finset.Icc 1 (T + 1), a t =
        (∏ t ∈ Finset.Icc 1 T, a t) * a (T + 1) :=
      Finset.prod_Icc_succ_top (by omega) a
    have h_sum : (∑ t ∈ Finset.Icc 1 (T + 1), b t * ∏ j ∈ Finset.Icc (t + 1) (T + 1), a j) =
        a (T + 1) * (∑ t ∈ Finset.Icc 1 T, b t * ∏ j ∈ Finset.Icc (t + 1) T, a j) +
          b (T + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_eq_empty (by omega : ¬ T + 1 + 1 ≤ T + 1),
        Finset.prod_empty, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le : t + 1 ≤ T + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp ht).2
      rw [Finset.prod_Icc_succ_top ht_le]
      ring
    rw [iteratedKernelPushforward_succ, iteratedKernelPushforward_succ, h_prod, h_sum]
    calc
      hockeyStickDiv ε (M (T + 1) (iteratedKernelPushforward M μ₀ T))
          (M' (T + 1) (iteratedKernelPushforward M' μ₀' T)) ≤
          a (T + 1) * hockeyStickDiv ε (iteratedKernelPushforward M μ₀ T)
            (iteratedKernelPushforward M' μ₀' T) + b (T + 1) := h_step
      _ ≤ a (T + 1) * ((∏ t ∈ Finset.Icc 1 T, a t) * hockeyStickDiv ε μ₀ μ₀' +
            ∑ t ∈ Finset.Icc 1 T, b t * ∏ j ∈ Finset.Icc (t + 1) T, a j) + b (T + 1) :=
        add_le_add_left (mul_le_mul_of_nonneg_left h_ih ha_T1) _
      _ = (∏ t ∈ Finset.Icc 1 T, a t) * a (T + 1) * hockeyStickDiv ε μ₀ μ₀' +
            (a (T + 1) * ∑ t ∈ Finset.Icc 1 T, b t * ∏ j ∈ Finset.Icc (t + 1) T, a j +
              b (T + 1)) := by
        ring

/-- Closed-form geometric evaluation of the constant-coefficient Lemma 1 sum:
for $a \neq 1$,
$$\sum_{t=1}^T b \prod_{j=t+1}^T a = \frac{1 - a^T}{1 - a}\, b.$$ -/
theorem sum_Icc_mul_prod_const {a : ℝ} (ha : a ≠ 1) (b : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, b * ∏ _j ∈ Finset.Icc (t + 1) T, a) =
      (1 - a ^ T) / (1 - a) * b := by
  have hsub : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  induction T with
  | zero =>
    simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_eq_empty (by omega : ¬ T + 1 + 1 ≤ T + 1), Finset.prod_empty, mul_one]
    have h_inner :
        (∑ t ∈ Finset.Icc 1 T, b * ∏ _j ∈ Finset.Icc (t + 1) (T + 1), a) =
          (∑ t ∈ Finset.Icc 1 T, b * ∏ _j ∈ Finset.Icc (t + 1) T, a) * a := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le : t + 1 ≤ T + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp ht).2
      rw [Finset.prod_Icc_succ_top ht_le, mul_assoc]
    rw [h_inner, ih, pow_succ]
    field_simp [hsub]
    ring

/-- **Constant-coefficient specialization of Lemma 1**
(Theorems 1 and 2, Section III.A, lines 293–299 and 321–327):
if $\varepsilon \ge 0$, two processes start from the same finite initial distribution $\mu_0$, and
each step $t \in \{1, \ldots, T\}$ satisfies
$\mathsf{E}_\varepsilon(M_t \mu_{t-1} \Vert M'_t \nu_{t-1}) \le
a \mathsf{E}_\varepsilon(\mu_{t-1} \Vert \nu_{t-1}) + b$ with $a \ge 0$ and $a \neq 1$, then
$$\mathsf{E}_\varepsilon(\mathsf{K}_T \cdots \mathsf{K}_1 \mu_0 \Vert
  \mathsf{K}'_T \cdots \mathsf{K}'_1 \mu_0) \le \frac{1 - a^T}{1 - a}\, b.$$ -/
theorem hockeyStickDiv_iteratedKernelPushforward_const_le {W : Type*} [MeasurableSpace W]
    {ε : ℝ} (hε : 0 ≤ ε) (M M' : ℕ → Measure W → Measure W) (μ₀ : Measure W) [IsFiniteMeasure μ₀]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≠ 1) (b : ℝ) (T : ℕ)
    (hrec : ∀ t ∈ Finset.Icc 1 T,
      hockeyStickDiv ε (M t (iteratedKernelPushforward M μ₀ (t - 1)))
        (M' t (iteratedKernelPushforward M' μ₀ (t - 1))) ≤
        a * hockeyStickDiv ε (iteratedKernelPushforward M μ₀ (t - 1))
          (iteratedKernelPushforward M' μ₀ (t - 1)) + b) :
    hockeyStickDiv ε (iteratedKernelPushforward M μ₀ T) (iteratedKernelPushforward M' μ₀ T) ≤
      (1 - a ^ T) / (1 - a) * b := by
  have h1 := hockeyStickDiv_iteratedKernelPushforward_le ε M M' μ₀ μ₀
    (fun _ ↦ a) (fun _ ↦ b) T (fun _ _ ↦ ha0) hrec
  rw [hockeyStickDiv_self_of_nonneg hε μ₀, mul_zero, zero_add,
    sum_Icc_mul_prod_const ha1 b T] at h1
  exact h1

end Papers.arxiv_2305_09903

end
