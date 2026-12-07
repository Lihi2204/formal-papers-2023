module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.DirichletProcess
public import Papers.arxiv_2305_10083.Model

import Papers.arxiv_2305_10083.AbsolutelyContinuous
import Papers.arxiv_2305_10083.StickBreakingLimit

/-!
# Finite-Color Urn Schemes, Block-Diagonal Reinforcement, and Three-Color Classification

This module formalizes finite-color measure-valued Pólya urn sequences ($\mathrm{MVPS}$) in Sariev
and Savov (`arXiv:2305.10083v4`) with atomic initial probability measures and nonnegative matrix
replacement kernels, establishing:

1. **Finite-color base measures and matrix replacement kernels**: `urnProbMeasure`,
   `urnWeightBaseMeasure`, and `urnMatrixKernel` on any finite discrete measurable color space
   `ι`, together with singleton, total-mass, probability, replacement-kernel, and normalized-kernel
   evaluations.
2. **Two-step marginal identity and zero-weight non-reinforcement**: for any exchangeable
   finite-color urn $\mathrm{MVPS}$, the one-step predictive decomposition of $p_i$ holds for every
   color $i$, and any color with zero initial weight ($p_i = 0$) receives zero reinforcement from
   every positive-weight color ($a_{j,i} = 0$ for $p_j > 0$), has zero probability of appearing
   at every draw $n$, and leaves $R_j \ll \nu$ for every color $j$ with $p_j > 0$.
3. **$k$-color block-diagonal characterization and positive-support reduction**: when all initial
   probabilities are strictly positive ($p_i > 0$), exchangeability holds if and only if either the
   replacement matrix is rank-one proportional to $p$ ($a_{i,j} = (\sum_l a_{i,l}) p_j$, the i.i.d.
   regime) or $a$ has a balanced block-diagonal nuance design `IsBlockDiagonalUrnMatrix p m c a`
   along an equivalence relation `c : Setoid ι` (collapsing to
   `∃ c, IsBlockDiagonalUrnMatrix p 1 c a` under unit row sums); for general nonnegative weights
   ($p_i \ge 0$, allowing $p_k = 0$), the restriction to the positive-weight subtype
   $\iota_+ = \{i : \iota // 0 < p_i\}$ satisfies the same dichotomy.
4. **Complete three-color (`Fin 3`) five-family classification, endpoints, and non-vacuity**:
   `IsThreeColorExchangeableMatrix w a` characterizes exchangeability on `Fin 3` via the five
   explicit $3 \times 3$ reinforcement families corresponding to the $B_3 = 5$ set partitions of
   three colors; the rank-one family characterizes i.i.d. sequences with marginal
   `urnWeightBaseMeasure w`, the diagonal Pólya family $m I_3$ with $\theta = w_0 + w_1 + w_2$ has
   $\mathrm{Dirichlet}(w_0/m, w_1/m, w_2/m)$ directing weight vector, and `mvpsTrajLaw` realizes a
   concrete exchangeable non-i.i.d. two-block nuance urn on `Fin 3`.

## Main declarations

- `Papers.arxiv_2305_10083.urnProbMeasure`,
  `Papers.arxiv_2305_10083.urnWeightBaseMeasure`,
  `Papers.arxiv_2305_10083.urnMatrixKernel`,
  `Papers.arxiv_2305_10083.isProbabilityMeasure_urnProbMeasure`,
  `Papers.arxiv_2305_10083.isProbabilityMeasure_urnWeightBaseMeasure`,
  `Papers.arxiv_2305_10083.isReplacementKernel_urnMatrixKernel`:
  finite-color base probability measures and matrix replacement kernels.
- `Papers.arxiv_2305_10083.IsMVPS.urn_prob_eq_sum_predictive`,
  `Papers.arxiv_2305_10083.IsMVPS.urn_matrix_eq_zero_of_weight_eq_zero`,
  `Papers.arxiv_2305_10083.IsMVPS.urnMatrixKernel_absolutelyContinuous_of_pos`:
  two-step marginal equation, non-reinforcement of zero-initial-weight colors, and absolute
  continuity on positive-weight colors.
- `Papers.arxiv_2305_10083.IsBlockDiagonalUrnMatrix`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_urn_iff_block_diagonal`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_urn_iff_block_diagonal_of_row_sum_eq_one`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_urn_pos_subtype_block_diagonal`:
  positive-weight $k$-color block-diagonal equivalence and general nonnegative-weight
  positive-support reduction.
- `Papers.arxiv_2305_10083.IsThreeColorExchangeableMatrix`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_threeColor_urn_iff`,
  `Papers.arxiv_2305_10083.IsMVPS.threeColor_iid_iff_family_one`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_threeColor_polya`,
  `Papers.arxiv_2305_10083.exists_threeColor_nuance_mvpsTrajLaw_exchangeable_not_iid`:
  three-color five-family classification, i.i.d. and Dirichlet endpoints, and non-vacuity witness.

## Source correspondence

- Section 3.2, Example 3.11 ($k$-color urn, lines 270–321) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `urnProbMeasure`, `urnWeightBaseMeasure`, `urnMatrixKernel`,
  `IsMVPS.urn_prob_eq_sum_predictive`, `IsMVPS.urn_matrix_eq_zero_of_weight_eq_zero`,
  `IsMVPS.urnMatrixKernel_absolutelyContinuous_of_pos`, `IsBlockDiagonalUrnMatrix`,
  `IsMVPS.exchangeable_urn_iff_block_diagonal`,
  `IsMVPS.exchangeable_urn_iff_block_diagonal_of_row_sum_eq_one`,
  `IsMVPS.exchangeable_urn_pos_subtype_block_diagonal`,
  `IsThreeColorExchangeableMatrix`, `IsMVPS.exchangeable_threeColor_urn_iff`,
  `IsMVPS.threeColor_iid_iff_family_one`, `IsMVPS.hasLaw_directing_threeColor_polya`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_10083

/-! ### 1. Finite-Color Base Measures and Matrix Replacement Kernels -/

section FiniteColorCarriers

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- Atomic measure $\sum_{i \in \iota} \mathrm{ofReal}(p_i)\,\delta_i$ on a finite color space
$\iota$ associated with color weights $p : \iota \to \mathbb{R}$. -/
def urnProbMeasure (p : ι → ℝ) : Measure ι :=
  ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i

/-- Unfolding formula for `urnProbMeasure`. -/
lemma urnProbMeasure_def (p : ι → ℝ) :
    urnProbMeasure p = ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i := by
  rfl

section DiscreteCarriers

variable [DiscreteMeasurableSpace ι]

lemma urnProbMeasure_apply (p : ι → ℝ) (B : Set ι) :
    urnProbMeasure p B = ∑ i : ι, B.indicator (fun j ↦ ENNReal.ofReal (p j)) i := by
  rw [urnProbMeasure_def, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' i MeasurableSet.of_discrete]
  by_cases hi : i ∈ B <;> simp [hi]

@[simp, grind =]
lemma urnProbMeasure_apply_singleton (p : ι → ℝ) (i : ι) :
    urnProbMeasure p {i} = ENNReal.ofReal (p i) := by
  classical
  rw [urnProbMeasure_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

lemma urnProbMeasure_real_singleton {p : ι → ℝ} {i : ι} (hpi : 0 ≤ p i) :
    (urnProbMeasure p).real {i} = p i := by
  rw [measureReal_def, urnProbMeasure_apply_singleton, ENNReal.toReal_ofReal hpi]

lemma urnProbMeasure_real_apply {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (B : Set ι) :
    (urnProbMeasure p).real B = ∑ i : ι, B.indicator p i := by
  rw [measureReal_def, urnProbMeasure_apply,
    ENNReal.toReal_sum fun i _ ↦ by by_cases hi : i ∈ B <;> simp [hi]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ B <;> simp [hi, hp i]

lemma urnProbMeasure_real_univ {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (urnProbMeasure p).real Set.univ = ∑ i : ι, p i := by
  simpa using urnProbMeasure_real_apply hp Set.univ

/-- `urnProbMeasure p` is a probability measure whenever $p_i \ge 0$ for all $i$ and
$\sum_i p_i = 1$. -/
theorem isProbabilityMeasure_urnProbMeasure {p : ι → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : ι, p i = 1) :
    IsProbabilityMeasure (urnProbMeasure p) := by
  refine ⟨?_⟩
  rw [urnProbMeasure_apply]
  simp only [indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp_nonneg i, hp_sum, ENNReal.ofReal_one]

/-- Normalized initial-composition measure $\sum_{i \in \iota} \frac{w_i}{\sum_j w_j}\,\delta_i$
associated with initial ball weights $w : \iota \to \mathbb{R}$. -/
def urnWeightBaseMeasure (w : ι → ℝ) : Measure ι :=
  urnProbMeasure fun i ↦ w i / ∑ j : ι, w j

omit [DiscreteMeasurableSpace ι] in
/-- Unfolding formula for `urnWeightBaseMeasure`. -/
lemma urnWeightBaseMeasure_def (w : ι → ℝ) :
    urnWeightBaseMeasure w = urnProbMeasure fun i ↦ w i / ∑ j : ι, w j := by
  rfl

@[simp, grind =]
lemma urnWeightBaseMeasure_apply_singleton (w : ι → ℝ) (i : ι) :
    urnWeightBaseMeasure w {i} = ENNReal.ofReal (w i / ∑ j : ι, w j) := by
  rw [urnWeightBaseMeasure_def, urnProbMeasure_apply_singleton]

lemma urnWeightBaseMeasure_real_singleton {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hpos : 0 < ∑ j : ι, w j) (i : ι) :
    (urnWeightBaseMeasure w).real {i} = w i / ∑ j : ι, w j :=
  urnProbMeasure_real_singleton (div_nonneg (hw i) hpos.le)

/-- `urnWeightBaseMeasure w` is a probability measure whenever $w_i \ge 0$ for all $i$ and
$\sum_j w_j > 0$. -/
theorem isProbabilityMeasure_urnWeightBaseMeasure {w : ι → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_pos : 0 < ∑ j : ι, w j) :
    IsProbabilityMeasure (urnWeightBaseMeasure w) :=
  isProbabilityMeasure_urnProbMeasure (fun i ↦ div_nonneg (hw_nonneg i) hw_pos.le)
    (by rw [← Finset.sum_div, div_self hw_pos.ne'])

/-- Matrix replacement kernel sending observed color $i \in \iota$ to the atomic reinforcement
measure $\sum_{j \in \iota} \mathrm{ofReal}(a_{i,j})\,\delta_j$. -/
def urnMatrixKernel (a : ι → ι → ℝ) : Kernel ι ι where
  toFun i := ∑ j : ι, ENNReal.ofReal (a i j) • Measure.dirac j
  measurable' := Measurable.of_discrete

/-- Unfolding formula for `urnMatrixKernel`. -/
lemma urnMatrixKernel_def (a : ι → ι → ℝ) :
    (urnMatrixKernel a : ι → Measure ι) =
      fun i ↦ ∑ j : ι, ENNReal.ofReal (a i j) • Measure.dirac j := by
  rfl

@[simp, grind =]
lemma urnMatrixKernel_apply (a : ι → ι → ℝ) (i : ι) :
    urnMatrixKernel a i = urnProbMeasure (a i) := by
  rfl

lemma urnMatrixKernel_apply_singleton (a : ι → ι → ℝ) (i j : ι) :
    urnMatrixKernel a i {j} = ENNReal.ofReal (a i j) := by
  simp

lemma urnMatrixKernel_real_singleton {a : ι → ι → ℝ} {i j : ι} (haij : 0 ≤ a i j) :
    (urnMatrixKernel a i).real {j} = a i j := by
  rw [urnMatrixKernel_apply, urnProbMeasure_real_singleton haij]

lemma urnMatrixKernel_real_univ {a : ι → ι → ℝ} {i : ι} (hai : ∀ j, 0 ≤ a i j) :
    (urnMatrixKernel a i).real Set.univ = ∑ j : ι, a i j := by
  rw [urnMatrixKernel_apply, urnProbMeasure_real_univ hai]

private lemma isFiniteMeasure_urnProbMeasure (p : ι → ℝ) :
    IsFiniteMeasure (urnProbMeasure p) := by
  refine ⟨?_⟩
  rw [urnProbMeasure_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ by simp [ENNReal.ofReal_lt_top]

/-- `urnMatrixKernel a` is a replacement kernel whenever all entries $a_{i,j}$ are nonnegative and
every row sum $\sum_j a_{i,j}$ is strictly positive. -/
theorem isReplacementKernel_urnMatrixKernel {a : ι → ι → ℝ} (ha_nonneg : ∀ i j, 0 ≤ a i j)
    (ha_row : ∀ i, 0 < ∑ j : ι, a i j) :
    IsReplacementKernel (urnMatrixKernel a) := by
  rw [isReplacementKernel_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ⟨fun h0 ↦ ?_⟩⟩
  · rw [urnMatrixKernel_apply]
    exact isFiniteMeasure_urnProbMeasure (a i)
  · have huniv : (urnMatrixKernel a i).real Set.univ = 0 := by simp [h0]
    rw [urnMatrixKernel_real_univ (ha_nonneg i)] at huniv
    exact (ha_row i).ne' huniv

/-- Real singleton evaluation of the normalized matrix replacement kernel:
$(\mathrm{normalizeKernel}(\mathrm{urnMatrixKernel}\,a)\,i(\{j\}))_{\mathbb{R}} =
a_{i,j} / \sum_l a_{i,l}$ when row $i$ is nonnegative. -/
theorem normalizeKernel_urnMatrixKernel_real_singleton {a : ι → ι → ℝ} {i : ι}
    (hai : ∀ l, 0 ≤ a i l) (j : ι) :
    (normalizeKernel (urnMatrixKernel a) i).real {j} = a i j / ∑ l : ι, a i l := by
  rw [normalizeKernel_real_apply, urnMatrixKernel_real_singleton (hai j),
    urnMatrixKernel_real_univ hai]

end DiscreteCarriers

end FiniteColorCarriers

/-! ### 2. Two-Step Marginal Identity and Zero-Weight Non-Reinforcement -/

section MarginalAndZeroWeight

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι]

private lemma integral_urnProbMeasure {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (f : ι → ℝ) :
    ∫ j, f j ∂(urnProbMeasure p) = ∑ j : ι, p j * f j := by
  have : IsFiniteMeasure (urnProbMeasure p) := isFiniteMeasure_urnProbMeasure p
  rw [urnProbMeasure_def, integral_finsetSum_measure fun j _ ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (p j) • Measure.dirac j) :=
      ⟨by simp [smul_apply, ENNReal.ofReal_lt_top]⟩
    exact Integrable.of_finite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hp j)]

private lemma sum_urnProbMeasure_eq_one {p : ι → ℝ} [IsProbabilityMeasure (urnProbMeasure p)]
    (hp : ∀ j, 0 ≤ p j) :
    ∑ j : ι, p j = 1 := by
  rw [← urnProbMeasure_real_univ hp, probReal_univ]

private lemma row_sum_pos_of_isReplacementKernel {a : ι → ι → ℝ}
    (hR : IsReplacementKernel (urnMatrixKernel a)) (ha : ∀ i j, 0 ≤ a i j) (i : ι) :
    0 < ∑ l : ι, a i l := by
  rw [← urnMatrixKernel_real_univ (ha i)]
  exact hR.measureReal_univ_pos i

/-- **Two-step marginal equation for exchangeable finite-color urns**: for any exchangeable
$\mathrm{MVPS}(\theta, \mathrm{urnProbMeasure}\,p, \mathrm{urnMatrixKernel}\,a)$ with $p_j \ge 0$
and $a_{j,l} \ge 0$, every color $i \in \iota$ satisfies
$p_i = \sum_{j \in \iota} p_j \frac{\theta p_i + a_{j,i}}{\theta + \sum_l a_{j,l}}$. -/
theorem IsMVPS.urn_prob_eq_sum_predictive
    {P : Measure Ω} {X : ℕ → Ω → ι} {θ : ℝ} {p : ι → ℝ} {a : ι → ι → ℝ}
    (h : IsMVPS P X θ (urnProbMeasure p) (urnMatrixKernel a))
    (hexch : TauCeti.Probability.Exchangeable P X)
    (hp_nonneg : ∀ j, 0 ≤ p j) (ha_nonneg : ∀ j l, 0 ≤ a j l) (i : ι) :
    p i = ∑ j : ι, p j * ((θ * p i + a j i) / (θ + ∑ l : ι, a j l)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure (urnProbMeasure p) := h.isProbabilityMeasure_base
  have h1_map : P.map (X 1) = urnProbMeasure p := h.map_coord_eq_of_exchangeable hexch 1
  have hlhs : p i = ∫ ω, (X 1 ⁻¹' ({i} : Set ι)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [integral_indicator (h.measurable_coord 1 (measurableSet_singleton i)),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      ← Measure.map_apply (h.measurable_coord 1) (measurableSet_singleton i), h1_map,
      ← measureReal_def, urnProbMeasure_real_singleton (hp_nonneg i)]
  nth_rw 1 [hlhs]
  rw [← integral_condExp (prefixSigma_le h.measurable_coord 1),
    integral_congr_ae (h.condExp_eq le_rfl (measurableSet_singleton i))]
  let g (j : ι) : ℝ := (θ * p i + a j i) / (θ + ∑ l : ι, a j l)
  have hpred (ω : Ω) :
      (mvpsPredictiveKernel θ (urnProbMeasure p) (urnMatrixKernel a) 1
        (prefixTuple X 1 ω)).real {i} = g (X 0 ω) := by
    have hpre : prefixTuple X 1 ω = fun _ : Fin 1 ↦ X 0 ω :=
      funext fun k ↦ by fin_cases k; exact prefixTuple_apply X 1 ω 0
    rw [hpre, mvpsPredictiveKernel_one_real_apply h.theta_pos (urnProbMeasure p)
      h.isReplacementKernel.isFiniteMeasure (X 0 ω) {i},
      urnProbMeasure_real_singleton (hp_nonneg i),
      urnMatrixKernel_real_singleton (ha_nonneg (X 0 ω) i),
      urnMatrixKernel_real_univ (ha_nonneg (X 0 ω))]
  simp_rw [hpred]
  have hg_meas : Measurable g := Measurable.of_discrete
  rw [← integral_map (h.measurable_coord 0).aemeasurable hg_meas.aestronglyMeasurable,
    h.hasLaw_zero.map_eq, integral_urnProbMeasure hp_nonneg]

/-- **Zero-initial-weight non-reinforcement and non-appearance**: in any exchangeable
$\mathrm{MVPS}(\theta, \mathrm{urnProbMeasure}\,p, \mathrm{urnMatrixKernel}\,a)$ with $p_j \ge 0$
and $a_{j,l} \ge 0$, if $p_i = 0$, then $a_{j,i} = 0$ for every color $j$ with $p_j > 0$, and
$P(X_n = i) = 0$ at every time $n \in \mathbb{N}$. -/
theorem IsMVPS.urn_matrix_eq_zero_of_weight_eq_zero
    {P : Measure Ω} {X : ℕ → Ω → ι} {θ : ℝ} {p : ι → ℝ} {a : ι → ι → ℝ}
    (h : IsMVPS P X θ (urnProbMeasure p) (urnMatrixKernel a))
    (hexch : TauCeti.Probability.Exchangeable P X)
    (hp_nonneg : ∀ j, 0 ≤ p j) (ha_nonneg : ∀ j l, 0 ≤ a j l)
    {i : ι} (hpi : p i = 0) :
    (∀ j : ι, 0 < p j → a j i = 0) ∧ ∀ n : ℕ, P {ω | X n ω = i} = 0 := by
  refine ⟨fun j hpj ↦ ?_, fun n ↦ ?_⟩
  · have hid := h.urn_prob_eq_sum_predictive hexch hp_nonneg ha_nonneg i
    rw [hpi, mul_zero] at hid
    simp_rw [zero_add] at hid
    have hden_pos (k : ι) : 0 < θ + ∑ l : ι, a k l :=
      add_pos_of_pos_of_nonneg h.theta_pos (Finset.sum_nonneg fun l _ ↦ ha_nonneg k l)
    have hterm_eq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hp_nonneg k) (div_nonneg (ha_nonneg k i) (hden_pos k).le)).mp hid.symm
      j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm_eq with hp0 | hdiv0
    · exact (hpj.ne' hp0).elim
    · exact (div_eq_zero_iff.mp hdiv0).resolve_right (hden_pos j).ne'
  · have hmap := h.map_coord_eq_of_exchangeable hexch n
    change P (X n ⁻¹' ({i} : Set ι)) = 0
    rw [← Measure.map_apply (h.measurable_coord n) (measurableSet_singleton i), hmap,
      urnProbMeasure_apply_singleton, hpi, ENNReal.ofReal_zero]

/-- **Absolute continuity on positive-weight colors**: in any exchangeable
$\mathrm{MVPS}(\theta, \mathrm{urnProbMeasure}\,p, \mathrm{urnMatrixKernel}\,a)$ with $p_i \ge 0$
and $a_{i,k} \ge 0$, every positive-weight color $j \in \iota$ ($p_j > 0$) satisfies
$\mathrm{urnMatrixKernel}\,a\,j \ll \mathrm{urnProbMeasure}\,p$. -/
theorem IsMVPS.urnMatrixKernel_absolutelyContinuous_of_pos
    {P : Measure Ω} {X : ℕ → Ω → ι} {θ : ℝ} {p : ι → ℝ} {a : ι → ι → ℝ}
    (h : IsMVPS P X θ (urnProbMeasure p) (urnMatrixKernel a))
    (hexch : TauCeti.Probability.Exchangeable P X)
    (hp_nonneg : ∀ i, 0 ≤ p i) (ha_nonneg : ∀ i j, 0 ≤ a i j)
    {j : ι} (hpj : 0 < p j) :
    urnMatrixKernel a j ≪ urnProbMeasure p := by
  refine Measure.AbsolutelyContinuous.mk fun B _ hνB ↦ ?_
  rw [urnMatrixKernel_apply, urnProbMeasure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkB : k ∈ B
  · have hle : urnProbMeasure p {k} ≤ urnProbMeasure p B :=
      measure_mono (Set.singleton_subset_iff.mpr hkB)
    rw [hνB, nonpos_iff_eq_zero, urnProbMeasure_apply_singleton, ENNReal.ofReal_eq_zero] at hle
    have hpk0 : p k = 0 := le_antisymm hle (hp_nonneg k)
    have hajk0 : a j k = 0 :=
      (h.urn_matrix_eq_zero_of_weight_eq_zero hexch hp_nonneg ha_nonneg hpk0).1 j hpj
    simp [hkB, hajk0]
  · simp [hkB]

end MarginalAndZeroWeight

/-! ### 3. General `$k$-Color` Block-Diagonal Characterization and Positive-Support Reduction -/

section BlockDiagonal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι]

omit [Fintype ι] [DiscreteMeasurableSpace ι] in
private lemma measure_eq_of_forall_real_singleton {μ₁ μ₂ : Measure ι}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [Countable ι]
    (h : ∀ i : ι, μ₁.real {i} = μ₂.real {i}) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ {i}),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₂ {i}), ← measureReal_def, ← measureReal_def, h i]

private lemma ae_urnProbMeasure_imp_of_pos {p : ι → ℝ} {Q : ι → Prop}
    (hae : ∀ᵐ i ∂(urnProbMeasure p), Q i) {i : ι} (hpi : 0 < p i) : Q i := by
  by_contra hnot
  have hle : urnProbMeasure p {i} ≤ urnProbMeasure p {x | ¬ Q x} :=
    measure_mono (Set.singleton_subset_iff.mpr hnot)
  rw [ae_iff.mp hae, nonpos_iff_eq_zero, urnProbMeasure_apply_singleton] at hle
  exact (ENNReal.ofReal_pos.mpr hpi).ne' hle

private lemma ae_urnProbMeasure_iff {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) {Q : ι → Prop} :
    (∀ᵐ i ∂(urnProbMeasure p), Q i) ↔ ∀ i, Q i :=
  ⟨fun hae i ↦ ae_urnProbMeasure_imp_of_pos hae (hp_pos i), Filter.Eventually.of_forall⟩

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- A matrix $a : \iota \to \iota \to \mathbb{R}$ is a **block-diagonal urn reinforcement matrix**
with total row mass $m > 0$, initial probability vector $p : \iota \to \mathbb{R}$, and color
partition `c : Setoid ι` if $m > 0$ and for all $i, j \in \iota$, $a_{i,j} = 0$ when
$\neg\, c.\mathrm{r}\,i\,j$ and $a_{i,j} = m p_j / \sum_{l : c.\mathrm{r}\,i\,l} p_l$ when
$c.\mathrm{r}\,i\,j$. -/
def IsBlockDiagonalUrnMatrix (p : ι → ℝ) (m : ℝ) (c : Setoid ι) (a : ι → ι → ℝ) : Prop :=
  0 < m ∧ ∀ i j : ι,
    a i j = {k : ι | c.r i k}.indicator
      (fun k ↦ m * p k / ∑ l : ι, {q : ι | c.r i q}.indicator p l) j

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- Unfolding formula for `IsBlockDiagonalUrnMatrix`. -/
lemma isBlockDiagonalUrnMatrix_def (p : ι → ℝ) (m : ℝ) (c : Setoid ι) (a : ι → ι → ℝ) :
    IsBlockDiagonalUrnMatrix p m c a =
      (0 < m ∧ ∀ i j : ι,
        a i j = {k : ι | c.r i k}.indicator
          (fun k ↦ m * p k / ∑ l : ι, {q : ι | c.r i q}.indicator p l) j) := by
  rfl

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
@[grind =]
lemma isBlockDiagonalUrnMatrix_iff {p : ι → ℝ} {m : ℝ} {c : Setoid ι} {a : ι → ι → ℝ} :
    IsBlockDiagonalUrnMatrix p m c a ↔
      0 < m ∧ ∀ i j : ι,
        a i j = {k : ι | c.r i k}.indicator
          (fun k ↦ m * p k / ∑ l : ι, {q : ι | c.r i q}.indicator p l) j :=
  Iff.rfl

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- Conditional-expression reformulation of `IsBlockDiagonalUrnMatrix` when `c.r` is decidable. -/
lemma isBlockDiagonalUrnMatrix_iff_ite {p : ι → ℝ} {m : ℝ} {c : Setoid ι} [DecidableRel c.r]
    {a : ι → ι → ℝ} :
    IsBlockDiagonalUrnMatrix p m c a ↔
      0 < m ∧ ∀ i j : ι,
        a i j = if c.r i j then m * p j / ∑ l : ι, (if c.r i l then p l else 0) else 0 := by
  simp [IsBlockDiagonalUrnMatrix, Set.indicator_apply]

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private lemma IsBlockDiagonalUrnMatrix.block_sum_pos {p : ι → ℝ} {m : ℝ} {c : Setoid ι}
    {a : ι → ι → ℝ} (_ : IsBlockDiagonalUrnMatrix p m c a) (hp_pos : ∀ i, 0 < p i) (i : ι) :
    0 < ∑ l : ι, {q : ι | c.r i q}.indicator p l :=
  Finset.sum_pos' (fun l _ ↦ by by_cases h : c.r i l <;> simp [h, (hp_pos l).le])
    ⟨i, Finset.mem_univ i, by rw [indicator_of_mem (c.refl i)]; exact hp_pos i⟩

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private lemma IsBlockDiagonalUrnMatrix.row_sum_eq {p : ι → ℝ} {m : ℝ} {c : Setoid ι}
    {a : ι → ι → ℝ} (hblk : IsBlockDiagonalUrnMatrix p m c a) (hp_pos : ∀ i, 0 < p i) (i : ι) :
    ∑ j : ι, a i j = m := by
  have hS_pos : 0 < ∑ l : ι, {q : ι | c.r i q}.indicator p l := hblk.block_sum_pos hp_pos i
  calc ∑ j : ι, a i j
      = ∑ j : ι, m * ({q : ι | c.r i q}.indicator p j) /
          ∑ l : ι, {q : ι | c.r i q}.indicator p l := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hblk.2 i j]
          by_cases hij : c.r i j <;> simp [hij]
    _ = m * (∑ j : ι, {q : ι | c.r i q}.indicator p j) /
          ∑ l : ι, {q : ι | c.r i q}.indicator p l := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = m := mul_div_cancel_right₀ m hS_pos.ne'

private lemma cond_urnProbMeasure_real_singleton {p : ι → ℝ} (hp_nn : ∀ l, 0 ≤ p l)
    (S : Set ι) (j : ι) :
    (ProbabilityTheory.cond (urnProbMeasure p) S).real {j} =
      S.indicator (fun k ↦ p k / ∑ l : ι, S.indicator p l) j := by
  rw [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, urnProbMeasure_real_apply hp_nn S,
    inv_mul_eq_div]
  by_cases hjS : j ∈ S
  · have hinter : S ∩ {j} = {j} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hjS)
    rw [hinter, urnProbMeasure_real_singleton (hp_nn j), indicator_of_mem hjS]
  · have hinter : S ∩ {j} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hjS (hz.2 ▸ hz.1)
    rw [hinter, measureReal_empty, zero_div, indicator_of_notMem hjS]

omit [Fintype ι] in
private lemma exists_partition_of_setoid [Finite ι] (c : Setoid ι) :
    ∃ D : ℕ → Set ι, IsCountableMeasurablePartition D ∧
      ∀ i : ι, ∃ k : ℕ, D k = {j : ι | c.r i j} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let D : ℕ → Set ι := fun k ↦
    if hk : k < Fintype.card ι then
      if ∀ r : Fin (Fintype.card ι), r.1 < k → ¬ c.r (e.symm r) (e.symm ⟨k, hk⟩) then
        {j : ι | c.r (e.symm ⟨k, hk⟩) j}
      else ∅
    else ∅
  have hD_part : IsCountableMeasurablePartition D := by
    rw [isCountableMeasurablePartition_iff]
    refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun k₁ k₂ hne ↦ ?_, ?_⟩
    · wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact (this k₂ k₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      dsimp only [D] at hy1 hy2
      split_ifs at hy1 with hk1 hrep1
      · split_ifs at hy2 with hk2 hrep2
        · exact hrep2 ⟨k₁, hk1⟩ hlt (c.trans hy1 (c.symm hy2))
        · exact hy2.elim
        · exact hy2.elim
      · exact hy1.elim
      · exact hy1.elim
    · ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      have hex : ∃ k : ℕ, ∃ hk : k < Fintype.card ι, c.r (e.symm ⟨k, hk⟩) y :=
        ⟨(e y).1, (e y).2, by simp⟩
      let k₀ := Nat.find hex
      obtain ⟨hk₀, hr₀⟩ := Nat.find_spec hex
      have hmin : ∀ r : Fin (Fintype.card ι), r.1 < k₀ →
          ¬ c.r (e.symm r) (e.symm ⟨k₀, hk₀⟩) := fun r hr hrel ↦
        Nat.find_min hex hr ⟨r.2, c.trans hrel hr₀⟩
      refine ⟨k₀, ?_⟩
      dsimp only [D]
      split_ifs <;> tauto
  refine ⟨D, hD_part, fun i ↦ ?_⟩
  obtain ⟨k, hxk⟩ := hD_part.exists_mem i
  refine ⟨k, ?_⟩
  dsimp only [D] at hxk ⊢
  split_ifs at hxk ⊢ with hk hrep
  · ext j
    exact ⟨fun hj ↦ c.trans (c.symm hxk) hj, fun hj ↦ c.trans hxk hj⟩
  · exact hxk.elim
  · exact hxk.elim

/-- **Positive-weight $k$-color block-diagonal characterization**: for an
$\mathrm{MVPS}(\theta, \mathrm{urnProbMeasure}\,p, \mathrm{urnMatrixKernel}\,a)$ on a finite
discrete color space $\iota$ with strictly positive initial weights $p_i > 0$ and nonnegative
reinforcement entries $a_{i,j} \ge 0$, the sequence $X$ is exchangeable if and only if either
$a_{i,j} = (\sum_l a_{i,l}) p_j$ for all $i, j \in \iota$ (rank-one i.i.d. reinforcement) or
$a$ satisfies `IsBlockDiagonalUrnMatrix p m c a` for some $m > 0$ and some equivalence relation
`c : Setoid ι`. -/
theorem IsMVPS.exchangeable_urn_iff_block_diagonal
    {P : Measure Ω} {X : ℕ → Ω → ι} {θ : ℝ} {p : ι → ℝ} {a : ι → ι → ℝ}
    (h : IsMVPS P X θ (urnProbMeasure p) (urnMatrixKernel a))
    (hp_pos : ∀ i, 0 < p i) (ha_nonneg : ∀ i j, 0 ≤ a i j) :
    TauCeti.Probability.Exchangeable P X ↔
      (∀ i j : ι, a i j = (∑ l : ι, a i l) * p j) ∨
        ∃ (m : ℝ) (c : Setoid ι), IsBlockDiagonalUrnMatrix p m c a := by
  let ν := urnProbMeasure p
  let R := urnMatrixKernel a
  have hp_nn : ∀ l, 0 ≤ p l := fun l ↦ (hp_pos l).le
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (normalizeKernel R) := h.isReplacementKernel.isMarkovKernel_normalizeKernel
  have hac : ∀ᵐ i ∂ν, R i ≪ ν := Filter.Eventually.of_forall fun i ↦
    Measure.AbsolutelyContinuous.mk fun B _ hνB ↦ by
      have hB0 : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hjB ↦ by
        have hle : ν {j} ≤ ν B := measure_mono (Set.singleton_subset_iff.mpr hjB)
        rw [hνB, nonpos_iff_eq_zero, urnProbMeasure_apply_singleton] at hle
        exact (ENNReal.ofReal_pos.mpr (hp_pos j)).ne' hle
      simp [hB0]
  rw [h.exchangeable_iff_exists_partition_of_ae_absolutelyContinuous hac]
  have hrank1_iff :
      (∀ᵐ i ∂ν, normalizeKernel R i = ν) ↔ ∀ i j : ι, a i j = (∑ l : ι, a i l) * p j := by
    rw [ae_urnProbMeasure_iff hp_pos]
    refine ⟨fun hall i j ↦ ?_, fun hall i ↦ ?_⟩
    · have hrow : 0 < ∑ l : ι, a i l :=
        row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg i
      have hj := congrArg (fun μ : Measure ι ↦ μ.real {j}) (hall i)
      rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i) j,
        urnProbMeasure_real_singleton (hp_pos j).le, div_eq_iff hrow.ne'] at hj
      linarith
    · have hrow : 0 < ∑ l : ι, a i l :=
        row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg i
      refine measure_eq_of_forall_real_singleton fun j ↦ ?_
      rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i) j,
        urnProbMeasure_real_singleton (hp_pos j).le, hall i j, mul_div_cancel_left₀ _ hrow.ne']
  rw [hrank1_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hbal, D, hD, hRD_ae⟩
    rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
    have hm_all : ∀ i : ι, ∑ l : ι, a i l = m := fun i ↦ by
      have hi := (ae_urnProbMeasure_iff hp_pos).mp hm_ae i
      rwa [urnMatrixKernel_real_univ (ha_nonneg i)] at hi
    have hRD_all : ∀ i : ι, normalizeKernel R i = partitionCondMeasure ν D i :=
      (ae_urnProbMeasure_iff hp_pos).mp hRD_ae
    let c : Setoid ι := Setoid.ker (partitionLabel D hD)
    refine ⟨m, c, hm_pos, fun i j ↦ ?_⟩
    let k := partitionLabel D hD i
    have hik : i ∈ D k := mem_of_partitionLabel D hD i
    have hDk_eq : D k = {q : ι | c.r i q} := by
      ext q
      change q ∈ D k ↔ partitionLabel D hD i = partitionLabel D hD q
      rw [eq_comm, partitionLabel_eq_iff_mem hD q k]
    have hreal := congrArg (fun μ : Measure ι ↦ μ.real {j}) (hRD_all i)
    rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i) j, hm_all i,
      partitionCondMeasure_of_mem ν hD hik, cond_urnProbMeasure_real_singleton hp_nn (D k) j,
      hDk_eq, div_eq_iff hm_pos.ne'] at hreal
    rw [hreal]
    by_cases hij : c.r i j
    · rw [indicator_of_mem hij, indicator_of_mem hij]
      ring
    · rw [indicator_of_notMem hij, indicator_of_notMem hij]
      ring
  · rintro ⟨m, c, hblk⟩
    have hbal : IsBalancedKernel ν R := isBalancedKernel_iff.mpr ⟨m, hblk.1,
      Filter.Eventually.of_forall fun i ↦ by
        rw [urnMatrixKernel_real_univ (ha_nonneg i), hblk.row_sum_eq hp_pos i]⟩
    obtain ⟨D, hD, hD_cells⟩ := exists_partition_of_setoid c
    refine ⟨hbal, D, hD, Filter.Eventually.of_forall fun i ↦ ?_⟩
    obtain ⟨k, hDk⟩ := hD_cells i
    have hik : i ∈ D k := hDk.symm ▸ c.refl i
    have : IsProbabilityMeasure (partitionCondMeasure ν D i) := by
      rw [partitionCondMeasure_of_mem ν hD hik]
      have hνDk_ne : ν (D k) ≠ 0 := fun h0 ↦
        (ENNReal.ofReal_pos.mpr (hp_pos i)).ne'
          (urnProbMeasure_apply_singleton p i ▸
            measure_mono_null (Set.singleton_subset_iff.mpr hik) h0)
      exact ProbabilityTheory.cond_isProbabilityMeasure hνDk_ne
    refine measure_eq_of_forall_real_singleton fun j ↦ ?_
    rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i) j, hblk.row_sum_eq hp_pos i,
      partitionCondMeasure_of_mem ν hD hik, cond_urnProbMeasure_real_singleton hp_nn (D k) j,
      hDk, hblk.2 i j]
    by_cases hij : c.r i j
    · rw [indicator_of_mem hij, indicator_of_mem hij]
      field_simp [hblk.1.ne']
    · rw [indicator_of_notMem hij, indicator_of_notMem hij, zero_div]

/-- **Unit-row-sum specialization of the $k$-color block-diagonal theorem**: when every row of $a$
sums to $1$, an $\mathrm{MVPS}(\theta, \mathrm{urnProbMeasure}\,p, \mathrm{urnMatrixKernel}\,a)$
with $p_i > 0$ and $a_{i,j} \ge 0$ is exchangeable if and only if
`IsBlockDiagonalUrnMatrix p 1 c a` holds for some equivalence relation `c : Setoid ι`. -/
theorem IsMVPS.exchangeable_urn_iff_block_diagonal_of_row_sum_eq_one
    {P : Measure Ω} {X : ℕ → Ω → ι} {θ : ℝ} {p : ι → ℝ} {a : ι → ι → ℝ}
    (h : IsMVPS P X θ (urnProbMeasure p) (urnMatrixKernel a))
    (hp_pos : ∀ i, 0 < p i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_unit : ∀ i, ∑ l : ι, a i l = 1) :
    TauCeti.Probability.Exchangeable P X ↔ ∃ c : Setoid ι, IsBlockDiagonalUrnMatrix p 1 c a := by
  have : IsProbabilityMeasure (urnProbMeasure p) := h.isProbabilityMeasure_base
  have hp_sum : ∑ l : ι, p l = 1 := sum_urnProbMeasure_eq_one fun l ↦ (hp_pos l).le
  rw [h.exchangeable_urn_iff_block_diagonal hp_pos ha_nonneg]
  refine ⟨?_, fun ⟨c, hc⟩ ↦ Or.inr ⟨1, c, hc⟩⟩
  rintro (hrank1 | ⟨m, c, hblk⟩)
  · refine ⟨⊤, one_pos, fun i j ↦ ?_⟩
    simp [hp_sum, hrank1 i j, ha_unit i]
  · obtain ⟨i₀⟩ := h.nonempty_state
    have hm1 : m = 1 := (hblk.row_sum_eq hp_pos i₀).symm.trans (ha_unit i₀)
    exact ⟨c, hm1 ▸ hblk⟩

/-- **Positive-support block-diagonal reduction for general nonnegative weights**: for any
exchangeable $\mathrm{MVPS}(\theta, \mathrm{urnProbMeasure}\,p, \mathrm{urnMatrixKernel}\,a)$ on a
finite discrete color space $\iota$ with $p_i \ge 0$ and $a_{i,j} \ge 0$ (allowing zero-weight
colors $p_k = 0$), every zero-weight color receives zero reinforcement from the positive-weight
subtype $\iota_+ = \{i : \iota // 0 < p_i\}$, and on $\iota_+$ either
$a_{i,j} = (\sum_{l \in \iota} a_{i,l}) p_j$ for all $i, j \in \iota_+$ or there exist $m > 0$ and
`c : Setoid {i : ι // 0 < p i}` such that
`IsBlockDiagonalUrnMatrix (fun i ↦ p i.1) m c (fun i j ↦ a i.1 j.1)`. -/
theorem IsMVPS.exchangeable_urn_pos_subtype_block_diagonal
    {P : Measure Ω} {X : ℕ → Ω → ι} {θ : ℝ} {p : ι → ℝ} {a : ι → ι → ℝ}
    (h : IsMVPS P X θ (urnProbMeasure p) (urnMatrixKernel a))
    (hexch : TauCeti.Probability.Exchangeable P X)
    (hp_nonneg : ∀ i, 0 ≤ p i) (ha_nonneg : ∀ i j, 0 ≤ a i j) :
    (∀ (i : {i : ι // 0 < p i}) (k : ι), p k = 0 → a i.1 k = 0) ∧
      ((∀ i j : {i : ι // 0 < p i}, a i.1 j.1 = (∑ l : ι, a i.1 l) * p j.1) ∨
        ∃ (m : ℝ) (c : Setoid {i : ι // 0 < p i}),
          IsBlockDiagonalUrnMatrix (fun i : {i : ι // 0 < p i} ↦ p i.1) m c
            (fun i j : {i : ι // 0 < p i} ↦ a i.1 j.1)) := by
  refine ⟨fun i k hpk ↦
    (h.urn_matrix_eq_zero_of_weight_eq_zero hexch hp_nonneg ha_nonneg hpk).1 i.1 i.2, ?_⟩
  let ν := urnProbMeasure p
  let R := urnMatrixKernel a
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (normalizeKernel R) := h.isReplacementKernel.isMarkovKernel_normalizeKernel
  by_cases hbal : IsBalancedKernel ν R
  · obtain ⟨m, hm_pos, hm_ae⟩ := isBalancedKernel_iff.mp hbal
    obtain ⟨D, hD, hRD_ae, _⟩ := h.exists_partition_of_exchangeable_of_countable hexch
    let c : Setoid {i : ι // 0 < p i} :=
      Setoid.ker fun i : {i : ι // 0 < p i} ↦ partitionLabel D hD i.1
    refine Or.inr ⟨m, c, hm_pos, fun i j ↦ ?_⟩
    have hm_i : ∑ l : ι, a i.1 l = m := by
      have hi := ae_urnProbMeasure_imp_of_pos hm_ae i.2
      rwa [urnMatrixKernel_real_univ (ha_nonneg i.1)] at hi
    have hRD_i : normalizeKernel R i.1 = partitionCondMeasure ν D i.1 :=
      ae_urnProbMeasure_imp_of_pos hRD_ae i.2
    let k := partitionLabel D hD i.1
    have hik : i.1 ∈ D k := mem_of_partitionLabel D hD i.1
    have hrel_iff (q : {x : ι // 0 < p x}) : c.r i q ↔ q.1 ∈ D k := by
      change partitionLabel D hD i.1 = partitionLabel D hD q.1 ↔ q.1 ∈ D k
      rw [eq_comm, partitionLabel_eq_iff_mem hD q.1 k]
    have hsum_eq :
        (∑ l : {x : ι // 0 < p x}, {q : {x : ι // 0 < p x} | c.r i q}.indicator
          (fun r : {x : ι // 0 < p x} ↦ p r.1) l) = ∑ l : ι, (D k).indicator p l := by
      have hfun : (fun l : {x : ι // 0 < p x} ↦
          {q : {x : ι // 0 < p x} | c.r i q}.indicator (fun r ↦ p r.1) l) =
          fun l : {x : ι // 0 < p x} ↦ (D k).indicator p l.1 := by
        ext l
        by_cases hl : l.1 ∈ D k
        · rw [indicator_of_mem ((hrel_iff l).mpr hl), indicator_of_mem hl]
        · rw [indicator_of_notMem (mt (hrel_iff l).mp hl), indicator_of_notMem hl]
      rw [hfun, ← Finset.sum_subtype (Finset.univ.filter fun x : ι ↦ 0 < p x) (by simp),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · rfl
      · have hx0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp_nonneg x)
        by_cases hxD : x ∈ D k <;> simp [hxD, hx0]
    have hreal := congrArg (fun μ : Measure ι ↦ μ.real {j.1}) hRD_i
    rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i.1) j.1, hm_i,
      partitionCondMeasure_of_mem ν hD hik, cond_urnProbMeasure_real_singleton hp_nonneg (D k) j.1,
      div_eq_iff hm_pos.ne'] at hreal
    dsimp only
    rw [hreal, hsum_eq]
    by_cases hij : c.r i j
    · rw [indicator_of_mem ((hrel_iff j).mp hij), indicator_of_mem hij]
      ring
    · rw [indicator_of_notMem (mt (hrel_iff j).mpr hij), indicator_of_notMem hij]
      ring
  · have hae_nu : ∀ᵐ x ∂ν, normalizeKernel R x = ν :=
      h.iIndepFun_and_identDistrib_iff.mp
        (h.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel hexch hbal)
    refine Or.inl fun i j ↦ ?_
    have hrow : 0 < ∑ l : ι, a i.1 l :=
      row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg i.1
    have hi := ae_urnProbMeasure_imp_of_pos hae_nu i.2
    have hj := congrArg (fun μ : Measure ι ↦ μ.real {j.1}) hi
    rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i.1) j.1,
      urnProbMeasure_real_singleton (hp_nonneg j.1), div_eq_iff hrow.ne'] at hj
    linarith

end BlockDiagonal

/-! ### 4. Three-Color (`Fin 3`) Five-Family Classification, Endpoints, and Non-Vacuity -/

section ThreeColorClassification

/-- Five-family characterization of exchangeable $3 \times 3$ urn reinforcement matrices
$a : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3 \to \mathbb{R}$ for initial ball composition
$(w_0, w_1, w_2)$:
1. rank-one i.i.d. rows $a_{i,j} = m_i w_j / (w_0 + w_1 + w_2)$ with $m_0, m_1, m_2 > 0$;
2. nuance blocks $\{0, 1\}, \{2\}$ with row mass $m > 0$;
3. nuance blocks $\{0, 2\}, \{1\}$ with row mass $m > 0$;
4. nuance blocks $\{0\}, \{1, 2\}$ with row mass $m > 0$;
5. diagonal three-color Pólya matrix $a = m I_3$ with $m > 0$. -/
def IsThreeColorExchangeableMatrix (w : Fin 3 → ℝ) (a : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∃ m₀ > 0, ∃ m₁ > 0, ∃ m₂ > 0,
      ∀ i j : Fin 3, a i j = ![m₀, m₁, m₂] i * w j / (w 0 + w 1 + w 2)) ∨
    (∃ m > 0,
      (∀ i ∈ ({0, 1} : Set (Fin 3)),
        a i 0 = m * w 0 / (w 0 + w 1) ∧ a i 1 = m * w 1 / (w 0 + w 1) ∧ a i 2 = 0) ∧
      a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 2 2 = m) ∨
    (∃ m > 0,
      (∀ i ∈ ({0, 2} : Set (Fin 3)),
        a i 0 = m * w 0 / (w 0 + w 2) ∧ a i 1 = 0 ∧ a i 2 = m * w 2 / (w 0 + w 2)) ∧
      a 1 0 = 0 ∧ a 1 1 = m ∧ a 1 2 = 0) ∨
    (∃ m > 0,
      a 0 0 = m ∧ a 0 1 = 0 ∧ a 0 2 = 0 ∧
      ∀ i ∈ ({1, 2} : Set (Fin 3)),
        a i 0 = 0 ∧ a i 1 = m * w 1 / (w 1 + w 2) ∧ a i 2 = m * w 2 / (w 1 + w 2)) ∨
    (∃ m > 0, ∀ i j : Fin 3, a i j = if i = j then m else 0)

/-- Unfolding formula for `IsThreeColorExchangeableMatrix`. -/
lemma isThreeColorExchangeableMatrix_def (w : Fin 3 → ℝ) (a : Fin 3 → Fin 3 → ℝ) :
    IsThreeColorExchangeableMatrix w a =
      ((∃ m₀ > 0, ∃ m₁ > 0, ∃ m₂ > 0,
          ∀ i j : Fin 3, a i j = ![m₀, m₁, m₂] i * w j / (w 0 + w 1 + w 2)) ∨
        (∃ m > 0,
          (∀ i ∈ ({0, 1} : Set (Fin 3)),
            a i 0 = m * w 0 / (w 0 + w 1) ∧ a i 1 = m * w 1 / (w 0 + w 1) ∧ a i 2 = 0) ∧
          a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 2 2 = m) ∨
        (∃ m > 0,
          (∀ i ∈ ({0, 2} : Set (Fin 3)),
            a i 0 = m * w 0 / (w 0 + w 2) ∧ a i 1 = 0 ∧ a i 2 = m * w 2 / (w 0 + w 2)) ∧
          a 1 0 = 0 ∧ a 1 1 = m ∧ a 1 2 = 0) ∨
        (∃ m > 0,
          a 0 0 = m ∧ a 0 1 = 0 ∧ a 0 2 = 0 ∧
          ∀ i ∈ ({1, 2} : Set (Fin 3)),
            a i 0 = 0 ∧ a i 1 = m * w 1 / (w 1 + w 2) ∧ a i 2 = m * w 2 / (w 1 + w 2)) ∨
        (∃ m > 0, ∀ i j : Fin 3, a i j = if i = j then m else 0)) := by
  rfl

/-- Logical characterization of `IsThreeColorExchangeableMatrix`. -/
lemma isThreeColorExchangeableMatrix_iff {w : Fin 3 → ℝ} {a : Fin 3 → Fin 3 → ℝ} :
    IsThreeColorExchangeableMatrix w a ↔
      (∃ m₀ > 0, ∃ m₁ > 0, ∃ m₂ > 0,
          ∀ i j : Fin 3, a i j = ![m₀, m₁, m₂] i * w j / (w 0 + w 1 + w 2)) ∨
        (∃ m > 0,
          (∀ i ∈ ({0, 1} : Set (Fin 3)),
            a i 0 = m * w 0 / (w 0 + w 1) ∧ a i 1 = m * w 1 / (w 0 + w 1) ∧ a i 2 = 0) ∧
          a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 2 2 = m) ∨
        (∃ m > 0,
          (∀ i ∈ ({0, 2} : Set (Fin 3)),
            a i 0 = m * w 0 / (w 0 + w 2) ∧ a i 1 = 0 ∧ a i 2 = m * w 2 / (w 0 + w 2)) ∧
          a 1 0 = 0 ∧ a 1 1 = m ∧ a 1 2 = 0) ∨
        (∃ m > 0,
          a 0 0 = m ∧ a 0 1 = 0 ∧ a 0 2 = 0 ∧
          ∀ i ∈ ({1, 2} : Set (Fin 3)),
            a i 0 = 0 ∧ a i 1 = m * w 1 / (w 1 + w 2) ∧ a i 2 = m * w 2 / (w 1 + w 2)) ∨
        (∃ m > 0, ∀ i j : Fin 3, a i j = if i = j then m else 0) :=
  Iff.rfl

private lemma isBlockDiagonalUrnMatrix_threeColor_iff {w : Fin 3 → ℝ}
    (hw_bar : w 0 + w 1 + w 2 ≠ 0) {m : ℝ} {c : Setoid (Fin 3)} [DecidableRel c.r]
    {a : Fin 3 → Fin 3 → ℝ} :
    IsBlockDiagonalUrnMatrix (fun i ↦ w i / ∑ j : Fin 3, w j) m c a ↔
      0 < m ∧ ∀ i j : Fin 3,
        a i j = if c.r i j then
          m * w j / ((if c.r i 0 then w 0 else 0) + (if c.r i 1 then w 1 else 0) +
            (if c.r i 2 then w 2 else 0))
        else 0 := by
  rw [isBlockDiagonalUrnMatrix_iff_ite]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  simp only [Fin.sum_univ_three]
  by_cases hij : c.r i j
  · simp only [hij, ↓reduceIte]
    have hite (P : Prop) [Decidable P] (x : ℝ) :
        (if P then x / (w 0 + w 1 + w 2) else 0) = (if P then x else 0) / (w 0 + w 1 + w 2) := by
      split_ifs <;> simp
    rw [hite (c.r i 0), hite (c.r i 1), hite (c.r i 2), ← add_div, ← add_div, ← mul_div_assoc,
      div_div_div_cancel_right₀ hw_bar]
  · simp [hij]

private lemma threeColor_blockDiagonal_to_five_families {w : Fin 3 → ℝ} (hw_pos : ∀ i, 0 < w i)
    {m : ℝ} {c : Setoid (Fin 3)} {a : Fin 3 → Fin 3 → ℝ}
    (hblk : IsBlockDiagonalUrnMatrix (fun i ↦ w i / ∑ j : Fin 3, w j) m c a) :
    IsThreeColorExchangeableMatrix w a := by
  classical
  have hw0 : 0 < w 0 := hw_pos 0
  have hw1 : 0 < w 1 := hw_pos 1
  have hw2 : 0 < w 2 := hw_pos 2
  have hw_bar : 0 < w 0 + w 1 + w 2 := by linarith
  have heval := ((isBlockDiagonalUrnMatrix_threeColor_iff hw_bar.ne').mp hblk).2
  have hr00 : c.r 0 0 := c.refl 0
  have hr11 : c.r 1 1 := c.refl 1
  have hr22 : c.r 2 2 := c.refl 2
  by_cases h01 : c.r 0 1
  · have h10 : c.r 1 0 := c.symm h01
    by_cases h02 : c.r 0 2
    · have h20 : c.r 2 0 := c.symm h02
      have h12 : c.r 1 2 := c.trans h10 h02
      have h21 : c.r 2 1 := c.symm h12
      have hall (i j : Fin 3) : c.r i j := by fin_cases i <;> fin_cases j <;> assumption
      refine Or.inl ⟨m, hblk.1, m, hblk.1, m, hblk.1, fun i j ↦ ?_⟩
      rw [heval i j]
      simp only [hall, ↓reduceIte]
      fin_cases i <;> rfl
    · have h20 : ¬ c.r 2 0 := fun h ↦ h02 (c.symm h)
      have h12 : ¬ c.r 1 2 := fun h ↦ h02 (c.trans h01 h)
      have h21 : ¬ c.r 2 1 := fun h ↦ h12 (c.symm h)
      refine Or.inr (Or.inl ⟨m, hblk.1, ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩⟩)
      · rcases hi with rfl | rfl
        · exact ⟨by simp [heval, h01, h02], by simp [heval, h01, h02], by simp [heval, h02]⟩
        · exact ⟨by simp [heval, h10, h12], by simp [heval, h10, h12], by simp [heval, h12]⟩
      · simp [heval, h20]
      · simp [heval, h21]
      · simp [heval, h20, h21, hw2.ne']
  · have h10 : ¬ c.r 1 0 := fun h ↦ h01 (c.symm h)
    by_cases h02 : c.r 0 2
    · have h20 : c.r 2 0 := c.symm h02
      have h12 : ¬ c.r 1 2 := fun h ↦ h01 (c.trans h02 (c.symm h))
      have h21 : ¬ c.r 2 1 := fun h ↦ h12 (c.symm h)
      refine Or.inr (Or.inr (Or.inl ⟨m, hblk.1, ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩⟩))
      · rcases hi with rfl | rfl
        · exact ⟨by simp [heval, h01, h02], by simp [heval, h01], by simp [heval, h01, h02]⟩
        · exact ⟨by simp [heval, h20, h21], by simp [heval, h21], by simp [heval, h20, h21]⟩
      · simp [heval, h10]
      · simp [heval, h10, h12, hw1.ne']
      · simp [heval, h12]
    · have h20 : ¬ c.r 2 0 := fun h ↦ h02 (c.symm h)
      by_cases h12 : c.r 1 2
      · have h21 : c.r 2 1 := c.symm h12
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hblk.1, ?_, ?_, ?_, fun i hi ↦ ?_⟩)))
        · simp [heval, h01, h02, hw0.ne']
        · simp [heval, h01]
        · simp [heval, h02]
        · rcases hi with rfl | rfl
          · exact ⟨by simp [heval, h10], by simp [heval, h10, h12], by simp [heval, h10, h12]⟩
          · exact ⟨by simp [heval, h20], by simp [heval, h20, h21], by simp [heval, h20, h21]⟩
      · have h21 : ¬ c.r 2 1 := fun h ↦ h12 (c.symm h)
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hblk.1, fun i j ↦ ?_⟩)))
        by_cases hij : i = j
        · subst hij
          fin_cases i
          · simp [heval, h01, h02, hw0.ne']
          · simp [heval, h10, h12, hw1.ne']
          · simp [heval, h20, h21, hw2.ne']
        · have hnr : ¬ c.r i j := by fin_cases i <;> fin_cases j <;> tauto
          simp [heval, hij, hnr]

/-- **Complete three-color (`Fin 3`) exchangeability classification**: for an initial ball
composition $w : \mathrm{Fin}\,3 \to \mathbb{R}$ with $w_i > 0$ and a nonnegative reinforcement
matrix $a : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3 \to \mathbb{R}$, any
$\mathrm{MVPS}(\theta, \mathrm{urnWeightBaseMeasure}\,w, \mathrm{urnMatrixKernel}\,a)$ is
exchangeable if and only if $a$ belongs to one of the five reinforcement families of
`IsThreeColorExchangeableMatrix w a`. -/
theorem IsMVPS.exchangeable_threeColor_urn_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Fin 3}
    {θ : ℝ} {w : Fin 3 → ℝ} {a : Fin 3 → Fin 3 → ℝ}
    (h : IsMVPS P X θ (urnWeightBaseMeasure w) (urnMatrixKernel a))
    (hw_pos : ∀ i, 0 < w i) (ha_nonneg : ∀ i j, 0 ≤ a i j) :
    TauCeti.Probability.Exchangeable P X ↔ IsThreeColorExchangeableMatrix w a := by
  classical
  have hw0 : 0 < w 0 := hw_pos 0
  have hw1 : 0 < w 1 := hw_pos 1
  have hw2 : 0 < w 2 := hw_pos 2
  have hw_bar : 0 < w 0 + w 1 + w 2 := by linarith
  let p : Fin 3 → ℝ := fun i ↦ w i / ∑ j : Fin 3, w j
  have hp_eq (i : Fin 3) : p i = w i / (w 0 + w 1 + w 2) := by
    simp only [p, Fin.sum_univ_three]
  have hp_pos : ∀ i, 0 < p i := fun i ↦ hp_eq i ▸ div_pos (hw_pos i) hw_bar
  change IsMVPS P X θ (urnProbMeasure p) (urnMatrixKernel a) at h
  rw [h.exchangeable_urn_iff_block_diagonal hp_pos ha_nonneg]
  constructor
  · rintro (hrank1 | ⟨m, c, hblk⟩)
    · refine Or.inl ⟨∑ l, a 0 l,
        row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg 0,
        ∑ l, a 1 l, row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg 1,
        ∑ l, a 2 l, row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg 2,
        fun i j ↦ ?_⟩
      rw [hrank1 i j, hp_eq j, mul_div_assoc']
      fin_cases i <;> rfl
    · exact threeColor_blockDiagonal_to_five_families hw_pos hblk
  · rintro (⟨m₀, _, m₁, _, m₂, _, h1⟩ | ⟨m, hm, h01, ha20, ha21, ha22⟩ |
        ⟨m, hm, h02, ha10, ha11, ha12⟩ | ⟨m, hm, ha00, ha01, ha02, h12⟩ | ⟨m, hm, hdiag⟩)
    · refine Or.inl fun i j ↦ ?_
      have hrow : ∑ l : Fin 3, a i l = ![m₀, m₁, m₂] i := by
        rw [Fin.sum_univ_three, h1 i 0, h1 i 1, h1 i 2]
        field_simp [hw_bar.ne']
      rw [hrow, h1 i j, hp_eq j, mul_div_assoc']
    · refine Or.inr ⟨m, Setoid.ker ![0, 0, (1 : ℕ)],
        (isBlockDiagonalUrnMatrix_threeColor_iff hw_bar.ne').mpr ⟨hm, fun i j ↦ ?_⟩⟩
      have h0 := h01 0 (by simp)
      have h1 := h01 1 (by simp)
      fin_cases i <;> fin_cases j <;> dsimp <;>
        (first | rw [h0.1]; simp | rw [h0.2.1]; simp | rw [h0.2.2]; simp |
          rw [h1.1]; simp | rw [h1.2.1]; simp | rw [h1.2.2]; simp |
          rw [ha20]; simp | rw [ha21]; simp | rw [ha22]; simp [hw2.ne'])
    · refine Or.inr ⟨m, Setoid.ker ![0, 1, (0 : ℕ)],
        (isBlockDiagonalUrnMatrix_threeColor_iff hw_bar.ne').mpr ⟨hm, fun i j ↦ ?_⟩⟩
      have h0 := h02 0 (by simp)
      have h2 := h02 2 (by simp)
      fin_cases i <;> fin_cases j <;> dsimp <;>
        (first | rw [h0.1]; simp | rw [h0.2.1]; simp | rw [h0.2.2]; simp |
          rw [h2.1]; simp | rw [h2.2.1]; simp | rw [h2.2.2]; simp |
          rw [ha10]; simp | rw [ha11]; simp [hw1.ne'] | rw [ha12]; simp)
    · refine Or.inr ⟨m, Setoid.ker ![0, 1, (1 : ℕ)],
        (isBlockDiagonalUrnMatrix_threeColor_iff hw_bar.ne').mpr ⟨hm, fun i j ↦ ?_⟩⟩
      have h1 := h12 1 (by simp)
      have h2 := h12 2 (by simp)
      fin_cases i <;> fin_cases j <;> dsimp <;>
        (first | rw [h1.1]; simp | rw [h1.2.1]; simp | rw [h1.2.2]; simp |
          rw [h2.1]; simp | rw [h2.2.1]; simp | rw [h2.2.2]; simp |
          rw [ha00]; simp [hw0.ne'] | rw [ha01]; simp | rw [ha02]; simp)
    · refine Or.inr ⟨m, Setoid.ker (id : Fin 3 → Fin 3),
        (isBlockDiagonalUrnMatrix_threeColor_iff hw_bar.ne').mpr ⟨hm, fun i j ↦ ?_⟩⟩
      rw [hdiag i j]
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · simp [hw0.ne']
        · simp [hw1.ne']
        · simp [hw2.ne']
      · simp [Setoid.ker_def, hij]

/-- Canonical path-space version of `IsMVPS.exchangeable_threeColor_urn_iff` for `mvpsTrajLaw`. -/
theorem exchangeable_mvpsTrajLaw_threeColor_urn_iff
    {θ : ℝ} {w : Fin 3 → ℝ} {a : Fin 3 → Fin 3 → ℝ}
    (hθ : 0 < θ) (hw_pos : ∀ i, 0 < w i) (ha_nonneg : ∀ i j, 0 ≤ a i j)
    (ha_row : ∀ i, 0 < ∑ j : Fin 3, a i j) :
    TauCeti.Probability.Exchangeable
        (mvpsTrajLaw θ (urnWeightBaseMeasure w) (urnMatrixKernel a)) (fun n x ↦ x n) ↔
      IsThreeColorExchangeableMatrix w a := by
  have hw_sum : 0 < ∑ j : Fin 3, w j := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  have : IsProbabilityMeasure (urnWeightBaseMeasure w) :=
    isProbabilityMeasure_urnWeightBaseMeasure (fun i ↦ (hw_pos i).le) hw_sum
  exact (isMVPS_mvpsTrajLaw hθ (urnWeightBaseMeasure w)
    (isReplacementKernel_urnMatrixKernel ha_nonneg ha_row)).exchangeable_threeColor_urn_iff
    hw_pos ha_nonneg

/-- **Three-color i.i.d. endpoint characterization**: for an
$\mathrm{MVPS}(\theta, \mathrm{urnWeightBaseMeasure}\,w, \mathrm{urnMatrixKernel}\,a)$ on
$\mathrm{Fin}\,3$ with $w_i > 0$ and $a_{i,j} \ge 0$, the sequence $X$ is independent and
identically distributed with marginal `urnWeightBaseMeasure w` if and only if $a$ belongs to the
first (rank-one) family $a_{i,j} = m_i w_j / (w_0 + w_1 + w_2)$ with $m_0, m_1, m_2 > 0$. -/
theorem IsMVPS.threeColor_iid_iff_family_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Fin 3}
    {θ : ℝ} {w : Fin 3 → ℝ} {a : Fin 3 → Fin 3 → ℝ}
    (h : IsMVPS P X θ (urnWeightBaseMeasure w) (urnMatrixKernel a))
    (hw_pos : ∀ i, 0 < w i) (ha_nonneg : ∀ i j, 0 ≤ a i j) :
    (iIndepFun X P ∧ ∀ n, P.map (X n) = urnWeightBaseMeasure w) ↔
      ∃ m₀ > 0, ∃ m₁ > 0, ∃ m₂ > 0,
        ∀ i j : Fin 3, a i j = ![m₀, m₁, m₂] i * w j / (w 0 + w 1 + w 2) := by
  have hw_bar : 0 < w 0 + w 1 + w 2 := by linarith [hw_pos 0, hw_pos 1, hw_pos 2]
  let p : Fin 3 → ℝ := fun i ↦ w i / ∑ j : Fin 3, w j
  have hp_eq (i : Fin 3) : p i = w i / (w 0 + w 1 + w 2) := by
    simp only [p, Fin.sum_univ_three]
  have hp_pos : ∀ i, 0 < p i := fun i ↦ hp_eq i ▸ div_pos (hw_pos i) hw_bar
  have : IsProbabilityMeasure (urnWeightBaseMeasure w) := h.isProbabilityMeasure_base
  have : IsMarkovKernel (normalizeKernel (urnMatrixKernel a)) :=
    h.isReplacementKernel.isMarkovKernel_normalizeKernel
  rw [h.iIndepFun_and_map_eq_iff]
  change (∀ᵐ i ∂(urnProbMeasure p), normalizeKernel (urnMatrixKernel a) i = urnProbMeasure p) ↔ _
  rw [ae_urnProbMeasure_iff hp_pos]
  constructor
  · intro hall
    refine ⟨∑ l, a 0 l, row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg 0,
      ∑ l, a 1 l, row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg 1,
      ∑ l, a 2 l, row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg 2,
      fun i j ↦ ?_⟩
    have hrow : 0 < ∑ l : Fin 3, a i l :=
      row_sum_pos_of_isReplacementKernel h.isReplacementKernel ha_nonneg i
    have hj := congrArg (fun μ : Measure (Fin 3) ↦ μ.real {j}) (hall i)
    rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i) j,
      urnProbMeasure_real_singleton (hp_pos j).le, hp_eq j, div_eq_iff hrow.ne'] at hj
    have hi : ∑ l : Fin 3, a i l = ![∑ l, a 0 l, ∑ l, a 1 l, ∑ l, a 2 l] i := by
      fin_cases i <;> rfl
    rw [hj, hi]
    ring
  · rintro ⟨m₀, hm₀, m₁, hm₁, m₂, hm₂, h1⟩ i
    have hmi_pos : 0 < ![m₀, m₁, m₂] i := by fin_cases i <;> assumption
    have hrow : ∑ l : Fin 3, a i l = ![m₀, m₁, m₂] i := by
      rw [Fin.sum_univ_three, h1 i 0, h1 i 1, h1 i 2]
      field_simp [hw_bar.ne']
    have : IsFiniteMeasure (urnProbMeasure p) := isFiniteMeasure_urnProbMeasure p
    refine measure_eq_of_forall_real_singleton fun j ↦ ?_
    rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nonneg i) j, hrow, h1 i j,
      urnProbMeasure_real_singleton (hp_pos j).le, hp_eq j]
    field_simp [hmi_pos.ne', hw_bar.ne']

/-- Forward corollary of `IsMVPS.threeColor_iid_iff_family_one`: any three-color urn $\mathrm{MVPS}$
with rank-one reinforcement matrix $a_{i,j} = m_i w_j / (w_0 + w_1 + w_2)$ ($m_i > 0$, $w_j > 0$)
is i.i.d. with marginal distribution `urnWeightBaseMeasure w`. -/
theorem IsMVPS.threeColor_iid_of_family_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Fin 3}
    {θ m₀ m₁ m₂ : ℝ} {w : Fin 3 → ℝ} {a : Fin 3 → Fin 3 → ℝ}
    (h : IsMVPS P X θ (urnWeightBaseMeasure w) (urnMatrixKernel a))
    (hw_pos : ∀ i, 0 < w i) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ i j : Fin 3, a i j = ![m₀, m₁, m₂] i * w j / (w 0 + w 1 + w 2)) :
    iIndepFun X P ∧ ∀ n, P.map (X n) = urnWeightBaseMeasure w := by
  have hw_bar : 0 < w 0 + w 1 + w 2 := by linarith [hw_pos 0, hw_pos 1, hw_pos 2]
  have ha_nn : ∀ i j : Fin 3, 0 ≤ a i j := fun i j ↦ by
    rw [ha i j]
    have hmi : 0 < ![m₀, m₁, m₂] i := by fin_cases i <;> assumption
    exact div_nonneg (mul_nonneg hmi.le (hw_pos j).le) hw_bar.le
  exact (h.threeColor_iid_iff_family_one hw_pos ha_nn).mpr ⟨m₀, hm₀, m₁, hm₁, m₂, hm₂, ha⟩

private lemma normalizeKernel_urnMatrixKernel_diagonal {m : ℝ} (hm : 0 < m)
    {a : Fin 3 → Fin 3 → ℝ} (ha : ∀ i j : Fin 3, a i j = if i = j then m else 0) :
    normalizeKernel (urnMatrixKernel a) = Kernel.id ∧
      ∀ i : Fin 3, (urnMatrixKernel a i).real Set.univ = m := by
  have ha_nn : ∀ i j : Fin 3, 0 ≤ a i j := fun i j ↦ by
    rw [ha i j]; split_ifs <;> linarith
  have huniv : ∀ i : Fin 3, (urnMatrixKernel a i).real Set.univ = m := fun i ↦ by
    rw [urnMatrixKernel_real_univ (ha_nn i), Fin.sum_univ_three, ha i 0, ha i 1, ha i 2]
    fin_cases i <;> simp
  refine ⟨?_, huniv⟩
  ext i B hB
  have hR : IsReplacementKernel (urnMatrixKernel a) :=
    isReplacementKernel_urnMatrixKernel ha_nn fun k ↦ by
      rw [← urnMatrixKernel_real_univ (ha_nn k), huniv k]; exact hm
  have : IsMarkovKernel (normalizeKernel (urnMatrixKernel a)) := hR.isMarkovKernel_normalizeKernel
  have heq : normalizeKernel (urnMatrixKernel a) i = Kernel.id i := by
    refine measure_eq_of_forall_real_singleton fun j ↦ ?_
    rw [normalizeKernel_urnMatrixKernel_real_singleton (ha_nn i) j,
      ← urnMatrixKernel_real_univ (ha_nn i), huniv i, ha i j, Kernel.id_apply, measureReal_def,
      Measure.dirac_apply' i (measurableSet_singleton j)]
    by_cases hij : i = j
    · subst hij; simp [div_self hm.ne']
    · simp [hij]
  rw [heq]

/-- **Dirichlet-process directing law of the diagonal three-color Pólya urn**: for initial weights
$w_0, w_1, w_2 > 0$, initial total ball mass $\theta = w_0 + w_1 + w_2$, and diagonal reinforcement
$a = m I_3$ ($m > 0$), any directing random probability measure $\tilde{P}$ of an
$\mathrm{MVPS}(w_0 + w_1 + w_2, \mathrm{urnWeightBaseMeasure}\,w, \mathrm{urnMatrixKernel}\,a)$ is
a Dirichlet process with base measure
$\mathrm{ofReal}((w_0 + w_1 + w_2) / m) \cdot \mathrm{urnWeightBaseMeasure}\,w$. -/
theorem IsMVPS.isDirichletProcess_directing_threeColor_polya
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Fin 3}
    {m : ℝ} {w : Fin 3 → ℝ} {a : Fin 3 → Fin 3 → ℝ}
    (h : IsMVPS P X (w 0 + w 1 + w 2) (urnWeightBaseMeasure w) (urnMatrixKernel a))
    (hm : 0 < m) (ha : ∀ i j : Fin 3, a i j = if i = j then m else 0)
    {P_tilde : Ω → ProbabilityMeasure (Fin 3)}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    ProbabilityTheory.IsDirichletProcess P (fun ω ↦ (P_tilde ω : Measure (Fin 3)))
      (ENNReal.ofReal ((w 0 + w 1 + w 2) / m) • urnWeightBaseMeasure w) := by
  obtain ⟨hnorm, huniv⟩ := normalizeKernel_urnMatrixKernel_diagonal hm ha
  have hpolya : IsMVPS P X ((w 0 + w 1 + w 2) / m) (urnWeightBaseMeasure w) Kernel.id := by
    simpa only [hnorm] using h.of_forall_measureReal_univ_eq hm huniv
  exact hpolya.isDirichletProcess_directing_polya hdir

/-- **Dirichlet prior distribution of the diagonal three-color Pólya urn**: for initial weights
$w_0, w_1, w_2 > 0$, initial total ball mass $\theta = w_0 + w_1 + w_2$, and diagonal reinforcement
$a_{i,j} = m \delta_{i,j}$ ($m > 0$), the singleton-mass vector
$\omega \mapsto (\tilde{P}_\omega(\{0\}), \tilde{P}_\omega(\{1\}), \tilde{P}_\omega(\{2\}))$ in
`EuclideanSpace ℝ (Fin 3)` of any directing random probability measure $\tilde{P}$ has law
`TauCeti.Probability.dirichletMeasure (fun i ↦ w i / m)`. -/
theorem IsMVPS.hasLaw_directing_threeColor_polya
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Fin 3}
    {m : ℝ} {w : Fin 3 → ℝ} {a : Fin 3 → Fin 3 → ℝ}
    (h : IsMVPS P X (w 0 + w 1 + w 2) (urnWeightBaseMeasure w) (urnMatrixKernel a))
    (hw_pos : ∀ i, 0 < w i) (hm : 0 < m)
    (ha : ∀ i j : Fin 3, a i j = if i = j then m else 0)
    {P_tilde : Ω → ProbabilityMeasure (Fin 3)}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i ↦ (P_tilde ω : Measure (Fin 3)).real {i}))
      (TauCeti.Probability.dirichletMeasure fun i ↦ w i / m) P := by
  have hw_bar : 0 < w 0 + w 1 + w 2 := by linarith [hw_pos 0, hw_pos 1, hw_pos 2]
  have hDP := h.isDirichletProcess_directing_threeColor_polya hm ha hdir
  let α : Measure (Fin 3) := ENNReal.ofReal ((w 0 + w 1 + w 2) / m) • urnWeightBaseMeasure w
  have hα_sing (i : Fin 3) : α.real {i} = w i / m := by
    dsimp only [α]
    rw [measureReal_def, smul_apply, smul_eq_mul, urnWeightBaseMeasure_apply_singleton,
      Fin.sum_univ_three, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hw_bar.le hm.le),
      ENNReal.toReal_ofReal (div_nonneg (hw_pos i).le hw_bar.le)]
    field_simp [hw_bar.ne', hm.ne']
  have hlaw := hDP.hasLaw_partition (A := fun i : Fin 3 ↦ ({i} : Set (Fin 3)))
    (fun i ↦ measurableSet_singleton i)
    (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
    (by ext x; simp)
    (fun i ↦ by rw [hα_sing i]; exact div_pos (hw_pos i) hm)
  rwa [funext hα_sing] at hlaw

/-- Concrete two-block nuance $3 \times 3$ reinforcement matrix on `Fin 3` corresponding to initial
ball composition $w = (1, 2, 3)$, nuance blocks $\{0, 1\}, \{2\}$, and unit row mass $m = 1$. -/
def threeColorNuanceExampleMatrix (i j : Fin 3) : ℝ :=
  if i = 2 then
    if j = 2 then 1 else 0
  else
    ![1 / 3, 2 / 3, (0 : ℝ)] j

/-- **Intended-domain non-vacuity check on `Fin 3`**: the canonical Ionescu–Tulcea trajectory law
`mvpsTrajLaw 6 (urnWeightBaseMeasure ![1, 2, 3]) (urnMatrixKernel threeColorNuanceExampleMatrix)`
realizes an $\mathrm{MVPS}$ on `Fin 3` whose reinforcement matrix satisfies
`IsThreeColorExchangeableMatrix ![1, 2, 3] threeColorNuanceExampleMatrix` and whose coordinate
process is exchangeable yet **not** independent and identically distributed. -/
theorem exists_threeColor_nuance_mvpsTrajLaw_exchangeable_not_iid :
    let w : Fin 3 → ℝ := ![1, 2, 3]
    let P := mvpsTrajLaw 6 (urnWeightBaseMeasure w) (urnMatrixKernel threeColorNuanceExampleMatrix)
    let X : ℕ → (ℕ → Fin 3) → Fin 3 := fun n x ↦ x n
    IsMVPS P X 6 (urnWeightBaseMeasure w) (urnMatrixKernel threeColorNuanceExampleMatrix) ∧
      IsThreeColorExchangeableMatrix w threeColorNuanceExampleMatrix ∧
      TauCeti.Probability.Exchangeable P X ∧
      ¬ iIndepFun X P := by
  let w : Fin 3 → ℝ := ![1, 2, 3]
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : 0 < ∑ j : Fin 3, w j := by rw [Fin.sum_univ_three]; norm_num [w]
  have ha_nn : ∀ i j : Fin 3, 0 ≤ threeColorNuanceExampleMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [threeColorNuanceExampleMatrix]
  have ha_row : ∀ i : Fin 3, 0 < ∑ j : Fin 3, threeColorNuanceExampleMatrix i j := fun i ↦ by
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [threeColorNuanceExampleMatrix]
  have : IsProbabilityMeasure (urnWeightBaseMeasure w) :=
    isProbabilityMeasure_urnWeightBaseMeasure (fun i ↦ (hw_pos i).le) hw_sum
  have hMVPS := isMVPS_mvpsTrajLaw (by norm_num : (0 : ℝ) < 6) (urnWeightBaseMeasure w)
    (isReplacementKernel_urnMatrixKernel ha_nn ha_row)
  have hmat : IsThreeColorExchangeableMatrix w threeColorNuanceExampleMatrix := by
    refine Or.inr (Or.inl ⟨1, one_pos, ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩⟩)
    · rcases hi with rfl | rfl <;> norm_num [threeColorNuanceExampleMatrix, w]
    · norm_num [threeColorNuanceExampleMatrix]
    · norm_num [threeColorNuanceExampleMatrix]
    · norm_num [threeColorNuanceExampleMatrix]
  have hexch : TauCeti.Probability.Exchangeable
      (mvpsTrajLaw 6 (urnWeightBaseMeasure w) (urnMatrixKernel threeColorNuanceExampleMatrix))
      (fun n x ↦ x n) :=
    (hMVPS.exchangeable_threeColor_urn_iff hw_pos ha_nn).mpr hmat
  refine ⟨hMVPS, hmat, hexch, fun hind ↦ ?_⟩
  obtain ⟨m₀, _, m₁, _, m₂, hm₂, hfam1⟩ :=
    (hMVPS.threeColor_iid_iff_family_one hw_pos ha_nn).mp
      ⟨hind, hMVPS.map_coord_eq_of_exchangeable hexch⟩
  have h20 := hfam1 2 0
  have ha20 : threeColorNuanceExampleMatrix 2 0 = 0 := by norm_num [threeColorNuanceExampleMatrix]
  rw [ha20] at h20
  norm_num [w] at h20
  linarith

end ThreeColorClassification

end Papers.arxiv_2305_10083
