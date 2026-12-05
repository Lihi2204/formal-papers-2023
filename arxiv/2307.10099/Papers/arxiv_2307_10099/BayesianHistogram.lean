module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2307_10099.UnitCube
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Measurability
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Basic.Real.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-! # Bayesian Histogram Model, Conjugacy, Resolution Sequences, and Multinomial Bin Counts

This module formalizes the asymptotic notation, empirical measure, $d$-dimensional Bayesian
histogram model, Dirichlet–Histogram conjugacy, resolution sequences, prior-mass assumption,
posterior mean estimator, and i.i.d. multinomial bin-count law from Sections 2, 3.1, 3.2, and
Appendix B of `arXiv:2307.10099v1` under standard Lean axioms:

- `AsymptoticLe` ($\lesssim$) and `AsymptoticEquiv` ($\asymp$) with algebraic and power closure.
- `empiricalHistMeasure`: the empirical measure $\hat{P}_n = n^{-1} \sum_{t=1}^n \delta_{Y_t}$.
- `IsProbWeights`, `histogramDensity`, `histogramMeasure`, and the measurable map
  `psiMap` ($\psi_b$) mapping simplex weights to histogram probability measures.
- `knSeq`, `KnSeq`, `bnSeq`, and `PriorTotalBound`: Assumptions 1 and 2 together with dyadic
  resolution bounds.
- `binCount`, `alphaStar`, `posteriorSimplexMeasure` ($z_n^*$), `posteriorHistogramMeasure`
  ($\Pi_n$), `posteriorMeanWeights`, `posteriorMeanHistogram` ($\bar{P}_n$), exact
  Dirichlet–Histogram conjugacy `dirichlet_histogram_conjugacy`, and the multinomial bin-count
  law `hasLaw_binCount_multinomial`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Asymptotic notation $\lesssim$ and $\asymp$ -/

/-- Asymptotic upper bound $a_n \lesssim r_n$: there exist $C > 0$ and $N \in \mathbb{N}$ such
that $a_n \le C r_n$ for all $n \ge N$ (`3notation_defs.tex:19`). -/
def AsymptoticLe (a r : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, a n ≤ C * r n

/-- Unapplied definition of `AsymptoticLe`. -/
theorem asymptoticLe_def :
    AsymptoticLe = fun a r ↦ ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, a n ≤ C * r n := by
  rfl

/-- Characterization of `AsymptoticLe`. -/
theorem asymptoticLe_iff {a r : ℕ → ℝ} :
    AsymptoticLe a r ↔ ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, a n ≤ C * r n := by
  rfl

/-- Asymptotic equivalence $a_n \asymp r_n$: both $a_n \lesssim r_n$ and $r_n \lesssim a_n$
(`3notation_defs.tex:19`). -/
def AsymptoticEquiv (a r : ℕ → ℝ) : Prop :=
  AsymptoticLe a r ∧ AsymptoticLe r a

/-- Unapplied definition of `AsymptoticEquiv`. -/
theorem asymptoticEquiv_def :
    AsymptoticEquiv = fun a r ↦ AsymptoticLe a r ∧ AsymptoticLe r a := by
  rfl

/-- Characterization of `AsymptoticEquiv`. -/
theorem asymptoticEquiv_iff {a r : ℕ → ℝ} :
    AsymptoticEquiv a r ↔ AsymptoticLe a r ∧ AsymptoticLe r a := by
  rfl

/-- Reflexivity of `AsymptoticLe`. -/
theorem AsymptoticLe.refl (a : ℕ → ℝ) : AsymptoticLe a a :=
  ⟨1, zero_lt_one, 0, fun n _ ↦ by rw [one_mul]⟩

/-- Transitivity of `AsymptoticLe`. -/
theorem AsymptoticLe.trans {a b c : ℕ → ℝ} (hab : AsymptoticLe a b) (hbc : AsymptoticLe b c) :
    AsymptoticLe a c := by
  rcases hab with ⟨C₁, hC₁, N₁, h₁⟩
  rcases hbc with ⟨C₂, hC₂, N₂, h₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := h₁ n (le_of_max_le_left hn)
  have h2 := h₂ n (le_of_max_le_right hn)
  calc
    a n ≤ C₁ * b n := h1
    _ ≤ C₁ * (C₂ * c n) := mul_le_mul_of_nonneg_left h2 hC₁.le
    _ = C₁ * C₂ * c n := by ring

/-- Addition of two sequences sharing the same asymptotic upper bound. -/
theorem AsymptoticLe.add {a₁ a₂ r : ℕ → ℝ} (h₁ : AsymptoticLe a₁ r) (h₂ : AsymptoticLe a₂ r) :
    AsymptoticLe (fun n ↦ a₁ n + a₂ n) r := by
  rcases h₁ with ⟨C₁, hC₁, N₁, ha₁⟩
  rcases h₂ with ⟨C₂, hC₂, N₂, ha₂⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := ha₁ n (le_of_max_le_left hn)
  have h2 := ha₂ n (le_of_max_le_right hn)
  linarith

/-- Positive constant scaling on the left of `AsymptoticLe`. -/
theorem AsymptoticLe.const_mul {a r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h : AsymptoticLe a r) :
    AsymptoticLe (fun n ↦ c * a n) r := by
  rcases h with ⟨C, hC, N, ha⟩
  refine ⟨c * C, mul_pos hc hC, N, fun n hn ↦ ?_⟩
  calc
    c * a n ≤ c * (C * r n) := mul_le_mul_of_nonneg_left (ha n hn) hc.le
    _ = c * C * r n := by ring

/-- A global pointwise upper bound implies `AsymptoticLe`. -/
theorem AsymptoticLe.of_forall_le {a r : ℕ → ℝ} (h : ∀ n, a n ≤ r n) :
    AsymptoticLe a r :=
  ⟨1, zero_lt_one, 0, fun n _ ↦ by simpa using h n⟩

/-- Positive real power preservation of `AsymptoticLe` for nonnegative sequences. -/
theorem AsymptoticLe.rpow {a r : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (ha : ∀ n, 0 ≤ a n) (hr : ∀ n, 0 ≤ r n) (h : AsymptoticLe a r) :
    AsymptoticLe (fun n ↦ (a n) ^ α) (fun n ↦ (r n) ^ α) := by
  rcases h with ⟨C, hC, N, hle⟩
  refine ⟨C ^ α, Real.rpow_pos_of_pos hC α, N, fun n hn ↦ ?_⟩
  calc
    (a n) ^ α ≤ (C * r n) ^ α := Real.rpow_le_rpow (ha n) (hle n hn) hα.le
    _ = C ^ α * (r n) ^ α := Real.mul_rpow hC.le (hr n)

/-- Monotonicity of `AsymptoticLe` on the left argument. -/
theorem AsymptoticLe.mono_left {a b r : ℕ → ℝ} (h : AsymptoticLe b r) (hab : ∀ n, a n ≤ b n) :
    AsymptoticLe a r :=
  (AsymptoticLe.of_forall_le hab).trans h

/-- Monotonicity of `AsymptoticLe` on the right argument. -/
theorem AsymptoticLe.mono_right {a r s : ℕ → ℝ} (h : AsymptoticLe a r) (hrs : ∀ n, r n ≤ s n) :
    AsymptoticLe a s :=
  h.trans (AsymptoticLe.of_forall_le hrs)

/-! ### 2. Empirical probability measure $\hat{P}_n$ -/

/-- Empirical probability measure $\hat{P}_n = n^{-1} \sum_{t=1}^n \delta_{Y_t}$ on $[0, 1)^d$
for $n \ge 1$ (`3notation_defs.tex:19`). -/
def empiricalHistMeasure (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → UnitCube d p) : ProbSpace d p :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  TauCeti.Probability.empiricalMeasureOfFintype Y

/-- Unapplied definition of `empiricalHistMeasure`. -/
theorem empiricalHistMeasure_def (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → UnitCube d p) :
    empiricalHistMeasure d p hn Y =
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      TauCeti.Probability.empiricalMeasureOfFintype Y := by
  rfl

/-- Measurability of `Y ↦ empiricalHistMeasure d p hn Y`. -/
theorem measurable_empiricalHistMeasure (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (empiricalHistMeasure d p hn) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact TauCeti.Probability.measurable_empiricalMeasureOfFintype

/-- Real-valued evaluation of the empirical measure $\hat{P}_n$ on any measurable subset $S$
(`3notation_defs.tex:19`). -/
theorem empiricalHistMeasure_apply (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → UnitCube d p) {S : Set (UnitCube d p)} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    ((empiricalHistMeasure d p hn Y : Measure (UnitCube d p)) S).toReal =
      ((Finset.univ.filter fun t : Fin n ↦ Y t ∈ S).card : ℝ) / (n : ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empiricalHistMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hS,
    Fintype.card_fin]
  have hsum :
      (∑ t : Fin n, S.indicator (1 : UnitCube d p → ℝ≥0∞) (Y t)) =
        ((Finset.univ.filter fun t : Fin n ↦ Y t ∈ S).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : Y t ∈ S <;> simp [ht]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

/-! ### 3. Histogram density, histogram probability measure, and the map $\psi_b$ -/

/-- Predicate that a finite weight vector lies in the probability simplex $\mathcal{S}^{|\iota|-1}$
(`3notation_defs.tex:22`). -/
def IsProbWeights {ι : Type*} [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1

/-- Unapplied definition of `IsProbWeights`. -/
theorem isProbWeights_def {ι : Type*} [Fintype ι] :
    (IsProbWeights : (ι → ℝ) → Prop) = fun w ↦ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 := by
  rfl

/-- Characterization of `IsProbWeights`. -/
@[simp]
theorem isProbWeights_iff {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    IsProbWeights w ↔ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 := by
  rfl

/-- The $d$-dimensional histogram density $\sum_{\mathbf{j} \in [b]^d} b^d w_{\mathbf{j}}
\mathbb{I}(y \in A_{\mathbf{j}, b})$ on $[0, 1)^d$ (`3notation_defs.tex:34`). -/
def histogramDensity (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (w : GridIdx d b → ℝ)
    (y : UnitCube d p) : ℝ :=
  ∑ j : GridIdx d b, (b : ℝ) ^ d * w j * Set.indicator (gridCell d p b j) 1 y

/-- Unapplied definition of `histogramDensity`. -/
theorem histogramDensity_def (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (w : GridIdx d b → ℝ) :
    histogramDensity d p b w =
      fun y ↦ ∑ j : GridIdx d b, (b : ℝ) ^ d * w j * Set.indicator (gridCell d p b j) 1 y := by
  rfl

/-- Pointwise evaluation formula for `histogramDensity`. -/
@[simp]
theorem histogramDensity_apply (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (w : GridIdx d b → ℝ)
    (y : UnitCube d p) :
    histogramDensity d p b w y =
      ∑ j : GridIdx d b, (b : ℝ) ^ d * w j * Set.indicator (gridCell d p b j) 1 y := by
  rfl

/-- On any grid cell $A_{\mathbf{j}, b}$, the histogram density equals $b^d w_{\mathbf{j}}$. -/
theorem histogramDensity_apply_of_mem (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (w : GridIdx d b → ℝ)
    {j : GridIdx d b} {y : UnitCube d p} (hy : y ∈ gridCell d p b j) :
    histogramDensity d p b w y = (b : ℝ) ^ d * w j := by
  rw [histogramDensity_apply, Finset.sum_eq_single j]
  · simp [hy]
  · intro k _ hkj
    have hnot : y ∉ gridCell d p b k :=
      Set.disjoint_left.mp (pairwise_disjoint_gridCell d p b hkj.symm) hy
    simp [hnot]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Evaluation of `histogramDensity` via `binIndex`. -/
theorem histogramDensity_apply_binIndex (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (w : GridIdx d b → ℝ) (y : UnitCube d p) :
    histogramDensity d p b w y = (b : ℝ) ^ d * w (binIndex d p b hb y) :=
  histogramDensity_apply_of_mem d p b w (mem_gridCell_binIndex d p hb y)

/-- Nonnegativity of `histogramDensity` for nonnegative weights. -/
theorem histogramDensity_nonneg (d : ℕ) (p : ℝ≥0∞) (b : ℕ) {w : GridIdx d b → ℝ}
    (hw : ∀ j, 0 ≤ w j) (y : UnitCube d p) :
    0 ≤ histogramDensity d p b w y := by
  rw [histogramDensity_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hind : 0 ≤ Set.indicator (gridCell d p b j) (1 : UnitCube d p → ℝ) y := by
    by_cases hy : y ∈ gridCell d p b j <;> simp [hy]
  exact mul_nonneg (mul_nonneg (by positivity) (hw j)) hind

/-- Borel measurability of `histogramDensity`. -/
theorem measurable_histogramDensity (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (w : GridIdx d b → ℝ) :
    Measurable (histogramDensity d p b w) := by
  rw [histogramDensity_def]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact measurable_const.mul (measurable_const.indicator (measurableSet_gridCell d p b j))

/-- The $d$-dimensional histogram measure $\mathrm{Hist}(\cdot \mid w, b)$ on $[0, 1)^d$
(`3notation_defs.tex:34`). -/
def histogramMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (_hb : 1 ≤ b)
    (w : GridIdx d b → ℝ) : Measure (UnitCube d p) :=
  (unitCubeVolume d p : Measure (UnitCube d p)).withDensity
    (fun y ↦ ENNReal.ofReal (histogramDensity d p b w y))

/-- Unapplied definition of `histogramMeasure`. -/
theorem histogramMeasure_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    (w : GridIdx d b → ℝ) :
    histogramMeasure d p b hb w =
      (unitCubeVolume d p : Measure (UnitCube d p)).withDensity
        (fun y ↦ ENNReal.ofReal (histogramDensity d p b w y)) := by
  rfl

/-- Exact evaluation of `histogramMeasure` on any measurable subset $S \subseteq [0, 1)^d$ as a
finite cell-wise weighted sum. -/
theorem histogramMeasure_apply (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    (w : GridIdx d b → ℝ) {S : Set (UnitCube d p)} (hS : MeasurableSet S) :
    histogramMeasure d p b hb w S =
      ∑ j : GridIdx d b,
        ENNReal.ofReal ((b : ℝ) ^ d * w j) *
          (unitCubeVolume d p : Measure (UnitCube d p)) (S ∩ gridCell d p b j) := by
  rw [histogramMeasure_def, withDensity_apply _ hS]
  have hpart : S = ⋃ j : GridIdx d b, (S ∩ gridCell d p b j) := by
    rw [← Set.inter_iUnion, iUnion_gridCell d p hb, Set.inter_univ]
  have hdisj : Pairwise (Disjoint on fun j : GridIdx d b ↦ S ∩ gridCell d p b j) :=
    fun j₁ j₂ hj ↦ (pairwise_disjoint_gridCell d p b hj).mono Set.inter_subset_right
      Set.inter_subset_right
  have hmeas : ∀ j : GridIdx d b, MeasurableSet (S ∩ gridCell d p b j) :=
    fun j ↦ hS.inter (measurableSet_gridCell d p b j)
  conv_lhs => rw [hpart]
  rw [lintegral_iUnion hmeas hdisj, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∫⁻ y in S ∩ gridCell d p b j, ENNReal.ofReal (histogramDensity d p b w y)
          ∂(unitCubeVolume d p : Measure (UnitCube d p)) =
        ∫⁻ _y in S ∩ gridCell d p b j, ENNReal.ofReal ((b : ℝ) ^ d * w j)
          ∂(unitCubeVolume d p : Measure (UnitCube d p)) := by
    refine setLIntegral_congr_fun (hmeas j) fun y hy ↦ ?_
    rw [histogramDensity_apply_of_mem d p b w hy.2]
  rw [hconst, setLIntegral_const]

/-- On each grid cell $A_{\mathbf{j}, b}$ with $w_{\mathbf{j}} \ge 0$, the histogram measure
assigns exact mass $w_{\mathbf{j}}$. -/
theorem histogramMeasure_gridCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    (w : GridIdx d b → ℝ) {j : GridIdx d b} (_hwj : 0 ≤ w j) :
    histogramMeasure d p b hb w (gridCell d p b j) = ENNReal.ofReal (w j) := by
  rw [histogramMeasure_apply d p b hb w (measurableSet_gridCell d p b j),
    Finset.sum_eq_single j]
  · rw [Set.inter_self, unitCubeVolume_gridCell d p hb j,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg b),
      ENNReal.ofReal_natCast, mul_right_comm, ENNReal.mul_inv_cancel, one_mul]
    · exact pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top b)
  · intro k _ hkj
    have hemp : gridCell d p b j ∩ gridCell d p b k = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_gridCell d p b hkj.symm)
    simp [hemp]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Real-valued grid-cell evaluation of `histogramMeasure`. -/
theorem histogramMeasure_gridCell_toReal (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    (w : GridIdx d b → ℝ) {j : GridIdx d b} (hwj : 0 ≤ w j) :
    (histogramMeasure d p b hb w (gridCell d p b j)).toReal = w j := by
  rw [histogramMeasure_gridCell d p b hb w hwj, ENNReal.toReal_ofReal hwj]

/-- Total mass of `histogramMeasure` for nonnegative weights equals $\sum_{\mathbf{j}}
w_{\mathbf{j}}$. -/
theorem histogramMeasure_univ (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    {w : GridIdx d b → ℝ} (hw : ∀ j, 0 ≤ w j) :
    histogramMeasure d p b hb w Set.univ = ENNReal.ofReal (∑ j : GridIdx d b, w j) := by
  rw [← iUnion_gridCell d p hb,
    measure_iUnion (pairwise_disjoint_gridCell d p b) (measurableSet_gridCell d p b),
    tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j)]
  exact Finset.sum_congr rfl fun j _ ↦ histogramMeasure_gridCell d p b hb w (hw j)

/-- A histogram measure with probability weights is a probability measure. -/
theorem isProbabilityMeasure_histogramMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ)
    (hb : 1 ≤ b) {w : GridIdx d b → ℝ} (hw : IsProbWeights w) :
    IsProbabilityMeasure (histogramMeasure d p b hb w) :=
  ⟨by rw [histogramMeasure_univ d p b hb hw.1, hw.2, ENNReal.ofReal_one]⟩

/-- The probability simplex `{π | IsProbWeights (fun j ↦ π j)}` is Borel measurable in
`EuclideanSpace ℝ (GridIdx d b)`. -/
theorem measurableSet_isProbWeights (d b : ℕ) :
    MeasurableSet {π : EuclideanSpace ℝ (GridIdx d b) | IsProbWeights (fun j ↦ π j)} := by
  have hset :
      {π : EuclideanSpace ℝ (GridIdx d b) | IsProbWeights (fun j ↦ π j)} =
        (⋂ j : GridIdx d b, (fun π : EuclideanSpace ℝ (GridIdx d b) ↦ π j) ⁻¹' Set.Ici 0) ∩
          (fun π : EuclideanSpace ℝ (GridIdx d b) ↦ ∑ j : GridIdx d b, π j) ⁻¹' {1} := by
    ext π
    simp [IsProbWeights]
  rw [hset]
  refine (MeasurableSet.iInter fun j ↦ ?_).inter ?_
  · exact measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable
  · exact (measurableSet_singleton 1).preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable)

/-- Measurability of `π ↦ histogramMeasure d p b hb (fun j ↦ π j)`. -/
theorem measurable_histogramMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b) :
    Measurable (fun π : EuclideanSpace ℝ (GridIdx d b) ↦
      histogramMeasure d p b hb (fun j ↦ π j)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have heq :
      (fun π : EuclideanSpace ℝ (GridIdx d b) ↦ histogramMeasure d p b hb (fun j ↦ π j) S) =
        fun π ↦ ∑ j : GridIdx d b,
          ENNReal.ofReal ((b : ℝ) ^ d * π j) *
            (unitCubeVolume d p : Measure (UnitCube d p)) (S ∩ gridCell d p b j) := by
    ext π
    exact histogramMeasure_apply d p b hb (fun j ↦ π j) hS
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable)).mul_const _

/-- The map $\psi_b : \mathcal{S}^{b^d - 1} \to \mathcal{P}_d$ (extended off the simplex by
`unitCubeVolume d p`) taking simplex weights to the corresponding histogram probability measure
(`4ddim_bayes_hist.tex:27-30`). -/
def psiMap (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    (π : EuclideanSpace ℝ (GridIdx d b)) : ProbSpace d p :=
  let _ : Decidable (IsProbWeights (fun j ↦ π j)) := Classical.propDecidable _
  ⟨if IsProbWeights (fun j ↦ π j) then
      histogramMeasure d p b hb (fun j ↦ π j)
    else
      (unitCubeVolume d p : Measure (UnitCube d p)), by
    split_ifs with h
    · exact isProbabilityMeasure_histogramMeasure d p b hb h
    · exact (unitCubeVolume d p).2⟩

/-- Unapplied underlying-measure formula for `psiMap`. -/
theorem psiMap_toMeasure_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    (π : EuclideanSpace ℝ (GridIdx d b)) :
    let _ : Decidable (IsProbWeights (fun j ↦ π j)) := Classical.propDecidable _
    (psiMap d p b hb π : Measure (UnitCube d p)) =
      if IsProbWeights (fun j ↦ π j) then
        histogramMeasure d p b hb (fun j ↦ π j)
      else
        (unitCubeVolume d p : Measure (UnitCube d p)) := by
  rfl

/-- On valid probability weights, the underlying measure of `psiMap` is `histogramMeasure`. -/
theorem psiMap_toMeasure_of_isProbWeights (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    {π : EuclideanSpace ℝ (GridIdx d b)} (hπ : IsProbWeights (fun j ↦ π j)) :
    (psiMap d p b hb π : Measure (UnitCube d p)) = histogramMeasure d p b hb (fun j ↦ π j) := by
  classical
  have h := psiMap_toMeasure_def d p b hb π
  dsimp only at h
  rw [h, ite_eq_left_iff]
  exact fun hn ↦ absurd hπ hn

/-- On valid probability weights, `psiMap` assigns exact mass $\pi_{\mathbf{j}}$ to grid cell
$A_{\mathbf{j}, b}$. -/
theorem psiMap_apply_gridCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b)
    {π : EuclideanSpace ℝ (GridIdx d b)} (hπ : IsProbWeights (fun j ↦ π j)) (j : GridIdx d b) :
    ((psiMap d p b hb π : Measure (UnitCube d p)) (gridCell d p b j)).toReal = π j := by
  rw [psiMap_toMeasure_of_isProbWeights d p b hb hπ,
    histogramMeasure_gridCell_toReal d p b hb _ (hπ.1 j)]

/-- Giry measurability of $\psi_b : \mathbb{R}^{[b]^d} \to \mathcal{P}_d$. -/
theorem measurable_psiMap (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ℕ) (hb : 1 ≤ b) :
    Measurable (psiMap d p b hb) := by
  classical
  have hval :
      (fun π : EuclideanSpace ℝ (GridIdx d b) ↦ (psiMap d p b hb π : Measure (UnitCube d p))) =
        Set.piecewise {π : EuclideanSpace ℝ (GridIdx d b) | IsProbWeights (fun j ↦ π j)}
          (fun π ↦ histogramMeasure d p b hb (fun j ↦ π j))
          (fun _ ↦ (unitCubeVolume d p : Measure (UnitCube d p))) := by
    ext π s
    by_cases hπ : IsProbWeights (fun j ↦ π j)
    · rw [psiMap_toMeasure_of_isProbWeights d p b hb hπ, Set.piecewise_eq_of_mem _ _ _ hπ]
    · have h := psiMap_toMeasure_def d p b hb π
      dsimp only at h
      rw [h, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hπ),
        Set.piecewise_eq_of_notMem _ _ _ hπ]
  exact Measurable.subtype_mk (hval ▸ Measurable.piecewise (measurableSet_isProbWeights d b)
    (measurable_histogramMeasure d p b hb) measurable_const)

/-! ### 4. Resolution sequences $k_n$, $K_n$, $b_n$ and Assumptions 1–2 -/

/-- Assumption 1 resolution sequence $k_n = n^{1/(2v)}$ for $d \le 2v$ and $k_n = n^{1/d}$ for
$d > 2v$ (`4ddim_bayes_hist.tex:70-77`, `\label{knDef}`). -/
def knSeq (d : ℕ) (v : ℝ) (n : ℕ) : ℝ :=
  if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ (1 / (2 * v)) else (n : ℝ) ^ (1 / (d : ℝ))

/-- Unapplied definition of `knSeq`. -/
theorem knSeq_def (d : ℕ) (v : ℝ) :
    knSeq d v =
      fun n : ℕ ↦
        if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ (1 / (2 * v)) else (n : ℝ) ^ (1 / (d : ℝ)) := by
  rfl

/-- Pointwise evaluation of `knSeq`. -/
@[simp]
theorem knSeq_apply (d : ℕ) (v : ℝ) (n : ℕ) :
    knSeq d v n =
      if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ (1 / (2 * v)) else (n : ℝ) ^ (1 / (d : ℝ)) := by
  rfl

/-- Dyadic resolution exponent $K_n := \lceil \log_2(k_n) \rceil$ (`4ddim_bayes_hist.tex:53`). -/
def KnSeq (k : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (k n))

/-- Unapplied definition of `KnSeq`. -/
theorem KnSeq_def (k : ℕ → ℝ) :
    KnSeq k = fun n ↦ Nat.ceil (Real.logb 2 (k n)) := by
  rfl

/-- Pointwise evaluation of `KnSeq`. -/
@[simp]
theorem KnSeq_apply (k : ℕ → ℝ) (n : ℕ) :
    KnSeq k n = Nat.ceil (Real.logb 2 (k n)) := by
  rfl

/-- Dyadic per-axis bin count $b_n := 2^{K_n} = 2^{\lceil \log_2(k_n) \rceil}$
(`4ddim_bayes_hist.tex:10,53`). -/
def bnSeq (k : ℕ → ℝ) (n : ℕ) : ℕ :=
  2 ^ KnSeq k n

/-- Unapplied definition of `bnSeq`. -/
theorem bnSeq_def (k : ℕ → ℝ) :
    bnSeq k = fun n ↦ 2 ^ KnSeq k n := by
  rfl

/-- Pointwise evaluation of `bnSeq`. -/
@[simp]
theorem bnSeq_apply (k : ℕ → ℝ) (n : ℕ) :
    bnSeq k n = 2 ^ KnSeq k n := by
  rfl

/-- Assumption 2 prior total-mass upper bound (`4ddim_bayes_hist.tex:79-87`,
`\label{alphaUpperBound}`). -/
def PriorTotalBound (d : ℕ) (v : ℝ) (k : ℕ → ℝ) (α : ∀ n, GridIdx d (bnSeq k n) → ℝ) : Prop :=
  AsymptoticLe (fun n ↦ ∑ j, α n j)
    (fun n ↦ if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ (1 / 2 : ℝ) else (n : ℝ) ^ (1 - v / (d : ℝ)))

/-- Unapplied definition of `PriorTotalBound`. -/
theorem priorTotalBound_def (d : ℕ) (v : ℝ) (k : ℕ → ℝ) :
    PriorTotalBound d v k =
      fun α ↦ AsymptoticLe (fun n ↦ ∑ j, α n j)
        (fun n ↦ if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ (1 / 2 : ℝ)
          else (n : ℝ) ^ (1 - v / (d : ℝ))) := by
  rfl

/-- Characterization of `PriorTotalBound`. -/
theorem priorTotalBound_iff (d : ℕ) (v : ℝ) (k : ℕ → ℝ) (α : ∀ n, GridIdx d (bnSeq k n) → ℝ) :
    PriorTotalBound d v k α ↔
      AsymptoticLe (fun n ↦ ∑ j, α n j)
        (fun n ↦ if (d : ℝ) ≤ 2 * v then (n : ℝ) ^ (1 / 2 : ℝ)
          else (n : ℝ) ^ (1 - v / (d : ℝ))) := by
  rfl

/-- The dyadic bin count $b_n = 2^{K_n}$ is always at least $1$. -/
theorem one_le_bnSeq (k : ℕ → ℝ) (n : ℕ) : 1 ≤ bnSeq k n :=
  Nat.one_le_two_pow

/-- For $d \ge 1$, $v \ge 1$, and $n \ge 1$, the resolution sequence satisfies $1 \le k_n$. -/
theorem one_le_knSeq {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ knSeq d v n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [knSeq_apply]
  split_ifs
  · exact Real.one_le_rpow hn1 (by positivity)
  · exact Real.one_le_rpow hn1 (by positivity)

/-- For $d \ge 1$, $v \ge 1$, and $n \ge 1$, $k_n \le b_n$. -/
theorem knSeq_le_bnSeq {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    knSeq d v n ≤ (bnSeq (knSeq d v) n : ℝ) := by
  have hk_pos : 0 < knSeq d v n := zero_lt_one.trans_le (one_le_knSeq hd hv hn)
  have hceil : Real.logb 2 (knSeq d v n) ≤ (KnSeq (knSeq d v) n : ℝ) :=
    Nat.le_ceil (Real.logb 2 (knSeq d v n))
  calc
    knSeq d v n = (2 : ℝ) ^ Real.logb 2 (knSeq d v n) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hk_pos).symm
    _ ≤ (2 : ℝ) ^ (KnSeq (knSeq d v) n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    _ = (bnSeq (knSeq d v) n : ℝ) := by
      rw [Real.rpow_natCast, bnSeq_apply]; norm_cast

/-- For $d \ge 1$, $v \ge 1$, and $n \ge 1$, $b_n \le 2 k_n$. -/
theorem bnSeq_le_two_mul_knSeq {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    (bnSeq (knSeq d v) n : ℝ) ≤ 2 * knSeq d v n := by
  have hk1 : 1 ≤ knSeq d v n := one_le_knSeq hd hv hn
  have hk_pos : 0 < knSeq d v n := zero_lt_one.trans_le hk1
  have hlog_nn : 0 ≤ Real.logb 2 (knSeq d v n) := Real.logb_nonneg (by norm_num) hk1
  have hceil : (KnSeq (knSeq d v) n : ℝ) ≤ Real.logb 2 (knSeq d v n) + 1 :=
    (Nat.ceil_lt_add_one hlog_nn).le
  calc
    (bnSeq (knSeq d v) n : ℝ) = (2 : ℝ) ^ (KnSeq (knSeq d v) n : ℝ) := by
      rw [Real.rpow_natCast, bnSeq_apply]; norm_cast
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (knSeq d v n) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    _ = (2 : ℝ) ^ Real.logb 2 (knSeq d v n) * (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_add (by norm_num) _ _
    _ = 2 * knSeq d v n := by
      rw [Real.rpow_logb (by norm_num) (by norm_num) hk_pos, Real.rpow_one, mul_comm]

/-- For $d \ge 1$, $v \ge 1$, and $n \ge 2$, the dyadic level satisfies $K_n \ge 1$. -/
theorem KnSeq_pos_of_two_le {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ KnSeq (knSeq d v) n := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_gt : 1 < knSeq d v n := by
    rw [knSeq_apply]
    split_ifs
    · exact Real.one_lt_rpow hn1 (by positivity)
    · exact Real.one_lt_rpow hn1 (by positivity)
  have hlog_pos : 0 < Real.logb 2 (knSeq d v n) := Real.logb_pos (by norm_num) hk_gt
  exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hlog_pos)

/-- Upper bound $K_n \le \log_2(k_n) + 1$ for $d \ge 1$, $v \ge 1$, $n \ge 1$. -/
theorem KnSeq_le_logb_add_one {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    (KnSeq (knSeq d v) n : ℝ) ≤ Real.logb 2 (knSeq d v n) + 1 := by
  have hlog_nn : 0 ≤ Real.logb 2 (knSeq d v n) :=
    Real.logb_nonneg (by norm_num) (one_le_knSeq hd hv hn)
  exact (Nat.ceil_lt_add_one hlog_nn).le

/-- Boundary-case bound $K_n \le (2 / d) \log_2 n$ when $d = 2v$ and $n \ge 2^d$. -/
theorem KnSeq_le_two_div_d_mul_logb {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hdv : (d : ℝ) = 2 * v)
    {n : ℕ} (hn : 2 ^ d ≤ n) :
    (KnSeq (knSeq d v) n : ℝ) ≤ (2 / (d : ℝ)) * Real.logb 2 (n : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_ge_pow : (2 : ℝ) ^ d ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast Nat.one_le_two_pow) hn_ge_pow
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hk_eq : knSeq d v n = (n : ℝ) ^ (1 / (d : ℝ)) := by
    rw [knSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hdv.le h), ← hdv]
  have hlog_k : Real.logb 2 (knSeq d v n) = (1 / (d : ℝ)) * Real.logb 2 (n : ℝ) := by
    rw [hk_eq, Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
  have hd_le_log : (d : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : Real.logb 2 ((2 : ℝ) ^ d) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_ge_pow
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hpow
  have hone_le : (1 : ℝ) ≤ (1 / (d : ℝ)) * Real.logb 2 (n : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd_pos]
    simpa using hd_le_log
  have hceil : (KnSeq (knSeq d v) n : ℝ) ≤ Real.logb 2 (knSeq d v n) + 1 :=
    (Nat.ceil_lt_add_one (by rw [hlog_k]; linarith)).le
  have hsplit : (2 / (d : ℝ)) * Real.logb 2 (n : ℝ) =
      (1 / (d : ℝ)) * Real.logb 2 (n : ℝ) + (1 / (d : ℝ)) * Real.logb 2 (n : ℝ) := by ring
  linarith

/-- Natural-logarithm form of `KnSeq_le_two_div_d_mul_logb`:
$K_n \le \frac{2}{d \log 2} \log n$ when $d = 2v$ and $n \ge 2^d$. -/
theorem KnSeq_le_two_div_d_log_two_mul_log {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hdv : (d : ℝ) = 2 * v)
    {n : ℕ} (hn : 2 ^ d ≤ n) :
    (KnSeq (knSeq d v) n : ℝ) ≤ (2 / ((d : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by
  have h := KnSeq_le_two_div_d_mul_logb hd hdv hn
  rw [Real.logb] at h
  calc
    (KnSeq (knSeq d v) n : ℝ) ≤ (2 / (d : ℝ)) * (Real.log (n : ℝ) / Real.log 2) := h
    _ = (2 / ((d : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by ring

/-- Dyadic decay bound $(1/2)^{K_n v} \le k_n^{-v}$ for $d \ge 1$, $v \ge 1$, $n \ge 1$. -/
theorem inv_two_pow_KnSeq_le {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ^ ((KnSeq (knSeq d v) n : ℝ) * v) ≤ (knSeq d v n) ^ (-v) := by
  have hk_pos : 0 < knSeq d v n := zero_lt_one.trans_le (one_le_knSeq hd hv hn)
  have hkb : knSeq d v n ≤ (bnSeq (knSeq d v) n : ℝ) := knSeq_le_bnSeq hd hv hn
  have hbase : (1 / 2 : ℝ) ^ ((KnSeq (knSeq d v) n : ℝ) * v) =
      ((bnSeq (knSeq d v) n : ℝ)) ^ (-v) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_mul (by norm_num),
      Real.rpow_natCast, ← Real.rpow_neg (by positivity), bnSeq_apply]
    norm_cast
  rw [hbase]
  exact Real.rpow_le_rpow_of_nonpos hk_pos hkb (by linarith)

/-! ### 5. Bin counts, posterior $z_n^*$, $\Pi_n$, posterior mean $\bar{P}_n$, conjugacy, and
multinomial law -/

/-- Sample count $\sum_{t=1}^n \mathbb{I}(Y_t \in A_{\mathbf{j}, b})$ in grid cell
$A_{\mathbf{j}, b}$. -/
def binCount (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {n : ℕ}
    (Y : Fin n → UnitCube d p) (j : GridIdx d b) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ binIndex d p b hb (Y t) = j).card

/-- Unapplied definition of `binCount`. -/
theorem binCount_def (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {n : ℕ}
    (Y : Fin n → UnitCube d p) :
    binCount d p hb Y = fun j ↦
      (Finset.univ.filter fun t : Fin n ↦ binIndex d p b hb (Y t) = j).card := by
  rfl

/-- Pointwise evaluation of `binCount`. -/
theorem binCount_apply (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {n : ℕ}
    (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    binCount d p hb Y j =
      (Finset.univ.filter fun t : Fin n ↦ binIndex d p b hb (Y t) = j).card := by
  rfl

/-- Equivalent expression of `binCount` as the fiber cardinality of `binIndex`. -/
theorem binCount_eq_filter_binIndex (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {n : ℕ}
    (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    binCount d p hb Y j =
      (Finset.univ.filter fun t : Fin n ↦ binIndex d p b hb (Y t) = j).card := by
  rfl

/-- Equivalent expression of `binCount` in terms of membership in `gridCell d p b j`. -/
theorem binCount_eq_filter_mem (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {n : ℕ}
    (Y : Fin n → UnitCube d p) (j : GridIdx d b) [DecidablePred (· ∈ gridCell d p b j)] :
    binCount d p hb Y j =
      (Finset.univ.filter fun t : Fin n ↦ Y t ∈ gridCell d p b j).card := by
  rw [binCount_apply]
  congr 1
  ext t
  simp [mem_gridCell_iff_binIndex_eq d p hb]

/-- The bin counts over all grid cells sum to the sample size $n$. -/
theorem sum_binCount (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {n : ℕ}
    (Y : Fin n → UnitCube d p) :
    ∑ j : GridIdx d b, binCount d p hb Y j = n := by
  simp_rw [binCount_eq_filter_binIndex d p hb Y]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (GridIdx d b)))
    (f := fun t ↦ binIndex d p b hb (Y t)) (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

/-- Measurability of the individual cell count `Y ↦ binCount d p hb Y j`. -/
theorem measurable_binCount_apply (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (j : GridIdx d b) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ binCount d p hb Y j) := by
  have heq :
      (fun Y : Fin n → UnitCube d p ↦ binCount d p hb Y j) =
        fun Y ↦ ∑ t : Fin n, if binIndex d p b hb (Y t) = j then 1 else 0 := by
    ext Y
    rw [binCount_eq_filter_binIndex d p hb Y j, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hset : MeasurableSet {Y : Fin n → UnitCube d p | binIndex d p b hb (Y t) = j} :=
    (measurableSet_singleton j).preimage
      ((measurable_binIndex d p hb).comp (measurable_pi_apply t))
  exact Measurable.ite hset measurable_const measurable_const

/-- Measurability of the bin-count vector `Y ↦ binCount d p hb Y`. -/
theorem measurable_binCount (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ binCount d p hb Y) :=
  Measurable.of_eval (measurable_binCount_apply d p hb n)

/-- Posterior Dirichlet concentration parameters
$\alpha^*_{\mathbf{j}, b} = \alpha_{\mathbf{j}, b} + \sum_{t=1}^n \mathbb{I}(Y_t \in
A_{\mathbf{j}, b})$ (`4ddim_bayes_hist.tex:40`). -/
def alphaStar (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) (j : GridIdx d b) : ℝ :=
  α j + (binCount d p hb Y j : ℝ)

/-- Unapplied definition of `alphaStar`. -/
theorem alphaStar_def (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) :
    alphaStar d p hb α Y = fun j ↦ α j + (binCount d p hb Y j : ℝ) := by
  rfl

/-- Pointwise evaluation of `alphaStar`. -/
@[simp]
theorem alphaStar_apply (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    alphaStar d p hb α Y j = α j + (binCount d p hb Y j : ℝ) := by
  rfl

/-- The sum of posterior concentration parameters equals $n + \sum_{\mathbf{j}}
\alpha_{\mathbf{j}}$. -/
theorem sum_alphaStar (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) :
    ∑ j : GridIdx d b, alphaStar d p hb α Y j = (n : ℝ) + ∑ j : GridIdx d b, α j := by
  simp_rw [alphaStar_apply, Finset.sum_add_distrib, ← Nat.cast_sum, sum_binCount d p hb Y,
    add_comm]

/-- Positivity of `alphaStar` for strictly positive prior parameters. -/
theorem alphaStar_pos (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {α : GridIdx d b → ℝ}
    (hα : ∀ j, 0 < α j) {n : ℕ} (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    0 < alphaStar d p hb α Y j := by
  rw [alphaStar_apply]
  have hnn : (0 : ℝ) ≤ (binCount d p hb Y j : ℝ) := Nat.cast_nonneg _
  linarith [hα j]

/-- Nonnegativity of `alphaStar` for nonnegative prior parameters. -/
theorem alphaStar_nonneg (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {α : GridIdx d b → ℝ}
    (hα : ∀ j, 0 ≤ α j) {n : ℕ} (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    0 ≤ alphaStar d p hb α Y j := by
  rw [alphaStar_apply]
  exact add_nonneg (hα j) (Nat.cast_nonneg _)

/-- Positivity of $\sum_{\mathbf{j}} \alpha^*_{\mathbf{j}, b}$ whenever $\alpha \ge 0$ and
$n \ge 1$. -/
theorem sum_alphaStar_pos (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) {α : GridIdx d b → ℝ}
    (hα : ∀ j, 0 ≤ α j) {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → UnitCube d p) :
    0 < ∑ j : GridIdx d b, alphaStar d p hb α Y j := by
  rw [sum_alphaStar]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_nn : 0 ≤ ∑ j : GridIdx d b, α j := Finset.sum_nonneg fun j _ ↦ hα j
  linarith

/-- Measurability of `Y ↦ alphaStar d p hb α Y`. -/
theorem measurable_alphaStar (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    (n : ℕ) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ alphaStar d p hb α Y) :=
  Measurable.of_eval fun j ↦
    measurable_const.add
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_binCount_apply d p hb n j))

/-- Posterior distribution $z_n^*(\cdot \mid Y_1, \dots, Y_n) = \mathrm{Dir}(\cdot \mid
\boldsymbol{\alpha}^*)$ on the simplex (`4ddim_bayes_hist.tex:38-40`). -/
def posteriorSimplexMeasure (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) : Measure (EuclideanSpace ℝ (GridIdx d b)) :=
  TauCeti.Probability.dirichletMeasure (alphaStar d p hb α Y)

/-- Unapplied definition of `posteriorSimplexMeasure`. -/
theorem posteriorSimplexMeasure_def (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) :
    posteriorSimplexMeasure d p hb α Y =
      TauCeti.Probability.dirichletMeasure (alphaStar d p hb α Y) := by
  rfl

/-- For strictly positive prior parameters, `posteriorSimplexMeasure` is a probability measure. -/
theorem isProbabilityMeasure_posteriorSimplexMeasure (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j) {n : ℕ} (Y : Fin n → UnitCube d p) :
    IsProbabilityMeasure (posteriorSimplexMeasure d p hb α Y) := by
  let _ : Nonempty (GridIdx d b) := ⟨fun _ ↦ ⟨0, hb⟩⟩
  rw [posteriorSimplexMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (alphaStar_pos d p hb hα Y)

/-- Measurability of `Y ↦ posteriorSimplexMeasure d p hb α Y`. -/
theorem measurable_posteriorSimplexMeasure (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (n : ℕ) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ posteriorSimplexMeasure d p hb α Y) :=
  TauCeti.Probability.measurable_dirichletMeasure.comp (measurable_alphaStar d p hb α n)

/-- Induced posterior distribution $\Pi_n(\cdot \mid Y_1, \dots, Y_n)$ on $\mathcal{P}_d$ obtained
by pushing `posteriorSimplexMeasure` forward along $\psi_b$ (`4ddim_bayes_hist.tex:32-36`). -/
def posteriorHistogramMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) {n : ℕ} (Y : Fin n → UnitCube d p) : Measure (ProbSpace d p) :=
  (posteriorSimplexMeasure d p hb α Y).map (psiMap d p b hb)

/-- Unapplied definition of `posteriorHistogramMeasure`. -/
theorem posteriorHistogramMeasure_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) {n : ℕ} (Y : Fin n → UnitCube d p) :
    posteriorHistogramMeasure d p hb α Y =
      (posteriorSimplexMeasure d p hb α Y).map (psiMap d p b hb) := by
  rfl

/-- For strictly positive prior parameters, `posteriorHistogramMeasure` is a probability measure. -/
theorem isProbabilityMeasure_posteriorHistogramMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {b : ℕ} (hb : 1 ≤ b) {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j)
    {n : ℕ} (Y : Fin n → UnitCube d p) :
    IsProbabilityMeasure (posteriorHistogramMeasure d p hb α Y) := by
  have _ : IsProbabilityMeasure (posteriorSimplexMeasure d p hb α Y) :=
    isProbabilityMeasure_posteriorSimplexMeasure d p hb hα Y
  rw [posteriorHistogramMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_psiMap d p b hb).aemeasurable).mpr
    inferInstance

/-- Preimage formula $\Pi_n(B \mid Y) = z_n^*(\psi_b^{-1}(B) \mid Y)$ (`4ddim_bayes_hist.tex:35`,
Eq. (3.2)). -/
theorem posteriorHistogramMeasure_apply (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) {n : ℕ} (Y : Fin n → UnitCube d p)
    {B : Set (ProbSpace d p)} (hB : MeasurableSet B) :
    posteriorHistogramMeasure d p hb α Y B =
      posteriorSimplexMeasure d p hb α Y (psiMap d p b hb ⁻¹' B) := by
  rw [posteriorHistogramMeasure_def, Measure.map_apply (measurable_psiMap d p b hb) hB]

/-- Measurability of `Y ↦ posteriorHistogramMeasure d p hb α Y B` for every measurable set $B$. -/
theorem measurable_posteriorHistogramMeasure_apply (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ) (n : ℕ)
    {B : Set (ProbSpace d p)} (hB : MeasurableSet B) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ posteriorHistogramMeasure d p hb α Y B) := by
  have heq :
      (fun Y : Fin n → UnitCube d p ↦ posteriorHistogramMeasure d p hb α Y B) =
        fun Y ↦ posteriorSimplexMeasure d p hb α Y (psiMap d p b hb ⁻¹' B) := by
    ext Y
    exact posteriorHistogramMeasure_apply d p hb α Y hB
  rw [heq]
  exact (Measure.measurable_coe (hB.preimage (measurable_psiMap d p b hb))).comp
    (measurable_posteriorSimplexMeasure d p hb α n)

/-- Giry measurability of `Y ↦ posteriorHistogramMeasure d p hb α Y`. -/
theorem measurable_posteriorHistogramMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ) (n : ℕ) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ posteriorHistogramMeasure d p hb α Y) :=
  Measure.measurable_of_measurable_coe _ fun _ hB ↦
    measurable_posteriorHistogramMeasure_apply d p hb α n hB

/-- Normalized posterior mean weight vector
$(\alpha^*_{\mathbf{j}, b} / \sum_{\mathbf{i}} \alpha^*_{\mathbf{i}, b})_{\mathbf{j} \in [b]^d}$
(`4ddim_bayes_hist.tex:45`). -/
def posteriorMeanWeights (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) : EuclideanSpace ℝ (GridIdx d b) :=
  WithLp.toLp 2 fun j : GridIdx d b ↦
    alphaStar d p hb α Y j / ∑ i : GridIdx d b, alphaStar d p hb α Y i

/-- Unapplied definition of `posteriorMeanWeights`. -/
theorem posteriorMeanWeights_def (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) :
    posteriorMeanWeights d p hb α Y =
      WithLp.toLp 2 fun j : GridIdx d b ↦
        alphaStar d p hb α Y j / ∑ i : GridIdx d b, alphaStar d p hb α Y i := by
  rfl

/-- Coordinate access for `posteriorMeanWeights`. -/
@[simp]
theorem posteriorMeanWeights_apply (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    {n : ℕ} (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    posteriorMeanWeights d p hb α Y j =
      alphaStar d p hb α Y j / ∑ i : GridIdx d b, alphaStar d p hb α Y i := by
  rfl

/-- Whenever $\alpha \ge 0$ and $n \ge 1$, `posteriorMeanWeights` lies in the probability simplex
(covering both proper and improper zero-prior cases, `4ddim_bayes_hist.tex:42-51`). -/
theorem isProbWeights_posteriorMeanWeights (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 ≤ α j) {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → UnitCube d p) :
    IsProbWeights (fun j ↦ posteriorMeanWeights d p hb α Y j) := by
  have hsum_pos : 0 < ∑ i : GridIdx d b, alphaStar d p hb α Y i :=
    sum_alphaStar_pos d p hb hα hn Y
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp only
    rw [posteriorMeanWeights_apply]
    exact div_nonneg (alphaStar_nonneg d p hb hα Y j) hsum_pos.le
  · simp_rw [posteriorMeanWeights_apply]
    rw [← Finset.sum_div, div_self hsum_pos.ne']

/-- Measurability of `Y ↦ posteriorMeanWeights d p hb α Y`. -/
theorem measurable_posteriorMeanWeights (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (n : ℕ) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ posteriorMeanWeights d p hb α Y) := by
  have hsum : Measurable (fun Y : Fin n → UnitCube d p ↦
      ∑ i : GridIdx d b, alphaStar d p hb α Y i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_alphaStar d p hb α n)
  have hfun : Measurable (fun Y : Fin n → UnitCube d p ↦
      fun j : GridIdx d b ↦
        alphaStar d p hb α Y j / ∑ i : GridIdx d b, alphaStar d p hb α Y i) :=
    Measurable.of_eval fun j ↦
      ((measurable_pi_apply j).comp (measurable_alphaStar d p hb α n)).div hsum
  exact (MeasurableEquiv.toLp 2 (GridIdx d b → ℝ)).measurable.comp hfun

/-- Second equality of Eq. (3.4) (`4ddim_bayes_hist.tex:45-47`): when $\alpha_{\mathbf{j}} > 0$
for all $\mathbf{j}$, the plug-in weights equal the posterior expectations under $z_n^*$. -/
theorem posteriorMeanWeights_eq_integral (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j) {n : ℕ} (Y : Fin n → UnitCube d p)
    (j : GridIdx d b) :
    posteriorMeanWeights d p hb α Y j =
      ∫ π, π j ∂(posteriorSimplexMeasure d p hb α Y) := by
  rw [posteriorMeanWeights_apply, posteriorSimplexMeasure_def,
    TauCeti.Probability.integral_eval_dirichletMeasure (alphaStar_pos d p hb hα Y) j]

/-- The posterior mean histogram estimator $\bar{P}_n$ (`4ddim_bayes_hist.tex:44-45`, Eq. (3.4)).
Defined for all $\alpha \ge 0$ (including the zero-prior improper case) and agreeing with the
exact Dirichlet posterior mean whenever $\alpha > 0$. -/
def posteriorMeanHistogram (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) {n : ℕ} (Y : Fin n → UnitCube d p) : ProbSpace d p :=
  psiMap d p b hb (posteriorMeanWeights d p hb α Y)

/-- Unapplied definition of `posteriorMeanHistogram`. -/
theorem posteriorMeanHistogram_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) {n : ℕ} (Y : Fin n → UnitCube d p) :
    posteriorMeanHistogram d p hb α Y =
      psiMap d p b hb (posteriorMeanWeights d p hb α Y) := by
  rfl

/-- Exact grid-cell probability of $\bar{P}_n$ whenever $\alpha \ge 0$ and $n \ge 1$. -/
theorem posteriorMeanHistogram_gridCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 ≤ α j) {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → UnitCube d p) (j : GridIdx d b) :
    ((posteriorMeanHistogram d p hb α Y : Measure (UnitCube d p)) (gridCell d p b j)).toReal =
      (α j + (binCount d p hb Y j : ℝ)) / ((n : ℝ) + ∑ i : GridIdx d b, α i) := by
  rw [posteriorMeanHistogram_def,
    psiMap_apply_gridCell d p b hb (isProbWeights_posteriorMeanWeights d p hb hα hn Y) j,
    posteriorMeanWeights_apply, alphaStar_apply, sum_alphaStar]

/-- Giry measurability of `Y ↦ posteriorMeanHistogram d p hb α Y`. -/
theorem measurable_posteriorMeanHistogram (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ) (n : ℕ) :
    Measurable (fun Y : Fin n → UnitCube d p ↦ posteriorMeanHistogram d p hb α Y) :=
  (measurable_psiMap d p b hb).comp (measurable_posteriorMeanWeights d p hb α n)

/-! #### Exact Dirichlet–Histogram Bayesian conjugacy (`4ddim_bayes_hist.tex:38-41`) -/

/-- Likelihood Markov kernel $\pi \mapsto \mathrm{Hist}(\cdot \mid \pi, b)^{\otimes n}$ of the
Bayesian histogram model (`4ddim_bayes_hist.tex:16`). -/
def histogramLikelihoodKernel (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    Kernel (EuclideanSpace ℝ (GridIdx d b)) (Fin n → UnitCube d p) :=
  (TauCeti.MeasureTheory.iidBlockKernel (α := UnitCube d p) n).comap
    (psiMap d p b hb) (measurable_psiMap d p b hb)

/-- Evaluation of `histogramLikelihoodKernel` as an $n$-fold product measure. -/
theorem histogramLikelihoodKernel_apply (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (n : ℕ) (π : EuclideanSpace ℝ (GridIdx d b)) :
    histogramLikelihoodKernel d p hb n π =
      Measure.pi (fun _ : Fin n ↦ (psiMap d p b hb π : Measure (UnitCube d p))) := by
  rw [histogramLikelihoodKernel, Kernel.comap_apply, TauCeti.MeasureTheory.iidBlockKernel_apply]
  rfl

/-- `histogramLikelihoodKernel` is a Markov kernel. -/
instance isMarkovKernel_histogramLikelihoodKernel (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    IsMarkovKernel (histogramLikelihoodKernel d p hb n) := by
  rw [histogramLikelihoodKernel]
  infer_instance

/-- Posterior Dirichlet kernel $Y \mapsto z_n^*(\cdot \mid Y) = \mathrm{Dir}(\cdot \mid
\boldsymbol{\alpha}^*(Y))$ (`4ddim_bayes_hist.tex:38-40`). -/
def posteriorSimplexKernel (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (α : GridIdx d b → ℝ)
    (n : ℕ) : Kernel (Fin n → UnitCube d p) (EuclideanSpace ℝ (GridIdx d b)) :=
  Kernel.mk (fun Y ↦ posteriorSimplexMeasure d p hb α Y)
    (measurable_posteriorSimplexMeasure d p hb α n)

/-- Pointwise evaluation of `posteriorSimplexKernel`. -/
@[simp]
theorem posteriorSimplexKernel_apply (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (α : GridIdx d b → ℝ) (n : ℕ) (Y : Fin n → UnitCube d p) :
    posteriorSimplexKernel d p hb α n Y = posteriorSimplexMeasure d p hb α Y := by
  rfl

/-- For strictly positive prior parameters, `posteriorSimplexKernel` is a Markov kernel. -/
theorem isMarkovKernel_posteriorSimplexKernel (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j) (n : ℕ) :
    IsMarkovKernel (posteriorSimplexKernel d p hb α n) :=
  ⟨fun Y ↦ isProbabilityMeasure_posteriorSimplexMeasure d p hb hα Y⟩

private lemma prod_histogramDensity_eq (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (w : GridIdx d b → ℝ) {n : ℕ} (y : Fin n → UnitCube d p) :
    ∏ t : Fin n, histogramDensity d p b w (y t) =
      ((b : ℝ) ^ d) ^ n * ∏ j : GridIdx d b, w j ^ binCount d p hb y j := by
  simp_rw [histogramDensity_apply_binIndex d p hb w, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin]
  congr 1
  have hfib := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (GridIdx d b)))
    (g := fun t ↦ binIndex d p b hb (y t)) (f := fun t ↦ w (binIndex d p b hb (y t)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [binCount_eq_filter_binIndex d p hb y j]
  have hconst :
      ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ binIndex d p b hb (y t) = j),
          w (binIndex d p b hb (y t)) =
        ∏ _t ∈ Finset.univ.filter (fun t : Fin n ↦ binIndex d p b hb (y t) = j), w j :=
    Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  rw [hconst, Finset.prod_const]

private lemma dirichletChartPDFReal_mul_prod_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ) (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    TauCeti.Probability.dirichletChartPDFReal a i₀ x *
        ∏ i : ι, (TauCeti.Probability.dirichletChart i₀ x i) ^ k i =
      ((Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) /
          (Real.Gamma (∑ i, (a i + (k i : ℝ))) / ∏ i, Real.Gamma (a i + (k i : ℝ)))) *
        TauCeti.Probability.dirichletChartPDFReal (fun i ↦ a i + (k i : ℝ)) i₀ x := by
  have ha' : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ by
    have hnn : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
    linarith [ha i]
  have hsum_pos : 0 < ∑ i, (a i + (k i : ℝ)) :=
    Finset.sum_pos (fun i _ ↦ ha' i) ⟨i₀, Finset.mem_univ i₀⟩
  have hGsum_ne : Real.Gamma (∑ i, (a i + (k i : ℝ))) ≠ 0 :=
    (Real.Gamma_pos_of_pos hsum_pos).ne'
  have hGprod_ne : (∏ i, Real.Gamma (a i + (k i : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha' i)).ne'
  have hconst_ne :
      Real.Gamma (∑ i, (a i + (k i : ℝ))) / ∏ i, Real.Gamma (a i + (k i : ℝ)) ≠ 0 :=
    div_ne_zero hGsum_ne hGprod_ne
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a hx,
      TauCeti.Probability.dirichletChartPDFReal_of_mem (fun i ↦ a i + (k i : ℝ)) hx]
    have hx_mem := TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx
    have h1_pos : 0 < 1 - ∑ j : {i // i ≠ i₀}, x j := sub_pos.mpr hx_mem.2
    have hsplit :
        ∏ i : ι, (TauCeti.Probability.dirichletChart i₀ x i) ^ k i =
          (1 - ∑ j : {i // i ≠ i₀}, x j) ^ k i₀ *
            ∏ j : {i // i ≠ i₀}, (x j) ^ k j.1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        TauCeti.Probability.dirichletChart_apply_self]
      congr 1
      refine Finset.prod_bij (fun (i : ι) (hi : i ∈ Finset.univ.erase i₀) ↦
          (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i // i ≠ i₀}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi ↦ ?_)
      simp [TauCeti.Probability.dirichletChart_apply_of_ne i₀ x (Finset.mem_erase.mp hi).1]
    rw [hsplit]
    have hpow_prod :
        (∏ j : {i // i ≠ i₀}, x j ^ (a j.1 - 1)) * (∏ j : {i // i ≠ i₀}, x j ^ k j.1) =
          ∏ j : {i // i ≠ i₀}, x j ^ (a j.1 + (k j.1 : ℝ) - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast (x j), ← Real.rpow_add (hx_mem.1 j)]
      congr 1
      ring
    have hpow_i0 :
        (1 - ∑ j : {i // i ≠ i₀}, x j) ^ (a i₀ - 1) *
            (1 - ∑ j : {i // i ≠ i₀}, x j) ^ k i₀ =
          (1 - ∑ j : {i // i ≠ i₀}, x j) ^ (a i₀ + (k i₀ : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h1_pos]
      congr 1
      ring
    calc
      (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) *
            (∏ j : {i // i ≠ i₀}, x j ^ (a j.1 - 1)) *
            (1 - ∑ j : {i // i ≠ i₀}, x j) ^ (a i₀ - 1) *
            ((1 - ∑ j : {i // i ≠ i₀}, x j) ^ k i₀ *
              ∏ j : {i // i ≠ i₀}, x j ^ k j.1)
        = (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) *
            ((∏ j : {i // i ≠ i₀}, x j ^ (a j.1 - 1)) *
              (∏ j : {i // i ≠ i₀}, x j ^ k j.1)) *
            ((1 - ∑ j : {i // i ≠ i₀}, x j) ^ (a i₀ - 1) *
              (1 - ∑ j : {i // i ≠ i₀}, x j) ^ k i₀) := by ring
      _ = (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) *
            (∏ j : {i // i ≠ i₀}, x j ^ (a j.1 + (k j.1 : ℝ) - 1)) *
            (1 - ∑ j : {i // i ≠ i₀}, x j) ^ (a i₀ + (k i₀ : ℝ) - 1) := by
          rw [hpow_prod, hpow_i0]
      _ = ((Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) /
              (Real.Gamma (∑ i, (a i + (k i : ℝ))) / ∏ i, Real.Gamma (a i + (k i : ℝ)))) *
            ((Real.Gamma (∑ i, (a i + (k i : ℝ))) / ∏ i, Real.Gamma (a i + (k i : ℝ))) *
              (∏ j : {i // i ≠ i₀}, x j ^ (a j.1 + (k j.1 : ℝ) - 1)) *
              (1 - ∑ j : {i // i ≠ i₀}, x j) ^ (a i₀ + (k i₀ : ℝ) - 1)) := by
          field_simp [hconst_ne]
  · rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx,
      TauCeti.Probability.dirichletChartPDFReal_of_notMem (fun i ↦ a i + (k i : ℝ)) hx,
      zero_mul, mul_zero]

private lemma dirichlet_bayes_update_lintegral {ι : Type*} [Fintype ι]
    [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    TauCeti.Probability.dirichletMeasure (fun i ↦ a i + (k i : ℝ)) A *
        (∫⁻ π, ENNReal.ofReal (∏ i : ι, π i ^ k i) ∂TauCeti.Probability.dirichletMeasure a) =
      ∫⁻ π, A.indicator 1 π * ENNReal.ofReal (∏ i : ι, π i ^ k i)
        ∂TauCeti.Probability.dirichletMeasure a := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ha' : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ by
    have hnn : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
    linarith [ha i]
  have hprod_meas : Measurable (fun π : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (∏ i : ι, π i ^ k i)) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod Finset.univ fun i _ ↦
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable).pow_const (k i))
  let c : ℝ :=
    (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) /
      (Real.Gamma (∑ i, (a i + (k i : ℝ))) / ∏ i, Real.Gamma (a i + (k i : ℝ)))
  have hc_pos : 0 < c := by
    have h1 : 0 < Real.Gamma (∑ i, a i) :=
      Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) ⟨i₀, Finset.mem_univ i₀⟩)
    have h2 : 0 < ∏ i, Real.Gamma (a i) :=
      Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i)
    have h3 : 0 < Real.Gamma (∑ i, (a i + (k i : ℝ))) :=
      Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha' i) ⟨i₀, Finset.mem_univ i₀⟩)
    have h4 : 0 < ∏ i, Real.Gamma (a i + (k i : ℝ)) :=
      Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha' i)
    exact div_pos (div_pos h1 h2) (div_pos h3 h4)
  have hpdf_eq : ∀ x : {i // i ≠ i₀} → ℝ,
      ENNReal.ofReal (∏ i : ι, (TauCeti.Probability.dirichletChart i₀ x i) ^ k i) *
          TauCeti.Probability.dirichletChartPDF a i₀ x =
        ENNReal.ofReal c *
          TauCeti.Probability.dirichletChartPDF (fun i ↦ a i + (k i : ℝ)) i₀ x := by
    intro x
    rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
      TauCeti.Probability.dirichletChartPDF_eq_ofReal,
      mul_comm, ← ENNReal.ofReal_mul (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x),
      ← ENNReal.ofReal_mul hc_pos.le]
    exact congrArg ENNReal.ofReal (dirichletChartPDFReal_mul_prod_pow ha k i₀ x)
  have hkey : ∀ {B : Set (EuclideanSpace ℝ ι)}, MeasurableSet B →
      ∫⁻ π, B.indicator 1 π * ENNReal.ofReal (∏ i : ι, π i ^ k i)
          ∂TauCeti.Probability.dirichletMeasure a =
        ENNReal.ofReal c *
          TauCeti.Probability.dirichletMeasure (fun i ↦ a i + (k i : ℝ)) B := by
    intro B hB
    rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
      TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha' i₀,
      lintegral_map
        (f := fun π : EuclideanSpace ℝ ι ↦ B.indicator 1 π * ENNReal.ofReal (∏ i : ι, π i ^ k i))
        ((measurable_const.indicator hB).mul hprod_meas)
        TauCeti.Probability.measurable_dirichletChart,
      Measure.map_apply TauCeti.Probability.measurable_dirichletChart hB,
      withDensity_apply _ (hB.preimage TauCeti.Probability.measurable_dirichletChart),
      lintegral_withDensity_eq_lintegral_mul _
        (TauCeti.Probability.measurable_dirichletChartPDF a i₀)
        (g := fun x ↦ B.indicator 1 (TauCeti.Probability.dirichletChart i₀ x) *
          ENNReal.ofReal (∏ i : ι, (TauCeti.Probability.dirichletChart i₀ x i) ^ k i))
        (((measurable_const.indicator hB).mul hprod_meas).comp
          TauCeti.Probability.measurable_dirichletChart)]
    rw [← lintegral_indicator (hB.preimage TauCeti.Probability.measurable_dirichletChart),
      ← lintegral_const_mul _ ((TauCeti.Probability.measurable_dirichletChartPDF _ i₀).indicator
        (hB.preimage TauCeti.Probability.measurable_dirichletChart))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : TauCeti.Probability.dirichletChart i₀ x ∈ B
    · have hx' : x ∈ TauCeti.Probability.dirichletChart i₀ ⁻¹' B := hx
      simp only [Pi.mul_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx', Pi.one_apply,
        one_mul]
      rw [mul_comm, hpdf_eq x]
    · have hx' : x ∉ TauCeti.Probability.dirichletChart i₀ ⁻¹' B := hx
      simp only [Pi.mul_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', zero_mul,
        mul_zero]
  have huniv := hkey MeasurableSet.univ
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun i ↦ a i + (k i : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha'
  simp only [Set.indicator_univ, Pi.one_apply, one_mul, measure_univ, mul_one] at huniv
  rw [hkey hA, huniv, mul_comm]

private def histogramLikelihoodDensity (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (n : ℕ) (π : EuclideanSpace ℝ (GridIdx d b)) (y : Fin n → UnitCube d p) : ℝ≥0∞ :=
  ENNReal.ofReal (((b : ℝ) ^ d) ^ n * ∏ j : GridIdx d b, π j ^ binCount d p hb y j)

private theorem measurable_histogramLikelihoodDensity (d : ℕ) (p : ℝ≥0∞) {b : ℕ}
    (hb : 1 ≤ b) (n : ℕ) :
    Measurable (Function.uncurry (histogramLikelihoodDensity d p hb n)) := by
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have hcoord : Measurable (fun z : EuclideanSpace ℝ (GridIdx d b) × (Fin n → UnitCube d p) ↦
      z.1 j) := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp measurable_fst
  have hcnt : Measurable (fun z : EuclideanSpace ℝ (GridIdx d b) × (Fin n → UnitCube d p) ↦
      binCount d p hb z.2 j) := (measurable_binCount_apply d p hb n j).comp measurable_snd
  exact Measurable.pow hcoord hcnt

private theorem histogramLikelihoodKernel_ae_withDensity (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ}
    (hb : 1 ≤ b) {α : GridIdx d b → ℝ} (n : ℕ) :
    ∀ᵐ π ∂TauCeti.Probability.dirichletMeasure α,
      histogramLikelihoodKernel d p hb n π =
        (Measure.pi fun _ : Fin n ↦ (unitCubeVolume d p : Measure (UnitCube d p))).withDensity
          (histogramLikelihoodDensity d p hb n π) := by
  let _ : Nonempty (GridIdx d b) := ⟨fun _ ↦ ⟨0, hb⟩⟩
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := α),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := α)] with π hpos hsum
  have hw : IsProbWeights (fun j ↦ π j) := ⟨fun j ↦ (hpos j).le, hsum⟩
  have hpsi : (psiMap d p b hb π : Measure (UnitCube d p)) =
      (unitCubeVolume d p : Measure (UnitCube d p)).withDensity
        (ENNReal.ofReal ∘ histogramDensity d p b (fun j ↦ π j)) :=
    psiMap_toMeasure_of_isProbWeights d p b hb hw
  have _ : ∀ _t : Fin n, IsProbabilityMeasure
      ((unitCubeVolume d p : Measure (UnitCube d p)).withDensity
        (ENNReal.ofReal ∘ histogramDensity d p b (fun j ↦ π j))) := fun _ ↦
    isProbabilityMeasure_histogramMeasure d p b hb hw
  rw [histogramLikelihoodKernel_apply]
  simp_rw [hpsi]
  rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (unitCubeVolume d p : Measure (UnitCube d p)))
    (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_histogramDensity d p b (fun j ↦ π j)))]
  congr 1
  ext y
  simp only [Function.comp_apply, histogramLikelihoodDensity]
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun t _ ↦ histogramDensity_nonneg d p b hw.1 (y t)),
    prod_histogramDensity_eq d p hb (fun j ↦ π j) y]

private theorem compProd_swap_apply_of_ae_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (lam : Measure β) [IsProbabilityMeasure lam]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (L : α → β → ℝ≥0∞) (hL_meas : Measurable (Function.uncurry L))
    (hκ : ∀ᵐ x ∂μ, κ x = lam.withDensity (L x))
    {C : Set β} {A : Set α} (hC : MeasurableSet C) (hA : MeasurableSet A) :
    ((μ ⊗ₘ κ).map Prod.swap) (C ×ˢ A) =
      ∫⁻ y, C.indicator 1 y * (∫⁻ x, A.indicator 1 x * L x y ∂μ) ∂lam := by
  classical
  have hL_y : ∀ x, Measurable (L x) := fun x ↦
    hL_meas.comp (measurable_const.prodMk measurable_id)
  have hL_x : ∀ y, Measurable (fun x ↦ L x y) := fun y ↦
    hL_meas.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply measurable_swap (hC.prod hA), Set.preimage_swap_prod,
    Measure.compProd_apply (hA.prod hC)]
  have hsect : ∀ x, Prod.mk x ⁻¹' (A ×ˢ C) = if x ∈ A then C else ∅ := by
    intro x; ext y; by_cases hx : x ∈ A <;> simp [hx]
  have h1 :
      ∫⁻ x, κ x (Prod.mk x ⁻¹' (A ×ˢ C)) ∂μ =
        ∫⁻ x, A.indicator 1 x * (∫⁻ y, C.indicator 1 y * L x y ∂lam) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hκ] with x hx
    rw [hsect x, hx]
    by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, one_mul]
      rw [withDensity_apply _ hC, ← lintegral_indicator hC]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ C <;> simp [hy]
    · simp [hxA]
  rw [h1]
  have h2 :
      ∫⁻ x, A.indicator 1 x * (∫⁻ y, C.indicator 1 y * L x y ∂lam) ∂μ =
        ∫⁻ x, ∫⁻ y, A.indicator 1 x * (C.indicator 1 y * L x y) ∂lam ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    have hfx : Measurable (fun y ↦ C.indicator 1 y * L x y) :=
      (measurable_const.indicator hC).mul (hL_y x)
    rw [← lintegral_const_mul (A.indicator 1 x) hfx]
  rw [h2, lintegral_lintegral_swap]
  · refine lintegral_congr fun y ↦ ?_
    have hfy : Measurable (fun x ↦ A.indicator 1 x * L x y) :=
      (measurable_const.indicator hA).mul (hL_x y)
    rw [← lintegral_const_mul (C.indicator 1 y) hfy]
    refine lintegral_congr fun x ↦ ?_
    ring
  · exact (((measurable_const.indicator hA).comp measurable_fst).mul
      (((measurable_const.indicator hC).comp measurable_snd).mul hL_meas)).aemeasurable

private theorem compProd_bind_apply_of_ae_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (lam : Measure β) [IsProbabilityMeasure lam]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (η : Kernel β α) [IsMarkovKernel η]
    (L : α → β → ℝ≥0∞) (hL_meas : Measurable (Function.uncurry L))
    (hκ : ∀ᵐ x ∂μ, κ x = lam.withDensity (L x))
    {C : Set β} {A : Set α} (hC : MeasurableSet C) (hA : MeasurableSet A) :
    ((κ ∘ₘ μ) ⊗ₘ η) (C ×ˢ A) =
      ∫⁻ y, C.indicator 1 y * (η y A * ∫⁻ x, L x y ∂μ) ∂lam := by
  classical
  have hL_y : ∀ x, Measurable (L x) := fun x ↦
    hL_meas.comp (measurable_const.prodMk measurable_id)
  have hL_x : ∀ y, Measurable (fun x ↦ L x y) := fun y ↦
    hL_meas.comp (measurable_id.prodMk measurable_const)
  rw [Measure.compProd_apply (hC.prod hA)]
  have hsect : ∀ y, Prod.mk y ⁻¹' (C ×ˢ A) = if y ∈ C then A else ∅ := by
    intro y; ext x; by_cases hy : y ∈ C <;> simp [hy]
  have hrew :
      (fun y ↦ η y (Prod.mk y ⁻¹' (C ×ˢ A))) = fun y ↦ C.indicator 1 y * η y A := by
    ext y; rw [hsect y]; by_cases hy : y ∈ C <;> simp [hy]
  have hf_meas : Measurable (fun y ↦ C.indicator 1 y * η y A) :=
    (measurable_const.indicator hC).mul (Kernel.measurable_coe η hA)
  rw [hrew]
  change ∫⁻ y, C.indicator 1 y * η y A ∂(μ.bind κ) = _
  rw [Measure.lintegral_bind κ.measurable.aemeasurable hf_meas.aemeasurable]
  have h1 :
      ∫⁻ x, ∫⁻ y, C.indicator 1 y * η y A ∂κ x ∂μ =
        ∫⁻ x, ∫⁻ y, C.indicator 1 y * η y A * L x y ∂lam ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hκ] with x hx
    rw [hx, lintegral_withDensity_eq_lintegral_mul _ (hL_y x) hf_meas]
    refine lintegral_congr fun y ↦ mul_comm _ _
  rw [h1, lintegral_lintegral_swap]
  · refine lintegral_congr fun y ↦ ?_
    rw [lintegral_const_mul (C.indicator 1 y * η y A) (hL_x y), mul_assoc]
  · exact ((hf_meas.comp measurable_snd).mul hL_meas).aemeasurable

/-- Exact joint disintegration identity for the Dirichlet–Histogram model
(`4ddim_bayes_hist.tex:38-41`). -/
theorem compProd_posteriorSimplexKernel_eq (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j) (n : ℕ) :
    (histogramLikelihoodKernel d p hb n ∘ₘ TauCeti.Probability.dirichletMeasure α) ⊗ₘ
        posteriorSimplexKernel d p hb α n =
      (TauCeti.Probability.dirichletMeasure α ⊗ₘ histogramLikelihoodKernel d p hb n).map
        Prod.swap := by
  let _ : Nonempty (GridIdx d b) := ⟨fun _ ↦ ⟨0, hb⟩⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  have _ : IsMarkovKernel (posteriorSimplexKernel d p hb α n) :=
    isMarkovKernel_posteriorSimplexKernel d p hb hα n
  refine Measure.ext_prod fun {C A} hC hA ↦ ?_
  rw [compProd_bind_apply_of_ae_withDensity
      (TauCeti.Probability.dirichletMeasure α)
      (Measure.pi fun _ : Fin n ↦ (unitCubeVolume d p : Measure (UnitCube d p)))
      (histogramLikelihoodKernel d p hb n)
      (posteriorSimplexKernel d p hb α n)
      (histogramLikelihoodDensity d p hb n)
      (measurable_histogramLikelihoodDensity d p hb n)
      (histogramLikelihoodKernel_ae_withDensity d p hb (α := α) n) hC hA,
    compProd_swap_apply_of_ae_withDensity
      (TauCeti.Probability.dirichletMeasure α)
      (Measure.pi fun _ : Fin n ↦ (unitCubeVolume d p : Measure (UnitCube d p)))
      (histogramLikelihoodKernel d p hb n)
      (histogramLikelihoodDensity d p hb n)
      (measurable_histogramLikelihoodDensity d p hb n)
      (histogramLikelihoodKernel_ae_withDensity d p hb (α := α) n) hC hA]
  refine lintegral_congr fun y ↦ ?_
  congr 1
  have hbd_nn : 0 ≤ ((b : ℝ) ^ d) ^ n := by positivity
  have hfactor : ∀ π, histogramLikelihoodDensity d p hb n π y =
      ENNReal.ofReal (((b : ℝ) ^ d) ^ n) *
        ENNReal.ofReal (∏ j : GridIdx d b, π j ^ binCount d p hb y j) :=
    fun π ↦ ENNReal.ofReal_mul hbd_nn
  have hprod_meas : Measurable (fun π : EuclideanSpace ℝ (GridIdx d b) ↦
      ENNReal.ofReal (∏ j : GridIdx d b, π j ^ binCount d p hb y j)) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod Finset.univ fun j _ ↦
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable).pow_const (binCount d p hb y j))
  have hAprod_meas : Measurable (fun π : EuclideanSpace ℝ (GridIdx d b) ↦
      A.indicator 1 π * ENNReal.ofReal (∏ j : GridIdx d b, π j ^ binCount d p hb y j)) :=
    (measurable_const.indicator hA).mul hprod_meas
  simp_rw [hfactor]
  rw [lintegral_const_mul _ hprod_meas]
  have hrhs_pull :
      ∫⁻ π, A.indicator 1 π * (ENNReal.ofReal (((b : ℝ) ^ d) ^ n) *
          ENNReal.ofReal (∏ j : GridIdx d b, π j ^ binCount d p hb y j))
          ∂TauCeti.Probability.dirichletMeasure α =
        ENNReal.ofReal (((b : ℝ) ^ d) ^ n) *
          ∫⁻ π, A.indicator 1 π *
            ENNReal.ofReal (∏ j : GridIdx d b, π j ^ binCount d p hb y j)
            ∂TauCeti.Probability.dirichletMeasure α := by
    rw [← lintegral_const_mul (ENNReal.ofReal (((b : ℝ) ^ d) ^ n)) hAprod_meas]
    refine lintegral_congr fun π ↦ ?_
    ring
  rw [hrhs_pull, ← mul_assoc, mul_comm (posteriorSimplexKernel d p hb α n y A), mul_assoc]
  congr 1
  exact dirichlet_bayes_update_lintegral hα (binCount d p hb y) hA

/-- Exact Dirichlet–Histogram conjugacy (`4ddim_bayes_hist.tex:38-41`): under prior
$\pi \sim \mathrm{Dir}(\alpha)$ and conditional i.i.d. observations
$Y_1, \dots, Y_n \mid \pi \sim \mathrm{Hist}(\cdot \mid \pi, b)$, the posterior kernel is
$z_n^*(\cdot \mid Y) = \mathrm{Dir}(\cdot \mid \boldsymbol{\alpha}^*(Y))$ almost surely under
the marginal data distribution. -/
theorem dirichlet_histogram_conjugacy (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j) (n : ℕ) :
    let _ : Nonempty (GridIdx d b) := ⟨fun _ ↦ ⟨0, hb⟩⟩
    let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
    posteriorSimplexKernel d p hb α n =ᵐ[
        histogramLikelihoodKernel d p hb n ∘ₘ TauCeti.Probability.dirichletMeasure α]
      ProbabilityTheory.posterior
        (histogramLikelihoodKernel d p hb n)
        (TauCeti.Probability.dirichletMeasure α) := by
  let _ : Nonempty (GridIdx d b) := ⟨fun _ ↦ ⟨0, hb⟩⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  have _ : IsMarkovKernel (posteriorSimplexKernel d p hb α n) :=
    isMarkovKernel_posteriorSimplexKernel d p hb hα n
  exact ae_eq_posterior_of_compProd_eq (compProd_posteriorSimplexKernel_eq d p hb hα n)

/-! #### I.i.d. bin-count multinomial law (`appendix.tex:118`) -/

/-- Probability simplex vector $(P_0(A_{\mathbf{j}, b}))_{\mathbf{j} \in [b]^d}$ of grid-cell
masses of $P_0 \in \mathcal{P}_d$. -/
def cellProbSimplex (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (P₀ : ProbSpace d p) :
    Convexity.StdSimplex ℝ≥0 (GridIdx d b) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    ((P₀ : Measure (UnitCube d p)) (gridCell d p b j)).toNNReal
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hval : ∀ j : GridIdx d b,
        (Finsupp.equivFunOnFinite.symm fun i ↦
          ((P₀ : Measure (UnitCube d p)) (gridCell d p b i)).toNNReal) j =
        ((P₀ : Measure (UnitCube d p)) (gridCell d p b j)).toNNReal := fun _ ↦ rfl
    simp_rw [hval]
    rw [← ENNReal.toNNReal_sum (fun j _ ↦ measure_ne_top _ _),
      ← measure_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_gridCell d p b hij)
        (fun j _ ↦ measurableSet_gridCell d p b j)]
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [iUnion_gridCell d p hb, measure_univ, ENNReal.toNNReal_one]

/-- Unapplied definition of `cellProbSimplex` weights. -/
theorem cellProbSimplex_def (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (P₀ : ProbSpace d p) :
    (cellProbSimplex d p hb P₀).weights =
      Finsupp.equivFunOnFinite.symm fun j ↦
        ((P₀ : Measure (UnitCube d p)) (gridCell d p b j)).toNNReal := by
  rfl

/-- Coordinate value of `cellProbSimplex`. -/
@[simp]
theorem cellProbSimplex_weights (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (P₀ : ProbSpace d p) (j : GridIdx d b) :
    (cellProbSimplex d p hb P₀).weights j =
      ((P₀ : Measure (UnitCube d p)) (gridCell d p b j)).toNNReal := by
  rfl

/-- Real-valued coordinate of `cellProbSimplex`. -/
theorem cellProbSimplex_weights_coe (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (P₀ : ProbSpace d p) (j : GridIdx d b) :
    ((cellProbSimplex d p hb P₀).weights j : ℝ) =
      ((P₀ : Measure (UnitCube d p)) (gridCell d p b j)).toReal := by
  rw [cellProbSimplex_weights]
  rfl

/-- Pushing a single observation $Y \sim P_0$ through `binIndex` yields the categorical law on
`cellProbSimplex d p hb P₀`. -/
theorem hasLaw_binIndex_categorical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (P₀ : ProbSpace d p)
    {X : Ω → UnitCube d p} (hX : HasLaw X (P₀ : Measure (UnitCube d p)) μ) :
    HasLaw (fun ω ↦ binIndex d p b hb (X ω))
      (TauCeti.Probability.categoricalMeasure (cellProbSimplex d p hb P₀)) μ := by
  refine ⟨(measurable_binIndex d p hb).comp_aemeasurable hX.aemeasurable, ?_⟩
  change Measure.map (binIndex d p b hb ∘ X) μ = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (measurable_binIndex d p hb).aemeasurable hX.aemeasurable, hX.map_eq]
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply (measurable_binIndex d p hb) (measurableSet_singleton j),
    TauCeti.Probability.categoricalMeasure_singleton, cellProbSimplex_weights]
  have hpre : binIndex d p b hb ⁻¹' {j} = gridCell d p b j := by
    ext x; simp [mem_gridCell_iff_binIndex_eq d p hb]
  rw [hpre, ENNReal.coe_toNNReal (measure_ne_top _ _)]

/-- I.i.d. bin-count multinomial law (`appendix.tex:118`): if $Y_1, \dots, Y_n \stackrel{iid}{\sim}
P_0 \in \mathcal{P}_d$, then the grid-cell count vector follows
$\mathrm{Mult}(n, (P_0(A_{\mathbf{j}, b}))_{\mathbf{j} \in [b]^d})$. -/
theorem hasLaw_binCount_multinomial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (P₀ : ProbSpace d p)
    {n : ℕ} {Y : Fin n → Ω → UnitCube d p}
    (hind : iIndepFun Y μ)
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) :
    HasLaw (fun ω ↦ binCount d p hb (fun t ↦ Y t ω))
      (TauCeti.Probability.multinomialMeasure n (cellProbSimplex d p hb P₀)) μ := by
  have hind' : iIndepFun (fun t ω ↦ binIndex d p b hb (Y t ω)) μ :=
    hind.comp (fun _ ↦ binIndex d p b hb) (fun _ ↦ measurable_binIndex d p hb)
  have hcat : ∀ t : Fin n, HasLaw (fun ω ↦ binIndex d p b hb (Y t ω))
      (TauCeti.Probability.categoricalMeasure (cellProbSimplex d p hb P₀)) μ :=
    fun t ↦ hasLaw_binIndex_categorical d p hb P₀ (hY t)
  have hmult := hind'.hasLaw_card_filter_multinomialMeasure hcat Finset.univ
  have heq :
      (fun ω j ↦ (Finset.univ.filter fun t : Fin n ↦ binIndex d p b hb (Y t ω) = j).card) =
        fun ω ↦ binCount d p hb (fun t ↦ Y t ω) := by
    ext ω j
    exact (binCount_eq_filter_binIndex d p hb (fun t ↦ Y t ω) j).symm
  simpa [heq, Finset.card_fin] using hmult

end Papers.arxiv_2307_10099
