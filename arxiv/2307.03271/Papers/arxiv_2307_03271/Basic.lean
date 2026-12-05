module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discrete Hausdorff Operators on $L^p(\mathbb{R}^d)$

This module formalizes Definition 1, Lemma 1(i), truncations, tail-norm convergence, normality on
$L^2(\mathbb{R}^d)$, and the parity involution from A. R. Mirotin,
*On the spectra of multidimensional normal discrete Hausdorff operators* (`arXiv:2307.03271`).
-/

public section

open Filter MeasureTheory
open scoped ENNReal InnerProduct InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2307_03271

section PointwiseAndNorm

/-- Pointwise series defining the discrete Hausdorff operator $\mathcal{H}_{c, A} f(x) =
\sum_{k = -\infty}^\infty c(k) f(A(k) x)$ (Definition 1). -/
@[expose]
noncomputable def discreteHausdorffPointwise {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : ℤ, c k * f (Matrix.toEuclideanLin (A k) x)

/-- Predicate stating that the defining series of $\mathcal{H}_{c, A} f(x)$ converges absolutely
at `x` (Definition 1). -/
@[expose]
def DiscreteHausdorffAbsConvergentAt {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  Summable fun k : ℤ ↦ ‖c k * f (Matrix.toEuclideanLin (A k) x)‖

/-- Unfolding of `discreteHausdorffPointwise`. -/
theorem discreteHausdorffPointwise_def {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteHausdorffPointwise c A f x = ∑' k : ℤ, c k * f (Matrix.toEuclideanLin (A k) x) :=
  rfl

/-- Unfolding of `DiscreteHausdorffAbsConvergentAt`. -/
theorem discreteHausdorffAbsConvergentAt_def {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DiscreteHausdorffAbsConvergentAt c A f x =
      Summable fun k : ℤ ↦ ‖c k * f (Matrix.toEuclideanLin (A k) x)‖ :=
  rfl

/-- Equivalence characterization of `DiscreteHausdorffAbsConvergentAt`. -/
@[simp]
theorem discreteHausdorffAbsConvergentAt_iff {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DiscreteHausdorffAbsConvergentAt c A f x ↔
      Summable fun k : ℤ ↦ ‖c k * f (Matrix.toEuclideanLin (A k) x)‖ :=
  Iff.rfl

/-- Extended-nonnegative $L^p$ Hausdorff norm quantity
$N_p(c, A) = \sum_{k=-\infty}^\infty |c(k)| \, |\det A(k)|^{-1/p}$ (Lemma 1). For `p = ⊤`,
`(1 / p).toReal = 0`, so the determinant factor equals `1`. -/
@[expose]
noncomputable def hausdorffNormENNReal {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal (‖c k‖ * |(A k).det| ^ (-(1 / p).toReal))

/-- Real-valued $L^p$ Hausdorff norm quantity $N_p(c, A) = \sum_{k=-\infty}^\infty
|c(k)| \, |\det A(k)|^{-1/p}$ (Lemma 1). -/
@[expose]
noncomputable def hausdorffNorm {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑' k : ℤ, ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal)

/-- Finiteness condition $N_p(c, A) < \infty$ of Lemma 1. -/
@[expose]
def HasFiniteHausdorffNorm {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Summable fun k : ℤ ↦ ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal)

/-- Unfolding of `hausdorffNormENNReal`. -/
theorem hausdorffNormENNReal_def {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    hausdorffNormENNReal p c A =
      ∑' k : ℤ, ENNReal.ofReal (‖c k‖ * |(A k).det| ^ (-(1 / p).toReal)) :=
  rfl

/-- Unfolding of `hausdorffNorm`. -/
theorem hausdorffNorm_def {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    hausdorffNorm p c A = ∑' k : ℤ, ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal) :=
  rfl

/-- Unfolding of `HasFiniteHausdorffNorm`. -/
theorem hasFiniteHausdorffNorm_def {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    HasFiniteHausdorffNorm p c A =
      Summable fun k : ℤ ↦ ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal) :=
  rfl

/-- Equivalence characterization of `HasFiniteHausdorffNorm`. -/
@[simp]
theorem hasFiniteHausdorffNorm_iff {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    HasFiniteHausdorffNorm p c A ↔
      Summable fun k : ℤ ↦ ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal) :=
  Iff.rfl

private lemma hausdorffTerm_nonneg {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (k : ℤ) :
    0 ≤ ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal) :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- `HasFiniteHausdorffNorm` holds if and only if `hausdorffNormENNReal p c A < ⊤`. -/
theorem hasFiniteHausdorffNorm_iff_hausdorffNormENNReal_lt_top {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    HasFiniteHausdorffNorm p c A ↔ hausdorffNormENNReal p c A < ⊤ := by
  rw [hasFiniteHausdorffNorm_def, hausdorffNormENNReal_def, lt_top_iff_ne_top]
  let w : ℤ → ℝ := fun k ↦ ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal)
  have hw_eq : (fun k : ℤ ↦ ENNReal.ofReal (w k)) =
      fun k : ℤ ↦ ((Real.toNNReal (w k) : ℝ≥0) : ℝ≥0∞) :=
    funext fun k ↦ rfl
  change Summable w ↔ (∑' k : ℤ, ENNReal.ofReal (w k)) ≠ ⊤
  rw [hw_eq, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  have hcoe : (fun k : ℤ ↦ ((Real.toNNReal (w k) : ℝ≥0) : ℝ)) = w := by
    ext k
    exact Real.coe_toNNReal (w k) (hausdorffTerm_nonneg p c A k)
  rw [hcoe]

/-- `hausdorffNormENNReal` agrees with `ENNReal.ofReal (hausdorffNorm p c A)` when finite. -/
theorem hausdorffNormENNReal_eq_ofReal {d : ℕ} {p : ℝ≥0∞} {c : ℤ → ℂ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hc : HasFiniteHausdorffNorm p c A) :
    hausdorffNormENNReal p c A = ENNReal.ofReal (hausdorffNorm p c A) := by
  rw [hausdorffNormENNReal_def, hausdorffNorm_def]
  exact (ENNReal.ofReal_tsum_of_nonneg (hausdorffTerm_nonneg p c A) hc).symm

/-- Nonnegativity of `hausdorffNorm`. -/
theorem hausdorffNorm_nonneg {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ hausdorffNorm p c A :=
  tsum_nonneg (hausdorffTerm_nonneg p c A)

/-- Formula for `hausdorffNorm 2 c A` in terms of `Real.sqrt |(A k).det|`. -/
theorem hausdorffNorm_two {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    hausdorffNorm 2 c A = ∑' k : ℤ, ‖c k‖ * (Real.sqrt |(A k).det|)⁻¹ := by
  rw [hausdorffNorm_def]
  refine tsum_congr fun k ↦ ?_
  have hpow : (-(1 / (2 : ℝ≥0∞)).toReal) = -(1 / 2 : ℝ) := by
    simp [ENNReal.toReal_inv]
  rw [hpow, Real.rpow_neg (abs_nonneg _), Real.sqrt_eq_rpow]

/-- Formula for `hausdorffNorm ⊤ c A`. -/
theorem hausdorffNorm_top {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    hausdorffNorm ⊤ c A = ∑' k : ℤ, ‖c k‖ := by
  simp [hausdorffNorm_def]

/-- `N_p` is invariant under negating all perturbation matrices `A(k)`. -/
theorem hausdorffNorm_neg_matrices {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    hausdorffNorm p c (fun k ↦ -A k) = hausdorffNorm p c A := by
  simp only [hausdorffNorm_def, Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]

/-- Finiteness of `N_p` is invariant under negating all perturbation matrices `A(k)`. -/
theorem hasFiniteHausdorffNorm_neg_matrices_iff {d : ℕ} (p : ℝ≥0∞) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    HasFiniteHausdorffNorm p c (fun k ↦ -A k) ↔ HasFiniteHausdorffNorm p c A := by
  simp only [hasFiniteHausdorffNorm_def, Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

/-- Truncated coefficient sequence keeping indices with `|k| ≤ n`. -/
@[expose]
def truncCoeff (n : ℕ) (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  if |k| ≤ (n : ℤ) then c k else 0

/-- Tail coefficient sequence keeping indices with `n < |k|`. -/
@[expose]
def tailCoeff (n : ℕ) (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  if (n : ℤ) < |k| then c k else 0

/-- Decomposition of coefficients into truncation plus tail. -/
theorem truncCoeff_add_tailCoeff (n : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    truncCoeff n c k + tailCoeff n c k = c k := by
  by_cases hk : |k| ≤ (n : ℤ)
  · simp [truncCoeff, tailCoeff, hk, not_lt.mpr hk]
  · simp [truncCoeff, tailCoeff, hk, lt_of_not_ge hk]

/-- Finiteness of `N_p` is inherited by truncated coefficients. -/
theorem HasFiniteHausdorffNorm.trunc {d : ℕ} {p : ℝ≥0∞} {c : ℤ → ℂ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hc : HasFiniteHausdorffNorm p c A) (n : ℕ) :
    HasFiniteHausdorffNorm p (truncCoeff n c) A := by
  refine Summable.of_nonneg_of_le (hausdorffTerm_nonneg p _ A) (fun k ↦ ?_) hc
  by_cases hk : |k| ≤ (n : ℤ)
  · simp only [truncCoeff, hk, ite_true, le_refl]
  · simp only [truncCoeff, hk, ite_false, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Finiteness of `N_p` is inherited by tail coefficients. -/
theorem HasFiniteHausdorffNorm.tail {d : ℕ} {p : ℝ≥0∞} {c : ℤ → ℂ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hc : HasFiniteHausdorffNorm p c A) (n : ℕ) :
    HasFiniteHausdorffNorm p (tailCoeff n c) A := by
  refine Summable.of_nonneg_of_le (hausdorffTerm_nonneg p _ A) (fun k ↦ ?_) hc
  by_cases hk : (n : ℤ) < |k|
  · simp only [tailCoeff, hk, ite_true, le_refl]
  · simp only [tailCoeff, hk, ite_false, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Tail norm $N_p(\text{tail}_n(c), A) \to 0$ as $n \to \infty$ whenever $N_p(c, A) < \infty$. -/
theorem tendsto_hausdorffNorm_tail {d : ℕ} {p : ℝ≥0∞} {c : ℤ → ℂ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hc : HasFiniteHausdorffNorm p c A) :
    Tendsto (fun n : ℕ ↦ hausdorffNorm p (tailCoeff n c) A) atTop (𝓝 0) := by
  let w : ℤ → ℝ := fun k ↦ ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal)
  have hw_trunc_sum : ∀ n : ℕ,
      hausdorffNorm p (truncCoeff n c) A + hausdorffNorm p (tailCoeff n c) A =
        hausdorffNorm p c A := by
    intro n
    rw [hausdorffNorm_def, hausdorffNorm_def, hausdorffNorm_def,
      ← Summable.tsum_add (hc.trunc n) (hc.tail n)]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : |k| ≤ (n : ℤ)
    · simp [truncCoeff, tailCoeff, hk, not_lt.mpr hk]
    · simp [truncCoeff, tailCoeff, hk, lt_of_not_ge hk]
  have htrunc_fin : ∀ n : ℕ,
      hausdorffNorm p (truncCoeff n c) A = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), w k := by
    intro n
    rw [hausdorffNorm_def, tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have habs : |k| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      simp [truncCoeff, habs, w]
    · intro k hk
      have nhk : ¬ |k| ≤ (n : ℤ) := by
        intro h
        exact hk (Finset.mem_Icc.mpr (abs_le.mp h))
      simp [truncCoeff, nhk]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hc.hasSum ε hε)
  refine ⟨F₀.sup Int.natAbs, fun n hn ↦ ?_⟩
  have hF₀_sub : F₀ ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro k hk
    have hnat : k.natAbs ≤ n := (Finset.le_sup (f := Int.natAbs) hk).trans hn
    have hle : |k| ≤ (n : ℤ) := by
      rw [← Int.natCast_natAbs k]
      exact Int.ofNat_le.mpr hnat
    exact Finset.mem_Icc.mpr (abs_le.mp hle)
  have hdist := hF₀ (Finset.Icc (-(n : ℤ)) (n : ℤ)) hF₀_sub
  rw [Real.dist_eq] at hdist
  have hdiff : hausdorffNorm p (tailCoeff n c) A =
      hausdorffNorm p c A - ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), w k := by
    linarith [hw_trunc_sum n, htrunc_fin n]
  have htail_nonneg : 0 ≤ hausdorffNorm p (tailCoeff n c) A := hausdorffNorm_nonneg p _ A
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nonneg, hdiff, hausdorffNorm_def]
  have habs_diff :
      ∑' k : ℤ, w k - ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), w k ≤
        |∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), w k - ∑' k : ℤ, w k| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  exact habs_diff.trans_lt hdist

end PointwiseAndNorm

section Precomposition

private lemma measurable_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (Matrix.toEuclideanLin M) :=
  (Matrix.toEuclideanLin M).continuous_of_finiteDimensional.measurable

private lemma map_toEuclideanLin_volume {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    Measure.map (Matrix.toEuclideanLin M) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal |(M.det)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hdet : LinearMap.det (Matrix.toEuclideanLin M) ≠ 0 := by
    simpa [LinearMap.det_toLpLin] using hM
  simpa [LinearMap.det_toLpLin] using
    Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hdet

private lemma qmp_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    QuasiMeasurePreserving (Matrix.toEuclideanLin M)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ⟨(measurable_toEuclideanLin M).aemeasurable, by
    rw [map_toEuclideanLin_volume M hM]
    exact Measure.smul_absolutelyContinuous⟩

private lemma memLp_toEuclideanLin {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun x ↦ f (Matrix.toEuclideanLin M x)) p
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      eLpNorm (fun x ↦ f (Matrix.toEuclideanLin M x)) p
          (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal (|M.det| ^ (-(1 / p).toReal)) *
          eLpNorm (⇑f) p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let L := Matrix.toEuclideanLin M
  have hqmp := qmp_toEuclideanLin M hM
  have hf_meas : AEStronglyMeasurable (fun x ↦ f (L x)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hqmp
  rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hp_top
  · have hbound : ∀ᵐ x ∂volume, ‖f (L x)‖ ≤ ‖f‖ := by
      filter_upwards [hqmp.ae (ae_le_eLpNormEssSup
        (f := (⇑f : EuclideanSpace ℝ (Fin d) → ℂ)) (μ := volume))] with x hx
      rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm,
        Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
      exact hx
    have he : eLpNorm (fun x ↦ f (L x)) ⊤ volume ≤ eLpNorm (⇑f) ⊤ volume := by
      rw [eLpNorm_exponent_top hf_meas, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
      refine (eLpNormEssSup_le_of_ae_bound hbound).trans ?_
      rw [ofReal_norm, Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    refine ⟨he.trans_lt (Lp.eLpNorm_lt_top f), ?_⟩
    simpa using he
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hp_ne_top : p ≠ ⊤ := hp_top.ne
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
    have he : eLpNorm (fun x ↦ f (L x)) p volume =
        ENNReal.ofReal (|M.det| ^ (-(1 / p).toReal)) * eLpNorm (⇑f) p volume := by
      rw [eLpNorm_eq_eLpNorm' hp0 hp_ne_top hf_meas,
        eLpNorm_eq_eLpNorm' hp0 hp_ne_top (Lp.aestronglyMeasurable f),
        eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
      have hg_meas : AEMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖f y‖ₑ ^ p.toReal)
          (Measure.map L volume) := by
        rw [map_toEuclideanLin_volume M hM]
        exact ((Lp.aestronglyMeasurable f).eNorm.pow_const p.toReal).smul_measure _
      rw [← lintegral_map' hg_meas (measurable_toEuclideanLin M).aemeasurable,
        map_toEuclideanLin_volume M hM, lintegral_smul_measure, smul_eq_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le)]
      congr 1
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (one_div_nonneg.mpr hp_pos.le),
        abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
      simp [ENNReal.toReal_inv]
    refine ⟨?_, he.le⟩
    rw [MemLp, he]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)

/-- Precomposition operator $f \mapsto f \circ M$ on $L^p(\mathbb{R}^d)$ for
$M \in \mathrm{GL}(d, \mathbb{R})$ and $1 \le p \le \infty$. -/
noncomputable def matrixPrecomp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_toEuclideanLin p M hM f).1.toLp (fun x ↦ f (Matrix.toEuclideanLin M x))
      map_add' := fun f g ↦ Lp.ext <| by
        have hqmp := qmp_toEuclideanLin M hM
        filter_upwards [(memLp_toEuclideanLin p M hM (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_toEuclideanLin p M hM f).1.toLp _)
            ((memLp_toEuclideanLin p M hM g).1.toLp _),
          (memLp_toEuclideanLin p M hM f).1.coeFn_toLp,
          (memLp_toEuclideanLin p M hM g).1.coeFn_toLp,
          hqmp.ae_eq_comp (Lp.coeFn_add f g)] with x hfg hadd hf hg hc
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        exact hc
      map_smul' := fun c f ↦ Lp.ext <| by
        have hqmp := qmp_toEuclideanLin M hM
        filter_upwards [(memLp_toEuclideanLin p M hM (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_toEuclideanLin p M hM f).1.toLp _),
          (memLp_toEuclideanLin p M hM f).1.coeFn_toLp,
          hqmp.ae_eq_comp (Lp.coeFn_smul c f)] with x hcf hsm hf hc
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.id_apply]
        rw [hcf, hsm, Pi.smul_apply, hf]
        exact hc }
    (|M.det| ^ (-(1 / p).toReal)) fun f ↦ by
      change ‖(memLp_toEuclideanLin p M hM f).1.toLp _‖ ≤ |M.det| ^ (-(1 / p).toReal) * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := (memLp_toEuclideanLin p M hM f).2
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] at htoReal
      exact htoReal

/-- Almost-everywhere evaluation formula for `matrixPrecomp`. -/
theorem coeFn_matrixPrecomp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(matrixPrecomp p M hM f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ f (Matrix.toEuclideanLin M x) :=
  (memLp_toEuclideanLin p M hM f).1.coeFn_toLp

/-- Operator norm bound `‖matrixPrecomp p M hM‖ ≤ |M.det| ^ (-(1 / p).toReal)`. -/
theorem norm_matrixPrecomp_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    ‖matrixPrecomp p M hM‖ ≤ |M.det| ^ (-(1 / p).toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (abs_nonneg _) _) _

/-- Precomposition by the identity matrix is the identity operator. -/
theorem matrixPrecomp_one {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    matrixPrecomp p (1 : Matrix (Fin d) (Fin d) ℝ) (by simp) = 1 := by
  ext1 f
  refine Lp.ext ?_
  refine (coeFn_matrixPrecomp p 1 (by simp) f).trans ?_
  filter_upwards with x
  simp [Matrix.toLpLin_one]

/-- Precomposition is contravariantly multiplicative:
`matrixPrecomp p (N * M) hNM = (matrixPrecomp p M hM).comp (matrixPrecomp p N hN)`. -/
theorem matrixPrecomp_mul {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M N : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    matrixPrecomp p (N * M) (by simp [Matrix.det_mul, hM, hN]) =
      (matrixPrecomp p M hM).comp (matrixPrecomp p N hN) := by
  have hqmp : QuasiMeasurePreserving (Matrix.toEuclideanLin M) volume volume :=
    qmp_toEuclideanLin M hM
  ext1 f
  refine Lp.ext ?_
  have hNM : (N * M).det ≠ 0 := by simp [Matrix.det_mul, hM, hN]
  have h1 := coeFn_matrixPrecomp p (N * M) hNM f
  have h2 := coeFn_matrixPrecomp p M hM (matrixPrecomp p N hN f)
  have h3 := hqmp.ae_eq_comp (coeFn_matrixPrecomp p N hN f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (matrixPrecomp p (N * M) hNM f : EuclideanSpace ℝ (Fin d) → ℂ) x =
    (matrixPrecomp p M hM (matrixPrecomp p N hN f) : EuclideanSpace ℝ (Fin d) → ℂ) x
  rw [hx1, hx2]
  dsimp only [Function.comp_apply] at hx3
  rw [hx3, Matrix.toLpLin_mul_same]
  rfl

/-- Commuting invertible matrices induce commuting precomposition operators on
$L^p(\mathbb{R}^d)$. -/
theorem commute_matrixPrecomp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M N : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) (hcomm : Commute M N) :
    Commute (matrixPrecomp p M hM) (matrixPrecomp p N hN) := by
  rw [commute_iff_eq]
  change (matrixPrecomp p M hM).comp (matrixPrecomp p N hN) =
    (matrixPrecomp p N hN).comp (matrixPrecomp p M hM)
  rw [← matrixPrecomp_mul p hM hN, ← matrixPrecomp_mul p hN hM]
  simp only [hcomm.eq]

/-- Adjoint of `matrixPrecomp 2 M hM` on $L^2(\mathbb{R}^d)$ is
`|M.det|⁻¹ • matrixPrecomp 2 M⁻¹ hMinv`. -/
theorem adjoint_matrixPrecomp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    (matrixPrecomp 2 M hM)† =
      ((|(M.det)⁻¹| : ℝ) : ℂ) • matrixPrecomp 2 M⁻¹ (by simp [Matrix.det_nonsing_inv, hM]) := by
  have hMinv : M⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv, hM]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  have hqmp : QuasiMeasurePreserving (Matrix.toEuclideanLin M) volume volume :=
    qmp_toEuclideanLin M hM
  have hinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have hcomp_id : ∀ x : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M x) = x := fun x ↦ by
    have hmul := congrArg (fun K ↦ Matrix.toEuclideanLin K x) hinvM
    simpa [Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using hmul
  have hkey : ∀ (u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      ⟪matrixPrecomp 2 M hM u, v⟫_ℂ =
        ⟪u, (((|(M.det)⁻¹| : ℝ) : ℂ) • matrixPrecomp 2 M⁻¹ hMinv) v⟫_ℂ := by
    intro u v
    have hv_ae : (fun x ↦ (matrixPrecomp 2 M⁻¹ hMinv v : EuclideanSpace ℝ (Fin d) → ℂ)
        (Matrix.toEuclideanLin M x)) =ᵐ[volume] v := by
      filter_upwards [hqmp.ae_eq_comp (coeFn_matrixPrecomp 2 M⁻¹ hMinv v)] with x hx
      dsimp only [Function.comp_apply] at hx
      rw [hx, hcomp_id x]
    have hu_ae : (matrixPrecomp 2 M hM u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ u (Matrix.toEuclideanLin M x) :=
      coeFn_matrixPrecomp 2 M hM u
    let F : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
      ⟪(u : EuclideanSpace ℝ (Fin d) → ℂ) y,
        (matrixPrecomp 2 M⁻¹ hMinv v : EuclideanSpace ℝ (Fin d) → ℂ) y⟫_ℂ
    have hF_meas : AEStronglyMeasurable F
        (Measure.map (Matrix.toEuclideanLin M)
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [map_toEuclideanLin_volume M hM]
      exact ((L2.integrable_inner u
        (matrixPrecomp 2 M⁻¹ hMinv v)).aestronglyMeasurable).smul_measure _
    rw [smul_apply, inner_smul_right, L2.inner_def, L2.inner_def]
    calc ∫ x, ⟪(matrixPrecomp 2 M hM u : _ → ℂ) x, (v : _ → ℂ) x⟫_ℂ
        = ∫ x, F (Matrix.toEuclideanLin M x) := by
          refine integral_congr_ae ?_
          filter_upwards [hu_ae, hv_ae] with x hux hvx
          dsimp only [F]
          rw [hux, hvx]
      _ = ∫ y, F y ∂(Measure.map (Matrix.toEuclideanLin M) volume) :=
          (integral_map (measurable_toEuclideanLin M).aemeasurable hF_meas).symm
      _ = ∫ y, F y ∂(ENNReal.ofReal |(M.det)⁻¹| • volume) := by
          rw [map_toEuclideanLin_volume M hM]
      _ = |(M.det)⁻¹| • ∫ y, F y := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
      _ = ((|(M.det)⁻¹| : ℝ) : ℂ) * ∫ y, F y := by
          rw [Complex.real_smul]
  have hconj := congrArg (starRingEnd ℂ) (hkey g f)
  simpa only [inner_conj_symm] using hconj.symm

end Precomposition

section OperatorDefinition

/-- Under $N_p(c, A) < \infty$, the termwise operator norms $\sum_k \|c(k) C_{A(k)}\|$ are
summable in $\mathbb{R}$. -/
theorem summable_norm_smul_matrixPrecomp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℤ → ℂ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    Summable fun k : ℤ ↦ ‖c k • matrixPrecomp p (A k) (hA k)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hc
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_matrixPrecomp_le p (A k) (hA k)) (norm_nonneg _)

/-- Under $N_p(c, A) < \infty$, the termwise operator series $\sum_k c(k) C_{A(k)}$ is
summable in $\mathcal{B}(L^p(\mathbb{R}^d))$. -/
theorem summable_smul_matrixPrecomp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℤ → ℂ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    Summable fun k : ℤ ↦ c k • matrixPrecomp p (A k) (hA k) :=
  (summable_norm_smul_matrixPrecomp hc hA).of_norm

/-- Bounded discrete Hausdorff operator $\mathcal{H}_{c, A}$ on $L^p(\mathbb{R}^d)$
(Definition 1 & Lemma 1(i)), defined as the norm-convergent series
$\sum_{k=-\infty}^\infty c(k) C_{A(k)}$ whenever $N_p(c, A) < \infty$ and
$A(k) \in \mathrm{GL}(d, \mathbb{R})$. -/
noncomputable def discreteHausdorffOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (_hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ∑' k : ℤ, c k • matrixPrecomp p (A k) (hA k)

/-- **Lemma 1(i)**: $\|\mathcal{H}_{c, A}\|_{L^p \to L^p} \le N_p(c, A)$ whenever
$N_p(c, A) < \infty$ and $1 \le p \le \infty$. -/
theorem norm_discreteHausdorffOp_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    ‖discreteHausdorffOp p c A hc hA‖ ≤ hausdorffNorm p c A := by
  rw [discreteHausdorffOp, hausdorffNorm_def]
  refine (norm_tsum_le_tsum_norm (summable_norm_smul_matrixPrecomp hc hA)).trans ?_
  refine (summable_norm_smul_matrixPrecomp hc hA).tsum_le_tsum (fun k ↦ ?_) hc
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_matrixPrecomp_le p (A k) (hA k)) (norm_nonneg _)

/-- Evaluation of `discreteHausdorffOp` as a norm-convergent `Lp` series. -/
theorem discreteHausdorffOp_apply_eq_tsum {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    discreteHausdorffOp p c A hc hA f =
      ∑' k : ℤ, (c k • matrixPrecomp p (A k) (hA k)) f := by
  let ev : (Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ContinuousLinearMap.apply ℂ _ f
  exact ((summable_smul_matrixPrecomp hc hA).hasSum.map ev ev.continuous).tsum_eq.symm

private lemma summable_term_lp_norm {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Summable fun k : ℤ ↦ ‖(c k • matrixPrecomp p (A k) (hA k)) f‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hc.mul_right ‖f‖)
  rw [smul_apply, norm_smul]
  calc ‖c k‖ * ‖matrixPrecomp p (A k) (hA k) f‖
      ≤ ‖c k‖ * (‖matrixPrecomp p (A k) (hA k)‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖c k‖ * (|(A k).det| ^ (-(1 / p).toReal) * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_matrixPrecomp_le p (A k) (hA k)) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖c k‖ * |(A k).det| ^ (-(1 / p).toReal) * ‖f‖ := by ring

private lemma tsum_enorm_term_lp_ne_top {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∑' k : ℤ, ‖(c k • matrixPrecomp p (A k) (hA k)) f‖ₑ) ≠ ⊤ := by
  have hs : Summable fun k : ℤ ↦ ‖(c k • matrixPrecomp p (A k) (hA k)) f‖₊ := by
    rw [← NNReal.summable_coe]
    exact (summable_term_lp_norm p c A hc hA f).congr fun _ ↦ rfl
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hs

private lemma ae_eq_term_matrixPrecomp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℤ,
      ((c k • matrixPrecomp p (A k) (hA k)) f : EuclideanSpace ℝ (Fin d) → ℂ) x =
        c k * f (Matrix.toEuclideanLin (A k) x) := by
  rw [ae_all_iff]
  intro k
  have h1 := Lp.coeFn_smul (c k) (matrixPrecomp p (A k) (hA k) f)
  have h2 := coeFn_matrixPrecomp p (A k) (hA k) f
  filter_upwards [h1, h2] with x hx1 hx2
  change ((c k • matrixPrecomp p (A k) (hA k) f : Lp ℂ p _) : _ → ℂ) x =
    c k * f (Matrix.toEuclideanLin (A k) x)
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]

/-- **Definition 1 pointwise absolute convergence**: for every `f ∈ L^p(ℝ^d)` (with
`N_p(c, A) < ∞`), the defining series $\sum_{k=-\infty}^\infty c(k) f(A(k) x)$ converges
absolutely almost everywhere on $\mathbb{R}^d$. -/
theorem discreteHausdorffOp_ae_absConvergent {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      DiscreteHausdorffAbsConvergentAt c A f x := by
  have hnorm_ae :
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Summable fun k : ℤ ↦
          ‖((c k • matrixPrecomp p (A k) (hA k)) f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ := by
    apply MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top (Fact.out : 1 ≤ p)
    have htsum := tsum_enorm_term_lp_ne_top p c A hc hA f
    have heq : (fun k : ℤ ↦ eLpNorm (⇑((c k • matrixPrecomp p (A k) (hA k)) f)) p volume) =
        fun k : ℤ ↦ ‖(c k • matrixPrecomp p (A k) (hA k)) f‖ₑ := by
      ext k
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def, ofReal_norm]
    rwa [heq]
  filter_upwards [hnorm_ae, ae_eq_term_matrixPrecomp p c A hA f] with x hx1 hx2
  rw [discreteHausdorffAbsConvergentAt_iff]
  refine hx1.congr fun k ↦ ?_
  rw [hx2 k]

/-- **Definition 1 almost-everywhere identity**: for every `f ∈ L^p(ℝ^d)` (with `N_p(c, A) < ∞`),
`(discreteHausdorffOp p c A hc hA f)` agrees almost everywhere with the pointwise series
`discreteHausdorffPointwise c A f`. -/
theorem coeFn_discreteHausdorffOp_ae {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(discreteHausdorffOp p c A hc hA f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      discreteHausdorffPointwise c A f := by
  have htsum_ae := MeasureTheory.Lp.coeFn_tsum (tsum_enorm_term_lp_ne_top p c A hc hA f)
  filter_upwards [htsum_ae, ae_eq_term_matrixPrecomp p c A hA f] with x hx1 hx2
  rw [discreteHausdorffOp_apply_eq_tsum, hx1, discreteHausdorffPointwise_def]
  exact tsum_congr hx2

end OperatorDefinition

section TruncationsNormalityAndParity

/-- Truncated discrete Hausdorff operator $\mathcal{H}_{c, A}^{(n)} f(x) =
\sum_{k=-n}^n c(k) f(A(k) x)$. -/
noncomputable def discreteHausdorffTruncOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n : ℕ) (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  discreteHausdorffOp p (truncCoeff n c) A (hc.trunc n) hA

/-- Tail discrete Hausdorff operator $R_n = \mathcal{H}_{c, A} - \mathcal{H}_{c, A}^{(n)}$. -/
noncomputable def discreteHausdorffTailOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n : ℕ) (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  discreteHausdorffOp p (tailCoeff n c) A (hc.tail n) hA

/-- Exact finite-sum formula for `discreteHausdorffTruncOp`. -/
theorem discreteHausdorffTruncOp_eq_sum {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n : ℕ) (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    discreteHausdorffTruncOp p n c A hc hA =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c k • matrixPrecomp p (A k) (hA k) := by
  rw [discreteHausdorffTruncOp, discreteHausdorffOp,
    tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have habs : |k| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
    simp [truncCoeff, habs]
  · intro k hk
    have nhk : ¬ |k| ≤ (n : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [truncCoeff, ite_eq_right_iff.mpr fun h ↦ absurd h nhk]
    ext1 f
    simp

/-- Splitting $\mathcal{H}_{c, A} = \mathcal{H}_{c, A}^{(n)} + R_n$. -/
theorem discreteHausdorffOp_eq_trunc_add_tail {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n : ℕ) (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    discreteHausdorffOp p c A hc hA =
      discreteHausdorffTruncOp p n c A hc hA + discreteHausdorffTailOp p n c A hc hA := by
  rw [discreteHausdorffOp, discreteHausdorffTruncOp, discreteHausdorffTailOp, discreteHausdorffOp,
    discreteHausdorffOp, ← Summable.tsum_add (summable_smul_matrixPrecomp (hc.trunc n) hA)
      (summable_smul_matrixPrecomp (hc.tail n) hA)]
  refine tsum_congr fun k ↦ ?_
  ext1 f
  simp [← truncCoeff_add_tailCoeff n c k, add_smul]

/-- Formula $R_n = \mathcal{H}_{c, A} - \mathcal{H}_{c, A}^{(n)}$. -/
theorem discreteHausdorffOp_sub_truncOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n : ℕ) (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    discreteHausdorffOp p c A hc hA - discreteHausdorffTruncOp p n c A hc hA =
      discreteHausdorffTailOp p n c A hc hA :=
  sub_eq_of_eq_add' (discreteHausdorffOp_eq_trunc_add_tail p n c A hc hA)

/-- Tail norm bound $\|R_n\| \le N_p(\text{tail}_n(c), A)$. -/
theorem norm_discreteHausdorffOp_sub_truncOp_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n : ℕ) (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    ‖discreteHausdorffOp p c A hc hA - discreteHausdorffTruncOp p n c A hc hA‖ ≤
      hausdorffNorm p (tailCoeff n c) A := by
  rw [discreteHausdorffOp_sub_truncOp]
  exact norm_discreteHausdorffOp_le p (tailCoeff n c) A (hc.tail n) hA

/-- Tail convergence $\| \mathcal{H}_{c, A} - \mathcal{H}_{c, A}^{(n)} \| \to 0$ as
$n \to \infty$. -/
theorem tendsto_norm_discreteHausdorffOp_sub_truncOp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ ‖discreteHausdorffOp p c A hc hA - discreteHausdorffTruncOp p n c A hc hA‖)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_discreteHausdorffOp_sub_truncOp_le p n c A hc hA)
    (tendsto_hausdorffNorm_tail hc)

/-- Congruence of `discreteHausdorffOp` under coefficient equality. -/
theorem discreteHausdorffOp_congr_coeffs {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {c₁ c₂ : ℤ → ℂ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hc₁ : HasFiniteHausdorffNorm p c₁ A) (hc₂ : HasFiniteHausdorffNorm p c₂ A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (h : ∀ k : ℤ, c₁ k = c₂ k) :
    discreteHausdorffOp p c₁ A hc₁ hA = discreteHausdorffOp p c₂ A hc₂ hA := by
  simp only [discreteHausdorffOp, h]

/-- If `∀ j k, Commute (A₁ j) (A₂ k)`, then the corresponding discrete Hausdorff operators
commute. -/
theorem commute_discreteHausdorffOp_of_pairwise_commute {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {c₁ c₂ : ℤ → ℂ} {A₁ A₂ : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hc₁ : HasFiniteHausdorffNorm p c₁ A₁) (hc₂ : HasFiniteHausdorffNorm p c₂ A₂)
    (hA₁ : ∀ k : ℤ, (A₁ k).det ≠ 0) (hA₂ : ∀ k : ℤ, (A₂ k).det ≠ 0)
    (hcomm : ∀ j k : ℤ, Commute (A₁ j) (A₂ k)) :
    Commute (discreteHausdorffOp p c₁ A₁ hc₁ hA₁)
      (discreteHausdorffOp p c₂ A₂ hc₂ hA₂) := by
  have hs₁ := summable_smul_matrixPrecomp hc₁ hA₁
  have hs₂ := summable_smul_matrixPrecomp hc₂ hA₂
  have hterm : ∀ j k : ℤ,
      Commute (c₁ j • matrixPrecomp p (A₁ j) (hA₁ j))
        (c₂ k • matrixPrecomp p (A₂ k) (hA₂ k)) := fun j k ↦ by
    rw [commute_iff_eq]
    change (c₁ j • matrixPrecomp p (A₁ j) (hA₁ j)).comp
        (c₂ k • matrixPrecomp p (A₂ k) (hA₂ k)) =
      (c₂ k • matrixPrecomp p (A₂ k) (hA₂ k)).comp
        (c₁ j • matrixPrecomp p (A₁ j) (hA₁ j))
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, smul_smul,
      mul_comm (c₁ j) (c₂ k)]
    congr 1
    exact (commute_matrixPrecomp p (hA₁ j) (hA₂ k) (hcomm j k)).eq
  have h1 : ∀ j : ℤ,
      (c₁ j • matrixPrecomp p (A₁ j) (hA₁ j)) *
          ∑' k : ℤ, c₂ k • matrixPrecomp p (A₂ k) (hA₂ k) =
        (∑' k : ℤ, c₂ k • matrixPrecomp p (A₂ k) (hA₂ k)) *
          (c₁ j • matrixPrecomp p (A₁ j) (hA₁ j)) := by
    intro j
    rw [(hs₂.hasSum.mul_left _).tsum_eq.symm, (hs₂.hasSum.mul_right _).tsum_eq.symm]
    exact tsum_congr fun k ↦ (hterm j k).eq
  rw [commute_iff_eq, discreteHausdorffOp, discreteHausdorffOp,
    (hs₁.hasSum.mul_right _).tsum_eq.symm, (hs₁.hasSum.mul_left _).tsum_eq.symm]
  exact tsum_congr h1

/-- If `c₁` and `c₂` are two sequences with `N_p < ∞` and all `A(k)` commute pairwise, then
$\mathcal{H}_{c_1, A}$ and $\mathcal{H}_{c_2, A}$ commute (in particular $R_n$ commutes with
$\mathcal{H}_{c, A}^{(n)}$). -/
theorem commute_discreteHausdorffOp_of_commute {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {c₁ c₂ : ℤ → ℂ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hc₁ : HasFiniteHausdorffNorm p c₁ A) (hc₂ : HasFiniteHausdorffNorm p c₂ A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (hcomm : ∀ j k : ℤ, Commute (A j) (A k)) :
    Commute (discreteHausdorffOp p c₁ A hc₁ hA) (discreteHausdorffOp p c₂ A hc₂ hA) :=
  commute_discreteHausdorffOp_of_pairwise_commute p hc₁ hc₂ hA hA hcomm

/-- Finiteness of the $L^2$ Hausdorff norm for the adjoint parameter pair `(c*, A⁻¹)`. -/
theorem hasFiniteHausdorffNorm_adjoint {d : ℕ} {c : ℤ → ℂ}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    HasFiniteHausdorffNorm 2 (fun k ↦ starRingEnd ℂ (c k) * ((|(A k).det|⁻¹ : ℝ) : ℂ))
      (fun k ↦ (A k)⁻¹) := by
  rw [hasFiniteHausdorffNorm_iff]
  refine hc.congr fun k ↦ ?_
  have hk_det : 0 < |(A k).det| := abs_pos.mpr (hA k)
  have hpow2 : (-(1 / (2 : ℝ≥0∞)).toReal) = -(1 / 2 : ℝ) := by
    simp [ENNReal.toReal_inv]
  rw [hpow2, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, Complex.norm_mul,
    Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hk_det.le),
    Real.rpow_neg hk_det.le, Real.rpow_neg (inv_nonneg.mpr hk_det.le),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_inv, mul_assoc]
  congr 1
  have hsq : Real.sqrt |(A k).det| * Real.sqrt |(A k).det| = |(A k).det| :=
    Real.mul_self_sqrt hk_det.le
  have hspos : Real.sqrt |(A k).det| ≠ 0 := (Real.sqrt_pos.mpr hk_det).ne'
  calc (Real.sqrt |(A k).det|)⁻¹
      = (Real.sqrt |(A k).det|)⁻¹ * (Real.sqrt |(A k).det| * (Real.sqrt |(A k).det|)⁻¹) := by
          rw [mul_inv_cancel₀ hspos, mul_one]
    _ = ((Real.sqrt |(A k).det|)⁻¹ * (Real.sqrt |(A k).det|)⁻¹) * Real.sqrt |(A k).det| := by ring
    _ = |(A k).det|⁻¹ * Real.sqrt |(A k).det| := by rw [← mul_inv, hsq]

/-- Exact adjoint formula on $L^2(\mathbb{R}^d)$:
$\mathcal{H}_{c, A}^\dagger = \mathcal{H}_{c^*, A^{-1}}$ where
$c^*(k) = \overline{c(k)} |\det A(k)|^{-1}$. -/
theorem adjoint_discreteHausdorffOp {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    (discreteHausdorffOp 2 c A hc hA)† =
      discreteHausdorffOp 2 (fun k ↦ starRingEnd ℂ (c k) * ((|(A k).det|⁻¹ : ℝ) : ℂ))
        (fun k ↦ (A k)⁻¹) (hasFiniteHausdorffNorm_adjoint hc hA)
        (fun k ↦ by simp [Matrix.det_nonsing_inv, hA k]) := by
  have hs := summable_smul_matrixPrecomp hc hA
  have htsum :
      (∑' k : ℤ, c k • matrixPrecomp 2 (A k) (hA k))† =
        ∑' k : ℤ, (c k • matrixPrecomp 2 (A k) (hA k))† :=
    (hs.hasSum.map ContinuousLinearMap.adjoint ContinuousLinearMap.adjoint.continuous).tsum_eq.symm
  rw [discreteHausdorffOp, discreteHausdorffOp, htsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_smulₛₗ ContinuousLinearMap.adjoint, adjoint_matrixPrecomp (A k) (hA k), smul_smul,
    abs_inv]

/-- **Normality of discrete Hausdorff operators**: if the invertible matrices $A(k)$ commute
pairwise and $N_2(c, A) < \infty$, then $\mathcal{H}_{c, A}$ is a normal operator on
$L^2(\mathbb{R}^d)$. -/
theorem isStarNormal_discreteHausdorffOp {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hcomm : ∀ j k : ℤ, Commute (A j) (A k)) :
    IsStarNormal (discreteHausdorffOp 2 c A hc hA) := by
  refine ⟨?_⟩
  change Commute (ContinuousLinearMap.adjoint (discreteHausdorffOp 2 c A hc hA))
    (discreteHausdorffOp 2 c A hc hA)
  rw [adjoint_discreteHausdorffOp c A hc hA]
  refine commute_discreteHausdorffOp_of_pairwise_commute 2 (hasFiniteHausdorffNorm_adjoint hc hA) hc
    (fun k ↦ by simp [Matrix.det_nonsing_inv, hA k]) hA fun j k ↦ ?_
  have h1 : (A j)⁻¹ * A j = 1 := Matrix.nonsing_inv_mul (A j) (isUnit_iff_ne_zero.mpr (hA j))
  have h2 : A j * (A j)⁻¹ = 1 := Matrix.mul_nonsing_inv (A j) (isUnit_iff_ne_zero.mpr (hA j))
  rw [commute_iff_eq]
  calc (A j)⁻¹ * A k = (A j)⁻¹ * A k * (A j * (A j)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = (A j)⁻¹ * (A k * A j) * (A j)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (A j)⁻¹ * (A j * A k) * (A j)⁻¹ := by rw [(hcomm k j).eq]
    _ = ((A j)⁻¹ * A j) * A k * (A j)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A k * (A j)⁻¹ := by rw [h1, Matrix.one_mul]

private lemma det_neg_one_ne_zero (d : ℕ) : (-1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by
  rw [Matrix.det_neg, Matrix.det_one, mul_one]
  exact pow_ne_zero _ (by norm_num)

private lemma neg_one_inv_eq (d : ℕ) : (-1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = -1 :=
  Matrix.inv_eq_right_inv (by simp)

/-- Parity involution $J f(x) = f(-x)$ on $L^2(\mathbb{R}^d)$, used in Corollary `Neg:p`. -/
noncomputable def parityOp {d : ℕ} :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  matrixPrecomp 2 (-1 : Matrix (Fin d) (Fin d) ℝ) (det_neg_one_ne_zero d)

/-- Almost-everywhere evaluation formula `(parityOp f) x = f (-x)`. -/
theorem coeFn_parityOp {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(parityOp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ f (-x) := by
  refine (coeFn_matrixPrecomp 2 (-1 : Matrix (Fin d) (Fin d) ℝ)
    (det_neg_one_ne_zero d) f).trans ?_
  filter_upwards with x
  simp

/-- Involution identity `parityOp * parityOp = 1`. -/
theorem parityOp_mul_self {d : ℕ} :
    (parityOp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) * parityOp = 1 := by
  change (matrixPrecomp 2 (-1 : Matrix (Fin d) (Fin d) ℝ) (det_neg_one_ne_zero d)).comp
      (matrixPrecomp 2 (-1 : Matrix (Fin d) (Fin d) ℝ) (det_neg_one_ne_zero d)) = 1
  rw [← matrixPrecomp_mul 2 (det_neg_one_ne_zero d) (det_neg_one_ne_zero d)]
  simp only [neg_mul, mul_neg, neg_neg, one_mul]
  exact matrixPrecomp_one 2

/-- Pointwise involution identity `parityOp (parityOp f) = f`. -/
@[simp]
theorem parityOp_parityOp {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    parityOp (parityOp f) = f := by
  have h := congrArg (fun T ↦ T f) (parityOp_mul_self (d := d))
  simpa using h

/-- `parityOp` is self-adjoint on $L^2(\mathbb{R}^d)$. -/
theorem isSelfAdjoint_parityOp {d : ℕ} :
    IsSelfAdjoint (parityOp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', parityOp, adjoint_matrixPrecomp]
  have hdet : |(((-1 : Matrix (Fin d) (Fin d) ℝ).det)⁻¹)| = 1 := by
    rw [Matrix.det_neg, Matrix.det_one, mul_one, abs_inv, abs_pow, abs_neg, abs_one, one_pow,
      inv_one]
  rw [hdet, Complex.ofReal_one, one_smul]
  simp only [neg_one_inv_eq]

/-- `parityOp` is an isometry on $L^2(\mathbb{R}^d)$. -/
theorem norm_parityOp_apply {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖parityOp f‖ = ‖f‖ := by
  have hnorm : ‖(parityOp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))‖ ≤ 1 := by
    change ‖matrixPrecomp 2 (-1 : Matrix (Fin d) (Fin d) ℝ) (det_neg_one_ne_zero d)‖ ≤ 1
    have h := norm_matrixPrecomp_le 2 (-1 : Matrix (Fin d) (Fin d) ℝ) (det_neg_one_ne_zero d)
    simpa [Matrix.det_neg] using h
  refine le_antisymm ?_ ?_
  · calc ‖parityOp f‖ ≤ ‖(parityOp : Lp ℂ 2 _ →L[ℂ] _)‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  · calc ‖f‖ = ‖parityOp (parityOp f)‖ := by rw [parityOp_parityOp]
      _ ≤ ‖(parityOp : Lp ℂ 2 _ →L[ℂ] _)‖ * ‖parityOp f‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖parityOp f‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖parityOp f‖ := one_mul _

/-- Factorization $\mathcal{H}_{c, A} = \mathcal{H}_{c, -A} \circ J$ on $L^2(\mathbb{R}^d)$. -/
theorem discreteHausdorffOp_eq_neg_matrices_comp_parityOp {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    discreteHausdorffOp 2 c A hc hA =
      (discreteHausdorffOp 2 c (fun k ↦ -A k)
        ((hasFiniteHausdorffNorm_neg_matrices_iff 2 c A).mpr hc)
        (fun k ↦ by simp [Matrix.det_neg, hA k])).comp parityOp := by
  let hNegC := (hasFiniteHausdorffNorm_neg_matrices_iff 2 c A).mpr hc
  let hNegA : ∀ k : ℤ, (-A k).det ≠ 0 := fun k ↦ by simp [Matrix.det_neg, hA k]
  have hsNeg := summable_smul_matrixPrecomp hNegC hNegA
  let postJ : (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (ContinuousLinearMap.compL ℂ _ _ _).flip parityOp
  have hcomp :
      (discreteHausdorffOp 2 c (fun k ↦ -A k) hNegC hNegA).comp parityOp =
        ∑' k : ℤ, (c k • matrixPrecomp 2 (-A k) (hNegA k)).comp parityOp :=
    (hsNeg.hasSum.map postJ postJ.continuous).tsum_eq.symm
  rw [discreteHausdorffOp, hcomp]
  refine tsum_congr fun k ↦ ?_
  rw [ContinuousLinearMap.smul_comp, parityOp,
    ← matrixPrecomp_mul 2 (hNegA k) (det_neg_one_ne_zero d)]
  simp only [neg_mul, mul_neg, neg_neg, one_mul]

/-- `parityOp` commutes with every `discreteHausdorffOp` on $L^2(\mathbb{R}^d)$. -/
theorem commute_parityOp_discreteHausdorffOp {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    Commute parityOp (discreteHausdorffOp 2 c A hc hA) := by
  have hs := summable_smul_matrixPrecomp hc hA
  have h1 : ∀ k : ℤ,
      Commute parityOp (c k • matrixPrecomp 2 (A k) (hA k)) := fun k ↦ by
    rw [commute_iff_eq]
    change parityOp.comp (c k • matrixPrecomp 2 (A k) (hA k)) =
      (c k • matrixPrecomp 2 (A k) (hA k)).comp parityOp
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    congr 1
    exact (commute_matrixPrecomp 2 (det_neg_one_ne_zero d) (hA k) (by simp [Commute])).eq
  rw [commute_iff_eq, discreteHausdorffOp, (hs.hasSum.mul_left _).tsum_eq.symm,
    (hs.hasSum.mul_right _).tsum_eq.symm]
  exact tsum_congr fun k ↦ (h1 k).eq

/-- Even projection `f_e = (1 / 2) • (f + parityOp f)` in $L^2(\mathbb{R}^d)$. -/
@[expose]
noncomputable def evenPart {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (2 : ℂ)⁻¹ • (f + parityOp f)

/-- Odd projection `f_o = (1 / 2) • (f - parityOp f)` in $L^2(\mathbb{R}^d)$. -/
@[expose]
noncomputable def oddPart {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (2 : ℂ)⁻¹ • (f - parityOp f)

/-- Decomposition `f = evenPart f + oddPart f`. -/
@[simp]
theorem evenPart_add_oddPart {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    evenPart f + oddPart f = f := by
  simp only [evenPart, oddPart, ← smul_add]
  have h : f + parityOp f + (f - parityOp f) = (2 : ℂ) • f := by
    rw [two_smul]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- `evenPart f` is fixed by `parityOp`. -/
@[simp]
theorem parityOp_evenPart {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    parityOp (evenPart f) = evenPart f := by
  simp only [evenPart, map_smul, map_add, parityOp_parityOp, add_comm]

/-- `oddPart f` is negated by `parityOp`. -/
@[simp]
theorem parityOp_oddPart {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    parityOp (oddPart f) = -oddPart f := by
  simp only [oddPart, map_smul, map_sub, parityOp_parityOp, ← smul_neg, neg_sub]

/-- Action of $\mathcal{H}_{c, A}$ on any even function reduces to $\mathcal{H}_{c, -A}$. -/
theorem discreteHausdorffOp_of_parityOp_eq_self {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : parityOp f = f) :
    discreteHausdorffOp 2 c A hc hA f =
      discreteHausdorffOp 2 c (fun k ↦ -A k)
        ((hasFiniteHausdorffNorm_neg_matrices_iff 2 c A).mpr hc)
        (fun k ↦ by simp [Matrix.det_neg, hA k]) f := by
  rw [discreteHausdorffOp_eq_neg_matrices_comp_parityOp, ContinuousLinearMap.comp_apply, hf]

/-- Action of $\mathcal{H}_{c, A}$ on any odd function reduces to $-\mathcal{H}_{c, -A}$. -/
theorem discreteHausdorffOp_of_parityOp_eq_neg {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : parityOp f = -f) :
    discreteHausdorffOp 2 c A hc hA f =
      -(discreteHausdorffOp 2 c (fun k ↦ -A k)
        ((hasFiniteHausdorffNorm_neg_matrices_iff 2 c A).mpr hc)
        (fun k ↦ by simp [Matrix.det_neg, hA k]) f) := by
  rw [discreteHausdorffOp_eq_neg_matrices_comp_parityOp, ContinuousLinearMap.comp_apply, hf,
    map_neg]

/-- An element that is both even (`parityOp u = u`) and odd (`parityOp u = -u`) is `0`. -/
theorem eq_zero_of_parityOp_eq_self_of_eq_neg {d : ℕ}
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (he : parityOp u = u) (ho : parityOp u = -u) : u = 0 := by
  have h2 : (2 : ℂ) • u = 0 := by
    calc (2 : ℂ) • u = u + u := two_smul ℂ u
      _ = parityOp u + -parityOp u := by nth_rw 1 [he]; nth_rw 1 [ho]; rw [neg_neg]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end TruncationsNormalityAndParity

end Papers.arxiv_2307_03271
