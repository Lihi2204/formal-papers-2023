module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Core Spaces, Differential Operators, and Variational Definitions for $PV_e$-and-$M$ Inversion

This module sets up the periodic Sobolev spaces on the $3$-torus $\mathbb{T}^3 = (\mathbb{R}/2\pi
\mathbb{Z})^3$ (`UnitAddTorus (Fin 3)` with `periodicBoxMeasure 3 (2 * Real.pi)`), the
homogeneous zero-mean Sobolev Hilbert space $\mathring{H}^1(\mathbb{T}^3)$ and its continuous dual
$H^{-1}(\mathbb{T}^3)$, spectral partial derivatives $\partial_j$, the variational energy $E$, the
weak formulation of $PV_e$-and-$M$ inversion, and standard (centered) mollifiers.

## Main declarations

* `T3`, `torusMeasure`, `L2Torus`, `H1Torus`, `H2Torus`: the $3$-torus of side length $2\pi$ and
  its $L^2$, $H^1$, and $H^2$ periodic spaces.
* `partialDeriv`, `gradH1`: spectral partial derivatives $\partial_j : H^{m+1} \to H^m$ and the
  $L^2$-valued weak gradient $\nabla p$.
* `ZeroMeanH1Dot`, `HMinus1`, `l2ToHMinus1`: the Hilbert space $\mathring{H}^1$ normed by
  $\|\nabla p\|_{L^2}$, its strong dual $H^{-1}$, and the continuous embedding $L^2 \to H^{-1}$.
* `min0`, `energyDensity`, `energy`, `weakSolution`: the variational energy functional and weak
  formulation of $PV_e$-and-$M$ inversion.
* `heavisideUnsat`, `heavisideSat`: phase indicator functions $H_u = \mathbf{1}_{q < 0}$ and
  $H_s = \mathbf{1}_{q \ge 0}$.
* `IsStandardMollifier`, `IsCenteredMollifier`, `mollifierScale`: standard and centered $1$D
  mollifiers and their $\varepsilon$-rescalings.

## Source correspondence

* `JMFM_resubmission.tex` (`arXiv:2301.07611v2`):
  * Section 1 (`sec:intro`, lines 233–254, 292–305): $H_u$, $H_s$, $L^2$, $\mathring{H}^1$,
    $H^{-1}$, \eqref{eq:PV_M}, \eqref{eq:PV_M_min0}.
  * Definition `def:energy` / \eqref{eq:def_en} (lines 582–589): `energy`.
  * Definition `def:mollifier` (lines 598–604): `IsStandardMollifier`, `IsCenteredMollifier`,
    `mollifierScale`.
  * Lemma `lemma:var_form_PV_and_M_inv` / \eqref{eq:PV_M_inv_weak} (lines 771–786):
    `weakSolution`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma twoPi_pos : 0 < 2 * Real.pi := Real.two_pi_pos

/-- Scoped positivity fact `0 < 2 * Real.pi` for periodic Sobolev spaces on $\mathbb{T}^3$. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨twoPi_pos⟩

/-! ### 1. Periodic Domain and Function Spaces on $\mathbb{T}^3$ -/

/-- The 3-torus $\mathbb{T}^3$ modeled via `UnitAddTorus (Fin 3)`. -/
abbrev T3 : Type := UnitAddTorus (Fin 3)

/-- Scaled Lebesgue measure on $\mathbb{T}^3$ of total mass $(2\pi)^3$. -/
abbrev torusMeasure : Measure T3 := periodicBoxMeasure 3 (2 * Real.pi)

/-- $L^2(\mathbb{T}^3)$ with respect to `torusMeasure` (total volume $(2\pi)^3$). -/
abbrev L2Torus : Type := Lp ℝ 2 torusMeasure

/-- Periodic Sobolev space $H^m(\mathbb{T}^3)$ of order `m : ℕ`. -/
abbrev HmTorus (m : ℕ) : Type := PeriodicSobolev 3 (2 * Real.pi) m

/-- Periodic Sobolev space $H^1(\mathbb{T}^3)$. -/
abbrev H1Torus : Type := HmTorus 1

/-- Periodic Sobolev space $H^2(\mathbb{T}^3)$. -/
abbrev H2Torus : Type := HmTorus 2

/-- Total measure of $\mathbb{T}^3$ equals $(2\pi)^3$. -/
theorem torusMeasure_real_univ : torusMeasure.real Set.univ = (2 * Real.pi) ^ 3 :=
  periodicBoxMeasure_real_univ 3 twoPi_pos.le

/-! ### 2. Spectral Partial Derivatives and Gradient on $H^m(\mathbb{T}^3)$ -/

private lemma periodicFreqSq_twoPi (k : Fin 3 → ℤ) :
    periodicFreqSq (2 * Real.pi) k = ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
  rw [periodicFreqSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : (2 * Real.pi) ≠ 0 := twoPi_pos.ne'
  field_simp [hpi]

private lemma partialDeriv_cos_even {m : ℕ} (j : Fin 3) (u : HmTorus (m + 1)) (k : Fin 3 → ℤ) :
    -((-k) j : ℝ) * torusSinCoeff u.val (-k) = -(k j : ℝ) * torusSinCoeff u.val k := by
  simp only [Pi.neg_apply, Int.cast_neg, torusSinCoeff_neg]; ring

private lemma partialDeriv_sin_odd {m : ℕ} (j : Fin 3) (u : HmTorus (m + 1)) (k : Fin 3 → ℤ) :
    ((-k) j : ℝ) * torusCosCoeff u.val (-k) = -((k j : ℝ) * torusCosCoeff u.val k) := by
  simp only [Pi.neg_apply, Int.cast_neg, torusCosCoeff_neg]; ring

private lemma summable_partialDeriv_coeffs {m : ℕ} (j : Fin 3) (u : HmTorus (m + 1)) :
    Summable fun k : Fin 3 → ℤ ↦
      (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
        ((-(k j : ℝ) * torusSinCoeff u.val k) ^ 2 +
          ((k j : ℝ) * torusCosCoeff u.val k) ^ 2) := by
  have hsu : Summable fun k : Fin 3 → ℤ ↦
      (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
    (memPeriodicSobolev_iff _ _ _).1 u.mem
  refine Summable.of_nonneg_of_le (fun k ↦ by
    refine mul_nonneg (pow_nonneg (by linarith [periodicFreqSq_nonneg (2 * Real.pi) k]) m)
      (by positivity)) (fun k ↦ ?_) hsu
  have hk_le : (k j : ℝ) ^ 2 ≤ 1 + periodicFreqSq (2 * Real.pi) k := by
    rw [periodicFreqSq_twoPi]
    have hsingle : (k j : ℝ) ^ 2 ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 3 ↦ (k i : ℝ) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith
  have hsq_eq : (-(k j : ℝ) * torusSinCoeff u.val k) ^ 2 +
      ((k j : ℝ) * torusCosCoeff u.val k) ^ 2 =
      (k j : ℝ) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
  rw [hsq_eq]
  have h1 : 0 ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
    pow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq (2 * Real.pi) k)) m
  have h2 : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
  calc (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
      ((k j : ℝ) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
      ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
          ((1 + periodicFreqSq (2 * Real.pi) k) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le h2) h1
    _ = (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
        rw [pow_succ']; ring

private def partialDerivRaw (j : Fin 3) {m : ℕ} (u : HmTorus (m + 1)) : HmTorus m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ -(k j : ℝ) * torusSinCoeff u.val k)
    (fun k ↦ (k j : ℝ) * torusCosCoeff u.val k)
    (partialDeriv_cos_even j u)
    (partialDeriv_sin_odd j u)
    (summable_partialDeriv_coeffs j u)

private lemma torusCosCoeff_partialDerivRaw (j : Fin 3) {m : ℕ} (u : HmTorus (m + 1))
    (k : Fin 3 → ℤ) :
    torusCosCoeff (partialDerivRaw j u).val k = -(k j : ℝ) * torusSinCoeff u.val k :=
  PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _
    (partialDeriv_cos_even j u) (partialDeriv_sin_odd j u) (summable_partialDeriv_coeffs j u) k

private lemma torusSinCoeff_partialDerivRaw (j : Fin 3) {m : ℕ} (u : HmTorus (m + 1))
    (k : Fin 3 → ℤ) :
    torusSinCoeff (partialDerivRaw j u).val k = (k j : ℝ) * torusCosCoeff u.val k :=
  PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _
    (partialDeriv_cos_even j u) (partialDeriv_sin_odd j u) (summable_partialDeriv_coeffs j u) k

/-- Spectral $j$-th partial derivative $\partial_j : H^{m+1}(\mathbb{T}^3) \to H^m(\mathbb{T}^3)$
defined on Fourier coefficients by $c'_k = -k_j s_k$, $s'_k = k_j c_k$. -/
def partialDeriv (j : Fin 3) {m : ℕ} : HmTorus (m + 1) →L[ℝ] HmTorus m :=
  LinearMap.mkContinuous
    { toFun := partialDerivRaw j
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic twoPi_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · rw [torusCosCoeff_partialDerivRaw, PeriodicSobolev.val_add,
            torusSinCoeff_add_periodic twoPi_pos, PeriodicSobolev.val_add,
            torusCosCoeff_add_periodic twoPi_pos,
            torusCosCoeff_partialDerivRaw, torusCosCoeff_partialDerivRaw]
          ring
        · rw [torusSinCoeff_partialDerivRaw, PeriodicSobolev.val_add,
            torusCosCoeff_add_periodic twoPi_pos, PeriodicSobolev.val_add,
            torusSinCoeff_add_periodic twoPi_pos,
            torusSinCoeff_partialDerivRaw, torusSinCoeff_partialDerivRaw]
          ring
      map_smul' := fun c u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic twoPi_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [RingHom.id_apply]
          rw [torusCosCoeff_partialDerivRaw, PeriodicSobolev.val_smul,
            torusSinCoeff_smul_periodic twoPi_pos, PeriodicSobolev.val_smul,
            torusCosCoeff_smul_periodic twoPi_pos, torusCosCoeff_partialDerivRaw]
          ring
        · simp only [RingHom.id_apply]
          rw [torusSinCoeff_partialDerivRaw, PeriodicSobolev.val_smul,
            torusCosCoeff_smul_periodic twoPi_pos, PeriodicSobolev.val_smul,
            torusSinCoeff_smul_periodic twoPi_pos, torusSinCoeff_partialDerivRaw]
          ring }
    1 (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      have hsu : Summable fun k : Fin 3 → ℤ ↦
          (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
        (memPeriodicSobolev_iff _ _ _).1 u.mem
      have hsres : Summable fun k : Fin 3 → ℤ ↦
          (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
            (torusCosCoeff (partialDerivRaw j u).val k ^ 2 +
              torusSinCoeff (partialDerivRaw j u).val k ^ 2) :=
        (memPeriodicSobolev_iff _ _ _).1 (partialDerivRaw j u).mem
      refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k ↦ ?_) hsres hsu)
        (by positivity)
      rw [torusCosCoeff_partialDerivRaw, torusSinCoeff_partialDerivRaw]
      have hk_le : (k j : ℝ) ^ 2 ≤ 1 + periodicFreqSq (2 * Real.pi) k := by
        rw [periodicFreqSq_twoPi]
        have hsingle : (k j : ℝ) ^ 2 ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 3 ↦ (k i : ℝ) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
        linarith
      have h1 : 0 ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
        pow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq (2 * Real.pi) k)) m
      have h2 : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      calc (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
          ((-(k j : ℝ) * torusSinCoeff u.val k) ^ 2 +
            ((k j : ℝ) * torusCosCoeff u.val k) ^ 2)
          = (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
              ((k j : ℝ) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
            ring
        _ ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
              ((1 + periodicFreqSq (2 * Real.pi) k) *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le h2) h1
        _ = (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
            rw [pow_succ']; ring)

/-- Cosine Fourier coefficient of `partialDeriv j u`. -/
@[simp]
theorem torusCosCoeff_partialDeriv (j : Fin 3) {m : ℕ} (u : HmTorus (m + 1)) (k : Fin 3 → ℤ) :
    torusCosCoeff (partialDeriv j u).val k = -(k j : ℝ) * torusSinCoeff u.val k :=
  torusCosCoeff_partialDerivRaw j u k

/-- Sine Fourier coefficient of `partialDeriv j u`. -/
@[simp]
theorem torusSinCoeff_partialDeriv (j : Fin 3) {m : ℕ} (u : HmTorus (m + 1)) (k : Fin 3 → ℤ) :
    torusSinCoeff (partialDeriv j u).val k = (k j : ℝ) * torusCosCoeff u.val k :=
  torusSinCoeff_partialDerivRaw j u k

/-- Every spectral partial derivative has zero spatial mean on $\mathbb{T}^3$. -/
theorem isPeriodicZeroMean_partialDeriv (j : Fin 3) {m : ℕ} (u : HmTorus (m + 1)) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (partialDeriv j u)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, torusCosCoeff_partialDeriv]
  simp

/-- Integration by parts for `partialDeriv j` in $L^2(\mathbb{T}^3)$. -/
theorem inner_partialDeriv_left (j : Fin 3) (u v : H1Torus) :
    ⟪PeriodicSobolev.toL2 (partialDeriv j u), PeriodicSobolev.toL2 v⟫_ℝ =
      -⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 (partialDeriv j v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure twoPi_pos (partialDeriv j u).val v.val
  have h2 := hasSum_inner_periodicBoxMeasure twoPi_pos u.val (partialDeriv j v).val
  have hneg := h2.neg
  refine h1.unique (hneg.congr_fun fun k ↦ ?_)
  rw [torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv,
    torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]
  ring

/-- Spectral gradient inner product equals the sum of $L^2$ inner products of partial
derivatives. -/
theorem sum_inner_partialDeriv_eq_periodicGradInner (u v : H1Torus) :
    ∑ j : Fin 3,
        ⟪PeriodicSobolev.toL2 (partialDeriv j u), PeriodicSobolev.toL2 (partialDeriv j v)⟫_ℝ =
      periodicGradInner 3 (2 * Real.pi) u v := by
  have hj (j : Fin 3) : HasSum (fun k : Fin 3 → ℤ ↦
      (2 * Real.pi) ^ 3 * ((k j : ℝ) ^ 2 *
        (torusCosCoeff u.val k * torusCosCoeff v.val k +
          torusSinCoeff u.val k * torusSinCoeff v.val k)))
      ⟪PeriodicSobolev.toL2 (partialDeriv j u), PeriodicSobolev.toL2 (partialDeriv j v)⟫_ℝ := by
    simp only [PeriodicSobolev.toL2_apply]
    refine (hasSum_inner_periodicBoxMeasure twoPi_pos (partialDeriv j u).val
      (partialDeriv j v).val).congr_fun fun k ↦ ?_
    rw [torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv, torusCosCoeff_partialDeriv,
      torusSinCoeff_partialDeriv]
    ring
  have hsum := hasSum_sum (f := fun j k ↦ (2 * Real.pi) ^ 3 * ((k j : ℝ) ^ 2 *
      (torusCosCoeff u.val k * torusCosCoeff v.val k +
        torusSinCoeff u.val k * torusSinCoeff v.val k))) (s := Finset.univ) (fun j _ ↦ hj j)
  refine (hsum.congr_fun fun k ↦ ?_).unique (hasSum_periodicGradInner u v)
  rw [periodicFreqSq_twoPi, mul_assoc, Finset.sum_mul, Finset.mul_sum]

/-- Spectral gradient energy equals $\sum_j \|\partial_j u\|_{L^2}^2$. -/
theorem sum_norm_sq_partialDeriv_eq_periodicGradEnergy (u : H1Torus) :
    ∑ j : Fin 3, ‖PeriodicSobolev.toL2 (partialDeriv j u)‖ ^ 2 =
      periodicGradEnergy 3 (2 * Real.pi) u := by
  have h := sum_inner_partialDeriv_eq_periodicGradInner u u
  rw [periodicGradInner_def] at h
  rw [periodicGradEnergy_def]
  simpa only [real_inner_self_eq_norm_sq, sq] using h

/-- The Laplacian equals the sum of second pure partial derivatives $\sum_j \partial_j^2$. -/
theorem sum_partialDeriv_partialDeriv_eq_periodicLaplacianL {m : ℕ} (u : HmTorus (m + 2)) :
    ∑ j : Fin 3, partialDeriv j (partialDeriv j u) =
      periodicLaplacianL 3 (2 * Real.pi) m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic twoPi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · have hsum : torusCosCoeff (∑ j : Fin 3, partialDeriv j (partialDeriv j u)).val k =
        ∑ j : Fin 3, torusCosCoeff (partialDeriv j (partialDeriv j u)).val k := by
      induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, PeriodicSobolev.val_zero,
          torusCosCoeff_zero_periodic twoPi_pos]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PeriodicSobolev.val_add,
          torusCosCoeff_add_periodic twoPi_pos, ih]
    rw [hsum, torusCosCoeff_periodicLaplacianL, periodicFreqSq_twoPi]
    simp_rw [torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]
    calc ∑ j : Fin 3, -(k j : ℝ) * ((k j : ℝ) * torusCosCoeff u.val k)
        = ∑ j : Fin 3, -((k j : ℝ) ^ 2 * torusCosCoeff u.val k) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -(∑ j : Fin 3, (k j : ℝ) ^ 2) * torusCosCoeff u.val k := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
      _ = -((∑ i : Fin 3, (k i : ℝ) ^ 2) * torusCosCoeff u.val k) := by ring
  · have hsum : torusSinCoeff (∑ j : Fin 3, partialDeriv j (partialDeriv j u)).val k =
        ∑ j : Fin 3, torusSinCoeff (partialDeriv j (partialDeriv j u)).val k := by
      induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, PeriodicSobolev.val_zero,
          torusSinCoeff_zero_periodic twoPi_pos]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PeriodicSobolev.val_add,
          torusSinCoeff_add_periodic twoPi_pos, ih]
    rw [hsum, torusSinCoeff_periodicLaplacianL, periodicFreqSq_twoPi]
    simp_rw [torusSinCoeff_partialDeriv, torusCosCoeff_partialDeriv]
    calc ∑ j : Fin 3, (k j : ℝ) * (-(k j : ℝ) * torusSinCoeff u.val k)
        = ∑ j : Fin 3, -((k j : ℝ) ^ 2 * torusSinCoeff u.val k) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -(∑ j : Fin 3, (k j : ℝ) ^ 2) * torusSinCoeff u.val k := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
      _ = -((∑ i : Fin 3, (k i : ℝ) ^ 2) * torusSinCoeff u.val k) := by ring

/-- Compatibility of `partialDeriv` with `toLower`. -/
theorem toLower_partialDeriv {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (j : Fin 3) (u : HmTorus (m₂ + 1)) :
    PeriodicSobolev.toLower h (partialDeriv j u) =
      partialDeriv j (PeriodicSobolev.toLower (Nat.add_le_add_right h 1) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic twoPi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_toLower, torusCosCoeff_partialDeriv, torusCosCoeff_partialDeriv,
      PeriodicSobolev.val_toLower]
  · rw [PeriodicSobolev.val_toLower, torusSinCoeff_partialDeriv, torusSinCoeff_partialDeriv,
      PeriodicSobolev.val_toLower]

/-- Pointwise gradient $\nabla u : \mathbb{T}^3 \to \mathbb{R}^3$ of $u \in H^1(\mathbb{T}^3)$,
constructed from its weak partial derivatives $\partial_j u \in L^2(\mathbb{T}^3)$. -/
def gradH1 (u : H1Torus) (x : T3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ (partialDeriv j u).val x

/-- Component evaluation of `gradH1`. -/
@[simp]
theorem gradH1_apply (u : H1Torus) (x : T3) (j : Fin 3) :
    gradH1 u x j = (partialDeriv j u).val x := by rfl

/-- Strong measurability of `gradH1 u`. -/
theorem aestronglyMeasurable_gradH1 (u : H1Torus) :
    AEStronglyMeasurable (gradH1 u) torusMeasure := by
  have heq : gradH1 u =
      fun x ↦ ∑ j : Fin 3, (partialDeriv j u).val x • EuclideanSpace.single j (1 : ℝ) := by
    ext x i
    rw [gradH1_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (Lp.memLp (partialDeriv j u).val).aestronglyMeasurable.smul_const _

/-- $L^2(\mathbb{T}^3)$ integrability of pointwise gradient inner product. -/
theorem integrable_inner_gradH1 (u v : H1Torus) :
    Integrable (fun x : T3 ↦ ⟪gradH1 u x, gradH1 v x⟫_ℝ) torusMeasure := by
  have hprod (j : Fin 3) :
      Integrable (fun x : T3 ↦ (partialDeriv j u).val x * (partialDeriv j v).val x) torusMeasure :=
    (Lp.memLp (partialDeriv j u).val).integrable_mul (Lp.memLp (partialDeriv j v).val)
  have heq : (fun x : T3 ↦ ⟪gradH1 u x, gradH1 v x⟫_ℝ) =
      fun x ↦ ∑ j : Fin 3, (partialDeriv j u).val x * (partialDeriv j v).val x := by
    ext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [gradH1_apply, mul_comm]
  rw [heq]
  exact integrable_finsetSum' Finset.univ fun j _ ↦ hprod j

/-- Integral of pointwise gradient inner product equals `periodicGradInner`. -/
theorem integral_inner_gradH1_eq (u v : H1Torus) :
    ∫ x : T3, ⟪gradH1 u x, gradH1 v x⟫_ℝ ∂torusMeasure =
      periodicGradInner 3 (2 * Real.pi) u v := by
  have heq : (fun x : T3 ↦ ⟪gradH1 u x, gradH1 v x⟫_ℝ) =
      fun x ↦ ∑ j : Fin 3, (partialDeriv j u).val x * (partialDeriv j v).val x := by
    ext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [gradH1_apply, mul_comm]
  rw [heq]
  have hsum : ∫ x : T3, ∑ j : Fin 3, (partialDeriv j u).val x * (partialDeriv j v).val x
      ∂torusMeasure =
      ∑ j : Fin 3, ∫ x : T3, (partialDeriv j u).val x * (partialDeriv j v).val x
        ∂torusMeasure :=
    integral_finsetSum Finset.univ fun j _ ↦
      (Lp.memLp (partialDeriv j u).val).integrable_mul (Lp.memLp (partialDeriv j v).val)
  rw [hsum, ← sum_inner_partialDeriv_eq_periodicGradInner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PeriodicSobolev.toL2_apply, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- Integral of squared Euclidean norm of `gradH1 u` equals `periodicGradEnergy`. -/
theorem integral_norm_sq_gradH1_eq (u : H1Torus) :
    ∫ x : T3, ‖gradH1 u x‖ ^ 2 ∂torusMeasure = periodicGradEnergy 3 (2 * Real.pi) u := by
  have h := integral_inner_gradH1_eq u u
  rw [periodicGradInner_def] at h
  rw [periodicGradEnergy_def]
  simpa only [real_inner_self_eq_norm_sq, sq] using h

/-! ### 3. The Hilbert Space $\mathring{H}^1(\mathbb{T}^3)$ and Its Dual $H^{-1}(\mathbb{T}^3)$ -/

/-- Zero-mean periodic $H^1$ subspace $\mathring{H}^1(\mathbb{T}^3)$ equipped with the
homogeneous gradient norm $\|u\|_{\mathring{H}^1} = \|\nabla u\|_{L^2}$. -/
@[ext]
structure ZeroMeanH1Dot where
  /-- Underlying element of $H^1(\mathbb{T}^3)$. -/
  toH1 : H1Torus
  /-- Zero-mean condition on $\mathbb{T}^3$. -/
  zeroMean : IsPeriodicZeroMean (PeriodicSobolev.toL2 toH1)

private lemma poincare_zeroMean (u : ZeroMeanH1Dot) :
    ‖PeriodicSobolev.toL2 u.toH1‖ ^ 2 ≤ periodicGradEnergy 3 (2 * Real.pi) u.toH1 := by
  have h := periodicPoincare_le (d := 3) (L := 2 * Real.pi) u.zeroMean
  have h1 : (2 * Real.pi / (2 * Real.pi)) ^ 2 = 1 := by
    rw [div_self twoPi_pos.ne', one_pow]
  rwa [h1, one_mul] at h

instance instZeroZeroMeanH1Dot : Zero ZeroMeanH1Dot :=
  ⟨⟨0, by rw [map_zero]; exact isPeriodicZeroMean_zero twoPi_pos⟩⟩

instance instAddZeroMeanH1Dot : Add ZeroMeanH1Dot :=
  ⟨fun u v ↦ ⟨u.toH1 + v.toH1, by rw [map_add]; exact u.zeroMean.add twoPi_pos v.zeroMean⟩⟩

instance instNegZeroMeanH1Dot : Neg ZeroMeanH1Dot :=
  ⟨fun u ↦ ⟨-u.toH1, by rw [map_neg]; exact u.zeroMean.neg twoPi_pos⟩⟩

instance instSubZeroMeanH1Dot : Sub ZeroMeanH1Dot :=
  ⟨fun u v ↦ ⟨u.toH1 - v.toH1, by rw [map_sub]; exact u.zeroMean.sub twoPi_pos v.zeroMean⟩⟩

instance instSMulRealZeroMeanH1Dot : SMul ℝ ZeroMeanH1Dot :=
  ⟨fun c u ↦ ⟨c • u.toH1, by rw [map_smul]; exact u.zeroMean.smul twoPi_pos c⟩⟩

instance instSMulNatZeroMeanH1Dot : SMul ℕ ZeroMeanH1Dot := ⟨fun n u ↦ (n : ℝ) • u⟩
instance instSMulIntZeroMeanH1Dot : SMul ℤ ZeroMeanH1Dot := ⟨fun z u ↦ (z : ℝ) • u⟩

/-- Underlying $H^1$ element of $0 \in \mathring{H}^1$. -/
@[simp] theorem ZeroMeanH1Dot.toH1_zero : (0 : ZeroMeanH1Dot).toH1 = 0 := by rfl
/-- Underlying $H^1$ element of $u + v$. -/
@[simp] theorem ZeroMeanH1Dot.toH1_add (u v : ZeroMeanH1Dot) :
    (u + v).toH1 = u.toH1 + v.toH1 := by rfl
/-- Underlying $H^1$ element of $-u$. -/
@[simp] theorem ZeroMeanH1Dot.toH1_neg (u : ZeroMeanH1Dot) : (-u).toH1 = -u.toH1 := by rfl
/-- Underlying $H^1$ element of $u - v$. -/
@[simp] theorem ZeroMeanH1Dot.toH1_sub (u v : ZeroMeanH1Dot) :
    (u - v).toH1 = u.toH1 - v.toH1 := by rfl
/-- Underlying $H^1$ element of $c \cdot u$. -/
@[simp] theorem ZeroMeanH1Dot.toH1_smul (c : ℝ) (u : ZeroMeanH1Dot) :
    (c • u).toH1 = c • u.toH1 := by rfl

instance instAddCommGroupZeroMeanH1Dot : AddCommGroup ZeroMeanH1Dot :=
  fast_instance% Function.Injective.addCommGroup
    ZeroMeanH1Dot.toH1 (fun _ _ h ↦ ZeroMeanH1Dot.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℝ) • u.toH1 = n • u.toH1; exact Nat.cast_smul_eq_nsmul ℝ n u.toH1)
    (fun u z ↦ by change (z : ℝ) • u.toH1 = z • u.toH1; exact Int.cast_smul_eq_zsmul ℝ z u.toH1)

instance instModuleRealZeroMeanH1Dot : Module ℝ ZeroMeanH1Dot :=
  fast_instance% Function.Injective.module ℝ
    ⟨⟨ZeroMeanH1Dot.toH1, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ZeroMeanH1Dot.ext h) (fun _ _ ↦ rfl)

/-- Linear isometric embedding of $\mathring{H}^1(\mathbb{T}^3)$ into $(L^2(\mathbb{T}^3))^3$ via
the weak gradient $u \mapsto (\partial_1 u, \partial_2 u, \partial_3 u)$. -/
def zeroMeanGradL2 : ZeroMeanH1Dot →ₗ[ℝ] PiLp 2 (fun _ : Fin 3 ↦ L2Torus) where
  toFun u := WithLp.toLp 2 fun j : Fin 3 ↦ PeriodicSobolev.toL2 (partialDeriv j u.toH1)
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    funext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    rw [ZeroMeanH1Dot.toH1_add, map_add, map_add]
  map_smul' c u := by
    apply WithLp.ofLp_injective 2
    funext j
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply]
    rw [ZeroMeanH1Dot.toH1_smul, map_smul, map_smul]

/-- Component evaluation of `zeroMeanGradL2`. -/
@[simp]
theorem zeroMeanGradL2_apply (u : ZeroMeanH1Dot) (j : Fin 3) :
    (zeroMeanGradL2 u).ofLp j = PeriodicSobolev.toL2 (partialDeriv j u.toH1) := by rfl

/-- Injectivity of `zeroMeanGradL2` on $\mathring{H}^1(\mathbb{T}^3)$ by Poincaré's inequality. -/
theorem zeroMeanGradL2_injective : Function.Injective zeroMeanGradL2 := by
  intro u v huv
  have hsub : ∀ j : Fin 3, PeriodicSobolev.toL2 (partialDeriv j u.toH1) =
      PeriodicSobolev.toL2 (partialDeriv j v.toH1) := fun j ↦
    congrFun (congrArg WithLp.ofLp huv) j
  have hgrad_zero : periodicGradEnergy 3 (2 * Real.pi) (u.toH1 - v.toH1) = 0 := by
    rw [← sum_norm_sq_partialDeriv_eq_periodicGradEnergy]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_sub, map_sub, hsub j, sub_self, norm_zero, sq, mul_zero]
  have hzm : IsPeriodicZeroMean (PeriodicSobolev.toL2 (u.toH1 - v.toH1)) := by
    rw [map_sub]
    exact u.zeroMean.sub twoPi_pos v.zeroMean
  have hp : ‖PeriodicSobolev.toL2 (u.toH1 - v.toH1)‖ ^ 2 ≤ 0 := by
    have h := periodicPoincare_le (d := 3) (L := 2 * Real.pi) hzm
    have h1 : (2 * Real.pi / (2 * Real.pi)) ^ 2 = 1 := by
      rw [div_self twoPi_pos.ne', one_pow]
    rwa [h1, one_mul, hgrad_zero] at h
  have hl2 : PeriodicSobolev.toL2 (u.toH1 - v.toH1) = 0 := by
    have h0 : ‖PeriodicSobolev.toL2 (u.toH1 - v.toH1)‖ = 0 := by
      nlinarith [norm_nonneg (PeriodicSobolev.toL2 (u.toH1 - v.toH1))]
    exact norm_eq_zero.mp h0
  exact ZeroMeanH1Dot.ext (sub_eq_zero.mp (PeriodicSobolev.toL2_injective (by simpa using hl2)))

instance instNormedAddCommGroupZeroMeanH1Dot : NormedAddCommGroup ZeroMeanH1Dot :=
  fast_instance% NormedAddCommGroup.induced _ _ zeroMeanGradL2 zeroMeanGradL2_injective

instance instNormedSpaceZeroMeanH1Dot : NormedSpace ℝ ZeroMeanH1Dot :=
  fast_instance% NormedSpace.induced ℝ _ _ zeroMeanGradL2

instance instInnerProductSpaceZeroMeanH1Dot : InnerProductSpace ℝ ZeroMeanH1Dot :=
  fast_instance% InnerProductSpace.induced zeroMeanGradL2

/-- The inner product on `ZeroMeanH1Dot` equals `periodicGradInner`. -/
theorem ZeroMeanH1Dot.inner_eq_periodicGradInner (u v : ZeroMeanH1Dot) :
    ⟪u, v⟫_ℝ = periodicGradInner 3 (2 * Real.pi) u.toH1 v.toH1 := by
  change ⟪zeroMeanGradL2 u, zeroMeanGradL2 v⟫_ℝ = _
  rw [PiLp.inner_apply, ← sum_inner_partialDeriv_eq_periodicGradInner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroMeanGradL2_apply, zeroMeanGradL2_apply]

/-- The inner product on `ZeroMeanH1Dot` equals $\int_{\mathbb{T}^3} \nabla u \cdot \nabla v$. -/
theorem ZeroMeanH1Dot.inner_eq_integral (u v : ZeroMeanH1Dot) :
    ⟪u, v⟫_ℝ = ∫ x : T3, ⟪gradH1 u.toH1 x, gradH1 v.toH1 x⟫_ℝ ∂torusMeasure := by
  rw [ZeroMeanH1Dot.inner_eq_periodicGradInner, integral_inner_gradH1_eq]

/-- The squared norm on `ZeroMeanH1Dot` equals `periodicGradEnergy`. -/
theorem ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy (u : ZeroMeanH1Dot) :
    ‖u‖ ^ 2 = periodicGradEnergy 3 (2 * Real.pi) u.toH1 := by
  have h := ZeroMeanH1Dot.inner_eq_periodicGradInner u u
  rw [periodicGradInner_def] at h
  rw [periodicGradEnergy_def]
  simpa only [real_inner_self_eq_norm_sq, sq] using h

/-- The squared norm on `ZeroMeanH1Dot` equals $\int_{\mathbb{T}^3} |\nabla u|^2$. -/
theorem ZeroMeanH1Dot.norm_sq_eq_integral (u : ZeroMeanH1Dot) :
    ‖u‖ ^ 2 = ∫ x : T3, ‖gradH1 u.toH1 x‖ ^ 2 ∂torusMeasure := by
  rw [ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy, integral_norm_sq_gradH1_eq]

/-- Poincaré inequality on `ZeroMeanH1Dot`: $\|u\|_{L^2(\mathbb{T}^3)} \le \|u\|_{\mathring{H}^1}$.
-/
theorem ZeroMeanH1Dot.norm_toL2_le (u : ZeroMeanH1Dot) :
    ‖PeriodicSobolev.toL2 u.toH1‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy]
  exact poincare_zeroMean u

/-- Norm bound relating `u.toH1` and `u : ZeroMeanH1Dot`. -/
theorem ZeroMeanH1Dot.norm_le_toH1 (u : ZeroMeanH1Dot) : ‖u‖ ≤ ‖u.toH1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
    norm_sq_one_eq_L2_add_periodicGradEnergy]
  linarith [sq_nonneg ‖PeriodicSobolev.toL2 u.toH1‖]

/-- Full $H^1$ norm bound from $\mathring{H}^1$ norm:
$\|u\|_{H^1} \le \sqrt{2}\|u\|_{\mathring{H}^1}$. -/
theorem ZeroMeanH1Dot.norm_toH1_le (u : ZeroMeanH1Dot) : ‖u.toH1‖ ≤ Real.sqrt 2 * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num), norm_sq_one_eq_L2_add_periodicGradEnergy,
    ← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy]
  have h := poincare_zeroMean u
  rw [← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy] at h
  linarith

instance instCompleteSpaceZeroMeanH1Dot : CompleteSpace ZeroMeanH1Dot := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hf_h1 : CauchySeq (fun n ↦ (f n).toH1) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf (ε / Real.sqrt 2) (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← ZeroMeanH1Dot.toH1_sub]
    have hbd := ZeroMeanH1Dot.norm_toH1_le (f m - f n)
    have hdist : ‖f m - f n‖ < ε / Real.sqrt 2 := by simpa [dist_eq_norm] using hN m hm n hn
    calc ‖(f m - f n).toH1‖ ≤ Real.sqrt 2 * ‖f m - f n‖ := hbd
      _ < Real.sqrt 2 * (ε / Real.sqrt 2) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨uH1, huH1⟩ := cauchySeq_tendsto_of_complete hf_h1
  have hzm : IsPeriodicZeroMean (PeriodicSobolev.toL2 uH1) := by
    have hcont : Continuous (fun w : H1Torus ↦ PeriodicSobolev.cosCoeffCLM 0 w) :=
      (PeriodicSobolev.cosCoeffCLM (d := 3) (L := 2 * Real.pi) (m := 1) 0).continuous
    have hlim : Tendsto (fun n ↦ PeriodicSobolev.cosCoeffCLM 0 (f n).toH1) atTop
        (𝓝 (PeriodicSobolev.cosCoeffCLM 0 uH1)) := (hcont.tendsto uH1).comp huH1
    have hzero : ∀ n, PeriodicSobolev.cosCoeffCLM 0 (f n).toH1 = 0 := fun n ↦ by
      rw [PeriodicSobolev.cosCoeffCLM_apply]
      have hzm_n := (f n).zeroMean
      rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hzm_n
      exact hzm_n
    simp_rw [hzero] at hlim
    rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, ← PeriodicSobolev.cosCoeffCLM_apply]
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine ⟨⟨uH1, hzm⟩, ?_⟩
  rw [Metric.tendsto_atTop] at huH1 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := huH1 ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖f n - ⟨uH1, hzm⟩‖ ≤ ‖(f n - ⟨uH1, hzm⟩).toH1‖ := ZeroMeanH1Dot.norm_le_toH1 _
    _ = dist (f n).toH1 uH1 := by rw [ZeroMeanH1Dot.toH1_sub, dist_eq_norm]
    _ < ε := hN n hn

/-- The continuous linear equivalence between `ZeroMeanH1Dot` and `periodicZeroMeanSubspace`. -/
def zeroMeanH1DotEquivSubmodule :
    ZeroMeanH1Dot ≃L[ℝ] periodicZeroMeanSubspace 3 (2 * Real.pi) 1 :=
  let toMap : ZeroMeanH1Dot →L[ℝ] periodicZeroMeanSubspace 3 (2 * Real.pi) 1 :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨u.toH1, (mem_periodicZeroMeanSubspace_iff u.toH1).2 u.zeroMean⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (Real.sqrt 2) (fun u ↦ ZeroMeanH1Dot.norm_toH1_le u)
  let invMap : periodicZeroMeanSubspace 3 (2 * Real.pi) 1 →L[ℝ] ZeroMeanH1Dot :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ⟨v.1, (mem_periodicZeroMeanSubspace_iff v.1).1 v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun v ↦ by
        rw [one_mul]
        exact ZeroMeanH1Dot.norm_le_toH1 ⟨v.1, (mem_periodicZeroMeanSubspace_iff v.1).1 v.2⟩)
  { toLinearMap := toMap.toLinearMap
    invFun := invMap
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := toMap.continuous
    continuous_invFun := invMap.continuous }

/-- Continuous inclusion $\mathring{H}^1(\mathbb{T}^3) \hookrightarrow L^2(\mathbb{T}^3)$. -/
def zeroMeanToL2 : ZeroMeanH1Dot →L[ℝ] L2Torus :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ PeriodicSobolev.toL2 u.toH1
      map_add' := fun u v ↦ by rw [ZeroMeanH1Dot.toH1_add, map_add]
      map_smul' := fun c u ↦ by rw [ZeroMeanH1Dot.toH1_smul, map_smul, RingHom.id_apply] }
    1 (fun u ↦ by rw [one_mul]; exact ZeroMeanH1Dot.norm_toL2_le u)

/-- Evaluation of `zeroMeanToL2`. -/
@[simp]
theorem zeroMeanToL2_apply (u : ZeroMeanH1Dot) : zeroMeanToL2 u = PeriodicSobolev.toL2 u.toH1 := by
  rfl

/-- Continuous dual space $H^{-1}(\mathbb{T}^3) := (\mathring{H}^1(\mathbb{T}^3))^*$. -/
abbrev HMinus1 : Type := StrongDual ℝ ZeroMeanH1Dot

private def l2ToHMinus1Fun (f : L2Torus) : HMinus1 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟪f, zeroMeanToL2 φ⟫_ℝ
      map_add' := fun φ ψ ↦ by rw [map_add, inner_add_right]
      map_smul' := fun c φ ↦ by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    ‖f‖ (fun φ ↦ (abs_real_inner_le_norm f (zeroMeanToL2 φ)).trans
      (mul_le_mul_of_nonneg_left
        (by rw [zeroMeanToL2_apply]; exact ZeroMeanH1Dot.norm_toL2_le φ) (norm_nonneg f)))

private lemma l2ToHMinus1Fun_apply (f : L2Torus) (φ : ZeroMeanH1Dot) :
    l2ToHMinus1Fun f φ = ⟪f, zeroMeanToL2 φ⟫_ℝ := by rfl

/-- Continuous embedding of $L^2(\mathbb{T}^3)$ into $H^{-1}(\mathbb{T}^3)$ via
$\langle f, \varphi \rangle = \int_{\mathbb{T}^3} f \varphi$. -/
def l2ToHMinus1 : L2Torus →L[ℝ] HMinus1 :=
  LinearMap.mkContinuous
    { toFun := l2ToHMinus1Fun
      map_add' := fun f g ↦ by ext φ; simp [l2ToHMinus1Fun_apply, inner_add_left]
      map_smul' := fun c f ↦ by ext φ; simp [l2ToHMinus1Fun_apply, inner_smul_left] }
    1 (fun f ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun φ ↦ ?_
      change |l2ToHMinus1Fun f φ| ≤ ‖f‖ * ‖φ‖
      rw [l2ToHMinus1Fun_apply]
      exact (abs_real_inner_le_norm f (zeroMeanToL2 φ)).trans
        (mul_le_mul_of_nonneg_left
          (by rw [zeroMeanToL2_apply]; exact ZeroMeanH1Dot.norm_toL2_le φ) (norm_nonneg f)))

/-- Evaluation of `l2ToHMinus1 f` on a test function $\varphi \in \mathring{H}^1$. -/
@[simp]
theorem l2ToHMinus1_apply (f : L2Torus) (φ : ZeroMeanH1Dot) :
    l2ToHMinus1 f φ = ⟪f, PeriodicSobolev.toL2 φ.toH1⟫_ℝ := by rfl

/-- Integral form of `l2ToHMinus1 f φ`. -/
theorem l2ToHMinus1_apply_eq_integral (f : L2Torus) (φ : ZeroMeanH1Dot) :
    l2ToHMinus1 f φ = ∫ x : T3, f x * φ.toH1.val x ∂torusMeasure := by
  rw [l2ToHMinus1_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-! ### 4. Variational Energy, Heavisides, Weak Formulation, and Mollifiers -/

/-- Negative-part cutoff $\min_0(s) := \min(s, 0)$. -/
def min0 (s : ℝ) : ℝ := min s 0

/-- Definitional unfolding of `min0`. -/
theorem min0_def : min0 = fun s : ℝ ↦ min s 0 := by rfl

/-- Pointwise evaluation of `min0`. -/
@[simp]
theorem min0_apply (s : ℝ) : min0 s = min s 0 := by rfl

/-- `min0` is 1-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_min0 : LipschitzWith 1 min0 := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq, min0_apply, min0_apply]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [hx, hy]
  · rw [min_eq_left hx, min_eq_right hy, sub_zero, abs_of_nonpos hx,
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, zero_sub, abs_neg, abs_of_nonpos hy,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · simp [hx, hy]

/-- Energy density $e(r, u) = \frac{1}{2}|u|^2 - \frac{1}{4}\min(r - u_3, 0)^2$. -/
def energyDensity (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 4 : ℝ) * min0 (r - u 2) ^ 2

/-- Definitional unfolding of `energyDensity`. -/
theorem energyDensity_def (r : ℝ) :
    energyDensity r = fun u : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 4 : ℝ) * min0 (r - u 2) ^ 2 := by rfl

/-- Pointwise evaluation of `energyDensity`. -/
@[simp]
theorem energyDensity_apply (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    energyDensity r u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 4 : ℝ) * min0 (r - u 2) ^ 2 := by rfl

/-- Variational energy $E(p) = \int_{\mathbb{T}^3} \left(\frac{1}{2}|\nabla p|^2 -
\frac{1}{4}\min(M - \partial_3 p, 0)^2\right) + \langle PV_e, p \rangle$. -/
def energy (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) : ℝ :=
  (∫ x : T3, energyDensity (M x) (gradH1 p.toH1 x) ∂torusMeasure) + PV_e p

/-- Definitional unfolding of `energy`. -/
theorem energy_def (M : L2Torus) (PV_e : HMinus1) :
    energy M PV_e = fun p : ZeroMeanH1Dot ↦
      (∫ x : T3, energyDensity (M x) (gradH1 p.toH1 x) ∂torusMeasure) + PV_e p := by rfl

/-- Evaluation of `energy` at `p`. -/
theorem energy_apply (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    energy M PV_e p =
      (∫ x : T3, (1 / 2 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2 -
          (1 / 4 : ℝ) * min0 (M x - (partialDeriv 2 p.toH1).val x) ^ 2 ∂torusMeasure) +
        PV_e p := by rfl

/-- Integrability of $\min_0(M - \partial_3 p)^2$ on $\mathbb{T}^3$. -/
theorem integrable_min0_sq (M : L2Torus) (p : ZeroMeanH1Dot) :
    Integrable (fun x : T3 ↦ min0 (M x - (partialDeriv 2 p.toH1).val x) ^ 2) torusMeasure := by
  have hdiff : MemLp (fun x : T3 ↦ M x - (partialDeriv 2 p.toH1).val x) 2 torusMeasure :=
    (Lp.memLp M).sub (Lp.memLp (partialDeriv 2 p.toH1).val)
  have hmin : MemLp (fun x : T3 ↦ min0 (M x - (partialDeriv 2 p.toH1).val x)) 2 torusMeasure := by
    refine MemLp.of_le_mul (c := 1) hdiff ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact lipschitzWith_min0.continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, min0_apply]
      rcases le_total (M x - (partialDeriv 2 p.toH1).val x) 0 with ht | ht <;> simp [ht]
  exact (hmin.integrable_mul hmin).congr (Eventually.of_forall fun x ↦ by simp [sq])

/-- Norm-plus-integral expansion of `energy`. -/
theorem energy_eq_half_norm_sq_sub (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    energy M PV_e p = (1 / 2 : ℝ) * ‖p‖ ^ 2 -
      (1 / 4 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) ^ 2 ∂torusMeasure +
      PV_e p := by
  have h1 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2) torusMeasure := by
    simpa only [real_inner_self_eq_norm_sq] using
      (integrable_inner_gradH1 p.toH1 p.toH1).const_mul (1 / 2 : ℝ)
  have h2 : Integrable (fun x : T3 ↦
      (1 / 4 : ℝ) * min0 (M x - (partialDeriv 2 p.toH1).val x) ^ 2) torusMeasure :=
    (integrable_min0_sq M p).const_mul (1 / 4 : ℝ)
  rw [energy_apply, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_norm_sq_gradH1_eq, ← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy]

/-- Weak formulation of $PV_e$-and-$M$ inversion:
$\int_{\mathbb{T}^3} \nabla p \cdot \nabla \varphi + \frac{1}{2} \min(M - \partial_3 p, 0)
\partial_3 \varphi = -\langle PV_e, \varphi \rangle$ for all $\varphi \in \mathring{H}^1$. -/
def weakSolution (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) : Prop :=
  ∀ φ : ZeroMeanH1Dot,
    (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
      (1 / 2 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 φ.toH1).val x ∂torusMeasure = -PV_e φ

/-- Definitional unfolding of `weakSolution`. -/
theorem weakSolution_def (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    weakSolution M PV_e p ↔
      ∀ φ : ZeroMeanH1Dot,
        (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv 2 φ.toH1).val x ∂torusMeasure = -PV_e φ := by rfl

/-- Unfolding characterization of `weakSolution` using the $\mathring{H}^1$ inner product. -/
theorem weakSolution_iff (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    weakSolution M PV_e p ↔
      ∀ φ : ZeroMeanH1Dot,
        ⟪p, φ⟫_ℝ + (1 / 2 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x ∂torusMeasure = -PV_e φ := by
  simp_rw [weakSolution_def, ZeroMeanH1Dot.inner_eq_integral]

/-- Unsaturated phase Heaviside indicator $H_u = \mathbf{1}(q < 0)$. -/
def heavisideUnsat (q : ℝ) : ℝ := if q < 0 then 1 else 0

/-- Definitional unfolding of `heavisideUnsat`. -/
theorem heavisideUnsat_def : heavisideUnsat = fun q : ℝ ↦ if q < 0 then 1 else 0 := by rfl

/-- Evaluation of `heavisideUnsat`. -/
@[simp]
theorem heavisideUnsat_apply (q : ℝ) : heavisideUnsat q = if q < 0 then 1 else 0 := by rfl

/-- Saturated phase Heaviside indicator $H_s = 1 - H_u = \mathbf{1}(q \ge 0)$. -/
def heavisideSat (q : ℝ) : ℝ := if 0 ≤ q then 1 else 0

/-- Definitional unfolding of `heavisideSat`. -/
theorem heavisideSat_def : heavisideSat = fun q : ℝ ↦ if 0 ≤ q then 1 else 0 := by rfl

/-- Evaluation of `heavisideSat`. -/
@[simp]
theorem heavisideSat_apply (q : ℝ) : heavisideSat q = if 0 ≤ q then 1 else 0 := by rfl

/-- Partition of unity $H_u(q) + H_s(q) = 1$. -/
theorem heavisideUnsat_add_heavisideSat (q : ℝ) :
    heavisideUnsat q + heavisideSat q = 1 := by
  rw [heavisideUnsat_apply, heavisideSat_apply]
  by_cases h : q < 0
  · simp [h, not_le_of_gt h]
  · simp [h, not_lt.mp h]

/-- Equivalence between the Heaviside flux $\frac{1}{2}(M + \partial_3 p) H_u + (\partial_3 p) H_s$
and $\partial_3 p + \frac{1}{2}\min_0(M - \partial_3 p)$ when
$H_u = \mathbf{1}(M - \partial_3 p < 0)$ and $H_s = 1 - H_u$. -/
theorem heaviside_flux_eq_add_half_min0 (m dp : ℝ) :
    (1 / 2 : ℝ) * (m + dp) * heavisideUnsat (m - dp) + dp * heavisideSat (m - dp) =
      dp + (1 / 2 : ℝ) * min0 (m - dp) := by
  rw [heavisideUnsat_apply, heavisideSat_apply, min0_apply]
  by_cases h : m - dp < 0
  · simp [h, not_le_of_gt h, min_eq_left h.le]; ring
  · have hle : 0 ≤ m - dp := not_lt.mp h
    simp [h, hle]

/-- A standard mollifier on $\mathbb{R}$: smooth, nonnegative, supported in $(-1, 1)$, and
$\int_\mathbb{R} \varphi = 1$. -/
def IsStandardMollifier (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ Function.support φ ⊆ Ioo (-1) 1 ∧ ∫ x, φ x = 1

/-- Definitional unfolding of `IsStandardMollifier`. -/
theorem isStandardMollifier_def (φ : ℝ → ℝ) :
    IsStandardMollifier φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
        Function.support φ ⊆ Ioo (-1) 1 ∧ ∫ x, φ x = 1 := by rfl

/-- Unfolding lemma for `IsStandardMollifier`. -/
@[simp]
theorem isStandardMollifier_iff (φ : ℝ → ℝ) :
    IsStandardMollifier φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
        Function.support φ ⊆ Ioo (-1) 1 ∧ ∫ x, φ x = 1 := by rfl

/-- A centered standard mollifier satisfies $\int_\mathbb{R} y \varphi(y)\,dy = 0$. -/
def IsCenteredMollifier (φ : ℝ → ℝ) : Prop :=
  IsStandardMollifier φ ∧ ∫ y, y * φ y = 0

/-- Definitional unfolding of `IsCenteredMollifier`. -/
theorem isCenteredMollifier_def (φ : ℝ → ℝ) :
    IsCenteredMollifier φ ↔ IsStandardMollifier φ ∧ ∫ y, y * φ y = 0 := by rfl

/-- Unfolding lemma for `IsCenteredMollifier`. -/
@[simp]
theorem isCenteredMollifier_iff (φ : ℝ → ℝ) :
    IsCenteredMollifier φ ↔ IsStandardMollifier φ ∧ ∫ y, y * φ y = 0 := by rfl

/-- Scaled mollifier $\varphi_\varepsilon(x) := \varepsilon^{-1} \varphi(x / \varepsilon)$. -/
def mollifierScale (φ : ℝ → ℝ) (ε x : ℝ) : ℝ := ε⁻¹ * φ (x / ε)

/-- Definitional unfolding of `mollifierScale`. -/
theorem mollifierScale_def (φ : ℝ → ℝ) (ε : ℝ) :
    mollifierScale φ ε = fun x ↦ ε⁻¹ * φ (x / ε) := by rfl

/-- Pointwise evaluation of `mollifierScale`. -/
@[simp]
theorem mollifierScale_apply (φ : ℝ → ℝ) (ε x : ℝ) :
    mollifierScale φ ε x = ε⁻¹ * φ (x / ε) := by rfl

end Papers.arxiv_2301_07611
