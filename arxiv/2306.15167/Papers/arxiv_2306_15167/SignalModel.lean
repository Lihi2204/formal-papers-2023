module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng-Yang Yu, Mingjie Shao, Wei-Kun Chen,
   Ya-Feng Liu, Wing-Kin Ma, "An Efficient Global Algorithm for One-Bit Maximum-Likelihood MIMO
   Detection", arXiv:2306.15167 (v1), https://arxiv.org/abs/2306.15167v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15167/README.md.
-/

public import PaperLib.Probability.Distributions.StdNormal.Basic
public import PaperLib.Probability.GaussianTail.LogConcavity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Fintype.Pi

/-!
# One-Bit Uplink MIMO Signal Model and Maximum-Likelihood Detection

This module formalizes Section II (and the SNR definition of Section IV) of `arXiv:2306.15167v1`,
covering the complex multiuser uplink one-bit MIMO transmission model, componentwise one-bit
quantization, the Quadrature Phase Shift Keying (QPSK) constellation, the real-valued block-matrix
and complex-Gaussian noise conversion on canonical `TauCeti` carriers (`TauCeti.complexToRealPi`,
`Matrix.realify`, `TauCeti.Probability.properComplexGaussianMeasure`), the probabilistic derivation
of the maximum-likelihood (ML) negative log-likelihood objective via
`ProbabilityTheory.stdNormalCDF`, global ML optimality, and the counterexample for the missing
factor `1 / 2` in the source's Gaussian density/CDF exponent.

## Main declarations

- `Papers.arxiv_2306_15167.oneBitSgn`, `Papers.arxiv_2306_15167.vecSgn`,
  `Papers.arxiv_2306_15167.complexQuantizer`,
  `Papers.arxiv_2306_15167.vecComplexQuantizer`:
  scalar and vector real and complex one-bit quantization operators.
- `Papers.arxiv_2306_15167.IsQpskSymbol`, `Papers.arxiv_2306_15167.IsQpskVec`,
  `Papers.arxiv_2306_15167.IsSignVec`, `Papers.arxiv_2306_15167.signVecFinset`,
  `Papers.arxiv_2306_15167.card_signVecFinset`:
  QPSK constellation predicates, binary sign-vector predicates, and the finite hypercube
  $\{-1, 1\}^K$ of cardinality $2^K$.
- `Papers.arxiv_2306_15167.realify_mulVec_complexToRealPi`,
  `Papers.arxiv_2306_15167.complexToRealPi_unquantized_signal`,
  `Papers.arxiv_2306_15167.complexToRealPi_quantized_signal`,
  `Papers.arxiv_2306_15167.isSignVec_complexToRealPi_iff`,
  `Papers.arxiv_2306_15167.sum_sq_complexToRealPi`,
  `Papers.arxiv_2306_15167.complexSNR`, `Papers.arxiv_2306_15167.realSNR`,
  `Papers.arxiv_2306_15167.realSNR_complexToRealPi_eq`,
  `Papers.arxiv_2306_15167.map_complexToRealEuclidean_complexGaussianNoise`:
  exact algebraic, quantization, constellation, $\ell^2$-norm, SNR, and complex-to-real Gaussian
  noise equivalences between the complex uplink model and its real-valued representation.
- `Papers.arxiv_2306_15167.prob_oneBitSgn_add_gaussianReal`,
  `Papers.arxiv_2306_15167.neg_log_prod_likelihood_eq_mlObjective`,
  `Papers.arxiv_2306_15167.negLogStdNormalCDF`, `Papers.arxiv_2306_15167.antennaLoss`,
  `Papers.arxiv_2306_15167.mlObjective`, `Papers.arxiv_2306_15167.IsMLOptimal`,
  `Papers.arxiv_2306_15167.exists_isMLOptimal`:
  Gaussian one-bit observation likelihood, per-antenna negative log-likelihood $g_i(\bx)$, overall
  ML objective $f(\bx)$, global ML optimality, and existence of an ML detector on $\{-1, 1\}^K$.
- `Papers.arxiv_2306_15167.unscaledGaussianKernel_integral_ne_one`,
  `Papers.arxiv_2306_15167.unscaledGaussianKernel_ne_stdNormalPDF`:
  counterexamples documenting the omitted factor `1 / 2` in the Gaussian exponent written in
  Section II and Section III-A of `arXiv:2306.15167v1`.

## Source correspondence

- `OneBitMIMO_SPAWC_revision.tex` (`arXiv:2306.15167v1`):
  - `\label{eq:model}` (lines 258–279): `oneBitSgn`, `vecSgn`, `complexQuantizer`,
    `vecComplexQuantizer`, `IsQpskSymbol`, `IsQpskVec`.
  - `\label{eq:model_real}` (lines 280–311): `IsSignVec`, `signVecFinset`, `card_signVecFinset`,
    `realify_mulVec_complexToRealPi`, `complexToRealPi_unquantized_signal`,
    `complexToRealPi_quantized_signal`, `isSignVec_complexToRealPi_iff`, `sum_sq_complexToRealPi`,
    `map_complexToRealEuclidean_complexGaussianNoise`.
  - `\label{eq:ML}` (lines 313–330, 349, 359): `prob_oneBitSgn_add_gaussianReal`,
    `neg_log_prod_likelihood_eq_mlObjective`, `negLogStdNormalCDF`, `antennaLoss`, `mlObjective`,
    `mlObjective_eq_neg_sum_log`, `IsMLOptimal`, `exists_isMLOptimal`.
  - Section IV SNR definition (line 626): `complexSNR`, `realSNR`, `realSNR_complexToRealPi_eq`.

## Formalization Notes

- `OneBitMIMO_SPAWC_revision.tex` (lines 317 and 359, `arXiv:2306.15167v1`): the paper writes
  $\Phi(z) = \int_{-\infty}^z (2\pi)^{-1/2} e^{-t^2}\,\mathrm{d}t$ and
  $\phi(t) = (2\pi)^{-1/2} e^{-t^2}$ while identifying them as the standard Gaussian CDF and PDF.
  The omitted factor $1/2$ in the exponent yields total integral $1/\sqrt{2} \neq 1$
  (`unscaledGaussianKernel_integral_ne_one`, `unscaledGaussianKernel_ne_stdNormalPDF`). This
  formalization uses the canonical standard Gaussian PDF `ProbabilityTheory.stdNormalPDF` and CDF
  `ProbabilityTheory.stdNormalCDF`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2306_15167

/-! ### 1. One-bit quantization and QPSK / sign-vector constellations -/

/-- The scalar one-bit quantization function $\mathrm{sgn}(x)$, taking value $1$ for $x \ge 0$ and
$-1$ for $x < 0$. -/
def oneBitSgn (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Defining formula for `oneBitSgn`. -/
theorem oneBitSgn_def (x : ℝ) : oneBitSgn x = if 0 ≤ x then 1 else -1 := by
  rfl

@[simp, grind =]
theorem oneBitSgn_of_nonneg {x : ℝ} (hx : 0 ≤ x) : oneBitSgn x = 1 := by
  simp [oneBitSgn_def, hx]

@[simp, grind =]
theorem oneBitSgn_of_neg {x : ℝ} (hx : x < 0) : oneBitSgn x = -1 := by
  simp [oneBitSgn_def, not_le.mpr hx]

/-- At the origin, the one-bit quantization function evaluates to $1$. -/
theorem oneBitSgn_zero : oneBitSgn 0 = 1 :=
  oneBitSgn_of_nonneg le_rfl

/-- Every output of `oneBitSgn` is either $-1$ or $1$. -/
theorem oneBitSgn_eq_neg_one_or_one (x : ℝ) : oneBitSgn x = -1 ∨ oneBitSgn x = 1 := by
  by_cases hx : 0 ≤ x
  · exact Or.inr (oneBitSgn_of_nonneg hx)
  · exact Or.inl (oneBitSgn_of_neg (not_le.mp hx))

@[simp, grind =]
theorem oneBitSgn_eq_one_iff (x : ℝ) : oneBitSgn x = 1 ↔ 0 ≤ x := by
  rw [oneBitSgn_def]
  split_ifs with hx
  · exact iff_of_true rfl hx
  · exact iff_of_false (by norm_num) hx

@[simp, grind =]
theorem oneBitSgn_eq_neg_one_iff (x : ℝ) : oneBitSgn x = -1 ↔ x < 0 := by
  rw [oneBitSgn_def]
  split_ifs with hx
  · exact iff_of_false (by norm_num) (not_lt.mpr hx)
  · exact iff_of_true rfl (not_le.mp hx)

@[simp, grind =]
theorem oneBitSgn_mul_self (x : ℝ) : oneBitSgn x * oneBitSgn x = 1 := by
  rcases oneBitSgn_eq_neg_one_or_one x with h | h <;> simp [h]

@[simp, grind =]
theorem oneBitSgn_sq (x : ℝ) : oneBitSgn x ^ 2 = 1 := by
  rw [sq, oneBitSgn_mul_self]

@[simp, grind =]
theorem abs_oneBitSgn (x : ℝ) : |oneBitSgn x| = 1 := by
  rcases oneBitSgn_eq_neg_one_or_one x with h | h <;> simp [h]

/-- Componentwise one-bit quantization of a real vector. -/
def vecSgn {ι : Type*} (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ oneBitSgn (y i)

/-- Defining formula for `vecSgn`. -/
theorem vecSgn_def {ι : Type*} (y : ι → ℝ) : vecSgn y = fun i ↦ oneBitSgn (y i) := by
  rfl

@[simp, grind =]
theorem vecSgn_apply {ι : Type*} (y : ι → ℝ) (i : ι) : vecSgn y i = oneBitSgn (y i) := by
  rfl

/-- Complex one-bit quantizer
$\mathcal{Q}(z) = \mathrm{sgn}(\Re(z)) + \mathfrak{j}\,\mathrm{sgn}(\Im(z))$
operating independently on the real and imaginary parts of $z \in \mathbb{C}$. -/
def complexQuantizer (z : ℂ) : ℂ :=
  ⟨oneBitSgn z.re, oneBitSgn z.im⟩

/-- Defining formula for `complexQuantizer`. -/
theorem complexQuantizer_def (z : ℂ) :
    complexQuantizer z = ⟨oneBitSgn z.re, oneBitSgn z.im⟩ := by
  rfl

@[simp, grind =]
theorem complexQuantizer_re (z : ℂ) : (complexQuantizer z).re = oneBitSgn z.re := by
  rfl

@[simp, grind =]
theorem complexQuantizer_im (z : ℂ) : (complexQuantizer z).im = oneBitSgn z.im := by
  rfl

/-- Decomposition $\mathcal{Q}(z) = \mathrm{sgn}(\Re(z)) + \mathfrak{j}\,\mathrm{sgn}(\Im(z))$ in
$\mathbb{C}$. -/
theorem complexQuantizer_eq_add_mul_I (z : ℂ) :
    complexQuantizer z = (oneBitSgn z.re : ℂ) + Complex.I * (oneBitSgn z.im : ℂ) := by
  apply Complex.ext <;> simp

/-- Componentwise complex one-bit quantizer acting on a complex vector. -/
def vecComplexQuantizer {ι : Type*} (y : ι → ℂ) : ι → ℂ :=
  fun i ↦ complexQuantizer (y i)

/-- Defining formula for `vecComplexQuantizer`. -/
theorem vecComplexQuantizer_def {ι : Type*} (y : ι → ℂ) :
    vecComplexQuantizer y = fun i ↦ complexQuantizer (y i) := by
  rfl

@[simp, grind =]
theorem vecComplexQuantizer_apply {ι : Type*} (y : ι → ℂ) (i : ι) :
    vecComplexQuantizer y i = complexQuantizer (y i) := by
  rfl

/-- Predicate characterizing the Quadrature Phase Shift Keying (QPSK) constellation
$\{\pm 1 \pm \mathfrak{j}\} \subseteq \mathbb{C}$. -/
def IsQpskSymbol (z : ℂ) : Prop :=
  (z.re = -1 ∨ z.re = 1) ∧ (z.im = -1 ∨ z.im = 1)

/-- Defining formula for `IsQpskSymbol`. -/
theorem isQpskSymbol_def (z : ℂ) :
    IsQpskSymbol z = ((z.re = -1 ∨ z.re = 1) ∧ (z.im = -1 ∨ z.im = 1)) := by
  rfl

@[simp, grind =]
theorem isQpskSymbol_iff (z : ℂ) :
    IsQpskSymbol z ↔ (z.re = -1 ∨ z.re = 1) ∧ (z.im = -1 ∨ z.im = 1) := by
  rfl

/-- The complex one-bit quantizer $\mathcal{Q}(z)$ always takes values in the QPSK constellation
$\{\pm 1 \pm \mathfrak{j}\}$. -/
theorem complexQuantizer_isQpskSymbol (z : ℂ) : IsQpskSymbol (complexQuantizer z) :=
  ⟨oneBitSgn_eq_neg_one_or_one z.re, oneBitSgn_eq_neg_one_or_one z.im⟩

/-- Predicate stating that every coordinate of a complex vector belongs to the QPSK constellation
$\{\pm 1 \pm \mathfrak{j}\}$. -/
def IsQpskVec {ι : Type*} (x : ι → ℂ) : Prop :=
  ∀ i : ι, IsQpskSymbol (x i)

/-- Defining formula for `IsQpskVec`. -/
theorem isQpskVec_def {ι : Type*} (x : ι → ℂ) : IsQpskVec x = ∀ i : ι, IsQpskSymbol (x i) := by
  rfl

@[simp, grind =]
theorem isQpskVec_iff {ι : Type*} {x : ι → ℂ} : IsQpskVec x ↔ ∀ i : ι, IsQpskSymbol (x i) := by
  rfl

/-- Componentwise complex one-bit quantization always produces a QPSK vector. -/
theorem vecComplexQuantizer_isQpskVec {ι : Type*} (y : ι → ℂ) :
    IsQpskVec (vecComplexQuantizer y) :=
  fun i ↦ complexQuantizer_isQpskSymbol (y i)

/-- Predicate stating that a real vector lies in the binary sign hypercube $\{-1, 1\}^\iota$. -/
def IsSignVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ i : ι, x i = -1 ∨ x i = 1

/-- Defining formula for `IsSignVec`. -/
theorem isSignVec_def {ι : Type*} (x : ι → ℝ) : IsSignVec x = ∀ i : ι, x i = -1 ∨ x i = 1 := by
  rfl

@[simp, grind =]
theorem isSignVec_iff {ι : Type*} {x : ι → ℝ} : IsSignVec x ↔ ∀ i : ι, x i = -1 ∨ x i = 1 := by
  rfl

/-- Componentwise real one-bit quantization always produces a binary sign vector in
$\{-1, 1\}^\iota$. -/
theorem vecSgn_isSignVec {ι : Type*} (y : ι → ℝ) : IsSignVec (vecSgn y) :=
  fun i ↦ oneBitSgn_eq_neg_one_or_one (y i)

/-- For a binary sign vector $x \in \{-1, 1\}^\iota$, every coordinate satisfies $x_i^2 = 1$. -/
theorem IsSignVec.sq_eq_one {ι : Type*} {x : ι → ℝ} (hx : IsSignVec x) (i : ι) :
    x i ^ 2 = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- For a binary sign vector $x \in \{-1, 1\}^\iota$, every coordinate lies in $[-1, 1]$. -/
theorem IsSignVec.mem_Icc {ι : Type*} {x : ι → ℝ} (hx : IsSignVec x) (i : ι) :
    x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hx i with h | h <;> simp [h]

/-- A sign vector is fixed by `vecSgn`. -/
theorem IsSignVec.vecSgn_eq {ι : Type*} {x : ι → ℝ} (hx : IsSignVec x) :
    vecSgn x = x := by
  ext i
  rcases hx i with h | h <;> simp [h]

/-- The finite set of all binary sign vectors $\{-1, 1\}^K$ indexed by `Fin K`. -/
def signVecFinset (K : ℕ) : Finset (Fin K → ℝ) :=
  Fintype.piFinset fun _ : Fin K ↦ ({-1, 1} : Finset ℝ)

/-- Defining formula for `signVecFinset`. -/
theorem signVecFinset_def (K : ℕ) :
    signVecFinset K = Fintype.piFinset fun _ : Fin K ↦ ({-1, 1} : Finset ℝ) := by
  rfl

@[simp, grind =]
theorem mem_signVecFinset_iff {K : ℕ} {x : Fin K → ℝ} :
    x ∈ signVecFinset K ↔ IsSignVec x := by
  simp [signVecFinset_def, Fintype.mem_piFinset]

/-- The binary sign-vector constellation $\{-1, 1\}^K$ has cardinality $2^K$. -/
@[simp, grind =]
theorem card_signVecFinset (K : ℕ) : (signVecFinset K).card = 2 ^ K := by
  have hpair : ({-1, 1} : Finset ℝ).card = 2 := by
    rw [Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1)]
  simp [signVecFinset_def, Fintype.card_piFinset, hpair]

/-- The constant all-ones vector belongs to $\{-1, 1\}^K$. -/
theorem const_one_mem_signVecFinset (K : ℕ) :
    (fun _ : Fin K ↦ (1 : ℝ)) ∈ signVecFinset K := by
  rw [mem_signVecFinset_iff]
  exact fun _ ↦ Or.inr rfl

/-- The binary sign-vector constellation $\{-1, 1\}^K$ is nonempty for every $K \in \mathbb{N}$. -/
theorem nonempty_signVecFinset (K : ℕ) : (signVecFinset K).Nonempty :=
  ⟨fun _ ↦ 1, const_one_mem_signVecFinset K⟩

/-! ### 2. Complex-to-real signal model conversion on canonical `TauCeti` carriers -/

/-- Stacking the real and imaginary parts via `TauCeti.complexToRealPi` yields a binary sign
vector in $\{-1, 1\}^{\iota \oplus \iota}$ if and only if $\tilde{\bx}$ is a QPSK vector in
$\{\pm 1 \pm \mathfrak{j}\}^\iota$. -/
theorem isSignVec_complexToRealPi_iff {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    IsSignVec (complexToRealPi ι x) ↔ IsQpskVec x := by
  simp only [isSignVec_iff, isQpskVec_iff, isQpskSymbol_iff, Sum.forall,
    complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr, forall_and]

/-- Real-valued block matrix-vector multiplication via `Matrix.realify` commutes with
`TauCeti.complexToRealPi`:
$\bH\,\bx = [\Re(\tilde{\bH}\tilde{\bx}); \Im(\tilde{\bH}\tilde{\bx})]$. -/
theorem realify_mulVec_complexToRealPi {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) (x : n → ℂ) :
    H.realify.mulVec (complexToRealPi n x) = complexToRealPi m (H.mulVec x) := by
  ext (i | i)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
      Matrix.realify_apply_inl_inr, complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr,
      RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_sum, Complex.mul_re, neg_mul,
      ← Finset.sum_add_distrib, sub_eq_add_neg]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.realify_apply_inr_inl,
      Matrix.realify_apply_inr_inr, complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr,
      RCLike.re_to_complex, RCLike.im_to_complex, Complex.im_sum, Complex.mul_im,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Equivalence of the unquantized complex signal model
$\tilde{\by} = \tilde{\bH}\tilde{\bx} + \tilde{\bv}$ and the real-valued linear model
$\by = \bH\bx + \bv$. -/
theorem complexToRealPi_unquantized_signal {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) (x : n → ℂ) (v : m → ℂ) :
    complexToRealPi m (H.mulVec x + v) =
      H.realify.mulVec (complexToRealPi n x) + complexToRealPi m v := by
  rw [map_add, realify_mulVec_complexToRealPi]

/-- Equivalence of the complex one-bit quantizer $\tilde{\br} = \mathcal{Q}(\tilde{\by})$ and the
real componentwise one-bit quantizer $\br = \mathrm{sgn}(\by)$. -/
theorem complexToRealPi_quantized_signal {m : Type*} [Fintype m] (y : m → ℂ) :
    complexToRealPi m (vecComplexQuantizer y) = vecSgn (complexToRealPi m y) := by
  ext (i | i) <;> simp [complexToRealPi_apply]

/-- Euclidean norm preservation under `TauCeti.complexToRealPi`:
$\|\bx\|_2^2 = \sum_i ((\Re \tilde{x}_i)^2 + (\Im \tilde{x}_i)^2) = \sum_i |\tilde{x}_i|^2$. -/
theorem sum_sq_complexToRealPi {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (∑ k : ι ⊕ ι, complexToRealPi ι z k ^ 2) = ∑ i : ι, Complex.normSq (z i) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr, Complex.normSq_apply, sq]

/-- Signal-to-noise ratio $\mathrm{SNR} = \|\tilde{\bH}\tilde{\bx}\|_2^2 / \|\tilde{\bv}\|_2^2$
for the complex uplink channel (Section IV). -/
def complexSNR {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) (x : n → ℂ) (v : m → ℂ) : ℝ :=
  (∑ i : m, Complex.normSq (H.mulVec x i)) / (∑ i : m, Complex.normSq (v i))

/-- Defining formula for `complexSNR`. -/
theorem complexSNR_def {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) (x : n → ℂ) (v : m → ℂ) :
    complexSNR H x v =
      (∑ i : m, Complex.normSq (H.mulVec x i)) / (∑ i : m, Complex.normSq (v i)) := by
  rfl

/-- Signal-to-noise ratio $\|\bH \bx\|_2^2 / \|\bv\|_2^2$ for the real-valued uplink channel. -/
def realSNR {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (x : n → ℝ) (v : m → ℝ) : ℝ :=
  (∑ i : m, (H.mulVec x i) ^ 2) / (∑ i : m, (v i) ^ 2)

/-- Defining formula for `realSNR`. -/
theorem realSNR_def {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (x : n → ℝ) (v : m → ℝ) :
    realSNR H x v = (∑ i : m, (H.mulVec x i) ^ 2) / (∑ i : m, (v i) ^ 2) := by
  rfl

/-- The complex-to-real conversion preserves the signal-to-noise ratio exactly:
$\mathrm{SNR}_{\mathbb{R}}(\bH, \bx, \bv) = \mathrm{SNR}_{\mathbb{C}}(\tilde{\bH}, \tilde{\bx},
\tilde{\bv})$. -/
theorem realSNR_complexToRealPi_eq {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) (x : n → ℂ) (v : m → ℂ) :
    realSNR H.realify (complexToRealPi n x) (complexToRealPi m v) = complexSNR H x v := by
  rw [realSNR_def, complexSNR_def, realify_mulVec_complexToRealPi,
    sum_sq_complexToRealPi, sum_sq_complexToRealPi]

/-- Pushing forward circularly symmetric complex Gaussian noise
$\tilde{\bv} \sim \mathcal{CN}(\bm{0}, \tilde{\sigma}^2 \bI)$ under
`TauCeti.complexToRealEuclidean` yields real multivariate Gaussian noise
$\bv \sim \mathcal{N}(\bm{0}, (\tilde{\sigma}^2 / 2) \bI)$. -/
theorem map_complexToRealEuclidean_complexGaussianNoise {m : Type*} [Fintype m] [DecidableEq m]
    (σTilde : ℝ) :
    (properComplexGaussianMeasure (0 : m → ℂ) ((σTilde ^ 2 : ℂ) • (1 : Matrix m m ℂ))).map
      (complexToRealEuclidean m) =
      multivariateGaussian (0 : EuclideanSpace ℝ (m ⊕ m))
        ((σTilde ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)) := by
  rw [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  congr 1
  ext (i | i) (j | j)
  · simp only [complexGaussianRealCovariance_inl_inl, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Sum.inl.injEq]
    split_ifs <;> simp [← Complex.ofReal_pow]
  · simp only [complexGaussianRealCovariance_inl_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
    split_ifs <;> simp [← Complex.ofReal_pow]
  · simp only [complexGaussianRealCovariance_inr_inl, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
    split_ifs <;> simp [← Complex.ofReal_pow]
  · simp only [complexGaussianRealCovariance_inr_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Sum.inr.injEq]
    split_ifs <;> simp [← Complex.ofReal_pow]

/-! ### 3. Gaussian one-bit likelihood, per-antenna negative log-likelihood, and ML detection -/

private lemma measureReal_Ici_gaussianReal_zero (σ μ : ℝ) (hσ : 0 < σ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ici (-μ)) = stdNormalCDF (μ / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  have hsqrt : Real.sqrt (v : ℝ) = σ := by
    change Real.sqrt (σ ^ 2) = σ
    exact Real.sqrt_sq hσ.le
  have hsing : (gaussianReal 0 v) {-μ} = 0 := by
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv
    exact measure_singleton (-μ)
  have hdiff : Set.Ici (-μ) = Set.Ioi (-μ) ∪ {-μ} := by
    ext t
    simp [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Set.Ioi (-μ)) ({-μ} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]
    simp
  have hreal_eq : (gaussianReal 0 v).real (Set.Ici (-μ)) =
      (gaussianReal 0 v).real (Set.Ioi (-μ)) := by
    rw [measureReal_def, hdiff, measure_union hdisj (measurableSet_singleton _), hsing, add_zero,
      ← measureReal_def]
  change (gaussianReal 0 v).real (Set.Ici (-μ)) = stdNormalCDF (μ / σ)
  rw [hreal_eq, measureReal_Ioi_gaussianReal_eq_stdNormalCDF 0 hv (-μ), hsqrt]
  simp [sub_neg_eq_add]

private lemma measureReal_Iio_gaussianReal_zero (σ μ : ℝ) (hσ : 0 < σ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iio (-μ)) = stdNormalCDF (-μ / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  have hsqrt : Real.sqrt (v : ℝ) = σ := by
    change Real.sqrt (σ ^ 2) = σ
    exact Real.sqrt_sq hσ.le
  have hsing : (gaussianReal 0 v) {-μ} = 0 := by
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv
    exact measure_singleton (-μ)
  have hdiff : Set.Iic (-μ) = Set.Iio (-μ) ∪ {-μ} := by
    ext t
    simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Set.Iio (-μ)) ({-μ} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]
    simp
  have hreal_eq : (gaussianReal 0 v).real (Set.Iic (-μ)) =
      (gaussianReal 0 v).real (Set.Iio (-μ)) := by
    rw [measureReal_def, hdiff, measure_union hdisj (measurableSet_singleton _), hsing, add_zero,
      ← measureReal_def]
  change (gaussianReal 0 v).real (Set.Iio (-μ)) = stdNormalCDF (-μ / σ)
  rw [← hreal_eq, ← ProbabilityTheory.cdf_eq_real, cdf_gaussianReal_eq_stdNormalCDF 0 hv (-μ),
    hsqrt]
  simp

/-- Exact per-antenna one-bit observation probability under Gaussian noise
$v \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$): for any sign $r \in \{-1, 1\}$ and noiseless
output $\mu \in \mathbb{R}$,
$\mathbb{P}(\mathrm{sgn}(\mu + v) = r) = \Phi(r \mu / \sigma)$. -/
theorem prob_oneBitSgn_add_gaussianReal {σ r : ℝ} (hσ : 0 < σ) (hr : r = -1 ∨ r = 1) (μ : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {v : ℝ | oneBitSgn (μ + v) = r} =
      stdNormalCDF (r * μ / σ) := by
  rcases hr with rfl | rfl
  · have hset : {v : ℝ | oneBitSgn (μ + v) = -1} = Set.Iio (-μ) := by
      ext v
      simp only [Set.mem_ofPred_eq, oneBitSgn_eq_neg_one_iff, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_Iio_gaussianReal_zero σ μ hσ, neg_one_mul]
  · have hset : {v : ℝ | oneBitSgn (μ + v) = 1} = Set.Ici (-μ) := by
      ext v
      simp only [Set.mem_ofPred_eq, oneBitSgn_eq_one_iff, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_Ici_gaussianReal_zero σ μ hσ, one_mul]

/-- Scalar negative log-CDF function $\psi(z) = -\log \Phi(z)$ on the canonical
`ProbabilityTheory.stdNormalCDF`. -/
def negLogStdNormalCDF (z : ℝ) : ℝ :=
  -Real.log (stdNormalCDF z)

/-- Defining formula for `negLogStdNormalCDF`. -/
theorem negLogStdNormalCDF_def (z : ℝ) : negLogStdNormalCDF z = -Real.log (stdNormalCDF z) := by
  rfl

/-- Bridge identity $\Phi(z) = Q(-z)$ relating `ProbabilityTheory.stdNormalCDF` and
`ProbabilityTheory.gaussianQ`. -/
theorem stdNormalCDF_eq_gaussianQ_neg (z : ℝ) :
    stdNormalCDF z = gaussianQ (-z) := by
  rw [stdNormalCDF_def, gaussianQ_eq_cdf_neg, neg_neg]

/-- Bridge identity $-\log \Phi(z) = -\log Q(-z)$ expressing `negLogStdNormalCDF` in terms of
`ProbabilityTheory.logGaussianQ`. -/
theorem negLogStdNormalCDF_eq_neg_logGaussianQ_neg (z : ℝ) :
    negLogStdNormalCDF z = -logGaussianQ (-z) := by
  rw [negLogStdNormalCDF_def, stdNormalCDF_eq_gaussianQ_neg, logGaussianQ_def]

@[simp, grind =]
theorem negLogStdNormalCDF_zero : negLogStdNormalCDF 0 = Real.log 2 := by
  rw [negLogStdNormalCDF_eq_neg_logGaussianQ_neg, neg_zero, logGaussianQ_zero, neg_neg]

/-- Because $0 < \Phi(z) < 1$ on $\mathbb{R}$, the negative log-CDF $-\log \Phi(z)$ is strictly
positive at every real point. -/
theorem negLogStdNormalCDF_pos (z : ℝ) : 0 < negLogStdNormalCDF z := by
  rw [negLogStdNormalCDF_def, neg_pos]
  exact Real.log_neg (stdNormalCDF_pos z) (stdNormalCDF_lt_one z)

/-- The scalar negative log-CDF function $z \mapsto -\log \Phi(z)$ is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_negLogStdNormalCDF : StrictAnti negLogStdNormalCDF := by
  intro x y hxy
  rw [negLogStdNormalCDF_def, negLogStdNormalCDF_def, neg_lt_neg_iff]
  exact Real.log_lt_log (stdNormalCDF_pos x) (strictMono_stdNormalCDF hxy)

/-- Per-antenna negative log-likelihood function
$g_i(\bx) = -\log \Phi\left(\frac{r_i \bh_i^\top \bx}{\sigma}\right)$ for antenna
$i \in \{1,\ldots,N\}$, using canonical `Matrix.dotProduct` (`H i ⬝ᵥ x`) and
`ProbabilityTheory.stdNormalCDF`. -/
def antennaLoss {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) : ℝ :=
  negLogStdNormalCDF (r i * (H i ⬝ᵥ x) / σ)

/-- Defining formula for `antennaLoss`. -/
theorem antennaLoss_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) :
    antennaLoss H r σ i x = negLogStdNormalCDF (r i * (H i ⬝ᵥ x) / σ) := by
  rfl

/-- Explicit negative-logarithm formula for `antennaLoss`. -/
theorem antennaLoss_eq_neg_log {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) :
    antennaLoss H r σ i x = -Real.log (stdNormalCDF (r i * (H i ⬝ᵥ x) / σ)) := by
  rfl

/-- Every per-antenna loss term $g_i(\bx)$ is strictly positive. -/
theorem antennaLoss_pos {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) :
    0 < antennaLoss H r σ i x :=
  negLogStdNormalCDF_pos (r i * (H i ⬝ᵥ x) / σ)

/-- The one-bit MIMO maximum-likelihood negative log-likelihood objective function
$f(\bx) = \sum_{i=1}^N g_i(\bx) =
-\sum_{i=1}^N \log \Phi\left(\frac{r_i \bh_i^\top \bx}{\sigma}\right)$. -/
def mlObjective {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) : ℝ :=
  ∑ i : Fin N, antennaLoss H r σ i x

/-- Defining formula for `mlObjective`. -/
theorem mlObjective_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) :
    mlObjective H r σ x = ∑ i : Fin N, antennaLoss H r σ i x := by
  rfl

/-- Representation of `mlObjective` as $-\sum_{i=1}^N \log \Phi(r_i \bh_i^\top \bx / \sigma)$. -/
theorem mlObjective_eq_neg_sum_log {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) (x : Fin K → ℝ) :
    mlObjective H r σ x =
      -∑ i : Fin N, Real.log (stdNormalCDF (r i * (H i ⬝ᵥ x) / σ)) := by
  simp only [mlObjective_def, antennaLoss_eq_neg_log, Finset.sum_neg_distrib]

/-- Under independent Gaussian noise $v_i \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$) across
antennas $i = 1, \dots, N$ and binary observation $\br \in \{-1, 1\}^N$, the negative
log-likelihood $-\log \prod_{i=1}^N \mathbb{P}(\mathrm{sgn}(\bh_i^\top \bx + v_i) = r_i)$ equals
`mlObjective H r σ x`. -/
theorem neg_log_prod_likelihood_eq_mlObjective {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) {r : Fin N → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hr : IsSignVec r) (x : Fin K → ℝ) :
    -Real.log (∏ i : Fin N,
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {v : ℝ | oneBitSgn (H i ⬝ᵥ x + v) = r i}) =
      mlObjective H r σ x := by
  have hterm : ∀ i : Fin N,
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {v : ℝ | oneBitSgn (H i ⬝ᵥ x + v) = r i} =
        stdNormalCDF (r i * (H i ⬝ᵥ x) / σ) :=
    fun i ↦ prob_oneBitSgn_add_gaussianReal hσ (hr i) (H i ⬝ᵥ x)
  simp_rw [hterm]
  rw [Real.log_prod (fun i _ ↦ stdNormalCDF_ne_zero _), mlObjective_eq_neg_sum_log]

/-- The negative log-likelihood objective $f(\bx)$ is nonnegative for every
$\bx \in \mathbb{R}^K$. -/
theorem mlObjective_nonneg {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) :
    0 ≤ mlObjective H r σ x :=
  Finset.sum_nonneg fun i _ ↦ (antennaLoss_pos H r σ i x).le

/-- Global optimality predicate for the one-bit maximum-likelihood MIMO detection problem
$\min_{\bx \in \{-1, 1\}^K} f(\bx)$. -/
def IsMLOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) : Prop :=
  IsSignVec xStar ∧ ∀ x : Fin K → ℝ, IsSignVec x → mlObjective H r σ xStar ≤ mlObjective H r σ x

/-- Defining formula for `IsMLOptimal`. -/
theorem isMLOptimal_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) :
    IsMLOptimal H r σ xStar =
      (IsSignVec xStar ∧
        ∀ x : Fin K → ℝ, IsSignVec x → mlObjective H r σ xStar ≤ mlObjective H r σ x) := by
  rfl

@[simp, grind =]
theorem isMLOptimal_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {xStar : Fin K → ℝ} :
    IsMLOptimal H r σ xStar ↔
      IsSignVec xStar ∧
        ∀ x : Fin K → ℝ, IsSignVec x → mlObjective H r σ xStar ≤ mlObjective H r σ x := by
  rfl

/-- Because $\{-1, 1\}^K$ is finite and nonempty, the one-bit ML MIMO detection problem always
admits a global optimal solution $\bx^\star \in \{-1, 1\}^K$. -/
theorem exists_isMLOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) :
    ∃ xStar : Fin K → ℝ, IsMLOptimal H r σ xStar := by
  obtain ⟨xStar, hxMem, hxMin⟩ :=
    Finset.exists_min_image (signVecFinset K) (mlObjective H r σ) (nonempty_signVecFinset K)
  exact ⟨xStar, mem_signVecFinset_iff.mp hxMem,
    fun x hx ↦ hxMin x (mem_signVecFinset_iff.mpr hx)⟩

/-- Any two global optimal solutions of the one-bit ML MIMO detection problem achieve the exact
same optimal negative log-likelihood objective value. -/
theorem IsMLOptimal.mlObjective_eq {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ}
    {σ : ℝ} {x₁ x₂ : Fin K → ℝ}
    (h₁ : IsMLOptimal H r σ x₁) (h₂ : IsMLOptimal H r σ x₂) :
    mlObjective H r σ x₁ = mlObjective H r σ x₂ :=
  le_antisymm (h₁.2 x₂ h₂.1) (h₂.2 x₁ h₁.1)

/-! ### 4. Source erratum counterexample: omitted factor `1 / 2` in Gaussian exponent -/

/-- Counterexample for the literal Gaussian density formula $(2\pi)^{-1/2} e^{-t^2}$ written in
`OneBitMIMO_SPAWC_revision.tex` (lines 317 and 359, `arXiv:2306.15167v1`): its integral over
$\mathbb{R}$ equals $2^{-1/2} \neq 1$, so it is not a probability density function. -/
theorem unscaledGaussianKernel_integral_ne_one :
    (∫ t : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2)) = (Real.sqrt 2)⁻¹ ∧
      (∫ t : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2)) ≠ 1 := by
  have hint : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have heq : (∫ t : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2)) = (Real.sqrt 2)⁻¹ := by
    rw [integral_const_mul, hint, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv,
      mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos), mul_one]
  refine ⟨heq, ?_⟩
  rw [heq]
  intro h1
  have hsq : Real.sqrt 2 = 1 := by
    have := congrArg (·⁻¹) h1
    simp at this
  have h2 : (2 : ℝ) = 1 := by
    have := congrArg (· ^ 2) hsq
    simp at this
  norm_num at h2

/-- At $t = 1$, the literal formula $(2\pi)^{-1/2} e^{-t^2}$ written in
`OneBitMIMO_SPAWC_revision.tex` (line 359, `arXiv:2306.15167v1`) differs from the true standard
Gaussian probability density `ProbabilityTheory.stdNormalPDF 1`. -/
theorem unscaledGaussianKernel_ne_stdNormalPDF :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) ^ 2) ≠ stdNormalPDF 1 := by
  rw [stdNormalPDF_eq]
  intro h
  have hpos : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (mul_pos (by norm_num) Real.pi_pos))
  have hexp : Real.exp (-(1 : ℝ) ^ 2) = Real.exp (-(1 : ℝ) ^ 2 / 2) := mul_left_cancel₀ hpos h
  have harg := Real.exp_injective hexp
  norm_num at harg

end Papers.arxiv_2306_15167

end
