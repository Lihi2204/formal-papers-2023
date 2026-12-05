module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2312_04183.SystemModel
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Constellation, Uplink Data Transmission, Conventional Receivers, and Gaussian Channel Laws

This module formalizes the normalized 16-QAM transmit constellation and its three amplitude shells,
the unquantized and 1-bit quantized uplink data signals, the conventional MRC, ZF, and MMSE linear
receivers from Sections II-B and III-A, and the canonical proper complex Gaussian laws for the
correlated Rayleigh channel, pilot AWGN, and data AWGN from
Amin Radbord, Italo Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with
1-Bit ADCs: Analysis and Joint Detection"* (`arXiv:2312.04183v3`).

## Main declarations

* `Papers.«arxiv-2312.04183».qam16Point`, `Papers.«arxiv-2312.04183».qam16Shell1`,
  `Papers.«arxiv-2312.04183».qam16Shell2`, `Papers.«arxiv-2312.04183».qam16Shell3`,
  `Papers.«arxiv-2312.04183».qam16Constellation`,
  `Papers.«arxiv-2312.04183».avgEnergy_qam16Constellation`: normalized 16-QAM constellation
  $\mathcal{S} = \mathcal{S}^{(1)} \cup \mathcal{S}^{(2)} \cup \mathcal{S}^{(3)}$, shell
  cardinalities, and unit average symbol energy $\frac{1}{16}\sum_{s \in \mathcal{S}} |s|^2 = 1$.
* `Papers.«arxiv-2312.04183».receivedDataVec`, `Papers.«arxiv-2312.04183».quantizedDataVec`,
  `Papers.«arxiv-2312.04183».softEstimatedVec`, `Papers.«arxiv-2312.04183».softEstimatedUE`:
  unquantized data vector $\mathbf{y} = \sqrt{\rho}\,\mathbf{H}\mathbf{x} + \mathbf{z}$, 1-bit
  quantized data vector $\mathbf{r} = Q(\mathbf{y})$, and linear combining soft estimates
  $\hat{\mathbf{x}} = \mathbf{V}^{\mathrm{H}}\mathbf{r}$.
* `Papers.«arxiv-2312.04183».mrcReceiver`, `Papers.«arxiv-2312.04183».zfReceiver`,
  `Papers.«arxiv-2312.04183».mmseReceiver`: conventional MRC, ZF, and MMSE receiver matrices.
* `Papers.«arxiv-2312.04183».channelLaw`, `Papers.«arxiv-2312.04183».pilotNoiseLaw`,
  `Papers.«arxiv-2312.04183».dataNoiseLaw`, `Papers.«arxiv-2312.04183».channelNoiseLaw`:
  proper complex Gaussian distributions $\mathcal{CN}(\mathbf{0}, \mathbf{C}_{\mathbf{h}})$,
  $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{M\tau})$, $\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$, and
  their joint independent product law, together with `CFC.sqrt` channel whitening, block-sum
  factorization, real/imaginary coordinate laws, and unquantized second-moment identities.

## Source correspondence

* Section II-B, Eqs. `\eqref{eq:y}`, `\eqref{eq:r}`, `\eqref{eq:x_hat}`, `\eqref{eq:V_MRC}`,
  `\eqref{eq:V_ZF}`, `\eqref{eq:V_MMSE}` (`\label{sec:SM_B}`):
  `qam16Point`, `qam16Constellation`, `avgEnergy_qam16Constellation`, `receivedDataVec`,
  `quantizedDataVec`, `softEstimatedVec`, `softEstimatedUE`, `mrcReceiver`, `zfReceiver`,
  `mmseReceiver`.
* Section II & II-A (`\label{sec:Sys}`, `\label{sec:SM_A}`) and Section III-A (`\label{sec:Ex_A}`):
  `qam16Shell1`, `qam16Shell2`, `qam16Shell3`, `channelLaw`, `pilotNoiseLaw`, `dataNoiseLaw`,
  `channelNoiseLaw`, `map_channelBlockSqrt_properComplexGaussianMeasure`,
  `map_coord_properComplexGaussianMeasure_one`, `map_pair_coord_properComplexGaussianMeasure_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real ComplexOrder MatrixOrder NNReal
open Matrix Complex Real MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Normalized 16-QAM Constellation and Amplitude Shells -/

/-- A point $\frac{1}{\sqrt{10}}(a + j b)$ in the normalized 16-QAM constellation. -/
def qam16Point (a b : ℝ) : ℂ := ((1 / √10 : ℝ) : ℂ) * ⟨a, b⟩

/-- Unfolding lemma for `qam16Point`. -/
theorem qam16Point_def (a b : ℝ) : qam16Point a b = ((1 / √10 : ℝ) : ℂ) * ⟨a, b⟩ := (rfl)

@[simp]
theorem qam16Point_re (a b : ℝ) : (qam16Point a b).re = 1 / √10 * a := by
  rw [qam16Point_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

@[simp]
theorem qam16Point_im (a b : ℝ) : (qam16Point a b).im = 1 / √10 * b := by
  rw [qam16Point_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma qam16Point_inj {a₁ b₁ a₂ b₂ : ℝ} (h : qam16Point a₁ b₁ = qam16Point a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h10 : (1 / √10 : ℝ) ≠ 0 := by positivity
  have hre : 1 / √10 * a₁ = 1 / √10 * a₂ := by
    simpa [qam16Point_re] using congr_arg Complex.re h
  have him : 1 / √10 * b₁ = 1 / √10 * b₂ := by
    simpa [qam16Point_im] using congr_arg Complex.im h
  exact ⟨mul_left_cancel₀ h10 hre, mul_left_cancel₀ h10 him⟩

private lemma normSq_qam16Point (a b : ℝ) :
    Complex.normSq (qam16Point a b) = (a ^ 2 + b ^ 2) / 10 := by
  rw [qam16Point_def, map_mul, Complex.normSq_ofReal, Complex.normSq_mk]
  have h10 : √10 * √10 = (10 : ℝ) := Real.mul_self_sqrt (by norm_num)
  calc
    1 / √10 * (1 / √10) * (a * a + b * b) = (a ^ 2 + b ^ 2) / (√10 * √10) := by ring
    _ = (a ^ 2 + b ^ 2) / 10 := by rw [h10]

/-- Inner amplitude shell $\mathcal{S}^{(1)} = \frac{1}{\sqrt{10}}\{\pm 1 \pm j\}$ of the 16-QAM
constellation. -/
def qam16Shell1 : Finset ℂ :=
  {qam16Point 1 1, qam16Point 1 (-1), qam16Point (-1) 1, qam16Point (-1) (-1)}

/-- Unfolding lemma for `qam16Shell1`. -/
theorem qam16Shell1_def :
    qam16Shell1 =
      {qam16Point 1 1, qam16Point 1 (-1), qam16Point (-1) 1, qam16Point (-1) (-1)} := (rfl)

/-- Middle amplitude shell $\mathcal{S}^{(2)} = \frac{1}{\sqrt{10}}\{\pm 1 \pm 3j, \pm 3 \pm j\}$ of
the 16-QAM constellation. -/
def qam16Shell2 : Finset ℂ :=
  {qam16Point 1 3, qam16Point 1 (-3), qam16Point (-1) 3, qam16Point (-1) (-3),
   qam16Point 3 1, qam16Point 3 (-1), qam16Point (-3) 1, qam16Point (-3) (-1)}

/-- Unfolding lemma for `qam16Shell2`. -/
theorem qam16Shell2_def :
    qam16Shell2 =
      {qam16Point 1 3, qam16Point 1 (-3), qam16Point (-1) 3, qam16Point (-1) (-3),
       qam16Point 3 1, qam16Point 3 (-1), qam16Point (-3) 1, qam16Point (-3) (-1)} := (rfl)

/-- Outer amplitude shell $\mathcal{S}^{(3)} = \frac{1}{\sqrt{10}}\{\pm 3 \pm 3j\}$ of the 16-QAM
constellation. -/
def qam16Shell3 : Finset ℂ :=
  {qam16Point 3 3, qam16Point 3 (-3), qam16Point (-3) 3, qam16Point (-3) (-3)}

/-- Unfolding lemma for `qam16Shell3`. -/
theorem qam16Shell3_def :
    qam16Shell3 =
      {qam16Point 3 3, qam16Point 3 (-3), qam16Point (-3) 3, qam16Point (-3) (-3)} := (rfl)

/-- The normalized 16-QAM transmit constellation
$\mathcal{S} = \mathcal{S}^{(1)} \cup \mathcal{S}^{(2)} \cup \mathcal{S}^{(3)}$. -/
def qam16Constellation : Finset ℂ :=
  qam16Shell1 ∪ qam16Shell2 ∪ qam16Shell3

/-- Unfolding lemma for `qam16Constellation`. -/
theorem qam16Constellation_def :
    qam16Constellation = qam16Shell1 ∪ qam16Shell2 ∪ qam16Shell3 := (rfl)

private lemma normSq_mem_four_points {a c : ℝ} {s : ℂ}
    (hs : s ∈ ({qam16Point a a, qam16Point a (-a), qam16Point (-a) a,
      qam16Point (-a) (-a)} : Finset ℂ))
    (ha : (a ^ 2 + a ^ 2) / 10 = c) :
    Complex.normSq s = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    · rw [normSq_qam16Point]; linarith [neg_sq a, ha]

/-- Every symbol in the inner shell $\mathcal{S}^{(1)}$ has squared magnitude $\frac{1}{5}$. -/
theorem normSq_mem_qam16Shell1 {s : ℂ} (hs : s ∈ qam16Shell1) :
    Complex.normSq s = 1 / 5 := by
  rw [qam16Shell1_def] at hs
  exact normSq_mem_four_points hs (by norm_num)

/-- Every symbol in the middle shell $\mathcal{S}^{(2)}$ has squared magnitude $1$. -/
theorem normSq_mem_qam16Shell2 {s : ℂ} (hs : s ∈ qam16Shell2) :
    Complex.normSq s = 1 := by
  rw [qam16Shell2_def] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [normSq_qam16Point]; norm_num

/-- Every symbol in the outer shell $\mathcal{S}^{(3)}$ has squared magnitude $\frac{9}{5}$. -/
theorem normSq_mem_qam16Shell3 {s : ℂ} (hs : s ∈ qam16Shell3) :
    Complex.normSq s = 9 / 5 := by
  rw [qam16Shell3_def] at hs
  exact normSq_mem_four_points hs (by norm_num)

private lemma card_four_points {a : ℝ} (ha : a ≠ 0) :
    ({qam16Point a a, qam16Point a (-a), qam16Point (-a) a,
      qam16Point (-a) (-a)} : Finset ℂ).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    intro h; exact ha (by linarith [(qam16Point_inj h).2])
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact ha (by linarith [(qam16Point_inj h).1, (qam16Point_inj h).2])
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> exact ha (by linarith [(qam16Point_inj h).1, (qam16Point_inj h).2])

/-- The inner 16-QAM amplitude shell $\mathcal{S}^{(1)}$ has $4$ symbols. -/
theorem card_qam16Shell1 : qam16Shell1.card = 4 := by
  rw [qam16Shell1_def]
  exact card_four_points one_ne_zero

/-- The middle 16-QAM amplitude shell $\mathcal{S}^{(2)}$ has $8$ symbols. -/
theorem card_qam16Shell2 : qam16Shell2.card = 8 := by
  rw [qam16Shell2_def]
  repeat rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    intro h; have := qam16Point_inj h; norm_num at this
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> { have := qam16Point_inj h; norm_num at this }
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> { have := qam16Point_inj h; norm_num at this }
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> { have := qam16Point_inj h; norm_num at this }
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h) <;> { have := qam16Point_inj h; norm_num at this }
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h) <;> { have := qam16Point_inj h; norm_num at this }
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h | h) <;> { have := qam16Point_inj h; norm_num at this }

/-- The outer 16-QAM amplitude shell $\mathcal{S}^{(3)}$ has $4$ symbols. -/
theorem card_qam16Shell3 : qam16Shell3.card = 4 := by
  rw [qam16Shell3_def]
  exact card_four_points (by norm_num)

private lemma disjoint_qam16Shell1_qam16Shell2 : Disjoint qam16Shell1 qam16Shell2 := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  have h1 := normSq_mem_qam16Shell1 hs1
  have h2 := normSq_mem_qam16Shell2 hs2
  linarith

private lemma disjoint_qam16Shell12_qam16Shell3 :
    Disjoint (qam16Shell1 ∪ qam16Shell2) qam16Shell3 := by
  rw [Finset.disjoint_left]
  intro s hs12 hs3
  have h3 := normSq_mem_qam16Shell3 hs3
  rcases Finset.mem_union.mp hs12 with hs1 | hs2
  · have h1 := normSq_mem_qam16Shell1 hs1; linarith
  · have h2 := normSq_mem_qam16Shell2 hs2; linarith

/-- The 16-QAM constellation $\mathcal{S}$ has $16$ distinct symbols. -/
theorem card_qam16Constellation : qam16Constellation.card = 16 := by
  rw [qam16Constellation_def, Finset.card_union_of_disjoint disjoint_qam16Shell12_qam16Shell3,
    Finset.card_union_of_disjoint disjoint_qam16Shell1_qam16Shell2, card_qam16Shell1,
    card_qam16Shell2, card_qam16Shell3]

/-- The 16-QAM constellation $\mathcal{S}$ is nonempty. -/
theorem qam16Constellation_nonempty : qam16Constellation.Nonempty := by
  rw [← Finset.card_pos, card_qam16Constellation]
  norm_num

/-- The normalized 16-QAM constellation $\mathcal{S}$ has unit average symbol energy:
$\frac{1}{|\mathcal{S}|} \sum_{s \in \mathcal{S}} |s|^2 = 1$. -/
theorem avgEnergy_qam16Constellation :
    (1 / (qam16Constellation.card : ℝ)) *
      (∑ s ∈ qam16Constellation, Complex.normSq s) = 1 := by
  rw [card_qam16Constellation, qam16Constellation_def,
    Finset.sum_union disjoint_qam16Shell12_qam16Shell3,
    Finset.sum_union disjoint_qam16Shell1_qam16Shell2]
  have h1 : ∑ s ∈ qam16Shell1, Complex.normSq s = 4 * (1 / 5) := by
    rw [Finset.sum_congr rfl fun s hs ↦ normSq_mem_qam16Shell1 hs, Finset.sum_const,
      card_qam16Shell1]
    norm_num
  have h2 : ∑ s ∈ qam16Shell2, Complex.normSq s = 8 * 1 := by
    rw [Finset.sum_congr rfl fun s hs ↦ normSq_mem_qam16Shell2 hs, Finset.sum_const,
      card_qam16Shell2]
    norm_num
  have h3 : ∑ s ∈ qam16Shell3, Complex.normSq s = 4 * (9 / 5) := by
    rw [Finset.sum_congr rfl fun s hs ↦ normSq_mem_qam16Shell3 hs, Finset.sum_const,
      card_qam16Shell3]
    norm_num
  rw [h1, h2, h3]
  norm_num

/-! ### Uplink Data Transmission and Conventional Receivers -/

/-- Unquantized uplink received data signal
$\mathbf{y} = \sqrt{\rho}\,\mathbf{H}\mathbf{x} + \mathbf{z} \in \mathbb{C}^M$ (Eq. (8)). -/
def receivedDataVec (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (z : M_idx → ℂ) : M_idx → ℂ :=
  (√ρ : ℂ) • (H *ᵥ x) + z

/-- Unfolding lemma for `receivedDataVec`. -/
theorem receivedDataVec_def (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (z : M_idx → ℂ) :
    receivedDataVec ρ H x z = (√ρ : ℂ) • (H *ᵥ x) + z := (rfl)

@[simp]
theorem receivedDataVec_apply (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (z : M_idx → ℂ) (m : M_idx) :
    receivedDataVec ρ H x z m = (√ρ : ℂ) * (H *ᵥ x) m + z m := (rfl)

/-- Quantized uplink received data signal $\mathbf{r} = Q(\mathbf{y}) \in \mathbb{C}^M$
(Eq. (9)). -/
def quantizedDataVec (ρ : ℝ) (K : ℕ) {M_idx : Type*} (y : M_idx → ℂ) : M_idx → ℂ :=
  oneBitQuantizeVec ρ K y

/-- Unfolding lemma for `quantizedDataVec`. -/
theorem quantizedDataVec_def (ρ : ℝ) (K : ℕ) {M_idx : Type*} (y : M_idx → ℂ) :
    quantizedDataVec ρ K y = oneBitQuantizeVec ρ K y := (rfl)

@[simp]
theorem quantizedDataVec_apply (ρ : ℝ) (K : ℕ) {M_idx : Type*} (y : M_idx → ℂ) (m : M_idx) :
    quantizedDataVec ρ K y m = oneBitQuantizeScalar ρ K (y m) := by
  rw [quantizedDataVec_def, oneBitQuantizeVec_apply]

/-- Soft-estimated symbol vector $\hat{\mathbf{x}} = \mathbf{V}^{\mathrm{H}}\mathbf{r} \in
\mathbb{C}^K$ after linear combining at the BS (Eq. (10)). -/
def softEstimatedVec {M_idx K_idx : Type*} [Fintype M_idx]
    (V : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) : K_idx → ℂ :=
  Vᴴ *ᵥ r

/-- Unfolding lemma for `softEstimatedVec`. -/
theorem softEstimatedVec_def {M_idx K_idx : Type*} [Fintype M_idx]
    (V : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) :
    softEstimatedVec V r = Vᴴ *ᵥ r := (rfl)

/-- Soft-estimated symbol $\hat{x}_k = \mathbf{v}_k^{\mathrm{H}}\mathbf{r}$ of UE $k$
(Eq. (10)). -/
def softEstimatedUE {M_idx K_idx : Type*} [Fintype M_idx]
    (V : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (k : K_idx) : ℂ :=
  softEstimatedVec V r k

/-- Unfolding lemma for `softEstimatedUE`. -/
theorem softEstimatedUE_def {M_idx K_idx : Type*} [Fintype M_idx]
    (V : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (k : K_idx) :
    softEstimatedUE V r k = softEstimatedVec V r k := (rfl)

/-- The soft-estimated symbol of UE $k$ equals the Hermitian inner product
$\mathbf{v}_k^{\mathrm{H}}\mathbf{r}$ between the $k$-th column of $\mathbf{V}$ and
$\mathbf{r}$. -/
@[simp]
theorem softEstimatedUE_eq_dotProduct {M_idx K_idx : Type*} [Fintype M_idx]
    (V : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (k : K_idx) :
    softEstimatedUE V r k = star (fun m ↦ V m k) ⬝ᵥ r := (rfl)

/-- Conventional maximum ratio combining (MRC) receiver matrix
$\mathbf{V}^{(\mathrm{MRC})} = \hat{\mathbf{H}}$ (Eq. (11)). -/
def mrcReceiver {M_idx K_idx : Type*} (H_hat : Matrix M_idx K_idx ℂ) : Matrix M_idx K_idx ℂ :=
  H_hat

/-- Unfolding lemma for `mrcReceiver`. -/
theorem mrcReceiver_def {M_idx K_idx : Type*} (H_hat : Matrix M_idx K_idx ℂ) :
    mrcReceiver H_hat = H_hat := (rfl)

@[simp]
theorem mrcReceiver_apply {M_idx K_idx : Type*} (H_hat : Matrix M_idx K_idx ℂ)
    (m : M_idx) (k : K_idx) :
    mrcReceiver H_hat m k = H_hat m k := (rfl)

/-- Under the MRC receiver, the soft-estimated symbol of UE $k$ is
$\hat{x}_k^{(\mathrm{MRC})} = \hat{\mathbf{h}}_k^{\mathrm{H}}\mathbf{r}$. -/
theorem softEstimatedUE_mrcReceiver {M_idx K_idx : Type*} [Fintype M_idx]
    (H_hat : Matrix M_idx K_idx ℂ) (r : M_idx → ℂ) (k : K_idx) :
    softEstimatedUE (mrcReceiver H_hat) r k = star (fun m ↦ H_hat m k) ⬝ᵥ r := (rfl)

/-- Conventional zero-forcing (ZF) receiver matrix
$\mathbf{V}^{(\mathrm{ZF})} = \hat{\mathbf{H}}(\hat{\mathbf{H}}^{\mathrm{H}}
\hat{\mathbf{H}})^{-1}$ (Eq. (12)). -/
def zfReceiver {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx]
    (H_hat : Matrix M_idx K_idx ℂ) : Matrix M_idx K_idx ℂ :=
  H_hat * (H_hatᴴ * H_hat)⁻¹

/-- Unfolding lemma for `zfReceiver`. -/
theorem zfReceiver_def {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx]
    (H_hat : Matrix M_idx K_idx ℂ) :
    zfReceiver H_hat = H_hat * (H_hatᴴ * H_hat)⁻¹ := (rfl)

/-- Conventional minimum mean squared error (MMSE) receiver matrix
$\mathbf{V}^{(\mathrm{MMSE})} =
(\rho\,\hat{\mathbf{H}}\hat{\mathbf{H}}^{\mathrm{H}} + \mathbf{I}_M)^{-1}\hat{\mathbf{H}}$
(Eq. (13)). -/
def mmseReceiver (ρ : ℝ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H_hat : Matrix M_idx K_idx ℂ) : Matrix M_idx K_idx ℂ :=
  ((ρ : ℂ) • (H_hat * H_hatᴴ) + 1)⁻¹ * H_hat

/-- Unfolding lemma for `mmseReceiver`. -/
theorem mmseReceiver_def (ρ : ℝ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
    [DecidableEq M_idx] (H_hat : Matrix M_idx K_idx ℂ) :
    mmseReceiver ρ H_hat = ((ρ : ℂ) • (H_hat * H_hatᴴ) + 1)⁻¹ * H_hat := (rfl)

/-! ### Proper Complex Gaussian Channel and AWGN Laws -/

/-- Correlated Rayleigh fading law $\mathbf{h} \sim \mathcal{CN}(\mathbf{0}_{MK},
\mathbf{C}_{\mathbf{h}})$ on `K_idx × M_idx → ℂ`. -/
def channelLaw {K_idx M_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    Measure (K_idx × M_idx → ℂ) :=
  properComplexGaussianMeasure 0 (channelBlockCov C_h)

/-- Unfolding lemma for `channelLaw`. -/
theorem channelLaw_def {K_idx M_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    channelLaw C_h = properComplexGaussianMeasure 0 (channelBlockCov C_h) := (rfl)

instance isProbabilityMeasure_channelLaw {K_idx M_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    IsProbabilityMeasure (channelLaw C_h) := by
  rw [channelLaw_def]
  infer_instance

/-- Pilot AWGN law $\mathbf{z}_{\mathrm{p}} \sim \mathcal{CN}(\mathbf{0}_{M\tau},
\mathbf{I}_{M\tau})$ on `τ_idx × M_idx → ℂ`. -/
def pilotNoiseLaw {τ_idx M_idx : Type*} [Fintype τ_idx] [Fintype M_idx]
    [DecidableEq τ_idx] [DecidableEq M_idx] : Measure (τ_idx × M_idx → ℂ) :=
  properComplexGaussianMeasure 0 1

/-- Unfolding lemma for `pilotNoiseLaw`. -/
theorem pilotNoiseLaw_def {τ_idx M_idx : Type*} [Fintype τ_idx] [Fintype M_idx]
    [DecidableEq τ_idx] [DecidableEq M_idx] :
    (pilotNoiseLaw : Measure (τ_idx × M_idx → ℂ)) = properComplexGaussianMeasure 0 1 := (rfl)

instance isProbabilityMeasure_pilotNoiseLaw {τ_idx M_idx : Type*} [Fintype τ_idx] [Fintype M_idx]
    [DecidableEq τ_idx] [DecidableEq M_idx] :
    IsProbabilityMeasure (pilotNoiseLaw (τ_idx := τ_idx) (M_idx := M_idx)) := by
  rw [pilotNoiseLaw_def]
  infer_instance

/-- Data AWGN law $\mathbf{z} \sim \mathcal{CN}(\mathbf{0}_M, \mathbf{I}_M)$ on `M_idx → ℂ`. -/
def dataNoiseLaw {M_idx : Type*} [Fintype M_idx] [DecidableEq M_idx] : Measure (M_idx → ℂ) :=
  properComplexGaussianMeasure 0 1

/-- Unfolding lemma for `dataNoiseLaw`. -/
theorem dataNoiseLaw_def {M_idx : Type*} [Fintype M_idx] [DecidableEq M_idx] :
    (dataNoiseLaw : Measure (M_idx → ℂ)) = properComplexGaussianMeasure 0 1 := (rfl)

instance isProbabilityMeasure_dataNoiseLaw {M_idx : Type*} [Fintype M_idx] [DecidableEq M_idx] :
    IsProbabilityMeasure (dataNoiseLaw (M_idx := M_idx)) := by
  rw [dataNoiseLaw_def]
  infer_instance

/-- Joint independent probability law of the fading channel $\mathbf{h}$, pilot AWGN
$\mathbf{z}_{\mathrm{p}}$, and data AWGN $\mathbf{z}$. -/
def channelNoiseLaw {K_idx M_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    Measure ((K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ)) :=
  (channelLaw C_h).prod (pilotNoiseLaw.prod dataNoiseLaw)

/-- Unfolding lemma for `channelNoiseLaw`. -/
theorem channelNoiseLaw_def {K_idx M_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    (channelNoiseLaw C_h :
        Measure ((K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ))) =
      (channelLaw C_h).prod (pilotNoiseLaw.prod dataNoiseLaw) := (rfl)

instance isProbabilityMeasure_channelNoiseLaw {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) :
    IsProbabilityMeasure (channelNoiseLaw (τ_idx := τ_idx) C_h) := by
  rw [channelNoiseLaw_def]
  infer_instance

/-- Second-moment identity $\mathbb{E}_{\mathbf{z}}[z_n z_m^*] = \delta_{n,m}$ under
`dataNoiseLaw`. -/
theorem integral_dataNoiseLaw_mul_star {M_idx : Type*} [Fintype M_idx] [DecidableEq M_idx]
    (n m : M_idx) :
    ∫ z : M_idx → ℂ, z n * star (z m) ∂dataNoiseLaw = (1 : Matrix M_idx M_idx ℂ) n m := by
  rw [dataNoiseLaw_def]
  simpa only [Pi.zero_apply, sub_zero] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : M_idx → ℂ)
      (Matrix.PosSemidef.one (n := M_idx) (R := ℂ)) n m

/-- First-moment vanishing $\mathbb{E}_{\mathbf{z}}[z_n] = 0$ under `dataNoiseLaw`. -/
theorem integral_dataNoiseLaw_eval {M_idx : Type*} [Fintype M_idx] [DecidableEq M_idx]
    (n : M_idx) :
    ∫ z : M_idx → ℂ, z n ∂dataNoiseLaw = 0 := by
  rw [dataNoiseLaw_def]
  have hid := integral_id_properComplexGaussianMeasure (0 : M_idx → ℂ)
    (1 : Matrix M_idx M_idx ℂ)
  have hint : Integrable (fun z : M_idx → ℂ ↦ z) (properComplexGaussianMeasure 0 1) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have hproj := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj n : (M_idx → ℂ) →L[ℝ] ℂ) hint
  simpa [hid] using hproj

/-- Conditional second moment $\mathbb{E}_{\mathbf{z}}[y_n y_m^* \mid \mathbf{x}] =
[\rho\,\mathbf{H}\mathbf{x}\mathbf{x}^{\mathrm{H}}\mathbf{H}^{\mathrm{H}} + \mathbf{I}_M]_{n,m}$
under `dataNoiseLaw` for $\mathbf{y} = \sqrt{\rho}\,\mathbf{H}\mathbf{x} + \mathbf{z}$ and
$\rho \ge 0$ (Appendix C, line 700). -/
theorem integral_receivedDataVec_mul_star_dataNoiseLaw {ρ : ℝ} (hρ : 0 ≤ ρ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (n m : M_idx) :
    ∫ z : M_idx → ℂ,
        receivedDataVec ρ H x z n * star (receivedDataVec ρ H x z m) ∂dataNoiseLaw =
      (ρ : ℂ) * ((H *ᵥ x) n * star ((H *ᵥ x) m)) + (if n = m then 1 else 0) := by
  have hint_m : Integrable (fun z : M_idx → ℂ ↦ z m) dataNoiseLaw := by
    rw [dataNoiseLaw_def]
    exact (memLp_apply_properComplexGaussianMeasure 0 1 m 1 (by simp)).integrable le_rfl
  have hint_n : Integrable (fun z : M_idx → ℂ ↦ z n) dataNoiseLaw := by
    rw [dataNoiseLaw_def]
    exact (memLp_apply_properComplexGaussianMeasure 0 1 n 1 (by simp)).integrable le_rfl
  have hint_nm : Integrable (fun z : M_idx → ℂ ↦ z n * star (z m)) dataNoiseLaw := by
    rw [dataNoiseLaw_def]
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_mul_conj_sub_properComplexGaussianMeasure (0 : M_idx → ℂ) 1 n m
  set a : ℂ := (√ρ : ℂ) * (H *ᵥ x) n
  set b : ℂ := (√ρ : ℂ) * (H *ᵥ x) m
  have hexpand : ∀ z : M_idx → ℂ,
      receivedDataVec ρ H x z n * star (receivedDataVec ρ H x z m) =
        a * star b + (a * star (z m) + star b * z n) + z n * star (z m) := by
    intro z
    rw [receivedDataVec_apply, receivedDataVec_apply, star_add]
    change (a + z n) * (star b + star (z m)) = _
    ring
  simp_rw [hexpand]
  have hint_m_star : Integrable (fun z : M_idx → ℂ ↦ star (z m)) dataNoiseLaw := by
    simpa using (Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_m)
  have h1 : Integrable (fun z : M_idx → ℂ ↦ a * star (z m)) dataNoiseLaw :=
    hint_m_star.const_mul a
  have h2 : Integrable (fun z : M_idx → ℂ ↦ star b * z n) dataNoiseLaw :=
    hint_n.const_mul (star b)
  have h12 : Integrable (fun z : M_idx → ℂ ↦ a * star (z m) + star b * z n) dataNoiseLaw :=
    h1.add h2
  have h012 :
      Integrable (fun z : M_idx → ℂ ↦ a * star b + (a * star (z m) + star b * z n)) dataNoiseLaw :=
    (integrable_const _).add h12
  have hsplit :
      (∫ z : M_idx → ℂ, a * star b + (a * star (z m) + star b * z n) + z n * star (z m)
          ∂dataNoiseLaw) =
        (∫ _ : M_idx → ℂ, a * star b ∂dataNoiseLaw) +
          ((∫ z : M_idx → ℂ, a * star (z m) ∂dataNoiseLaw) +
            ∫ z : M_idx → ℂ, star b * z n ∂dataNoiseLaw) +
          ∫ z : M_idx → ℂ, z n * star (z m) ∂dataNoiseLaw := by
    calc
      (∫ z : M_idx → ℂ, a * star b + (a * star (z m) + star b * z n) + z n * star (z m)
          ∂dataNoiseLaw)
        = (∫ z : M_idx → ℂ, a * star b + (a * star (z m) + star b * z n) ∂dataNoiseLaw) +
            ∫ z : M_idx → ℂ, z n * star (z m) ∂dataNoiseLaw := integral_add h012 hint_nm
      _ = ((∫ _ : M_idx → ℂ, a * star b ∂dataNoiseLaw) +
            ∫ z : M_idx → ℂ, a * star (z m) + star b * z n ∂dataNoiseLaw) +
            ∫ z : M_idx → ℂ, z n * star (z m) ∂dataNoiseLaw := by
          rw [integral_add (integrable_const _) h12]
      _ = (∫ _ : M_idx → ℂ, a * star b ∂dataNoiseLaw) +
            ((∫ z : M_idx → ℂ, a * star (z m) ∂dataNoiseLaw) +
              ∫ z : M_idx → ℂ, star b * z n ∂dataNoiseLaw) +
            ∫ z : M_idx → ℂ, z n * star (z m) ∂dataNoiseLaw := by
          rw [integral_add h1 h2]
  have hconj_int : ∫ z : M_idx → ℂ, star (z m) ∂dataNoiseLaw = 0 := by
    simp only [Complex.star_def]
    rw [integral_conj, integral_dataNoiseLaw_eval, map_zero]
  have hza : ∫ z : M_idx → ℂ, a * star (z m) ∂dataNoiseLaw = 0 := by
    rw [integral_const_mul, hconj_int, mul_zero]
  have hzb : ∫ z : M_idx → ℂ, star b * z n ∂dataNoiseLaw = 0 := by
    rw [integral_const_mul, integral_dataNoiseLaw_eval, mul_zero]
  rw [hsplit, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    hza, hzb, add_zero, add_zero, integral_dataNoiseLaw_mul_star, Matrix.one_apply]
  have hsqrt : (√ρ : ℂ) * star (√ρ : ℂ) = (ρ : ℂ) := by
    have hst : star (√ρ : ℂ) = (√ρ : ℂ) := by simp
    rw [hst]
    exact_mod_cast Real.mul_self_sqrt hρ
  calc
    a * star b + (if n = m then (1 : ℂ) else 0)
      = ((√ρ : ℂ) * star (√ρ : ℂ)) * ((H *ᵥ x) n * star ((H *ᵥ x) m)) +
          (if n = m then 1 else 0) := by
        simp only [a, b, star_mul]
        ring
    _ = (ρ : ℂ) * ((H *ᵥ x) n * star ((H *ᵥ x) m)) + (if n = m then 1 else 0) := by
        rw [hsqrt]

/-- Second-moment identity $\mathbb{E}_{\mathbf{z}_{\mathrm{p}}}[z_{\mathrm{p}, p}
z_{\mathrm{p}, q}^*] = \delta_{p, q}$ under `pilotNoiseLaw`. -/
theorem integral_pilotNoiseLaw_mul_star {τ_idx M_idx : Type*} [Fintype τ_idx] [Fintype M_idx]
    [DecidableEq τ_idx] [DecidableEq M_idx] (p q : τ_idx × M_idx) :
    ∫ z_p : τ_idx × M_idx → ℂ, z_p p * star (z_p q) ∂pilotNoiseLaw =
      (1 : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) p q := by
  rw [pilotNoiseLaw_def]
  simpa only [Pi.zero_apply, sub_zero] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : τ_idx × M_idx → ℂ)
      (Matrix.PosSemidef.one (n := τ_idx × M_idx) (R := ℂ)) p q

/-- Second-moment identity $\mathbb{E}_{\mathbf{h}}[h_p h_q^*] = [\mathbf{C}_{\mathbf{h}}]_{p,q}$
under `channelLaw C_h` when each $\mathbf{C}_{\mathbf{h}_k}$ is positive semidefinite. -/
theorem integral_channelLaw_mul_star {K_idx M_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] {C_h : K_idx → Matrix M_idx M_idx ℂ}
    (hC : ∀ k, (C_h k).PosSemidef) (p q : K_idx × M_idx) :
    ∫ h : K_idx × M_idx → ℂ, h p * star (h q) ∂channelLaw C_h = channelBlockCov C_h p q := by
  rw [channelLaw_def]
  simpa only [Pi.zero_apply, sub_zero] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : K_idx × M_idx → ℂ)
      (posSemidef_channelBlockCov hC) p q

/-- Whitening transport (Appendix A, line 575): pushing the standard proper complex Gaussian law
$\mathcal{CN}(\mathbf{0}_{MK}, \mathbf{I}_{MK})$ forward by the block-diagonal square-root matrix
$\mathbf{C}_{\mathbf{h}}^{1/2} = \mathrm{blkdiag}(\mathbf{C}_{\mathbf{h}_1}^{1/2}, \ldots,
\mathbf{C}_{\mathbf{h}_K}^{1/2})$ yields `channelLaw C_h` when each $\mathbf{C}_{\mathbf{h}_k}$
is positive semidefinite. -/
theorem map_channelBlockSqrt_properComplexGaussianMeasure {K_idx M_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef) :
    (properComplexGaussianMeasure (0 : K_idx × M_idx → ℂ) 1).map
        (fun h_bar ↦ channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ h_bar) =
      channelLaw C_h := by
  let L : Matrix (K_idx × M_idx) (K_idx × M_idx) ℂ := channelBlockCov (fun k ↦ CFC.sqrt (C_h k))
  have hcov : L * (1 : Matrix (K_idx × M_idx) (K_idx × M_idx) ℂ) * Lᴴ = channelBlockCov C_h := by
    rw [Matrix.mul_one, show Lᴴ = channelBlockCov (fun k ↦ (CFC.sqrt (C_h k))ᴴ) from
      channelBlockCov_conjTranspose _]
    rw [channelBlockCov_mul]
    congr 1
    ext k m n
    have hh : (CFC.sqrt (C_h k))ᴴ = CFC.sqrt (C_h k) :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (C_h k))).isHermitian.eq
    rw [hh, CFC.sqrt_mul_sqrt_self (C_h k) (hC k).nonneg]
  have hmap := map_affine_properComplexGaussianMeasure (0 : K_idx × M_idx → ℂ)
    (Matrix.PosSemidef.one (n := K_idx × M_idx) (R := ℂ)) L 0
  rw [hcov, Matrix.mulVec_zero, add_zero] at hmap
  simpa [L, add_zero, channelLaw_def] using hmap

/-- Pushing the standard proper complex Gaussian on $(\alpha \oplus \beta) \to \mathbb{C}$ forward
by the block-splitting map $w \mapsto (w \circ \mathrm{inl}, w \circ \mathrm{inr})$ yields the
independent product of the two component standard proper complex Gaussian laws. -/
theorem map_sumSplit_properComplexGaussianMeasure_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    (properComplexGaussianMeasure (0 : α ⊕ β → ℂ) 1).map
        (fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) =
      (properComplexGaussianMeasure (0 : α → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : β → ℂ) 1) := by
  let μ := properComplexGaussianMeasure (0 : α ⊕ β → ℂ) 1
  let X : (α ⊕ β → ℂ) → (α → ℂ) := fun w ↦ w ∘ Sum.inl
  let Y : (α ⊕ β → ℂ) → (β → ℂ) := fun w ↦ w ∘ Sum.inr
  have hmX : Measurable X := Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)
  have hmY : Measurable Y := Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b)
  have hsubX : (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ).submatrix Sum.inl Sum.inl = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hsubY : (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ).submatrix Sum.inr Sum.inr = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hzeroX : ((0 : α ⊕ β → ℂ) ∘ Sum.inl) = 0 := rfl
  have hzeroY : ((0 : α ⊕ β → ℂ) ∘ Sum.inr) = 0 := rfl
  have hmapX : μ.map X = properComplexGaussianMeasure (0 : α → ℂ) 1 := by
    have h := map_comp_properComplexGaussianMeasure (0 : α ⊕ β → ℂ)
      (Matrix.PosSemidef.one (n := α ⊕ β) (R := ℂ)) (Sum.inl : α → α ⊕ β)
    rw [hzeroX, hsubX] at h
    exact h
  have hmapY : μ.map Y = properComplexGaussianMeasure (0 : β → ℂ) 1 := by
    have h := map_comp_properComplexGaussianMeasure (0 : α ⊕ β → ℂ)
      (Matrix.PosSemidef.one (n := α ⊕ β) (R := ℂ)) (Sum.inr : β → α ⊕ β)
    rw [hzeroY, hsubY] at h
    exact h
  let A : Matrix (α ⊕ α) ((α ⊕ β) ⊕ (α ⊕ β)) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | Sum.inl a, Sum.inl (Sum.inl a') => if a = a' then 1 else 0
      | Sum.inr a, Sum.inr (Sum.inl a') => if a = a' then 1 else 0
      | _, _ => 0
  let B : Matrix (β ⊕ β) ((α ⊕ β) ⊕ (α ⊕ β)) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | Sum.inl b, Sum.inl (Sum.inr b') => if b = b' then 1 else 0
      | Sum.inr b, Sum.inr (Sum.inr b') => if b = b' then 1 else 0
      | _, _ => 0
  have hcross : A * complexGaussianRealCovariance (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ) * Bᵀ = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [transpose_apply]
    by_cases hkl : k = l
    · subst hkl
      rcases k with (a₁ | b₁) | (a₁ | b₁)
      · have hB : B j (Sum.inl (Sum.inl a₁)) = 0 := by cases j <;> simp [B]
        simp [hB]
      · have hA : A i (Sum.inl (Sum.inr b₁)) = 0 := by cases i <;> simp [A]
        simp [hA]
      · have hB : B j (Sum.inr (Sum.inl a₁)) = 0 := by cases j <;> simp [B]
        simp [hB]
      · have hA : A i (Sum.inr (Sum.inr b₁)) = 0 := by cases i <;> simp [A]
        simp [hA]
    · have hcov0 : complexGaussianRealCovariance (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ) k l = 0 := by
        cases k <;> cases l <;>
          simp_all [Matrix.one_apply] <;> split_ifs <;> simp
      simp [hcov0]
  have hind_eucl :
      IndepFun (fun x : EuclideanSpace ℝ ((α ⊕ β) ⊕ (α ⊕ β)) ↦ A.toEuclideanLin x)
        (fun x ↦ B.toEuclideanLin x)
        (multivariateGaussian 0 (complexGaussianRealCovariance (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ))) :=
    (indepFun_matrix_multivariateGaussian_iff 0
      ((posSemidef_complexGaussianRealCovariance_iff _).2 Matrix.PosSemidef.one) A B).mpr hcross
  have hpull :
      IndepFun (fun w ↦ A.toEuclideanLin (complexToRealEuclidean (α ⊕ β) w))
        (fun w ↦ B.toEuclideanLin (complexToRealEuclidean (α ⊕ β) w)) μ := by
    have hpair_law :
        Measure.map (complexToRealEuclidean (α ⊕ β)) μ =
          multivariateGaussian 0
            (complexGaussianRealCovariance (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ)) := by
      simpa only [map_zero] using
        map_complexToRealEuclidean_properComplexGaussianMeasure (0 : α ⊕ β → ℂ) 1
    let L_eucl :
        EuclideanSpace ℝ ((α ⊕ β) ⊕ (α ⊕ β)) →L[ℝ]
          EuclideanSpace ℝ (α ⊕ α) × EuclideanSpace ℝ (β ⊕ β) :=
      A.toEuclideanLin.toContinuousLinearMap.prod B.toEuclideanLin.toContinuousLinearMap
    let L_w :
        (α ⊕ β → ℂ) →L[ℝ]
          EuclideanSpace ℝ (α ⊕ α) × EuclideanSpace ℝ (β ⊕ β) :=
      L_eucl.comp (complexToRealEuclidean (α ⊕ β)).toContinuousLinearMap
    have hmap_eq :
        Measure.map L_w μ = Measure.map L_eucl
          (multivariateGaussian 0
            (complexGaussianRealCovariance (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ))) := by
      rw [← hpair_law, Measure.map_map L_eucl.continuous.measurable
        (complexToRealEuclidean (α ⊕ β)).continuous.measurable]
      rfl
    exact indepFun_of_identDistrib_pair hind_eucl
      (IdentDistrib.symm ⟨L_w.continuous.aemeasurable, L_eucl.continuous.aemeasurable, hmap_eq⟩)
  have hXeq : X = fun w ↦ (complexToRealEuclidean α).symm
      (A.toEuclideanLin (complexToRealEuclidean (α ⊕ β) w)) := by
    funext w
    ext a
    apply Complex.ext <;> simp [X, A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hYeq : Y = fun w ↦ (complexToRealEuclidean β).symm
      (B.toEuclideanLin (complexToRealEuclidean (α ⊕ β) w)) := by
    funext w
    ext b
    apply Complex.ext <;> simp [Y, B, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hindXY : IndepFun X Y μ := by
    rw [hXeq, hYeq]
    exact hpull.comp (complexToRealEuclidean α).symm.continuous.measurable
      (complexToRealEuclidean β).symm.continuous.measurable
  rw [← hmapX, ← hmapY]
  exact (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).mp hindXY

/-- Scaling `stdGaussian (EuclideanSpace ℝ ι)` by $\sqrt{\gamma}$ ($\gamma \ge 0$) produces
$\mathcal{N}(\mathbf{0}, \gamma \mathbf{I})$. -/
theorem map_smul_stdGaussian_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun g ↦ √γ • g) =
      multivariateGaussian 0 (γ • (1 : Matrix ι ι ℝ)) := by
  have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (Matrix.PosSemidef.one (n := ι) (R := ℝ)) 0 (√γ)
  rw [multivariateGaussian_zero_one, smul_zero, add_zero, Real.sq_sqrt hγ] at h
  simpa using h

/-- Pushing `properComplexGaussianMeasure 0 1` forward via `complexToRealEuclidean ι` gives the
$\sqrt{1/2}$-rescaled standard real Gaussian measure on `EuclideanSpace ℝ (ι ⊕ ι)`. -/
theorem map_complexToRealEuclidean_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (complexToRealEuclidean ι) =
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map (fun g ↦ √(1 / 2 : ℝ) • g) := by
  rw [map_complexToRealEuclidean_properComplexGaussianMeasure, complexGaussianRealCovariance_def,
    Matrix.realify_one, one_div, map_smul_stdGaussian_eq_multivariateGaussian (by norm_num)]
  simp

/-- Each real or imaginary coordinate of `properComplexGaussianMeasure 0 1` has the 1-dimensional
Gaussian law $\mathcal{N}(0, 1/2)$. -/
theorem map_coord_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι ⊕ ι) :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z ↦ complexToRealEuclidean ι z a) =
      gaussianReal 0 ⟨1 / 2, by norm_num⟩ := by
  have hm1 : Measurable (complexToRealEuclidean ι) :=
    (complexToRealEuclidean ι).continuous.measurable
  have hm2 : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x a) :=
    (PiLp.continuous_apply 2 (fun _ : ι ⊕ ι ↦ ℝ) a).measurable
  have h1 :
      (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z ↦ complexToRealEuclidean ι z a) =
        ((properComplexGaussianMeasure (0 : ι → ℂ) 1).map (complexToRealEuclidean ι)).map
          (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x a) := by
    rw [Measure.map_map hm2 hm1]
    rfl
  rw [h1, map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (ι ⊕ ι)))
    ((posSemidef_complexGaussianRealCovariance_iff _).2
      (Matrix.PosSemidef.one (n := ι) (R := ℂ))) (i := a)
  rw [hmp.map_eq]
  congr 1
  apply NNReal.coe_injective
  have hcov : complexGaussianRealCovariance (1 : Matrix ι ι ℂ) a a = 1 / 2 := by
    cases a <;> simp [one_div]
  rw [hcov, Real.coe_toNNReal (1 / 2) (by norm_num)]
  rfl

/-- Any two distinct real/imaginary coordinates of `properComplexGaussianMeasure 0 1` are
independent $\mathcal{N}(0, 1/2)$ random variables. -/
theorem map_pair_coord_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι ⊕ ι} (hab : a ≠ b) :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map
        (fun z ↦ (complexToRealEuclidean ι z a, complexToRealEuclidean ι z b)) =
      (gaussianReal 0 ⟨1 / 2, by norm_num⟩).prod (gaussianReal 0 ⟨1 / 2, by norm_num⟩) := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) 1
  let X : (ι → ℂ) → ℝ := fun z ↦ complexToRealEuclidean ι z a
  let Y : (ι → ℂ) → ℝ := fun z ↦ complexToRealEuclidean ι z b
  have hmX : Measurable X :=
    (PiLp.continuous_apply 2 (fun _ : ι ⊕ ι ↦ ℝ) a).measurable.comp
      (complexToRealEuclidean ι).continuous.measurable
  have hmY : Measurable Y :=
    (PiLp.continuous_apply 2 (fun _ : ι ⊕ ι ↦ ℝ) b).measurable.comp
      (complexToRealEuclidean ι).continuous.measurable
  let A : Matrix (Fin 1) (ι ⊕ ι) ℝ := Matrix.of fun _ j ↦ if j = a then 1 else 0
  let B : Matrix (Fin 1) (ι ⊕ ι) ℝ := Matrix.of fun _ j ↦ if j = b then 1 else 0
  have hcross : A * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * Bᵀ = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [transpose_apply]
    by_cases hkl : k = l
    · subst hkl
      by_cases hka : k = a
      · subst hka; simp [B, hab]
      · simp [A, hka]
    · have hcov0 : complexGaussianRealCovariance (1 : Matrix ι ι ℂ) k l = 0 := by
        cases k <;> cases l <;>
          simp_all [Matrix.one_apply] <;> split_ifs <;> simp
      simp [hcov0]
  have hind_eucl :
      IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ A.toEuclideanLin x)
        (fun x ↦ B.toEuclideanLin x)
        (multivariateGaussian 0 (complexGaussianRealCovariance (1 : Matrix ι ι ℂ))) :=
    (indepFun_matrix_multivariateGaussian_iff 0
      ((posSemidef_complexGaussianRealCovariance_iff _).2 Matrix.PosSemidef.one) A B).mpr hcross
  have hpair_law :
      μ.map (complexToRealEuclidean ι) =
        multivariateGaussian 0 (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) := by
    simpa only [map_zero] using
      map_complexToRealEuclidean_properComplexGaussianMeasure (0 : ι → ℂ) 1
  have hpull :
      IndepFun (fun z ↦ A.toEuclideanLin (complexToRealEuclidean ι z))
        (fun z ↦ B.toEuclideanLin (complexToRealEuclidean ι z)) μ := by
    let L_eucl :
        EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ]
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      A.toEuclideanLin.toContinuousLinearMap.prod B.toEuclideanLin.toContinuousLinearMap
    let L_z :
        (ι → ℂ) →L[ℝ]
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      L_eucl.comp (complexToRealEuclidean ι).toContinuousLinearMap
    have hmap_eq :
        Measure.map L_z μ = Measure.map L_eucl
          (multivariateGaussian 0 (complexGaussianRealCovariance (1 : Matrix ι ι ℂ))) := by
      rw [← hpair_law, Measure.map_map L_eucl.continuous.measurable
        (complexToRealEuclidean ι).continuous.measurable]
      rfl
    exact indepFun_of_identDistrib_pair hind_eucl
      (IdentDistrib.symm ⟨L_z.continuous.aemeasurable, L_eucl.continuous.aemeasurable, hmap_eq⟩)
  have hXeq : X = fun z ↦ (A.toEuclideanLin (complexToRealEuclidean ι z)) 0 := by
    funext z
    simp [X, A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hYeq : Y = fun z ↦ (B.toEuclideanLin (complexToRealEuclidean ι z)) 0 := by
    funext z
    simp [Y, B, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hindXY : IndepFun X Y μ := by
    rw [hXeq, hYeq]
    exact hpull.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hprod :=
    (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).mp hindXY
  rwa [map_coord_properComplexGaussianMeasure_one (ι := ι) a,
    map_coord_properComplexGaussianMeasure_one (ι := ι) b] at hprod

end Papers.arxiv_2312_04183
end
