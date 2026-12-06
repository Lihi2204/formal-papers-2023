module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar M. Sleem, Mohamed Salah Ibrahim,
   Akshay Malhotra, Mihaela Beluri, and Philip Pietraski, "Unsupervised Learning for
   Pilot-free Transmission in 3GPP MIMO Systems", arXiv:2302.02191 (v1),
   https://arxiv.org/abs/2302.02191. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Positivity

/-!
# Downlink 3GPP MIMO System Model

This module formalizes the downlink 5G NR physical downlink shared channel (PDSCH) MIMO signal
model, precoder normalization, effective precoded channels, wideband average channel matrix, and
the two-layer signal-to-interference ratio (SIR) and noise-scaling model from
`arXiv:2302.02191v1`.

For sub-band $n \in \{1, \dots, N\}$, a base station (gNB) with $N_{\mathrm{t}}$ transmit antennas
serves a user equipment (UE) with $N_{\mathrm{r}}$ receive antennas over $L$ transmission layers
of block length $N_{\mathrm{data}}$. The received baseband signal matrix
$\mathbf{Y}^{(n)} \in \mathbb{C}^{N_{\mathrm{r}} \times N_{\mathrm{data}}}$ satisfies
$$\mathbf{Y}^{(n)} = \mathbf{H}^{(n)} \sum_{\ell = 1}^{L} \sqrt{\alpha_\ell}\,
  \mathbf{f}_\ell^{(n)} \mathbf{x}_\ell^{\top(n)} + \mathbf{W}^{(n)},$$
where $\mathbf{H}^{(n)} \in \mathbb{C}^{N_{\mathrm{r}} \times N_{\mathrm{t}}}$ is the downlink
channel matrix, $\mathbf{f}_\ell^{(n)} \in \mathbb{C}^{N_{\mathrm{t}}}$ is a unit-norm precoder
($\|\mathbf{f}_\ell\|_2^2 = 1$), $\alpha_\ell$ is the power allocated to layer $\ell$,
$\mathbf{x}_\ell^{(n)} \in \mathbb{C}^{N_{\mathrm{data}}}$ is the data symbol vector for layer
$\ell$, and $\mathbf{W}^{(n)} \in \mathbb{C}^{N_{\mathrm{r}} \times N_{\mathrm{data}}}$ is the
additive noise matrix. The downlink effective channel vector for layer $\ell$ is
$\bar{\mathbf{h}}_\ell^{(n)} = \mathbf{H}^{(n)} \mathbf{f}_\ell^{(n)}$.

## Main declarations

* `Papers.arxiv_2302_02191.vecNormSq`: squared Euclidean norm $\sum_i |v_i|^2$ of a complex vector
  $v \in \mathbb{C}^n$.
* `Papers.arxiv_2302_02191.vecNormSq_def`, `Papers.arxiv_2302_02191.vecNormSq_zero`,
  `Papers.arxiv_2302_02191.vecNormSq_nonneg`, `Papers.arxiv_2302_02191.vecNormSq_eq_zero_iff`,
  `Papers.arxiv_2302_02191.vecNormSq_pos_iff`, `Papers.arxiv_2302_02191.vecNormSq_smul`,
  `Papers.arxiv_2302_02191.vecNormSq_neg`: basic algebraic and positivity properties of `vecNormSq`.
* `Papers.arxiv_2302_02191.IsUnitNormPrecoder`: predicate $\|\mathbf{f}\|_2^2 = 1$ for a downlink
  precoding vector.
* `Papers.arxiv_2302_02191.isUnitNormPrecoder_iff`,
  `Papers.arxiv_2302_02191.ne_zero_of_isUnitNormPrecoder`,
  `Papers.arxiv_2302_02191.nonempty_of_isUnitNormPrecoder`: unit-norm precoders are nonzero and
  require at least one transmit antenna ($0 < N_{\mathrm{t}}$).
* `Papers.arxiv_2302_02191.dlEffectiveChannel`: downlink effective channel vector
  $\bar{\mathbf{h}}_\ell = \mathbf{H} \mathbf{f}_\ell \in \mathbb{C}^{N_{\mathrm{r}}}$.
* `Papers.arxiv_2302_02191.dlEffectiveChannel_def`,
  `Papers.arxiv_2302_02191.dlEffectiveChannel_apply`,
  `Papers.arxiv_2302_02191.dlEffectiveChannel_zero_right`,
  `Papers.arxiv_2302_02191.dlEffectiveChannel_zero_left`,
  `Papers.arxiv_2302_02191.dlEffectiveChannel_smul`,
  `Papers.arxiv_2302_02191.dlEffectiveChannel_add`: evaluation and linearity lemmas for
  `dlEffectiveChannel`.
* `Papers.arxiv_2302_02191.dlEffectiveChannelMatrix`: effective channel matrix
  $\overline{\mathbf{H}} \in \mathbb{C}^{N_{\mathrm{r}} \times L}$ whose $\ell$-th column is
  $\mathbf{H} \mathbf{f}_\ell$.
* `Papers.arxiv_2302_02191.dlEffectiveChannelMatrix_def`,
  `Papers.arxiv_2302_02191.dlEffectiveChannelMatrix_apply`,
  `Papers.arxiv_2302_02191.dlEffectiveChannelMatrix_col`,
  `Papers.arxiv_2302_02191.dlEffectiveChannelMatrix_eq_mul`: column and matrix-product
  characterizations of `dlEffectiveChannelMatrix`.
* `Papers.arxiv_2302_02191.dlWeightedEffectiveChannelMatrix`: power-weighted effective channel
  matrix whose $\ell$-th column is $\sqrt{\alpha_\ell}\,\mathbf{H}\mathbf{f}_\ell$.
* `Papers.arxiv_2302_02191.dlWeightedEffectiveChannelMatrix_def`,
  `Papers.arxiv_2302_02191.dlWeightedEffectiveChannelMatrix_apply`,
  `Papers.arxiv_2302_02191.dlWeightedEffectiveChannelMatrix_col`,
  `Papers.arxiv_2302_02191.dlWeightedEffectiveChannelMatrix_eq_mul_diagonal`: column and
  diagonal-factorization identities for `dlWeightedEffectiveChannelMatrix`.
* `Papers.arxiv_2302_02191.dlReceivedSignal`: downlink received baseband signal matrix
  $\mathbf{Y} = \mathbf{H} \sum_{\ell=1}^L \sqrt{\alpha_\ell}\,\mathbf{f}_\ell\mathbf{x}_\ell^\top
  + \mathbf{W}$.
* `Papers.arxiv_2302_02191.dlReceivedSignal_def`,
  `Papers.arxiv_2302_02191.dlReceivedSignal_apply`,
  `Papers.arxiv_2302_02191.dlReceivedSignal_eq_sum_effectiveChannel`,
  `Papers.arxiv_2302_02191.dlReceivedSignal_eq_weightedEffectiveChannelMatrix_mul`: reformulations
  of the received signal in terms of effective channel outer products and matrix multiplication.
* `Papers.arxiv_2302_02191.uniformLayerPower`, `Papers.arxiv_2302_02191.uniformLayerPower_def`,
  `Papers.arxiv_2302_02191.uniformLayerPower_pos`: default layer power parameter $1 / \sqrt{L}$ and
  its positivity for $0 < L$.
* `Papers.arxiv_2302_02191.widebandAverageChannel`,
  `Papers.arxiv_2302_02191.widebandAverageChannel_def`,
  `Papers.arxiv_2302_02191.widebandAverageChannel_apply`,
  `Papers.arxiv_2302_02191.widebandAverageChannel_const`: average of sub-band channel matrices
  $\frac{1}{N} \sum_{n=1}^N \mathbf{H}^{(n)}$ across the resource grid.
* `Papers.arxiv_2302_02191.twoLayerSir`, `Papers.arxiv_2302_02191.twoLayerSir_def`,
  `Papers.arxiv_2302_02191.twoLayerSir_pos`, `Papers.arxiv_2302_02191.twoLayerSir_half`,
  `Papers.arxiv_2302_02191.twoLayerSir_strictMono`,
  `Papers.arxiv_2302_02191.firstLayerPower_eq_of_twoLayerSir`,
  `Papers.arxiv_2302_02191.secondLayerPower_eq_of_twoLayerSir`: two-layer signal-to-interference
  ratio $\mathrm{SIR} = \alpha_1 / (1 - \alpha_1)$, its strict monotonicity on $(0, 1)$, and
  inverse power-allocation identities.
* `Papers.arxiv_2302_02191.scaledLayerSnr`, `Papers.arxiv_2302_02191.scaledLayerSnr_def`,
  `Papers.arxiv_2302_02191.scaledLayerSnr_eq_inv`: first-layer SNR invariance when noise power is
  scaled by $\alpha_1$.

## Source correspondence

* Section II (Equation (1), lines 86–93 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.vecNormSq`, `Papers.arxiv_2302_02191.IsUnitNormPrecoder`,
  `Papers.arxiv_2302_02191.dlEffectiveChannel`,
  `Papers.arxiv_2302_02191.dlEffectiveChannelMatrix`, `Papers.arxiv_2302_02191.dlReceivedSignal`,
  `Papers.arxiv_2302_02191.dlReceivedSignal_eq_sum_effectiveChannel`,
  `Papers.arxiv_2302_02191.uniformLayerPower`, `Papers.arxiv_2302_02191.widebandAverageChannel`.
* Section III (Equation (2), lines 128–131 and 142 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.dlWeightedEffectiveChannelMatrix`,
  `Papers.arxiv_2302_02191.dlWeightedEffectiveChannelMatrix_eq_mul_diagonal`,
  `Papers.arxiv_2302_02191.dlReceivedSignal_eq_weightedEffectiveChannelMatrix_mul`.
* Section IV (line 217 of `ICC2023.tex`):
  `Papers.arxiv_2302_02191.twoLayerSir`, `Papers.arxiv_2302_02191.twoLayerSir_strictMono`,
  `Papers.arxiv_2302_02191.firstLayerPower_eq_of_twoLayerSir`,
  `Papers.arxiv_2302_02191.secondLayerPower_eq_of_twoLayerSir`,
  `Papers.arxiv_2302_02191.scaledLayerSnr`, `Papers.arxiv_2302_02191.scaledLayerSnr_eq_inv`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_02191

/-! ### Squared Euclidean norm on complex vectors and unit-norm precoders -/

/-- The squared Euclidean ($\ell_2$) norm $\sum_{i} |v_i|^2$ of a complex vector
$v : \mathrm{Fin}\,n \to \mathbb{C}$. -/
@[nolint defsWithUnderscore]
def vecNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (v i)

/-- Definitional expansion of `vecNormSq` as a sum of squared complex moduli. -/
theorem vecNormSq_def {n : ℕ} (v : Fin n → ℂ) :
    vecNormSq v = ∑ i : Fin n, Complex.normSq (v i) := by
  rfl

/-- The squared Euclidean norm of the zero vector is zero. -/
@[simp, grind =]
theorem vecNormSq_zero {n : ℕ} : vecNormSq (0 : Fin n → ℂ) = 0 := by
  simp [vecNormSq]

/-- The squared Euclidean norm of any complex vector is nonnegative. -/
theorem vecNormSq_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)

/-- The squared Euclidean norm of a complex vector vanishes if and only if the vector is zero. -/
@[simp, grind =]
theorem vecNormSq_eq_zero_iff {n : ℕ} {v : Fin n → ℂ} :
    vecNormSq v = 0 ↔ v = 0 := by
  unfold vecNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (v i))]
  simp [funext_iff]

/-- The squared Euclidean norm of a complex vector is strictly positive if and only if the vector
is nonzero. -/
theorem vecNormSq_pos_iff {n : ℕ} {v : Fin n → ℂ} :
    0 < vecNormSq v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (vecNormSq_nonneg v), ne_comm, Ne, vecNormSq_eq_zero_iff]

/-- Scaling a complex vector by $c \in \mathbb{C}$ scales its squared Euclidean norm by $|c|^2$. -/
@[simp, grind =]
theorem vecNormSq_smul {n : ℕ} (c : ℂ) (v : Fin n → ℂ) :
    vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
  simp [vecNormSq, Finset.mul_sum]

/-- Negating a complex vector preserves its squared Euclidean norm. -/
@[simp, grind =]
theorem vecNormSq_neg {n : ℕ} (v : Fin n → ℂ) :
    vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq]

/-- A downlink transmit precoding vector $\mathbf{f} \in \mathbb{C}^{N_{\mathrm{t}}}$ has unit
Euclidean norm if $\|\mathbf{f}\|_2^2 = 1$. -/
@[nolint defsWithUnderscore]
def IsUnitNormPrecoder {nTx : ℕ} (f : Fin nTx → ℂ) : Prop :=
  vecNormSq f = 1

/-- Unfolding characterization of `IsUnitNormPrecoder`. -/
@[simp, grind =]
theorem isUnitNormPrecoder_iff {nTx : ℕ} {f : Fin nTx → ℂ} :
    IsUnitNormPrecoder f ↔ vecNormSq f = 1 := by
  rfl

/-- Any unit-norm precoding vector is nonzero. -/
theorem ne_zero_of_isUnitNormPrecoder {nTx : ℕ} {f : Fin nTx → ℂ}
    (hf : IsUnitNormPrecoder f) : f ≠ 0 := by
  rw [← vecNormSq_pos_iff, isUnitNormPrecoder_iff.mp hf]
  exact zero_lt_one

/-- Existence of a unit-norm precoding vector implies that the number of transmit antennas is
strictly positive. -/
theorem nonempty_of_isUnitNormPrecoder {nTx : ℕ} {f : Fin nTx → ℂ}
    (hf : IsUnitNormPrecoder f) : 0 < nTx := by
  by_contra! h
  have hn : nTx = 0 := Nat.le_zero.mp h
  subst hn
  have hzero : vecNormSq f = 0 := by simp [vecNormSq]
  rw [isUnitNormPrecoder_iff] at hf
  linarith

/-! ### Downlink effective channel vector and effective channel matrices -/

/-- The downlink effective channel vector
$\bar{\mathbf{h}}_\ell = \mathbf{H}\mathbf{f}_\ell \in \mathbb{C}^{N_{\mathrm{r}}}$ obtained by
applying the channel matrix $\mathbf{H} \in \mathbb{C}^{N_{\mathrm{r}} \times N_{\mathrm{t}}}$ to
a layer precoding vector $\mathbf{f}_\ell \in \mathbb{C}^{N_{\mathrm{t}}}$. -/
@[nolint defsWithUnderscore]
def dlEffectiveChannel {nRx nTx : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nTx → ℂ) : Fin nRx → ℂ :=
  H *ᵥ f

/-- Definitional expansion of `dlEffectiveChannel` as a matrix-vector product. -/
theorem dlEffectiveChannel_def {nRx nTx : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nTx → ℂ) :
    dlEffectiveChannel H f = H *ᵥ f := by
  rfl

/-- Coordinate evaluation of the downlink effective channel vector at receive antenna $r$. -/
@[simp, grind =]
theorem dlEffectiveChannel_apply {nRx nTx : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nTx → ℂ) (r : Fin nRx) :
    dlEffectiveChannel H f r = ∑ t : Fin nTx, H r t * f t := by
  rfl

/-- The downlink effective channel of a zero precoding vector is zero. -/
@[simp, grind =]
theorem dlEffectiveChannel_zero_right {nRx nTx : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) :
    dlEffectiveChannel H 0 = 0 := by
  simp [dlEffectiveChannel]

/-- The downlink effective channel through a zero channel matrix is zero. -/
@[simp, grind =]
theorem dlEffectiveChannel_zero_left {nRx nTx : ℕ}
    (f : Fin nTx → ℂ) :
    dlEffectiveChannel (0 : Matrix (Fin nRx) (Fin nTx) ℂ) f = 0 := by
  simp [dlEffectiveChannel]

/-- The downlink effective channel map is homogeneous with respect to complex scalar multiplication
of the precoder. -/
theorem dlEffectiveChannel_smul {nRx nTx : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (c : ℂ) (f : Fin nTx → ℂ) :
    dlEffectiveChannel H (c • f) = c • dlEffectiveChannel H f := by
  simp [dlEffectiveChannel, Matrix.mulVec_smul]

/-- The downlink effective channel map is additive in the precoding vector. -/
theorem dlEffectiveChannel_add {nRx nTx : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f₁ f₂ : Fin nTx → ℂ) :
    dlEffectiveChannel H (f₁ + f₂) = dlEffectiveChannel H f₁ + dlEffectiveChannel H f₂ := by
  simp [dlEffectiveChannel, Matrix.mulVec_add]

/-- The $N_{\mathrm{r}} \times L$ downlink effective channel matrix $\overline{\mathbf{H}}$ whose
$(r, \ell)$ entry is the $r$-th receive antenna component of the $\ell$-th layer effective channel
vector $\mathbf{H}\mathbf{f}_\ell$. -/
@[nolint defsWithUnderscore]
def dlEffectiveChannelMatrix {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nLayers → Fin nTx → ℂ) :
    Matrix (Fin nRx) (Fin nLayers) ℂ :=
  Matrix.of fun r l ↦ dlEffectiveChannel H (f l) r

/-- Definitional expansion of `dlEffectiveChannelMatrix`. -/
theorem dlEffectiveChannelMatrix_def {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nLayers → Fin nTx → ℂ) :
    dlEffectiveChannelMatrix H f = Matrix.of fun r l ↦ dlEffectiveChannel H (f l) r := by
  rfl

/-- Entrywise evaluation of `dlEffectiveChannelMatrix`. -/
@[simp, grind =]
theorem dlEffectiveChannelMatrix_apply {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nLayers → Fin nTx → ℂ)
    (r : Fin nRx) (l : Fin nLayers) :
    dlEffectiveChannelMatrix H f r l = dlEffectiveChannel H (f l) r := by
  rfl

/-- The $\ell$-th column of `dlEffectiveChannelMatrix` is the $\ell$-th layer effective
channel vector $\mathbf{H}\mathbf{f}_\ell$. -/
@[simp, grind =]
theorem dlEffectiveChannelMatrix_col {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nLayers → Fin nTx → ℂ) (l : Fin nLayers) :
    (dlEffectiveChannelMatrix H f).transpose l = dlEffectiveChannel H (f l) := by
  rfl

/-- The effective channel matrix factors as the product of the physical channel matrix $\mathbf{H}$
and the $N_{\mathrm{t}} \times L$ precoder matrix whose columns are $\mathbf{f}_\ell$. -/
theorem dlEffectiveChannelMatrix_eq_mul {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (f : Fin nLayers → Fin nTx → ℂ) :
    dlEffectiveChannelMatrix H f = H * Matrix.of fun t l ↦ f l t := by
  ext r l
  simp [Matrix.mul_apply]

/-- The power-weighted downlink effective channel matrix
$\overline{\mathbf{H}}_{\alpha} \in \mathbb{C}^{N_{\mathrm{r}} \times L}$ whose $\ell$-th column
absorbs the layer amplitude factor $\sqrt{\alpha_\ell}$ into the effective channel vector
$\mathbf{H}\mathbf{f}_\ell$. -/
@[nolint defsWithUnderscore]
noncomputable def dlWeightedEffectiveChannelMatrix {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) :
    Matrix (Fin nRx) (Fin nLayers) ℂ :=
  Matrix.of fun r l ↦ (Real.sqrt (α l) : ℂ) * dlEffectiveChannel H (f l) r

/-- Definitional expansion of `dlWeightedEffectiveChannelMatrix`. -/
theorem dlWeightedEffectiveChannelMatrix_def {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) :
    dlWeightedEffectiveChannelMatrix H α f =
      Matrix.of fun r l ↦ (Real.sqrt (α l) : ℂ) * dlEffectiveChannel H (f l) r := by
  rfl

/-- Entrywise evaluation of `dlWeightedEffectiveChannelMatrix`. -/
@[simp, grind =]
theorem dlWeightedEffectiveChannelMatrix_apply {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) (r : Fin nRx) (l : Fin nLayers) :
    dlWeightedEffectiveChannelMatrix H α f r l =
      (Real.sqrt (α l) : ℂ) * dlEffectiveChannel H (f l) r := by
  rfl

/-- The $\ell$-th column of `dlWeightedEffectiveChannelMatrix` is the amplitude-scaled
effective channel vector $\sqrt{\alpha_\ell}\,\mathbf{H}\mathbf{f}_\ell$. -/
@[simp, grind =]
theorem dlWeightedEffectiveChannelMatrix_col {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) (l : Fin nLayers) :
    (dlWeightedEffectiveChannelMatrix H α f).transpose l =
      (Real.sqrt (α l) : ℂ) • dlEffectiveChannel H (f l) := by
  rfl

/-- The power-weighted effective channel matrix factors as the unweighted effective channel matrix
right-multiplied by the diagonal amplitude matrix $\mathrm{diag}(\sqrt{\alpha_1}, \dots,
\sqrt{\alpha_L})$. -/
theorem dlWeightedEffectiveChannelMatrix_eq_mul_diagonal {nRx nTx nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) :
    dlWeightedEffectiveChannelMatrix H α f =
      dlEffectiveChannelMatrix H f * Matrix.diagonal (fun l ↦ (Real.sqrt (α l) : ℂ)) := by
  ext r l
  simp [mul_comm]

/-! ### Downlink received baseband signal, layer power allocation, and wideband average channel -/

/-- The received downlink baseband signal matrix
$\mathbf{Y}^{(n)} \in \mathbb{C}^{N_{\mathrm{r}} \times N_{\mathrm{data}}}$ on sub-band $n$:
$$\mathbf{Y}^{(n)} = \mathbf{H}^{(n)} \sum_{\ell=1}^{L} \sqrt{\alpha_\ell}\,
  \mathbf{f}_\ell^{(n)} \mathbf{x}_\ell^{\top(n)} + \mathbf{W}^{(n)}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def dlReceivedSignal {nRx nTx nData nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) (x : Fin nLayers → Fin nData → ℂ)
    (W : Matrix (Fin nRx) (Fin nData) ℂ) :
    Matrix (Fin nRx) (Fin nData) ℂ :=
  H * (∑ l : Fin nLayers, ((Real.sqrt (α l) : ℂ) • Matrix.vecMulVec (f l) (x l))) + W

/-- Definitional expansion of `dlReceivedSignal`. -/
theorem dlReceivedSignal_def {nRx nTx nData nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) (x : Fin nLayers → Fin nData → ℂ)
    (W : Matrix (Fin nRx) (Fin nData) ℂ) :
    dlReceivedSignal H α f x W =
      H * (∑ l : Fin nLayers, ((Real.sqrt (α l) : ℂ) • Matrix.vecMulVec (f l) (x l))) + W := by
  rfl

/-- Entrywise evaluation of `dlReceivedSignal` at receive antenna $r$ and data symbol index
$k$. -/
@[simp, grind =]
theorem dlReceivedSignal_apply {nRx nTx nData nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) (x : Fin nLayers → Fin nData → ℂ)
    (W : Matrix (Fin nRx) (Fin nData) ℂ) (r : Fin nRx) (k : Fin nData) :
    dlReceivedSignal H α f x W r k =
      (H * (∑ l : Fin nLayers, ((Real.sqrt (α l) : ℂ) • Matrix.vecMulVec (f l) (x l)))) r k +
        W r k := by
  rfl

private theorem matrix_mul_vecMulVec {nRx nTx nData : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (u : Fin nTx → ℂ) (v : Fin nData → ℂ) :
    H * Matrix.vecMulVec u v = Matrix.vecMulVec (H *ᵥ u) v := by
  ext r k
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

/-- The downlink received signal decomposes as the sum over layers of the outer products of the
effective channel vectors $\bar{\mathbf{h}}_\ell = \mathbf{H}\mathbf{f}_\ell$ with the layer symbol
streams $\mathbf{x}_\ell$, plus the noise matrix $\mathbf{W}$. -/
theorem dlReceivedSignal_eq_sum_effectiveChannel {nRx nTx nData nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) (x : Fin nLayers → Fin nData → ℂ)
    (W : Matrix (Fin nRx) (Fin nData) ℂ) :
    dlReceivedSignal H α f x W =
      (∑ l : Fin nLayers,
        ((Real.sqrt (α l) : ℂ) • Matrix.vecMulVec (dlEffectiveChannel H (f l)) (x l))) + W := by
  unfold dlReceivedSignal
  congr 1
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_smul, matrix_mul_vecMulVec, dlEffectiveChannel_def]

/-- The downlink received signal equals the matrix product of the power-weighted effective channel
matrix $\overline{\mathbf{H}}_\alpha$ and the $L \times N_{\mathrm{data}}$ transmitted symbol
matrix $\mathbf{X}^\top$, plus the noise matrix $\mathbf{W}$. -/
theorem dlReceivedSignal_eq_weightedEffectiveChannelMatrix_mul {nRx nTx nData nLayers : ℕ}
    (H : Matrix (Fin nRx) (Fin nTx) ℂ) (α : Fin nLayers → ℝ)
    (f : Fin nLayers → Fin nTx → ℂ) (x : Fin nLayers → Fin nData → ℂ)
    (W : Matrix (Fin nRx) (Fin nData) ℂ) :
    dlReceivedSignal H α f x W =
      dlWeightedEffectiveChannelMatrix H α f * Matrix.of (fun l k ↦ x l k) + W := by
  rw [dlReceivedSignal_eq_sum_effectiveChannel]
  congr 1
  ext r k
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- The uniform per-layer power parameter $\alpha_\ell = 1 / \sqrt{L}$ across $L$ transmitted
layers. -/
@[nolint defsWithUnderscore]
noncomputable def uniformLayerPower (nLayers : ℕ) : ℝ :=
  1 / Real.sqrt (nLayers : ℝ)

/-- Definitional expansion of `uniformLayerPower`. -/
theorem uniformLayerPower_def (nLayers : ℕ) :
    uniformLayerPower nLayers = 1 / Real.sqrt (nLayers : ℝ) := by
  rfl

/-- For a positive number of layers $0 < L$, the uniform layer power parameter $1 / \sqrt{L}$ is
strictly positive. -/
theorem uniformLayerPower_pos {nLayers : ℕ} (hL : 0 < nLayers) :
    0 < uniformLayerPower nLayers := by
  unfold uniformLayerPower
  positivity

/-- The wideband (WB) average channel matrix $\frac{1}{N} \sum_{n=1}^{N} \mathbf{H}^{(n)}$ across
$N$ sub-bands of the resource grid. -/
@[nolint defsWithUnderscore]
noncomputable def widebandAverageChannel {nSubbands nRx nTx : ℕ}
    (H : Fin nSubbands → Matrix (Fin nRx) (Fin nTx) ℂ) :
    Matrix (Fin nRx) (Fin nTx) ℂ :=
  ((nSubbands : ℂ)⁻¹) • ∑ n : Fin nSubbands, H n

/-- Definitional expansion of `widebandAverageChannel`. -/
theorem widebandAverageChannel_def {nSubbands nRx nTx : ℕ}
    (H : Fin nSubbands → Matrix (Fin nRx) (Fin nTx) ℂ) :
    widebandAverageChannel H = ((nSubbands : ℂ)⁻¹) • ∑ n : Fin nSubbands, H n := by
  rfl

/-- Entrywise evaluation of `widebandAverageChannel`. -/
@[simp, grind =]
theorem widebandAverageChannel_apply {nSubbands nRx nTx : ℕ}
    (H : Fin nSubbands → Matrix (Fin nRx) (Fin nTx) ℂ) (r : Fin nRx) (t : Fin nTx) :
    widebandAverageChannel H r t = (nSubbands : ℂ)⁻¹ * ∑ n : Fin nSubbands, H n r t := by
  simp [widebandAverageChannel, Matrix.sum_apply]

/-- When all $N > 0$ sub-bands share the same channel matrix $\mathbf{H}_0$, the wideband average
channel equals $\mathbf{H}_0$. -/
theorem widebandAverageChannel_const {nSubbands nRx nTx : ℕ}
    (hN : 0 < nSubbands) (H₀ : Matrix (Fin nRx) (Fin nTx) ℂ) :
    widebandAverageChannel (fun _ : Fin nSubbands ↦ H₀) = H₀ := by
  ext r t
  have hN_ne : (nSubbands : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [hN_ne]

/-! ### Two-layer SIR and noise-scaling model -/

/-- The signal-to-interference ratio $\mathrm{SIR} = \frac{\alpha_1}{1 - \alpha_1}$ for a
two-layer transmission under a unit total power budget where the first layer has power $\alpha_1$
and the second (interfering) layer has power $1 - \alpha_1$. -/
@[nolint defsWithUnderscore]
noncomputable def twoLayerSir (α₁ : ℝ) : ℝ :=
  α₁ / (1 - α₁)

/-- Definitional expansion of `twoLayerSir`. -/
theorem twoLayerSir_def (α₁ : ℝ) :
    twoLayerSir α₁ = α₁ / (1 - α₁) := by
  rfl

/-- For $\alpha_1 \in (0, 1)$, the two-layer signal-to-interference ratio
$\alpha_1 / (1 - \alpha_1)$ is strictly positive. -/
theorem twoLayerSir_pos {α₁ : ℝ} (h₀ : 0 < α₁) (h₁ : α₁ < 1) :
    0 < twoLayerSir α₁ := by
  unfold twoLayerSir
  have hsub : 0 < 1 - α₁ := sub_pos.mpr h₁
  exact div_pos h₀ hsub

/-- Equal power allocation $\alpha_1 = 1/2$ between the two layers yields a unit
signal-to-interference ratio ($\mathrm{SIR} = 1$, or $0\text{ dB}$). -/
@[grind =]
theorem twoLayerSir_half : twoLayerSir (1 / 2) = 1 := by
  unfold twoLayerSir
  norm_num

/-- The two-layer signal-to-interference ratio $\alpha_1 \mapsto \alpha_1 / (1 - \alpha_1)$ is
strictly increasing on the open power-allocation interval $(0, 1)$. -/
theorem twoLayerSir_strictMono : StrictMonoOn twoLayerSir (Set.Ioo 0 1) := by
  intro a ha b hb hab
  unfold twoLayerSir
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hb1 : 0 < 1 - b := sub_pos.mpr hb.2
  rw [div_lt_div_iff₀ ha1 hb1]
  linarith

/-- Recovering the first-layer power allocation $\alpha_1$ from the two-layer
signal-to-interference ratio $\mathrm{SIR} = \alpha_1 / (1 - \alpha_1)$ for $\alpha_1 < 1$. -/
theorem firstLayerPower_eq_of_twoLayerSir {α₁ : ℝ} (h₁ : α₁ < 1) :
    twoLayerSir α₁ / (1 + twoLayerSir α₁) = α₁ := by
  unfold twoLayerSir
  have hsub : 1 - α₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h₁)
  field_simp [hsub]
  ring

/-- Recovering the second-layer (interference) power allocation $1 - \alpha_1$ from the two-layer
signal-to-interference ratio $\mathrm{SIR} = \alpha_1 / (1 - \alpha_1)$ for $\alpha_1 < 1$. -/
theorem secondLayerPower_eq_of_twoLayerSir {α₁ : ℝ} (h₁ : α₁ < 1) :
    1 / (1 + twoLayerSir α₁) = 1 - α₁ := by
  unfold twoLayerSir
  have hsub : 1 - α₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h₁)
  field_simp [hsub]
  ring

/-- The effective first-layer signal-to-noise ratio when the first layer is allocated power
$\alpha_1$ and the baseline noise variance $\sigma_0^2$ is scaled by $\alpha_1$. -/
@[nolint defsWithUnderscore]
noncomputable def scaledLayerSnr (α₁ σ₀Sq : ℝ) : ℝ :=
  α₁ / (α₁ * σ₀Sq)

/-- Definitional expansion of `scaledLayerSnr`. -/
theorem scaledLayerSnr_def (α₁ σ₀Sq : ℝ) :
    scaledLayerSnr α₁ σ₀Sq = α₁ / (α₁ * σ₀Sq) := by
  rfl

/-- Scaling the noise variance by the first-layer power factor $\alpha_1 \neq 0$ keeps the first
layer's signal-to-noise ratio invariant at $1 / \sigma_0^2$, independent of $\alpha_1$. -/
@[simp, grind =]
theorem scaledLayerSnr_eq_inv {α₁ : ℝ} (hα : α₁ ≠ 0) (σ₀Sq : ℝ) :
    scaledLayerSnr α₁ σ₀Sq = 1 / σ₀Sq := by
  unfold scaledLayerSnr
  rw [div_mul_cancel_left₀ hα σ₀Sq, one_div]

end Papers.arxiv_2302_02191

end
