module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christo Kurisummoottil Thomas and Walid Saad, "Reliable Beamforming at Terahertz Bands: Are Causal
Representations the Way Forward?", arXiv:2303.08017 (v1), https://arxiv.org/abs/2303.08017v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.RCLike.Basic

/-!
# System Model for Causal Representation Beamforming at Terahertz Bands

This module formalizes Section 2 (System Model) and shared foundational primitives of
C. K. Thomas and W. Saad, *"Reliable Beamforming at Terahertz Bands: Are Causal Representations
the Way Forward?"* (`arXiv:2303.08017v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_08017.ValidSubspaceDim`: the antenna-subspace dimension constraint
  $D \le \min(M, N)$ ensuring that a $D$-dimensional causal semantic state projects without rank
  deficiency into the transmit and receive antenna spaces.
- `Papers.arxiv_2303_08017.toComplexVec`, `Papers.arxiv_2303_08017.causalOuterMatrix`,
  `Papers.arxiv_2303_08017.posSemidef_causalOuterMatrix`: canonical embedding of a real causal
  state vector $\boldsymbol{z}_k \in \mathbb{R}^D$ into $\mathbb{C}^D$ and its rank-1 Hermitian
  positive semidefinite outer product $\boldsymbol{z}_k \boldsymbol{z}_k^T =
  \boldsymbol{z}_k \boldsymbol{z}_k^H$.
- `Papers.arxiv_2303_08017.semanticWeight`: the semantic weighting factor
  $w_{\widehat{z}_k} = p(\boldsymbol{y}_k \mid z_k)\, S_s(z_k)\, Z_{\doublehat{z}_k z_k}$.
- `Papers.arxiv_2303_08017.beamformingMatrix`, `Papers.arxiv_2303_08017.causalState`:
  two-component convex decompositions
  $\boldsymbol{V}_k^{(t)} = \lambda \widehat{\boldsymbol{V}}_k^{(t)} +
  (1-\lambda)\widetilde{\boldsymbol{V}}_k^{(t)}$ and $\boldsymbol{z}_k^{(t)} =
  \beta \widehat{\boldsymbol{z}}_k^{(t)} + (1-\beta)\widetilde{\boldsymbol{z}}_k^{(t)}$.
- `Papers.arxiv_2303_08017.desiredSignal`, `Papers.arxiv_2303_08017.multiUserInterference`,
  `Papers.arxiv_2303_08017.combinedNoise`, `Papers.arxiv_2303_08017.receivedSignal`: the
  downlink multi-user MIMO observation model after receive combining (`eq_obs_model`), total
  transmit superposition (`Papers.arxiv_2303_08017.receivedSignal_eq_conjTranspose_mulVec_total`),
  equal-power factorization (`Papers.arxiv_2303_08017.receivedSignal_of_const_power`), and
  zero-forcing interference cancellation
  (`Papers.arxiv_2303_08017.multiUserInterference_eq_zero_of_effChannel_orthog`).
- `Papers.arxiv_2303_08017.cexpPhase`, `Papers.arxiv_2303_08017.ulaSteeringVec`,
  `Papers.arxiv_2303_08017.pathResponseMatrix`, `Papers.arxiv_2303_08017.thzDelayChannel`,
  `Papers.arxiv_2303_08017.losChannelGain`, `Papers.arxiv_2303_08017.thzSubcarrierChannel`:
  the terahertz delay-domain multipath channel model (`eq_channel_model`), ULA array steering
  vectors, free-space and molecular absorption line-of-sight path gain, and subcarrier
  frequency-domain channel synthesis.
- `Papers.arxiv_2303_08017.lmmseChannelSum`, `Papers.arxiv_2303_08017.IsPosteriorMode`: the
  orthogonal LMMSE channel decomposition
  $\boldsymbol{H}_k = \widehat{\boldsymbol{H}}_k + \widetilde{\boldsymbol{H}}_k$ with its
  Pythagorean Gram identity
  (`Papers.arxiv_2303_08017.mul_conjTranspose_lmmseChannelSum_of_orthog`), and the posterior
  mode characterization (`eq_mode_pos`) of
  $(\widetilde{\boldsymbol{V}}_k^t, \widetilde{\boldsymbol{z}}_k^t)$.

## Source correspondence

- Section 2, paragraph 1 (lines 337–338) ↔ `Papers.arxiv_2303_08017.ValidSubspaceDim`,
  `Papers.arxiv_2303_08017.beamformingMatrix`, `Papers.arxiv_2303_08017.causalState`
- Equation (1),  (lines 339–343) ↔
  `Papers.arxiv_2303_08017.desiredSignal`, `Papers.arxiv_2303_08017.multiUserInterference`,
  `Papers.arxiv_2303_08017.combinedNoise`, `Papers.arxiv_2303_08017.receivedSignal`,
  `Papers.arxiv_2303_08017.receivedSignal_eq_conjTranspose_mulVec_total`,
  `Papers.arxiv_2303_08017.receivedSignal_of_const_power`
- Equation (2),  (lines 344–353) ↔
  `Papers.arxiv_2303_08017.ulaSteeringVec`, `Papers.arxiv_2303_08017.pathResponseMatrix`,
  `Papers.arxiv_2303_08017.thzDelayChannel`, `Papers.arxiv_2303_08017.losChannelGain`,
  `Papers.arxiv_2303_08017.thzSubcarrierChannel`
- Section 2, paragraph 3 and Equation (3),  (lines 355–362) ↔
  `Papers.arxiv_2303_08017.lmmseChannelSum`,
  `Papers.arxiv_2303_08017.mul_conjTranspose_lmmseChannelSum_of_orthog`,
  `Papers.arxiv_2303_08017.IsPosteriorMode`,
  `Papers.arxiv_2303_08017.isPosteriorMode_iff_log_le`,
  `Papers.arxiv_2303_08017.isPosteriorMode_prod_iff`
- Section 3.1–3.2 shared primitives (lines 416, 442, 450) ↔
  `Papers.arxiv_2303_08017.toComplexVec`, `Papers.arxiv_2303_08017.causalOuterMatrix`,
  `Papers.arxiv_2303_08017.posSemidef_causalOuterMatrix`,
  `Papers.arxiv_2303_08017.semanticWeight`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_08017

open Matrix
open scoped ComplexOrder

/-! ### Subspace dimension constraint and complex embedding of causal states -/

section SubspaceAndEmbedding

/-- The subspace dimension condition $D \le \min(M, N)$ ensuring that a $D$-dimensional causal
representation can be linearly projected across $M$ base-station transmit antennas and $N$
user-equipment receive antennas. -/
def ValidSubspaceDim (M N D : ℕ) : Prop :=
  D ≤ min M N

theorem validSubspaceDim_def (M N D : ℕ) :
    ValidSubspaceDim M N D ↔ D ≤ min M N := Iff.rfl

@[simp]
theorem validSubspaceDim_iff (M N D : ℕ) :
    ValidSubspaceDim M N D ↔ D ≤ M ∧ D ≤ N := le_min_iff

/-- A valid causal subspace dimension $D$ does not exceed the transmit antenna count $M$. -/
theorem ValidSubspaceDim.le_left {M N D : ℕ} (h : ValidSubspaceDim M N D) : D ≤ M :=
  ((validSubspaceDim_iff M N D).mp h).1

/-- A valid causal subspace dimension $D$ does not exceed the receive antenna count $N$. -/
theorem ValidSubspaceDim.le_right {M N D : ℕ} (h : ValidSubspaceDim M N D) : D ≤ N :=
  ((validSubspaceDim_iff M N D).mp h).2

/-- Any antenna count $M$ satisfies the subspace dimension bound with $N = D = M$. -/
theorem validSubspaceDim_self (M : ℕ) : ValidSubspaceDim M M M := by simp

variable {d : Type*}

/-- Canonical coordinatewise embedding of a real causal representation vector
$\boldsymbol{z} \in \mathbb{R}^D$ into $\mathbb{C}^D$ so that it interacts with complex channel
and beamforming matrices. -/
def toComplexVec (z : d → ℝ) : d → ℂ :=
  fun i ↦ (z i : ℂ)

theorem toComplexVec_def (z : d → ℝ) :
    toComplexVec z = fun i ↦ (z i : ℂ) := by rfl

@[simp]
theorem toComplexVec_apply (z : d → ℝ) (i : d) :
    toComplexVec z i = (z i : ℂ) := by rfl

@[simp]
theorem toComplexVec_zero :
    toComplexVec (0 : d → ℝ) = 0 := by ext i; simp

@[simp]
theorem toComplexVec_add (z₁ z₂ : d → ℝ) :
    toComplexVec (z₁ + z₂) = toComplexVec z₁ + toComplexVec z₂ := by ext i; simp

@[simp]
theorem toComplexVec_smul (c : ℝ) (z : d → ℝ) :
    toComplexVec (c • z) = (c : ℂ) • toComplexVec z := by ext i; simp

@[simp]
theorem star_toComplexVec (z : d → ℝ) :
    star (toComplexVec z) = toComplexVec z := by ext i; simp

/-- The coordinatewise embedding `toComplexVec` from real causal state vectors into complex
vectors is injective. -/
theorem toComplexVec_injective : Function.Injective (toComplexVec (d := d)) := by
  intro z₁ z₂ h
  ext i
  exact Complex.ofReal_injective (congr_fun h i)

/-- The rank-1 complex outer-product matrix $\boldsymbol{z}\boldsymbol{z}^T =
\boldsymbol{z}\boldsymbol{z}^H \in \mathbb{C}^{D \times D}$ associated with a real causal state
vector $\boldsymbol{z} \in \mathbb{R}^D$. -/
def causalOuterMatrix (z : d → ℝ) : Matrix d d ℂ :=
  vecMulVec (toComplexVec z) (star (toComplexVec z))

theorem causalOuterMatrix_def (z : d → ℝ) :
    causalOuterMatrix z = vecMulVec (toComplexVec z) (star (toComplexVec z)) := by rfl

@[simp]
theorem causalOuterMatrix_apply (z : d → ℝ) (i j : d) :
    causalOuterMatrix z i j = (z i : ℂ) * (z j : ℂ) := by
  simp [causalOuterMatrix_def, vecMulVec_apply]

@[simp]
theorem causalOuterMatrix_zero :
    causalOuterMatrix (0 : d → ℝ) = 0 := by ext i j; simp

@[simp]
theorem transpose_causalOuterMatrix (z : d → ℝ) :
    (causalOuterMatrix z)ᵀ = causalOuterMatrix z := by ext i j; simp [mul_comm]

@[simp]
theorem conjTranspose_causalOuterMatrix (z : d → ℝ) :
    (causalOuterMatrix z)ᴴ = causalOuterMatrix z := by ext i j; simp [mul_comm]

/-- For a real causal state $\boldsymbol{z} \in \mathbb{R}^D$, the outer product
$\boldsymbol{z}\boldsymbol{z}^T = \boldsymbol{z}\boldsymbol{z}^H$ is Hermitian. -/
theorem isHermitian_causalOuterMatrix (z : d → ℝ) :
    (causalOuterMatrix z).IsHermitian :=
  conjTranspose_causalOuterMatrix z

/-- For a real causal state $\boldsymbol{z} \in \mathbb{R}^D$, the outer product
$\boldsymbol{z}\boldsymbol{z}^T = \boldsymbol{z}\boldsymbol{z}^H$ is positive semidefinite. -/
theorem posSemidef_causalOuterMatrix (z : d → ℝ) :
    (causalOuterMatrix z).PosSemidef := by
  refine ⟨isHermitian_causalOuterMatrix z, fun x ↦ ?_⟩
  have hQuad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * causalOuterMatrix z i j * xj) =
        star (x.sum fun i xi ↦ (z i : ℂ) * xi) * (x.sum fun j xj ↦ (z j : ℂ) * xj) := by
    simp only [causalOuterMatrix_apply, Finsupp.sum, star_sum, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hQuad]
  exact star_mul_self_nonneg _

/-- The trace of the causal outer product $\boldsymbol{z}\boldsymbol{z}^T$ equals the sum of
squares $\sum_{i} z_i^2$ of the causal coordinates. -/
theorem trace_causalOuterMatrix [Fintype d] (z : d → ℝ) :
    (causalOuterMatrix z).trace = ∑ i : d, ((z i : ℂ) ^ 2) := by
  simp [Matrix.trace, Matrix.diag, sq]

/-- The semantic weighting coefficient
$w_{\widehat{z}_k} = p(\boldsymbol{y}_k \mid z_k)\, S_s(z_k)\, Z_{\doublehat{z}_k z_k}$ weighting
each candidate extracted semantic state in the causality-aware beamforming objective. -/
def semanticWeight (pYGivenZ Ss Zsim : ℝ) : ℝ :=
  pYGivenZ * Ss * Zsim

theorem semanticWeight_def (pYGivenZ Ss Zsim : ℝ) :
    semanticWeight pYGivenZ Ss Zsim = pYGivenZ * Ss * Zsim := by rfl

/-- The semantic weight $w_{\widehat{z}_k}$ is nonnegative whenever the observation likelihood
$p(\boldsymbol{y}_k \mid z_k)$, source semantic information $S_s(z_k)$, and copresheaf similarity
$Z_{\doublehat{z}_k z_k}$ are nonnegative. -/
theorem semanticWeight_nonneg {pYGivenZ Ss Zsim : ℝ}
    (hp : 0 ≤ pYGivenZ) (hS : 0 ≤ Ss) (hZ : 0 ≤ Zsim) :
    0 ≤ semanticWeight pYGivenZ Ss Zsim :=
  mul_nonneg (mul_nonneg hp hS) hZ

@[simp]
theorem semanticWeight_zero_left (Ss Zsim : ℝ) :
    semanticWeight 0 Ss Zsim = 0 := by simp [semanticWeight_def]

@[simp]
theorem semanticWeight_zero_middle (pYGivenZ Zsim : ℝ) :
    semanticWeight pYGivenZ 0 Zsim = 0 := by simp [semanticWeight_def]

@[simp]
theorem semanticWeight_zero_right (pYGivenZ Ss : ℝ) :
    semanticWeight pYGivenZ Ss 0 = 0 := by simp [semanticWeight_def]

end SubspaceAndEmbedding

/-! ### Two-component convex decomposition of beamforming and causal states -/

section TwoComponentDecomposition

variable {m d : Type*}

/-- The two-component transmit beamforming matrix
$\boldsymbol{V}_k^{(t)} = \lambda \widehat{\boldsymbol{V}}_k^{(t)} +
(1 - \lambda)\widetilde{\boldsymbol{V}}_k^{(t)} \in \mathbb{C}^{M \times D}$, combining the
instantaneous tracking component $\widehat{\boldsymbol{V}}_k^{(t)}$ with the posterior prediction
component $\widetilde{\boldsymbol{V}}_k^{(t)}$. -/
def beamformingMatrix (lam : ℝ) (VHat VTwiddle : Matrix m d ℂ) : Matrix m d ℂ :=
  (lam : ℂ) • VHat + ((1 - lam : ℝ) : ℂ) • VTwiddle

theorem beamformingMatrix_def (lam : ℝ) (VHat VTwiddle : Matrix m d ℂ) :
    beamformingMatrix lam VHat VTwiddle =
      (lam : ℂ) • VHat + ((1 - lam : ℝ) : ℂ) • VTwiddle := by rfl

@[simp]
theorem beamformingMatrix_apply (lam : ℝ) (VHat VTwiddle : Matrix m d ℂ) (i : m) (j : d) :
    beamformingMatrix lam VHat VTwiddle i j =
      (lam : ℂ) * VHat i j + ((1 - lam : ℝ) : ℂ) * VTwiddle i j := by rfl

@[simp]
theorem beamformingMatrix_zero (VHat VTwiddle : Matrix m d ℂ) :
    beamformingMatrix 0 VHat VTwiddle = VTwiddle := by ext i j; simp

@[simp]
theorem beamformingMatrix_one (VHat VTwiddle : Matrix m d ℂ) :
    beamformingMatrix 1 VHat VTwiddle = VHat := by ext i j; simp

@[simp]
theorem beamformingMatrix_self (lam : ℝ) (V : Matrix m d ℂ) :
    beamformingMatrix lam V V = V := by
  ext i j
  simp only [beamformingMatrix_apply, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Conjugate transposition distributes linearly over the two-component beamforming decomposition
with real convex weight $\lambda \in \mathbb{R}$. -/
theorem conjTranspose_beamformingMatrix (lam : ℝ) (VHat VTwiddle : Matrix m d ℂ) :
    (beamformingMatrix lam VHat VTwiddle)ᴴ =
      (lam : ℂ) • VHatᴴ + ((1 - lam : ℝ) : ℂ) • VTwiddleᴴ := by
  ext i j; simp [beamformingMatrix_def]

/-- Column-stacking vectorization (`Matrix.vec`) distributes linearly over the two-component
beamforming decomposition. -/
theorem vec_beamformingMatrix (lam : ℝ) (VHat VTwiddle : Matrix m d ℂ) :
    (beamformingMatrix lam VHat VTwiddle).vec =
      (lam : ℂ) • VHat.vec + ((1 - lam : ℝ) : ℂ) • VTwiddle.vec := by rfl

/-- The two-component causal semantic representation
$\boldsymbol{z}_k^{(t)} = \beta \widehat{\boldsymbol{z}}_k^{(t)} +
(1 - \beta)\widetilde{\boldsymbol{z}}_k^{(t)} \in \mathbb{R}^D$, combining the instantaneous
semantic state $\widehat{\boldsymbol{z}}_k^{(t)}$ with the dynamic causal prediction
$\widetilde{\boldsymbol{z}}_k^{(t)}$. -/
def causalState (beta : ℝ) (zHat zTwiddle : d → ℝ) : d → ℝ :=
  beta • zHat + (1 - beta) • zTwiddle

theorem causalState_def (beta : ℝ) (zHat zTwiddle : d → ℝ) :
    causalState beta zHat zTwiddle = beta • zHat + (1 - beta) • zTwiddle := by rfl

@[simp]
theorem causalState_apply (beta : ℝ) (zHat zTwiddle : d → ℝ) (i : d) :
    causalState beta zHat zTwiddle i = beta * zHat i + (1 - beta) * zTwiddle i := by rfl

@[simp]
theorem causalState_zero (zHat zTwiddle : d → ℝ) :
    causalState 0 zHat zTwiddle = zTwiddle := by ext i; simp

@[simp]
theorem causalState_one (zHat zTwiddle : d → ℝ) :
    causalState 1 zHat zTwiddle = zHat := by ext i; simp

@[simp]
theorem causalState_self (beta : ℝ) (z : d → ℝ) :
    causalState beta z z = z := by
  ext i
  simp only [causalState_apply]
  ring

/-- Complex embedding `toComplexVec` commutes with the two-component causal state combination. -/
theorem toComplexVec_causalState (beta : ℝ) (zHat zTwiddle : d → ℝ) :
    toComplexVec (causalState beta zHat zTwiddle) =
      (beta : ℂ) • toComplexVec zHat + ((1 - beta : ℝ) : ℂ) • toComplexVec zTwiddle := by
  ext i; simp [causalState_def]

end TwoComponentDecomposition

/-! ### Downlink observation model after receive combining -/

section DownlinkObservationModel

variable {κ n m d : Type*}

/-- The desired signal term $\boldsymbol{W}_k^H \boldsymbol{H}_k \sqrt{p_k}\, \boldsymbol{V}_k
\boldsymbol{z}_k \in \mathbb{C}^D$ for user $k$ after receive combining. -/
noncomputable def desiredSignal [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ) (p_k : ℝ) (V_k : Matrix m d ℂ)
    (z_k : d → ℝ) : d → ℂ :=
  (Real.sqrt p_k : ℂ) • ((W_kᴴ * H_k * V_k) *ᵥ toComplexVec z_k)

theorem desiredSignal_def [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ) (p_k : ℝ) (V_k : Matrix m d ℂ)
    (z_k : d → ℝ) :
    desiredSignal W_k H_k p_k V_k z_k =
      (Real.sqrt p_k : ℂ) • ((W_kᴴ * H_k * V_k) *ᵥ toComplexVec z_k) := by rfl

@[simp]
theorem desiredSignal_zero_state [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ) (p_k : ℝ) (V_k : Matrix m d ℂ) :
    desiredSignal W_k H_k p_k V_k 0 = 0 := by simp [desiredSignal_def]

@[simp]
theorem desiredSignal_zero_power [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ) (V_k : Matrix m d ℂ) (z_k : d → ℝ) :
    desiredSignal W_k H_k 0 V_k z_k = 0 := by simp [desiredSignal_def]

/-- The multi-user interference term
$\boldsymbol{W}_k^H \boldsymbol{H}_k \sum_{i \neq k} \sqrt{p_i}\, \boldsymbol{V}_i \boldsymbol{z}_i
\in \mathbb{C}^D$ experienced by user $k$ after receive combining. -/
noncomputable def multiUserInterference [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) : d → ℂ :=
  (W_kᴴ * H_k) *ᵥ ∑ i ∈ Finset.univ.erase k, (Real.sqrt (p i) : ℂ) • (V i *ᵥ toComplexVec (z i))

theorem multiUserInterference_def [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) :
    multiUserInterference k W_k H_k p V z =
      (W_kᴴ * H_k) *ᵥ
        ∑ i ∈ Finset.univ.erase k, (Real.sqrt (p i) : ℂ) • (V i *ᵥ toComplexVec (z i)) := by rfl

@[simp]
theorem multiUserInterference_subsingleton [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) :
    multiUserInterference k W_k H_k p V z = 0 := by
  have hEmpty : Finset.univ.erase k = ∅ := by
    ext i; simp [Subsingleton.elim i k]
  simp [multiUserInterference_def, hEmpty]

/-- The combined receiver noise vector $\boldsymbol{W}_k^H \boldsymbol{v}_k \in \mathbb{C}^D$
at user $k$. -/
def combinedNoise [Fintype n] (W_k : Matrix n d ℂ) (v_k : n → ℂ) : d → ℂ :=
  W_kᴴ *ᵥ v_k

theorem combinedNoise_def [Fintype n] (W_k : Matrix n d ℂ) (v_k : n → ℂ) :
    combinedNoise W_k v_k = W_kᴴ *ᵥ v_k := by rfl

@[simp]
theorem combinedNoise_zero [Fintype n] (W_k : Matrix n d ℂ) :
    combinedNoise W_k 0 = 0 := by simp [combinedNoise_def]

/-- The downlink received signal at user $k$ after receive combining:
$$\boldsymbol{y}_k = \boldsymbol{W}_k^H \boldsymbol{H}_k \sqrt{p_k}\, \boldsymbol{V}_k
\boldsymbol{z}_k + \boldsymbol{W}_k^H \boldsymbol{H}_k \sum_{i \neq k} \sqrt{p_i}\,
\boldsymbol{V}_i \boldsymbol{z}_i + \boldsymbol{W}_k^H \boldsymbol{v}_k.$$ -/
noncomputable def receivedSignal [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W : κ → Matrix n d ℂ) (H : κ → Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) (v : κ → n → ℂ) : d → ℂ :=
  desiredSignal (W k) (H k) (p k) (V k) (z k) +
    multiUserInterference k (W k) (H k) p V z +
    combinedNoise (W k) (v k)

theorem receivedSignal_def [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W : κ → Matrix n d ℂ) (H : κ → Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) (v : κ → n → ℂ) :
    receivedSignal k W H p V z v =
      desiredSignal (W k) (H k) (p k) (V k) (z k) +
        multiUserInterference k (W k) (H k) p V z +
        combinedNoise (W k) (v k) := by rfl

/-- **Total transmit superposition identity**: the decomposed received signal equals the receive
combiner $\boldsymbol{W}_k^H$ applied to the channel output of the total downlink superimposed
transmit waveform $\sum_{i \in \mathcal{K}} \sqrt{p_i}\, \boldsymbol{V}_i \boldsymbol{z}_i$
plus antenna noise $\boldsymbol{v}_k$. -/
theorem receivedSignal_eq_conjTranspose_mulVec_total [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W : κ → Matrix n d ℂ) (H : κ → Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) (v : κ → n → ℂ) :
    receivedSignal k W H p V z v =
      (W k)ᴴ *ᵥ
        (H k *ᵥ (∑ i : κ, (Real.sqrt (p i) : ℂ) • (V i *ᵥ toComplexVec (z i))) + v k) := by
  rw [receivedSignal_def, desiredSignal_def, multiUserInterference_def, combinedNoise_def]
  have hSplit :
      (∑ i : κ, (Real.sqrt (p i) : ℂ) • (V i *ᵥ toComplexVec (z i))) =
        (Real.sqrt (p k) : ℂ) • (V k *ᵥ toComplexVec (z k)) +
          ∑ i ∈ Finset.univ.erase k, (Real.sqrt (p i) : ℂ) • (V i *ᵥ toComplexVec (z i)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  rw [hSplit, mulVec_add, mulVec_add, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_smul, mulVec_smul, ← mulVec_mulVec]

/-- **Equal-power factorization**: when all users share a common transmit power $p_i = P$, the
scalar amplitude $\sqrt{P}$ factors cleanly out of the multi-user channel superposition in
`receivedSignal`. -/
theorem receivedSignal_of_const_power [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W : κ → Matrix n d ℂ) (H : κ → Matrix n m ℂ)
    {p : κ → ℝ} {P : ℝ} (hp : ∀ i, p i = P)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) (v : κ → n → ℂ) :
    receivedSignal k W H p V z v =
      (W k)ᴴ *ᵥ
        ((Real.sqrt P : ℂ) • (H k *ᵥ ∑ i : κ, V i *ᵥ toComplexVec (z i)) + v k) := by
  rw [receivedSignal_eq_conjTranspose_mulVec_total]
  congr 2
  simp_rw [hp, ← Finset.smul_sum, mulVec_smul]

/-- **Zero-forcing interference cancellation**: if the effective combined cross-channel
$\boldsymbol{W}_k^H \boldsymbol{H}_k \boldsymbol{V}_i$ annihilates the interfering semantic state
$\boldsymbol{z}_i$ for every $i \neq k$, then multi-user interference at user $k$ vanishes. -/
theorem multiUserInterference_eq_zero_of_effChannel_orthog [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ)
    (h : ∀ i ≠ k, ((W_kᴴ * H_k * V i) *ᵥ toComplexVec (z i)) = 0) :
    multiUserInterference k W_k H_k p V z = 0 := by
  rw [multiUserInterference_def, mulVec_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  rw [mulVec_smul, mulVec_mulVec, h i hik, smul_zero]

/-- If the effective combined cross-channel matrices $\boldsymbol{W}_k^H \boldsymbol{H}_k
\boldsymbol{V}_i$ vanish for all interfering users $i \neq k$, then multi-user interference at
user $k$ vanishes. -/
theorem multiUserInterference_eq_zero_of_effChannel_zero [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ)
    (h : ∀ i ≠ k, W_kᴴ * H_k * V i = 0) :
    multiUserInterference k W_k H_k p V z = 0 := by
  apply multiUserInterference_eq_zero_of_effChannel_orthog
  intro i hik
  rw [h i hik, zero_mulVec]

/-- If the transmit beamformers $\boldsymbol{V}_i$ for all interfering users $i \neq k$ lie in the
nullspace of user $k$'s channel $\boldsymbol{H}_k$, then multi-user interference at user $k$
vanishes. -/
theorem multiUserInterference_eq_zero_of_channel_null [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W_k : Matrix n d ℂ) (H_k : Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ)
    (h : ∀ i ≠ k, H_k * V i = 0) :
    multiUserInterference k W_k H_k p V z = 0 := by
  apply multiUserInterference_eq_zero_of_effChannel_zero
  intro i hik
  rw [Matrix.mul_assoc, h i hik, Matrix.mul_zero]

/-- Under zero-forcing orthogonality on all interfering semantic streams $i \neq k$, user $k$'s
received signal reduces to the desired semantic signal plus combined receiver noise. -/
theorem receivedSignal_eq_desired_add_noise_of_effChannel_orthog [Fintype κ] [DecidableEq κ]
    [Fintype n] [Fintype m] [Fintype d]
    (k : κ) (W : κ → Matrix n d ℂ) (H : κ → Matrix n m ℂ)
    (p : κ → ℝ) (V : κ → Matrix m d ℂ) (z : κ → d → ℝ) (v : κ → n → ℂ)
    (h : ∀ i ≠ k, (((W k)ᴴ * H k * V i) *ᵥ toComplexVec (z i)) = 0) :
    receivedSignal k W H p V z v =
      desiredSignal (W k) (H k) (p k) (V k) (z k) + combinedNoise (W k) (v k) := by
  rw [receivedSignal_def, multiUserInterference_eq_zero_of_effChannel_orthog k _ _ p V z h,
    add_zero]

end DownlinkObservationModel

/-! ### Terahertz multipath channel model -/

section TerahertzChannelModel

variable {n m : Type*}

/-- Complex unit-modulus phase factor $e^{j 2\pi x}$ used for Doppler shifts, propagation delay
phases, and OFDM subcarrier Fourier phases in the terahertz channel model. -/
noncomputable def cexpPhase (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem cexpPhase_def (x : ℝ) :
    cexpPhase x = Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := by rfl

@[simp]
theorem cexpPhase_zero : cexpPhase 0 = 1 := by simp [cexpPhase_def]

/-- Phase factors multiply by adding their normalized phase arguments:
$e^{j 2\pi (x + y)} = e^{j 2\pi x} e^{j 2\pi y}$. -/
theorem cexpPhase_add (x y : ℝ) :
    cexpPhase (x + y) = cexpPhase x * cexpPhase y := by
  simp only [cexpPhase_def]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem norm_cexpPhase (x : ℝ) : ‖cexpPhase x‖ = 1 := by
  simpa [cexpPhase_def] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- Complex conjugation inverts the phase argument: $(e^{j 2\pi x})^* = e^{j 2\pi (-x)}$. -/
theorem star_cexpPhase (x : ℝ) : star (cexpPhase x) = cexpPhase (-x) := by
  simp only [cexpPhase_def]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Uniform Linear Array (ULA) steering vector
$\boldsymbol{a}(\theta) = [1, e^{j 2\pi (d/\lambda)\sin\theta}, \ldots,
e^{j 2\pi (M-1)(d/\lambda)\sin\theta}]^T \in \mathbb{C}^M$ for an $M$-element array with
normalized spacing $d/\lambda$ and angle $\theta$. -/
noncomputable def ulaSteeringVec (M : ℕ) (spacingOverLambda theta : ℝ) : Fin M → ℂ :=
  fun m ↦ cexpPhase ((m : ℝ) * spacingOverLambda * Real.sin theta)

theorem ulaSteeringVec_def (M : ℕ) (spacingOverLambda theta : ℝ) :
    ulaSteeringVec M spacingOverLambda theta =
      fun m : Fin M ↦ cexpPhase ((m : ℝ) * spacingOverLambda * Real.sin theta) := by rfl

@[simp]
theorem ulaSteeringVec_apply (M : ℕ) (spacingOverLambda theta : ℝ) (m : Fin M) :
    ulaSteeringVec M spacingOverLambda theta m =
      cexpPhase ((m : ℝ) * spacingOverLambda * Real.sin theta) := by rfl

theorem norm_ulaSteeringVec_apply (M : ℕ) (spacingOverLambda theta : ℝ) (m : Fin M) :
    ‖ulaSteeringVec M spacingOverLambda theta m‖ = 1 := by
  simp

/-- Inner-product self-norm identity $\boldsymbol{a}(\theta)^H \boldsymbol{a}(\theta) = M$ for
an $M$-element ULA steering vector. -/
theorem star_dotProduct_ulaSteeringVec_self (M : ℕ) (spacingOverLambda theta : ℝ) :
    star (ulaSteeringVec M spacingOverLambda theta) ⬝ᵥ ulaSteeringVec M spacingOverLambda theta =
      (M : ℂ) := by
  simp only [dotProduct, Pi.star_apply, ulaSteeringVec_apply, star_cexpPhase, ← cexpPhase_add,
    neg_add_cancel, cexpPhase_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Single-path rank-1 terahertz MIMO response matrix
$\alpha\, G_t G_r\, p_r(dT_s - \tau)\, e^{j 2\pi \nu t}\, \boldsymbol{a}_r(\theta)
\boldsymbol{a}_t(\phi)^T \in \mathbb{C}^{N \times M}$. -/
noncomputable def pathResponseMatrix
    (alpha : ℂ) (Gt Gr prVal nu t : ℝ) (ar : n → ℂ) (atVec : m → ℂ) : Matrix n m ℂ :=
  (alpha * (Gt : ℂ) * (Gr : ℂ) * (prVal : ℂ) * cexpPhase (nu * t)) • vecMulVec ar atVec

theorem pathResponseMatrix_def
    (alpha : ℂ) (Gt Gr prVal nu t : ℝ) (ar : n → ℂ) (atVec : m → ℂ) :
    pathResponseMatrix alpha Gt Gr prVal nu t ar atVec =
      (alpha * (Gt : ℂ) * (Gr : ℂ) * (prVal : ℂ) * cexpPhase (nu * t)) • vecMulVec ar atVec := by
  rfl

@[simp]
theorem pathResponseMatrix_apply
    (alpha : ℂ) (Gt Gr prVal nu t : ℝ) (ar : n → ℂ) (atVec : m → ℂ) (i : n) (j : m) :
    pathResponseMatrix alpha Gt Gr prVal nu t ar atVec i j =
      (alpha * (Gt : ℂ) * (Gr : ℂ) * (prVal : ℂ) * cexpPhase (nu * t)) * (ar i * atVec j) := by
  simp [pathResponseMatrix_def, vecMulVec_apply]

/-- Terahertz channel matrix $\boldsymbol{H}_d \in \mathbb{C}^{N \times M}$ at multipath delay
tap $d$, decomposed into the line-of-sight (LOS, subscript $0$) component and $P$ non-line-of-sight
(NLOS) multipath components:
$$\boldsymbol{H}_d = \alpha_0 G_t G_r p_r(dT_s - \tau_0) e^{j 2\pi \nu_0 t}
\boldsymbol{a}_r(\theta_0)\boldsymbol{a}_t(\phi_0)^T + \sum_{i=1}^P \alpha_i G_t G_r
p_r(dT_s - \tau_i) e^{j 2\pi \nu_i t} \boldsymbol{a}_r(\theta_i)\boldsymbol{a}_t(\phi_i)^T.$$ -/
noncomputable def thzDelayChannel
    (P : ℕ) (alpha0 : ℂ) (Gt Gr pr0 nu0 t : ℝ) (ar0 : n → ℂ) (at0 : m → ℂ)
    (alpha : Fin P → ℂ) (pr nu : Fin P → ℝ)
    (ar : Fin P → n → ℂ) (atVec : Fin P → m → ℂ) : Matrix n m ℂ :=
  pathResponseMatrix alpha0 Gt Gr pr0 nu0 t ar0 at0 +
    ∑ i : Fin P, pathResponseMatrix (alpha i) Gt Gr (pr i) (nu i) t (ar i) (atVec i)

theorem thzDelayChannel_def
    (P : ℕ) (alpha0 : ℂ) (Gt Gr pr0 nu0 t : ℝ) (ar0 : n → ℂ) (at0 : m → ℂ)
    (alpha : Fin P → ℂ) (pr nu : Fin P → ℝ)
    (ar : Fin P → n → ℂ) (atVec : Fin P → m → ℂ) :
    thzDelayChannel P alpha0 Gt Gr pr0 nu0 t ar0 at0 alpha pr nu ar atVec =
      pathResponseMatrix alpha0 Gt Gr pr0 nu0 t ar0 at0 +
        ∑ i : Fin P, pathResponseMatrix (alpha i) Gt Gr (pr i) (nu i) t (ar i) (atVec i) := by
  rfl

@[simp]
theorem thzDelayChannel_zero_nlos
    (alpha0 : ℂ) (Gt Gr pr0 nu0 t : ℝ) (ar0 : n → ℂ) (at0 : m → ℂ)
    (alpha : Fin 0 → ℂ) (pr nu : Fin 0 → ℝ)
    (ar : Fin 0 → n → ℂ) (atVec : Fin 0 → m → ℂ) :
    thzDelayChannel 0 alpha0 Gt Gr pr0 nu0 t ar0 at0 alpha pr nu ar atVec =
      pathResponseMatrix alpha0 Gt Gr pr0 nu0 t ar0 at0 := by simp [thzDelayChannel_def]

/-- Complex line-of-sight (LOS) terahertz path gain:
$$\alpha_0 = \frac{c}{4\pi f r}\, e^{-\kappa(f) r / 2}\, e^{-j 2\pi f \tau_0},$$
where $c$ is the speed of light, $f$ is the operating carrier frequency, $r$ is the BS-to-UE
distance, $\kappa(f)$ is the molecular absorption coefficient, and $\tau_0$ is the LOS delay. -/
noncomputable def losChannelGain (c f r kappaF tau0 : ℝ) : ℂ :=
  (((c / (4 * Real.pi * f * r)) * Real.exp (-(kappaF * r) / 2) : ℝ) : ℂ) *
    cexpPhase (-(f * tau0))

theorem losChannelGain_def (c f r kappaF tau0 : ℝ) :
    losChannelGain c f r kappaF tau0 =
      (((c / (4 * Real.pi * f * r)) * Real.exp (-(kappaF * r) / 2) : ℝ) : ℂ) *
        cexpPhase (-(f * tau0)) := by rfl

/-- For physical propagation parameters $c \ge 0$, $f > 0$, $r > 0$, the magnitude of the LOS
channel gain $\alpha_0$ equals the product of the free-space Friis factor $\frac{c}{4\pi f r}$
and the molecular absorption attenuation $e^{-\kappa(f) r / 2}$. -/
theorem norm_losChannelGain {c f r : ℝ} (hc : 0 ≤ c) (hf : 0 < f) (hr : 0 < r)
    (kappaF tau0 : ℝ) :
    ‖losChannelGain c f r kappaF tau0‖ =
      (c / (4 * Real.pi * f * r)) * Real.exp (-(kappaF * r) / 2) := by
  rw [losChannelGain_def, norm_mul, norm_cexpPhase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (div_nonneg hc (by positivity)) (Real.exp_nonneg _)

/-- For strictly positive speed of light $c > 0$, carrier frequency $f > 0$, and distance $r > 0$,
the LOS terahertz path gain has strictly positive magnitude. -/
theorem norm_losChannelGain_pos {c f r : ℝ} (hc : 0 < c) (hf : 0 < f) (hr : 0 < r)
    (kappaF tau0 : ℝ) :
    0 < ‖losChannelGain c f r kappaF tau0‖ := by
  rw [norm_losChannelGain hc.le hf hr]
  positivity

/-- Higher molecular absorption $\kappa_1 \le \kappa_2$ monotonically attenuates the magnitude
of the LOS terahertz channel gain. -/
theorem norm_losChannelGain_anti_kappa {c f r kappa₁ kappa₂ : ℝ}
    (hc : 0 ≤ c) (hf : 0 < f) (hr : 0 < r) (hkappa : kappa₁ ≤ kappa₂) (tau0 : ℝ) :
    ‖losChannelGain c f r kappa₂ tau0‖ ≤ ‖losChannelGain c f r kappa₁ tau0‖ := by
  rw [norm_losChannelGain hc hf hr, norm_losChannelGain hc hf hr]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hc (by positivity))
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hkappa hr.le]

/-- Subcarrier frequency-domain terahertz channel matrix:
$$\boldsymbol{H}_f = \sum_{d=0}^{N_p - 1} \boldsymbol{H}_d\, e^{-j 2\pi f d / N_s}.$$ -/
noncomputable def thzSubcarrierChannel
    (Np : ℕ) (Hd : Fin Np → Matrix n m ℂ) (f : ℝ) (Ns : ℕ) : Matrix n m ℂ :=
  ∑ d : Fin Np, cexpPhase (-(f * (d : ℝ) / (Ns : ℝ))) • Hd d

theorem thzSubcarrierChannel_def
    (Np : ℕ) (Hd : Fin Np → Matrix n m ℂ) (f : ℝ) (Ns : ℕ) :
    thzSubcarrierChannel Np Hd f Ns =
      ∑ d : Fin Np, cexpPhase (-(f * (d : ℝ) / (Ns : ℝ))) • Hd d := by rfl

@[simp]
theorem thzSubcarrierChannel_zero_freq
    (Np : ℕ) (Hd : Fin Np → Matrix n m ℂ) (Ns : ℕ) :
    thzSubcarrierChannel Np Hd 0 Ns = ∑ d : Fin Np, Hd d := by simp [thzSubcarrierChannel_def]

end TerahertzChannelModel

/-! ### LMMSE channel decomposition and posterior mode characterization -/

section LmmseAndPosteriorMode

variable {n m : Type*}

/-- Additive decomposition of user $k$'s downlink channel into the uplink-pilot LMMSE estimate
$\widehat{\boldsymbol{H}}_k$ and the orthogonal estimation-error / time-varying component
$\widetilde{\boldsymbol{H}}_k$:
$\boldsymbol{H}_k = \widehat{\boldsymbol{H}}_k + \widetilde{\boldsymbol{H}}_k$. -/
def lmmseChannelSum (HHat HTwiddle : Matrix n m ℂ) : Matrix n m ℂ :=
  HHat + HTwiddle

theorem lmmseChannelSum_def (HHat HTwiddle : Matrix n m ℂ) :
    lmmseChannelSum HHat HTwiddle = HHat + HTwiddle := by rfl

@[simp]
theorem lmmseChannelSum_apply (HHat HTwiddle : Matrix n m ℂ) (i : n) (j : m) :
    lmmseChannelSum HHat HTwiddle i j = HHat i j + HTwiddle i j := by rfl

/-- **Pythagorean Gram decomposition**: when the LMMSE channel estimate $\widehat{\boldsymbol{H}}_k$
and error $\widetilde{\boldsymbol{H}}_k$ lie in orthogonal row subspaces
($\widehat{\boldsymbol{H}}_k \widetilde{\boldsymbol{H}}_k^H = 0$), the outer Gram matrix of
$\boldsymbol{H}_k = \widehat{\boldsymbol{H}}_k + \widetilde{\boldsymbol{H}}_k$ splits without
cross terms as $\widehat{\boldsymbol{H}}_k \widehat{\boldsymbol{H}}_k^H +
\widetilde{\boldsymbol{H}}_k \widetilde{\boldsymbol{H}}_k^H$. -/
theorem mul_conjTranspose_lmmseChannelSum_of_orthog [Fintype m]
    {HHat HTwiddle : Matrix n m ℂ} (h : HHat * HTwiddleᴴ = 0) :
    lmmseChannelSum HHat HTwiddle * (lmmseChannelSum HHat HTwiddle)ᴴ =
      HHat * HHatᴴ + HTwiddle * HTwiddleᴴ := by
  have hAdj : HTwiddle * HHatᴴ = 0 := by
    have h1 := congr_arg conjTranspose h
    simpa [conjTranspose_mul, conjTranspose_conjTranspose] using h1
  calc
    lmmseChannelSum HHat HTwiddle * (lmmseChannelSum HHat HTwiddle)ᴴ
      = (HHat + HTwiddle) * (HHatᴴ + HTwiddleᴴ) := by
          rw [lmmseChannelSum_def, conjTranspose_add]
    _ = HHat * HHatᴴ + HHat * HTwiddleᴴ + (HTwiddle * HHatᴴ + HTwiddle * HTwiddleᴴ) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = HHat * HHatᴴ + HTwiddle * HTwiddleᴴ := by
          rw [h, hAdj, add_zero, zero_add]

/-- **Frobenius trace additivity under trace orthogonality**: if
$\mathrm{tr}(\widehat{\boldsymbol{H}}_k \widetilde{\boldsymbol{H}}_k^H) = 0$ and
$\mathrm{tr}(\widetilde{\boldsymbol{H}}_k \widehat{\boldsymbol{H}}_k^H) = 0$, then
$\mathrm{tr}(\boldsymbol{H}_k \boldsymbol{H}_k^H) =
\mathrm{tr}(\widehat{\boldsymbol{H}}_k \widehat{\boldsymbol{H}}_k^H) +
\mathrm{tr}(\widetilde{\boldsymbol{H}}_k \widetilde{\boldsymbol{H}}_k^H)$. -/
theorem trace_mul_conjTranspose_lmmseChannelSum_of_trace_orthog [Fintype n] [Fintype m]
    {HHat HTwiddle : Matrix n m ℂ}
    (h₁ : (HHat * HTwiddleᴴ).trace = 0) (h₂ : (HTwiddle * HHatᴴ).trace = 0) :
    (lmmseChannelSum HHat HTwiddle * (lmmseChannelSum HHat HTwiddle)ᴴ).trace =
      (HHat * HHatᴴ).trace + (HTwiddle * HTwiddleᴴ).trace := by
  have hExpand :
      lmmseChannelSum HHat HTwiddle * (lmmseChannelSum HHat HTwiddle)ᴴ =
        (HHat * HHatᴴ + HHat * HTwiddleᴴ) + (HTwiddle * HHatᴴ + HTwiddle * HTwiddleᴴ) := by
    rw [lmmseChannelSum_def, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [hExpand, trace_add, trace_add, trace_add, h₁, h₂, add_zero, zero_add]

variable {α β : Type*}

/-- Posterior mode characterization:
$[\widetilde{\boldsymbol{V}}_k^t, \widetilde{\boldsymbol{z}}_k^t] =
\arg\max_{\widetilde{\boldsymbol{V}}_k, \widetilde{\boldsymbol{z}}_k}
p(\boldsymbol{z}_k, \boldsymbol{V}_k \mid \mathcal{H}^{0:t-1}, \mathcal{Z}^{0:t-1})$. -/
def IsPosteriorMode (postDensity : α × β → ℝ) (vMode : α) (zMode : β) : Prop :=
  ∀ v z, postDensity (v, z) ≤ postDensity (vMode, zMode)

theorem isPosteriorMode_def (postDensity : α × β → ℝ) (vMode : α) (zMode : β) :
    IsPosteriorMode postDensity vMode zMode ↔
      ∀ v z, postDensity (v, z) ≤ postDensity (vMode, zMode) := Iff.rfl

@[simp]
theorem isPosteriorMode_iff (postDensity : α × β → ℝ) (vMode : α) (zMode : β) :
    IsPosteriorMode postDensity vMode zMode ↔
      ∀ v z, postDensity (v, z) ≤ postDensity (vMode, zMode) := Iff.rfl

/-- For a strictly positive posterior density $p(\boldsymbol{z}_k, \boldsymbol{V}_k \mid
\mathcal{H}^{0:t-1}, \mathcal{Z}^{0:t-1}) > 0$, maximizing the posterior density is equivalent to
maximizing the log-posterior $\log p(\boldsymbol{z}_k, \boldsymbol{V}_k \mid
\mathcal{H}^{0:t-1}, \mathcal{Z}^{0:t-1})$. -/
theorem isPosteriorMode_iff_log_le {postDensity : α × β → ℝ}
    (hpos : ∀ v z, 0 < postDensity (v, z)) (vMode : α) (zMode : β) :
    IsPosteriorMode postDensity vMode zMode ↔
      ∀ v z, Real.log (postDensity (v, z)) ≤ Real.log (postDensity (vMode, zMode)) := by
  simp_rw [isPosteriorMode_iff]
  exact ⟨fun h v z ↦ Real.log_le_log (hpos v z) (h v z),
    fun h v z ↦ (Real.log_le_log_iff (hpos v z) (hpos vMode zMode)).mp (h v z)⟩

/-- When the posterior distribution factorizes as a product $p(\boldsymbol{V}, \boldsymbol{z}) =
p_V(\boldsymbol{V})\, p_Z(\boldsymbol{z})$ of nonnegative marginals with strictly positive mode
values, a pair $(\widetilde{\boldsymbol{V}}_k^t, \widetilde{\boldsymbol{z}}_k^t)$ is a joint
posterior mode if and only if each component maximizes its respective marginal posterior. -/
theorem isPosteriorMode_prod_iff {pV : α → ℝ} {pZ : β → ℝ} {vMode : α} {zMode : β}
    (hpV : ∀ v, 0 ≤ pV v) (hpZ : ∀ z, 0 ≤ pZ z)
    (hvMode : 0 < pV vMode) (hzMode : 0 < pZ zMode) :
    IsPosteriorMode (fun x : α × β ↦ pV x.1 * pZ x.2) vMode zMode ↔
      (∀ v, pV v ≤ pV vMode) ∧ (∀ z, pZ z ≤ pZ zMode) := by
  rw [isPosteriorMode_iff]
  constructor
  · intro h
    exact ⟨fun v ↦ le_of_mul_le_mul_right (h v zMode) hzMode,
      fun z ↦ le_of_mul_le_mul_left (h vMode z) hvMode⟩
  · rintro ⟨hV, hZ⟩ v z
    calc
      pV v * pZ z ≤ pV v * pZ zMode := mul_le_mul_of_nonneg_left (hZ z) (hpV v)
      _ ≤ pV vMode * pZ zMode := mul_le_mul_of_nonneg_right (hV v) (hpZ zMode)

end LmmseAndPosteriorMode

end Papers.arxiv_2303_08017
