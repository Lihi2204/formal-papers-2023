module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi,
   Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, Ahmed Elzanaty, "MU-Massive MIMO with Multiple
   RISs: SINR Maximization and Asymptotic Analysis", arXiv:2303.04272 (v2),
   https://arxiv.org/abs/2303.04272v2, DOI: https://doi.org/10.1109/LWC.2023.3256187. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04272.SystemModel
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# BS-UE-ZF Beamforming and Finite-Antenna RIS Phase Optimization

This module formalizes the finite-antenna portion of Section III-A of `arXiv:2303.04272v2`
(*MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis*), covering BS-UE
zero-forcing (ZF) beamforming, unit-power column normalization, and RIS phase optimization under
standard Lean axioms:
- The composite BS-to-UE channel matrix $\mathbf{Q}_1$, the BS-UE-ZF beamforming matrix
  $\mathbf{W}_{\mathrm{ZF}} = \mathbf{Q}_1^H (\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$ (Eq. (5),
  `eq:UEZF`), the antenna-count feasibility bound $M \ge U_b + U_d$, complete elimination of
  inter-user interference at all blocked and direct UEs, and both unnormalized and unit-power
  normalized blocked-UE SINR formulas.
- The ZF blocked-UE SINR factorization in terms of $\mathbf{v}_k$ and $\mathbf{q}_{k,\ell}$
  (Eq. (6), `eq_SINR_zf`), the sum-SINR quadratic form and Rayleigh-quotient maximum-eigenvalue
  optimality (Eq. (7), `prob_v_k`), and the closed-form optimal phase shifts for $L_k = 1$
  (Eq. (8), `eq_phi_opt`).

The asymptotic analysis as $M \to \infty$ (Proposition 1 and Corollary 1) is formalized in
`Papers.arxiv_2303_04272.BsUeZfAsymptotics`.

## Main declarations

- `Papers.arxiv_2303_04272.UeIdx` / `Papers.arxiv_2303_04272.bsUeChannelMatrix` /
  `Papers.arxiv_2303_04272.bsUeZfMatrix`: Eq. (5) (`eq:UEZF`).
- `Papers.arxiv_2303_04272.card_le_of_isUnit_bsUeGram` /
  `Papers.arxiv_2303_04272.bsUeZf_zero_interference_blocked` /
  `Papers.arxiv_2303_04272.bsUeZf_zero_interference_direct`: feasibility $M \ge U_b + U_d$ and
  complete interference cancellation.
- `Papers.arxiv_2303_04272.bsUeZf_blockedSINR_eq_one_div` /
  `Papers.arxiv_2303_04272.bsUeZfNormalizedBlockedBeamformer` /
  `Papers.arxiv_2303_04272.bsUeZf_normalized_blockedSINR_eq`: unnormalized and unit-power
  normalized blocked-UE SINR expressions.
- `Papers.arxiv_2303_04272.bsUeQVec` / `Papers.arxiv_2303_04272.bsUeZf_blockedSINR_eq_qVec`:
  Eq. (6) (`eq_SINR_zf`).
- `Papers.arxiv_2303_04272.bsUeSumOuterProd` /
  `Papers.arxiv_2303_04272.sum_norm_sq_vecPairing_le_maxEigenvalue` /
  `Papers.arxiv_2303_04272.exists_unit_vec_eq_maxEigenvalue` /
  `Papers.arxiv_2303_04272.sum_norm_sq_vecPairing_eq_maxEigenvalue_of_eigenvector`: Eq. (7)
  (`prob_v_k`).
- `Papers.arxiv_2303_04272.optimalSingleUePhase` /
  `Papers.arxiv_2303_04272.optimalSingleUePhase_achieves_max`: Eq. (8) (`eq_phi_opt`).
- `Papers.arxiv_2303_04272.bsUeZf_normalized_vs_unnormalized_witness`: finite-$M$ non-vacuity
  and RIS phase-dependence witness comparing unnormalized collapse vs. unit-power normalization.

## Source correspondence

- Section III-A (`Zeinalpour_WCL2022-1976.tex:433-466`, `arXiv:2303.04272v2`):
  - Eq. (5) (lines 435–443) ↔ `bsUeChannelMatrix`, `bsUeZfMatrix`,
    `bsUeChannelMatrix_mul_bsUeZfMatrix`, `card_le_of_isUnit_bsUeGram`,
    `bsUeZf_zero_interference_blocked`, `bsUeZf_zero_interference_direct`,
    `bsUeZf_blockedSINR_eq_one_div`, `bsUeZf_normalized_blockedSINR_eq`,
    `bsUeZf_normalized_vs_unnormalized_witness`
  - Eq. (6) (lines 444–452) ↔ `bsUeQVec`, `bsUeZf_sinr_eq_qVec`,
    `bsUeZf_blockedSINR_eq_qVec`
  - Eq. (7) (lines 454–462) ↔ `bsUeSumOuterProd`,
    `sum_norm_sq_vecPairing_eq_quadForm_re`, `sum_norm_sq_vecPairing_le_maxEigenvalue`,
    `exists_unit_vec_eq_maxEigenvalue`, `sum_norm_sq_vecPairing_eq_maxEigenvalue_of_eigenvector`
  - Eq. (8) (lines 463–466) ↔ `optimalSingleUePhase`,
    `norm_risPhaseVec_pairing_sq_le`, `optimalSingleUePhase_achieves_max`

## Formalization Notes

- Section III-A (`Zeinalpour_WCL2022-1976.tex:438-466`, `arXiv:2303.04272v2`): Under the literal
  unnormalized ZF matrix $\mathbf{W}_{\mathrm{ZF}} = \mathbf{Q}_1^H (\mathbf{Q}_1
  \mathbf{Q}_1^H)^{-1}$ in Eq. (5), $\mathbf{g}_{k,\ell}^H \mathbf{w}_{b,k,\ell} = 1$, so
  $\mathrm{SINR}_{b,k,\ell} = 1 / \sigma_{k,\ell}^2$ identically independent of $\mathbf{\Phi}_k$
  (`bsUeZf_blockedSINR_eq_one_div`). Alongside the verbatim algebraic factorization
  (`bsUeZf_blockedSINR_eq_qVec`) and single-step updates (Eqs. (7)–(8)), we formalize the
  unit-power column-normalized beamformers `bsUeZfNormalizedBlockedBeamformer` and
  `bsUeZfNormalizedDirectBeamformer`, whose finite-$M$ blocked-UE SINR equals
  $1 / (\mathrm{Re}((\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}_{(k,\ell),(k,\ell)}) \sigma_{k,\ell}^2)$
  (`bsUeZf_normalized_blockedSINR_eq`, witnessed at finite $M$ in
  `bsUeZf_normalized_vs_unnormalized_witness`).
-/

public section

namespace Papers.arxiv_2303_04272

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: BS-UE-ZF Matrix, Interference Cancellation, and Power Normalization -/

/-- Index type for all scheduled UEs in the multi-RIS downlink: blocked UEs `(k, ℓ)` served via
the $k$-th RIS together with $U_d$ direct UEs. -/
abbrev UeIdx {K : ℕ} (L : Fin K → ℕ) (U_d : ℕ) :=
  (Σ k : Fin K, Fin (L k)) ⊕ Fin U_d

theorem card_ueIdx_eq {K : ℕ} (L : Fin K → ℕ) (U_d : ℕ) :
    Fintype.card (UeIdx L U_d) = (∑ k : Fin K, L k) + U_d := by
  simp [UeIdx]

/-- Composite channel matrix $\mathbf{Q}_1 \in \mathbb{C}^{(U_b + U_d) \times M}$ whose rows are
the conjugate transposes $\mathbf{g}_{k,\ell}^H$ of the effective blocked-UE channels followed by
the conjugate transposes $\mathbf{h}_{d,u}^H$ of the direct-UE channels. -/
noncomputable def bsUeChannelMatrix {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    Matrix (UeIdx L U_d) (Fin M) ℂ :=
  Matrix.of fun idx m ↦
    match idx with
    | Sum.inl ⟨k, ℓ⟩ => star (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ) m)
    | Sum.inr u => star (h_d u m)

@[simp]
theorem bsUeChannelMatrix_apply_inl {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) (m : Fin M) :
    bsUeChannelMatrix H φ h_b h_d (Sum.inl ⟨k, ℓ⟩) m =
      star (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ) m) := by rfl

@[simp]
theorem bsUeChannelMatrix_apply_inr {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) (m : Fin M) :
    bsUeChannelMatrix H φ h_b h_d (Sum.inr u) m = star (h_d u m) := by rfl

/-- BS-UE zero-forcing beamforming matrix $\mathbf{W}_{\mathrm{ZF}} =
\mathbf{Q}_1^H (\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$ (right Moore–Penrose pseudoinverse of
$\mathbf{Q}_1$). -/
noncomputable def bsUeZfMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Q1 : Matrix ι (Fin M) ℂ) : Matrix (Fin M) ι ℂ :=
  Q1ᴴ * (Q1 * Q1ᴴ)⁻¹

theorem bsUeZfMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Q1 : Matrix ι (Fin M) ℂ) :
    bsUeZfMatrix Q1 = Q1ᴴ * (Q1 * Q1ᴴ)⁻¹ := by rfl

/-- Blocked-UE beamforming vector $\mathbf{w}_{b,k,\ell}$ extracted from the $(k,\ell)$-th column
of the BS-UE-ZF matrix $\mathbf{W}_{\mathrm{ZF}}$. -/
noncomputable def bsUeZfBlockedBeamformer {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) : Fin M → ℂ :=
  fun m ↦ bsUeZfMatrix (bsUeChannelMatrix H φ h_b h_d) m (Sum.inl ⟨k, ℓ⟩)

@[simp]
theorem bsUeZfBlockedBeamformer_apply {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) (m : Fin M) :
    bsUeZfBlockedBeamformer H φ h_b h_d k ℓ m =
      bsUeZfMatrix (bsUeChannelMatrix H φ h_b h_d) m (Sum.inl ⟨k, ℓ⟩) := by rfl

/-- Direct-UE beamforming vector $\mathbf{w}_{d,u}$ extracted from the $u$-th direct column of
the BS-UE-ZF matrix $\mathbf{W}_{\mathrm{ZF}}$. -/
noncomputable def bsUeZfDirectBeamformer {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) : Fin M → ℂ :=
  fun m ↦ bsUeZfMatrix (bsUeChannelMatrix H φ h_b h_d) m (Sum.inr u)

@[simp]
theorem bsUeZfDirectBeamformer_apply {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) (m : Fin M) :
    bsUeZfDirectBeamformer H φ h_b h_d u m =
      bsUeZfMatrix (bsUeChannelMatrix H φ h_b h_d) m (Sum.inr u) := by rfl

theorem bsUeZfBlockedBeamformer_eq_mulVec_single {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) :
    bsUeZfBlockedBeamformer H φ h_b h_d k ℓ =
      (bsUeZfMatrix (bsUeChannelMatrix H φ h_b h_d)).mulVec
        (Pi.single (Sum.inl ⟨k, ℓ⟩) 1) := by
  ext m
  simp [Matrix.mulVec_single]

theorem bsUeZfDirectBeamformer_eq_mulVec_single {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) :
    bsUeZfDirectBeamformer H φ h_b h_d u =
      (bsUeZfMatrix (bsUeChannelMatrix H φ h_b h_d)).mulVec
        (Pi.single (Sum.inr u) 1) := by
  ext m
  simp [Matrix.mulVec_single]

/-- Right-inverse property of BS-UE-ZF beamforming: whenever $\mathbf{Q}_1 \mathbf{Q}_1^H$ is
nonsingular, $\mathbf{Q}_1 \mathbf{W}_{\mathrm{ZF}} = \mathbf{I}$. -/
theorem bsUeChannelMatrix_mul_bsUeZfMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Q1 : Matrix ι (Fin M) ℂ) (hdet : IsUnit (Q1 * Q1ᴴ).det) :
    Q1 * bsUeZfMatrix Q1 = 1 := by
  rw [bsUeZfMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

/-- Gram identity for the BS-UE-ZF matrix: whenever $\mathbf{Q}_1 \mathbf{Q}_1^H$ is nonsingular,
$\mathbf{W}_{\mathrm{ZF}}^H \mathbf{W}_{\mathrm{ZF}} = (\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$. -/
theorem bsUeZfMatrix_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Q1 : Matrix ι (Fin M) ℂ) (hdet : IsUnit (Q1 * Q1ᴴ).det) :
    (bsUeZfMatrix Q1)ᴴ * bsUeZfMatrix Q1 = (Q1 * Q1ᴴ)⁻¹ := by
  have hG_herm : (Q1 * Q1ᴴ)ᴴ = Q1 * Q1ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hG_inv_herm : ((Q1 * Q1ᴴ)⁻¹)ᴴ = (Q1 * Q1ᴴ)⁻¹ := by
    have hmul : ((Q1 * Q1ᴴ)⁻¹)ᴴ * (Q1 * Q1ᴴ) = 1 := by
      have h := congrArg Matrix.conjTranspose (Matrix.mul_nonsing_inv (Q1 * Q1ᴴ) hdet)
      rw [Matrix.conjTranspose_mul, hG_herm, Matrix.conjTranspose_one] at h
      exact h
    exact (Matrix.inv_eq_left_inv hmul).symm
  rw [bsUeZfMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hG_inv_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Q1 Q1ᴴ, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one]

/-- Necessary antenna-count condition $M \ge |\iota|$ (in particular $M \ge U_b + U_d$) for the
Gram matrix $\mathbf{Q}_1 \mathbf{Q}_1^H$ to be invertible. -/
theorem card_le_of_isUnit_bsUeGram {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Q1 : Matrix ι (Fin M) ℂ) (hdet : IsUnit (Q1 * Q1ᴴ).det) :
    Fintype.card ι ≤ M := by
  have h1 : (Q1 * Q1ᴴ).rank = Fintype.card ι :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  have h2 : (Q1 * Q1ᴴ).rank ≤ Q1.rank := Matrix.rank_mul_le_left Q1 Q1ᴴ
  have h3 : Q1.rank ≤ Fintype.card (Fin M) := Matrix.rank_le_card_width Q1
  simpa using h1.symm.trans_le (h2.trans h3)

/-- Explicit antenna-count feasibility bound $U_b + U_d \le M$ for the multi-RIS composite channel
matrix $\mathbf{Q}_1$. -/
theorem sum_users_le_antennas_of_isUnit_bsUeGram {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    (∑ k : Fin K, L k) + U_d ≤ M := by
  rw [← card_ueIdx_eq L U_d]
  exact card_le_of_isUnit_bsUeGram (bsUeChannelMatrix H φ h_b h_d) hdet

private lemma bsUeChannelMatrix_mul_apply_inl {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (W : Matrix (Fin M) (UeIdx L U_d) ℂ) (k : Fin K) (ℓ : Fin (L k)) (j : UeIdx L U_d) :
    (bsUeChannelMatrix H φ h_b h_d * W) (Sum.inl ⟨k, ℓ⟩) j =
      vecPairing (h_b k ℓ) ((risDiagMatrix (φ k) * (H k)ᴴ).mulVec (fun m ↦ W m j)) := by
  rw [← vecPairing_effectiveBlockedChannel]
  simp [Matrix.mul_apply, vecPairing_def]

private lemma bsUeChannelMatrix_mul_apply_inr {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (W : Matrix (Fin M) (UeIdx L U_d) ℂ) (u : Fin U_d) (j : UeIdx L U_d) :
    (bsUeChannelMatrix H φ h_b h_d * W) (Sum.inr u) j =
      vecPairing (h_d u) (fun m ↦ W m j) := by
  simp [Matrix.mul_apply, vecPairing_def]

/-- Self-pairing identity $\mathbf{v}^H \mathbf{v} = \sum_i |v_i|^2$ as a complex scalar. -/
theorem vecPairing_self_eq_sum_norm_sq {N : ℕ} (v : Fin N → ℂ) :
    vecPairing v v = ((∑ i : Fin N, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [vecPairing_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Under nonsingular $\mathbf{Q}_1 \mathbf{Q}_1^H$, BS-UE-ZF beamforming eliminates all
inter-user interference at every blocked UE $(k,\ell)$ and reduces its SINR to the interference-
free ZF expression. -/
theorem bsUeZf_zero_interference_blocked {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (k : Fin K) (ℓ : Fin (L k))
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    blockedInterferencePower (H k) (φ k) (h_b k ℓ)
        (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) k ℓ = 0 ∧
      blockedSINR (H k) (φ k) (h_b k ℓ)
        (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) σ_sq k ℓ =
      ‖vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ)‖ ^ 2 / σ_sq := by
  set Q1 := bsUeChannelMatrix H φ h_b h_d
  have hmul : Q1 * bsUeZfMatrix Q1 = 1 := bsUeChannelMatrix_mul_bsUeZfMatrix Q1 hdet
  have hzero := blockedSINR_of_zero_interference (H k) (φ k) (h_b k ℓ)
    (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) σ_sq k ℓ
    (fun m hm i ↦ by
      have hne : (Sum.inl ⟨k, ℓ⟩ : UeIdx L U_d) ≠ Sum.inl ⟨m, i⟩ := by
        intro heq
        exact hm (congrArg Sigma.fst (Sum.inl.inj heq)).symm
      have h1 := congrFun (congrFun hmul (Sum.inl ⟨k, ℓ⟩)) (Sum.inl ⟨m, i⟩)
      rw [bsUeChannelMatrix_mul_apply_inl, Matrix.one_apply_ne hne] at h1
      exact h1)
    (fun i hi ↦ by
      have hne : (Sum.inl ⟨k, ℓ⟩ : UeIdx L U_d) ≠ Sum.inl ⟨k, i⟩ := by
        intro heq
        exact hi (eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2).symm
      have h1 := congrFun (congrFun hmul (Sum.inl ⟨k, ℓ⟩)) (Sum.inl ⟨k, i⟩)
      rw [bsUeChannelMatrix_mul_apply_inl, Matrix.one_apply_ne hne] at h1
      exact h1)
    (fun n ↦ by
      have hne : (Sum.inl ⟨k, ℓ⟩ : UeIdx L U_d) ≠ Sum.inr n := Sum.inl_ne_inr
      have h1 := congrFun (congrFun hmul (Sum.inl ⟨k, ℓ⟩)) (Sum.inr n)
      rw [bsUeChannelMatrix_mul_apply_inl, Matrix.one_apply_ne hne] at h1
      exact h1)
  refine ⟨hzero.1, ?_⟩
  rw [hzero.2, vecPairing_effectiveBlockedChannel]

/-- Under unnormalized BS-UE-ZF beamforming $\mathbf{W}_{\mathrm{ZF}} = \mathbf{Q}_1^H
(\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$ with nonsingular $\mathbf{Q}_1 \mathbf{Q}_1^H$, the desired
blocked-UE channel gain equals $1$ and the blocked-UE SINR equals $1 / \sigma_{k,\ell}^2$. -/
theorem bsUeZf_blockedSINR_eq_one_div {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (k : Fin K) (ℓ : Fin (L k))
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ) = 1 ∧
      blockedSINR (H k) (φ k) (h_b k ℓ)
        (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) σ_sq k ℓ =
      1 / σ_sq := by
  set Q1 := bsUeChannelMatrix H φ h_b h_d
  have hmul : Q1 * bsUeZfMatrix Q1 = 1 := bsUeChannelMatrix_mul_bsUeZfMatrix Q1 hdet
  have hself : vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
      (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ) = 1 := by
    have h1 := congrFun (congrFun hmul (Sum.inl ⟨k, ℓ⟩)) (Sum.inl ⟨k, ℓ⟩)
    rw [bsUeChannelMatrix_mul_apply_inl, Matrix.one_apply_eq,
      ← vecPairing_effectiveBlockedChannel] at h1
    exact h1
  refine ⟨hself, ?_⟩
  rw [(bsUeZf_zero_interference_blocked H φ h_b h_d σ_sq k ℓ hdet).2, hself, norm_one, one_pow]

/-- Under nonsingular $\mathbf{Q}_1 \mathbf{Q}_1^H$, BS-UE-ZF beamforming eliminates all
inter-user interference at every direct UE $u$ and yields $\mathrm{SINR}_{d,u} = 1 / \sigma_u^2$.
-/
theorem bsUeZf_zero_interference_direct {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (σ_u_sq : ℝ) (u : Fin U_d)
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    directInterferencePower (h_d u)
        (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) u = 0 ∧
      directSINR (h_d u)
        (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) σ_u_sq u =
      1 / σ_u_sq := by
  set Q1 := bsUeChannelMatrix H φ h_b h_d
  have hmul : Q1 * bsUeZfMatrix Q1 = 1 := bsUeChannelMatrix_mul_bsUeZfMatrix Q1 hdet
  have hzero := directSINR_of_zero_interference (h_d u)
    (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) σ_u_sq u
    (fun n hn ↦ by
      have hne : (Sum.inr u : UeIdx L U_d) ≠ Sum.inr n := fun heq ↦ hn (Sum.inr.inj heq).symm
      have h1 := congrFun (congrFun hmul (Sum.inr u)) (Sum.inr n)
      rw [bsUeChannelMatrix_mul_apply_inr, Matrix.one_apply_ne hne] at h1
      exact h1)
    (fun m ℓ ↦ by
      have hne : (Sum.inr u : UeIdx L U_d) ≠ Sum.inl ⟨m, ℓ⟩ := Sum.inr_ne_inl
      have h1 := congrFun (congrFun hmul (Sum.inr u)) (Sum.inl ⟨m, ℓ⟩)
      rw [bsUeChannelMatrix_mul_apply_inr, Matrix.one_apply_ne hne] at h1
      exact h1)
  have hself : vecPairing (h_d u) (bsUeZfDirectBeamformer H φ h_b h_d u) = 1 := by
    have h1 := congrFun (congrFun hmul (Sum.inr u)) (Sum.inr u)
    rw [bsUeChannelMatrix_mul_apply_inr, Matrix.one_apply_eq] at h1
    exact h1
  refine ⟨hzero.1, ?_⟩
  rw [hzero.2, hself, norm_one, one_pow]

/-- Squared Euclidean norm of the unnormalized blocked-UE ZF beamforming vector equals the
corresponding diagonal entry of $(\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$ and is strictly positive. -/
theorem bsUeZfBlockedBeamformer_vecPairing_self {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k))
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    vecPairing (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ)
        (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ) =
      ((bsUeChannelMatrix H φ h_b h_d * (bsUeChannelMatrix H φ h_b h_d)ᴴ)⁻¹
        (Sum.inl ⟨k, ℓ⟩) (Sum.inl ⟨k, ℓ⟩)) ∧
      0 < (((bsUeChannelMatrix H φ h_b h_d * (bsUeChannelMatrix H φ h_b h_d)ᴴ)⁻¹
        (Sum.inl ⟨k, ℓ⟩) (Sum.inl ⟨k, ℓ⟩))).re := by
  set Q1 := bsUeChannelMatrix H φ h_b h_d
  set w := bsUeZfBlockedBeamformer H φ h_b h_d k ℓ
  have hgram : (bsUeZfMatrix Q1)ᴴ * bsUeZfMatrix Q1 = (Q1 * Q1ᴴ)⁻¹ :=
    bsUeZfMatrix_conjTranspose_mul_self Q1 hdet
  have hpair : vecPairing w w = (Q1 * Q1ᴴ)⁻¹ (Sum.inl ⟨k, ℓ⟩) (Sum.inl ⟨k, ℓ⟩) := by
    have h1 := congrFun (congrFun hgram (Sum.inl ⟨k, ℓ⟩)) (Sum.inl ⟨k, ℓ⟩)
    rw [← h1, vecPairing_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [w, Q1, Matrix.conjTranspose_apply]
  have hw_ne : w ≠ 0 := by
    intro h0
    have hself := (bsUeZf_blockedSINR_eq_one_div H φ h_b h_d 1 k ℓ hdet).1
    change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ)) w = 1 at hself
    rw [h0, vecPairing_zero_right] at hself
    exact zero_ne_one hself
  have hpos : 0 < (vecPairing w w).re := by
    rw [vecPairing_self_eq_sum_norm_sq, Complex.ofReal_re]
    have hex : ∃ m : Fin M, w m ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    obtain ⟨m₀, hm₀⟩ := hex
    exact Finset.sum_pos' (fun m _ ↦ sq_nonneg _)
      ⟨m₀, Finset.mem_univ m₀, sq_pos_of_pos (norm_pos_iff.mpr hm₀)⟩
  refine ⟨hpair, ?_⟩
  rw [← hpair]
  exact hpos

/-- Unit-power normalized blocked-UE beamforming vector
$\tilde{\mathbf{w}}_{b,k,\ell} = \mathbf{w}_{b,k,\ell} / \|\mathbf{w}_{b,k,\ell}\|_2$ obtained by
normalizing the $(k,\ell)$-th column of $\mathbf{W}_{\mathrm{ZF}}$. -/
noncomputable def bsUeZfNormalizedBlockedBeamformer {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) : Fin M → ℂ :=
  let w := bsUeZfBlockedBeamformer H φ h_b h_d k ℓ
  fun m ↦ w m / ((Real.sqrt (vecPairing w w).re : ℝ) : ℂ)

@[simp]
theorem bsUeZfNormalizedBlockedBeamformer_apply {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) (m : Fin M) :
    bsUeZfNormalizedBlockedBeamformer H φ h_b h_d k ℓ m =
      bsUeZfBlockedBeamformer H φ h_b h_d k ℓ m /
        ((Real.sqrt (vecPairing (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ)
          (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ)).re : ℝ) : ℂ) := by rfl

/-- Unit-power normalized direct-UE beamforming vector
$\tilde{\mathbf{w}}_{d,u} = \mathbf{w}_{d,u} / \|\mathbf{w}_{d,u}\|_2$ obtained by normalizing the
$u$-th direct column of $\mathbf{W}_{\mathrm{ZF}}$. -/
noncomputable def bsUeZfNormalizedDirectBeamformer {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) : Fin M → ℂ :=
  let w := bsUeZfDirectBeamformer H φ h_b h_d u
  fun m ↦ w m / ((Real.sqrt (vecPairing w w).re : ℝ) : ℂ)

@[simp]
theorem bsUeZfNormalizedDirectBeamformer_apply {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) (m : Fin M) :
    bsUeZfNormalizedDirectBeamformer H φ h_b h_d u m =
      bsUeZfDirectBeamformer H φ h_b h_d u m /
        ((Real.sqrt (vecPairing (bsUeZfDirectBeamformer H φ h_b h_d u)
          (bsUeZfDirectBeamformer H φ h_b h_d u)).re : ℝ) : ℂ) := by rfl

/-- Under unit-power column normalization of $\mathbf{W}_{\mathrm{ZF}}$, every blocked-UE
beamforming vector has unit Euclidean norm. -/
theorem bsUeZfNormalizedBlockedBeamformer_norm_sq {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k))
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    ∑ m : Fin M, ‖bsUeZfNormalizedBlockedBeamformer H φ h_b h_d k ℓ m‖ ^ 2 = 1 := by
  set w := bsUeZfBlockedBeamformer H φ h_b h_d k ℓ
  have hself := bsUeZfBlockedBeamformer_vecPairing_self H φ h_b h_d k ℓ hdet
  have hpos : 0 < (vecPairing w w).re := by
    rw [hself.1]
    exact hself.2
  have hsum : ∑ m : Fin M, ‖w m‖ ^ 2 = (vecPairing w w).re := by
    rw [vecPairing_self_eq_sum_norm_sq, Complex.ofReal_re]
  have hsq : (Real.sqrt (vecPairing w w).re) ^ 2 = (vecPairing w w).re :=
    Real.sq_sqrt (le_of_lt hpos)
  calc
    ∑ m : Fin M, ‖bsUeZfNormalizedBlockedBeamformer H φ h_b h_d k ℓ m‖ ^ 2
        = ∑ m : Fin M, ‖w m‖ ^ 2 / (vecPairing w w).re := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [bsUeZfNormalizedBlockedBeamformer_apply, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hsq]
    _ = (∑ m : Fin M, ‖w m‖ ^ 2) / (vecPairing w w).re := by
          rw [Finset.sum_div]
    _ = 1 := by
          rw [hsum, div_self (ne_of_gt hpos)]

/-- Under nonsingular $\mathbf{Q}_1 \mathbf{Q}_1^H$ and $\sigma^2 > 0$, unit-power normalized
BS-UE-ZF beamforming still cancels all inter-user interference at blocked UE $(k,\ell)$ and yields
$\mathrm{SINR}_{b,k,\ell} = 1 / \big(\mathrm{Re}((\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}_{(k,\ell),
(k,\ell)}) \, \sigma_{k,\ell}^2\big)$. -/
theorem bsUeZf_normalized_blockedSINR_eq {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (k : Fin K) (ℓ : Fin (L k))
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    blockedInterferencePower (H k) (φ k) (h_b k ℓ)
        (bsUeZfNormalizedBlockedBeamformer H φ h_b h_d)
        (bsUeZfNormalizedDirectBeamformer H φ h_b h_d) k ℓ = 0 ∧
      blockedSINR (H k) (φ k) (h_b k ℓ)
        (bsUeZfNormalizedBlockedBeamformer H φ h_b h_d)
        (bsUeZfNormalizedDirectBeamformer H φ h_b h_d) σ_sq k ℓ =
      1 / (((bsUeChannelMatrix H φ h_b h_d * (bsUeChannelMatrix H φ h_b h_d)ᴴ)⁻¹
        (Sum.inl ⟨k, ℓ⟩) (Sum.inl ⟨k, ℓ⟩)).re * σ_sq) := by
  set Q1 := bsUeChannelMatrix H φ h_b h_d
  have hmul : Q1 * bsUeZfMatrix Q1 = 1 := bsUeChannelMatrix_mul_bsUeZfMatrix Q1 hdet
  have hscale : ∀ (g w : Fin M → ℂ) (c : ℂ),
      vecPairing g (fun m ↦ w m / c) = vecPairing g w * c⁻¹ := by
    intro g w c
    simpa only [div_eq_mul_inv] using vecPairing_smul_right g w c⁻¹
  have hzero := blockedSINR_of_zero_interference (H k) (φ k) (h_b k ℓ)
    (bsUeZfNormalizedBlockedBeamformer H φ h_b h_d)
    (bsUeZfNormalizedDirectBeamformer H φ h_b h_d) σ_sq k ℓ
    (fun m hm i ↦ by
      rw [← vecPairing_effectiveBlockedChannel]
      have hne : (Sum.inl ⟨k, ℓ⟩ : UeIdx L U_d) ≠ Sum.inl ⟨m, i⟩ := by
        intro heq
        exact hm (congrArg Sigma.fst (Sum.inl.inj heq)).symm
      have h1 := congrFun (congrFun hmul (Sum.inl ⟨k, ℓ⟩)) (Sum.inl ⟨m, i⟩)
      rw [bsUeChannelMatrix_mul_apply_inl, Matrix.one_apply_ne hne,
        ← vecPairing_effectiveBlockedChannel] at h1
      change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (bsUeZfBlockedBeamformer H φ h_b h_d m i) = 0 at h1
      change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (fun a ↦ bsUeZfBlockedBeamformer H φ h_b h_d m i a / _) = 0
      rw [hscale, h1, zero_mul])
    (fun i hi ↦ by
      rw [← vecPairing_effectiveBlockedChannel]
      have hne : (Sum.inl ⟨k, ℓ⟩ : UeIdx L U_d) ≠ Sum.inl ⟨k, i⟩ := by
        intro heq
        exact hi (eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2).symm
      have h1 := congrFun (congrFun hmul (Sum.inl ⟨k, ℓ⟩)) (Sum.inl ⟨k, i⟩)
      rw [bsUeChannelMatrix_mul_apply_inl, Matrix.one_apply_ne hne,
        ← vecPairing_effectiveBlockedChannel] at h1
      change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (bsUeZfBlockedBeamformer H φ h_b h_d k i) = 0 at h1
      change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (fun a ↦ bsUeZfBlockedBeamformer H φ h_b h_d k i a / _) = 0
      rw [hscale, h1, zero_mul])
    (fun n ↦ by
      rw [← vecPairing_effectiveBlockedChannel]
      have hne : (Sum.inl ⟨k, ℓ⟩ : UeIdx L U_d) ≠ Sum.inr n := Sum.inl_ne_inr
      have h1 := congrFun (congrFun hmul (Sum.inl ⟨k, ℓ⟩)) (Sum.inr n)
      rw [bsUeChannelMatrix_mul_apply_inl, Matrix.one_apply_ne hne,
        ← vecPairing_effectiveBlockedChannel] at h1
      change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (bsUeZfDirectBeamformer H φ h_b h_d n) = 0 at h1
      change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (fun a ↦ bsUeZfDirectBeamformer H φ h_b h_d n a / _) = 0
      rw [hscale, h1, zero_mul])
  refine ⟨hzero.1, ?_⟩
  rw [hzero.2, ← vecPairing_effectiveBlockedChannel]
  set w := bsUeZfBlockedBeamformer H φ h_b h_d k ℓ
  have hself_gain := (bsUeZf_blockedSINR_eq_one_div H φ h_b h_d σ_sq k ℓ hdet).1
  have hself_norm := bsUeZfBlockedBeamformer_vecPairing_self H φ h_b h_d k ℓ hdet
  have hpos : 0 < (vecPairing w w).re := by
    rw [hself_norm.1]
    exact hself_norm.2
  have hpair :
      vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
          (bsUeZfNormalizedBlockedBeamformer H φ h_b h_d k ℓ) =
        (((Real.sqrt (vecPairing w w).re : ℝ) : ℂ))⁻¹ := by
    change vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
      (fun a ↦ w a / ((Real.sqrt (vecPairing w w).re : ℝ) : ℂ)) = _
    rw [hscale, hself_gain, one_mul]
  rw [hpair, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (le_of_lt hpos), hself_norm.1]
  dsimp only [Q1]
  have hne : ((bsUeChannelMatrix H φ h_b h_d * (bsUeChannelMatrix H φ h_b h_d)ᴴ)⁻¹
      (Sum.inl ⟨k, ℓ⟩) (Sum.inl ⟨k, ℓ⟩)).re * σ_sq ≠ 0 :=
    ne_of_gt (mul_pos hself_norm.2 hσ)
  field_simp [hne, ne_of_gt hσ, ne_of_gt hself_norm.2]

/-! ### Part 2: ZF SINR Factorization, Rayleigh Optimality, and Single-UE Phase Solution -/

/-- Auxiliary vector $\mathbf{q}_{k,\ell} = \mathrm{diag}(\mathbf{h}_{k,\ell}^H) \mathbf{H}_k^H
\mathbf{W}_{\mathrm{ZF}} \mathbf{e}_{k,\ell} \in \mathbb{C}^N$. -/
noncomputable def bsUeQVec {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) : Fin N → ℂ :=
  (Matrix.diagonal fun i ↦ star (h_b k ℓ i)).mulVec
    ((H k)ᴴ.mulVec (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ))

theorem bsUeQVec_def {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) :
    bsUeQVec H φ h_b h_d k ℓ =
      (Matrix.diagonal fun i ↦ star (h_b k ℓ i)).mulVec
        ((H k)ᴴ.mulVec (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ)) := by rfl

/-- Factorization of the effective blocked-UE ZF channel gain into the phase-vector pairing
$\mathbf{v}_k^H \mathbf{q}_{k,\ell}$. -/
theorem bsUeZf_desired_eq_risPhaseVec_pairing {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) :
    vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ) =
      vecPairing (risPhaseVec (φ k)) (bsUeQVec H φ h_b h_d k ℓ) := by
  rw [vecPairing_effectiveBlockedChannel, ← Matrix.mulVec_mulVec, vecPairing_risDiagMatrix_mulVec,
    bsUeQVec_def]

/-- Algebraic SINR factorization
$|\mathbf{g}_{k,\ell}^H \mathbf{W}_{\mathrm{ZF}} \mathbf{e}_{k,\ell}|^2 / \sigma_{k,\ell}^2 =
|\mathbf{v}_k^H \mathbf{q}_{k,\ell}|^2 / \sigma_{k,\ell}^2$. -/
theorem bsUeZf_sinr_eq_qVec {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (k : Fin K) (ℓ : Fin (L k)) :
    ‖vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k ℓ))
        (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ)‖ ^ 2 / σ_sq =
      ‖vecPairing (risPhaseVec (φ k)) (bsUeQVec H φ h_b h_d k ℓ)‖ ^ 2 / σ_sq := by
  rw [bsUeZf_desired_eq_risPhaseVec_pairing]

/-- Under nonsingular $\mathbf{Q}_1 \mathbf{Q}_1^H$, the blocked-UE SINR equals
$|\mathbf{v}_k^H \mathbf{q}_{k,\ell}|^2 / \sigma_{k,\ell}^2$. -/
theorem bsUeZf_blockedSINR_eq_qVec {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (k : Fin K) (ℓ : Fin (L k))
    (hdet : IsUnit ((bsUeChannelMatrix H φ h_b h_d) *
      (bsUeChannelMatrix H φ h_b h_d)ᴴ).det) :
    blockedSINR (H k) (φ k) (h_b k ℓ)
        (bsUeZfBlockedBeamformer H φ h_b h_d) (bsUeZfDirectBeamformer H φ h_b h_d) σ_sq k ℓ =
      ‖vecPairing (risPhaseVec (φ k)) (bsUeQVec H φ h_b h_d k ℓ)‖ ^ 2 / σ_sq := by
  rw [(bsUeZf_zero_interference_blocked H φ h_b h_d σ_sq k ℓ hdet).2,
    bsUeZf_sinr_eq_qVec]

/-- Sum of rank-one outer products $\mathbf{A}_k = \sum_{\ell=1}^{L_k} \mathbf{q}_{k,\ell}
\mathbf{q}_{k,\ell}^H \in \mathbb{C}^{N \times N}$ appearing in the sum-SINR maximization
problem. -/
noncomputable def bsUeSumOuterProd {L_k N : ℕ} (q : Fin L_k → Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ ℓ : Fin L_k, Matrix.vecMulVec (q ℓ) (star (q ℓ))

theorem bsUeSumOuterProd_def {L_k N : ℕ} (q : Fin L_k → Fin N → ℂ) :
    bsUeSumOuterProd q = ∑ ℓ : Fin L_k, Matrix.vecMulVec (q ℓ) (star (q ℓ)) := by rfl

theorem bsUeSumOuterProd_posSemidef {L_k N : ℕ} (q : Fin L_k → Fin N → ℂ) :
    (bsUeSumOuterProd q).PosSemidef := by
  rw [bsUeSumOuterProd_def]
  exact Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦ Matrix.posSemidef_vecMulVec_self_star (q ℓ)

theorem bsUeSumOuterProd_isHermitian {L_k N : ℕ} (q : Fin L_k → Fin N → ℂ) :
    (bsUeSumOuterProd q).IsHermitian :=
  (bsUeSumOuterProd_posSemidef q).isHermitian

private lemma norm_sq_vecPairing_eq_vecMulVec {N : ℕ} (v q : Fin N → ℂ) :
    ((‖vecPairing v q‖ ^ 2 : ℝ) : ℂ) =
      vecPairing v ((Matrix.vecMulVec q (star q)).mulVec v) := by
  have h1 : ((‖vecPairing v q‖ ^ 2 : ℝ) : ℂ) = vecPairing v q * star (vecPairing v q) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, star_vecPairing]
  simp only [vecPairing_def, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Complex quadratic-form equivalence
$\sum_{\ell=1}^{L_k} |\mathbf{v}^H \mathbf{q}_\ell|^2 = \mathbf{v}^H
(\sum_{\ell=1}^{L_k} \mathbf{q}_\ell \mathbf{q}_\ell^H) \mathbf{v}$. -/
theorem sum_norm_sq_vecPairing_eq_quadForm_complex {L_k N : ℕ} (q : Fin L_k → Fin N → ℂ)
    (v : Fin N → ℂ) :
    ((∑ ℓ : Fin L_k, ‖vecPairing v (q ℓ)‖ ^ 2 : ℝ) : ℂ) =
      vecPairing v ((bsUeSumOuterProd q).mulVec v) := by
  rw [Complex.ofReal_sum, bsUeSumOuterProd_def]
  have hmul :
      (∑ ℓ : Fin L_k, Matrix.vecMulVec (q ℓ) (star (q ℓ))).mulVec v =
        fun i ↦ ∑ ℓ : Fin L_k, (Matrix.vecMulVec (q ℓ) (star (q ℓ))).mulVec v i := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hmul, vecPairing_sum_right]
  refine Finset.sum_congr rfl fun ℓ _ ↦ norm_sq_vecPairing_eq_vecMulVec v (q ℓ)

/-- Real-part quadratic-form equivalence and vanishing imaginary part for the sum-SINR objective.
-/
theorem sum_norm_sq_vecPairing_eq_quadForm_re {L_k N : ℕ} (q : Fin L_k → Fin N → ℂ)
    (v : Fin N → ℂ) :
    (∑ ℓ : Fin L_k, ‖vecPairing v (q ℓ)‖ ^ 2) =
        (vecPairing v ((bsUeSumOuterProd q).mulVec v)).re ∧
      (vecPairing v ((bsUeSumOuterProd q).mulVec v)).im = 0 := by
  have h := sum_norm_sq_vecPairing_eq_quadForm_complex q v
  constructor
  · have hre := congrArg Complex.re h
    rw [Complex.ofReal_re] at hre
    exact hre
  · have him := congrArg Complex.im h
    rw [Complex.ofReal_im] at him
    exact him.symm

private lemma re_vecPairing_isHermitian_eq_spectral {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (v : Fin N → ℂ) :
    let U : Matrix (Fin N) (Fin N) ℂ := hA.eigenvectorUnitary
    let w : Fin N → ℂ := Uᴴ.mulVec v
    (vecPairing v (A.mulVec v)).re = ∑ i : Fin N, hA.eigenvalues i * ‖w i‖ ^ 2 ∧
      ∑ i : Fin N, ‖w i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  intro U w
  have hspec : A = U * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hunit : U * Uᴴ = 1 := by
    have hmem := hA.eigenvectorUnitary.prop.2
    simpa [U, Matrix.star_eq_conjTranspose] using hmem
  constructor
  · have hq : vecPairing v (A.mulVec v) =
        vecPairing w ((Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues)).mulVec w) := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecPairing_mulVec]
    rw [hq, vecPairing_def]
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : star (w i) * ((hA.eigenvalues i : ℂ) * w i) =
        ((hA.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      have hc : w i * star (w i) = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        star (w i) * ((hA.eigenvalues i : ℂ) * w i)
            = (hA.eigenvalues i : ℂ) * (w i * star (w i)) := by ring
        _ = (hA.eigenvalues i : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by rw [hc]
        _ = ((hA.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hterm, Complex.ofReal_re]
  · have hnorm : vecPairing w w = vecPairing v v := by
      calc
        vecPairing w w = vecPairing (Uᴴ.mulVec v) (Uᴴ.mulVec v) := rfl
        _ = vecPairing v (U.mulVec (Uᴴ.mulVec v)) :=
          (vecPairing_mulVec v U (Uᴴ.mulVec v)).symm
        _ = vecPairing v ((U * Uᴴ).mulVec v) := by
          rw [Matrix.mulVec_mulVec]
        _ = vecPairing v v := by
          rw [hunit, Matrix.one_mulVec]
    have hre := congrArg Complex.re hnorm
    rw [vecPairing_self_eq_sum_norm_sq, vecPairing_self_eq_sum_norm_sq,
      Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre

/-- Maximum eigenvalue of $\sum_{\ell=1}^{L_k} \mathbf{q}_\ell \mathbf{q}_\ell^H$ for $N > 0$. -/
noncomputable def bsUeMaxEigenvalue {L_k N : ℕ} (hN : 0 < N) (q : Fin L_k → Fin N → ℂ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (bsUeSumOuterProd_isHermitian q).eigenvalues

theorem bsUeMaxEigenvalue_def {L_k N : ℕ} (hN : 0 < N) (q : Fin L_k → Fin N → ℂ) :
    bsUeMaxEigenvalue hN q =
      Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (bsUeSumOuterProd_isHermitian q).eigenvalues := by rfl

/-- Rayleigh-quotient upper bound for the sum-SINR problem: for every $\mathbf{v} \in \mathbb{C}^N$
with $\sum_i |v_i|^2 \le 1$, $\sum_\ell |\mathbf{v}^H \mathbf{q}_\ell|^2 \le \lambda_{\max}$. -/
theorem sum_norm_sq_vecPairing_le_maxEigenvalue {L_k N : ℕ} (hN : 0 < N)
    (q : Fin L_k → Fin N → ℂ) (v : Fin N → ℂ) (hv : ∑ i : Fin N, ‖v i‖ ^ 2 ≤ 1) :
    ∑ ℓ : Fin L_k, ‖vecPairing v (q ℓ)‖ ^ 2 ≤ bsUeMaxEigenvalue hN q := by
  set hA := bsUeSumOuterProd_isHermitian q
  have hpsd := bsUeSumOuterProd_posSemidef q
  have hspec := re_vecPairing_isHermitian_eq_spectral hA v
  rw [(sum_norm_sq_vecPairing_eq_quadForm_re q v).1, hspec.1]
  have hle : ∀ i : Fin N, hA.eigenvalues i ≤ bsUeMaxEigenvalue hN q :=
    fun i ↦ Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)
  have hnonneg : 0 ≤ bsUeMaxEigenvalue hN q :=
    (hpsd.eigenvalues_nonneg ⟨0, hN⟩).trans (hle ⟨0, hN⟩)
  calc
    ∑ i : Fin N, hA.eigenvalues i * ‖(hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ.mulVec v i‖ ^ 2
        ≤ ∑ i : Fin N, bsUeMaxEigenvalue hN q *
            ‖(hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ.mulVec v i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
    _ = bsUeMaxEigenvalue hN q *
          ∑ i : Fin N, ‖(hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ.mulVec v i‖ ^ 2 := by
          rw [Finset.mul_sum]
    _ = bsUeMaxEigenvalue hN q * ∑ i : Fin N, ‖v i‖ ^ 2 := by
          rw [hspec.2]
    _ ≤ bsUeMaxEigenvalue hN q * 1 := mul_le_mul_of_nonneg_left hv hnonneg
    _ = bsUeMaxEigenvalue hN q := mul_one _

/-- Attainment of the Rayleigh-quotient maximum: the unit eigenvector associated with the maximum
eigenvalue of $\sum_\ell \mathbf{q}_\ell \mathbf{q}_\ell^H$ achieves equality. -/
theorem exists_unit_vec_eq_maxEigenvalue {L_k N : ℕ} (hN : 0 < N)
    (q : Fin L_k → Fin N → ℂ) :
    ∃ v : Fin N → ℂ, (∑ i : Fin N, ‖v i‖ ^ 2 = 1) ∧
      (bsUeSumOuterProd q).mulVec v = (bsUeMaxEigenvalue hN q : ℂ) • v ∧
      (∑ ℓ : Fin L_k, ‖vecPairing v (q ℓ)‖ ^ 2) = bsUeMaxEigenvalue hN q := by
  set hA := bsUeSumOuterProd_isHermitian q
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ hA.eigenvalues
  have hlam : hA.eigenvalues i₀ = bsUeMaxEigenvalue hN q := hi₀.symm
  refine ⟨⇑(hA.eigenvectorBasis i₀), ?_, ?_, ?_⟩
  · have hnorm : ‖hA.eigenvectorBasis i₀‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
    have hsq : ∑ i : Fin N, ‖hA.eigenvectorBasis i₀ i‖ ^ 2 = ‖hA.eigenvectorBasis i₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hsq, hnorm, one_pow]
  · have heig := hA.mulVec_eigenvectorBasis i₀
    rw [hlam] at heig
    ext j
    simpa [Pi.smul_apply, Complex.real_smul] using congrFun heig j
  · have heval := hA.eigenvalues_eq i₀
    rw [hlam] at heval
    rw [(sum_norm_sq_vecPairing_eq_quadForm_re q _).1]
    simpa [vecPairing_def, dotProduct] using heval.symm

/-- Every unit vector that is an eigenvector of $\sum_\ell \mathbf{q}_\ell \mathbf{q}_\ell^H$
with eigenvalue $\lambda_{\max}$ achieves the Rayleigh-quotient maximum. -/
theorem sum_norm_sq_vecPairing_eq_maxEigenvalue_of_eigenvector {L_k N : ℕ} (hN : 0 < N)
    (q : Fin L_k → Fin N → ℂ) (v : Fin N → ℂ) (hv : ∑ i : Fin N, ‖v i‖ ^ 2 = 1)
    (heig : (bsUeSumOuterProd q).mulVec v = (bsUeMaxEigenvalue hN q : ℂ) • v) :
    (∑ ℓ : Fin L_k, ‖vecPairing v (q ℓ)‖ ^ 2) = bsUeMaxEigenvalue hN q := by
  rw [(sum_norm_sq_vecPairing_eq_quadForm_re q v).1, heig]
  have hsmul :
      vecPairing v ((bsUeMaxEigenvalue hN q : ℂ) • v) =
        ((bsUeMaxEigenvalue hN q : ℝ) : ℂ) * vecPairing v v := by
    simp only [vecPairing_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsmul, vecPairing_self_eq_sum_norm_sq, hv]
  simp

/-- Closed-form optimal RIS phase shifts $\phi_{k,i} = -\arg(h_i^* u_i)$ for the single-UE
coherent-combining objective $|\mathbf{v}^H (\mathrm{diag}(\mathbf{h}^H)\mathbf{u})|^2$. -/
noncomputable def optimalSingleUePhase {N : ℕ} (h u : Fin N → ℂ) : Fin N → ℝ :=
  fun i ↦ -Complex.arg (star (h i) * u i)

theorem optimalSingleUePhase_def {N : ℕ} (h u : Fin N → ℂ) (i : Fin N) :
    optimalSingleUePhase h u i = -Complex.arg (star (h i) * u i) := by rfl

/-- Phase alignment identity $e^{-j\arg(z)} z = |z|$ for any complex number $z$. -/
theorem risPhaseFactor_neg_arg_mul (z : ℂ) :
    risPhaseFactor (-Complex.arg z) * z = (‖z‖ : ℂ) := by
  conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [risPhaseFactor_def]
  have hmul :
      Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
          ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) =
        (‖z‖ : ℂ) *
          (Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
            Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
  rw [hmul, ← Complex.exp_add]
  have hzero : Complex.I * ((-Complex.arg z : ℝ) : ℂ) + (Complex.arg z : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [hzero, Complex.exp_zero, mul_one]

/-- Upper bound for single-UE phase alignment: for any RIS phase vector $\phi$,
$|\mathbf{v}(\phi)^H \mathrm{diag}(\mathbf{h}^H)\mathbf{u}|^2 \le (\sum_i |h_i|\,|u_i|)^2$. -/
theorem norm_risPhaseVec_pairing_sq_le {N : ℕ} (h u : Fin N → ℂ) (φ : Fin N → ℝ) :
    ‖vecPairing (risPhaseVec φ) ((Matrix.diagonal fun i ↦ star (h i)).mulVec u)‖ ^ 2 ≤
      (∑ i : Fin N, ‖h i‖ * ‖u i‖) ^ 2 := by
  have h1 :
      ‖vecPairing (risPhaseVec φ) ((Matrix.diagonal fun i ↦ star (h i)).mulVec u)‖ ≤
        ∑ i : Fin N, ‖h i‖ * ‖u i‖ := by
    rw [vecPairing_def]
    calc
      ‖∑ i : Fin N, star (risPhaseVec φ i) *
            ((Matrix.diagonal fun j ↦ star (h j)).mulVec u i)‖
          ≤ ∑ i : Fin N, ‖star (risPhaseVec φ i) *
              ((Matrix.diagonal fun j ↦ star (h j)).mulVec u i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin N, ‖h i‖ * ‖u i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_risPhaseVec_apply, Matrix.mulVec_diagonal, norm_mul, norm_risPhaseFactor,
            one_mul, norm_mul, norm_star]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Optimality of the closed-form single-UE phase choice $\phi_i = -\arg(h_i^* u_i)$: it achieves
the exact upper bound $(\sum_i |h_i|\,|u_i|)^2$. -/
theorem optimalSingleUePhase_achieves_max {N : ℕ} (h u : Fin N → ℂ) :
    ‖vecPairing (risPhaseVec (optimalSingleUePhase h u))
        ((Matrix.diagonal fun i ↦ star (h i)).mulVec u)‖ ^ 2 =
      (∑ i : Fin N, ‖h i‖ * ‖u i‖) ^ 2 := by
  have hsum :
      vecPairing (risPhaseVec (optimalSingleUePhase h u))
          ((Matrix.diagonal fun i ↦ star (h i)).mulVec u) =
        ((∑ i : Fin N, ‖h i‖ * ‖u i‖ : ℝ) : ℂ) := by
    rw [vecPairing_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_risPhaseVec_apply, Matrix.mulVec_diagonal, optimalSingleUePhase_def,
      risPhaseFactor_neg_arg_mul, norm_mul, norm_star]
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Specialization of single-UE phase optimality to the BS-UE-ZF vector
$\mathbf{u}_k = \mathbf{H}_k^H \mathbf{W}_{\mathrm{ZF}} \mathbf{e}_{k,0}$ when $L_k = 1$. -/
theorem optimalSingleUePhase_bsUeZf_spec {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) (φ_cand : Fin N → ℝ) :
    ‖vecPairing (risPhaseVec φ_cand) (bsUeQVec H φ h_b h_d k ℓ)‖ ^ 2 ≤
      ‖vecPairing (risPhaseVec (optimalSingleUePhase (h_b k ℓ)
          ((H k)ᴴ.mulVec (bsUeZfBlockedBeamformer H φ h_b h_d k ℓ))))
        (bsUeQVec H φ h_b h_d k ℓ)‖ ^ 2 := by
  rw [bsUeQVec_def, optimalSingleUePhase_achieves_max]
  exact norm_risPhaseVec_pairing_sq_le _ _ φ_cand

/-- Concrete finite-$M$ non-vacuity and phase-dependence witness ($K = 1, N = 2, U_d = 1, M = 3$):
1. Both phase profiles $\phi^{(0)} = [0, 0]$ and $\phi^{(1)} = [0, \pi]$ yield nonsingular Gram
   matrices $\mathbf{Q}_1 \mathbf{Q}_1^H$.
2. With literal unnormalized $\mathbf{W}_{\mathrm{ZF}}$, $\mathrm{SINR}_{b,0,0} = 1$ at both
   phase profiles (phase-invariant collapse).
3. With unit-power column-normalized beamformers, $\mathrm{SINR}_{b,0,0}$ equals $5$ at
   $\phi^{(0)}$ and $1$ at $\phi^{(1)}$, witnessing non-vacuity and genuine RIS phase dependence.
-/
theorem bsUeZf_normalized_vs_unnormalized_witness :
    let H : Fin 1 → Matrix (Fin 3) (Fin 2) ℂ := fun _ ↦ !![1, 1; 1, 0; 0, 0]
    let h_b : ∀ _ : Fin 1, Fin 1 → Fin 2 → ℂ := fun _ _ ↦ ![1, 1]
    let h_d : Fin 1 → Fin 3 → ℂ := fun _ ↦ ![0, 0, 1]
    let φ0 : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 0]
    let φ1 : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, Real.pi]
    let Q0 := bsUeChannelMatrix H φ0 h_b h_d
    let Q1 := bsUeChannelMatrix H φ1 h_b h_d
    IsUnit (Q0 * Q0ᴴ).det ∧
    IsUnit (Q1 * Q1ᴴ).det ∧
    blockedSINR (H 0) (φ0 0) (h_b 0 0)
      (bsUeZfBlockedBeamformer H φ0 h_b h_d) (bsUeZfDirectBeamformer H φ0 h_b h_d) 1 0 0 = 1 ∧
    blockedSINR (H 0) (φ1 0) (h_b 0 0)
      (bsUeZfBlockedBeamformer H φ1 h_b h_d) (bsUeZfDirectBeamformer H φ1 h_b h_d) 1 0 0 = 1 ∧
    blockedSINR (H 0) (φ0 0) (h_b 0 0)
      (bsUeZfNormalizedBlockedBeamformer H φ0 h_b h_d)
      (bsUeZfNormalizedDirectBeamformer H φ0 h_b h_d) 1 0 0 = 5 ∧
    blockedSINR (H 0) (φ1 0) (h_b 0 0)
      (bsUeZfNormalizedBlockedBeamformer H φ1 h_b h_d)
      (bsUeZfNormalizedDirectBeamformer H φ1 h_b h_d) 1 0 0 = 1 := by
  intro H h_b h_d φ0 φ1 Q0 Q1
  have hpi : risPhaseFactor Real.pi = -1 := by
    rw [risPhaseFactor_def, mul_comm, Complex.exp_pi_mul_I]
  have hG0 : Q0 * Q0ᴴ = Matrix.diagonal (fun idx : UeIdx (fun _ : Fin 1 ↦ 1) 1 ↦
      match idx with | Sum.inl _ => (5 : ℂ) | Sum.inr _ => (1 : ℂ)) := by
    ext a b
    rcases a with ⟨k, ℓ⟩ | u <;> rcases b with ⟨k', ℓ'⟩ | v
    · fin_cases k; fin_cases ℓ; fin_cases k'; fin_cases ℓ'
      simp [Q0, H, h_b, φ0, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
    · fin_cases k; fin_cases ℓ; fin_cases v
      simp [Q0, H, h_b, h_d, φ0, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
    · fin_cases u; fin_cases k'; fin_cases ℓ'
      simp [Q0, H, h_b, h_d, φ0, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
    · fin_cases u; fin_cases v
      simp [Q0, h_d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hG1 : Q1 * Q1ᴴ = 1 := by
    ext a b
    rcases a with ⟨k, ℓ⟩ | u <;> rcases b with ⟨k', ℓ'⟩ | v
    · fin_cases k; fin_cases ℓ; fin_cases k'; fin_cases ℓ'
      simp [Q1, H, h_b, φ1, hpi, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
    · fin_cases k; fin_cases ℓ; fin_cases v
      simp [Q1, H, h_b, h_d, φ1, hpi, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
    · fin_cases u; fin_cases k'; fin_cases ℓ'
      simp [Q1, H, h_b, h_d, φ1, hpi, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
    · fin_cases u; fin_cases v
      simp [Q1, h_d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hdet0 : IsUnit (Q0 * Q0ᴴ).det := by
    rw [hG0, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro idx _
    cases idx <;> norm_num
  have hdet1 : IsUnit (Q1 * Q1ᴴ).det := by
    rw [hG1, Matrix.det_one]
    exact isUnit_one
  have hinv0 : (Q0 * Q0ᴴ)⁻¹ (Sum.inl ⟨0, 0⟩) (Sum.inl ⟨0, 0⟩) = (5 : ℂ)⁻¹ := by
    have hmul : (Q0 * Q0ᴴ) * Matrix.diagonal (fun idx : UeIdx (fun _ : Fin 1 ↦ 1) 1 ↦
        match idx with | Sum.inl _ => (5 : ℂ)⁻¹ | Sum.inr _ => (1 : ℂ)) = 1 := by
      rw [hG0, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; cases i <;> simp
      · simp [hij]
    rw [Matrix.inv_eq_right_inv hmul]
    simp
  have hinv1 : (Q1 * Q1ᴴ)⁻¹ (Sum.inl ⟨0, 0⟩) (Sum.inl ⟨0, 0⟩) = 1 := by
    have h1 : (1 : Matrix (UeIdx (fun _ : Fin 1 ↦ 1) 1) _ ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (mul_one _)
    rw [hG1, h1]
    simp
  refine ⟨hdet0, hdet1, ?_, ?_, ?_, ?_⟩
  · simpa using (bsUeZf_blockedSINR_eq_one_div H φ0 h_b h_d 1 0 0 hdet0).2
  · simpa using (bsUeZf_blockedSINR_eq_one_div H φ1 h_b h_d 1 0 0 hdet1).2
  · rw [(bsUeZf_normalized_blockedSINR_eq H φ0 h_b h_d 1 zero_lt_one 0 0 hdet0).2, hinv0]
    norm_num
  · rw [(bsUeZf_normalized_blockedSINR_eq H φ1 h_b h_d 1 zero_lt_one 0 0 hdet1).2, hinv1]
    norm_num

end Papers.arxiv_2303_04272
