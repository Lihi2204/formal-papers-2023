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

public import Papers.arxiv_2303_04272.BsUeZf
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Instances.Matrix

/-!
# Asymptotic Analysis of BS-UE-ZF Beamforming ($M \to \infty$)

This module formalizes the asymptotic regime of Section III-A of `arXiv:2303.04272v2`
(*MU-Massive MIMO with Multiple RISs: SINR Maximization and Asymptotic Analysis*) under standard
Lean axioms:
- Proposition 1 (`pre_asymp`, Eqs. (9)–(13)): explicit block structure of $\mathbf{Q}_1
  \mathbf{Q}_1^H$ (Eq. (10), `eq_pre_proof1`), almost-sure channel hardening via the strong law
  of large numbers (Eq. (11), `eq_R_asymp`), asymptotic convergence of the Gram matrix, its inverse,
  the ZF precoder vector (Eq. (12), `eq_prep_proof2`), and the unit-power normalized blocked-UE
  SINR, scale invariance of the phase equation (Eq. (13), `eq:optohi`), and necessity of the
  fixed-point phase system (Eq. (9), `eq_prep`) for every maximizer of the asymptotic normalized
  SINR.
- Corollary 1 (`corollary1`): when $\mathbf{R}_k = \mathbf{I}_N$, the phase equation reduces to
  the identity $\phi_{k,i} = \phi_{k,i}$ and every phase vector achieves the maximum asymptotic
  SINR.
- A concrete non-vacuity witness with $K = 2, N = 2, U_d = 1$ and a non-diagonal positive-definite
  correlation matrix jointly satisfying all hypotheses.

## Main declarations

- `Papers.arxiv_2303_04272.SingleUeIdx` / `Papers.arxiv_2303_04272.singleUeChannelMatrix`:
  single-UE-per-RIS composite channel matrix ($L_k = 1$).
- `Papers.arxiv_2303_04272.strong_law_channel_gram_ae` /
  `Papers.arxiv_2303_04272.strong_law_uncorrelated_properComplexGaussian_ae`: Eq. (11)
  (`eq_R_asymp`) in general SLLN form and for independent proper complex Gaussian RIS channels.
- `Papers.arxiv_2303_04272.tendsto_singleUe_gram` /
  `Papers.arxiv_2303_04272.tendsto_singleUe_gram_inv` /
  `Papers.arxiv_2303_04272.tendsto_singleUe_precoder` /
  `Papers.arxiv_2303_04272.tendsto_singleUe_normalized_blockedSINR`: Eq. (12)
  (`eq_prep_proof2`) and convergence of the unit-power normalized BS-UE-ZF blocked-UE SINR.
- `Papers.arxiv_2303_04272.proposition1_asymptotic_phase_eq` /
  `Papers.arxiv_2303_04272.proposition1_maximizer_satisfies_phase_eq` /
  `Papers.arxiv_2303_04272.proposition1_exists_maximizer_and_phase_eq` /
  `Papers.arxiv_2303_04272.proposition1_end_to_end_ae`: Proposition 1
  (`pre_asymp`, Eqs. (9) and (13)).
- `Papers.arxiv_2303_04272.corollary1_trivial_phase_eq` /
  `Papers.arxiv_2303_04272.corollary1_arbitrary_phase_maximizes_sinr`: Corollary 1
  (`corollary1`).
- `Papers.arxiv_2303_04272.bsUeZf_nonvacuity_witness`: concrete non-vacuity witness.

## Source correspondence

- Section III-A (`Zeinalpour_WCL2022-1976.tex:473-560`, `arXiv:2303.04272v2`):
  - Proposition 1 and Eqs. (9)–(13) (lines 473–544) ↔ `SingleUeIdx`,
    `singleUeChannelMatrix`, `singleUeGram_apply_*`, `strong_law_channel_gram_ae`,
    `strong_law_uncorrelated_properComplexGaussian_ae`,
    `tendsto_singleUe_gram`, `tendsto_singleUe_gram_inv`, `tendsto_singleUe_precoder`,
    `tendsto_singleUe_normalized_blockedSINR`, `proposition1_asymptotic_phase_eq`,
    `proposition1_maximizer_satisfies_phase_eq`,
    `proposition1_exists_maximizer_and_phase_eq`, `proposition1_end_to_end_ae`
  - Corollary 1 (lines 551–558) ↔ `corollary1_asympPhaseRHS_one`,
    `corollary1_trivial_phase_eq_of_mem_Ico`, `corollary1_trivial_phase_eq`,
    `corollary1_arbitrary_phase_maximizes_sinr`

## Formalization Notes

- Section III-A (`Zeinalpour_WCL2022-1976.tex:473-558`, `arXiv:2303.04272v2`): To avoid the
  constant $1 / \sigma_{k,1}^2$ collapse of unnormalized $\mathbf{W}_{\mathrm{ZF}}$,
  `tendsto_singleUe_normalized_blockedSINR` and `proposition1_end_to_end_ae` evaluate the
  asymptotic SINR using the unit-power column-normalized beamformer
  `bsUeZfNormalizedBlockedBeamformer`, whose limit $\mathbf{h}_{k,1}^H \mathbf{\Phi}_k
  \mathbf{R}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,1} / \sigma_{k,1}^2$ admits global maximizers,
  with every maximizer satisfying Proposition 1's fixed-point system on the unit circle at
  every index where the right-hand complex sum is nonzero
  (`proposition1_maximizer_satisfies_phase_eq`, `proposition1_exists_maximizer_and_phase_eq`),
  while `proposition1_asymptotic_phase_eq` verifies the paper's verbatim scale-invariance step
  (Eqs. (12)–(13)).
- Channel scaling (`Zeinalpour_WCL2022-1976.tex:371, 516-527`): The source writes
  $\mathbf{H}_k^H \mathbf{H}_n \to \delta_{k,n}\mathbf{R}_k$ without an explicit $1/M$ factor
  (corresponding to $1/\sqrt{M}$-normalized channel matrices); `strong_law_channel_gram_ae` and
  `strong_law_uncorrelated_properComplexGaussian_ae` formalize the explicit $1/M$-scaled SLLN
  hardening, while `tendsto_singleUe_gram` takes the unscaled matrix limit `hHH` matching
  Eq. (11).
-/

public section

namespace Papers.arxiv_2303_04272

open Matrix Complex Filter Topology MeasureTheory ProbabilityTheory Function
open scoped BigOperators Matrix ComplexOrder

/-! ### Part 3: Proposition 1 — Asymptotic Regime ($M \to \infty$, $L_k = 1$) -/

/-- Index type for the single-UE-per-RIS regime ($L_k = 1$ for every $k \in \mathrm{Fin}\ K$):
$K$ blocked UEs together with $U_d$ direct UEs. -/
abbrev SingleUeIdx (K U_d : ℕ) := Fin K ⊕ Fin U_d

/-- Equivalence between `SingleUeIdx K U_d` and `UeIdx (fun _ ↦ 1) U_d`. -/
def singleUeIdxEquiv (K U_d : ℕ) : SingleUeIdx K U_d ≃ UeIdx (fun _ : Fin K ↦ 1) U_d where
  toFun
    | Sum.inl k => Sum.inl ⟨k, 0⟩
    | Sum.inr u => Sum.inr u
  invFun
    | Sum.inl ⟨k, _⟩ => Sum.inl k
    | Sum.inr u => Sum.inr u
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, ℓ⟩ | u
    · fin_cases ℓ; rfl
    · rfl

/-- Single-UE-per-RIS composite channel matrix
$\mathbf{Q}_1 = [\mathbf{g}_{1,1}, \dots, \mathbf{g}_{K,1}, \mathbf{h}_{d,1}, \dots,
\mathbf{h}_{d,U_d}]^H \in \mathbb{C}^{(K + U_d) \times M}$. -/
noncomputable def singleUeChannelMatrix {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    Matrix (SingleUeIdx K U_d) (Fin M) ℂ :=
  Matrix.of fun idx m ↦
    match idx with
    | Sum.inl k => star (effectiveBlockedChannel (H k) (φ k) (h_b k) m)
    | Sum.inr u => star (h_d u m)

@[simp]
theorem singleUeChannelMatrix_apply_inl {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (k : Fin K) (m : Fin M) :
    singleUeChannelMatrix H φ h_b h_d (Sum.inl k) m =
      star (effectiveBlockedChannel (H k) (φ k) (h_b k) m) := by rfl

@[simp]
theorem singleUeChannelMatrix_apply_inr {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (u : Fin U_d) (m : Fin M) :
    singleUeChannelMatrix H φ h_b h_d (Sum.inr u) m = star (h_d u m) := by rfl

theorem singleUeChannelMatrix_eq_submatrix {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    singleUeChannelMatrix H φ h_b h_d =
      (bsUeChannelMatrix H φ (fun k _ ↦ h_b k) h_d).submatrix (singleUeIdxEquiv K U_d) id := by
  ext idx m
  cases idx <;> simp [singleUeIdxEquiv]

/-- Blocked–blocked Gram entry $\mathbf{g}_{k,1}^H \mathbf{g}_{m,1}$ of
$\mathbf{Q}_1 \mathbf{Q}_1^H$. -/
theorem singleUeGram_apply_inl_inl {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (k m : Fin K) :
    (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
        (Sum.inl k) (Sum.inl m) =
      vecPairing (h_b k)
        ((risDiagMatrix (φ k) * ((H k)ᴴ * H m) * (risDiagMatrix (φ m))ᴴ).mulVec (h_b m)) := by
  have h1 :
      (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
          (Sum.inl k) (Sum.inl m) =
        vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k))
          (effectiveBlockedChannel (H m) (φ m) (h_b m)) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecPairing_def]
  rw [h1, vecPairing_effectiveBlockedChannel, effectiveBlockedChannel_def,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Blocked–direct Gram entry $\mathbf{g}_{k,1}^H \mathbf{h}_{d,u}$ of
$\mathbf{Q}_1 \mathbf{Q}_1^H$. -/
theorem singleUeGram_apply_inl_inr {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (k : Fin K) (u : Fin U_d) :
    (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
        (Sum.inl k) (Sum.inr u) =
      vecPairing (h_b k) ((risDiagMatrix (φ k)).mulVec ((H k)ᴴ.mulVec (h_d u))) := by
  have h1 :
      (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
          (Sum.inl k) (Sum.inr u) =
        vecPairing (effectiveBlockedChannel (H k) (φ k) (h_b k)) (h_d u) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecPairing_def]
  rw [h1, vecPairing_effectiveBlockedChannel, Matrix.mulVec_mulVec]

/-- Direct–blocked Gram entry $\mathbf{h}_{d,u}^H \mathbf{g}_{m,1}$ of
$\mathbf{Q}_1 \mathbf{Q}_1^H$. -/
theorem singleUeGram_apply_inr_inl {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (u : Fin U_d) (m : Fin K) :
    (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
        (Sum.inr u) (Sum.inl m) =
      star (vecPairing (h_b m) ((risDiagMatrix (φ m)).mulVec ((H m)ᴴ.mulVec (h_d u)))) := by
  rw [← singleUeGram_apply_inl_inr H φ h_b h_d m u]
  have h1 :
      (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
          (Sum.inr u) (Sum.inl m) =
        vecPairing (h_d u) (effectiveBlockedChannel (H m) (φ m) (h_b m)) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecPairing_def]
  have h2 :
      (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
          (Sum.inl m) (Sum.inr u) =
        vecPairing (effectiveBlockedChannel (H m) (φ m) (h_b m)) (h_d u) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecPairing_def]
  rw [h1, h2, star_vecPairing]

/-- Direct–direct Gram entry $\mathbf{h}_{d,u}^H \mathbf{h}_{d,v}$ of
$\mathbf{Q}_1 \mathbf{Q}_1^H$. -/
theorem singleUeGram_apply_inr_inr {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (u v : Fin U_d) :
    (singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ)
        (Sum.inr u) (Sum.inr v) =
      vecPairing (h_d u) (h_d v) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vecPairing_def]

/-- Blocked-UE column of $\mathbf{H}_k^H \mathbf{Q}_1^H$. -/
theorem conjTranspose_mul_singleUeChannelMatrix_conjTranspose_inl {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (k m : Fin K) (i : Fin N) :
    ((H k)ᴴ * (singleUeChannelMatrix H φ h_b h_d)ᴴ) i (Sum.inl m) =
      (((H k)ᴴ * H m) * (risDiagMatrix (φ m))ᴴ).mulVec (h_b m) i := by
  have h1 :
      ((H k)ᴴ * (singleUeChannelMatrix H φ h_b h_d)ᴴ) i (Sum.inl m) =
        (H k)ᴴ.mulVec (effectiveBlockedChannel (H m) (φ m) (h_b m)) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [h1, effectiveBlockedChannel_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Direct-UE column of $\mathbf{H}_k^H \mathbf{Q}_1^H$. -/
theorem conjTranspose_mul_singleUeChannelMatrix_conjTranspose_inr {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) (k : Fin K) (u : Fin U_d)
    (i : Fin N) :
    ((H k)ᴴ * (singleUeChannelMatrix H φ h_b h_d)ᴴ) i (Sum.inr u) =
      ((H k)ᴴ.mulVec (h_d u)) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- Channel matrix $\mathbf{H}_M \in \mathbb{C}^{M \times N}$ constructed by stacking the first
$M$ antenna-row random vectors $Z_0(\omega), \dots, Z_{M-1}(\omega) \in \mathbb{C}^N$. -/
def antennaRowMatrix {Ω : Type*} {N : ℕ} (Z : ℕ → Ω → Fin N → ℂ) (M : ℕ) (ω : Ω) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m i ↦ Z m.1 ω i

@[simp]
theorem antennaRowMatrix_apply {Ω : Type*} {N : ℕ} (Z : ℕ → Ω → Fin N → ℂ) (M : ℕ) (ω : Ω)
    (m : Fin M) (i : Fin N) :
    antennaRowMatrix Z M ω m i = Z m.1 ω i := by rfl

private lemma tendsto_matrix_iff {α m n R : Type*} [TopologicalSpace R] {f : α → Matrix m n R}
    {l : Filter α} {A : Matrix m n R} :
    Tendsto f l (𝓝 A) ↔ ∀ i j, Tendsto (fun x ↦ f x i j) l (𝓝 (A i j)) := by
  have h : Tendsto (fun x ↦ Matrix.of.symm (f x)) l (𝓝 (Matrix.of.symm A)) ↔
      ∀ i j, Tendsto (fun x ↦ f x i j) l (𝓝 (A i j)) := by
    rw [tendsto_pi_nhds]
    exact forall_congr' fun _ ↦ tendsto_pi_nhds
  exact h

/-- Almost-sure channel hardening via the strong law of large numbers: for sequences of i.i.d.
antenna-row random vectors with integrable entrywise cross-products, the normalized sample Gram
matrix $\frac{1}{M} \mathbf{H}_X^H \mathbf{H}_Y$ converges almost surely as $M \to \infty$ to
the expectation matrix $\mathbb{E}[X_0^* Y_0^T]$. -/
theorem strong_law_channel_gram_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (X Y : ℕ → Ω → Fin N → ℂ)
    (hint : ∀ i j : Fin N, Integrable (fun ω ↦ star (X 0 ω i) * Y 0 ω j) μ)
    (hindep : ∀ i j : Fin N,
      Pairwise ((· ⟂ᵢ[μ] ·) on fun m ω ↦ star (X m ω i) * Y m ω j))
    (hident : ∀ i j : Fin N, ∀ m : ℕ,
      IdentDistrib (fun ω ↦ star (X m ω i) * Y m ω j)
        (fun ω ↦ star (X 0 ω i) * Y 0 ω j) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun M : ℕ ↦ ((M : ℝ)⁻¹ : ℂ) • ((antennaRowMatrix X M ω)ᴴ * antennaRowMatrix Y M ω))
      atTop
      (𝓝 (Matrix.of fun i j ↦ ∫ ω, star (X 0 ω i) * Y 0 ω j ∂μ)) := by
  have hentry : ∀ p : Fin N × Fin N, ∀ᵐ ω ∂μ, Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, star (X m ω p.1) * Y m ω p.2)
      atTop
      (𝓝 (∫ ω, star (X 0 ω p.1) * Y 0 ω p.2 ∂μ)) :=
    fun p ↦ ProbabilityTheory.strong_law_ae _ (hint p.1 p.2) (hindep p.1 p.2) (hident p.1 p.2)
  have hall : ∀ᵐ ω ∂μ, ∀ p : Fin N × Fin N, Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, star (X m ω p.1) * Y m ω p.2)
      atTop
      (𝓝 (∫ ω, star (X 0 ω p.1) * Y 0 ω p.2 ∂μ)) :=
    ae_all_iff.mpr hentry
  filter_upwards [hall] with ω hω
  rw [tendsto_matrix_iff]
  intro i j
  have heq :
      (fun M : ℕ ↦ (((M : ℝ)⁻¹ : ℂ) • ((antennaRowMatrix X M ω)ᴴ * antennaRowMatrix Y M ω)) i j) =
        fun M : ℕ ↦ (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, star (X m ω i) * Y m ω j := by
    ext M
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      antennaRowMatrix_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun m ↦ star (X m ω i) * Y m ω j) M
  rw [heq]
  exact hω (i, j)

/-- Specialization of `strong_law_channel_gram_ae` to two independent i.i.d. sequences of
zero-mean proper complex Gaussian antenna rows: when `X` and `Y` are independent across
sequences and i.i.d. across antennas with `HasLaw (X m) (properComplexGaussianMeasure 0 R_X) μ`
and `HasLaw (Y m) (properComplexGaussianMeasure 0 R_Y) μ`, the cross-Gram matrix
`((M : ℝ)⁻¹ : ℂ) • (antennaRowMatrix X M ω)ᴴ * antennaRowMatrix Y M ω` converges almost surely
to `0`. -/
theorem strong_law_uncorrelated_properComplexGaussian_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (X Y : ℕ → Ω → Fin N → ℂ) (R_X R_Y : Matrix (Fin N) (Fin N) ℂ)
    (hX_law : ∀ m, HasLaw (X m) (TauCeti.Probability.properComplexGaussianMeasure 0 R_X) μ)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.properComplexGaussianMeasure 0 R_Y) μ)
    (hXY_indep : ∀ m, X m ⟂ᵢ[μ] Y m)
    (h_pair : ∀ i j : Fin N,
      Pairwise ((· ⟂ᵢ[μ] ·) on fun m ω ↦ star (X m ω i) * Y m ω j))
    (h_ident : ∀ i j : Fin N, ∀ m : ℕ,
      IdentDistrib (fun ω ↦ star (X m ω i) * Y m ω j)
        (fun ω ↦ star (X 0 ω i) * Y 0 ω j) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun M : ℕ ↦ ((M : ℝ)⁻¹ : ℂ) • ((antennaRowMatrix X M ω)ᴴ * antennaRowMatrix Y M ω))
      atTop (𝓝 (0 : Matrix (Fin N) (Fin N) ℂ)) := by
  have hX_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ X 0 ω i) μ := fun i ↦
    (continuous_apply i).measurable.comp_aemeasurable (hX_law 0).aemeasurable
  have hY_meas : ∀ j : Fin N, AEMeasurable (fun ω ↦ Y 0 ω j) μ := fun j ↦
    (continuous_apply j).measurable.comp_aemeasurable (hY_law 0).aemeasurable
  have hX_memLp : ∀ i : Fin N, MemLp (fun ω ↦ star (X 0 ω i)) 2 μ := by
    intro i
    have hm : MemLp (fun z : Fin N → ℂ ↦ z i) 2
        (TauCeti.Probability.properComplexGaussianMeasure 0 R_X) :=
      TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_X i 2 (by simp)
    exact (ProbabilityTheory.HasLaw.memLp_comp (hX_law 0) hm).star
  have hY_memLp : ∀ j : Fin N, MemLp (fun ω ↦ Y 0 ω j) 2 μ := by
    intro j
    have hm : MemLp (fun z : Fin N → ℂ ↦ z j) 2
        (TauCeti.Probability.properComplexGaussianMeasure 0 R_Y) :=
      TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_Y j 2 (by simp)
    exact ProbabilityTheory.HasLaw.memLp_comp (hY_law 0) hm
  have hint : ∀ i j : Fin N, Integrable (fun ω ↦ star (X 0 ω i) * Y 0 ω j) μ := fun i j ↦
    (hX_memLp i).integrable_mul (hY_memLp j)
  have hzero : (Matrix.of fun i j : Fin N ↦ ∫ ω, star (X 0 ω i) * Y 0 ω j ∂μ) = 0 := by
    ext i j
    have hind : (fun ω ↦ star (X 0 ω i)) ⟂ᵢ[μ] (fun ω ↦ Y 0 ω j) :=
      (hXY_indep 0).comp (continuous_star.comp (continuous_apply i)).measurable
        (continuous_apply j).measurable
    have hmul : ∫ ω, star (X 0 ω i) * Y 0 ω j ∂μ =
        (∫ ω, star (X 0 ω i) ∂μ) * (∫ ω, Y 0 ω j ∂μ) :=
      hind.integral_fun_mul_eq_mul_integral
        (continuous_star.aestronglyMeasurable.comp_aemeasurable (hX_meas i))
        (hY_meas j).aestronglyMeasurable
    have hmeanY : ∫ ω, Y 0 ω j ∂μ = 0 := by
      have hmap : ∫ ω, Y 0 ω j ∂μ =
          ∫ z : Fin N → ℂ, z j ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_Y :=
        (hY_law 0).integral_comp (continuous_apply j).measurable.aestronglyMeasurable
      have hid : (∫ z : Fin N → ℂ, z ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_Y) =
          (0 : Fin N → ℂ) :=
        TauCeti.Probability.integral_id_properComplexGaussianMeasure 0 R_Y
      have hint_all : Integrable (fun z : Fin N → ℂ ↦ z)
          (TauCeti.Probability.properComplexGaussianMeasure 0 R_Y) :=
        integrable_pi_iff.mpr fun k ↦
          (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_Y k 2
            (by simp)).integrable one_le_two
      have heval : (∫ z : Fin N → ℂ, z j ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_Y) =
          (∫ z : Fin N → ℂ, z ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_Y) j :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j).integral_comp_comm
          hint_all
      rw [hmap, heval, hid, Pi.zero_apply]
    change ∫ ω, star (X 0 ω i) * Y 0 ω j ∂μ = 0
    rw [hmul, hmeanY, mul_zero]
  exact hzero ▸ strong_law_channel_gram_ae X Y hint h_pair h_ident

/-- Asymptotic quadratic form $\alpha_k(\phi_k) = \mathrm{Re}(\mathbf{h}_k^H \mathbf{\Phi}_k
\mathbf{R}_k \mathbf{\Phi}_k^H \mathbf{h}_k)$. -/
noncomputable def asympQuadForm {N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ) (φ_k : Fin N → ℝ)
    (h_k : Fin N → ℂ) : ℝ :=
  (vecPairing h_k ((risDiagMatrix φ_k * R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k)).re

theorem asympQuadForm_def {N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ) (φ_k : Fin N → ℝ)
    (h_k : Fin N → ℂ) :
    asympQuadForm R_k φ_k h_k =
      (vecPairing h_k ((risDiagMatrix φ_k * R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k)).re := by rfl

/-- When $\mathbf{R}_k$ is Hermitian, the quadratic form
$\mathbf{h}_k^H \mathbf{\Phi}_k \mathbf{R}_k \mathbf{\Phi}_k^H \mathbf{h}_k$ is purely real. -/
theorem ofReal_asympQuadForm {N : ℕ} {R_k : Matrix (Fin N) (Fin N) ℂ} (hR : R_k.IsHermitian)
    (φ_k : Fin N → ℝ) (h_k : Fin N → ℂ) :
    ((asympQuadForm R_k φ_k h_k : ℝ) : ℂ) =
      vecPairing h_k ((risDiagMatrix φ_k * R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k) := by
  set z := vecPairing h_k ((risDiagMatrix φ_k * R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k)
  have hstar : star z = z := by
    dsimp only [z]
    rw [star_vecPairing, vecPairing_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  have him : z.im = 0 := by
    have h1 := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl him.symm

/-- When $\mathbf{R}_k$ is positive definite and $\mathbf{h}_k \ne 0$, the asymptotic quadratic
form $\alpha_k(\phi_k)$ is strictly positive. -/
theorem asympQuadForm_pos {N : ℕ} {R_k : Matrix (Fin N) (Fin N) ℂ} (hR : R_k.PosDef)
    (φ_k : Fin N → ℝ) {h_k : Fin N → ℂ} (hh : h_k ≠ 0) :
    0 < asympQuadForm R_k φ_k h_k := by
  let y : Fin N → ℂ := (risDiagMatrix φ_k)ᴴ.mulVec h_k
  have hy : y ≠ 0 := by
    intro h0
    apply hh
    calc
      h_k = (1 : Matrix (Fin N) (Fin N) ℂ).mulVec h_k := (Matrix.one_mulVec h_k).symm
      _ = (risDiagMatrix φ_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k := by
        rw [risDiagMatrix_mul_conjTranspose]
      _ = (risDiagMatrix φ_k).mulVec y := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have heq :
      vecPairing h_k ((risDiagMatrix φ_k * R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k) =
        star y ⬝ᵥ R_k.mulVec y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecPairing_mulVec, vecPairing_def]
    rfl
  rw [asympQuadForm_def, heq]
  exact hR.re_dotProduct_pos hy

/-- Limiting diagonal Gram matrix $\mathbf{D}_{\infty} = \mathrm{diag}(\alpha_1, \dots, \alpha_K,
d_1, \dots, d_{U_d})$ as $M \to \infty$. -/
noncomputable def asympGramLimit {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ) :
    Matrix (SingleUeIdx K U_d) (SingleUeIdx K U_d) ℂ :=
  Matrix.diagonal (Sum.elim (fun m ↦ (asympQuadForm (R m) (φ m) (h_b m) : ℂ))
    (fun u ↦ (d u : ℂ)))

/-- Explicit inverse of the limiting diagonal Gram matrix. -/
noncomputable def asympGramLimitInv {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ) :
    Matrix (SingleUeIdx K U_d) (SingleUeIdx K U_d) ℂ :=
  Matrix.diagonal (Sum.elim (fun m ↦ ((asympQuadForm (R m) (φ m) (h_b m) : ℂ))⁻¹)
    (fun u ↦ ((d u : ℂ))⁻¹))

private lemma asympGramLimit_det_ne_zero {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ)
    (hR : ∀ m, (R m).PosDef) (hh_b : ∀ m, h_b m ≠ 0) (hd : ∀ u, 0 < d u) :
    (asympGramLimit R φ h_b d).det ≠ 0 := by
  rw [asympGramLimit, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ?_
  cases idx with
  | inl m =>
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (asympQuadForm_pos (hR m) (φ m) (hh_b m)))
  | inr u =>
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hd u))

private lemma asympGramLimit_inv_eq {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ)
    (hR : ∀ m, (R m).PosDef) (hh_b : ∀ m, h_b m ≠ 0) (hd : ∀ u, 0 < d u) :
    (asympGramLimit R φ h_b d)⁻¹ = asympGramLimitInv R φ h_b d := by
  refine Matrix.inv_eq_right_inv ?_
  rw [asympGramLimit, asympGramLimitInv, Matrix.diagonal_mul_diagonal]
  have h1 :
      (fun idx : SingleUeIdx K U_d ↦
          Sum.elim (fun m ↦ (asympQuadForm (R m) (φ m) (h_b m) : ℂ)) (fun u ↦ (d u : ℂ)) idx *
          Sum.elim (fun m ↦ ((asympQuadForm (R m) (φ m) (h_b m) : ℂ))⁻¹)
            (fun u ↦ ((d u : ℂ))⁻¹) idx) = fun _ ↦ 1 := by
    ext idx
    cases idx with
    | inl m =>
      exact mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (asympQuadForm_pos (hR m) (φ m) (hh_b m))))
    | inr u =>
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hd u)))
  rw [h1, Matrix.diagonal_one]

private lemma continuous_vecPairing_right {n : Type*} [Fintype n] (u : n → ℂ) :
    Continuous fun v : n → ℂ ↦ vecPairing u v := by
  simp_rw [vecPairing_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_apply i)

private lemma continuous_mulVec_matrix {m n : Type*} [Fintype n] (v : n → ℂ) :
    Continuous fun A : Matrix m n ℂ ↦ A.mulVec v :=
  continuous_id.matrix_mulVec continuous_const

private lemma continuous_mulVec_vec {m n : Type*} [Fintype n] (A : Matrix m n ℂ) :
    Continuous fun v : n → ℂ ↦ A.mulVec v :=
  continuous_const.matrix_mulVec continuous_id

private lemma continuous_matrix_mul_left {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) :
    Continuous fun B : Matrix m n ℂ ↦ A * B :=
  continuous_const.matrix_mul continuous_id

private lemma continuous_matrix_mul_right {l m n : Type*} [Fintype m] (B : Matrix m n ℂ) :
    Continuous fun A : Matrix l m ℂ ↦ A * B :=
  continuous_id.matrix_mul continuous_const

/-- Asymptotic convergence of the composite Gram matrix $\mathbf{Q}_1 \mathbf{Q}_1^H$ to the
positive-definite diagonal limit $\mathbf{D}_{\infty}$ as $M \to \infty$. -/
theorem tendsto_singleUe_gram {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ)
    (H : ∀ M : ℕ, Fin K → Matrix (Fin M) (Fin N) ℂ)
    (h_d : ∀ M : ℕ, Fin U_d → Fin M → ℂ)
    (hR : ∀ m, (R m).IsHermitian)
    (hHH : ∀ k m : Fin K,
      Tendsto (fun M ↦ (H M k)ᴴ * H M m) atTop (𝓝 (if k = m then R k else 0)))
    (hHh : ∀ k : Fin K, ∀ u : Fin U_d,
      Tendsto (fun M ↦ (H M k)ᴴ.mulVec (h_d M u)) atTop (𝓝 0))
    (hhh : ∀ u v : Fin U_d,
      Tendsto (fun M ↦ vecPairing (h_d M u) (h_d M v)) atTop
        (𝓝 (if u = v then (d u : ℂ) else 0))) :
    Tendsto
      (fun M ↦ singleUeChannelMatrix (H M) φ h_b (h_d M) *
        (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)
      atTop (𝓝 (asympGramLimit R φ h_b d)) := by
  rw [tendsto_matrix_iff]
  intro idx₁ idx₂
  cases idx₁ with
  | inl k =>
    cases idx₂ with
    | inl m =>
      simp_rw [singleUeGram_apply_inl_inl]
      have hcont : Continuous fun X : Matrix (Fin N) (Fin N) ℂ ↦
          vecPairing (h_b k)
            ((risDiagMatrix (φ k) * X * (risDiagMatrix (φ m))ᴴ).mulVec (h_b m)) :=
        (continuous_vecPairing_right (h_b k)).comp
          ((continuous_mulVec_matrix (h_b m)).comp
            ((continuous_matrix_mul_right (risDiagMatrix (φ m))ᴴ).comp
              (continuous_matrix_mul_left (risDiagMatrix (φ k)))))
      have ht := (hcont.tendsto _).comp (hHH k m)
      have hlim :
          vecPairing (h_b k)
              ((risDiagMatrix (φ k) * (if k = m then R k else 0) *
                (risDiagMatrix (φ m))ᴴ).mulVec (h_b m)) =
            asympGramLimit R φ h_b d (Sum.inl k) (Sum.inl m) := by
        by_cases hkm : k = m
        · subst hkm
          simp [asympGramLimit, ofReal_asympQuadForm (hR k)]
        · simp [asympGramLimit, hkm]
      rw [hlim] at ht
      exact ht
    | inr u =>
      simp_rw [singleUeGram_apply_inl_inr]
      have hcont : Continuous fun v : Fin N → ℂ ↦
          vecPairing (h_b k) ((risDiagMatrix (φ k)).mulVec v) :=
        (continuous_vecPairing_right (h_b k)).comp
          (continuous_mulVec_vec (risDiagMatrix (φ k)))
      have ht := (hcont.tendsto 0).comp (hHh k u)
      have hlim : vecPairing (h_b k) ((risDiagMatrix (φ k)).mulVec 0) =
          asympGramLimit R φ h_b d (Sum.inl k) (Sum.inr u) := by
        simp [asympGramLimit]
      rw [hlim] at ht
      exact ht
  | inr u =>
    cases idx₂ with
    | inl m =>
      simp_rw [singleUeGram_apply_inr_inl]
      have hcont : Continuous fun v : Fin N → ℂ ↦
          star (vecPairing (h_b m) ((risDiagMatrix (φ m)).mulVec v)) :=
        continuous_star.comp ((continuous_vecPairing_right (h_b m)).comp
          (continuous_mulVec_vec (risDiagMatrix (φ m))))
      have ht := (hcont.tendsto 0).comp (hHh m u)
      have hlim : star (vecPairing (h_b m) ((risDiagMatrix (φ m)).mulVec 0)) =
          asympGramLimit R φ h_b d (Sum.inr u) (Sum.inl m) := by
        simp [asympGramLimit]
      rw [hlim] at ht
      exact ht
    | inr v =>
      simp_rw [singleUeGram_apply_inr_inr]
      have ht := hhh u v
      have hlim : (if u = v then (d u : ℂ) else 0) =
          asympGramLimit R φ h_b d (Sum.inr u) (Sum.inr v) := by
        by_cases huv : u = v
        · subst huv
          simp [asympGramLimit]
        · simp [asympGramLimit, huv]
      rw [hlim] at ht
      exact ht

/-- Asymptotic convergence of the inverse Gram matrix $(\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1}$ to
$\mathbf{D}_{\infty}^{-1}$ as $M \to \infty$. -/
theorem tendsto_singleUe_gram_inv {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ)
    (H : ∀ M : ℕ, Fin K → Matrix (Fin M) (Fin N) ℂ)
    (h_d : ∀ M : ℕ, Fin U_d → Fin M → ℂ)
    (hR : ∀ m, (R m).PosDef) (hh_b : ∀ m, h_b m ≠ 0) (hd : ∀ u, 0 < d u)
    (hHH : ∀ k m : Fin K,
      Tendsto (fun M ↦ (H M k)ᴴ * H M m) atTop (𝓝 (if k = m then R k else 0)))
    (hHh : ∀ k : Fin K, ∀ u : Fin U_d,
      Tendsto (fun M ↦ (H M k)ᴴ.mulVec (h_d M u)) atTop (𝓝 0))
    (hhh : ∀ u v : Fin U_d,
      Tendsto (fun M ↦ vecPairing (h_d M u) (h_d M v)) atTop
        (𝓝 (if u = v then (d u : ℂ) else 0))) :
    Tendsto
      (fun M ↦ (singleUeChannelMatrix (H M) φ h_b (h_d M) *
        (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)⁻¹)
      atTop (𝓝 (asympGramLimitInv R φ h_b d)) := by
  have hgram := tendsto_singleUe_gram R φ h_b d H h_d (fun m ↦ (hR m).isHermitian) hHH hHh hhh
  have hdet : (asympGramLimit R φ h_b d).det ≠ 0 :=
    asympGramLimit_det_ne_zero R φ h_b d hR hh_b hd
  have hcont : ContinuousAt (fun A : Matrix (SingleUeIdx K U_d) (SingleUeIdx K U_d) ℂ ↦ A⁻¹)
      (asympGramLimit R φ h_b d) :=
    ContinuousAt.matrix_inv continuousAt_id hdet
  rw [← asympGramLimit_inv_eq R φ h_b d hR hh_b hd]
  exact hcont.tendsto.comp hgram

/-- Asymptotic convergence of the BS-UE-ZF precoder vector
$\mathbf{H}_k^H \mathbf{Q}_1^H (\mathbf{Q}_1 \mathbf{Q}_1^H)^{-1} \mathbf{e}_k$ to
$\alpha_k^{-1} \mathbf{R}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,1}$ as $M \to \infty$. -/
theorem tendsto_singleUe_precoder {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ)
    (H : ∀ M : ℕ, Fin K → Matrix (Fin M) (Fin N) ℂ)
    (h_d : ∀ M : ℕ, Fin U_d → Fin M → ℂ)
    (hR : ∀ m, (R m).PosDef) (hh_b : ∀ m, h_b m ≠ 0) (hd : ∀ u, 0 < d u)
    (hHH : ∀ k m : Fin K,
      Tendsto (fun M ↦ (H M k)ᴴ * H M m) atTop (𝓝 (if k = m then R k else 0)))
    (hHh : ∀ k : Fin K, ∀ u : Fin U_d,
      Tendsto (fun M ↦ (H M k)ᴴ.mulVec (h_d M u)) atTop (𝓝 0))
    (hhh : ∀ u v : Fin U_d,
      Tendsto (fun M ↦ vecPairing (h_d M u) (h_d M v)) atTop
        (𝓝 (if u = v then (d u : ℂ) else 0)))
    (k : Fin K) :
    Tendsto
      (fun M ↦
        ((H M k)ᴴ * (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ *
          (singleUeChannelMatrix (H M) φ h_b (h_d M) *
            (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)⁻¹).mulVec
          (Pi.single (Sum.inl k) 1))
      atTop
      (𝓝 (((asympQuadForm (R k) (φ k) (h_b k) : ℂ)⁻¹) •
        (R k * (risDiagMatrix (φ k))ᴴ).mulVec (h_b k))) := by
  let B_lim : Matrix (Fin N) (SingleUeIdx K U_d) ℂ :=
    Matrix.of fun i idx ↦
      match idx with
      | Sum.inl m => if k = m then (R k * (risDiagMatrix (φ k))ᴴ).mulVec (h_b k) i else 0
      | Sum.inr _ => 0
  have hB : Tendsto (fun M ↦ (H M k)ᴴ * (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)
      atTop (𝓝 B_lim) := by
    rw [tendsto_matrix_iff]
    intro i idx
    cases idx with
    | inl m =>
      simp_rw [conjTranspose_mul_singleUeChannelMatrix_conjTranspose_inl]
      have hcont : Continuous fun X : Matrix (Fin N) (Fin N) ℂ ↦
          (X * (risDiagMatrix (φ m))ᴴ).mulVec (h_b m) i :=
        (continuous_apply i).comp ((continuous_mulVec_matrix (h_b m)).comp
          (continuous_matrix_mul_right (risDiagMatrix (φ m))ᴴ))
      have ht := (hcont.tendsto _).comp (hHH k m)
      have hlim : (((if k = m then R k else 0) * (risDiagMatrix (φ m))ᴴ).mulVec (h_b m)) i =
          B_lim i (Sum.inl m) := by
        by_cases hkm : k = m
        · subst hkm; simp [B_lim]
        · simp [B_lim, hkm]
      rw [hlim] at ht
      exact ht
    | inr u =>
      simp_rw [conjTranspose_mul_singleUeChannelMatrix_conjTranspose_inr]
      have ht := ((continuous_apply i).tendsto (0 : Fin N → ℂ)).comp (hHh k u)
      have hlim : (0 : Fin N → ℂ) i = B_lim i (Sum.inr u) := by
        simp [B_lim]
      rw [hlim] at ht
      exact ht
  have hinv := tendsto_singleUe_gram_inv R φ h_b d H h_d hR hh_b hd hHH hHh hhh
  have hprod :
      Tendsto
        (fun M ↦ (H M k)ᴴ * (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ *
          (singleUeChannelMatrix (H M) φ h_b (h_d M) *
            (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)⁻¹)
        atTop (𝓝 (B_lim * asympGramLimitInv R φ h_b d)) :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto _).comp (hB.prodMk_nhds hinv)
  have hvec := ((continuous_mulVec_matrix (Pi.single (Sum.inl k) (1 : ℂ))).tendsto _).comp hprod
  have hlim :
      (B_lim * asympGramLimitInv R φ h_b d).mulVec (Pi.single (Sum.inl k) 1) =
        ((asympQuadForm (R k) (φ k) (h_b k) : ℂ)⁻¹) •
          (R k * (risDiagMatrix (φ k))ᴴ).mulVec (h_b k) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Sum.inl k)]
    · simp [B_lim, asympGramLimitInv, mul_comm]
    · intro idx _ hidx
      simp [asympGramLimitInv, Matrix.diagonal_apply_ne _ hidx]
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  rw [hlim] at hvec
  exact hvec

/-- Complex argument inside the asymptotic phase fixed-point system:
$h_{k,i}^* \sum_{\ell=1}^N R_{k,i,\ell} e^{-j\phi_{k,\ell}} h_{k,\ell}$. -/
noncomputable def asympPhaseRHS {N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ) (φ_k : Fin N → ℝ)
    (h_k : Fin N → ℂ) (i : Fin N) : ℂ :=
  star (h_k i) * ∑ ℓ : Fin N, R_k i ℓ * star (risPhaseFactor (φ_k ℓ)) * h_k ℓ

theorem asympPhaseRHS_def {N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ) (φ_k : Fin N → ℝ)
    (h_k : Fin N → ℂ) (i : Fin N) :
    asympPhaseRHS R_k φ_k h_k i =
      star (h_k i) * ∑ ℓ : Fin N, R_k i ℓ * star (risPhaseFactor (φ_k ℓ)) * h_k ℓ := by rfl

/-- Proposition 1 (scale invariance): because $\alpha_k = \mathbf{h}_{k,1}^H \mathbf{\Phi}_k
\mathbf{R}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,1}$ is real and strictly positive, the limiting
phase equation reduces to
$-\arg\big(h_{k,1,i}^* \sum_{\ell=1}^N R_{k,i,\ell} e^{-j\phi_{k,\ell}} h_{k,1,\ell}\big)$. -/
theorem proposition1_asymptotic_phase_eq {N : ℕ} {R_k : Matrix (Fin N) (Fin N) ℂ}
    (hR : R_k.PosDef) (φ_k : Fin N → ℝ) {h_k : Fin N → ℂ} (hh : h_k ≠ 0) (i : Fin N) :
    -Complex.arg (star (h_k i) *
        (((asympQuadForm R_k φ_k h_k : ℂ)⁻¹) •
          (R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k) i) =
      -Complex.arg (asympPhaseRHS R_k φ_k h_k i) := by
  have hpos : 0 < (asympQuadForm R_k φ_k h_k)⁻¹ :=
    inv_pos.mpr (asympQuadForm_pos hR φ_k hh)
  have hmul :
      star (h_k i) *
          (((asympQuadForm R_k φ_k h_k : ℂ)⁻¹) •
            (R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k) i =
        (((asympQuadForm R_k φ_k h_k)⁻¹ : ℝ) : ℂ) * asympPhaseRHS R_k φ_k h_k i := by
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv, asympPhaseRHS_def]
    have hv : (R_k * (risDiagMatrix φ_k)ᴴ).mulVec h_k i =
        ∑ ℓ : Fin N, R_k i ℓ * star (risPhaseFactor (φ_k ℓ)) * h_k ℓ := by
      simp [Matrix.mulVec, dotProduct, risDiagMatrix_conjTranspose, Matrix.mul_diagonal]
    rw [hv]
    ring
  rw [hmul, Complex.arg_real_mul _ hpos]

/-- Asymptotic normalized ZF SINR
$\mathbf{h}_{k,1}^H \mathbf{\Phi}_k \mathbf{R}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,1} /
\sigma_{k,1}^2$. -/
noncomputable def asympNormalizedSINR {N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_k : Fin N → ℂ) (σ_sq : ℝ) : ℝ :=
  asympQuadForm R_k φ_k h_k / σ_sq

theorem asympNormalizedSINR_def {N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_k : Fin N → ℂ) (σ_sq : ℝ) :
    asympNormalizedSINR R_k φ_k h_k σ_sq = asympQuadForm R_k φ_k h_k / σ_sq := by rfl

private lemma singleUeGram_eq_submatrix {K U_d M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    singleUeChannelMatrix H φ h_b h_d * (singleUeChannelMatrix H φ h_b h_d)ᴴ =
      (bsUeChannelMatrix H φ (fun m (_ : Fin 1) ↦ h_b m) h_d *
        (bsUeChannelMatrix H φ (fun m (_ : Fin 1) ↦ h_b m) h_d)ᴴ).submatrix
        (singleUeIdxEquiv K U_d) (singleUeIdxEquiv K U_d) := by
  ext idx₁ idx₂
  simp [singleUeChannelMatrix_eq_submatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma inv_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) (hdet : IsUnit A.det) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply]
  have hsum :
      (∑ k : α, A (e i) (e k) * A⁻¹ (e k) (e j)) =
        ∑ k' : β, A (e i) k' * A⁻¹ k' (e j) :=
    Equiv.sum_comp e (fun k' ↦ A (e i) k' * A⁻¹ k' (e j))
  calc
    ∑ k : α, (A.submatrix e e) i k * (A⁻¹.submatrix e e) k j
        = ∑ k' : β, A (e i) k' * A⁻¹ k' (e j) := hsum
    _ = (A * A⁻¹) (e i) (e j) := by rw [Matrix.mul_apply]
    _ = (1 : Matrix β β ℂ) (e i) (e j) := by rw [Matrix.mul_nonsing_inv A hdet]
    _ = (1 : Matrix α α ℂ) i j := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, e.injective.ne hij]

/-- Convergence of the finite-antenna unit-power normalized BS-UE-ZF blocked-UE SINR: under the
Gram-convergence hypotheses of Proposition 1 and $\sigma^2 > 0$, the unit-power normalized
blocked-UE SINR for blocked UE $k$ converges as $M \to \infty$ to
`asympNormalizedSINR (R k) (φ k) (h_b k) σ_sq`. -/
theorem tendsto_singleUe_normalized_blockedSINR {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : Fin K → Fin N → ℂ) (d : Fin U_d → ℝ) (σ_sq : ℝ)
    (H : ∀ M : ℕ, Fin K → Matrix (Fin M) (Fin N) ℂ)
    (h_d : ∀ M : ℕ, Fin U_d → Fin M → ℂ)
    (hR : ∀ m, (R m).PosDef) (hh_b : ∀ m, h_b m ≠ 0) (hd : ∀ u, 0 < d u) (hσ : 0 < σ_sq)
    (hHH : ∀ k m : Fin K,
      Tendsto (fun M ↦ (H M k)ᴴ * H M m) atTop (𝓝 (if k = m then R k else 0)))
    (hHh : ∀ k : Fin K, ∀ u : Fin U_d,
      Tendsto (fun M ↦ (H M k)ᴴ.mulVec (h_d M u)) atTop (𝓝 0))
    (hhh : ∀ u v : Fin U_d,
      Tendsto (fun M ↦ vecPairing (h_d M u) (h_d M v)) atTop
        (𝓝 (if u = v then (d u : ℂ) else 0)))
    (k : Fin K) :
    Tendsto
      (fun M ↦
        blockedSINR (H M k) (φ k) (h_b k)
          (bsUeZfNormalizedBlockedBeamformer (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M))
          (bsUeZfNormalizedDirectBeamformer (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M))
          σ_sq k (0 : Fin 1))
      atTop
      (𝓝 (asympNormalizedSINR (R k) (φ k) (h_b k) σ_sq)) := by
  have hgram := tendsto_singleUe_gram R φ h_b d H h_d (fun m ↦ (hR m).isHermitian) hHH hHh hhh
  have hinv := tendsto_singleUe_gram_inv R φ h_b d H h_d hR hh_b hd hHH hHh hhh
  have hdet_lim : (asympGramLimit R φ h_b d).det ≠ 0 :=
    asympGramLimit_det_ne_zero R φ h_b d hR hh_b hd
  have hdet_tendsto :
      Tendsto
        (fun M ↦ (singleUeChannelMatrix (H M) φ h_b (h_d M) *
          (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ).det)
        atTop (𝓝 (asympGramLimit R φ h_b d).det) :=
    (Continuous.matrix_det continuous_id).tendsto _ |>.comp hgram
  have hdet_ev :
      ∀ᶠ M in atTop,
        (singleUeChannelMatrix (H M) φ h_b (h_d M) *
          (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ).det ≠ 0 :=
    hdet_tendsto.eventually_ne hdet_lim
  have hentry_inv :
      Tendsto
        (fun M ↦
          ((singleUeChannelMatrix (H M) φ h_b (h_d M) *
            (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)⁻¹ (Sum.inl k) (Sum.inl k)).re)
        atTop (𝓝 (asympQuadForm (R k) (φ k) (h_b k))⁻¹) := by
    have h1 := (tendsto_matrix_iff.mp hinv) (Sum.inl k) (Sum.inl k)
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    have hlim : (asympGramLimitInv R φ h_b d (Sum.inl k) (Sum.inl k)).re =
        (asympQuadForm (R k) (φ k) (h_b k))⁻¹ := by
      simp [asympGramLimitInv, ← Complex.ofReal_inv]
    rwa [hlim] at h2
  have hα_pos : 0 < asympQuadForm (R k) (φ k) (h_b k) :=
    asympQuadForm_pos (hR k) (φ k) (hh_b k)
  have hdenom_ne : (asympQuadForm (R k) (φ k) (h_b k))⁻¹ * σ_sq ≠ 0 :=
    ne_of_gt (mul_pos (inv_pos.mpr hα_pos) hσ)
  have hsinr_lim :
      Tendsto
        (fun M ↦
          1 / (((singleUeChannelMatrix (H M) φ h_b (h_d M) *
            (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)⁻¹ (Sum.inl k) (Sum.inl k)).re * σ_sq))
        atTop (𝓝 (asympNormalizedSINR (R k) (φ k) (h_b k) σ_sq)) := by
    have hmul :
        Tendsto
          (fun M ↦
            ((singleUeChannelMatrix (H M) φ h_b (h_d M) *
              (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)⁻¹ (Sum.inl k) (Sum.inl k)).re * σ_sq)
          atTop (𝓝 ((asympQuadForm (R k) (φ k) (h_b k))⁻¹ * σ_sq)) :=
      hentry_inv.mul tendsto_const_nhds
    have hdiv := tendsto_const_nhds (x := (1 : ℝ)) |>.div hmul hdenom_ne
    have heq_lim :
        1 / ((asympQuadForm (R k) (φ k) (h_b k))⁻¹ * σ_sq) =
          asympNormalizedSINR (R k) (φ k) (h_b k) σ_sq := by
      rw [asympNormalizedSINR_def]
      field_simp [ne_of_gt hα_pos, ne_of_gt hσ]
    rwa [heq_lim] at hdiv
  refine hsinr_lim.congr' ?_
  filter_upwards [hdet_ev] with M hdetM
  have hsub := singleUeGram_eq_submatrix (H M) φ h_b (h_d M)
  have hdet_eq :
      (singleUeChannelMatrix (H M) φ h_b (h_d M) *
        (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ).det =
        (bsUeChannelMatrix (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M) *
          (bsUeChannelMatrix (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M))ᴴ).det := by
    rw [hsub]
    exact Matrix.det_submatrix_equiv_self (singleUeIdxEquiv K U_d) _
  have hunit_bs :
      IsUnit (bsUeChannelMatrix (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M) *
        (bsUeChannelMatrix (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M))ᴴ).det :=
    isUnit_iff_ne_zero.mpr (hdet_eq ▸ hdetM)
  have hinv_sub :
      (singleUeChannelMatrix (H M) φ h_b (h_d M) *
          (singleUeChannelMatrix (H M) φ h_b (h_d M))ᴴ)⁻¹ (Sum.inl k) (Sum.inl k) =
        (bsUeChannelMatrix (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M) *
          (bsUeChannelMatrix (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M))ᴴ)⁻¹
          (Sum.inl ⟨k, (0 : Fin 1)⟩) (Sum.inl ⟨k, (0 : Fin 1)⟩) := by
    rw [hsub, inv_submatrix_equiv (singleUeIdxEquiv K U_d) _ hunit_bs]
    rfl
  rw [hinv_sub]
  exact (bsUeZf_normalized_blockedSINR_eq (H M) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M) σ_sq hσ k
    (0 : Fin 1) hunit_bs).2.symm

private lemma asympQuadForm_update_decomp {N : ℕ} {R_k : Matrix (Fin N) (Fin N) ℂ}
    (hR : R_k.IsHermitian) (φ : Fin N → ℝ) (h_k : Fin N → ℂ) (i : Fin N) (θ : ℝ) :
    let s := star (h_k i) *
      ∑ b ∈ Finset.univ.erase i, R_k i b * star (risPhaseFactor (φ b)) * h_k b
    let rest := ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
      star (h_k a) * risPhaseFactor (φ a) * R_k a b * star (risPhaseFactor (φ b)) * h_k b
    asympQuadForm R_k (Function.update φ i θ) h_k =
      ‖h_k i‖ ^ 2 * (R_k i i).re + 2 * (risPhaseFactor θ * s).re + rest.re := by
  intro s rest
  let φ' := Function.update φ i θ
  let T : Fin N → Fin N → ℂ := fun a b ↦
    star (h_k a) * risPhaseFactor (φ' a) * R_k a b * star (risPhaseFactor (φ' b)) * h_k b
  have hexp :
      vecPairing h_k ((risDiagMatrix φ' * R_k * (risDiagMatrix φ')ᴴ).mulVec h_k) =
        ∑ a : Fin N, ∑ b : Fin N, T a b := by
    rw [risDiagMatrix_conjTranspose, risDiagMatrix_def]
    simp only [vecPairing_def, Matrix.mulVec, dotProduct, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Finset.mul_sum, T]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hsplit :
      (∑ a : Fin N, ∑ b : Fin N, T a b) =
        T i i + (∑ b ∈ Finset.univ.erase i, T i b) +
          (∑ a ∈ Finset.univ.erase i, T a i) +
          (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, T a b) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hinner :
        (∑ a ∈ Finset.univ.erase i, ∑ b : Fin N, T a b) =
          (∑ a ∈ Finset.univ.erase i, T a i) +
            (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, T a b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hinner]
    ring
  have hTii : (T i i).re = ‖h_k i‖ ^ 2 * (R_k i i).re := by
    have h1 : T i i = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) * R_k i i := by
      have hc : h_k i * star (h_k i) = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp only [T]
      calc
        star (h_k i) * risPhaseFactor (φ' i) * R_k i i * star (risPhaseFactor (φ' i)) * h_k i
            = (h_k i * star (h_k i)) * (risPhaseFactor (φ' i) * star (risPhaseFactor (φ' i))) *
                R_k i i := by ring
        _ = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) * 1 * R_k i i := by rw [hc, risPhaseFactor_mul_star]
        _ = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) * R_k i i := by ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hrow : ∑ b ∈ Finset.univ.erase i, T i b = risPhaseFactor θ * s := by
    dsimp only [T, s]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbi : b ≠ i := Finset.ne_of_mem_erase hb
    simp only [φ', Function.update_self, Function.update_of_ne hbi]
    ring
  have hcol : ∑ a ∈ Finset.univ.erase i, T a i = star (risPhaseFactor θ * s) := by
    rw [← hrow, ← starRingEnd_apply, map_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    have hRa : R_k a i = star (R_k i a) := by
      have := congrFun (congrFun hR.eq a) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    dsimp only [T]
    simp only [starRingEnd_apply, star_mul, star_star, hRa]
    ring
  have hrest : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, T a b = rest := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    have hbi : b ≠ i := Finset.ne_of_mem_erase hb
    dsimp only [T]
    simp only [φ', Function.update_of_ne hai, Function.update_of_ne hbi]
  rw [asympQuadForm_def, hexp, hsplit, hrow, hcol, hrest]
  simp only [Complex.add_re, hTii, Complex.star_def, Complex.conj_re]
  ring

/-- Proposition 1 (necessity of the asymptotic phase system): if $\mathbf{R}_k$ is positive
semidefinite and $\sigma^2 > 0$, then every phase vector $\phi_k$ that maximizes the asymptotic
normalized SINR satisfies the fixed-point phase condition
$e^{j\phi_{k,i}} = e^{-j\arg(h_{k,1,i}^* \sum_\ell R_{k,i,\ell} e^{-j\phi_{k,\ell}} h_{k,1,\ell})}$
at every element $i$ where the right-hand complex sum is nonzero. -/
theorem proposition1_maximizer_satisfies_phase_eq {N : ℕ} {R_k : Matrix (Fin N) (Fin N) ℂ}
    (hR : R_k.PosSemidef) {h_k : Fin N → ℂ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {φ_opt : Fin N → ℝ}
    (hmax : ∀ φ : Fin N → ℝ,
      asympNormalizedSINR R_k φ h_k σ_sq ≤ asympNormalizedSINR R_k φ_opt h_k σ_sq)
    (i : Fin N) (hc : asympPhaseRHS R_k φ_opt h_k i ≠ 0) :
    risPhaseFactor (φ_opt i) = risPhaseFactor (-Complex.arg (asympPhaseRHS R_k φ_opt h_k i)) := by
  let s : ℂ := star (h_k i) *
    ∑ b ∈ Finset.univ.erase i, R_k i b * star (risPhaseFactor (φ_opt b)) * h_k b
  have hle_quad : ∀ θ : ℝ,
      asympQuadForm R_k (Function.update φ_opt i θ) h_k ≤ asympQuadForm R_k φ_opt h_k := by
    intro θ
    have h1 := hmax (Function.update φ_opt i θ)
    rw [asympNormalizedSINR_def, asympNormalizedSINR_def, div_le_div_iff_of_pos_right hσ] at h1
    exact h1
  have hre_ge : ‖s‖ ≤ (risPhaseFactor (φ_opt i) * s).re := by
    have h1 := hle_quad (-Complex.arg s)
    have hupd : Function.update φ_opt i (φ_opt i) = φ_opt := Function.update_eq_self i φ_opt
    have hL := asympQuadForm_update_decomp hR.isHermitian φ_opt h_k i (-Complex.arg s)
    have hR' := asympQuadForm_update_decomp hR.isHermitian φ_opt h_k i (φ_opt i)
    rw [hupd] at hR'
    rw [hL, hR'] at h1
    have harg : (risPhaseFactor (-Complex.arg s) * s).re = ‖s‖ := by
      rw [risPhaseFactor_neg_arg_mul, Complex.ofReal_re]
    rw [harg] at h1
    linarith
  have hre_le : (risPhaseFactor (φ_opt i) * s).re ≤ ‖s‖ := by
    calc
      (risPhaseFactor (φ_opt i) * s).re ≤ ‖risPhaseFactor (φ_opt i) * s‖ := Complex.re_le_norm _
      _ = ‖s‖ := by rw [norm_mul, norm_risPhaseFactor, one_mul]
  have hre_eq : (risPhaseFactor (φ_opt i) * s).re = ‖s‖ := le_antisymm hre_le hre_ge
  have him_eq : (risPhaseFactor (φ_opt i) * s).im = 0 := by
    have hnormsq : ‖risPhaseFactor (φ_opt i) * s‖ ^ 2 = ‖s‖ ^ 2 := by
      rw [norm_mul, norm_risPhaseFactor, one_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_eq] at hnormsq
    have hsq : (risPhaseFactor (φ_opt i) * s).im * (risPhaseFactor (φ_opt i) * s).im = 0 := by
      nlinarith
    exact mul_self_eq_zero.mp hsq
  have hprod_s : risPhaseFactor (φ_opt i) * s = (‖s‖ : ℂ) :=
    Complex.ext (by simp [hre_eq]) (by simp [him_eq])
  have hc_split :
      asympPhaseRHS R_k φ_opt h_k i =
        star (h_k i) * (R_k i i * star (risPhaseFactor (φ_opt i)) * h_k i) + s := by
    rw [asympPhaseRHS_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add]
  have hdiag_real : R_k i i = ((R_k i i).re : ℂ) := by
    have hstar : star (R_k i i) = R_k i i := by
      have := congrFun (congrFun hR.isHermitian.eq i) i
      simpa [Matrix.conjTranspose_apply] using this
    have him : (R_k i i).im = 0 := by
      have h1 := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at h1
      linarith
    exact Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
  have hdiag_nonneg : 0 ≤ (R_k i i).re := by
    have hd := hR.diag_nonneg (i := i)
    exact (Complex.le_def.mp hd).1
  have hprod_c :
      risPhaseFactor (φ_opt i) * asympPhaseRHS R_k φ_opt h_k i =
        ((‖h_k i‖ ^ 2 * (R_k i i).re + ‖s‖ : ℝ) : ℂ) := by
    rw [hc_split, mul_add, hprod_s]
    have hc_h : h_k i * star (h_k i) = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hterm :
        risPhaseFactor (φ_opt i) *
            (star (h_k i) * (R_k i i * star (risPhaseFactor (φ_opt i)) * h_k i)) =
          ((‖h_k i‖ ^ 2 * (R_k i i).re : ℝ) : ℂ) := by
      calc
        risPhaseFactor (φ_opt i) *
            (star (h_k i) * (R_k i i * star (risPhaseFactor (φ_opt i)) * h_k i))
            = (h_k i * star (h_k i)) *
                (risPhaseFactor (φ_opt i) * star (risPhaseFactor (φ_opt i))) * R_k i i := by ring
        _ = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) * 1 * ((R_k i i).re : ℂ) := by
          rw [hc_h, risPhaseFactor_mul_star, ← hdiag_real]
        _ = ((‖h_k i‖ ^ 2 * (R_k i i).re : ℝ) : ℂ) := by push_cast; ring
    rw [hterm]
    push_cast
    ring
  have hr_nonneg : 0 ≤ ‖h_k i‖ ^ 2 * (R_k i i).re + ‖s‖ :=
    add_nonneg (mul_nonneg (sq_nonneg _) hdiag_nonneg) (norm_nonneg _)
  have hr_eq_norm : ‖h_k i‖ ^ 2 * (R_k i i).re + ‖s‖ = ‖asympPhaseRHS R_k φ_opt h_k i‖ := by
    have hnorm := congrArg norm hprod_c
    rw [norm_mul, norm_risPhaseFactor, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr_nonneg] at hnorm
    exact hnorm.symm
  rw [hr_eq_norm] at hprod_c
  have harg_c := risPhaseFactor_neg_arg_mul (asympPhaseRHS R_k φ_opt h_k i)
  exact mul_right_cancel₀ hc (hprod_c.trans harg_c.symm)

private lemma continuous_risPhaseFactor : Continuous risPhaseFactor :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).congr
    fun θ ↦ (risPhaseFactor_def θ).symm

private lemma continuous_risDiagMatrix {N : ℕ} :
    Continuous (risDiagMatrix (N := N)) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp_rw [risDiagMatrix_apply_same]
    exact continuous_risPhaseFactor.comp (continuous_apply i)
  · simp only [risDiagMatrix_apply_ne _ hij]
    exact continuous_const

private lemma continuous_asympNormalizedSINR {N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ)
    (h_k : Fin N → ℂ) (σ_sq : ℝ) :
    Continuous fun φ_k : Fin N → ℝ ↦ asympNormalizedSINR R_k φ_k h_k σ_sq := by
  have hquad : Continuous fun φ_k : Fin N → ℝ ↦ asympQuadForm R_k φ_k h_k := by
    simp_rw [asympQuadForm_def]
    refine Complex.continuous_re.comp ((continuous_vecPairing_right h_k).comp ?_)
    have hmat : Continuous fun φ_k : Fin N → ℝ ↦
        risDiagMatrix φ_k * R_k * (risDiagMatrix φ_k)ᴴ :=
      (continuous_risDiagMatrix.matrix_mul continuous_const).matrix_mul
        (continuous_risDiagMatrix.matrix_conjTranspose)
    exact (continuous_mulVec_matrix h_k).comp hmat
  exact hquad.div_const σ_sq

/-- Existence of a global maximizer of `asympNormalizedSINR` via compactness of `[-π, π]^N`,
satisfying Proposition 1's fixed-point phase system at every index with nonzero RHS. -/
theorem proposition1_exists_maximizer_and_phase_eq {N : ℕ} {R_k : Matrix (Fin N) (Fin N) ℂ}
    (hR : R_k.PosSemidef) (h_k : Fin N → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ∃ φ_opt : Fin N → ℝ,
      (∀ φ : Fin N → ℝ,
        asympNormalizedSINR R_k φ h_k σ_sq ≤ asympNormalizedSINR R_k φ_opt h_k σ_sq) ∧
      (∀ i : Fin N, asympPhaseRHS R_k φ_opt h_k i ≠ 0 →
        risPhaseFactor (φ_opt i) =
          risPhaseFactor (-Complex.arg (asympPhaseRHS R_k φ_opt h_k i))) := by
  let S : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi
  have hS_compact : IsCompact S :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ ↦ 0, fun _ _ ↦ ?_⟩
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨φ_opt, _, hφ_max⟩ :=
    hS_compact.exists_isMaxOn hS_ne (continuous_asympNormalizedSINR R_k h_k σ_sq).continuousOn
  have hglob : ∀ φ : Fin N → ℝ,
      asympNormalizedSINR R_k φ h_k σ_sq ≤ asympNormalizedSINR R_k φ_opt h_k σ_sq := by
    intro φ
    have hex_red : ∀ θ : ℝ, ∃ θ' ∈ Set.Icc (-Real.pi) Real.pi,
        risPhaseFactor θ' = risPhaseFactor θ := by
      intro θ
      refine ⟨Complex.arg (risPhaseFactor θ), ?_, ?_⟩
      · exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      · have h1 := Complex.norm_mul_exp_arg_mul_I (risPhaseFactor θ)
        rw [norm_risPhaseFactor, Complex.ofReal_one, one_mul, mul_comm (Complex.arg _ : ℂ)] at h1
        simpa [risPhaseFactor_def] using h1
    choose ψ hψ_mem hψ_eq using fun i ↦ hex_red (φ i)
    have hdiag : risDiagMatrix ψ = risDiagMatrix φ := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [risDiagMatrix_apply_same, hψ_eq]
      · simp [risDiagMatrix_apply_ne, hij]
    have hsame : asympNormalizedSINR R_k φ h_k σ_sq = asympNormalizedSINR R_k ψ h_k σ_sq := by
      simp [asympNormalizedSINR_def, asympQuadForm_def, hdiag]
    rw [hsame]
    exact hφ_max (fun i _ ↦ hψ_mem i)
  refine ⟨φ_opt, hglob, fun i hi ↦ ?_⟩
  exact proposition1_maximizer_satisfies_phase_eq hR hσ hglob i hi

/-- End-to-end Proposition 1 on a probability space: almost surely, the normalized Gram matrices
harden, the finite-antenna unit-power normalized BS-UE-ZF blocked-UE SINR converges to
`asympNormalizedSINR`, and optimal phase vectors satisfy Eq. (9) (`eq_prep`). -/
theorem proposition1_end_to_end_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K U_d N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (h_b : Fin K → Fin N → ℂ)
    (d : Fin U_d → ℝ) (σ_sq : ℝ)
    (H : ∀ M : ℕ, Ω → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (h_d : ∀ M : ℕ, Ω → Fin U_d → Fin M → ℂ)
    (hR : ∀ m, (R m).PosDef) (hh_b : ∀ m, h_b m ≠ 0) (hd : ∀ u, 0 < d u) (hσ : 0 < σ_sq)
    (hHH_ae : ∀ k m : Fin K, ∀ᵐ ω ∂μ,
      Tendsto (fun M ↦ (H M ω k)ᴴ * H M ω m) atTop (𝓝 (if k = m then R k else 0)))
    (hHh_ae : ∀ k : Fin K, ∀ u : Fin U_d, ∀ᵐ ω ∂μ,
      Tendsto (fun M ↦ (H M ω k)ᴴ.mulVec (h_d M ω u)) atTop (𝓝 0))
    (hhh_ae : ∀ u v : Fin U_d, ∀ᵐ ω ∂μ,
      Tendsto (fun M ↦ vecPairing (h_d M ω u) (h_d M ω v)) atTop
        (𝓝 (if u = v then (d u : ℂ) else 0))) :
    (∀ᵐ ω ∂μ, ∀ (φ : Fin K → Fin N → ℝ) (k : Fin K),
      Tendsto
        (fun M ↦
          blockedSINR (H M ω k) (φ k) (h_b k)
            (bsUeZfNormalizedBlockedBeamformer (H M ω) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M ω))
            (bsUeZfNormalizedDirectBeamformer (H M ω) φ (fun m (_ : Fin 1) ↦ h_b m) (h_d M ω))
            σ_sq k (0 : Fin 1))
        atTop (𝓝 (asympNormalizedSINR (R k) (φ k) (h_b k) σ_sq))) ∧
    (∀ k : Fin K, ∃ φ_opt : Fin N → ℝ,
      (∀ φ : Fin N → ℝ,
        asympNormalizedSINR (R k) φ (h_b k) σ_sq ≤
          asympNormalizedSINR (R k) φ_opt (h_b k) σ_sq) ∧
      (∀ i : Fin N, asympPhaseRHS (R k) φ_opt (h_b k) i ≠ 0 →
        risPhaseFactor (φ_opt i) =
          risPhaseFactor (-Complex.arg (asympPhaseRHS (R k) φ_opt (h_b k) i)))) := by
  constructor
  · have h1 : ∀ᵐ ω ∂μ, ∀ k m : Fin K,
        Tendsto (fun M ↦ (H M ω k)ᴴ * H M ω m) atTop (𝓝 (if k = m then R k else 0)) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ hHH_ae k m
    have h2 : ∀ᵐ ω ∂μ, ∀ k : Fin K, ∀ u : Fin U_d,
        Tendsto (fun M ↦ (H M ω k)ᴴ.mulVec (h_d M ω u)) atTop (𝓝 0) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun u ↦ hHh_ae k u
    have h3 : ∀ᵐ ω ∂μ, ∀ u v : Fin U_d,
        Tendsto (fun M ↦ vecPairing (h_d M ω u) (h_d M ω v)) atTop
          (𝓝 (if u = v then (d u : ℂ) else 0)) :=
      ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ hhh_ae u v
    filter_upwards [h1, h2, h3] with ω hHHω hHhω hhhω φ k
    exact tendsto_singleUe_normalized_blockedSINR R φ h_b d σ_sq
      (fun M ↦ H M ω) (fun M ↦ h_d M ω) hR hh_b hd hσ hHHω hHhω hhhω k
  · intro k
    exact proposition1_exists_maximizer_and_phase_eq (hR k).posSemidef (h_b k) hσ

/-! ### Part 4: Corollary 1 — Independent BS-to-RIS Channels ($\mathbf{R}_k = \mathbf{I}_N$) -/

/-- When $\mathbf{R}_k = \mathbf{I}_N$, the complex sum inside Proposition 1 collapses to
$|h_{k,1,i}|^2 e^{-j\phi_{k,i}}$. -/
theorem corollary1_asympPhaseRHS_one {N : ℕ} (φ_k : Fin N → ℝ) (h_k : Fin N → ℂ) (i : Fin N) :
    asympPhaseRHS (1 : Matrix (Fin N) (Fin N) ℂ) φ_k h_k i =
      ((‖h_k i‖ ^ 2 : ℝ) : ℂ) * star (risPhaseFactor (φ_k i)) := by
  rw [asympPhaseRHS_def]
  have hsum :
      (∑ ℓ : Fin N, (1 : Matrix (Fin N) (Fin N) ℂ) i ℓ *
          star (risPhaseFactor (φ_k ℓ)) * h_k ℓ) =
        star (risPhaseFactor (φ_k i)) * h_k i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro ℓ _ hℓi
      simp [Matrix.one_apply_ne (Ne.symm hℓi)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  have hc : h_k i * star (h_k i) = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    star (h_k i) * (star (risPhaseFactor (φ_k i)) * h_k i)
        = (h_k i * star (h_k i)) * star (risPhaseFactor (φ_k i)) := by ring
    _ = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) * star (risPhaseFactor (φ_k i)) := by rw [hc]

/-- Corollary 1 (principal-branch identity): when $\mathbf{R}_k = \mathbf{I}_N$, $h_{k,1,i} \ne 0$,
and $\phi_{k,i} \in [-\pi, \pi)$, the phase equation of Proposition 1 reduces to the trivial
identity $\phi_{k,i} = \phi_{k,i}$. -/
theorem corollary1_trivial_phase_eq_of_mem_Ico {N : ℕ} (φ_k : Fin N → ℝ) (h_k : Fin N → ℂ)
    (i : Fin N) (hh : h_k i ≠ 0) (hφ : φ_k i ∈ Set.Ico (-Real.pi) Real.pi) :
    -Complex.arg (asympPhaseRHS (1 : Matrix (Fin N) (Fin N) ℂ) φ_k h_k i) = φ_k i := by
  rw [corollary1_asympPhaseRHS_one]
  have hpos : 0 < ‖h_k i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  rw [Complex.arg_real_mul _ hpos, star_risPhaseFactor]
  have hexp :
      Complex.exp (-Complex.I * (φ_k i : ℂ)) =
        Complex.cos ((-φ_k i : ℝ) : ℂ) + Complex.sin ((-φ_k i : ℝ) : ℂ) * Complex.I := by
    have h1 : -Complex.I * (φ_k i : ℂ) = ((-φ_k i : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
  rw [hexp, Complex.arg_cos_add_sin_mul_I]
  · ring
  · exact ⟨by linarith [hφ.2], by linarith [hφ.1]⟩

/-- Corollary 1 (unrestricted phase-factor identity): when $\mathbf{R}_k = \mathbf{I}_N$ and
$h_{k,1,i} \ne 0$, every phase shift $\phi_{k,i} \in \mathbb{R}$ satisfies Proposition 1 on the
unit circle. -/
theorem corollary1_trivial_phase_eq {N : ℕ} (φ_k : Fin N → ℝ) (h_k : Fin N → ℂ)
    (i : Fin N) (hh : h_k i ≠ 0) :
    risPhaseFactor (-Complex.arg (asympPhaseRHS (1 : Matrix (Fin N) (Fin N) ℂ) φ_k h_k i)) =
      risPhaseFactor (φ_k i) := by
  set z := asympPhaseRHS (1 : Matrix (Fin N) (Fin N) ℂ) φ_k h_k i
  have hz : z = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) * star (risPhaseFactor (φ_k i)) :=
    corollary1_asympPhaseRHS_one φ_k h_k i
  have hne : z ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hh))))
      (star_ne_zero.mpr (risPhaseFactor_ne_zero _))
  have h1 : risPhaseFactor (-Complex.arg z) * z = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) := by
    rw [risPhaseFactor_neg_arg_mul, hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), norm_star, norm_risPhaseFactor, mul_one]
  have h2 : risPhaseFactor (φ_k i) * z = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hz]
    calc
      risPhaseFactor (φ_k i) * (((‖h_k i‖ ^ 2 : ℝ) : ℂ) * star (risPhaseFactor (φ_k i)))
          = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) *
              (risPhaseFactor (φ_k i) * star (risPhaseFactor (φ_k i))) := by ring
      _ = ((‖h_k i‖ ^ 2 : ℝ) : ℂ) := by rw [risPhaseFactor_mul_star, mul_one]
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Corollary 1 (phase-invariance of the asymptotic SINR): when $\mathbf{R}_k = \mathbf{I}_N$, the
asymptotic normalized SINR equals $(\sum_i |h_{k,1,i}|^2) / \sigma_{k,1}^2$ for every phase vector
$\phi_k$, so arbitrary (in particular random) phase shifts maximize the asymptotic SINR. -/
theorem corollary1_arbitrary_phase_maximizes_sinr {N : ℕ} (φ_k : Fin N → ℝ) (h_k : Fin N → ℂ)
    (σ_sq : ℝ) :
    asympNormalizedSINR (1 : Matrix (Fin N) (Fin N) ℂ) φ_k h_k σ_sq =
        (∑ i : Fin N, ‖h_k i‖ ^ 2) / σ_sq ∧
      ∀ φ' : Fin N → ℝ,
        asympNormalizedSINR (1 : Matrix (Fin N) (Fin N) ℂ) φ' h_k σ_sq ≤
          asympNormalizedSINR (1 : Matrix (Fin N) (Fin N) ℂ) φ_k h_k σ_sq := by
  have hval : ∀ ψ : Fin N → ℝ,
      asympNormalizedSINR (1 : Matrix (Fin N) (Fin N) ℂ) ψ h_k σ_sq =
        (∑ i : Fin N, ‖h_k i‖ ^ 2) / σ_sq := by
    intro ψ
    rw [asympNormalizedSINR_def, asympQuadForm_def, Matrix.mul_one, risDiagMatrix_mul_conjTranspose,
      Matrix.one_mulVec, vecPairing_self_eq_sum_norm_sq, Complex.ofReal_re]
  exact ⟨hval φ_k, fun φ' ↦ by rw [hval φ', hval φ_k]⟩

/-! ### Part 5: Concrete Non-Vacuity Witness -/

private noncomputable def witnessCholFactor : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => ((Real.sqrt 2 : ℝ) : ℂ)
    | 0, 1 => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)
    | 1, 0 => 0
    | _, _ => ((Real.sqrt (15 / 8) : ℝ) : ℂ)

private noncomputable def witnessCorrMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (2 : ℂ) else ((1 / 2 : ℝ) : ℂ)

private lemma witnessCholFactor_conjTranspose_mul :
    witnessCholFactorᴴ * witnessCholFactor = witnessCorrMatrix := by
  ext i j
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq15 : Real.sqrt (15 / 8) ^ 2 = 15 / 8 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      witnessCholFactor, witnessCorrMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Complex.star_def, Complex.conj_ofReal, map_zero, mul_zero, add_zero]
    norm_cast
    rw [← sq, hsq2]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      witnessCholFactor, witnessCorrMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Fin.mk.injEq, zero_ne_one, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, map_zero,
      zero_mul, add_zero]
    norm_cast
    field_simp [hne2]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      witnessCholFactor, witnessCorrMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Fin.mk.injEq, one_ne_zero, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
      mul_zero, add_zero]
    norm_cast
    field_simp [hne2]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      witnessCholFactor, witnessCorrMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    norm_cast
    have h1 : (1 / (2 * Real.sqrt 2)) * (1 / (2 * Real.sqrt 2)) = 1 / 8 := by
      field_simp [hne2]
      linarith [hsq2]
    have h2 : Real.sqrt (15 / 8) * Real.sqrt (15 / 8) = 15 / 8 := by
      rw [← sq, hsq15]
    linarith

private lemma witnessCorrMatrix_posDef : witnessCorrMatrix.PosDef := by
  rw [← witnessCholFactor_conjTranspose_mul]
  refine Matrix.PosDef.conjTranspose_mul_self witnessCholFactor ?_
  have hdet : witnessCholFactor.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [witnessCholFactor, Matrix.of_apply, Fin.val_zero, Fin.val_one, mul_zero, sub_zero]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  intro x y hxy
  calc
    x = (witnessCholFactor⁻¹ * witnessCholFactor).mulVec x := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    _ = witnessCholFactor⁻¹.mulVec (witnessCholFactor.mulVec x) := by rw [Matrix.mulVec_mulVec]
    _ = witnessCholFactor⁻¹.mulVec (witnessCholFactor.mulVec y) := by rw [hxy]
    _ = (witnessCholFactor⁻¹ * witnessCholFactor).mulVec y := by rw [← Matrix.mulVec_mulVec]
    _ = y := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

private noncomputable def witnessH (M : ℕ) (k : Fin 2) : Matrix (Fin M) (Fin 2) ℂ :=
  if _ : 5 ≤ M then
    Matrix.of fun m c ↦
      if k.1 = 0 then
        if hm : m.1 < 2 then witnessCholFactor ⟨m.1, hm⟩ c else 0
      else
        if hm : 2 ≤ m.1 ∧ m.1 < 4 then witnessCholFactor ⟨m.1 - 2, by omega⟩ c else 0
  else 0

private noncomputable def witnessHd (M : ℕ) (_ : Fin 1) : Fin M → ℂ :=
  if _ : 5 ≤ M then fun m ↦ if m.1 = 4 then 1 else 0 else 0

private lemma witnessH_apply_zero_of_ge {M : ℕ} (hM : 5 ≤ M) {m : Fin M} (hm : ¬ m.1 < 2)
    (c : Fin 2) : witnessH M 0 m c = 0 := by
  simp only [witnessH, dite_eq_left_iff.mpr (fun h ↦ absurd hM h), Matrix.of_apply, Fin.val_zero,
    ↓reduceIte, dite_eq_right_iff.mpr (fun h ↦ absurd h hm)]

private lemma witnessH_apply_one_of_not {M : ℕ} (hM : 5 ≤ M) {m : Fin M}
    (hm : ¬ (2 ≤ m.1 ∧ m.1 < 4)) (c : Fin 2) : witnessH M 1 m c = 0 := by
  simp only [witnessH, dite_eq_left_iff.mpr (fun h ↦ absurd hM h), Matrix.of_apply, Fin.val_one,
    one_ne_zero, ↓reduceIte, dite_eq_right_iff.mpr (fun h ↦ absurd h hm)]

private lemma witnessH_gram_eq {M : ℕ} (hM : 5 ≤ M) (k m : Fin 2) :
    (witnessH M k)ᴴ * witnessH M m = if k = m then witnessCorrMatrix else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  have hlt0 : 0 < M := by omega
  have hlt1 : 1 < M := by omega
  have hlt2 : 2 < M := by omega
  have hlt3 : 3 < M := by omega
  fin_cases k <;> fin_cases m
  · change ∑ a : Fin M, (witnessH M 0)ᴴ i a * witnessH M 0 a j =
      (if (0 : Fin 2) = 0 then witnessCorrMatrix else 0) i j
    simp only [↓reduceIte, ← witnessCholFactor_conjTranspose_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    have hsupp :
        (∑ a : Fin M, (witnessH M 0)ᴴ i a * witnessH M 0 a j) =
          (witnessH M 0)ᴴ i ⟨0, hlt0⟩ * witnessH M 0 ⟨0, hlt0⟩ j +
            (witnessH M 0)ᴴ i ⟨1, hlt1⟩ * witnessH M 0 ⟨1, hlt1⟩ j := by
      have hsub :
          ({⟨0, hlt0⟩, ⟨1, hlt1⟩} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have hge : ¬ a.1 < 2 := by
          intro hlt
          have : a.1 = 0 ∨ a.1 = 1 := by omega
          rcases this with h0 | h1
          · exact ha.1 (Fin.ext h0)
          · exact ha.2 (Fin.ext h1)
        rw [Matrix.conjTranspose_apply, witnessH_apply_zero_of_ge hM hge, star_zero, zero_mul]
    rw [hsupp]
    simp [witnessH, hM, Matrix.conjTranspose_apply]
  · change ∑ a : Fin M, (witnessH M 0)ᴴ i a * witnessH M 1 a j =
      (if (0 : Fin 2) = 1 then witnessCorrMatrix else 0) i j
    simp only [Fin.reduceEq, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a.1 < 2
    · have hnot : ¬ (2 ≤ a.1 ∧ a.1 < 4) := by omega
      rw [witnessH_apply_one_of_not hM hnot, mul_zero]
    · rw [Matrix.conjTranspose_apply, witnessH_apply_zero_of_ge hM ha, star_zero, zero_mul]
  · change ∑ a : Fin M, (witnessH M 1)ᴴ i a * witnessH M 0 a j =
      (if (1 : Fin 2) = 0 then witnessCorrMatrix else 0) i j
    simp only [Fin.reduceEq, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a.1 < 2
    · have hnot : ¬ (2 ≤ a.1 ∧ a.1 < 4) := by omega
      rw [Matrix.conjTranspose_apply, witnessH_apply_one_of_not hM hnot, star_zero, zero_mul]
    · rw [witnessH_apply_zero_of_ge hM ha, mul_zero]
  · change ∑ a : Fin M, (witnessH M 1)ᴴ i a * witnessH M 1 a j =
      (if (1 : Fin 2) = 1 then witnessCorrMatrix else 0) i j
    simp only [↓reduceIte, ← witnessCholFactor_conjTranspose_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    have hsupp :
        (∑ a : Fin M, (witnessH M 1)ᴴ i a * witnessH M 1 a j) =
          (witnessH M 1)ᴴ i ⟨2, hlt2⟩ * witnessH M 1 ⟨2, hlt2⟩ j +
            (witnessH M 1)ᴴ i ⟨3, hlt3⟩ * witnessH M 1 ⟨3, hlt3⟩ j := by
      have hsub :
          ({⟨2, hlt2⟩, ⟨3, hlt3⟩} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have hnot : ¬ (2 ≤ a.1 ∧ a.1 < 4) := by
          intro hrange
          have : a.1 = 2 ∨ a.1 = 3 := by omega
          rcases this with h2 | h3
          · exact ha.1 (Fin.ext h2)
          · exact ha.2 (Fin.ext h3)
        rw [Matrix.conjTranspose_apply, witnessH_apply_one_of_not hM hnot, star_zero, zero_mul]
    rw [hsupp]
    simp [witnessH, hM, Matrix.conjTranspose_apply]

/-- Concrete non-vacuity witness for $K = 2$, $N = 2$, $U_d = 1$: there exist a non-diagonal
positive-definite correlation matrix $\mathbf{R}$, nonzero RIS-to-UE channels, positive direct-UE
norms, and a channel sequence jointly satisfying all hypotheses of Proposition 1 and Corollary 1.
-/
theorem bsUeZf_nonvacuity_witness :
    ∃ (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → Fin 2 → ℝ)
      (h_b : Fin 2 → Fin 2 → ℂ) (d : Fin 1 → ℝ)
      (H : ∀ M : ℕ, Fin 2 → Matrix (Fin M) (Fin 2) ℂ)
      (h_d : ∀ M : ℕ, Fin 1 → Fin M → ℂ),
      (R 0 0 1 ≠ 0) ∧
      (∀ m, (R m).PosDef) ∧
      (∀ m, h_b m ≠ 0) ∧
      (∀ m, 0 < asympQuadForm (R m) (φ m) (h_b m)) ∧
      (∀ u, 0 < d u) ∧
      (∀ k m : Fin 2,
        Tendsto (fun M ↦ (H M k)ᴴ * H M m) atTop (𝓝 (if k = m then R k else 0))) ∧
      (∀ k : Fin 2, ∀ u : Fin 1,
        Tendsto (fun M ↦ (H M k)ᴴ.mulVec (h_d M u)) atTop (𝓝 0)) ∧
      (∀ u v : Fin 1,
        Tendsto (fun M ↦ vecPairing (h_d M u) (h_d M v)) atTop
          (𝓝 (if u = v then (d u : ℂ) else 0))) := by
  have hh_ne : ∀ _ : Fin 2, (fun _ : Fin 2 ↦ (1 : ℂ)) ≠ 0 := by
    intro _ h0
    have := congrFun h0 0
    simp at this
  refine ⟨fun _ ↦ witnessCorrMatrix, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 1, witnessH, witnessHd,
    ?_, fun _ ↦ witnessCorrMatrix_posDef, hh_ne,
    fun m ↦ asympQuadForm_pos witnessCorrMatrix_posDef _ (hh_ne m),
    fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · simp [witnessCorrMatrix]
  · intro k m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with M hM
    exact (witnessH_gram_eq hM k m).symm
  · intro k u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with M hM
    ext i
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
    by_cases ha : a.1 = 4
    · fin_cases k
      · change (witnessH M 0)ᴴ i a * witnessHd M u a = 0
        have hnot : ¬ a.1 < 2 := by omega
        rw [Matrix.conjTranspose_apply, witnessH_apply_zero_of_ge hM hnot, star_zero, zero_mul]
      · change (witnessH M 1)ᴴ i a * witnessHd M u a = 0
        have hnot : ¬ (2 ≤ a.1 ∧ a.1 < 4) := by omega
        rw [Matrix.conjTranspose_apply, witnessH_apply_one_of_not hM hnot, star_zero, zero_mul]
    · simp [witnessHd, hM, ha]
  · intro u v
    fin_cases u; fin_cases v
    simp only [↓reduceIte, Complex.ofReal_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with M hM
    have hlt4 : 4 < M := by omega
    rw [vecPairing_def, Finset.sum_eq_single ⟨4, hlt4⟩]
    · simp [witnessHd, hM]
    · intro a _ ha
      have hne : a.1 ≠ 4 := fun h ↦ ha (Fin.ext h)
      simp [witnessHd, hM, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

end Papers.arxiv_2303_04272
