module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najam Us Saqib, Shumei Hou, Sung Ho Chae,
   Sang-Woon Jeon, "Reconfigurable Intelligent Surface Aided Hybrid Beamforming: Optimal
   Placement and Beamforming Design", arXiv:2303.11763 (v1), https://arxiv.org/abs/2303.11763v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2303_11763.Defs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Section II: Problem Formulation — Network Model, Channel Model, and Sum Rate

This module formalizes Section II of `arXiv:2303.11763v1` (lines 142–268) under standard Lean
axioms:
- **Section II-A (Network Model)**: 2D-to-1D sub-array and antenna element indexing (Remark 1),
  including the erratum counterexample and repair for the paper's 1-based indexing formula,
  constant-modulus sub-array analog beamforming vectors $\mathbf{f}_{A,l}$, block-diagonal analog
  beamforming matrix $\mathbf{F}_A$ (eq. 1) and its column-orthonormality, digital beamforming
  matrix $\mathbf{F}_D$, transmit signal $\mathbf{x} = \mathbf{F}_A\mathbf{F}_D\mathbf{s}$ (eq. 2),
  general Loewner-order covariance average transmit power constraint $E[\|\mathbf{x}\|^2] \le P$
  from $E[\mathbf{s}\mathbf{s}^\dagger] \preceq \frac{P}{K}\mathbf{I}_K$ and
  $\|\mathbf{F}_D\|_F^2 \le K$, RIS diagonal phase reflection matrix $\mathbf{\Sigma}_j$ (eq. 3)
  and its unitarity, and the received signal $y_k$ at user $k$ (eq. 4).
- **Section II-B (Indoor mmWave/THz Channel Model)**: Fig. 3 spherical LoS elevation and azimuth
  angles from 3D endpoint positions, uniform linear array (ULA) response vectors
  $\mathbf{a}_{\mathrm{ULA}}^{(\alpha)}(\theta,\phi)$ (eq. 9), planar array response vectors
  $\mathbf{a}^{(\alpha,\beta)}(\theta,\phi)$ (eq. 8), LoS path-loss coefficients, and
  Saleh--Valenzuela channel models for BS--user direct channels $\mathbf{h}_{k,0}$ (eq. 5),
  RIS--user channels $\mathbf{h}_{k,j}$ (eq. 6), and BS--RIS channels $\mathbf{G}_j$ (eq. 7).
- **Section II-C (Sum Rate Maximization)**: Effective channel vector $\mathbf{w}_k$ (eq. 10),
  equivalent received signal $y_k = \mathbf{w}_k \mathbf{F}_D \mathbf{s} + z_k$ (eq. 11),
  achievable sum rate $R_{\mathrm{sum}}$ (eq. 12), and the two-stage expected sum-rate
  maximization objective (eq. 13) wired directly to `BeamformingConfig` and Bochner expectation.
-/

public section

namespace Papers.arxiv_2303_11763

open scoped BigOperators ComplexConjugate ComplexOrder Matrix
open MeasureTheory

/-! ## Section II-A: Network Model and 2D-to-1D Indexing -/

/-- Remark 1 (Section II-A, lines 161–166): Row-major bijection between 2D array coordinates
$(i_1, i_2) \in \mathrm{Fin}\,D_1 \times \mathrm{Fin}\,D_2$ and 1D indices
$i \in \mathrm{Fin}(D_1 D_2)$. -/
def index2DTo1D (D₁ D₂ : ℕ) : Fin D₁ × Fin D₂ ≃ Fin (D₁ * D₂) :=
  finProdFinEquiv

/-- Sharp 0-based row-major repair of the 2D-to-1D indexing formula in Section II-A:
$\mathrm{index2DTo1D}(i_1, i_2) = i_1 \cdot D_2 + i_2$ (corresponding to
$(l_1 - 1) L_2 + l_2$ in 1-based coordinates). -/
theorem index2DTo1D_formula (D₁ D₂ : ℕ) (i : Fin D₁ × Fin D₂) :
    (index2DTo1D D₁ D₂ i).val = i.1.val * D₂ + i.2.val := by
  simp [index2DTo1D, Nat.mul_comm, Nat.add_comm]

/-- The literal 1-based formula $l = (l_1 - 1) D_1 + l_2$ printed in Section II-A (lines 161–162),
which erroneously multiplies by the first dimension $D_1$ instead of the second dimension $D_2$. -/
def paperFormula2DTo1D (D₁ i₁ i₂ : ℕ) : ℕ :=
  (i₁ - 1) * D₁ + i₂

theorem paperFormula2DTo1D_def (D₁ i₁ i₂ : ℕ) :
    paperFormula2DTo1D D₁ i₁ i₂ = (i₁ - 1) * D₁ + i₂ := by
  rfl

/-- Indexing erratum counterexample (Section II-A, line 161 vs. Table II, line 690):
for Table II's BS sub-array grid $(L_1, L_2) = (2, 1)$ and valid 1-based index
$(l_1, l_2) = (2, 1)$, the printed formula $(l_1 - 1) L_1 + l_2$ evaluates to
$3 > 2 = L_1 L_2$, exceeding $[1 : L_1 L_2]$. -/
theorem paperFormula2DTo1D_out_of_range_table2 :
    paperFormula2DTo1D 2 2 1 = 3 ∧ 2 * 1 < paperFormula2DTo1D 2 2 1 := by
  simp [paperFormula2DTo1D_def]

/-- Indexing erratum counterexample (Section II-A, line 161): for $(L_1, L_2) = (2, 3)$, the printed
1-based formula $(l_1 - 1) L_1 + l_2$ is not injective on $[1:2] \times [1:3]$, since the distinct
valid pairs $(1, 3)$ and $(2, 1)$ both map to $3$. -/
theorem paperFormula2DTo1D_not_injective :
    ¬ Function.Injective
      (fun p : Fin 2 × Fin 3 => paperFormula2DTo1D 2 (p.1.val + 1) (p.2.val + 1)) := by
  intro hInj
  have hEq :
      paperFormula2DTo1D 2 ((0 : Fin 2).val + 1) ((2 : Fin 3).val + 1) =
        paperFormula2DTo1D 2 ((1 : Fin 2).val + 1) ((0 : Fin 3).val + 1) := by
    simp [paperFormula2DTo1D_def]
  have hPair : ((0 : Fin 2), (2 : Fin 3)) = ((1 : Fin 2), (0 : Fin 3)) := hInj hEq
  exact absurd (congrArg Prod.fst hPair) (by decide)

/-! ## Section II-A: Analog & Digital Beamforming and Transmit Power Constraint -/

/-- The analog beamforming vector $\mathbf{f}_{A,l} \in \mathbb{C}^M$ of sub-array $l$ with
constant-modulus entries $\frac{1}{\sqrt{M}} e^{\jmath \angle f_{A,l,m}}$ for $m \in [1:M]$
(Section II-A, lines 180–181). -/
noncomputable def subarrayAnalogVec {M : ℕ} (phase : Fin M → ℝ) : Fin M → ℂ :=
  fun m => ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * cexp (phase m)

theorem subarrayAnalogVec_apply {M : ℕ} (phase : Fin M → ℝ) (m : Fin M) :
    subarrayAnalogVec phase m = ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * cexp (phase m) := by
  rfl

/-- Each entry of a constant-modulus sub-array analog beamforming vector has squared modulus
$1 / M$ when $M > 0$. -/
theorem norm_sq_subarrayAnalogVec_apply {M : ℕ} (hM : 0 < M) (phase : Fin M → ℝ) (m : Fin M) :
    ‖subarrayAnalogVec phase m‖ ^ 2 = 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsqrt : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  rw [subarrayAnalogVec_apply, norm_mul, norm_cexp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt (le_of_lt hMpos)]

/-- Every constant-modulus sub-array analog beamforming vector $\mathbf{f}_{A,l}$ has unit
Euclidean norm $\|\mathbf{f}_{A,l}\|^2 = 1$ when $M > 0$. -/
theorem vecNormSq_subarrayAnalogVec {M : ℕ} (hM : 0 < M) (phase : Fin M → ℝ) :
    vecNormSq (subarrayAnalogVec phase) = 1 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [vecNormSq_def]
  simp_rw [norm_sq_subarrayAnalogVec_apply hM]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hMne]

/-- Complex inner product of a constant-modulus sub-array vector with itself equals $1$. -/
theorem sum_star_mul_subarrayAnalogVec {M : ℕ} (hM : 0 < M) (phase : Fin M → ℝ) :
    (∑ m : Fin M, star (subarrayAnalogVec phase m) * subarrayAnalogVec phase m) = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hterm : ∀ m : Fin M,
      star (subarrayAnalogVec phase m) * subarrayAnalogVec phase m = ((1 / (M : ℝ) : ℝ) : ℂ) := by
    intro m
    rw [subarrayAnalogVec_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
    calc
      ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * star (cexp (phase m)) *
          (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * cexp (phase m))
        = (((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ)) : ℝ) : ℂ) *
            (star (cexp (phase m)) * cexp (phase m)) := by
          push_cast
          ring
      _ = ((1 / (M : ℝ) : ℝ) : ℂ) := by
          rw [star_cexp_mul_self, mul_one]
          congr 1
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hMpos)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast mul_one_div_cancel hMne

/-- Equation (1) (`\label{eq:1_0}`, Section II-A, lines 177–180): The block-diagonal analog
beamforming matrix
$\mathbf{F}_A = \mathrm{diag}\{\mathbf{f}_{A,1}, \mathbf{f}_{A,2}, \dots, \mathbf{f}_{A,L}\}
\in \mathbb{C}^{LM \times L}$
for the sub-array hybrid antenna structure at the BS. -/
def analogBeamformingMatrix {L M : ℕ} (fA : Fin L → Fin M → ℂ) :
    Matrix (Fin L × Fin M) (Fin L) ℂ :=
  fun lm l' => if lm.1 = l' then fA lm.1 lm.2 else 0

@[simp]
theorem analogBeamformingMatrix_apply {L M : ℕ} (fA : Fin L → Fin M → ℂ)
    (lm : Fin L × Fin M) (l' : Fin L) :
    analogBeamformingMatrix fA lm l' = if lm.1 = l' then fA lm.1 lm.2 else 0 := by
  rfl

/-- The Gram matrix $\mathbf{F}_A^\dagger \mathbf{F}_A$ of the block-diagonal analog beamforming
matrix is diagonal with $l$-th diagonal entry $\|\mathbf{f}_{A,l}\|^2$. -/
theorem analogBeamformingMatrix_conjTranspose_mul_self {L M : ℕ} (fA : Fin L → Fin M → ℂ) :
    (analogBeamformingMatrix fA)ᴴ * analogBeamformingMatrix fA =
      Matrix.diagonal (fun l => ∑ m : Fin M, star (fA l m) * fA l m) := by
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, analogBeamformingMatrix_apply,
    Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : l₁ = l₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single l₁]
    · simp
    · intro l' _ hl'
      simp [hl']
    · intro hl₁
      exact (hl₁ (Finset.mem_univ l₁)).elim
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro l' _
    apply Finset.sum_eq_zero
    intro m _
    by_cases h1 : l' = l₁
    · subst h1
      simp [h]
    · simp [h1]

/-- When every sub-array uses a constant-modulus analog beamforming vector $\mathbf{f}_{A,l}$
($M > 0$), the block-diagonal analog beamforming matrix $\mathbf{F}_A$ satisfies
$\mathbf{F}_A^\dagger \mathbf{F}_A = \mathbf{I}_L$. -/
theorem analogBeamformingMatrix_unitary_cols {L M : ℕ} (hM : 0 < M)
    (phase : Fin L → Fin M → ℝ) :
    (analogBeamformingMatrix (fun l => subarrayAnalogVec (phase l)))ᴴ *
      analogBeamformingMatrix (fun l => subarrayAnalogVec (phase l)) = 1 := by
  rw [analogBeamformingMatrix_conjTranspose_mul_self]
  ext l₁ l₂
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : l₁ = l₂
  · subst h
    simp only [↓reduceIte]
    exact sum_star_mul_subarrayAnalogVec hM (phase l₁)
  · simp [h]

/-- Entrywise product of the block-diagonal analog beamforming matrix with a digital matrix
$\mathbf{F}_D$. -/
theorem analogBeamformingMatrix_mul_apply {L M K : ℕ} (fA : Fin L → Fin M → ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ) (lm : Fin L × Fin M) (k : Fin K) :
    (analogBeamformingMatrix fA * FD) lm k = fA lm.1 lm.2 * FD lm.1 k := by
  simp only [Matrix.mul_apply, analogBeamformingMatrix_apply]
  rw [Finset.sum_eq_single lm.1]
  · simp
  · intro l' _ hl'
    have hne : lm.1 ≠ l' := Ne.symm hl'
    simp [hne]
  · intro hl
    exact (hl (Finset.mem_univ lm.1)).elim

/-- Squared Frobenius norm of the hybrid precoder $\mathbf{F}_A \mathbf{F}_D$ factors per sub-array
as $\sum_{l=1}^L \|\mathbf{f}_{A,l}\|^2 \sum_{k=1}^K |(\mathbf{F}_D)_{l,k}|^2$. -/
theorem frobeniusNormSq_analogBeamformingMatrix_mul {L M K : ℕ} (fA : Fin L → Fin M → ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ) :
    frobeniusNormSq (analogBeamformingMatrix fA * FD) =
      ∑ l : Fin L, vecNormSq (fA l) * (∑ k : Fin K, ‖FD l k‖ ^ 2) := by
  rw [frobeniusNormSq_def, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [vecNormSq_def, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [analogBeamformingMatrix_mul_apply, norm_mul, mul_pow]

/-- Equation (2) (`\label{eq:1}`, Section II-A, line 186): The BS transmit signal vector
$\mathbf{x} = \mathbf{F}_A \mathbf{F}_D \mathbf{s} \in \mathbb{C}^{LM \times 1}$. -/
def transmitSignal {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (s : Fin K → ℂ) : Fin L × Fin M → ℂ :=
  (FA * FD).mulVec s

theorem transmitSignal_def {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (s : Fin K → ℂ) :
    transmitSignal FA FD s = (FA * FD).mulVec s := by
  rfl

@[simp]
theorem transmitSignal_apply {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (s : Fin K → ℂ) (lm : Fin L × Fin M) :
    transmitSignal FA FD s lm = (FA * FD).mulVec s lm := by
  rfl

/-- Multiplication by the block-diagonal matrix $\mathbf{F}_A$ with unit-norm sub-array columns
preserves the squared Euclidean norm of any baseband vector $\mathbf{u} \in \mathbb{C}^L$. -/
theorem vecNormSq_analogBeamformingMatrix_mulVec {L M : ℕ} (hM : 0 < M)
    (phase : Fin L → Fin M → ℝ) (u : Fin L → ℂ) :
    vecNormSq ((analogBeamformingMatrix (fun l => subarrayAnalogVec (phase l))).mulVec u) =
      vecNormSq u := by
  rw [vecNormSq_def, vecNormSq_def, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  have hinner : ∀ m : Fin M,
      (analogBeamformingMatrix (fun l => subarrayAnalogVec (phase l))).mulVec u (l, m) =
        subarrayAnalogVec (phase l) m * u l := by
    intro m
    simp only [Matrix.mulVec, dotProduct, analogBeamformingMatrix_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      have hne : l ≠ l' := Ne.symm hl'
      simp [hne]
    · intro hl
      exact (hl (Finset.mem_univ l)).elim
  simp_rw [hinner, norm_mul, mul_pow, ← Finset.sum_mul]
  rw [← vecNormSq_def, vecNormSq_subarrayAnalogVec hM (phase l), one_mul]

/-- General expected transmit power
$E[\|\mathbf{x}\|^2] = \mathrm{Re}\,\mathrm{tr}((\mathbf{F}_A \mathbf{F}_D)\mathbf{R}_s
(\mathbf{F}_A \mathbf{F}_D)^\dagger)$ for an arbitrary symbol covariance matrix
$\mathbf{R}_s = E[\mathbf{s}\mathbf{s}^\dagger] \in \mathbb{C}^{K \times K}$
(Section II-A, lines 181–188). -/
noncomputable def expectedTransmitPowerCov {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (Rs : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  ((FA * FD) * Rs * (FA * FD)ᴴ).trace.re

theorem expectedTransmitPowerCov_def {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (Rs : Matrix (Fin K) (Fin K) ℂ) :
    expectedTransmitPowerCov FA FD Rs = ((FA * FD) * Rs * (FA * FD)ᴴ).trace.re := by
  rfl

/-- Bochner expectation identity (Section II-A, lines 181–186): for any random symbol vector
$\mathbf{s} : \Omega \to \mathbb{C}^K$ with integrable pairwise products and covariance matrix
$(\mathbf{R}_s)_{j_1, j_2} = \int_\Omega s_{j_1}(\omega)\,\overline{s_{j_2}(\omega)}\,d\mu$,
the expected transmit power $\int_\Omega \|\mathbf{F}_A \mathbf{F}_D \mathbf{s}(\omega)\|^2\,d\mu$
equals $\mathrm{Re}\,\mathrm{tr}((\mathbf{F}_A \mathbf{F}_D)\mathbf{R}_s
(\mathbf{F}_A \mathbf{F}_D)^\dagger)$. -/
theorem integral_vecNormSq_transmitSignal_eq_expectedTransmitPowerCov
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (s : Ω → Fin K → ℂ)
    (Rs : Matrix (Fin K) (Fin K) ℂ)
    (hs : ∀ j₁ j₂ : Fin K, Integrable (fun ω => s ω j₁ * star (s ω j₂)) μ)
    (hRs : ∀ j₁ j₂ : Fin K, Rs j₁ j₂ = ∫ ω, s ω j₁ * star (s ω j₂) ∂μ) :
    ∫ ω, vecNormSq (transmitSignal FA FD (s ω)) ∂μ = expectedTransmitPowerCov FA FD Rs := by
  set A : Matrix (Fin L × Fin M) (Fin K) ℂ := FA * FD
  have hpoint : ∀ ω : Ω,
      vecNormSq (transmitSignal FA FD (s ω)) =
        Complex.reCLM (∑ lm : Fin L × Fin M, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
          (A lm j₁ * star (A lm j₂)) * (s ω j₁ * star (s ω j₂))) := by
    intro ω
    rw [vecNormSq_eq_sum_star_mul_re]
    change (∑ lm : Fin L × Fin M,
        star (transmitSignal FA FD (s ω) lm) * transmitSignal FA FD (s ω) lm).re = _
    congr 1
    apply Finset.sum_congr rfl
    intro lm _
    rw [transmitSignal_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [mul_comm, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j₂ _
    rw [star_mul']
    ring
  have hIntInner : ∀ (lm : Fin L × Fin M) (j₁ j₂ : Fin K),
      Integrable (fun ω => (A lm j₁ * star (A lm j₂)) * (s ω j₁ * star (s ω j₂))) μ :=
    fun lm j₁ j₂ => (hs j₁ j₂).const_mul (A lm j₁ * star (A lm j₂))
  have hIntSum : Integrable
      (fun ω => ∑ lm : Fin L × Fin M, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
        (A lm j₁ * star (A lm j₂)) * (s ω j₁ * star (s ω j₂))) μ :=
    integrable_finsetSum _ fun lm _ =>
      integrable_finsetSum _ fun j₁ _ =>
        integrable_finsetSum _ fun j₂ _ => hIntInner lm j₁ j₂
  simp_rw [hpoint]
  rw [Complex.reCLM.integral_comp_comm hIntSum]
  rw [integral_finsetSum _ (fun lm _ =>
    integrable_finsetSum _ fun j₁ _ =>
      integrable_finsetSum _ fun j₂ _ => hIntInner lm j₁ j₂)]
  have hbody :
      (∑ lm : Fin L × Fin M, ∫ ω, (∑ j₁ : Fin K, ∑ j₂ : Fin K,
          (A lm j₁ * star (A lm j₂)) * (s ω j₁ * star (s ω j₂))) ∂μ) =
        (A * Rs * Aᴴ).trace := by
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro lm _
    rw [integral_finsetSum _ (fun j₁ _ =>
      integrable_finsetSum _ fun j₂ _ => hIntInner lm j₁ j₂)]
    have hLhs :
        (∑ j₁ : Fin K, ∫ ω, (∑ j₂ : Fin K,
            (A lm j₁ * star (A lm j₂)) * (s ω j₁ * star (s ω j₂))) ∂μ) =
          ∑ j₁ : Fin K, ∑ j₂ : Fin K, (A lm j₁ * star (A lm j₂)) * Rs j₁ j₂ := by
      apply Finset.sum_congr rfl
      intro j₁ _
      rw [integral_finsetSum _ (fun j₂ _ => hIntInner lm j₁ j₂)]
      apply Finset.sum_congr rfl
      intro j₂ _
      rw [integral_const_mul, ← hRs]
    rw [hLhs]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₁ _
    apply Finset.sum_congr rfl
    intro j₂ _
    ring
  rw [hbody]
  rfl

/-- General Loewner-order average transmit power bound (Section II-A, lines 181–188):
if $K > 0$, $P \ge 0$, every BS sub-array satisfies $\|\mathbf{f}_{A,l}\|^2 \le 1$ (covering both
active constant-modulus sub-arrays with norm $1$ and unassigned zeroed sub-arrays with norm $0$),
$\|\mathbf{F}_D\|_F^2 \le K$, and the symbol covariance satisfies
$\mathbf{R}_s \preceq \frac{P}{K}\mathbf{I}_K$, then
$E[\|\mathbf{x}\|^2] = \mathrm{Re}\,\mathrm{tr}((\mathbf{F}_A\mathbf{F}_D)\mathbf{R}_s
(\mathbf{F}_A\mathbf{F}_D)^\dagger) \le P$. -/
theorem expectedTransmitPowerCov_le_of_posSemidef_of_normSq_le_one {L M K : ℕ}
    (hK : 0 < K) (P : ℝ) (hP : 0 ≤ P)
    (fA : Fin L → Fin M → ℂ) (hfA : ∀ l : Fin L, vecNormSq (fA l) ≤ 1)
    (FD : Matrix (Fin L) (Fin K) ℂ) (hFD : frobeniusNormSq FD ≤ (K : ℝ))
    (Rs : Matrix (Fin K) (Fin K) ℂ)
    (hCov : (((P / (K : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - Rs).PosSemidef) :
    expectedTransmitPowerCov (analogBeamformingMatrix fA) FD Rs ≤ P := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hPK : 0 ≤ P / (K : ℝ) := div_nonneg hP (le_of_lt hKpos)
  set A : Matrix (Fin L × Fin M) (Fin K) ℂ := analogBeamformingMatrix fA * FD
  set S : Matrix (Fin K) (Fin K) ℂ :=
    (((P / (K : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - Rs)
  have hASA : (A * S * Aᴴ).PosSemidef := hCov.mul_mul_conjTranspose_same A
  have hTrNonneg : 0 ≤ (A * S * Aᴴ).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    have hdiag : (0 : ℂ) ≤ (A * S * Aᴴ) i i := hASA.diag_nonneg
    exact (Complex.le_def.mp hdiag).1
  have hDecomp :
      A * S * Aᴴ = (((P / (K : ℝ) : ℝ) : ℂ) • (A * Aᴴ)) - (A * Rs * Aᴴ) := by
    simp only [S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hCovLe :
      expectedTransmitPowerCov (analogBeamformingMatrix fA) FD Rs ≤
        (P / (K : ℝ)) * frobeniusNormSq A := by
    rw [expectedTransmitPowerCov_def, frobeniusNormSq_eq_trace_mul_conjTranspose_re]
    rw [hDecomp, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul] at hTrNonneg
    linarith
  have hFrobLe : frobeniusNormSq A ≤ (K : ℝ) := by
    calc
      frobeniusNormSq A = ∑ l : Fin L, vecNormSq (fA l) * (∑ k : Fin K, ‖FD l k‖ ^ 2) :=
        frobeniusNormSq_analogBeamformingMatrix_mul fA FD
      _ ≤ ∑ l : Fin L, 1 * (∑ k : Fin K, ‖FD l k‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_right (hfA l) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = frobeniusNormSq FD := by
        simp [frobeniusNormSq_def]
      _ ≤ (K : ℝ) := hFD
  calc
    expectedTransmitPowerCov (analogBeamformingMatrix fA) FD Rs
      ≤ (P / (K : ℝ)) * frobeniusNormSq A := hCovLe
    _ ≤ (P / (K : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_left hFrobLe hPK
    _ = P := div_mul_cancel₀ P hKne

/-- Expected transmit power
$E[\|\mathbf{x}\|^2] = \sum_{l,m} \sum_{k=1}^K |(\mathbf{F}_A\mathbf{F}_D)_{(l,m),k}|^2
\sigma_{s,k}^2$ for uncorrelated information symbols $\mathbf{s}$ with symbol variances
$\sigma_{s,k}^2 = E[|s_k|^2]$ (Section II-A, lines 181–188). -/
noncomputable def expectedTransmitPower {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (symbolVar : Fin K → ℝ) : ℝ :=
  ∑ lm : Fin L × Fin M, ∑ k : Fin K, ‖(FA * FD) lm k‖ ^ 2 * symbolVar k

theorem expectedTransmitPower_def {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (symbolVar : Fin K → ℝ) :
    expectedTransmitPower FA FD symbolVar =
      ∑ lm : Fin L × Fin M, ∑ k : Fin K, ‖(FA * FD) lm k‖ ^ 2 * symbolVar k := by
  rfl

/-- Diagonal covariance specialization: `expectedTransmitPower` agrees with
`expectedTransmitPowerCov` when $\mathbf{R}_s = \mathrm{diag}(\sigma_{s,1}^2, \dots,
\sigma_{s,K}^2)$. -/
theorem expectedTransmitPower_eq_expectedTransmitPowerCov {L M K : ℕ}
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (symbolVar : Fin K → ℝ) :
    expectedTransmitPower FA FD symbolVar =
      expectedTransmitPowerCov FA FD (Matrix.diagonal (fun k => (symbolVar k : ℂ))) := by
  rw [expectedTransmitPower_def, expectedTransmitPowerCov_def]
  set A : Matrix (Fin L × Fin M) (Fin K) ℂ := FA * FD
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro lm _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hmul :
      A lm k * (symbolVar k : ℂ) * star (A lm k) =
        ((‖A lm k‖ ^ 2 * symbolVar k : ℝ) : ℂ) := by
    calc
      A lm k * (symbolVar k : ℂ) * star (A lm k)
        = (A lm k * star (A lm k)) * (symbolVar k : ℂ) := by ring
      _ = ((‖A lm k‖ ^ 2 : ℝ) : ℂ) * (symbolVar k : ℂ) := by
        simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      _ = ((‖A lm k‖ ^ 2 * symbolVar k : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, Complex.ofReal_re]

/-- For block-diagonal $\mathbf{F}_A$ with constant-modulus sub-array columns, the expected
transmit power simplifies to $\sum_{l=1}^L \sum_{k=1}^K |(\mathbf{F}_D)_{l,k}|^2 \sigma_{s,k}^2$. -/
theorem expectedTransmitPower_eq_sum_digital {L M K : ℕ} (hM : 0 < M)
    (phase : Fin L → Fin M → ℝ) (FD : Matrix (Fin L) (Fin K) ℂ) (symbolVar : Fin K → ℝ) :
    expectedTransmitPower (analogBeamformingMatrix (fun l => subarrayAnalogVec (phase l)))
      FD symbolVar = ∑ l : Fin L, ∑ k : Fin K, ‖FD l k‖ ^ 2 * symbolVar k := by
  rw [expectedTransmitPower_def, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [analogBeamformingMatrix_mul_apply, norm_mul, mul_pow, mul_assoc, ← Finset.sum_mul]
  rw [← vecNormSq_def, vecNormSq_subarrayAnalogVec hM (phase l), one_mul]

/-- Average transmit power constraint theorem for uncorrelated symbols (Section II-A,
lines 181–188): if $P \ge 0$, $E[|s_k|^2] \le P / K$ for each $k \in [1:K]$, and
$\|\mathbf{F}_D\|^2 \le K$, then $E[\|\mathbf{x}\|^2] \le P$. -/
theorem expectedTransmitPower_le_of_frobeniusNormSq_le {L M K : ℕ}
    (hM : 0 < M) (hK : 0 < K)
    (phase : Fin L → Fin M → ℝ) (FD : Matrix (Fin L) (Fin K) ℂ)
    (symbolVar : Fin K → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hVar : ∀ k : Fin K, symbolVar k ≤ P / (K : ℝ))
    (hFD : frobeniusNormSq FD ≤ (K : ℝ)) :
    expectedTransmitPower (analogBeamformingMatrix (fun l => subarrayAnalogVec (phase l)))
      FD symbolVar ≤ P := by
  rw [expectedTransmitPower_eq_expectedTransmitPowerCov]
  apply expectedTransmitPowerCov_le_of_posSemidef_of_normSq_le_one hK P hP
    (fun l => subarrayAnalogVec (phase l))
    (fun l => le_of_eq (vecNormSq_subarrayAnalogVec hM (phase l)))
    FD hFD (Matrix.diagonal (fun k => (symbolVar k : ℂ)))
  have hDiff :
      (((P / (K : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) -
          Matrix.diagonal (fun k => (symbolVar k : ℂ))) =
        Matrix.diagonal (fun k => ((P / (K : ℝ) - symbolVar k : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Complex.ofReal_sub]
    · simp [h]
  rw [hDiff]
  apply Matrix.PosSemidef.diagonal
  intro k
  rw [Complex.le_def]
  exact ⟨by simp [sub_nonneg.mpr (hVar k)], by simp⟩

/-- Equation (3) (`\label{eq:3}`, Section II-A, lines 189–193): The reflection matrix
$\mathbf{\Sigma}_j = \mathrm{diag}\{e^{\jmath \sigma_{j,1}}, \dots, e^{\jmath \sigma_{j,N}}\}
\in \mathbb{C}^{N \times N}$
of RIS $j$, where $\sigma_{j,n}$ is the phase reflection coefficient of element $n$. -/
noncomputable def risReflectionMatrix {N : ℕ} (σ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n => cexp (σ n))

@[simp]
theorem risReflectionMatrix_apply {N : ℕ} (σ : Fin N → ℝ) (n₁ n₂ : Fin N) :
    risReflectionMatrix σ n₁ n₂ = if n₁ = n₂ then cexp (σ n₁) else 0 := by
  simp [risReflectionMatrix, Matrix.diagonal_apply]

/-- The RIS reflection matrix $\mathbf{\Sigma}_j$ is unitary:
$\mathbf{\Sigma}_j^\dagger \mathbf{\Sigma}_j = \mathbf{I}_N$. -/
theorem risReflectionMatrix_conjTranspose_mul_self {N : ℕ} (σ : Fin N → ℝ) :
    (risReflectionMatrix σ)ᴴ * risReflectionMatrix σ = 1 := by
  ext n₁ n₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, risReflectionMatrix_apply,
    Matrix.one_apply]
  by_cases h : n₁ = n₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single n₁]
    · simp only [↓reduceIte]
      exact star_cexp_mul_self (σ n₁)
    · intro n _ hn
      simp [hn]
    · intro hn₁
      exact (hn₁ (Finset.mem_univ n₁)).elim
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro n _
    by_cases h1 : n = n₁
    · subst h1
      simp [h]
    · simp [h1]

/-- Equation (4) (`\label{eq:2}`, Section II-A, lines 196–200): The received signal at user $k$,
$y_k = \mathbf{h}_{k,0}\mathbf{x} +
\sum_{j=1}^J \mathbf{h}_{k,j}\mathbf{\Sigma}_j\mathbf{G}_j\mathbf{x} + z_k$,
where $\mathbf{h}_{k,0} \in \mathbb{C}^{1 \times LM}$,
$\mathbf{h}_{k,j} \in \mathbb{C}^{1 \times N}$, $\mathbf{G}_j \in \mathbb{C}^{N \times LM}$, and
$z_k$ is the additive noise at user $k$. -/
def receivedSignal {ιBS : Type*} [Fintype ιBS] {J N : ℕ}
    (hk0 : ιBS → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) ιBS ℂ)
    (x : ιBS → ℂ)
    (zk : ℂ) : ℂ :=
  (∑ m : ιBS, hk0 m * x m) +
    (∑ j : Fin J, ∑ m : ιBS,
      (∑ n₁ : Fin N, ∑ n₂ : Fin N, hk j n₁ * Sigmaj j n₁ n₂ * Gj j n₂ m) * x m) + zk

theorem receivedSignal_def {ιBS : Type*} [Fintype ιBS] {J N : ℕ}
    (hk0 : ιBS → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) ιBS ℂ)
    (x : ιBS → ℂ)
    (zk : ℂ) :
    receivedSignal hk0 hk Sigmaj Gj x zk =
      (∑ m : ιBS, hk0 m * x m) +
        (∑ j : Fin J, ∑ m : ιBS,
          (∑ n₁ : Fin N, ∑ n₂ : Fin N, hk j n₁ * Sigmaj j n₁ n₂ * Gj j n₂ m) * x m) + zk := by
  rfl

/-! ## Section II-B: Fig. 3 Spherical LoS Angles and Saleh--Valenzuela Channels -/

/-- Fig. 3 (Section II-B, lines 210–217): Line-of-sight elevation angle $\theta \in [0, \pi]$
measured from the $+z$-axis from transmitter position $\mathbf{p}$ to receiver position
$\mathbf{q}$, given by $\theta = \arccos((q_z - p_z) / \|\mathbf{q} - \mathbf{p}\|)$. -/
noncomputable def losElevationAngle (p q : Point3D) : ℝ :=
  Real.arccos ((q 2 - p 2) / ‖q - p‖)

theorem losElevationAngle_def (p q : Point3D) :
    losElevationAngle p q = Real.arccos ((q 2 - p 2) / ‖q - p‖) := by
  rfl

/-- Fig. 3 (Section II-B, lines 210–217): Line-of-sight azimuth angle $\phi \in (-\pi, \pi]$
measured in the $xy$-plane from the $+x$-axis from transmitter position $\mathbf{p}$ to receiver
position $\mathbf{q}$, given by $\phi = \arg((q_x - p_x) + \jmath (q_y - p_y))$. -/
noncomputable def losAzimuthAngle (p q : Point3D) : ℝ :=
  Complex.arg ⟨q 0 - p 0, q 1 - p 1⟩

theorem losAzimuthAngle_def (p q : Point3D) :
    losAzimuthAngle p q = Complex.arg ⟨q 0 - p 0, q 1 - p 1⟩ := by
  rfl

/-- Fig. 3 spherical-to-Cartesian consistency: for any distinct 3D positions $\mathbf{p} \neq
\mathbf{q}$ and every coordinate axis $\alpha \in \{x, y, z\}$, the directional cosine factor
$\Psi^\alpha(\theta, \phi)$ evaluated at the LoS angles $(\theta, \phi)$ equals the
corresponding component of the unit displacement vector $(\mathbf{q} - \mathbf{p}) /
\|\mathbf{q} - \mathbf{p}\|$ (including at the vertical poles $q_x = p_x, q_y = p_y$). -/
theorem dirCosine_losAngles_eq_unitDisplacement (p q : Point3D) (hpq : p ≠ q) (α : Axis) :
    dirCosine α (losElevationAngle p q) (losAzimuthAngle p q) =
      match α with
      | Axis.x => (q 0 - p 0) / ‖q - p‖
      | Axis.y => (q 1 - p 1) / ‖q - p‖
      | Axis.z => (q 2 - p 2) / ‖q - p‖ := by
  have hsub : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hrpos : 0 < ‖q - p‖ := norm_pos_iff.mpr hsub
  have hrne : ‖q - p‖ ≠ 0 := ne_of_gt hrpos
  have hsq :
      ‖q - p‖ ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hdzLe : |q 2 - p 2| ≤ ‖q - p‖ := by
    have h1 : (q 2 - p 2) ^ 2 ≤ ‖q - p‖ ^ 2 := by
      nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have h2 : Real.sqrt ((q 2 - p 2) ^ 2) ≤ Real.sqrt (‖q - p‖ ^ 2) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hrpos)] at h2
  have hdivAbs : |(q 2 - p 2) / ‖q - p‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hrpos]
    exact (div_le_one hrpos).mpr hdzLe
  have hsin :
      Real.sin (losElevationAngle p q) = ‖(⟨q 0 - p 0, q 1 - p 1⟩ : ℂ)‖ / ‖q - p‖ := by
    rw [losElevationAngle_def, Real.sin_arccos]
    have hnum :
        1 - ((q 2 - p 2) / ‖q - p‖) ^ 2 =
          ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) / ‖q - p‖ ^ 2 := by
      field_simp [hrne]
      linarith
    rw [hnum, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hrpos)]
    congr 1
    rw [Complex.norm_def, Complex.normSq_mk]
    ring_nf
  set w : ℂ := ⟨q 0 - p 0, q 1 - p 1⟩
  cases α with
  | z =>
    rw [dirCosine_z, losElevationAngle_def]
    exact Real.cos_arccos (abs_le.mp hdivAbs).1 (abs_le.mp hdivAbs).2
  | x =>
    rw [dirCosine_x, hsin, losAzimuthAngle_def]
    by_cases hw : w = 0
    · have hx0 : q 0 - p 0 = 0 := congrArg Complex.re hw
      change ‖w‖ / ‖q - p‖ * Real.cos (Complex.arg w) = (q 0 - p 0) / ‖q - p‖
      rw [hw, hx0, norm_zero, zero_div, zero_mul]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      rw [Complex.cos_arg hw]
      change ‖w‖ / ‖q - p‖ * ((q 0 - p 0) / ‖w‖) = (q 0 - p 0) / ‖q - p‖
      field_simp [hwn, hrne]
  | y =>
    rw [dirCosine_y, hsin, losAzimuthAngle_def]
    by_cases hw : w = 0
    · have hy0 : q 1 - p 1 = 0 := congrArg Complex.im hw
      change ‖w‖ / ‖q - p‖ * Real.sin (Complex.arg w) = (q 1 - p 1) / ‖q - p‖
      rw [hw, hy0, norm_zero, zero_div, zero_mul]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      rw [Complex.sin_arg]
      change ‖w‖ / ‖q - p‖ * ((q 1 - p 1) / ‖w‖) = (q 1 - p 1) / ‖q - p‖
      field_simp [hwn, hrne]

/-- Equation (9) (`\label{eq:9}`, Section II-B, lines 234–239): The uniform linear array (ULA)
response vector $\mathbf{a}_{\mathrm{ULA}}^{(\alpha)}(\theta, \phi) \in \mathbb{C}^D$ along
axis $\alpha$ with wavelength $\lambda$ and inter-element spacing $\delta_\alpha$:
$$\left[\mathbf{a}_{\mathrm{ULA}}^{(\alpha)}(\theta,\phi)\right]_d =
  \exp\!\left(\jmath \frac{2\pi}{\lambda} d\,\delta_\alpha \Psi^\alpha(\theta,\phi)\right),
  \quad d \in \{0, 1, \dots, D - 1\}.$$ -/
noncomputable def ulaResponseVec (α : Axis) (lam δ : ℝ) (D : ℕ) (θ φ : ℝ) : Fin D → ℂ :=
  fun d => cexp ((2 * Real.pi / lam) * (d.val : ℝ) * δ * dirCosine α θ φ)

theorem ulaResponseVec_apply (α : Axis) (lam δ : ℝ) (D : ℕ) (θ φ : ℝ) (d : Fin D) :
    ulaResponseVec α lam δ D θ φ d =
      cexp ((2 * Real.pi / lam) * (d.val : ℝ) * δ * dirCosine α θ φ) := by
  rfl

/-- Every entry of the ULA response vector has unit modulus. -/
@[simp]
theorem norm_ulaResponseVec_apply (α : Axis) (lam δ : ℝ) (D : ℕ) (θ φ : ℝ) (d : Fin D) :
    ‖ulaResponseVec α lam δ D θ φ d‖ = 1 := by
  rw [ulaResponseVec_apply]
  exact norm_cexp _

/-- The squared Euclidean norm of a $D$-element ULA response vector equals $D$. -/
theorem vecNormSq_ulaResponseVec (α : Axis) (lam δ : ℝ) (D : ℕ) (θ φ : ℝ) :
    vecNormSq (ulaResponseVec α lam δ D θ φ) = (D : ℝ) := by
  rw [vecNormSq_def]
  simp

/-- Kronecker product $\mathbf{a} \otimes \mathbf{b}$ of two complex vectors indexed by
$\iota_1$ and $\iota_2$ (Section I-B Notation, line 138). -/
def kroneckerVec {ι₁ ι₂ : Type*} (a : ι₁ → ℂ) (b : ι₂ → ℂ) : ι₁ × ι₂ → ℂ :=
  fun ij => a ij.1 * b ij.2

@[simp]
theorem kroneckerVec_apply {ι₁ ι₂ : Type*} (a : ι₁ → ℂ) (b : ι₂ → ℂ) (ij : ι₁ × ι₂) :
    kroneckerVec a b ij = a ij.1 * b ij.2 := by
  rfl

/-- Equation (8) (`\label{eq:8}`, Section II-B, lines 230–232): Generic planar array response
vector
$\mathbf{a}^{(\alpha,\beta)}(\theta, \phi) =
  \mathbf{a}_{\mathrm{ULA}}^{(\alpha)}(\theta, \phi) \otimes
  \mathbf{a}_{\mathrm{ULA}}^{(\beta)}(\theta, \phi) \in \mathbb{C}^{D_1 D_2}$. -/
noncomputable def planarResponseVec (α β : Axis) (lam δα δβ : ℝ) (D₁ D₂ : ℕ) (θ φ : ℝ) :
    Fin D₁ × Fin D₂ → ℂ :=
  kroneckerVec (ulaResponseVec α lam δα D₁ θ φ) (ulaResponseVec β lam δβ D₂ θ φ)

/-- Explicit phase exponential representation of each element $(d_1, d_2)$ of the planar array
response vector $\mathbf{a}^{(\alpha,\beta)}(\theta, \phi)$. -/
theorem planarResponseVec_apply (α β : Axis) (lam δα δβ : ℝ) (D₁ D₂ : ℕ) (θ φ : ℝ)
    (d : Fin D₁ × Fin D₂) :
    planarResponseVec α β lam δα δβ D₁ D₂ θ φ d =
      cexp ((2 * Real.pi / lam) *
        ((d.1.val : ℝ) * δα * dirCosine α θ φ + (d.2.val : ℝ) * δβ * dirCosine β θ φ)) := by
  change kroneckerVec (ulaResponseVec α lam δα D₁ θ φ) (ulaResponseVec β lam δβ D₂ θ φ) d = _
  rw [kroneckerVec_apply, ulaResponseVec_apply, ulaResponseVec_apply, ← cexp_add]
  congr 1
  ring

/-- Every entry of the planar array response vector has unit modulus. -/
@[simp]
theorem norm_planarResponseVec_apply (α β : Axis) (lam δα δβ : ℝ) (D₁ D₂ : ℕ) (θ φ : ℝ)
    (d : Fin D₁ × Fin D₂) :
    ‖planarResponseVec α β lam δα δβ D₁ D₂ θ φ d‖ = 1 := by
  rw [planarResponseVec_apply, norm_cexp]

/-- The squared Euclidean norm of a $(D_1 \times D_2)$-element planar array response vector
equals $D_1 D_2$. -/
theorem vecNormSq_planarResponseVec (α β : Axis) (lam δα δβ : ℝ) (D₁ D₂ : ℕ) (θ φ : ℝ) :
    vecNormSq (planarResponseVec α β lam δα δβ D₁ D₂ θ φ) = (D₁ : ℝ) * (D₂ : ℝ) := by
  rw [vecNormSq_def]
  simp

/-- Line-of-sight (LoS) path-loss channel coefficient $c_{k,0}^{(0)}$ (Section II-B, line 210):
if the LoS path is blocked by an obstacle, $c_{k,0}^{(0)} = 0$; otherwise
$c_{k,0}^{(0)} = \|\mathbf{q}_0 - \mathbf{q}_k^{[\mathrm{u}]}\|^{-\gamma/2}$, where $\gamma \ge 2$
is the path-loss exponent. -/
noncomputable def losChannelCoeff (hasLoS : Bool) (q0 qu : Point3D) (γ : ℝ) : ℂ :=
  if hasLoS then (((‖q0 - qu‖ ^ (γ / 2))⁻¹ : ℝ) : ℂ) else 0

theorem losChannelCoeff_def (hasLoS : Bool) (q0 qu : Point3D) (γ : ℝ) :
    losChannelCoeff hasLoS q0 qu γ =
      if hasLoS then (((‖q0 - qu‖ ^ (γ / 2))⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- Equation (5) (`\label{eq:5}`, Section II-B, lines 207–209): Saleh--Valenzuela direct channel
vector $\mathbf{h}_{k,0}$ from the BS to user $k$ with LoS component
$(c_{k,0}^{(0)}, \theta_{k,0}^{(t,0)}, \phi_{k,0}^{(t,0)})$ and $Q_{k,0}$ NLoS multi-path
components $\{(c_{k,0}^{(q)}, \theta_{k,0}^{(t,q)}, \phi_{k,0}^{(t,q)})\}_{q=1}^{Q_{k,0}}$. -/
noncomputable def directChannelVec {ιBS : Type*} {Q : ℕ}
    (aBS : ℝ → ℝ → ιBS → ℂ)
    (c0 : ℂ) (θ0 φ0 : ℝ)
    (cq : Fin Q → ℂ) (θq φq : Fin Q → ℝ) : ιBS → ℂ :=
  fun m =>
    c0 * aBS θ0 φ0 m +
      if Q = 0 then 0
      else ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) * ∑ q : Fin Q, cq q * aBS (θq q) (φq q) m

theorem directChannelVec_apply {ιBS : Type*} {Q : ℕ}
    (aBS : ℝ → ℝ → ιBS → ℂ)
    (c0 : ℂ) (θ0 φ0 : ℝ)
    (cq : Fin Q → ℂ) (θq φq : Fin Q → ℝ) (m : ιBS) :
    directChannelVec aBS c0 θ0 φ0 cq θq φq m =
      c0 * aBS θ0 φ0 m +
        if Q = 0 then 0
        else ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) * ∑ q : Fin Q, cq q * aBS (θq q) (φq q) m := by
  rfl

/-- Equation (6) (`\label{eq:6}`, Section II-B, lines 220–222): Saleh--Valenzuela channel vector
$\mathbf{h}_{k,j} \in \mathbb{C}^{1 \times N}$ from RIS $j$ to user $k$. -/
noncomputable def risUserChannelVec {N₁ N₂ Q : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ)
    (c0 : ℂ) (θ0 φ0 : ℝ)
    (cq : Fin Q → ℂ) (θq φq : Fin Q → ℝ) : Fin N₁ × Fin N₂ → ℂ :=
  directChannelVec (planarResponseVec αj βj lam δα δβ N₁ N₂) c0 θ0 φ0 cq θq φq

theorem risUserChannelVec_def {N₁ N₂ Q : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ)
    (c0 : ℂ) (θ0 φ0 : ℝ)
    (cq : Fin Q → ℂ) (θq φq : Fin Q → ℝ) :
    risUserChannelVec (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ c0 θ0 φ0 cq θq φq =
      directChannelVec (planarResponseVec αj βj lam δα δβ N₁ N₂) c0 θ0 φ0 cq θq φq := by
  rfl

theorem risUserChannelVec_apply {N₁ N₂ Q : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ)
    (c0 : ℂ) (θ0 φ0 : ℝ)
    (cq : Fin Q → ℂ) (θq φq : Fin Q → ℝ) (n : Fin N₁ × Fin N₂) :
    risUserChannelVec αj βj lam δα δβ c0 θ0 φ0 cq θq φq n =
      c0 * planarResponseVec αj βj lam δα δβ N₁ N₂ θ0 φ0 n +
        if Q = 0 then 0
        else ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) *
          ∑ q : Fin Q, cq q * planarResponseVec αj βj lam δα δβ N₁ N₂ (θq q) (φq q) n := by
  rfl

/-- Equation (7) (`\label{eq:7}`, Section II-B, lines 224–226): Saleh--Valenzuela channel matrix
$\mathbf{G}_j \in \mathbb{C}^{N \times LM}$ from the BS to RIS $j$. -/
noncomputable def bsRisChannelMatrix {ιRIS ιBS : Type*} {Q : ℕ}
    (aRIS : ℝ → ℝ → ιRIS → ℂ)
    (aBS : ℝ → ℝ → ιBS → ℂ)
    (c0 : ℂ) (θr0 φr0 θt0 φt0 : ℝ)
    (cq : Fin Q → ℂ) (θrq φrq θtq φtq : Fin Q → ℝ) :
    Matrix ιRIS ιBS ℂ :=
  fun n m =>
    c0 * aRIS θr0 φr0 n * star (aBS θt0 φt0 m) +
      if Q = 0 then 0
      else ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) *
        ∑ q : Fin Q, cq q * aRIS (θrq q) (φrq q) n * star (aBS (θtq q) (φtq q) m)

theorem bsRisChannelMatrix_def {ιRIS ιBS : Type*} {Q : ℕ}
    (aRIS : ℝ → ℝ → ιRIS → ℂ)
    (aBS : ℝ → ℝ → ιBS → ℂ)
    (c0 : ℂ) (θr0 φr0 θt0 φt0 : ℝ)
    (cq : Fin Q → ℂ) (θrq φrq θtq φtq : Fin Q → ℝ) :
    bsRisChannelMatrix aRIS aBS c0 θr0 φr0 θt0 φt0 cq θrq φrq θtq φtq =
      fun n m =>
        c0 * aRIS θr0 φr0 n * star (aBS θt0 φt0 m) +
          if Q = 0 then 0
          else ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) *
            ∑ q : Fin Q, cq q * aRIS (θrq q) (φrq q) n * star (aBS (θtq q) (φtq q) m) := by
  rfl

theorem bsRisChannelMatrix_apply {ιRIS ιBS : Type*} {Q : ℕ}
    (aRIS : ℝ → ℝ → ιRIS → ℂ)
    (aBS : ℝ → ℝ → ιBS → ℂ)
    (c0 : ℂ) (θr0 φr0 θt0 φt0 : ℝ)
    (cq : Fin Q → ℂ) (θrq φrq θtq φtq : Fin Q → ℝ) (n : ιRIS) (m : ιBS) :
    bsRisChannelMatrix aRIS aBS c0 θr0 φr0 θt0 φt0 cq θrq φrq θtq φtq n m =
      c0 * aRIS θr0 φr0 n * star (aBS θt0 φt0 m) +
        if Q = 0 then 0
        else ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) *
          ∑ q : Fin Q, cq q * aRIS (θrq q) (φrq q) n * star (aBS (θtq q) (φtq q) m) := by
  rfl

/-! ## Section II-C: Effective Channel and Sum Rate Maximization -/

/-- Combined end-to-end physical channel vector
$\mathbf{h}_k^{\mathrm{tot}} = \mathbf{h}_{k,0} +
\sum_{j=1}^J \mathbf{h}_{k,j}\mathbf{\Sigma}_j\mathbf{G}_j \in \mathbb{C}^{1 \times LM}$
from the BS antenna elements to user $k$ prior to analog beamforming (Section II-C, line 249). -/
def combinedChannelVec {ιBS : Type*} {J N : ℕ}
    (hk0 : ιBS → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) ιBS ℂ) : ιBS → ℂ :=
  fun m =>
    hk0 m + ∑ j : Fin J, ∑ n₁ : Fin N, ∑ n₂ : Fin N, hk j n₁ * Sigmaj j n₁ n₂ * Gj j n₂ m

theorem combinedChannelVec_apply {ιBS : Type*} {J N : ℕ}
    (hk0 : ιBS → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) ιBS ℂ) (m : ιBS) :
    combinedChannelVec hk0 hk Sigmaj Gj m =
      hk0 m + ∑ j : Fin J, ∑ n₁ : Fin N, ∑ n₂ : Fin N, hk j n₁ * Sigmaj j n₁ n₂ * Gj j n₂ m := by
  rfl

/-- The received signal in equation (4) equals the inner product of the combined channel vector
$\mathbf{h}_k^{\mathrm{tot}}$ with the transmit signal $\mathbf{x}$, plus the noise $z_k$. -/
theorem receivedSignal_eq_sum_combinedChannelVec {ιBS : Type*} [Fintype ιBS] {J N : ℕ}
    (hk0 : ιBS → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) ιBS ℂ)
    (x : ιBS → ℂ)
    (zk : ℂ) :
    receivedSignal hk0 hk Sigmaj Gj x zk =
      (∑ m : ιBS, combinedChannelVec hk0 hk Sigmaj Gj m * x m) + zk := by
  rw [receivedSignal_def]
  congr 1
  simp_rw [combinedChannelVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

/-- Equation (10) (`\label{eq:effective_ch}`, Section II-C, lines 248–252): The effective channel
vector $\mathbf{w}_k =
(\mathbf{h}_{k,0} + \sum_{j=1}^J \mathbf{h}_{k,j}\mathbf{\Sigma}_j\mathbf{G}_j)\mathbf{F}_A
\in \mathbb{C}^{1 \times L}$ of user $k$, incorporating analog beamforming at the BS and
reflection processing at the $J$ RISs. -/
def effectiveChannelVec {ιBS : Type*} [Fintype ιBS] {J N L : ℕ}
    (hk0 : ιBS → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) ιBS ℂ)
    (FA : Matrix ιBS (Fin L) ℂ) : Fin L → ℂ :=
  fun l => ∑ m : ιBS, combinedChannelVec hk0 hk Sigmaj Gj m * FA m l

theorem effectiveChannelVec_apply {ιBS : Type*} [Fintype ιBS] {J N L : ℕ}
    (hk0 : ιBS → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) ιBS ℂ)
    (FA : Matrix ιBS (Fin L) ℂ) (l : Fin L) :
    effectiveChannelVec hk0 hk Sigmaj Gj FA l =
      ∑ m : ιBS, combinedChannelVec hk0 hk Sigmaj Gj m * FA m l := by
  rfl

/-- Inner product $\mathbf{w}_k \mathbf{f}_{D,j} = \sum_{l=1}^L w_{k,l} f_{D,j,l}$ between the
$1 \times L$ effective channel row vector $\mathbf{w}_k$ of user $k$ and the $L \times 1$ digital
beamforming column vector $\mathbf{f}_{D,j}$ of user $j$. -/
def effectiveBeamGain {L : ℕ} (wk : Fin L → ℂ) (fDj : Fin L → ℂ) : ℂ :=
  ∑ l : Fin L, wk l * fDj l

theorem effectiveBeamGain_def {L : ℕ} (wk : Fin L → ℂ) (fDj : Fin L → ℂ) :
    effectiveBeamGain wk fDj = ∑ l : Fin L, wk l * fDj l := by
  rfl

/-- Equation (11) (`\label{eq:12}`, Section II-C, lines 253–256): Under the transmit signal
$\mathbf{x} = \mathbf{F}_A \mathbf{F}_D \mathbf{s}$, the received signal $y_k$ at user $k$
in equation (4) is algebraically identical to
$y_k = \mathbf{w}_k \mathbf{F}_D \mathbf{s} + z_k
     = \sum_{j=1}^K (\mathbf{w}_k \mathbf{f}_{D,j}) s_j + z_k$. -/
theorem receivedSignal_eq_effectiveChannel {L M K J N : ℕ}
    (hk0 : Fin L × Fin M → ℂ)
    (hk : Fin J → Fin N → ℂ)
    (Sigmaj : Fin J → Matrix (Fin N) (Fin N) ℂ)
    (Gj : Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (FA : Matrix (Fin L × Fin M) (Fin L) ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (s : Fin K → ℂ)
    (zk : ℂ) :
    receivedSignal hk0 hk Sigmaj Gj (transmitSignal FA FD s) zk =
      (∑ j : Fin K,
        effectiveBeamGain (effectiveChannelVec hk0 hk Sigmaj Gj FA)
          (fun l => FD l j) * s j) + zk := by
  rw [receivedSignal_eq_sum_combinedChannelVec]
  congr 1
  simp only [transmitSignal_apply, effectiveBeamGain_def, effectiveChannelVec_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]
  set htot := combinedChannelVec hk0 hk Sigmaj Gj
  calc
    (∑ m : Fin L × Fin M, htot m * ∑ j : Fin K, (∑ l : Fin L, FA m l * FD l j) * s j)
      = ∑ j : Fin K, ∑ l : Fin L, ∑ m : Fin L × Fin M, htot m * FA m l * FD l j * s j := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro m _
        ring
    _ = ∑ j : Fin K, (∑ l : Fin L, (∑ m : Fin L × Fin M, htot m * FA m l) * FD l j) * s j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_mul, Finset.sum_mul]

/-- Signal-to-interference-plus-noise ratio (SINR) of user $k$ inside equation (12)
(`\label{eq:16}`, Section II-C, line 259):
$$\mathrm{SINR}_k =
  \frac{(P / K) \|\mathbf{w}_k \mathbf{f}_{D,k}\|^2}
       {(P / K) \sum_{j = 1, j \neq k}^K \|\mathbf{w}_k \mathbf{f}_{D,j}\|^2 + N_0}.$$ -/
noncomputable def userSINR {L K : ℕ}
    (P N0 : ℝ)
    (w : Fin K → Fin L → ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (k : Fin K) : ℝ :=
  let pk := P / (K : ℝ)
  let sig := pk * ‖effectiveBeamGain (w k) (fun l => FD l k)‖ ^ 2
  let interf := pk * ∑ j ∈ Finset.univ.erase k,
    ‖effectiveBeamGain (w k) (fun l => FD l j)‖ ^ 2
  sig / (interf + N0)

theorem userSINR_def {L K : ℕ}
    (P N0 : ℝ)
    (w : Fin K → Fin L → ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ)
    (k : Fin K) :
    userSINR P N0 w FD k =
      ((P / (K : ℝ)) * ‖effectiveBeamGain (w k) (fun l => FD l k)‖ ^ 2) /
        ((P / (K : ℝ)) * (∑ j ∈ Finset.univ.erase k,
          ‖effectiveBeamGain (w k) (fun l => FD l j)‖ ^ 2) + N0) := by
  rfl

/-- Equation (12) (`\label{eq:16}`, Section II-C, lines 257–260): The achievable sum rate of $K$
users,
$$R_{\mathrm{sum}} = \sum_{k=1}^K \log\!\left(
  1 + \frac{(P / K)\|\mathbf{w}_k \mathbf{f}_{D,k}\|^2}
           {(P / K)\sum_{j=1, j \neq k}^K \|\mathbf{w}_k \mathbf{f}_{D,j}\|^2 + N_0}
\right).$$ -/
noncomputable def achievableSumRate {L K : ℕ}
    (P N0 : ℝ)
    (w : Fin K → Fin L → ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + userSINR P N0 w FD k)

theorem achievableSumRate_def {L K : ℕ}
    (P N0 : ℝ)
    (w : Fin K → Fin L → ℂ)
    (FD : Matrix (Fin L) (Fin K) ℂ) :
    achievableSumRate P N0 w FD = ∑ k : Fin K, Real.log (1 + userSINR P N0 w FD k) := by
  rfl

/-- The SINR of every user $k$ is nonnegative whenever $P \ge 0$ and $N_0 > 0$. -/
theorem userSINR_nonneg {L K : ℕ} (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (w : Fin K → Fin L → ℂ) (FD : Matrix (Fin L) (Fin K) ℂ) (k : Fin K) :
    0 ≤ userSINR P N0 w FD k := by
  rw [userSINR_def]
  have hpk : 0 ≤ P / (K : ℝ) := div_nonneg hP (Nat.cast_nonneg K)
  have hsig : 0 ≤ P / (K : ℝ) * ‖effectiveBeamGain (w k) (fun l => FD l k)‖ ^ 2 :=
    mul_nonneg hpk (sq_nonneg _)
  have hinterf :
      0 ≤ P / (K : ℝ) * ∑ j ∈ Finset.univ.erase k,
        ‖effectiveBeamGain (w k) (fun l => FD l j)‖ ^ 2 :=
    mul_nonneg hpk (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact div_nonneg hsig (by linarith)

/-- The achievable sum rate $R_{\mathrm{sum}}$ is nonnegative whenever $P \ge 0$ and $N_0 > 0$. -/
theorem achievableSumRate_nonneg {L K : ℕ} (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (w : Fin K → Fin L → ℂ) (FD : Matrix (Fin L) (Fin K) ℂ) :
    0 ≤ achievableSumRate P N0 w FD := by
  rw [achievableSumRate_def]
  apply Finset.sum_nonneg
  intro k _
  apply Real.log_nonneg
  linarith [userSINR_nonneg P N0 hP hN0 w FD k]

/-- Achievable sum rate $R_{\mathrm{sum}}(\mathbf{F}_A, \mathbf{F}_D, \{\mathbf{\Sigma}_j\})$
evaluated directly at a real-time beamforming configuration `cfg : BeamformingConfig L M K J N`
via `analogBeamformingMatrix`, `risReflectionMatrix`, `effectiveChannelVec`, and
`achievableSumRate` (Section II-C, eqs. 10–13). -/
noncomputable def configSumRate {L M K J N : ℕ}
    (P N0 : ℝ)
    (hk0 : Fin K → Fin L × Fin M → ℂ)
    (hk : Fin K → Fin J → Fin N → ℂ)
    (Gj : Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (cfg : BeamformingConfig L M K J N) : ℝ :=
  achievableSumRate P N0
    (fun k =>
      effectiveChannelVec (hk0 k) (hk k)
        (fun j => risReflectionMatrix (cfg.risPhase j)) Gj
        (analogBeamformingMatrix (fun l => subarrayAnalogVec (cfg.analogPhase l))))
    cfg.digitalMatrix

theorem configSumRate_def {L M K J N : ℕ}
    (P N0 : ℝ)
    (hk0 : Fin K → Fin L × Fin M → ℂ)
    (hk : Fin K → Fin J → Fin N → ℂ)
    (Gj : Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (cfg : BeamformingConfig L M K J N) :
    configSumRate P N0 hk0 hk Gj cfg =
      achievableSumRate P N0
        (fun k =>
          effectiveChannelVec (hk0 k) (hk k)
            (fun j => risReflectionMatrix (cfg.risPhase j)) Gj
            (analogBeamformingMatrix (fun l => subarrayAnalogVec (cfg.analogPhase l))))
        cfg.digitalMatrix := by
  rfl

/-- The configuration sum rate is nonnegative whenever $P \ge 0$ and $N_0 > 0$. -/
theorem configSumRate_nonneg {L M K J N : ℕ}
    (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (hk0 : Fin K → Fin L × Fin M → ℂ)
    (hk : Fin K → Fin J → Fin N → ℂ)
    (Gj : Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (cfg : BeamformingConfig L M K J N) :
    0 ≤ configSumRate P N0 hk0 hk Gj cfg :=
  achievableSumRate_nonneg P N0 hP hN0 _ _

/-- Anti-vacuity witness for the real-time beamforming optimization in equation (13):
for every choice of system dimensions $(L, M, K, J, N)$, the feasible beamforming set
`{cfg | cfg.IsFeasible}` is nonempty (witnessed by zero digital matrix and zero phases). -/
theorem exists_feasible_beamformingConfig (L M K J N : ℕ) :
    ∃ cfg : BeamformingConfig L M K J N, cfg.IsFeasible := by
  refine ⟨⟨fun _ _ => 0, 0, fun _ _ => 0⟩, ?_⟩
  rw [BeamformingConfig.isFeasible_iff, frobeniusNormSq_def]
  simp

/-- Boundedness above (totalization guard) for the real-time beamforming supremum in
`realTimeMaxSumRate` (Section II-C, eq. 13): whenever $P \ge 0$ and $N_0 > 0$, the set of
achievable sum rates over all feasible configurations `cfg : BeamformingConfig L M K J N`
with $\|\mathbf{F}_D\|_F^2 \le K$ is bounded above, so the real supremum `sSup` is
non-degenerate. -/
theorem bddAbove_configSumRate {L M K J N : ℕ}
    (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (hk0 : Fin K → Fin L × Fin M → ℂ)
    (hk : Fin K → Fin J → Fin N → ℂ)
    (Gj : Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ) :
    BddAbove ((fun cfg => configSumRate P N0 hk0 hk Gj cfg) ''
      {cfg : BeamformingConfig L M K J N | cfg.IsFeasible}) := by
  let Ch : Fin K → Fin L × Fin M → ℝ := fun k lm =>
    ‖hk0 k lm‖ + ∑ j : Fin J, ∑ n₁ : Fin N, ∑ n₂ : Fin N, ‖hk k j n₁‖ * ‖Gj j n₂ lm‖
  let Cw : Fin K → ℝ := fun k => ∑ lm : Fin L × Fin M, Ch k lm
  let Cg : Fin K → ℝ := fun k => (L : ℝ) * (Cw k * Real.sqrt (K : ℝ))
  let B : Fin K → ℝ := fun k => ((P / (K : ℝ)) * (Cg k) ^ 2) / N0
  refine ⟨∑ k : Fin K, Real.log (1 + B k), ?_⟩
  rintro _ ⟨cfg, hfeas, rfl⟩
  rw [Set.mem_ofPred_eq, BeamformingConfig.isFeasible_iff] at hfeas
  have hpk : 0 ≤ P / (K : ℝ) := div_nonneg hP (Nat.cast_nonneg K)
  have hCh_nonneg : ∀ k lm, 0 ≤ Ch k lm := fun k lm =>
    add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hCw_nonneg : ∀ k, 0 ≤ Cw k := fun k =>
    Finset.sum_nonneg fun lm _ => hCh_nonneg k lm
  have hSigma_le : ∀ (j : Fin J) (n₁ n₂ : Fin N),
      ‖risReflectionMatrix (cfg.risPhase j) n₁ n₂‖ ≤ 1 := by
    intro j n₁ n₂
    rw [risReflectionMatrix_apply]
    split_ifs
    · rw [norm_cexp]
    · simp
  have hFA_le : ∀ (lm : Fin L × Fin M) (l' : Fin L),
      ‖analogBeamformingMatrix (fun l => subarrayAnalogVec (cfg.analogPhase l)) lm l'‖ ≤ 1 := by
    intro lm l'
    rw [analogBeamformingMatrix_apply]
    split_ifs
    · rw [subarrayAnalogVec_apply, norm_mul, norm_cexp, mul_one, Complex.norm_real]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lm.2.isLt)
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        simpa using Real.sqrt_le_sqrt hM1
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hsqrt1 (by positivity)
    · simp
  have hFD_le : ∀ (l : Fin L) (k : Fin K), ‖cfg.digitalMatrix l k‖ ≤ Real.sqrt (K : ℝ) := by
    intro l k
    have hsq : ‖cfg.digitalMatrix l k‖ ^ 2 ≤ (K : ℝ) := by
      have h1 : ‖cfg.digitalMatrix l k‖ ^ 2 ≤ ∑ k' : Fin K, ‖cfg.digitalMatrix l k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun k' => ‖cfg.digitalMatrix l k'‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 : (∑ k' : Fin K, ‖cfg.digitalMatrix l k'‖ ^ 2) ≤
          ∑ l' : Fin L, ∑ k' : Fin K, ‖cfg.digitalMatrix l' k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun l' => ∑ k' : Fin K, ‖cfg.digitalMatrix l' k'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l)
      exact h1.trans (h2.trans (by rwa [← frobeniusNormSq_def]))
    calc ‖cfg.digitalMatrix l k‖
      _ = Real.sqrt (‖cfg.digitalMatrix l k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hsq
  set FA := analogBeamformingMatrix (fun l => subarrayAnalogVec (cfg.analogPhase l))
  set Sig := fun j => risReflectionMatrix (cfg.risPhase j)
  set w : Fin K → Fin L → ℂ := fun k => effectiveChannelVec (hk0 k) (hk k) Sig Gj FA
  have hcomb_le : ∀ k lm, ‖combinedChannelVec (hk0 k) (hk k) Sig Gj lm‖ ≤ Ch k lm := by
    intro k lm
    rw [combinedChannelVec_apply]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
    rw [norm_mul, norm_mul]
    have h1 : ‖hk k j n₁‖ * ‖Sig j n₁ n₂‖ ≤ ‖hk k j n₁‖ * 1 :=
      mul_le_mul_of_nonneg_left (hSigma_le j n₁ n₂) (norm_nonneg _)
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hw_le : ∀ k l, ‖w k l‖ ≤ Cw k := by
    intro k l
    change ‖effectiveChannelVec (hk0 k) (hk k) Sig Gj FA l‖ ≤ Cw k
    rw [effectiveChannelVec_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lm _ => ?_)
    rw [norm_mul]
    calc ‖combinedChannelVec (hk0 k) (hk k) Sig Gj lm‖ * ‖FA lm l‖
      _ ≤ Ch k lm * 1 := mul_le_mul (hcomb_le k lm) (hFA_le lm l) (norm_nonneg _) (hCh_nonneg k lm)
      _ = Ch k lm := mul_one _
  have hgain_le : ∀ k, ‖effectiveBeamGain (w k) (fun l => cfg.digitalMatrix l k)‖ ≤ Cg k := by
    intro k
    rw [effectiveBeamGain_def]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l : Fin L, ‖w k l * cfg.digitalMatrix l k‖
      _ ≤ ∑ _l : Fin L, Cw k * Real.sqrt (K : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul (hw_le k l) (hFD_le l k) (norm_nonneg _) (hCw_nonneg k)
      _ = Cg k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only
  rw [configSumRate_def, achievableSumRate_def]
  apply Finset.sum_le_sum
  intro k _
  have hsinr_nonneg : 0 ≤ userSINR P N0 w cfg.digitalMatrix k :=
    userSINR_nonneg P N0 hP hN0 w cfg.digitalMatrix k
  have hsinr_le : userSINR P N0 w cfg.digitalMatrix k ≤ B k := by
    rw [userSINR_def]
    have hinterf : 0 ≤ (P / (K : ℝ)) * ∑ j ∈ Finset.univ.erase k,
        ‖effectiveBeamGain (w k) (fun l => cfg.digitalMatrix l j)‖ ^ 2 :=
      mul_nonneg hpk (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnum_le : (P / (K : ℝ)) * ‖effectiveBeamGain (w k) (fun l => cfg.digitalMatrix l k)‖ ^ 2 ≤
        (P / (K : ℝ)) * (Cg k) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hpk
      exact pow_le_pow_left₀ (norm_nonneg _) (hgain_le k) 2
    calc ((P / (K : ℝ)) * ‖effectiveBeamGain (w k) (fun l => cfg.digitalMatrix l k)‖ ^ 2) /
          ((P / (K : ℝ)) * (∑ j ∈ Finset.univ.erase k,
            ‖effectiveBeamGain (w k) (fun l => cfg.digitalMatrix l j)‖ ^ 2) + N0)
      _ ≤ ((P / (K : ℝ)) * ‖effectiveBeamGain (w k) (fun l => cfg.digitalMatrix l k)‖ ^ 2) / N0 :=
        div_le_div_of_nonneg_left (mul_nonneg hpk (sq_nonneg _)) hN0 (by linarith)
      _ ≤ B k := div_le_div_of_nonneg_right hnum_le (le_of_lt hN0)
  exact Real.log_le_log (by linarith) (by linarith)

/-- Inner real-time beamforming maximization inside equation (13) (`\label{eq:opt_prob}`,
Section II-C, line 265): for a fixed RIS placement $q$ and channel realization $\omega$,
the supremum of $R_{\mathrm{sum}}(\mathbf{F}_A, \mathbf{F}_D, \{\mathbf{\Sigma}_j\}; q, \omega)$
over all feasible configurations `cfg : BeamformingConfig L M K J N` with
$\|\mathbf{F}_D\|_F^2 \le K$. -/
noncomputable def realTimeMaxSumRate {Pos Ω : Type*} {L M K J N : ℕ}
    (P N0 : ℝ)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (q : Pos) (ω : Ω) : ℝ :=
  sSup ((fun cfg => configSumRate P N0 (hk0 q ω) (hk q ω) (Gj q ω) cfg) ''
    {cfg : BeamformingConfig L M K J N | cfg.IsFeasible})

theorem realTimeMaxSumRate_def {Pos Ω : Type*} {L M K J N : ℕ}
    (P N0 : ℝ)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (q : Pos) (ω : Ω) :
    realTimeMaxSumRate P N0 hk0 hk Gj q ω =
      sSup ((fun cfg => configSumRate P N0 (hk0 q ω) (hk q ω) (Gj q ω) cfg) ''
        {cfg : BeamformingConfig L M K J N | cfg.IsFeasible}) := by
  rfl

/-- The inner real-time optimal sum rate is nonnegative whenever $P \ge 0$ and $N_0 > 0$. -/
theorem realTimeMaxSumRate_nonneg {Pos Ω : Type*} {L M K J N : ℕ}
    (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (q : Pos) (ω : Ω) :
    0 ≤ realTimeMaxSumRate P N0 hk0 hk Gj q ω := by
  rw [realTimeMaxSumRate_def]
  apply Real.sSup_nonneg
  rintro _ ⟨cfg, _, rfl⟩
  exact configSumRate_nonneg P N0 hP hN0 _ _ _ cfg

/-- Outer Bochner expectation $E_\omega[\max_{\mathbf{F}_A, \mathbf{F}_D, \{\mathbf{\Sigma}_j\}}
R_{\mathrm{sum}}(\mathbf{F}_A, \mathbf{F}_D, \{\mathbf{\Sigma}_j\}; q, \omega)]$ of the
real-time optimal sum rate in equation (13) (`\label{eq:opt_prob}`, Section II-C, lines 264–267)
with respect to the user-position and channel measure $\mu$. -/
noncomputable def expectedRealTimeMaxSumRate {Pos Ω : Type*} [MeasurableSpace Ω]
    {L M K J N : ℕ}
    (μ : Measure Ω)
    (P N0 : ℝ)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (q : Pos) : ℝ :=
  ∫ ω, realTimeMaxSumRate P N0 hk0 hk Gj q ω ∂μ

theorem expectedRealTimeMaxSumRate_def {Pos Ω : Type*} [MeasurableSpace Ω]
    {L M K J N : ℕ}
    (μ : Measure Ω)
    (P N0 : ℝ)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (q : Pos) :
    expectedRealTimeMaxSumRate μ P N0 hk0 hk Gj q =
      ∫ ω, realTimeMaxSumRate P N0 hk0 hk Gj q ω ∂μ := by
  rfl

/-- The expected real-time optimal sum rate is nonnegative whenever $P \ge 0$ and $N_0 > 0$. -/
theorem expectedRealTimeMaxSumRate_nonneg {Pos Ω : Type*} [MeasurableSpace Ω]
    {L M K J N : ℕ}
    (μ : Measure Ω)
    (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (q : Pos) :
    0 ≤ expectedRealTimeMaxSumRate μ P N0 hk0 hk Gj q := by
  rw [expectedRealTimeMaxSumRate_def]
  exact integral_nonneg fun ω => realTimeMaxSumRate_nonneg P N0 hP hN0 hk0 hk Gj q ω

/-- Equation (13) (`\label{eq:opt_prob}`, Section II-C, lines 264–267):
Two-stage RIS placement and real-time hybrid beamforming sum-rate maximization:
$\mathbf{q}^*$ maximizes the Bochner expected real-time optimal sum rate
$E_\omega[\max_{\mathbf{F}_A,\mathbf{F}_D,\{\mathbf{\Sigma}_j\}} R_{\mathrm{sum}}]$ over all
feasible RIS placements $q \in \mathcal{P}$ under measure $\mu$. -/
def IsTwoStageOptimalPlacement {Pos Ω : Type*} [MeasurableSpace Ω]
    {L M K J N : ℕ}
    (μ : Measure Ω)
    (placements : Set Pos)
    (P N0 : ℝ)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (qStar : Pos) : Prop :=
  qStar ∈ placements ∧
    ∀ q ∈ placements,
      expectedRealTimeMaxSumRate μ P N0 hk0 hk Gj q ≤
        expectedRealTimeMaxSumRate μ P N0 hk0 hk Gj qStar

theorem isTwoStageOptimalPlacement_iff {Pos Ω : Type*} [MeasurableSpace Ω]
    {L M K J N : ℕ}
    (μ : Measure Ω)
    (placements : Set Pos)
    (P N0 : ℝ)
    (hk0 : Pos → Ω → Fin K → Fin L × Fin M → ℂ)
    (hk : Pos → Ω → Fin K → Fin J → Fin N → ℂ)
    (Gj : Pos → Ω → Fin J → Matrix (Fin N) (Fin L × Fin M) ℂ)
    (qStar : Pos) :
    IsTwoStageOptimalPlacement μ placements P N0 hk0 hk Gj qStar ↔
      qStar ∈ placements ∧
        ∀ q ∈ placements,
          expectedRealTimeMaxSumRate μ P N0 hk0 hk Gj q ≤
            expectedRealTimeMaxSumRate μ P N0 hk0 hk Gj qStar := by
  rfl

end Papers.arxiv_2303_11763
