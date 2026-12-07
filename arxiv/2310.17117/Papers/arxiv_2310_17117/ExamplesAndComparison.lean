module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghua Duan, Chun Liu, and Xingye Yue,
   "The Cumulative Distribution Function Based Method for Random Drift Model",
   arXiv:2310.17117 (CDF20231015.tex), https://arxiv.org/abs/2310.17117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.PDE.KimuraDrift.Basic
public import Papers.arxiv_2310_17117.RevisedScheme

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Numerical Examples and Comparison Between Revised and Standard Finite Differences

Formalization of Sections 4 and 5 of Duan, Liu, and Yue (`CDF20231015.tex`, `arXiv:2310.17117v1`):
discrete error metrics and boundary fixation errors; initial uniform/Gaussian CDFs and pure-drift
conservation (Examples 1–2); natural selection $\theta$-moment, integration by parts, discrete
trapezoidal weights, and unweighted expectation non-conservation (Example 3); Muller's ratchet exact
steady state via Taussky's theorem (Example 4); two-way mutation recovered PDF and power-law
exponent (Example 5); and the standard finite-difference scheme `sFDM` (Eq. (5.1)) with
M-matrix/stability/positivity properties, exact residual discrepancies `\Lambda_1` and
`\Lambda_{K-1}`, pure-drift expectation non-conservation, and strict monotonicity of steady states
(showing `sFDM` fails to capture constant interior fixation plateaus).

## Main declarations

- `Papers.arxiv_2310_17117.discreteL2Error`, `discreteLInfError`, `fixationErrorLeft`,
  `fixationErrorRight`.
- `Papers.arxiv_2310_17117.gaussianPdf`, `uniformInitCdf`, `gaussianInitCdf`,
  `discreteExpectation_rFdmIter_pureDrift_uniform`,
  `discreteExpectation_rFdmIter_pureDrift_gaussian`.
- `Papers.arxiv_2310_17117.selectionThetaFun`, `selectionMoment`,
  `selectionMoment_eq_one_sub_integral`, `discreteThetaDenom`, `discreteThetaExpectation`,
  `discreteThetaExpectation_mem_Icc`, `selection_not_conserves_discreteExpectation_witness`.
- `Papers.arxiv_2310_17117.rFdmStep_mullerRatchet_eq_self_iff`,
  `mullerRatchet_steady_fixationError`, `recoveredPdfTwoWay`, `boundaryPowerLawExponent`,
  `boundaryPowerLawExponent_eq_of_powerLaw`.
- `Papers.arxiv_2310_17117.sFdmDiffCoeff`, `sFdmResidual`, `sFdmEquation`, `sFdmStepMatrix`,
  `sFdmStep`, `sFdmIter`, `isZMatrix_sFdmStepMatrix`, `isStrictlyRowDiagDominant_sFdmStepMatrix`,
  `isPMatrix_sFdmStepMatrix`, `isNonsingularMMatrix_sFdmStepMatrix`, `isMonotone_sFdmStepMatrix`,
  `norm_sFdmIter_le`, `sFdmIter_nonneg`, `sFdmIter_mem_Icc`, `discreteTotalProb_sFdmIter`,
  `sFdmResidual_sub_rFdmResidual_interior`, `sFdmResidual_sub_rFdmResidual_one`,
  `sFdmResidual_sub_rFdmResidual_pred`, `discreteExpectation_sFdmStep_pureDrift_sub`,
  `sFdm_concrete_three_pureDrift_not_conserves_expectation`,
  `sFdmStep_pureDrift_steady_flux_const`, `strictMono_of_sFdmStep_pureDrift_eq_self`.

## Source correspondence

- `CDF20231015.tex`:
  - Section 4 (lines 794–869): Eq. (4.1)–(4.2), (4.3)–(4.4), Examples 1–2 (Eq. (4.5)).
  - Section 4.1 (lines 859–1055): Example 3 (`selectionThetaFun`,
    `selectionMoment`, `discreteThetaDenom`, `discreteThetaExpectation`).
  - Section 4.2 (lines 1057–1250): Examples 4–5
    (`rFdmStep_mullerRatchet_eq_self_iff`, Eq. (4.8), `boundaryPowerLawExponent`).
  - Section 5 (lines 1352–1444): Eq. (5.1) (`sFDM`), `Λ_1`, `Λ_{K-1}`,
    pure-drift expectation non-conservation, and `StrictMono` steady-state theorem.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2310_17117

section TridiagonalHelper

private def tridiag (b dM dP : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = i then b i.1 + dM i.1 + dP i.1
    else if j.1 + 1 = i.1 then -dM i.1 else if j.1 = i.1 + 1 then -dP i.1 else 0

private lemma sum_tridiag_entry {N : ℕ} (i : Fin N) (a0 : ℝ) (aMinus aPlus : Fin N → ℝ)
    (f : Fin N → ℝ) (hf : ∀ j : Fin N, f j = if j = i then a0 else if j.1 + 1 = i.1 then aMinus j
      else if j.1 = i.1 + 1 then aPlus j else 0) :
    ∑ j : Fin N, f j = a0 + (if h : 0 < i.1 then aMinus ⟨i.1 - 1, by omega⟩ else 0) +
      (if h : i.1 + 1 < N then aPlus ⟨i.1 + 1, h⟩ else 0) := by
  have hpt : ∀ j : Fin N, f j = (if j = i then a0 else 0) +
      (if j.1 + 1 = i.1 then aMinus j else 0) + (if j.1 = i.1 + 1 then aPlus j else 0) := by
    intro j; rw [hf j]
    by_cases h1 : j = i
    · subst h1; simp
    · by_cases h2 : j.1 + 1 = i.1 <;> by_cases h3 : j.1 = i.1 + 1 <;>
        simp [h1, h2, h3, show i.1 + 1 + 1 ≠ i.1 by omega]
  simp_rw [hpt, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin N, (if j = i then a0 else 0) = a0 := by simp
  have s2 : ∑ j : Fin N, (if j.1 + 1 = i.1 then aMinus j else 0) =
      if h : 0 < i.1 then aMinus ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun e ↦ hj (Fin.ext (by dsimp; omega))]
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]
  have s3 : ∑ j : Fin N, (if j.1 = i.1 + 1 then aPlus j else 0) =
      if h : i.1 + 1 < N then aPlus ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
      · simp
      · intro j _ hj; simp [show j.1 ≠ i.1 + 1 from fun e ↦ hj (Fin.ext (by dsimp; omega))]
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ i.1 + 1 by omega]
  rw [s1, s2, s3]

private lemma tridiag_isZMatrix {b dM dP : ℕ → ℝ} {N : ℕ}
    (hdM : ∀ i < N, 0 ≤ dM i) (hdP : ∀ i < N, 0 ≤ dP i) : (tridiag b dM dP N).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  simp only [tridiag, Matrix.of_apply, hij.symm, ↓reduceIte]
  split_ifs <;> [exact neg_nonpos.mpr (hdM i.1 i.isLt);
    exact neg_nonpos.mpr (hdP i.1 i.isLt); exact le_rfl]

private lemma tridiag_mulVec_apply_raw (b dM dP : ℕ → ℝ) (N : ℕ) (F : Fin N → ℝ) (i : Fin N) :
    (tridiag b dM dP N *ᵥ F) i = (b i.1 + dM i.1 + dP i.1) * F i -
      (if h : 0 < i.1 then dM i.1 * F ⟨i.1 - 1, by omega⟩ else 0) -
      (if h : i.1 + 1 < N then dP i.1 * F ⟨i.1 + 1, h⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct, sum_tridiag_entry i ((b i.1 + dM i.1 + dP i.1) * F i)
    (fun j ↦ -dM i.1 * F j) (fun j ↦ -dP i.1 * F j) _ (fun j ↦ by
      simp only [tridiag, Matrix.of_apply]
      by_cases h1 : j = i
      · simp [h1]
      · by_cases h2 : j.1 + 1 = i.1 <;> by_cases h3 : j.1 = i.1 + 1 <;> simp [h1, h2, h3])]
  split_ifs <;> ring

private lemma tridiag_offDiagRowSum_eq {b dM dP : ℕ → ℝ} {N : ℕ}
    (hdM : ∀ i < N, 0 ≤ dM i) (hdP : ∀ i < N, 0 ≤ dP i) (i : Fin N) :
    (tridiag b dM dP N).offDiagRowSum i =
      (if 0 < i.1 then dM i.1 else 0) + (if i.1 + 1 < N then dP i.1 else 0) := by
  rw [Matrix.offDiagRowSum_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ if j = i then (0 : ℝ) else ‖tridiag b dM dP N i j‖) (Finset.mem_univ i)
  simp only [↓reduceIte, zero_add] at hsplit
  have heq : ∑ j ∈ Finset.univ.erase i, ‖tridiag b dM dP N i j‖ =
      ∑ j ∈ Finset.univ.erase i, if j = i then (0 : ℝ) else ‖tridiag b dM dP N i j‖ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [heq, hsplit, sum_tridiag_entry i 0 (fun _ ↦ dM i.1) (fun _ ↦ dP i.1) _ (fun j ↦ by
    by_cases hji : j = i
    · simp [hji]
    · simp only [tridiag, Matrix.of_apply, hji, ↓reduceIte]
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hdM i.1 i.isLt),
        abs_of_nonneg (hdP i.1 i.isLt)]), zero_add]; rfl

end TridiagonalHelper

/-! ### 1. Discrete Error Norms and Boundary Fixation Errors -/

section DiscreteErrors

/-- Discrete $\ell^2$ error $\|e\|_2 = (\sum_{i=k_1}^{k_2} (F_i - F_{e,i})^2 h)^{1/2}$. -/
@[expose]
noncomputable def discreteL2Error (K : ℕ) (k₁ k₂ : Fin (K + 1)) (F Fe : Fin (K + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.Icc k₁ k₂, (F i - Fe i) ^ 2 * gridStep K)
theorem discreteL2Error_def (K : ℕ) (k₁ k₂ : Fin (K + 1)) (F Fe : Fin (K + 1) → ℝ) :
    discreteL2Error K k₁ k₂ F Fe =
      Real.sqrt (∑ i ∈ Finset.Icc k₁ k₂, (F i - Fe i) ^ 2 * gridStep K) := rfl
@[simp, grind =] theorem discreteL2Error_apply (K : ℕ) (k₁ k₂ : Fin (K + 1))
    (F Fe : Fin (K + 1) → ℝ) : discreteL2Error K k₁ k₂ F Fe =
      Real.sqrt (∑ i ∈ Finset.Icc k₁ k₂, (F i - Fe i) ^ 2 * gridStep K) := rfl

/-- Nonnegativity of `discreteL2Error`. -/
theorem discreteL2Error_nonneg (K : ℕ) (k₁ k₂ : Fin (K + 1)) (F Fe : Fin (K + 1) → ℝ) :
    0 ≤ discreteL2Error K k₁ k₂ F Fe := Real.sqrt_nonneg _

/-- When `1 ≤ K`, `discreteL2Error K k₁ k₂ F Fe = 0` iff `F` and `Fe` agree on `Icc k₁ k₂`. -/
theorem discreteL2Error_eq_zero_iff {K : ℕ} (hK : 1 ≤ K) (k₁ k₂ : Fin (K + 1))
    (F Fe : Fin (K + 1) → ℝ) :
    discreteL2Error K k₁ k₂ F Fe = 0 ↔ ∀ i ∈ Finset.Icc k₁ k₂, F i = Fe i := by
  have hh : 0 < gridStep K := gridStep_pos hK
  have hnn : ∀ i ∈ Finset.Icc k₁ k₂, 0 ≤ (F i - Fe i) ^ 2 * gridStep K :=
    fun i _ ↦ mul_nonneg (sq_nonneg _) hh.le
  rw [discreteL2Error_apply, Real.sqrt_eq_zero (Finset.sum_nonneg hnn),
    Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact forall₂_congr fun i _ ↦ by rw [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, or_iff_left hh.ne']

/-- Discrete $\ell^\infty$ error $\|e\|_\infty = \max_{k_1 \le i \le k_2} |F_i - F_{e,i}|$
(`0` when `k₂ < k₁`). -/
@[expose]
noncomputable def discreteLInfError (K : ℕ) (k₁ k₂ : Fin (K + 1)) (F Fe : Fin (K + 1) → ℝ) : ℝ :=
  if h : (Finset.Icc k₁ k₂).Nonempty then (Finset.Icc k₁ k₂).sup' h (fun i ↦ |F i - Fe i|) else 0
theorem discreteLInfError_def (K : ℕ) (k₁ k₂ : Fin (K + 1)) (F Fe : Fin (K + 1) → ℝ) :
    discreteLInfError K k₁ k₂ F Fe = if h : (Finset.Icc k₁ k₂).Nonempty then
      (Finset.Icc k₁ k₂).sup' h (fun i ↦ |F i - Fe i|) else 0 := rfl

/-- Evaluation of `discreteLInfError` when `k₁ ≤ k₂`. -/
theorem discreteLInfError_of_le {K : ℕ} {k₁ k₂ : Fin (K + 1)} (hk : k₁ ≤ k₂)
    (F Fe : Fin (K + 1) → ℝ) : discreteLInfError K k₁ k₂ F Fe =
      (Finset.Icc k₁ k₂).sup' (Finset.nonempty_Icc.mpr hk) (fun i ↦ |F i - Fe i|) := by
  simp [discreteLInfError_def, Finset.nonempty_Icc.mpr hk]

/-- Nonnegativity of `discreteLInfError`. -/
theorem discreteLInfError_nonneg (K : ℕ) (k₁ k₂ : Fin (K + 1)) (F Fe : Fin (K + 1) → ℝ) :
    0 ≤ discreteLInfError K k₁ k₂ F Fe := by
  rw [discreteLInfError_def]; split_ifs with h
  · obtain ⟨i, hi⟩ := h; exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |F j - Fe j|) hi)
  · exact le_rfl

/-- Pointwise bound `|F i - Fe i| ≤ discreteLInfError K k₁ k₂ F Fe` for `i ∈ Icc k₁ k₂`. -/
theorem le_discreteLInfError {K : ℕ} {k₁ k₂ i : Fin (K + 1)} (hi : i ∈ Finset.Icc k₁ k₂)
    (F Fe : Fin (K + 1) → ℝ) : |F i - Fe i| ≤ discreteLInfError K k₁ k₂ F Fe := by
  rw [discreteLInfError_def]; split_ifs with h
  · exact Finset.le_sup' (fun j ↦ |F j - Fe j|) hi
  · exact absurd ⟨i, hi⟩ h

/-- For `0 ≤ c`, `discreteLInfError K k₁ k₂ F Fe ≤ c` iff `|F i - Fe i| ≤ c` on `Icc k₁ k₂`. -/
theorem discreteLInfError_le_iff {K : ℕ} {k₁ k₂ : Fin (K + 1)} {F Fe : Fin (K + 1) → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    discreteLInfError K k₁ k₂ F Fe ≤ c ↔ ∀ i ∈ Finset.Icc k₁ k₂, |F i - Fe i| ≤ c := by
  rw [discreteLInfError_def]; split_ifs with h
  · simp [Finset.sup'_le_iff]
  · simp [hc, Finset.not_nonempty_iff_eq_empty.mp h]

/-- `discreteLInfError K k₁ k₂ F Fe = 0` iff `F` and `Fe` agree on `Icc k₁ k₂`. -/
theorem discreteLInfError_eq_zero_iff (K : ℕ) (k₁ k₂ : Fin (K + 1)) (F Fe : Fin (K + 1) → ℝ) :
    discreteLInfError K k₁ k₂ F Fe = 0 ↔ ∀ i ∈ Finset.Icc k₁ k₂, F i = Fe i := by
  rw [le_antisymm_iff, and_iff_left (discreteLInfError_nonneg K k₁ k₂ F Fe),
    discreteLInfError_le_iff le_rfl]
  exact forall₂_congr fun i _ ↦ by rw [abs_nonpos_iff, sub_eq_zero]

/-- Comparison between `discreteL2Error` and `discreteLInfError` on `Icc k₁ k₂`. -/
theorem discreteL2Error_le_mul_discreteLInfError (K : ℕ) (k₁ k₂ : Fin (K + 1))
    (F Fe : Fin (K + 1) → ℝ) : discreteL2Error K k₁ k₂ F Fe ≤
      Real.sqrt ((Finset.Icc k₁ k₂).card * gridStep K) * discreteLInfError K k₁ k₂ F Fe := by
  have hh : 0 ≤ gridStep K := by rw [gridStep_apply]; positivity
  have hsum : ∑ i ∈ Finset.Icc k₁ k₂, (F i - Fe i) ^ 2 * gridStep K ≤
      ((Finset.Icc k₁ k₂).card * gridStep K) * (discreteLInfError K k₁ k₂ F Fe) ^ 2 := by
    calc ∑ i ∈ Finset.Icc k₁ k₂, (F i - Fe i) ^ 2 * gridStep K
        ≤ ∑ _i ∈ Finset.Icc k₁ k₂, (discreteLInfError K k₁ k₂ F Fe) ^ 2 * gridStep K :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (by
            rw [← sq_abs (F i - Fe i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_discreteLInfError hi F Fe) 2) hh
      _ = ((Finset.Icc k₁ k₂).card * gridStep K) * (discreteLInfError K k₁ k₂ F Fe) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc discreteL2Error K k₁ k₂ F Fe = Real.sqrt (∑ i ∈ Finset.Icc k₁ k₂, (F i - Fe i) ^ 2 *
        gridStep K) := rfl
    _ ≤ Real.sqrt (((Finset.Icc k₁ k₂).card * gridStep K) *
          (discreteLInfError K k₁ k₂ F Fe) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((Finset.Icc k₁ k₂).card * gridStep K) * discreteLInfError K k₁ k₂ F Fe := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (discreteLInfError_nonneg K k₁ k₂ F Fe)]

/-- Left boundary fixation error `e_{left} = |F_1 - F_0 - a^∞|` (`0` if `K = 0`). -/
@[expose]
def fixationErrorLeft (K : ℕ) (F : Fin (K + 1) → ℝ) (aInf : ℝ) : ℝ :=
  if hK : 1 ≤ K then |F ⟨1, by omega⟩ - F 0 - aInf| else 0
theorem fixationErrorLeft_def (K : ℕ) (F : Fin (K + 1) → ℝ) (aInf : ℝ) :
    fixationErrorLeft K F aInf = if hK : 1 ≤ K then |F ⟨1, by omega⟩ - F 0 - aInf| else 0 := rfl
@[simp, grind =] theorem fixationErrorLeft_of_pos {K : ℕ} (hK : 1 ≤ K) (F : Fin (K + 1) → ℝ)
    (aInf : ℝ) : fixationErrorLeft K F aInf = |F ⟨1, by omega⟩ - F 0 - aInf| := by
  simp [fixationErrorLeft_def, hK]

/-- Nonnegativity of `fixationErrorLeft`. -/
theorem fixationErrorLeft_nonneg (K : ℕ) (F : Fin (K + 1) → ℝ) (aInf : ℝ) :
    0 ≤ fixationErrorLeft K F aInf := by by_cases hK : 1 ≤ K <;> simp [fixationErrorLeft_def, hK]

/-- Right boundary fixation error `e_{right} = |F_K - F_{K-1} - b^∞|` (`0` if `K = 0`). -/
@[expose]
def fixationErrorRight (K : ℕ) (F : Fin (K + 1) → ℝ) (bInf : ℝ) : ℝ :=
  if hK : 1 ≤ K then |F (Fin.last K) - F ⟨K - 1, by omega⟩ - bInf| else 0
theorem fixationErrorRight_def (K : ℕ) (F : Fin (K + 1) → ℝ) (bInf : ℝ) :
    fixationErrorRight K F bInf =
      if hK : 1 ≤ K then |F (Fin.last K) - F ⟨K - 1, by omega⟩ - bInf| else 0 := rfl
@[simp, grind =] theorem fixationErrorRight_of_pos {K : ℕ} (hK : 1 ≤ K) (F : Fin (K + 1) → ℝ)
    (bInf : ℝ) : fixationErrorRight K F bInf = |F (Fin.last K) - F ⟨K - 1, by omega⟩ - bInf| := by
  simp [fixationErrorRight_def, hK]

/-- Nonnegativity of `fixationErrorRight`. -/
theorem fixationErrorRight_nonneg (K : ℕ) (F : Fin (K + 1) → ℝ) (bInf : ℝ) :
    0 ≤ fixationErrorRight K F bInf := by by_cases hK : 1 ≤ K <;> simp [fixationErrorRight_def, hK]

/-- Equality of left and right fixation errors when `F 0 = 0`, `F K = 1`, `aInf + bInf = 1`, and
`F_1 = F_{K-1}`. -/
theorem fixationErrorLeft_eq_fixationErrorRight_of_interior_eq {K : ℕ} (hK : 2 ≤ K)
    {F : Fin (K + 1) → ℝ} (hF0 : F 0 = 0) (hFK : F (Fin.last K) = 1) {aInf bInf : ℝ}
    (hab : aInf + bInf = 1) (heq : F ⟨1, by omega⟩ = F ⟨K - 1, by omega⟩) :
    fixationErrorLeft K F aInf = fixationErrorRight K F bInf := by
  rw [fixationErrorLeft_of_pos (by omega), fixationErrorRight_of_pos (by omega),
    hF0, hFK, ← heq, show bInf = 1 - aInf by linarith, sub_zero,
    show 1 - F ⟨1, by omega⟩ - (1 - aInf) = -(F ⟨1, by omega⟩ - aInf) by ring, abs_neg]

end DiscreteErrors

/-! ### 2. Examples 1 & 2: Initial Distributions and Pure-Drift Expectation Conservation -/

section ExamplesOneTwo

/-- Gaussian initial density (Eq. (4.5)): `(√(2π) σ)⁻¹ exp(-(x - x₀)² / (2σ²))`. -/
@[expose]
noncomputable def gaussianPdf (σ x₀ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - x₀) ^ 2 / (2 * σ ^ 2)))
theorem gaussianPdf_def (σ x₀ x : ℝ) : gaussianPdf σ x₀ x =
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - x₀) ^ 2 / (2 * σ ^ 2))) := rfl
@[simp, grind =] theorem gaussianPdf_apply (σ x₀ x : ℝ) : gaussianPdf σ x₀ x =
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - x₀) ^ 2 / (2 * σ ^ 2))) := rfl

/-- Strict positivity of `gaussianPdf σ x₀ x` whenever `0 < σ`. -/
theorem gaussianPdf_pos {σ : ℝ} (hσ : 0 < σ) (x₀ x : ℝ) : 0 < gaussianPdf σ x₀ x := by
  rw [gaussianPdf_apply]
  exact mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) hσ))
    (Real.exp_pos _)

/-- Nonnegativity of `gaussianPdf σ x₀ x` whenever `0 ≤ σ`. -/
theorem gaussianPdf_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (x₀ x : ℝ) : 0 ≤ gaussianPdf σ x₀ x := by
  rw [gaussianPdf_apply]; positivity

/-- Continuity of `gaussianPdf σ x₀` in `x`. -/
theorem continuous_gaussianPdf (σ x₀ : ℝ) : Continuous (gaussianPdf σ x₀) := by
  rw [show gaussianPdf σ x₀ = fun x ↦
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - x₀) ^ 2 / (2 * σ ^ 2))) from
    funext (gaussianPdf_apply σ x₀)]
  fun_prop

/-- Initial grid CDF induced by `f₀(x) = 1`: `F₀ i = ∫₀^{x_i} 1 ds = gridPoint K i.1`. -/
@[expose]
noncomputable def uniformInitCdf (K : ℕ) (i : Fin (K + 1)) : ℝ := gridPoint K i.1
theorem uniformInitCdf_def (K : ℕ) (i : Fin (K + 1)) :
    uniformInitCdf K i = gridPoint K i.1 := rfl
@[simp, grind =] theorem uniformInitCdf_apply (K : ℕ) (i : Fin (K + 1)) :
    uniformInitCdf K i = gridPoint K i.1 := rfl

private lemma sum_range_nat_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- The trapezoidal discrete expectation of `uniformInitCdf K` equals `1 / 2` for `1 ≤ K`. -/
theorem discreteExpectation_uniformInitCdf {K : ℕ} (hK : 1 ≤ K) :
    discreteExpectation K (uniformInitCdf K) = 1 / 2 := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  rw [discreteExpectation_apply]
  simp only [uniformInitCdf_apply, gridPoint_apply, gridStep_apply, Fin.val_zero, Fin.val_last,
    Nat.cast_zero, zero_div, mul_zero, sub_zero, div_self hK0, mul_one]
  have hsum : ∑ i : Fin (K + 1),
      (if 0 < i.1 ∧ i.1 < K then (i.1 : ℝ) / K * (1 / K) else 0) = ((K : ℝ) - 1) / (2 * K) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
        if 0 < i ∧ i < K then (i : ℝ) / K * (1 / K) else 0), Finset.sum_range_succ]
    have hcongr : ∑ i ∈ Finset.range K, (if 0 < i ∧ i < K then (i : ℝ) / K * (1 / K) else 0) =
        ∑ i ∈ Finset.range K, (i : ℝ) * (1 / (K : ℝ) ^ 2) := Finset.sum_congr rfl fun i hi ↦ by
      have hiK : i < K := Finset.mem_range.mp hi
      by_cases hi0 : 0 < i
      · simp only [hi0, hiK, and_self, ↓reduceIte]; ring
      · simp [show i = 0 by omega]
    rw [show (if 0 < K ∧ K < K then (K : ℝ) / K * (1 / K) else 0) = 0 by simp, add_zero, hcongr,
      ← Finset.sum_mul, sum_range_nat_cast]; field_simp [hK0]
  rw [hsum]; field_simp [hK0]; ring

/-- Total discrete probability conservation for `rFdmIter` starting from `uniformInitCdf K`. -/
theorem discreteTotalProb_rFdmIter_uniform {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 ≤ τ)
    (M : ℝ → ℝ) (n : ℕ) : discreteTotalProb K (rFdmIter K τ M (uniformInitCdf K) n) = 1 := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  exact discreteTotalProb_rFdmIter K hτ M (by simp [uniformInitCdf_apply, gridPoint_apply])
    (by simp [uniformInitCdf_apply, gridPoint_apply, Fin.last, div_self hK0]) n

/-- Pure-drift expectation conservation for `rFdmIter` starting from `uniformInitCdf K`. -/
theorem discreteExpectation_rFdmIter_pureDrift_uniform {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (n : ℕ) : discreteExpectation K (rFdmIter K τ (fun _ ↦ 0) (uniformInitCdf K) n) = 1 / 2 := by
  rw [discreteExpectation_rFdmIter_pureDrift hK hτ, discreteExpectation_uniformInitCdf hK]

/-- Initial grid CDF induced by `gaussianPdf σ x₀`: `F₀ i = ∫₀^{x_i} gaussianPdf σ x₀`. -/
@[expose]
noncomputable def gaussianInitCdf (K : ℕ) (σ x₀ : ℝ) (i : Fin (K + 1)) : ℝ :=
  ∫ x in (0 : ℝ)..gridPoint K i.1, gaussianPdf σ x₀ x
theorem gaussianInitCdf_def (K : ℕ) (σ x₀ : ℝ) (i : Fin (K + 1)) :
    gaussianInitCdf K σ x₀ i = ∫ x in (0 : ℝ)..gridPoint K i.1, gaussianPdf σ x₀ x := rfl
@[simp, grind =] theorem gaussianInitCdf_apply (K : ℕ) (σ x₀ : ℝ) (i : Fin (K + 1)) :
    gaussianInitCdf K σ x₀ i = ∫ x in (0 : ℝ)..gridPoint K i.1, gaussianPdf σ x₀ x := rfl
/-- Boundary value of `gaussianInitCdf` at `0`. -/
theorem gaussianInitCdf_zero (K : ℕ) (σ x₀ : ℝ) : gaussianInitCdf K σ x₀ 0 = 0 := by
  simp [gaussianInitCdf_apply, gridPoint_apply]

/-- Nonnegativity and monotonicity of `gaussianInitCdf` for `0 ≤ σ`. -/
theorem gaussianInitCdf_mono (K : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (x₀ : ℝ) :
    (∀ i, 0 ≤ gaussianInitCdf K σ x₀ i) ∧
      (∀ i j : Fin (K + 1), i ≤ j → gaussianInitCdf K σ x₀ i ≤ gaussianInitCdf K σ x₀ j) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [gaussianInitCdf_apply]
    exact intervalIntegral.integral_nonneg (by rw [gridPoint_apply]; positivity) fun x _ ↦
      gaussianPdf_nonneg hσ x₀ x
  · rw [gaussianInitCdf_apply, gaussianInitCdf_apply]
    have hle : gridPoint K i.1 ≤ gridPoint K j.1 := by
      rw [gridPoint_apply, gridPoint_apply]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg K)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gaussianPdf σ x₀).intervalIntegrable 0 (gridPoint K i.1))
      ((continuous_gaussianPdf σ x₀).intervalIntegrable _ (gridPoint K j.1))]
    have hnn : 0 ≤ ∫ x in gridPoint K i.1..gridPoint K j.1, gaussianPdf σ x₀ x :=
      intervalIntegral.integral_nonneg hle fun x _ ↦ gaussianPdf_nonneg hσ x₀ x
    linarith

/-- Pure-drift expectation conservation for `rFdmIter` starting from `gaussianInitCdf K σ x₀`. -/
theorem discreteExpectation_rFdmIter_pureDrift_gaussian {K : ℕ} (hK : 1 ≤ K) {τ : ℝ}
    (hτ : 0 < τ) (σ x₀ : ℝ) (n : ℕ) :
    discreteExpectation K (rFdmIter K τ (fun _ ↦ 0) (gaussianInitCdf K σ x₀) n) =
      discreteExpectation K (gaussianInitCdf K σ x₀) :=
  discreteExpectation_rFdmIter_pureDrift hK hτ (gaussianInitCdf K σ x₀) n

end ExamplesOneTwo

/-! ### 3. Example 3: Natural Selection Moment, Integration by Parts, and Discrete Weights -/

section ExampleThree

/-- Fixation probability weight $\theta(x)$ for selection drift $M(x) = x(1-x)(\eta x + \beta)$. -/
@[expose]
noncomputable def selectionThetaFun : ℝ → ℝ → ℝ → ℝ := TauCeti.PDE.kimuraFixationProb
theorem selectionThetaFun_def : selectionThetaFun = TauCeti.PDE.kimuraFixationProb := rfl
@[simp, grind =] theorem selectionThetaFun_apply (η β x : ℝ) :
    selectionThetaFun η β x = TauCeti.PDE.kimuraFixationProb η β x := rfl

/-- Selection moment $\mathcal{E}^\theta = \int_0^1 f(x)\,\theta(x)\,dx$ for density $f$. -/
@[expose]
noncomputable def selectionMoment (η β : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * TauCeti.PDE.kimuraFixationProb η β x
theorem selectionMoment_def (η β : ℝ) (f : ℝ → ℝ) :
    selectionMoment η β f = ∫ x in (0 : ℝ)..1, f x * TauCeti.PDE.kimuraFixationProb η β x := rfl
@[simp, grind =] theorem selectionMoment_apply (η β : ℝ) (f : ℝ → ℝ) :
    selectionMoment η β f = ∫ x in (0 : ℝ)..1, f x * TauCeti.PDE.kimuraFixationProb η β x := rfl

/-- Integration by parts for `selectionMoment` (Example 3): if $F$ is continuous on $[0, 1]$,
differentiable on $(0, 1)$ with derivative $f$ (interval integrable on $[0, 1]$), $F(0) = 0$, and
$F(1) = 1$, then $\int_0^1 f(x)\,\theta(x)\,dx = 1 - \int_0^1 F(x)\,\theta'(x)\,dx$. -/
theorem selectionMoment_eq_one_sub_integral (η β : ℝ) {f F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc 0 1))
    (hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f x) x)
    (hf_int : IntervalIntegrable f MeasureTheory.volume 0 1) (hF0 : F 0 = 0) (hF1 : F 1 = 1) :
    ∫ x in (0 : ℝ)..1, f x * TauCeti.PDE.kimuraFixationProb η β x =
      1 - ∫ x in (0 : ℝ)..1, F x * deriv (TauCeti.PDE.kimuraFixationProb η β) x := by
  let θ := TauCeti.PDE.kimuraFixationProb η β
  have hθ_cont : ContinuousOn θ (Set.uIcc 0 1) :=
    (TauCeti.PDE.contDiff_kimuraFixationProb η β).continuous.continuousOn
  have hF_cont' : ContinuousOn F (Set.uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
  have hθ_deriv : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt θ (deriv θ x) x :=
    fun x _ ↦ by
      rw [TauCeti.PDE.deriv_kimuraFixationProb]
      exact TauCeti.PDE.hasDerivAt_kimuraFixationProb η β x
  have hF_deriv' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt F (f x) x :=
    fun x hx ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx; exact hF_deriv x hx
  have hdθ_cont : Continuous (deriv θ) := by
    rw [show deriv θ = fun x ↦ Real.exp (-(η / 2) * x ^ 2 - β * x) /
        TauCeti.PDE.kimuraFixationDenom η β from funext (TauCeti.PDE.deriv_kimuraFixationProb η β)]
    fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hθ_cont hF_cont' hθ_deriv hF_deriv' (hdθ_cont.intervalIntegrable 0 1) hf_int
  have hswap1 : (∫ x in (0 : ℝ)..1, f x * θ x) = ∫ x in (0 : ℝ)..1, θ x * f x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hswap2 : (∫ x in (0 : ℝ)..1, deriv θ x * F x) = ∫ x in (0 : ℝ)..1, F x * deriv θ x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hswap1, hibp, hswap2, show θ 1 = 1 from TauCeti.PDE.kimuraFixationProb_one η β,
    show θ 0 = 0 from TauCeti.PDE.kimuraFixationProb_zero η β, hF1, hF0, mul_one, mul_zero,
    sub_zero]

/-- Trapezoidal normalization denominator $A$ approximating $\int_0^1 e^{-\frac{\eta}{2}x^2 -
\beta x}\,dx$ on `gridPoint K` (Example 3). -/
@[expose]
noncomputable def discreteThetaDenom (K : ℕ) (η β : ℝ) : ℝ :=
  (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then
      gridStep K * Real.exp (-(η / 2) * (gridPoint K i.1) ^ 2 - β * gridPoint K i.1) else 0) +
    (gridStep K / 2) * Real.exp (-(η / 2) * (gridPoint K 0) ^ 2 - β * gridPoint K 0) +
    (gridStep K / 2) * Real.exp (-(η / 2) * (gridPoint K K) ^ 2 - β * gridPoint K K)
theorem discreteThetaDenom_def (K : ℕ) (η β : ℝ) : discreteThetaDenom K η β =
    (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then
        gridStep K * Real.exp (-(η / 2) * (gridPoint K i.1) ^ 2 - β * gridPoint K i.1) else 0) +
      (gridStep K / 2) * Real.exp (-(η / 2) * (gridPoint K 0) ^ 2 - β * gridPoint K 0) +
      (gridStep K / 2) * Real.exp (-(η / 2) * (gridPoint K K) ^ 2 - β * gridPoint K K) := rfl
@[simp, grind =] theorem discreteThetaDenom_apply (K : ℕ) (η β : ℝ) : discreteThetaDenom K η β =
    (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then
        gridStep K * Real.exp (-(η / 2) * (gridPoint K i.1) ^ 2 - β * gridPoint K i.1) else 0) +
      (gridStep K / 2) * Real.exp (-(η / 2) * (gridPoint K 0) ^ 2 - β * gridPoint K 0) +
      (gridStep K / 2) * Real.exp (-(η / 2) * (gridPoint K K) ^ 2 - β * gridPoint K K) := rfl

/-- Strict positivity of `discreteThetaDenom K η β` whenever `1 ≤ K`. -/
theorem discreteThetaDenom_pos {K : ℕ} (hK : 1 ≤ K) (η β : ℝ) :
    0 < discreteThetaDenom K η β := by
  have hh : 0 < gridStep K := gridStep_pos hK
  have hsum : 0 ≤ ∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then
      gridStep K * Real.exp (-(η / 2) * (gridPoint K i.1) ^ 2 - β * gridPoint K i.1)
    else 0 := Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact mul_nonneg hh.le (Real.exp_pos _).le; exact le_rfl]
  rw [discreteThetaDenom_apply]
  have h0 : 0 < (gridStep K / 2) *
      Real.exp (-(η / 2) * (gridPoint K 0) ^ 2 - β * gridPoint K 0) :=
    mul_pos (by linarith) (Real.exp_pos _)
  have h1 : 0 < (gridStep K / 2) *
      Real.exp (-(η / 2) * (gridPoint K K) ^ 2 - β * gridPoint K K) :=
    mul_pos (by linarith) (Real.exp_pos _)
  linarith

/-- Discrete trapezoidal $\theta$-moment $\mathcal{E}_h^{\theta}$ approximating
$1 - \int_0^1 F(x)\,\theta'(x)\,dx$ (Example 3). -/
@[expose]
noncomputable def discreteThetaExpectation (K : ℕ) (η β : ℝ) (F : Fin (K + 1) → ℝ) : ℝ :=
  1 - (discreteThetaDenom K η β)⁻¹ * ((∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then
      gridStep K * F i * Real.exp (-(η / 2) * (gridPoint K i.1) ^ 2 - β * gridPoint K i.1) else 0) +
    (gridStep K / 2) * F 0 * Real.exp (-(η / 2) * (gridPoint K 0) ^ 2 - β * gridPoint K 0) +
    (gridStep K / 2) * F (Fin.last K) *
      Real.exp (-(η / 2) * (gridPoint K K) ^ 2 - β * gridPoint K K))
theorem discreteThetaExpectation_def (K : ℕ) (η β : ℝ) (F : Fin (K + 1) → ℝ) :
    discreteThetaExpectation K η β F = 1 - (discreteThetaDenom K η β)⁻¹ *
      ((∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then
          gridStep K * F i * Real.exp (-(η / 2) * (gridPoint K i.1) ^ 2 - β * gridPoint K i.1)
        else 0) +
      (gridStep K / 2) * F 0 * Real.exp (-(η / 2) * (gridPoint K 0) ^ 2 - β * gridPoint K 0) +
      (gridStep K / 2) * F (Fin.last K) *
        Real.exp (-(η / 2) * (gridPoint K K) ^ 2 - β * gridPoint K K)) := rfl
@[simp, grind =] theorem discreteThetaExpectation_apply (K : ℕ) (η β : ℝ)
    (F : Fin (K + 1) → ℝ) : discreteThetaExpectation K η β F = 1 - (discreteThetaDenom K η β)⁻¹ *
      ((∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then
          gridStep K * F i * Real.exp (-(η / 2) * (gridPoint K i.1) ^ 2 - β * gridPoint K i.1)
        else 0) +
      (gridStep K / 2) * F 0 * Real.exp (-(η / 2) * (gridPoint K 0) ^ 2 - β * gridPoint K 0) +
      (gridStep K / 2) * F (Fin.last K) *
        Real.exp (-(η / 2) * (gridPoint K K) ^ 2 - β * gridPoint K K)) := rfl

/-- Unit-interval containment: whenever `1 ≤ K` and `F i ∈ [0, 1]` for all `i`,
`discreteThetaExpectation K η β F ∈ [0, 1]`. -/
theorem discreteThetaExpectation_mem_Icc {K : ℕ} (hK : 1 ≤ K) (η β : ℝ)
    {F : Fin (K + 1) → ℝ} (hF : ∀ i : Fin (K + 1), F i ∈ Set.Icc (0 : ℝ) 1) :
    discreteThetaExpectation K η β F ∈ Set.Icc (0 : ℝ) 1 := by
  have hh : 0 ≤ gridStep K := (gridStep_pos hK).le
  have hA : 0 < discreteThetaDenom K η β := discreteThetaDenom_pos hK η β
  let w : ℕ → ℝ := fun i ↦ Real.exp (-(η / 2) * (gridPoint K i) ^ 2 - β * gridPoint K i)
  have hw : ∀ i, 0 < w i := fun i ↦ Real.exp_pos _
  let S : ℝ := (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then gridStep K * F i * w i.1 else 0) +
    (gridStep K / 2) * F 0 * w 0 + (gridStep K / 2) * F (Fin.last K) * w K
  have hS0 : 0 ≤ S := add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact mul_nonneg (mul_nonneg hh (hF i).1) (hw i.1).le; exact le_rfl])
    (mul_nonneg (mul_nonneg (by linarith) (hF 0).1) (hw 0).le))
    (mul_nonneg (mul_nonneg (by linarith) (hF (Fin.last K)).1) (hw K).le)
  have hS1 : S ≤ discreteThetaDenom K η β := by
    have h1 : (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then gridStep K * F i * w i.1 else 0) ≤
        ∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then gridStep K * w i.1 else 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs <;> [exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hF i).2 hh) (hw i.1).le).trans_eq (by ring); exact le_rfl]
    have h2 : (gridStep K / 2) * F 0 * w 0 ≤ (gridStep K / 2) * w 0 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF 0).2 (by linarith))
        (hw 0).le).trans_eq (by ring)
    have h3 : (gridStep K / 2) * F (Fin.last K) * w K ≤ (gridStep K / 2) * w K :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF (Fin.last K)).2 (by linarith))
        (hw K).le).trans_eq (by ring)
    rw [discreteThetaDenom_apply]
    change S ≤ (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then gridStep K * w i.1 else 0) +
      (gridStep K / 2) * w 0 + (gridStep K / 2) * w K
    dsimp only [S] at h1 h2 h3 ⊢; linarith
  have hq0 : 0 ≤ (discreteThetaDenom K η β)⁻¹ * S := mul_nonneg (inv_nonneg.mpr hA.le) hS0
  have hq1 : (discreteThetaDenom K η β)⁻¹ * S ≤ 1 := (inv_mul_le_one₀ hA).mpr hS1
  rw [discreteThetaExpectation_apply]
  change 1 - (discreteThetaDenom K η β)⁻¹ * S ∈ Set.Icc (0 : ℝ) 1; exact ⟨by linarith, by linarith⟩

/-- Concrete non-conservation witness for Example 3: under natural selection
`M = TauCeti.PDE.kimuraSelectionDrift (-4) 2`, `rFdmStep` does not preserve `discreteExpectation`
(witness at `K = 3, τ = 1`, `F₀ = ![0, 1 / 2, 3 / 4, 1]`). -/
theorem selection_not_conserves_discreteExpectation_witness :
    let M : ℝ → ℝ := TauCeti.PDE.kimuraSelectionDrift (-4) 2
    let F₀ : Fin 4 → ℝ := ![0, 1 / 2, 3 / 4, 1]
    F₀ 0 = 0 ∧ F₀ (Fin.last 3) = 1 ∧ (∀ i j : Fin 4, i ≤ j → F₀ i ≤ F₀ j) ∧
      discreteExpectation 3 (rFdmStep 3 1 M F₀) ≠ discreteExpectation 3 F₀ := by
  let M : ℝ → ℝ := TauCeti.PDE.kimuraSelectionDrift (-4) 2
  let F₀ : Fin 4 → ℝ := ![0, 1 / 2, 3 / 4, 1]
  have hF0 : F₀ 0 = 0 := by simp [F₀]
  have hFK : F₀ (Fin.last 3) = 1 := by simp [F₀, Fin.last]
  have hmono : ∀ i j : Fin 4, i ≤ j → F₀ i ≤ F₀ j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [F₀]
  refine ⟨hF0, hFK, hmono, ?_⟩; intro hcons
  let F₁ := rFdmStep 3 1 M F₀
  obtain ⟨h10, h13, heq⟩ :=
    (rFdmStep_iff_rFdmEquation (K := 3) (by decide) zero_lt_one M hF0 hFK F₁).mp rfl
  have hexp1 : discreteExpectation 3 F₁ = 1 - (F₁ 1 + F₁ 2) / 3 - 1 / 6 := by
    rw [discreteExpectation_apply, h10, h13, gridStep_apply, Fin.sum_univ_four]
    norm_num [Fin.last]; ring
  have hexp0 : discreteExpectation 3 F₀ = 5 / 12 := by
    rw [discreteExpectation_apply, gridStep_apply, Fin.sum_univ_four]; norm_num [F₀, Fin.last]
  have hsum_eq : F₁ 1 + F₁ 2 = 5 / 4 := by
    change discreteExpectation 3 F₁ = discreteExpectation 3 F₀ at hcons
    rw [hexp1, hexp0] at hcons; linarith
  have hr1 := heq 1 (by decide) (by decide); have hr2 := heq 2 (by decide) (by decide)
  have hm1 : M (gridPoint 3 1) = 4 / 27 := by
    dsimp only [M]; rw [TauCeti.PDE.kimuraSelectionDrift_apply, gridPoint_apply]; norm_num
  have hm2 : M (gridPoint 3 2) = -4 / 27 := by
    dsimp only [M]; rw [TauCeti.PDE.kimuraSelectionDrift_apply, gridPoint_apply]; norm_num
  have ha2 : rFdmDiffCoeff 3 2 = 1 / 4 := by
    rw [rFdmDiffCoeff_of_interior (by decide) (by decide), diffCoeff_apply, midPoint_apply]
    norm_num
  have hfd1 : forwardDiff 3 F₁ 1 = 3 * F₁ 1 := by
    rw [forwardDiff_of_mem F₁ (by decide) (by decide), gridStep_apply,
      show (⟨1 - 1, by decide⟩ : Fin 4) = 0 from rfl, h10]; norm_num; ring
  have hfd2 : forwardDiff 3 F₁ 2 = 3 * (F₁ 2 - F₁ 1) := by
    rw [forwardDiff_of_mem F₁ (by decide) (by decide), gridStep_apply]; norm_num; ring
  have hfd3 : forwardDiff 3 F₁ 3 = 3 * (1 - F₁ 2) := by
    rw [forwardDiff_of_mem F₁ (by decide) (by decide), gridStep_apply,
      show (⟨3, by decide⟩ : Fin 4) = Fin.last 3 from rfl, h13]; norm_num; ring
  have hu1 : upwindDiff 3 M F₁ 1 = 3 * F₁ 1 := by
    rw [upwindDiff_of_nonneg M F₁ (by decide) (by decide) (by rw [hm1]; positivity), hfd1]
  have hu2 : upwindDiff 3 M F₁ 2 = 3 * (1 - F₁ 2) := by
    rw [upwindDiff_of_neg M F₁ (by decide) (by decide) (by rw [hm2]; norm_num), hfd3]
  rw [rFdmResidual_apply] at hr1 hr2
  rw [show (1 : Fin 4).1 = 1 from rfl, rFdmDiffCoeff_one, ha2, hm1, hu1, hfd2, gridStep_apply,
    show F₀ 1 = 1 / 2 by norm_num [F₀]] at hr1
  rw [show (2 : Fin 4).1 = 2 from rfl, rFdmDiffCoeff_self, ha2, hm2, hu2, hfd2, gridStep_apply,
    show F₀ 2 = 3 / 4 by norm_num [F₀]] at hr2
  linarith

end ExampleThree

/-! ### 4. Examples 4 & 5: Muller's Ratchet Steady State and Two-Way Mutation Recovery -/

section ExamplesFourFive

/-- Exact discrete steady-state theorem for one-way mutation (Muller's ratchet, Example 4):
for `2 ≤ K`, `0 < τ`, `0 < γ`, and `F : Fin (K + 1) → ℝ` with `F 0 = 0` and `F (Fin.last K) = 1`,
`rFdmStep K τ (kimuraMutationDrift γ 0) F = F ↔ ∀ i : Fin (K + 1), i.1 < K → F i = 0`. -/
theorem rFdmStep_mullerRatchet_eq_self_iff {K : ℕ} (hK : 2 ≤ K) {τ γ : ℝ} (hτ : 0 < τ)
    (hγ : 0 < γ) {F : Fin (K + 1) → ℝ} (hF0 : F 0 = 0) (hFK : F (Fin.last K) = 1) :
    rFdmStep K τ (TauCeti.PDE.kimuraMutationDrift γ 0) F = F ↔
      ∀ i : Fin (K + 1), i.1 < K → F i = 0 := by
  let M : ℝ → ℝ := TauCeti.PDE.kimuraMutationDrift γ 0
  have hM_pos : ∀ m : ℕ, m < K → 0 < M (gridPoint K m) := fun m hm ↦ by
    simp only [M, TauCeti.PDE.kimuraMutationDrift_apply, gridPoint_apply, zero_mul, sub_zero]
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    exact mul_pos hγ (sub_pos.mpr ((div_lt_one hKpos).mpr (by exact_mod_cast hm)))
  have hh : 0 < gridStep K := gridStep_pos (by omega)
  have hiff : rFdmStep K τ M F = F ↔ rFdmEquation K τ M F F := by
    rw [eq_comm, rFdmStep_iff_rFdmEquation (by omega) hτ M hF0 hFK F]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hF0, hFK, h⟩⟩
  rw [hiff, rFdmEquation_iff]
  constructor
  · intro heq
    let N := K - 1; have hN : 1 ≤ N := by omega
    let dM : ℕ → ℝ := fun m ↦ rFdmDiffCoeff K m / (gridStep K) ^ 2 + M (gridPoint K m) / gridStep K
    let dP : ℕ → ℝ := fun m ↦ rFdmDiffCoeff K (m + 1) / (gridStep K) ^ 2
    have hdM_pos : ∀ m : ℕ, 1 ≤ m → m < K → 0 < dM m := fun m _ hmK ↦
      add_pos_of_nonneg_of_pos (div_nonneg (rFdmDiffCoeff_nonneg K m) (sq_nonneg _))
        (div_pos (hM_pos m hmK) hh)
    have hdP_nn : ∀ m : ℕ, 0 ≤ dP m := fun m ↦
      div_nonneg (rFdmDiffCoeff_nonneg K (m + 1)) (sq_nonneg _)
    let A : Matrix (Fin N) (Fin N) ℝ :=
      tridiag (fun _ ↦ 0) (fun m ↦ dM (m + 1)) (fun m ↦ dP (m + 1)) N
    let u : Fin N → ℝ := fun k ↦ F ⟨k.1 + 1, by omega⟩
    have hAu : A *ᵥ u = 0 := by
      ext j
      have hres := heq ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [rFdmResidual_apply, sub_self, zero_div, zero_sub] at hres; dsimp only at hres
      rw [upwindDiff_of_nonneg M F (by omega) (by omega) (hM_pos (j.1 + 1) (by omega)).le,
        forwardDiff_of_mem F (by omega) (by omega),
        forwardDiff_of_mem F (by omega) (by omega)] at hres
      rw [tridiag_mulVec_apply_raw]
      have hL : (if h0 : 0 < j.1 then dM (j.1 + 1) * u ⟨j.1 - 1, by omega⟩ else 0) =
          dM (j.1 + 1) * F ⟨j.1, by omega⟩ := by
        split_ifs with h0
        · simp [u, show j.1 - 1 + 1 = j.1 by omega]
        · rw [show (⟨j.1, by omega⟩ : Fin (K + 1)) = 0 from Fin.ext (by dsimp; omega), hF0,
            mul_zero]
      have hR : (if h1 : j.1 + 1 < N then dP (j.1 + 1) * u ⟨j.1 + 1, h1⟩ else 0) =
          dP (j.1 + 1) * F ⟨j.1 + 2, by omega⟩ := by
        split_ifs with h1
        · rfl
        · have hdP0 : dP (j.1 + 1) = 0 := by
            dsimp only [dP]; rw [show j.1 + 1 + 1 = K by omega, rFdmDiffCoeff_self, zero_div]
          rw [hdP0, zero_mul]
      rw [hL, hR]; dsimp only [dM, dP, u]
      rw [show (⟨j.1 + 1 - 1, by omega⟩ : Fin (K + 1)) = ⟨j.1, by omega⟩ from Fin.ext (by dsimp),
        show (⟨j.1 + 1 + 1, by omega⟩ : Fin (K + 1)) = ⟨j.1 + 2, by omega⟩ from Fin.ext (by dsimp),
        show (⟨j.1 + 1 + 1 - 1, by omega⟩ : Fin (K + 1)) = ⟨j.1 + 1, by omega⟩ from
          Fin.ext (by dsimp)] at hres
      rw [Pi.zero_apply, zero_add, ← hres]; field_simp [hh.ne']; ring
    have hdiag_norm : ∀ j : Fin N, ‖A j j‖ = dM (j.1 + 1) + dP (j.1 + 1) := fun j ↦ by
      have hpos : 0 < A j j := by
        simp only [A, tridiag, Matrix.of_apply, ↓reduceIte]
        linarith [hdM_pos (j.1 + 1) (by omega) (by omega), hdP_nn (j.1 + 1)]
      rw [Real.norm_eq_abs, abs_of_pos hpos]; simp [A, tridiag]
    have hoff_eq : ∀ j : Fin N, A.offDiagRowSum j =
        (if 0 < j.1 then dM (j.1 + 1) else 0) + (if j.1 + 1 < N then dP (j.1 + 1) else 0) :=
      fun j ↦ tridiag_offDiagRowSum_eq (fun m _ ↦ (hdM_pos (m + 1) (by omega) (by omega)).le)
        (fun m _ ↦ hdP_nn (m + 1)) j
    have hdom : A.IsRowDiagDominant := fun j ↦ by
      rw [hdiag_norm, hoff_eq]
      split_ifs <;> linarith [(hdM_pos (j.1 + 1) (by omega) (by omega)).le, hdP_nn (j.1 + 1)]
    have hstrict0 : A.offDiagRowSum ⟨0, hN⟩ < ‖A ⟨0, hN⟩ ⟨0, hN⟩‖ := by
      rw [hdiag_norm, hoff_eq]; simp only [Nat.not_lt_zero, ↓reduceIte, zero_add]
      split_ifs <;> linarith [hdM_pos 1 (by omega) (by omega), hdP_nn 1]
    have hadj : ∀ m : ℕ, ∀ hm : m + 1 < N, A.OffDiagAdj ⟨m + 1, hm⟩ ⟨m, by omega⟩ := fun m hm ↦ by
      rw [Matrix.offDiagAdj_iff]
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
      simp only [A, tridiag, Matrix.of_apply, show (⟨m, by omega⟩ : Fin N) ≠ ⟨m + 1, hm⟩ from
        Fin.ne_of_val_ne (by dsimp; omega), ↓reduceIte, neg_ne_zero]
      exact (hdM_pos (m + 1 + 1) (by omega) (by omega)).ne'
    have hreach : ∀ m : ℕ, ∀ hm : m < N, Relation.ReflTransGen A.OffDiagAdj ⟨m, hm⟩ ⟨0, hN⟩ :=
      fun m ↦ by induction m with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih => intro hk; exact Relation.ReflTransGen.head (hadj k hk) (ih (by omega))
    have hu0 : u = 0 := Matrix.mulVec_injective_of_isRowDiagDominant_of_reachable hdom
      (fun j ↦ ⟨⟨0, hN⟩, hreach j.1 j.isLt, hstrict0⟩) (by rw [hAu, Matrix.mulVec_zero])
    intro i hiK
    by_cases hi0 : i.1 = 0
    · rw [show i = 0 from Fin.ext hi0, hF0]
    · have hu_val := congrFun hu0 ⟨i.1 - 1, by omega⟩
      dsimp only [u, Pi.zero_apply] at hu_val
      rwa [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (K + 1)) = i from Fin.ext (by dsimp; omega)] at
        hu_val
  · intro hzero i hi0 hiK
    have hFi : F i = 0 := hzero i hiK
    have hfd1 : forwardDiff K F i.1 = 0 := by
      rw [forwardDiff_of_mem F hi0 hiK.le,
        show (⟨i.1, by omega⟩ : Fin (K + 1)) = i from Fin.ext rfl, hFi,
        hzero ⟨i.1 - 1, by omega⟩ (by dsimp; omega), sub_self, zero_div]
    have hflux2 : rFdmDiffCoeff K (i.1 + 1) * forwardDiff K F (i.1 + 1) = 0 := by
      by_cases hiK1 : i.1 + 1 = K
      · rw [hiK1, rFdmDiffCoeff_self, zero_mul]
      · rw [forwardDiff_of_mem F (by omega) (by omega),
          show (⟨i.1 + 1 - 1, by omega⟩ : Fin (K + 1)) = i from Fin.ext (by dsimp),
          hzero ⟨i.1 + 1, by omega⟩ (by dsimp; omega), hFi, sub_self, zero_div, mul_zero]
    rw [rFdmResidual_apply, hFi, sub_self, zero_div, hfd1, mul_zero, sub_zero, hflux2, zero_div,
      sub_zero, upwindDiff_of_nonneg M F hi0 hiK (hM_pos i.1 hiK).le, hfd1, mul_zero, add_zero]

/-- Corollary for Muller's ratchet steady states: zero left jump, unit right jump, and discrete
expectation `1 - gridStep K / 2`. -/
theorem mullerRatchet_steady_fixationError {K : ℕ} (hK : 2 ≤ K) {τ γ : ℝ} (hτ : 0 < τ)
    (hγ : 0 < γ) {F : Fin (K + 1) → ℝ} (hF0 : F 0 = 0) (hFK : F (Fin.last K) = 1)
    (hsteady : rFdmStep K τ (TauCeti.PDE.kimuraMutationDrift γ 0) F = F) :
    fixationErrorLeft K F 0 = 0 ∧ fixationErrorRight K F 1 = 0 ∧
      discreteExpectation K F = 1 - gridStep K / 2 := by
  have hzero := (rFdmStep_mullerRatchet_eq_self_iff hK hτ hγ hF0 hFK).mp hsteady
  have hsum : ∑ i : Fin (K + 1), (if 0 < i.1 ∧ i.1 < K then F i * gridStep K else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [rw [hzero i hi.2, zero_mul]; rfl]
  refine ⟨?_, ?_, ?_⟩
  · rw [fixationErrorLeft_of_pos (by omega), hF0, hzero ⟨1, by omega⟩ (by dsimp; omega)]; norm_num
  · rw [fixationErrorRight_of_pos (by omega), hFK, hzero ⟨K - 1, by omega⟩ (by dsimp; omega)]
    norm_num
  · rw [discreteExpectation_apply, hsum, hF0, hFK]; ring

/-- Recovered probability density `f_i` for the two-way mutation case (Eq. (4.8), `0` if `K = 0`).
-/
@[expose]
noncomputable def recoveredPdfTwoWay (K : ℕ) (F : Fin (K + 1) → ℝ) (i : Fin (K + 1)) : ℝ :=
  if hK : 1 ≤ K then
    if hi0 : i.1 = 0 then (F ⟨1, by omega⟩ - F 0) / gridStep K
    else if hiK : i.1 = K then (F (Fin.last K) - F ⟨K - 1, by omega⟩) / gridStep K
    else (F ⟨i.1 + 1, by omega⟩ - F ⟨i.1 - 1, by omega⟩) / (2 * gridStep K)
  else 0
theorem recoveredPdfTwoWay_def (K : ℕ) (F : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    recoveredPdfTwoWay K F i = if hK : 1 ≤ K then
      if hi0 : i.1 = 0 then (F ⟨1, by omega⟩ - F 0) / gridStep K
      else if hiK : i.1 = K then (F (Fin.last K) - F ⟨K - 1, by omega⟩) / gridStep K
      else (F ⟨i.1 + 1, by omega⟩ - F ⟨i.1 - 1, by omega⟩) / (2 * gridStep K) else 0 := rfl

/-- Evaluation of `recoveredPdfTwoWay` at `i = 0` for `1 ≤ K`. -/
theorem recoveredPdfTwoWay_zero {K : ℕ} (hK : 1 ≤ K) (F : Fin (K + 1) → ℝ) :
    recoveredPdfTwoWay K F 0 = (F ⟨1, by omega⟩ - F 0) / gridStep K := by
  simp [recoveredPdfTwoWay_def, hK]

/-- Evaluation of `recoveredPdfTwoWay` at `i = Fin.last K` for `1 ≤ K`. -/
theorem recoveredPdfTwoWay_last {K : ℕ} (hK : 1 ≤ K) (F : Fin (K + 1) → ℝ) :
    recoveredPdfTwoWay K F (Fin.last K) = (F (Fin.last K) - F ⟨K - 1, by omega⟩) / gridStep K := by
  simp [recoveredPdfTwoWay_def, hK, show K ≠ 0 by omega]

/-- Evaluation of `recoveredPdfTwoWay` at interior nodes `1 ≤ i.1 ≤ K - 1` (`2 ≤ K`). -/
theorem recoveredPdfTwoWay_interior {K : ℕ} (hK : 2 ≤ K) (F : Fin (K + 1) → ℝ)
    {i : Fin (K + 1)} (hi1 : 1 ≤ i.1) (hiK : i.1 ≤ K - 1) :
    recoveredPdfTwoWay K F i =
      (F ⟨i.1 + 1, by omega⟩ - F ⟨i.1 - 1, by omega⟩) / (2 * gridStep K) := by
  simp [recoveredPdfTwoWay_def, show 1 ≤ K by omega, show i.1 ≠ 0 by omega, show i.1 ≠ K by omega]

/-- For any monotone grid function `F`, `recoveredPdfTwoWay K F` is pointwise nonnegative. -/
theorem recoveredPdfTwoWay_nonneg_of_monotone {K : ℕ} (F : Fin (K + 1) → ℝ)
    (hmono : ∀ a b : Fin (K + 1), a ≤ b → F a ≤ F b) (i : Fin (K + 1)) :
    0 ≤ recoveredPdfTwoWay K F i := by
  by_cases hK : 1 ≤ K
  · have hh : 0 < gridStep K := gridStep_pos hK
    by_cases hi0 : i.1 = 0
    · rw [show i = 0 from Fin.ext hi0, recoveredPdfTwoWay_zero hK]
      exact div_nonneg (sub_nonneg.mpr (hmono 0 ⟨1, by omega⟩ (Fin.le_def.mpr (by simp)))) hh.le
    · by_cases hiK : i.1 = K
      · rw [show i = Fin.last K from Fin.ext hiK, recoveredPdfTwoWay_last hK]
        exact div_nonneg (sub_nonneg.mpr (hmono ⟨K - 1, by omega⟩ (Fin.last K)
          (Fin.le_def.mpr (by simp)))) hh.le
      · rw [recoveredPdfTwoWay_interior (by omega) F (by omega) (by omega)]
        exact div_nonneg (sub_nonneg.mpr (hmono ⟨i.1 - 1, by omega⟩ ⟨i.1 + 1, by omega⟩
          (Fin.le_def.mpr (by simp; omega)))) (by positivity)
  · simp [recoveredPdfTwoWay_def, hK]

/-- Agreement between `recoveredPdfTwoWay` and `rFdmRecoveredPdf` on `2 ≤ i.1 ≤ K - 2` (`3 ≤ K`).
-/
theorem recoveredPdfTwoWay_eq_rFdmRecoveredPdf_interior {K : ℕ} (hK : 3 ≤ K)
    (F : Fin (K + 1) → ℝ) {i : Fin (K + 1)} (hi2 : 2 ≤ i.1) (hiK : i.1 ≤ K - 2) :
    recoveredPdfTwoWay K F i = rFdmRecoveredPdf K F i := by
  rw [recoveredPdfTwoWay_interior (by omega) F (by omega) (by omega),
    rFdmRecoveredPdf_interior hK F hi2 hiK]

/-- Discrete boundary power-law exponent extraction formula `log (a / b) / log 2`. -/
@[expose]
noncomputable def boundaryPowerLawExponent (a b : ℝ) : ℝ := Real.log (a / b) / Real.log 2
theorem boundaryPowerLawExponent_def (a b : ℝ) :
    boundaryPowerLawExponent a b = Real.log (a / b) / Real.log 2 := rfl
@[simp, grind =] theorem boundaryPowerLawExponent_apply (a b : ℝ) :
    boundaryPowerLawExponent a b = Real.log (a / b) / Real.log 2 := rfl

/-- Exact recovery of a boundary power-law exponent `γ` from `F₁ = C h^γ` and `F₁' = C (h/2)^γ`. -/
theorem boundaryPowerLawExponent_eq_of_powerLaw {C h : ℝ} (hC : 0 < C) (hh : 0 < h) (γ : ℝ) :
    boundaryPowerLawExponent (C * h ^ γ) (C * (h / 2) ^ γ) = γ := by
  rw [boundaryPowerLawExponent_apply, mul_div_mul_left _ _ hC.ne',
    ← Real.div_rpow hh.le (by positivity : (0 : ℝ) ≤ h / 2),
    show h / (h / 2) = 2 by field_simp [hh.ne'],
    Real.log_rpow zero_lt_two γ, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

end ExamplesFourFive

/-! ### 5. Standard Finite Difference Scheme (sFDM) and Comparison with rFDM -/

section StandardFdm

/-- Standard finite-difference diffusion coefficient `a_{i - 1/2} = a(x_{i - 1/2})`. -/
@[expose]
noncomputable def sFdmDiffCoeff (K i : ℕ) : ℝ := diffCoeff (midPoint K i)
theorem sFdmDiffCoeff_def (K i : ℕ) : sFdmDiffCoeff K i = diffCoeff (midPoint K i) := rfl
@[simp, grind =] theorem sFdmDiffCoeff_apply (K i : ℕ) :
    sFdmDiffCoeff K i = diffCoeff (midPoint K i) := rfl

/-- Strict positivity of `sFdmDiffCoeff K i` for `1 ≤ i ≤ K`. -/
theorem sFdmDiffCoeff_pos_of_mem {K i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    0 < sFdmDiffCoeff K i := by
  rw [sFdmDiffCoeff_apply]; exact diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo hi1 hiK)

/-- Exact formula `sFdmDiffCoeff K 1 = (gridStep K / 2) * (1 - gridStep K / 2)` for `1 ≤ K`. -/
theorem sFdmDiffCoeff_one_eq {K : ℕ} (hK : 1 ≤ K) :
    sFdmDiffCoeff K 1 = (gridStep K / 2) * (1 - gridStep K / 2) := by
  rw [sFdmDiffCoeff_apply, diffCoeff_apply, midPoint_apply, gridStep_apply]
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  field_simp [hK0]; ring

/-- Exact formula `sFdmDiffCoeff K K = midPoint K K * (gridStep K / 2)` for `1 ≤ K`. -/
theorem sFdmDiffCoeff_self_eq {K : ℕ} (hK : 1 ≤ K) :
    sFdmDiffCoeff K K = midPoint K K * (gridStep K / 2) := by
  rw [sFdmDiffCoeff_apply, diffCoeff_apply, midPoint_apply, gridStep_apply]
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  field_simp [hK0]; ring

/-- Symmetry `sFdmDiffCoeff K K = sFdmDiffCoeff K 1` for `1 ≤ K`. -/
theorem sFdmDiffCoeff_self_eq_one {K : ℕ} (hK : 1 ≤ K) :
    sFdmDiffCoeff K K = sFdmDiffCoeff K 1 := by
  rw [sFdmDiffCoeff_self_eq hK, sFdmDiffCoeff_one_eq hK, midPoint_apply, gridStep_apply]
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  field_simp [hK0]

/-- Interior agreement `sFdmDiffCoeff K i = rFdmDiffCoeff K i` for `2 ≤ i < K`. -/
theorem sFdmDiffCoeff_eq_rFdmDiffCoeff_of_interior {K i : ℕ} (hi2 : 2 ≤ i) (hiK : i < K) :
    sFdmDiffCoeff K i = rFdmDiffCoeff K i := by
  rw [sFdmDiffCoeff_apply, rFdmDiffCoeff_of_interior hi2 hiK]

/-- Residual of the standard finite-difference equation Eq. (5.1) at node `i`. -/
@[expose] noncomputable def sFdmResidual (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) (i : Fin (K + 1)) : ℝ :=
  (Fnext i - Fprev i) / τ - (sFdmDiffCoeff K (i.1 + 1) * forwardDiff K Fnext (i.1 + 1) -
      sFdmDiffCoeff K i.1 * forwardDiff K Fnext i.1) / gridStep K +
    M (gridPoint K i.1) * upwindDiff K M Fnext i.1
theorem sFdmResidual_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    sFdmResidual K τ M Fprev Fnext i = (Fnext i - Fprev i) / τ -
      (sFdmDiffCoeff K (i.1 + 1) * forwardDiff K Fnext (i.1 + 1) -
        sFdmDiffCoeff K i.1 * forwardDiff K Fnext i.1) / gridStep K +
      M (gridPoint K i.1) * upwindDiff K M Fnext i.1 := rfl
@[simp, grind =] theorem sFdmResidual_apply (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    sFdmResidual K τ M Fprev Fnext i = (Fnext i - Fprev i) / τ -
      (sFdmDiffCoeff K (i.1 + 1) * forwardDiff K Fnext (i.1 + 1) -
        sFdmDiffCoeff K i.1 * forwardDiff K Fnext i.1) / gridStep K +
      M (gridPoint K i.1) * upwindDiff K M Fnext i.1 := rfl

/-- Interior discrete equation of the standard finite-difference scheme Eq. (5.1). -/
@[expose]
def sFdmEquation (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev Fnext : Fin (K + 1) → ℝ) : Prop :=
  ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → sFdmResidual K τ M Fprev Fnext i = 0
theorem sFdmEquation_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev Fnext : Fin (K + 1) → ℝ) :
    sFdmEquation K τ M Fprev Fnext ↔
      ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → sFdmResidual K τ M Fprev Fnext i = 0 := Iff.rfl
@[simp, grind =] theorem sFdmEquation_iff (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) : sFdmEquation K τ M Fprev Fnext ↔
      ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → sFdmResidual K τ M Fprev Fnext i = 0 := Iff.rfl

private noncomputable def sCMinus (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (i : ℕ) : ℝ :=
  if 0 < i ∧ i < K then (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K i +
    (τ / gridStep K) * max (M (gridPoint K i)) 0 else 0
private noncomputable def sCPlus (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (i : ℕ) : ℝ :=
  if 0 < i ∧ i < K then (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K (i + 1) +
    (τ / gridStep K) * max (-M (gridPoint K i)) 0 else 0
private lemma sCMinus_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (i : ℕ) :
    0 ≤ sCMinus K τ M i := by
  by_cases hi : 0 < i ∧ i < K
  · simp only [sCMinus, hi, and_self, ↓reduceIte]
    exact add_nonneg (mul_nonneg (div_nonneg hτ (sq_nonneg _))
      (sFdmDiffCoeff_pos_of_mem hi.1 hi.2.le).le)
      (mul_nonneg (div_nonneg hτ (gridStep_pos (by omega)).le) (le_max_right _ _))
  · simp [sCMinus, hi]
private lemma sCPlus_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (i : ℕ) :
    0 ≤ sCPlus K τ M i := by
  by_cases hi : 0 < i ∧ i < K
  · simp only [sCPlus, hi, and_self, ↓reduceIte]
    exact add_nonneg (mul_nonneg (div_nonneg hτ (sq_nonneg _))
      (sFdmDiffCoeff_pos_of_mem (by omega) (by omega)).le)
      (mul_nonneg (div_nonneg hτ (gridStep_pos (by omega)).le) (le_max_right _ _))
  · simp [sCPlus, hi]

/-- Tridiagonal linear-system matrix of the standard finite-difference scheme Eq. (5.1).
-/
@[expose] noncomputable def sFdmStepMatrix (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∨ i.1 = K then if i = j then 1 else 0 else
    let cm := (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K i.1 +
      (τ / gridStep K) * max (M (gridPoint K i.1)) 0
    let cp := (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K (i.1 + 1) +
      (τ / gridStep K) * max (-M (gridPoint K i.1)) 0
    if j = i then 1 + cm + cp else if j.1 + 1 = i.1 then -cm
    else if j.1 = i.1 + 1 then -cp else 0
theorem sFdmStepMatrix_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    sFdmStepMatrix K τ M = Matrix.of fun i j ↦ if i.1 = 0 ∨ i.1 = K then if i = j then 1 else 0
      else let cm := (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K i.1 +
          (τ / gridStep K) * max (M (gridPoint K i.1)) 0
        let cp := (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K (i.1 + 1) +
          (τ / gridStep K) * max (-M (gridPoint K i.1)) 0
        if j = i then 1 + cm + cp else if j.1 + 1 = i.1 then -cm
        else if j.1 = i.1 + 1 then -cp else 0 := rfl
@[simp, grind =] theorem sFdmStepMatrix_apply (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (i j : Fin (K + 1)) : sFdmStepMatrix K τ M i j =
      if i.1 = 0 ∨ i.1 = K then if i = j then 1 else 0 else
        let cm := (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K i.1 +
          (τ / gridStep K) * max (M (gridPoint K i.1)) 0
        let cp := (τ / (gridStep K) ^ 2) * sFdmDiffCoeff K (i.1 + 1) +
          (τ / gridStep K) * max (-M (gridPoint K i.1)) 0
        if j = i then 1 + cm + cp else if j.1 + 1 = i.1 then -cm
        else if j.1 = i.1 + 1 then -cp else 0 := rfl

private lemma sFdmStepMatrix_eq_tridiag (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    sFdmStepMatrix K τ M = tridiag (fun _ ↦ 1) (sCMinus K τ M) (sCPlus K τ M) (K + 1) := by
  ext i j
  by_cases hbd : i.1 = 0 ∨ i.1 = K
  · simp only [sFdmStepMatrix_apply, hbd, ↓reduceIte, tridiag, Matrix.of_apply, sCMinus, sCPlus,
      show ¬ (0 < i.1 ∧ i.1 < K) by omega, neg_zero, add_zero]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  · have hi0 : 0 < i.1 := by omega
    have hiK : i.1 < K := by omega
    dsimp only [sFdmStepMatrix_apply, tridiag, Matrix.of_apply, sCMinus, sCPlus]
    simp only [hbd, ↓reduceIte, hi0, hiK, and_self]

private lemma sFdmStepMatrix_mulVec_eq_diff_form (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) (i : Fin (K + 1)) : (sFdmStepMatrix K τ M *ᵥ F) i = F i +
      (if h : 0 < i.1 then sCMinus K τ M i.1 * (F i - F ⟨i.1 - 1, by omega⟩) else 0) -
      (if h : i.1 + 1 < K + 1 then sCPlus K τ M i.1 * (F ⟨i.1 + 1, h⟩ - F i) else 0) := by
  rw [sFdmStepMatrix_eq_tridiag, tridiag_mulVec_apply_raw]
  by_cases hi0 : 0 < i.1 <;> by_cases hiK : i.1 + 1 < K + 1
  · simp [hi0, hiK]; ring
  · simp [hi0, hiK, show sCPlus K τ M i.1 = 0 by simp [sCPlus, show i.1 = K by omega]]; ring
  · simp [hi0, hiK, show sCMinus K τ M i.1 = 0 by simp [sCMinus, show i.1 = 0 by omega]]; ring
  · simp [hi0, hiK, show sCMinus K τ M i.1 = 0 by simp [sCMinus, show i.1 = 0 by omega],
      show sCPlus K τ M i.1 = 0 by simp [sCPlus, show i.1 = K by omega]]

/-- Every row sum of `sFdmStepMatrix K τ M` equals `1`. -/
theorem sFdmStepMatrix_mulVec_one (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    sFdmStepMatrix K τ M *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i; rw [sFdmStepMatrix_mulVec_eq_diff_form]; simp

private lemma sFdmStepMatrix_mulVec_apply_interior {K : ℕ} (hK : 1 ≤ K) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) {i : Fin (K + 1)} (hi0 : 0 < i.1) (hiK : i.1 < K) :
    (sFdmStepMatrix K τ M *ᵥ F) i = F i - τ * (sFdmDiffCoeff K (i.1 + 1) *
        forwardDiff K F (i.1 + 1) - sFdmDiffCoeff K i.1 * forwardDiff K F i.1) / gridStep K +
      τ * M (gridPoint K i.1) * upwindDiff K M F i.1 := by
  rw [sFdmStepMatrix_mulVec_eq_diff_form]; have hi_next : i.1 + 1 < K + 1 := by omega
  simp only [hi0, hi_next, ↓reduceDIte]
  have hfd1 : forwardDiff K F i.1 = (F i - F ⟨i.1 - 1, by omega⟩) / gridStep K :=
    forwardDiff_of_mem F (by omega) (by omega)
  have hfd2 : forwardDiff K F (i.1 + 1) = (F ⟨i.1 + 1, hi_next⟩ - F i) / gridStep K := by
    rw [forwardDiff_of_mem F (by omega) (by omega)]; congr 2
  have hh : gridStep K ≠ 0 := gridStep_ne_zero hK
  by_cases hm : 0 ≤ M (gridPoint K i.1)
  · rw [upwindDiff_of_nonneg M F hi0 hiK hm, hfd1, hfd2]
    simp only [sCMinus, sCPlus, hi0, hiK, and_self, ↓reduceIte, max_eq_left hm,
      max_eq_right (neg_nonpos.mpr hm), mul_zero, add_zero]; field_simp [hh]; ring
  · have hm' : M (gridPoint K i.1) < 0 := lt_of_not_ge hm
    rw [upwindDiff_of_neg M F hi0 hiK hm', hfd1, hfd2]
    simp only [sCMinus, sCPlus, hi0, hiK, and_self, ↓reduceIte, max_eq_right hm'.le,
      max_eq_left (neg_nonneg.mpr hm'.le), mul_zero, add_zero]; field_simp [hh]; ring

private lemma sFdmStepMatrix_mulVec_apply_bdry (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) :
    (sFdmStepMatrix K τ M *ᵥ F) 0 = F 0 ∧
      (sFdmStepMatrix K τ M *ᵥ F) (Fin.last K) = F (Fin.last K) := by
  refine ⟨?_, ?_⟩ <;> rw [sFdmStepMatrix_mulVec_eq_diff_form] <;> simp [sCPlus, sCMinus]

/-- Equivalence between `sFdmStepMatrix K τ M *ᵥ Fnext = Fprev` and `sFdmEquation`. -/
theorem sFdmStepMatrix_mulVec_eq_iff {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) :
    sFdmStepMatrix K τ M *ᵥ Fnext = Fprev ↔
      Fnext 0 = Fprev 0 ∧ Fnext (Fin.last K) = Fprev (Fin.last K) ∧
        sFdmEquation K τ M Fprev Fnext := by
  constructor
  · intro hsys
    refine ⟨?_, ?_, fun i hi0 hiK ↦ ?_⟩
    · rw [← (sFdmStepMatrix_mulVec_apply_bdry K τ M Fnext).1, hsys]
    · rw [← (sFdmStepMatrix_mulVec_apply_bdry K τ M Fnext).2, hsys]
    · have hi_eq := congrFun hsys i
      rw [sFdmStepMatrix_mulVec_apply_interior hK τ M Fnext hi0 hiK] at hi_eq
      have hmul : τ * sFdmResidual K τ M Fprev Fnext i = 0 := by
        rw [sFdmResidual_apply]; field_simp [hτ.ne']; linarith
      exact (mul_eq_zero.mp hmul).resolve_left hτ.ne'
  · rintro ⟨h0, hKlast, heq⟩; ext i
    by_cases hi0 : i.1 = 0
    · rw [show i = 0 from Fin.ext hi0, (sFdmStepMatrix_mulVec_apply_bdry K τ M Fnext).1, h0]
    · by_cases hiK : i.1 = K
      · rw [show i = Fin.last K from Fin.ext hiK, (sFdmStepMatrix_mulVec_apply_bdry K τ M Fnext).2,
          hKlast]
      · have hres := heq i (by omega) (by omega)
        rw [sFdmResidual_apply] at hres
        rw [sFdmStepMatrix_mulVec_apply_interior hK τ M Fnext (by omega) (by omega)]
        have hmul := congrArg (τ * ·) hres; rw [mul_zero] at hmul; field_simp [hτ.ne'] at hmul
        linarith

/-- One implicit time step of the standard finite-difference scheme Eq. (5.1). -/
@[expose]
noncomputable def sFdmStep (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ := (sFdmStepMatrix K τ M)⁻¹ *ᵥ Fprev
theorem sFdmStep_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev : Fin (K + 1) → ℝ) :
    sFdmStep K τ M Fprev = (sFdmStepMatrix K τ M)⁻¹ *ᵥ Fprev := rfl
@[simp, grind =] theorem sFdmStep_apply (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev : Fin (K + 1) → ℝ) : sFdmStep K τ M Fprev = (sFdmStepMatrix K τ M)⁻¹ *ᵥ Fprev := rfl

/-- Time-step iteration of the standard finite-difference scheme. -/
@[expose]
noncomputable def sFdmIter (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ) (n : ℕ) :
    Fin (K + 1) → ℝ := (sFdmStep K τ M)^[n] F₀
theorem sFdmIter_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ) (n : ℕ) :
    sFdmIter K τ M F₀ n = (sFdmStep K τ M)^[n] F₀ := rfl
@[simp, grind =] theorem sFdmIter_zero_step (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F₀ : Fin (K + 1) → ℝ) : sFdmIter K τ M F₀ 0 = F₀ := rfl
@[simp, grind =] theorem sFdmIter_succ (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F₀ : Fin (K + 1) → ℝ) (n : ℕ) :
    sFdmIter K τ M F₀ (n + 1) = sFdmStep K τ M (sFdmIter K τ M F₀ n) :=
  Function.iterate_succ_apply' (sFdmStep K τ M) n F₀

/-- `sFdmStepMatrix K τ M` is a Z-matrix for any `K`, `0 ≤ τ`, and `M : ℝ → ℝ`. -/
theorem isZMatrix_sFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (sFdmStepMatrix K τ M).IsZMatrix := by
  rw [sFdmStepMatrix_eq_tridiag]
  exact tridiag_isZMatrix (fun i _ ↦ sCMinus_nonneg K hτ M i) (fun i _ ↦ sCPlus_nonneg K hτ M i)

/-- Every diagonal entry of `sFdmStepMatrix K τ M` is at least `1` (hence positive) for `0 ≤ τ`.
-/
theorem sFdmStepMatrix_diag_pos (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (i : Fin (K + 1)) :
    0 < sFdmStepMatrix K τ M i i := by
  rw [sFdmStepMatrix_eq_tridiag]; simp only [tridiag, Matrix.of_apply, ↓reduceIte]
  linarith [sCMinus_nonneg K hτ M i.1, sCPlus_nonneg K hτ M i.1]

/-- Every row diagonal-dominance margin of `sFdmStepMatrix K τ M` equals `1` when `0 ≤ τ`. -/
theorem rowDomMargin_sFdmStepMatrix_eq_one (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ)
    (i : Fin (K + 1)) : (sFdmStepMatrix K τ M).rowDomMargin i = 1 := by
  rw [Matrix.rowDomMargin_def, sFdmStepMatrix_eq_tridiag,
    tridiag_offDiagRowSum_eq (fun m _ ↦ sCMinus_nonneg K hτ M m) (fun m _ ↦ sCPlus_nonneg K hτ M m)]
  have hdiag : ‖tridiag (fun _ ↦ 1) (sCMinus K τ M) (sCPlus K τ M) (K + 1) i i‖ =
      1 + sCMinus K τ M i.1 + sCPlus K τ M i.1 := by
    rw [← sFdmStepMatrix_eq_tridiag, Real.norm_eq_abs,
      abs_of_pos (sFdmStepMatrix_diag_pos K hτ M i), sFdmStepMatrix_eq_tridiag]; simp [tridiag]
  have h1 : (if 0 < i.1 then sCMinus K τ M i.1 else 0) = sCMinus K τ M i.1 := by
    by_cases hi : 0 < i.1 <;> simp [hi, sCMinus, show ¬ (0 < i.1) → i.1 = 0 by omega]
  have h2 : (if i.1 + 1 < K + 1 then sCPlus K τ M i.1 else 0) = sCPlus K τ M i.1 := by
    have hi_lt : i.1 < K + 1 := i.isLt
    by_cases hi : i.1 + 1 < K + 1 <;> simp [hi, sCPlus, show ¬ (i.1 + 1 < K + 1) → i.1 = K by omega]
  rw [hdiag, h1, h2]; ring

/-- `sFdmStepMatrix K τ M` is strictly row diagonally dominant whenever `0 ≤ τ`. -/
theorem isStrictlyRowDiagDominant_sFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (sFdmStepMatrix K τ M).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
    rw [rowDomMargin_sFdmStepMatrix_eq_one K hτ M i]; exact zero_lt_one

/-- `sFdmStepMatrix K τ M` is a P-matrix whenever `0 ≤ τ`. -/
theorem isPMatrix_sFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (sFdmStepMatrix K τ M).IsPMatrix :=
  Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
    (isStrictlyRowDiagDominant_sFdmStepMatrix K hτ M) (sFdmStepMatrix_diag_pos K hτ M)

/-- `sFdmStepMatrix K τ M` is a nonsingular M-matrix whenever `0 ≤ τ`. -/
theorem isNonsingularMMatrix_sFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (sFdmStepMatrix K τ M).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_sFdmStepMatrix K hτ M, isPMatrix_sFdmStepMatrix K hτ M⟩

/-- `sFdmStepMatrix K τ M` is monotone (`IsUnit` with entrywise nonnegative inverse) for `0 ≤ τ`.
-/
theorem isMonotone_sFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (sFdmStepMatrix K τ M).IsMonotone := (isNonsingularMMatrix_sFdmStepMatrix K hτ M).isMonotone

/-- Left multiplication by `sFdmStepMatrix K τ M` inverts `sFdmStep K τ M` when `0 ≤ τ`. -/
theorem sFdmStepMatrix_mulVec_sFdmStep (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ)
    (Fprev : Fin (K + 1) → ℝ) : sFdmStepMatrix K τ M *ᵥ sFdmStep K τ M Fprev = Fprev := by
  have hdet : IsUnit (sFdmStepMatrix K τ M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isMonotone_sFdmStepMatrix K hτ M).isUnit
  rw [sFdmStep_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Equivalence between `Fnext = sFdmStep K τ M Fprev` and `sFdmEquation` with Dirichlet
conditions. -/
theorem sFdmStep_iff_sFdmEquation {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) (M : ℝ → ℝ)
    {Fprev : Fin (K + 1) → ℝ} (hF0 : Fprev 0 = 0) (hFK : Fprev (Fin.last K) = 1)
    (Fnext : Fin (K + 1) → ℝ) : Fnext = sFdmStep K τ M Fprev ↔
      Fnext 0 = 0 ∧ Fnext (Fin.last K) = 1 ∧ sFdmEquation K τ M Fprev Fnext := by
  have hdet : IsUnit (sFdmStepMatrix K τ M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isMonotone_sFdmStepMatrix K hτ.le M).isUnit
  have hstep : Fnext = sFdmStep K τ M Fprev ↔ sFdmStepMatrix K τ M *ᵥ Fnext = Fprev := by
    constructor <;> intro h
    · rw [h, sFdmStepMatrix_mulVec_sFdmStep K hτ.le M Fprev]
    · rw [sFdmStep_apply, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
  rw [hstep, sFdmStepMatrix_mulVec_eq_iff hK hτ M Fprev Fnext, hF0, hFK]

/-- Unconditional $\ell_\infty$ stability across all iterations `sFdmIter`. -/
theorem norm_sFdmIter_le (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ)
    (n : ℕ) : ‖sFdmIter K τ M F₀ n‖ ≤ ‖F₀‖ := by
  have hstep : ∀ F : Fin (K + 1) → ℝ, ‖sFdmStep K τ M F‖ ≤ ‖F‖ := fun F ↦ by
    have hm : ∀ i : Fin (K + 1), (1 : ℝ) ≤ (sFdmStepMatrix K τ M).rowDomMargin i := fun i ↦ by
      rw [rowDomMargin_sFdmStepMatrix_eq_one K hτ M i]
    simpa [sFdmStep_apply] using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin zero_lt_one hm F
  induction n with
  | zero => simp
  | succ k ih => rw [sFdmIter_succ]; exact (hstep _).trans ih

/-- Positivity preservation across all iterations `sFdmIter`. -/
theorem sFdmIter_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F₀ : Fin (K + 1) → ℝ}
    (hF : ∀ i, 0 ≤ F₀ i) (n : ℕ) (i : Fin (K + 1)) : 0 ≤ sFdmIter K τ M F₀ n i := by
  induction n generalizing i with
  | zero => exact hF i
  | succ k ih =>
    rw [sFdmIter_succ, sFdmStep_apply]
    exact (isMonotone_sFdmStepMatrix K hτ M).inv_isEntrywiseNonneg.mulVec_nonneg ih i

/-- Unit-interval `[0, 1]`-invariance across all iterations `sFdmIter`. -/
theorem sFdmIter_mem_Icc (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F₀ : Fin (K + 1) → ℝ}
    (hF : ∀ i, F₀ i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (i : Fin (K + 1)) :
    sFdmIter K τ M F₀ n i ∈ Set.Icc (0 : ℝ) 1 := by
  have hstep : ∀ F : Fin (K + 1) → ℝ, (∀ j, F j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ j, sFdmStep K τ M F j ∈ Set.Icc (0 : ℝ) 1 := fun F hFj j ↦ by
    have hnn := (isMonotone_sFdmStepMatrix K hτ M).inv_isEntrywiseNonneg.mulVec_nonneg
      (fun k ↦ (hFj k).1) j
    have hsub : 0 ≤ (sFdmStepMatrix K τ M)⁻¹ *ᵥ ((fun _ ↦ (1 : ℝ)) - F) := fun k ↦
      (isMonotone_sFdmStepMatrix K hτ M).inv_isEntrywiseNonneg.mulVec_nonneg
        (fun l ↦ sub_nonneg.mpr (hFj l).2) k
    have hdet : IsUnit (sFdmStepMatrix K τ M).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isMonotone_sFdmStepMatrix K hτ M).isUnit
    have hone : (sFdmStepMatrix K τ M)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
      conv_lhs => rw [← sFdmStepMatrix_mulVec_one K τ M]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hle := hsub j
    rw [Pi.zero_apply, Matrix.mulVec_sub, hone, Pi.sub_apply, sub_nonneg] at hle
    exact ⟨hnn, hle⟩
  induction n generalizing i with
  | zero => exact hF i
  | succ k ih => rw [sFdmIter_succ]; exact hstep _ ih i

/-- Total discrete probability conservation across all iterations `sFdmIter`. -/
theorem discreteTotalProb_sFdmIter (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ)
    {F₀ : Fin (K + 1) → ℝ} (hF0 : F₀ 0 = 0) (hFK : F₀ (Fin.last K) = 1) (n : ℕ) :
    discreteTotalProb K (sFdmIter K τ M F₀ n) = 1 := by
  have hdet : IsUnit (sFdmStepMatrix K τ M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isMonotone_sFdmStepMatrix K hτ M).isUnit
  have hbd : ∀ k : ℕ, sFdmIter K τ M F₀ k 0 = 0 ∧ sFdmIter K τ M F₀ k (Fin.last K) = 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨hF0, hFK⟩
    | succ m ih =>
      rw [sFdmIter_succ]
      have hmul : sFdmStepMatrix K τ M *ᵥ sFdmStep K τ M (sFdmIter K τ M F₀ m) =
          sFdmIter K τ M F₀ m := by
        rw [sFdmStep_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      have h0 := (sFdmStepMatrix_mulVec_apply_bdry K τ M _).1.symm.trans (congrFun hmul 0)
      have hK := (sFdmStepMatrix_mulVec_apply_bdry K τ M _).2.symm.trans
        (congrFun hmul (Fin.last K))
      exact ⟨h0.trans ih.1, hK.trans ih.2⟩
  rw [discreteTotalProb_eq_sub, (hbd n).2, (hbd n).1, sub_zero]

/-- Exact agreement of `sFdmResidual` and `rFdmResidual` on strictly interior nodes
`2 ≤ i.1 ≤ K - 2`. -/
theorem sFdmResidual_sub_rFdmResidual_interior {K : ℕ} (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) {i : Fin (K + 1)} (hi2 : 2 ≤ i.1) (hiK : i.1 ≤ K - 2) :
    sFdmResidual K τ M Fprev Fnext i = rFdmResidual K τ M Fprev Fnext i := by
  rw [sFdmResidual_apply, rFdmResidual_apply,
    sFdmDiffCoeff_eq_rFdmDiffCoeff_of_interior hi2 (by omega),
    sFdmDiffCoeff_eq_rFdmDiffCoeff_of_interior (by omega) (by omega)]

/-- Exact left boundary residual discrepancy `\Lambda_1 = \frac{1}{2}(1 - \frac{h}{2}) D_h F_1`
between `sFDM` and `rFDM` at node `i = 1` when `3 ≤ K`. -/
theorem sFdmResidual_sub_rFdmResidual_one {K : ℕ} (hK : 3 ≤ K) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) : sFdmResidual K τ M Fprev Fnext ⟨1, by omega⟩ -
      rFdmResidual K τ M Fprev Fnext ⟨1, by omega⟩ =
      (1 / 2) * (1 - gridStep K / 2) * forwardDiff K Fnext 1 := by
  have hh : gridStep K ≠ 0 := gridStep_ne_zero (by omega)
  rw [sFdmResidual_apply, rFdmResidual_apply]; dsimp only
  rw [sFdmDiffCoeff_eq_rFdmDiffCoeff_of_interior (K := K) (i := 2) (by omega) (by omega),
    rFdmDiffCoeff_one, zero_mul, sub_zero, sFdmDiffCoeff_one_eq (by omega)]
  field_simp [hh]; ring

/-- Exact right boundary residual discrepancy `\Lambda_{K-1} = -\frac{1}{2} x_{K-1/2} D_h F_K`
between `sFDM` and `rFDM` at node `i = K - 1` when `3 ≤ K`. -/
theorem sFdmResidual_sub_rFdmResidual_pred {K : ℕ} (hK : 3 ≤ K) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) : sFdmResidual K τ M Fprev Fnext ⟨K - 1, by omega⟩ -
      rFdmResidual K τ M Fprev Fnext ⟨K - 1, by omega⟩ =
      -((1 / 2) * midPoint K K * forwardDiff K Fnext K) := by
  have hh : gridStep K ≠ 0 := gridStep_ne_zero (by omega)
  rw [sFdmResidual_apply, rFdmResidual_apply]; dsimp only
  rw [show K - 1 + 1 = K by omega,
    sFdmDiffCoeff_eq_rFdmDiffCoeff_of_interior (K := K) (i := K - 1) (by omega) (by omega),
    rFdmDiffCoeff_self, zero_mul, zero_sub, sFdmDiffCoeff_self_eq (by omega)]
  field_simp [hh]; ring

private lemma sum_range_pos_sub_sFdm (m : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, (if 0 < i then g (i + 1) - g i else 0) =
      if m ≤ 1 then 0 else g m - g 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases k with _ | k
    · simp
    · rcases k with _ | k
      · simp
      · simp only [show ¬ (k + 2 ≤ 1) by omega, show ¬ (k + 2 + 1 ≤ 1) by omega, ↓reduceIte,
          show 0 < k + 2 by omega]; ring

/-- Exact one-step discrete expectation discrepancy for pure-drift `sFDM` (`2 ≤ K`, `0 < τ`). -/
theorem discreteExpectation_sFdmStep_pureDrift_sub {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (Fprev : Fin (K + 1) → ℝ) :
    discreteExpectation K (sFdmStep K τ (fun _ ↦ 0) Fprev) - discreteExpectation K Fprev =
      -τ * ((gridStep K / 2) * (1 - gridStep K / 2)) *
        (forwardDiff K (sFdmStep K τ (fun _ ↦ 0) Fprev) K -
          forwardDiff K (sFdmStep K τ (fun _ ↦ 0) Fprev) 1) := by
  let Fnext := sFdmStep K τ (fun _ ↦ 0) Fprev
  have hsys := sFdmStepMatrix_mulVec_sFdmStep K hτ.le (fun _ ↦ 0) Fprev
  let g : ℕ → ℝ := fun i ↦ sFdmDiffCoeff K i * forwardDiff K Fnext i
  have hterm : ∀ i : Fin (K + 1),
      (if 0 < i.1 ∧ i.1 < K then Fnext i * gridStep K else 0) -
          (if 0 < i.1 ∧ i.1 < K then Fprev i * gridStep K else 0) =
        τ * (if 0 < i.1 ∧ i.1 < K then g (i.1 + 1) - g i.1 else 0) := fun i ↦ by
    by_cases hi : 0 < i.1 ∧ i.1 < K
    · simp only [hi, and_self, ↓reduceIte]
      have hres := ((sFdmStepMatrix_mulVec_eq_iff (by omega) hτ (fun _ ↦ 0) Fprev Fnext).mp
        hsys).2.2 i hi.1 hi.2
      rw [sFdmResidual_apply, zero_mul, add_zero] at hres
      have h1 : Fnext i - Fprev i = ((g (i.1 + 1) - g i.1) / gridStep K) * τ :=
        (div_eq_iff hτ.ne').mp (sub_eq_zero.mp hres)
      calc Fnext i * gridStep K - Fprev i * gridStep K = (Fnext i - Fprev i) * gridStep K := by ring
        _ = τ * (g (i.1 + 1) - g i.1) := by
            rw [h1, mul_right_comm, div_mul_cancel₀ _ (gridStep_ne_zero (by omega))]; ring
    · simp only [hi, ↓reduceIte, sub_self, mul_zero]
  have hsum_tele :
      ∑ i : Fin (K + 1), (if 0 < i.1 ∧ i.1 < K then g (i.1 + 1) - g i.1 else 0) = g K - g 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if 0 < i ∧ i < K then g (i + 1) - g i else 0),
      Finset.sum_range_succ]
    have hprefix : ∑ i ∈ Finset.range K, (if 0 < i ∧ i < K then g (i + 1) - g i else 0) =
        ∑ i ∈ Finset.range K, (if 0 < i then g (i + 1) - g i else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    rw [show (if 0 < K ∧ K < K then g (K + 1) - g K else 0) = 0 by simp, add_zero, hprefix,
      sum_range_pos_sub_sFdm, show (if K ≤ 1 then 0 else g K - g 1) = g K - g 1 by
        simp [show ¬ (K ≤ 1) by omega]]
  have hsum_diff :
      (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then Fnext i * gridStep K else 0) -
          (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then Fprev i * gridStep K else 0) =
        τ * (g K - g 1) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hterm, ← Finset.mul_sum, hsum_tele]
  have hbd0 : Fnext 0 = Fprev 0 :=
    (sFdmStepMatrix_mulVec_apply_bdry K τ (fun _ ↦ 0) Fnext).1.symm.trans (congrFun hsys 0)
  have hbdK : Fnext (Fin.last K) = Fprev (Fin.last K) :=
    (sFdmStepMatrix_mulVec_apply_bdry K τ (fun _ ↦ 0) Fnext).2.symm.trans
      (congrFun hsys (Fin.last K))
  have hg_diff : g K - g 1 = ((gridStep K / 2) * (1 - gridStep K / 2)) *
      (forwardDiff K Fnext K - forwardDiff K Fnext 1) := by
    dsimp only [g]; rw [sFdmDiffCoeff_self_eq_one (by omega), sFdmDiffCoeff_one_eq (by omega)]; ring
  rw [hg_diff] at hsum_diff
  change discreteExpectation K Fnext - discreteExpectation K Fprev =
      -τ * ((gridStep K / 2) * (1 - gridStep K / 2)) *
        (forwardDiff K Fnext K - forwardDiff K Fnext 1)
  rw [discreteExpectation_apply, discreteExpectation_apply, hbd0, hbdK]; linarith [hsum_diff]

/-- Jump-difference form of the pure-drift `sFDM` expectation discrepancy (`2 ≤ K`, `0 < τ`). -/
theorem discreteExpectation_sFdmStep_pureDrift_sub_jump {K : ℕ} (hK : 2 ≤ K) {τ : ℝ}
    (hτ : 0 < τ) (Fprev : Fin (K + 1) → ℝ) :
    let Fnext := sFdmStep K τ (fun _ ↦ 0) Fprev
    discreteExpectation K Fnext - discreteExpectation K Fprev =
      -τ * ((1 / 2) * (1 - gridStep K / 2)) *
        ((Fnext (Fin.last K) - Fnext ⟨K - 1, by omega⟩) - (Fnext ⟨1, by omega⟩ - Fnext 0)) := by
  intro Fnext
  have hh : gridStep K ≠ 0 := gridStep_ne_zero (by omega)
  rw [discreteExpectation_sFdmStep_pureDrift_sub hK hτ Fprev,
    forwardDiff_of_mem Fnext (by omega) le_rfl, forwardDiff_of_mem Fnext le_rfl (by omega),
    show (⟨K, by omega⟩ : Fin (K + 1)) = Fin.last K from rfl,
    show (⟨1 - 1, by omega⟩ : Fin (K + 1)) = 0 from rfl]
  field_simp [hh]

/-- Concrete `K = 3, τ = 1` pure-drift counterexample showing `sFdmStep` violates conservation of
`discreteExpectation` on `F₀ = ![0, 0, 0, 1]`. -/
theorem sFdm_concrete_three_pureDrift_not_conserves_expectation :
    let F₀ : Fin 4 → ℝ := ![0, 0, 0, 1]
    discreteExpectation 3 (sFdmStep 3 1 (fun _ ↦ 0) F₀) ≠ discreteExpectation 3 F₀ := by
  let F₀ : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hF0 : F₀ 0 = 0 := by simp [F₀]
  have hFK : F₀ (Fin.last 3) = 1 := by simp [F₀, Fin.last]
  let F₁ := sFdmStep 3 1 (fun _ ↦ 0) F₀
  obtain ⟨h10, h13, heq⟩ :=
    (sFdmStep_iff_sFdmEquation (K := 3) (by decide) zero_lt_one (fun _ ↦ 0) hF0 hFK F₁).mp rfl
  have hr1 := heq 1 (by decide) (by decide); have hr2 := heq 2 (by decide) (by decide)
  have ha1 : sFdmDiffCoeff 3 1 = 5 / 36 := by
    rw [sFdmDiffCoeff_one_eq (by decide), gridStep_apply]; norm_num
  have ha2 : sFdmDiffCoeff 3 2 = 1 / 4 := by
    rw [sFdmDiffCoeff_apply, diffCoeff_apply, midPoint_apply]; norm_num
  have ha3 : sFdmDiffCoeff 3 3 = 5 / 36 := by
    rw [sFdmDiffCoeff_self_eq_one (by decide), ha1]
  have hfd1 : forwardDiff 3 F₁ 1 = 3 * F₁ 1 := by
    rw [forwardDiff_of_mem F₁ (by decide) (by decide), gridStep_apply,
      show (⟨1 - 1, by decide⟩ : Fin 4) = 0 from rfl, h10]; norm_num; ring
  have hfd2 : forwardDiff 3 F₁ 2 = 3 * (F₁ 2 - F₁ 1) := by
    rw [forwardDiff_of_mem F₁ (by decide) (by decide), gridStep_apply]; norm_num; ring
  have hfd3 : forwardDiff 3 F₁ 3 = 3 * (1 - F₁ 2) := by
    rw [forwardDiff_of_mem F₁ (by decide) (by decide), gridStep_apply,
      show (⟨3, by decide⟩ : Fin 4) = Fin.last 3 from rfl, h13]; norm_num; ring
  rw [sFdmResidual_apply] at hr1 hr2
  rw [show (1 : Fin 4).1 = 1 from rfl, ha1, ha2, hfd1, hfd2, gridStep_apply,
    show F₀ 1 = 0 by norm_num [F₀], zero_mul, add_zero] at hr1
  rw [show (2 : Fin 4).1 = 2 from rfl, ha2, ha3, hfd2, hfd3, gridStep_apply,
    show F₀ 2 = 0 by norm_num [F₀], zero_mul, add_zero] at hr2
  have hval1 : F₁ 1 = 5 / 27 := by linarith
  have hval2 : F₁ 2 = 10 / 27 := by linarith
  have hexp1 : discreteExpectation 3 F₁ = 35 / 54 := by
    rw [discreteExpectation_apply, h10, h13, gridStep_apply, Fin.sum_univ_four]
    norm_num [Fin.last]; linarith
  have hexp0 : discreteExpectation 3 F₀ = 5 / 6 := by
    rw [discreteExpectation_apply, gridStep_apply, Fin.sum_univ_four]; norm_num [F₀, Fin.last]
  change discreteExpectation 3 F₁ ≠ discreteExpectation 3 F₀; rw [hexp1, hexp0]; norm_num

/-- Pure-drift steady-state flux constancy for `sFDM`: for `2 ≤ K`, `0 < τ`, `F 0 = 0`,
`F (Fin.last K) = 1`, if `sFdmStep K τ (fun _ ↦ 0) F = F`, then every diffusion flux
`diffCoeff (midPoint K i) * forwardDiff K F i` (`1 ≤ i ≤ K`) equals a single constant `c > 0`. -/
theorem sFdmStep_pureDrift_steady_flux_const {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    {F : Fin (K + 1) → ℝ} (hF0 : F 0 = 0) (hFK : F (Fin.last K) = 1)
    (hsteady : sFdmStep K τ (fun _ ↦ 0) F = F) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 1 ≤ i → i ≤ K →
      diffCoeff (midPoint K i) * forwardDiff K F i = c := by
  have heq := ((sFdmStep_iff_sFdmEquation (by omega) hτ (fun _ ↦ 0) hF0 hFK F).mp hsteady.symm).2.2
  let flux : ℕ → ℝ := fun m ↦ diffCoeff (midPoint K m) * forwardDiff K F m
  have hflux_step : ∀ m : ℕ, 1 ≤ m → m < K → flux (m + 1) = flux m := fun m hm1 hmK ↦ by
    have hres := heq ⟨m, by omega⟩ hm1 hmK
    rw [sFdmResidual_apply, sub_self, zero_div, zero_sub, zero_mul, add_zero, neg_eq_zero] at hres
    have hnum := (div_eq_zero_iff.mp hres).resolve_right (gridStep_ne_zero (by omega))
    dsimp only [flux]; rw [← sFdmDiffCoeff_apply K (m + 1), ← sFdmDiffCoeff_apply K m]; linarith
  have hflux_const : ∀ m : ℕ, 1 ≤ m → m ≤ K → flux m = flux 1 := fun m hm1 hmK ↦ by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm1 with hk1 | hk1
      · rw [← hk1]
      · rw [hflux_step k (by omega) (by omega), ih (by omega) (by omega)]
  let W : ℝ := ∑ m : Fin K, gridStep K / diffCoeff (midPoint K (m.1 + 1))
  have hW_pos : 0 < W := Finset.sum_pos' (fun m _ ↦ div_nonneg (gridStep_pos (by omega)).le
    (diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo (by omega) m.isLt)).le)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, div_pos (gridStep_pos (by omega))
      (diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo le_rfl (by omega)))⟩
  have htele : ∑ m : Fin K, (F m.succ - F m.castSucc) = 1 := by
    have htp := discreteTotalProb_eq_sub K F
    rw [discreteTotalProb_apply] at htp; simp_rw [discreteCellProb_apply] at htp
    rw [htp, hFK, hF0, sub_zero]
  have hsum_flux : ∑ m : Fin K, (F m.succ - F m.castSucc) = flux 1 * W := by
    calc ∑ m : Fin K, (F m.succ - F m.castSucc)
        = ∑ m : Fin K, gridStep K * forwardDiff K F (m.1 + 1) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [forwardDiff_of_mem F (by omega) m.isLt,
              show (⟨m.1 + 1, by omega⟩ : Fin (K + 1)) = m.succ from Fin.ext (by simp),
              show (⟨m.1 + 1 - 1, by omega⟩ : Fin (K + 1)) = m.castSucc from Fin.ext (by simp),
              mul_div_cancel₀ _ (gridStep_ne_zero (by omega))]
      _ = ∑ m : Fin K, flux 1 * (gridStep K / diffCoeff (midPoint K (m.1 + 1))) :=
          Finset.sum_congr rfl fun m _ ↦ by
            have ha := diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo (K := K) (i := m.1 + 1)
              (by omega) m.isLt)
            have hfm := hflux_const (m.1 + 1) (by omega) m.isLt
            dsimp only [flux] at hfm ⊢; rw [← hfm]; field_simp [ha.ne']
      _ = flux 1 * W := by rw [← Finset.mul_sum]
  have h1 : flux 1 * W = 1 := by rw [← hsum_flux, htele]
  exact ⟨flux 1, by nlinarith, hflux_const⟩

/-- Strict monotonicity and boundary-jump symmetry for pure-drift `sFDM` steady states: `sFDM`
cannot realize constant interior plateaus. -/
theorem strictMono_of_sFdmStep_pureDrift_eq_self {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    {F : Fin (K + 1) → ℝ} (hF0 : F 0 = 0) (hFK : F (Fin.last K) = 1)
    (hsteady : sFdmStep K τ (fun _ ↦ 0) F = F) :
    StrictMono F ∧ F ⟨1, by omega⟩ - F 0 = F (Fin.last K) - F ⟨K - 1, by omega⟩ := by
  obtain ⟨c, hc_pos, hflux⟩ := sFdmStep_pureDrift_steady_flux_const hK hτ hF0 hFK hsteady
  have hh : 0 < gridStep K := gridStep_pos (by omega)
  have hstep_lt : ∀ m : Fin K, F m.castSucc < F m.succ := fun m ↦ by
    have ha_pos := diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo (K := K) (i := m.1 + 1)
      (by omega) m.isLt)
    have hfm := hflux (m.1 + 1) (by omega) m.isLt
    rw [forwardDiff_of_mem F (by omega) m.isLt,
      show (⟨m.1 + 1, by omega⟩ : Fin (K + 1)) = m.succ from Fin.ext (by simp),
      show (⟨m.1 + 1 - 1, by omega⟩ : Fin (K + 1)) = m.castSucc from Fin.ext (by simp)] at hfm
    have hdiff_pos : 0 < (F m.succ - F m.castSucc) / gridStep K := by
      rw [show (F m.succ - F m.castSucc) / gridStep K =
          c / diffCoeff (midPoint K (m.1 + 1)) by rw [eq_div_iff ha_pos.ne', mul_comm, hfm]]
      exact div_pos hc_pos ha_pos
    exact sub_pos.mp ((div_pos_iff_of_pos_right hh).mp hdiff_pos)
  have hstrict : StrictMono F := by
    have hstep_d : ∀ d : ℕ, ∀ a b : Fin (K + 1), 0 < d → b.1 = a.1 + d → F a < F b := fun d ↦ by
      induction d with
      | zero => intro _ _ hd; exact absurd hd (by omega)
      | succ k ih =>
        intro a b _ hab
        rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk0
        · rw [← hk0] at hab; have hlt := hstep_lt ⟨a.1, by omega⟩
          rwa [show (⟨a.1, by omega⟩ : Fin K).castSucc = a from Fin.ext (by simp),
            show (⟨a.1, by omega⟩ : Fin K).succ = b from Fin.ext (by simp; omega)] at hlt
        · have hlt1 := ih a ⟨a.1 + k, by omega⟩ hk0 rfl
          have hlt2 := hstep_lt ⟨a.1 + k, by omega⟩
          rw [show (⟨a.1 + k, by omega⟩ : Fin K).castSucc = ⟨a.1 + k, by omega⟩ from
              Fin.ext (by simp),
            show (⟨a.1 + k, by omega⟩ : Fin K).succ = b from Fin.ext (by simp; omega)] at hlt2
          exact hlt1.trans hlt2
    intro a b hab; exact hstep_d (b.1 - a.1) a b (by omega) (by omega)
  have hbdry_eq : F ⟨1, by omega⟩ - F 0 = F (Fin.last K) - F ⟨K - 1, by omega⟩ := by
    have h1 := hflux 1 le_rfl (by omega); have hK' := hflux K (by omega) le_rfl
    have ha_eq : diffCoeff (midPoint K K) = diffCoeff (midPoint K 1) := by
      rw [← sFdmDiffCoeff_apply, ← sFdmDiffCoeff_apply, sFdmDiffCoeff_self_eq_one (by omega)]
    have ha_pos := diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo (K := K) (i := 1) le_rfl (by omega))
    rw [forwardDiff_of_mem F le_rfl (by omega),
      show (⟨1 - 1, by omega⟩ : Fin (K + 1)) = 0 from rfl] at h1
    rw [forwardDiff_of_mem F (by omega) le_rfl,
      show (⟨K, by omega⟩ : Fin (K + 1)) = Fin.last K from rfl, ha_eq] at hK'
    have hfd_eq : (F (Fin.last K) - F ⟨K - 1, by omega⟩) / gridStep K =
        (F ⟨1, by omega⟩ - F 0) / gridStep K := by
      apply (mul_left_cancel₀ ha_pos.ne'); linarith [h1, hK']
    exact ((div_left_inj₀ hh.ne').mp hfd_eq).symm
  exact ⟨hstrict, hbdry_eq⟩

end StandardFdm

end Papers.arxiv_2310_17117
