/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Papers.arxiv_2301_02386.Operators

/-!
# Ptychographic Scan Masks, Fidelity Terms, Augmented Lagrangian, and KKT Conditions

Model-level definitions and smooth calculus foundations for the AITV-regularized blind and non-blind
ptychography optimization problem (`arXiv:2301.02386v1`, `main.tex`,
Section 2 and Section 3):

1. Binary subwindow scan masks `IsBinarySubwindowMask`, pixelwise scan coverage `FullScanCoverage`,
   mask and probe-mask linear operators `maskMul`, `maskTransposeMul`, `probeMaskMul`, and
   `probeMaskAdjMul`.
2. Amplitude Gaussian metric (AGM) and intensity Poisson metric (IPM) fidelity terms
   (`FidelityMetric`, `agmScalar`, `ipmScalarReal`, `ipmScalarEReal`, `fidelityTerm`,
   `fidelityTermEReal`), global lower bounds `fidelityLowerBound`, the AITV blind objective
   `aitvBlindObjective`, and augmented Lagrangians `augLagrangian` and `augLagrangianEReal`.
3. Exact augmented-Lagrangian gradients `gradOmegaAugLagrangian` and `gradZAugLagrangian` together
   with quadratic Taylor remainders, lower bounds, and Karush–Kuhn–Tucker stationarity
   `IsKKTPoint`.

## Main declarations

- `IsBinarySubwindowMask`, `FullScanCoverage`, `maskMul`, `maskTransposeMul`, `probeMaskMul`,
  `probeMaskAdjMul`.
- `FidelityMetric`, `agmScalar`, `ipmScalarReal`, `ipmScalarEReal`, `fidelityTerm`,
  `fidelityTermEReal`, `fidelityLowerBound`, `aitvBlindObjective`, `augLagrangian`,
  `augLagrangianEReal`, `augLagrangian_ge_lowerBound`.
- `gradOmegaAugLagrangian`, `gradZAugLagrangian`, `augLagrangian_omega_sub_eq`,
  `hasGradientAt_augLagrangian_omega`, `augLagrangian_z_sub_eq`, `hasGradientAt_augLagrangian_z`,
  `IsKKTPoint`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Scan masks and coverage (`lines 226–229`): `IsBinarySubwindowMask`, `FullScanCoverage`,
  `maskMul`, `maskTransposeMul`, `probeMaskMul`, `probeMaskAdjMul`.
- AGM and IPM phase fidelity `\eqref{eq:phase_fidelity}` (`lines 240–243`), AITV blind problem
  `\eqref{eq:AITV_blind_prob}` (`line 250`), and augmented Lagrangian `\eqref{eq:blind_Lagrangian}`
  (`lines 259–264`): `FidelityMetric`, `fidelityTerm`, `fidelityTermEReal`, `aitvBlindObjective`,
  `augLagrangian`, `augLagrangianEReal`.
- Gradients `\nabla_\omega \mathcal{L}` and `\nabla_z \mathcal{L}` (`lines 319, 422–431`):
  `gradOmegaAugLagrangian`, `gradZAugLagrangian`, `hasGradientAt_augLagrangian_omega`,
  `hasGradientAt_augLagrangian_z`.
- KKT conditions `\eqref{eq:lagrange_kkt1}`–`\eqref{eq:z_kkt}` (`lines 515–527`): `IsKKTPoint`.
-/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2301_02386

section PtychographyModel

/-- A binary subwindow selection matrix `S ∈ ℝ^{m² × n²}`: all entries belong to `{0, 1}` and
every row and column sums to at most `1`. -/
def IsBinarySubwindowMask {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) : Prop :=
  (∀ p q, S p q = 0 ∨ S p q = 1) ∧ (∀ p, (∑ q, S p q) ≤ 1) ∧ (∀ q, (∑ p, S p q) ≤ 1)

theorem isBinarySubwindowMask_def {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    IsBinarySubwindowMask S =
      ((∀ p q, S p q = 0 ∨ S p q = 1) ∧ (∀ p, (∑ q, S p q) ≤ 1) ∧ (∀ q, (∑ p, S p q) ≤ 1)) :=
  rfl

theorem IsBinarySubwindowMask.nonneg {m n : ℕ} {S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ}
    (hS : IsBinarySubwindowMask S) (p : Fin (m * m)) (q : Fin (n * n)) : 0 ≤ S p q := by
  rcases hS.1 p q with h0 | h1 <;> linarith

/-- Pixel-coverage condition: every image pixel `i` is scanned by at least one mask `S j` with
column `ℓ¹` norm `‖S_j e_i‖₁ = 1`. -/
def FullScanCoverage {N m n : ℕ} (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) : Prop :=
  ∀ i : Fin (n * n), ∃ j : Fin N, (∑ p : Fin (m * m), |S j p i|) = 1

theorem fullScanCoverage_def {N m n : ℕ}
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    FullScanCoverage S = (∀ i : Fin (n * n), ∃ j : Fin N, (∑ p : Fin (m * m), |S j p i|) = 1) :=
  rfl

/-- Linear mask application `S z` on `EuclideanSpace ℂ (Fin (n * n))`. -/
noncomputable def maskMul {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    EuclideanSpace ℂ (Fin (n * n)) →L[ℝ] EuclideanSpace ℂ (Fin (m * m)) :=
  realMatrixCLM S

theorem maskMul_def {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    maskMul S = realMatrixCLM S := rfl

/-- Adjoint mask application `Sᵀ x` on `EuclideanSpace ℂ (Fin (m * m))`. -/
noncomputable def maskTransposeMul {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    EuclideanSpace ℂ (Fin (m * m)) →L[ℝ] EuclideanSpace ℂ (Fin (n * n)) :=
  realMatrixCLM Sᵀ

theorem maskTransposeMul_def {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) :
    maskTransposeMul S = realMatrixCLM Sᵀ := rfl

@[simp, grind =]
theorem maskMul_apply {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (z : EuclideanSpace ℂ (Fin (n * n))) (p : Fin (m * m)) :
    maskMul S z p = ∑ q : Fin (n * n), (S p q : ℂ) * z q := by
  rw [maskMul_def, realMatrixCLM_apply]

@[simp, grind =]
theorem maskTransposeMul_apply {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (x : EuclideanSpace ℂ (Fin (m * m))) (q : Fin (n * n)) :
    maskTransposeMul S x q = ∑ p : Fin (m * m), (S p q : ℂ) * x p := by
  rw [maskTransposeMul_def, realMatrixCLM_apply]
  simp only [transpose_apply]

theorem inner_maskMul_eq_maskTransposeMul {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (z : EuclideanSpace ℂ (Fin (n * n))) (x : EuclideanSpace ℂ (Fin (m * m))) :
    ⟪maskMul S z, x⟫_ℝ = ⟪z, maskTransposeMul S x⟫_ℝ := by
  rw [maskMul_def, maskTransposeMul_def, inner_realMatrixCLM]

private lemma sum_norm_sq_binaryRow {m n : ℕ} {S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ}
    (hS : IsBinarySubwindowMask S) (z : EuclideanSpace ℂ (Fin (n * n))) (p : Fin (m * m)) :
    ‖maskMul S z p‖ ^ 2 = ∑ q : Fin (n * n), S p q * ‖z q‖ ^ 2 := by
  by_cases hzero : ∀ q, S p q = 0
  · simp [maskMul_apply, hzero]
  · push Not at hzero
    obtain ⟨q₀, hq₀⟩ := hzero
    have hq₀1 : S p q₀ = 1 := (hS.1 p q₀).resolve_left hq₀
    have hother : ∀ q ≠ q₀, S p q = 0 := fun q hne ↦ by
      rcases hS.1 p q with h0 | h1
      · exact h0
      · exfalso
        have hsum : S p q + S p q₀ ≤ ∑ q', S p q' := by
          have : S p q + S p q₀ = ∑ q' ∈ ({q, q₀} : Finset (Fin (n * n))), S p q' := by
            rw [Finset.sum_pair hne]
          rw [this]
          exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ hS.nonneg p r
        linarith [hS.2.1 p]
    have hval : maskMul S z p = z q₀ := by
      rw [maskMul_apply, Finset.sum_eq_single q₀ (fun q _ hne ↦ by simp [hother q hne]) (by simp)]
      simp [hq₀1]
    have hrhs : ∑ q : Fin (n * n), S p q * ‖z q‖ ^ 2 = ‖z q₀‖ ^ 2 := by
      rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ by simp [hother q hne]) (by simp)]
      simp [hq₀1]
    rw [hval, hrhs]

theorem IsBinarySubwindowMask.norm_maskMul_le {m n : ℕ}
    {S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hS : IsBinarySubwindowMask S)
    (z : EuclideanSpace ℂ (Fin (n * n))) :
    ‖maskMul S z‖ ≤ ‖z‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) ?_
  calc ‖maskMul S z‖ ^ 2
      = ∑ p : Fin (m * m), ‖maskMul S z p‖ ^ 2 := norm_sq_eq_sum_norm_sq _
    _ = ∑ p : Fin (m * m), ∑ q : Fin (n * n), S p q * ‖z q‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ sum_norm_sq_binaryRow hS z p
    _ = ∑ q : Fin (n * n), (∑ p : Fin (m * m), S p q) * ‖z q‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ q : Fin (n * n), 1 * ‖z q‖ ^ 2 :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hS.2.2 q) (sq_nonneg _)
    _ = ‖z‖ ^ 2 := by simp [norm_sq_eq_sum_norm_sq]

theorem IsBinarySubwindowMask.norm_maskMul_opNorm_le_one {m n : ℕ}
    {S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hS : IsBinarySubwindowMask S) :
    ‖maskMul S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [one_mul] using hS.norm_maskMul_le z

theorem IsBinarySubwindowMask.norm_maskTransposeMul_le {m n : ℕ}
    {S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hS : IsBinarySubwindowMask S)
    (x : EuclideanSpace ℂ (Fin (m * m))) :
    ‖maskTransposeMul S x‖ ≤ ‖x‖ := by
  by_cases h0 : maskTransposeMul S x = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  have hpos : 0 < ‖maskTransposeMul S x‖ := norm_pos_iff.2 h0
  have hsq : ‖maskTransposeMul S x‖ ^ 2 ≤ ‖maskTransposeMul S x‖ * ‖x‖ := by
    calc ‖maskTransposeMul S x‖ ^ 2
        = ⟪maskTransposeMul S x, maskTransposeMul S x⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪maskMul S (maskTransposeMul S x), x⟫_ℝ :=
          (inner_maskMul_eq_maskTransposeMul S _ _).symm
      _ ≤ ‖maskMul S (maskTransposeMul S x)‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖maskTransposeMul S x‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hS.norm_maskMul_le _) (norm_nonneg x)
  nlinarith

theorem IsBinarySubwindowMask.norm_maskMul_apply_le_linfNorm {m n : ℕ}
    {S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hS : IsBinarySubwindowMask S)
    (z : EuclideanSpace ℂ (Fin (n * n))) (p : Fin (m * m)) :
    ‖maskMul S z p‖ ≤ linfNorm z := by
  calc ‖maskMul S z p‖ = ‖∑ q : Fin (n * n), (S p q : ℂ) * z q‖ := by rw [maskMul_apply]
    _ ≤ ∑ q : Fin (n * n), ‖(S p q : ℂ) * z q‖ := norm_sum_le _ _
    _ = ∑ q : Fin (n * n), S p q * ‖z q‖ :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS.nonneg p q)]
    _ ≤ ∑ q : Fin (n * n), S p q * linfNorm z :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (norm_apply_le_linfNorm z q) (hS.nonneg p q)
    _ = (∑ q : Fin (n * n), S p q) * linfNorm z := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * linfNorm z := mul_le_mul_of_nonneg_right (hS.2.1 p) (linfNorm_nonneg z)
    _ = linfNorm z := one_mul _

theorem IsBinarySubwindowMask.linfNorm_maskMul_le {m n : ℕ}
    {S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ} (hS : IsBinarySubwindowMask S)
    (z : EuclideanSpace ℂ (Fin (n * n))) :
    linfNorm (maskMul S z) ≤ linfNorm z :=
  (linfNorm_le_iff _ (linfNorm_nonneg z)).2 fun p ↦ hS.norm_maskMul_apply_le_linfNorm z p

/-- Probe-mask product `P_j z = ω ∘ (S_j z)`. -/
noncomputable def probeMaskMul {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  vecMul ω (maskMul S z)

theorem probeMaskMul_def {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n))) :
    probeMaskMul S ω z = vecMul ω (maskMul S z) := rfl

@[simp, grind =]
theorem probeMaskMul_apply {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (p : Fin (m * m)) :
    probeMaskMul S ω z p = ω p * maskMul S z p := rfl

theorem probeMaskMul_sub_right {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z₁ z₂ : EuclideanSpace ℂ (Fin (n * n))) :
    probeMaskMul S ω (z₁ - z₂) = probeMaskMul S ω z₁ - probeMaskMul S ω z₂ := by
  simp only [probeMaskMul_def, map_sub, vecMul_sub]

/-- Adjoint probe-mask action `P_j^* x = S_jᵀ (ω^* ∘ x)`. -/
noncomputable def probeMaskAdjMul {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω x : EuclideanSpace ℂ (Fin (m * m))) : EuclideanSpace ℂ (Fin (n * n)) :=
  maskTransposeMul S (vecMul (vecConj ω) x)

theorem probeMaskAdjMul_def {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω x : EuclideanSpace ℂ (Fin (m * m))) :
    probeMaskAdjMul S ω x = maskTransposeMul S (vecMul (vecConj ω) x) := rfl

@[simp, grind =]
theorem probeMaskAdjMul_apply {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω x : EuclideanSpace ℂ (Fin (m * m))) (q : Fin (n * n)) :
    probeMaskAdjMul S ω x q = ∑ p : Fin (m * m), (S p q : ℂ) * (star (ω p) * x p) := by
  rw [probeMaskAdjMul_def, maskTransposeMul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ by rw [vecMul_apply, vecConj_apply]

theorem inner_probeMaskMul_eq_adj {m n : ℕ} (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (x : EuclideanSpace ℂ (Fin (m * m))) :
    ⟪probeMaskMul S ω z, x⟫_ℝ = ⟪z, probeMaskAdjMul S ω x⟫_ℝ := by
  rw [probeMaskMul_def, probeMaskAdjMul_def, inner_vecMul_left_real,
    inner_maskMul_eq_maskTransposeMul]

/-- Fidelity data term selector: amplitude Gaussian metric (AGM) or
intensity Poisson metric (IPM). -/
inductive FidelityMetric : Type
  | agm
  | ipm
  deriving DecidableEq

/-- Scalar AGM fidelity term `1/2 * (r - √d)²`. -/
noncomputable def agmScalar (d r : ℝ) : ℝ :=
  1 / 2 * (r - Real.sqrt d) ^ 2

theorem agmScalar_def (d r : ℝ) : agmScalar d r = 1 / 2 * (r - Real.sqrt d) ^ 2 := rfl

theorem agmScalar_nonneg (d r : ℝ) : 0 ≤ agmScalar d r := by
  rw [agmScalar_def]; positivity

/-- Scalar real-valued IPM fidelity term `1/2 * (r² - d log r²)`, returning `1/2 * r²`
when `d = 0`. -/
noncomputable def ipmScalarReal (d r : ℝ) : ℝ :=
  1 / 2 * (r ^ 2 - if d = 0 then 0 else d * Real.log (r ^ 2))

theorem ipmScalarReal_def (d r : ℝ) :
    ipmScalarReal d r = 1 / 2 * (r ^ 2 - if d = 0 then 0 else d * Real.log (r ^ 2)) := rfl

theorem ipmScalarReal_ge {d : ℝ} (hd : 0 ≤ d) {r : ℝ} (hr : d = 0 ∨ r ≠ 0) :
    (if d = 0 then 0 else 1 / 2 * (d - d * Real.log d)) ≤ ipmScalarReal d r := by
  rw [ipmScalarReal_def]
  by_cases hd0 : d = 0
  · subst hd0; simp only [↓reduceIte, sub_zero]; positivity
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hr_ne : r ≠ 0 := hr.resolve_left hd0
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr2_pos hd_pos)
    rw [Real.log_div hr2_pos.ne' hd_pos.ne'] at hlog
    have hmul : d * (Real.log (r ^ 2) - Real.log d) ≤ d * (r ^ 2 / d - 1) :=
      mul_le_mul_of_nonneg_left hlog hd_pos.le
    have hdiv : d * (r ^ 2 / d - 1) = r ^ 2 - d := by field_simp [hd_pos.ne']
    rw [hdiv] at hmul
    linarith

/-- Extended-real scalar IPM fidelity, evaluating to `+∞` at `z = 0` when `d > 0`. -/
noncomputable def ipmScalarEReal (d : ℝ) (z : ℂ) : EReal :=
  if 0 < d ∧ z = 0 then ⊤ else ((ipmScalarReal d ‖z‖ : ℝ) : EReal)

theorem ipmScalarEReal_def (d : ℝ) (z : ℂ) :
    ipmScalarEReal d z = if 0 < d ∧ z = 0 then ⊤ else ((ipmScalarReal d ‖z‖ : ℝ) : EReal) := rfl

theorem ipmScalarEReal_ne_bot (d : ℝ) (z : ℂ) : ipmScalarEReal d z ≠ ⊥ := by
  rw [ipmScalarEReal_def]
  split_ifs
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _

/-- Scan-wise real fidelity term `B(|u|², d)`. -/
noncomputable def fidelityTerm {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    (u : EuclideanSpace ℂ (Fin (m * m))) : ℝ :=
  match metric with
  | .agm => ∑ k : Fin (m * m), agmScalar (d k) ‖u k‖
  | .ipm => ∑ k : Fin (m * m), ipmScalarReal (d k) ‖u k‖

theorem fidelityTerm_def {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    (u : EuclideanSpace ℂ (Fin (m * m))) :
    fidelityTerm metric d u =
      match metric with
      | .agm => ∑ k : Fin (m * m), agmScalar (d k) ‖u k‖
      | .ipm => ∑ k : Fin (m * m), ipmScalarReal (d k) ‖u k‖ := rfl

/-- Scan-wise extended-real fidelity term `B(|u|², d) : EReal` (returning `⊤` for IPM when some
entry has `d_k > 0` and `u_k = 0`). -/
noncomputable def fidelityTermEReal {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    (u : EuclideanSpace ℂ (Fin (m * m))) : EReal :=
  match metric with
  | .agm => ∑ k : Fin (m * m), ((agmScalar (d k) ‖u k‖ : ℝ) : EReal)
  | .ipm => ∑ k : Fin (m * m), ipmScalarEReal (d k) (u k)

theorem fidelityTermEReal_def {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    (u : EuclideanSpace ℂ (Fin (m * m))) :
    fidelityTermEReal metric d u =
      match metric with
      | .agm => ∑ k : Fin (m * m), ((agmScalar (d k) ‖u k‖ : ℝ) : EReal)
      | .ipm => ∑ k : Fin (m * m), ipmScalarEReal (d k) (u k) := rfl

private lemma coe_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

theorem fidelityTermEReal_eq_coe {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    {u : EuclideanSpace ℂ (Fin (m * m))}
    (hguard : metric = .ipm → ∀ k, 0 < d k → u k ≠ 0) :
    fidelityTermEReal metric d u = ((fidelityTerm metric d u : ℝ) : EReal) := by
  cases metric with
  | agm =>
    rw [fidelityTermEReal_def, fidelityTerm_def, coe_sum_finset]
  | ipm =>
    rw [fidelityTermEReal_def, fidelityTerm_def, coe_sum_finset]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ipmScalarEReal_def]
    have hnot : ¬(0 < d k ∧ u k = 0) := fun ⟨hdk, huk⟩ ↦ hguard rfl k hdk huk
    simp [hnot]

theorem fidelityTermEReal_ne_bot {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    (u : EuclideanSpace ℂ (Fin (m * m))) : fidelityTermEReal metric d u ≠ ⊥ := by
  cases metric with
  | agm =>
    rw [fidelityTermEReal_def, ← coe_sum_finset]
    exact EReal.coe_ne_bot _
  | ipm =>
    rw [fidelityTermEReal_def]
    exact ereal_sum_ne_bot _ _ fun k _ ↦ ipmScalarEReal_ne_bot (d k) (u k)

/-- Global lower bound constant for a single scan fidelity term under `0 ≤ d k`. -/
noncomputable def fidelityLowerBound {m : ℕ} (metric : FidelityMetric)
    (d : Fin (m * m) → ℝ) : ℝ :=
  match metric with
  | .agm => 0
  | .ipm => ∑ k : Fin (m * m), if d k = 0 then 0 else 1 / 2 * (d k - d k * Real.log (d k))

theorem fidelityLowerBound_def {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ) :
    fidelityLowerBound metric d =
      match metric with
      | .agm => 0
      | .ipm => ∑ k : Fin (m * m), if d k = 0 then 0 else 1 / 2 * (d k - d k * Real.log (d k)) :=
  rfl

theorem fidelityTerm_ge_lowerBound {m : ℕ} (metric : FidelityMetric) {d : Fin (m * m) → ℝ}
    (hd : ∀ k, 0 ≤ d k) (u : EuclideanSpace ℂ (Fin (m * m)))
    (hguard : metric = .ipm → ∀ k, 0 < d k → u k ≠ 0) :
    fidelityLowerBound metric d ≤ fidelityTerm metric d u := by
  cases metric with
  | agm =>
    rw [fidelityLowerBound_def, fidelityTerm_def]
    exact Finset.sum_nonneg fun k _ ↦ agmScalar_nonneg (d k) ‖u k‖
  | ipm =>
    rw [fidelityLowerBound_def, fidelityTerm_def]
    refine Finset.sum_le_sum fun k _ ↦ ipmScalarReal_ge (hd k) ?_
    by_cases hdk : d k = 0
    · exact Or.inl hdk
    · exact Or.inr (norm_ne_zero_iff.2 (hguard rfl k (lt_of_le_of_ne (hd k) (Ne.symm hdk))))

/-- AITV-regularized blind ptychography objective combining scan fidelity terms and weighted
AITV regularization. -/
noncomputable def aitvBlindObjective (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n))) : ℝ :=
  (∑ j : Fin N, fidelityTerm metric (d j) (dftEquiv m (probeMaskMul (S j) ω z))) +
    lam * aitvReg α (grad2D n z)

theorem aitvBlindObjective_def (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n))) :
    aitvBlindObjective m n N metric S d lam α ω z =
      (∑ j : Fin N, fidelityTerm metric (d j) (dftEquiv m (probeMaskMul (S j) ω z))) +
        lam * aitvReg α (grad2D n z) := rfl

/-- Augmented Lagrangian `\mathcal{L}(u, \omega, v, z, \Lambda, y)` for the constrained
splitting of the AITV blind ptychography objective. -/
noncomputable def augLagrangian (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : ℝ :=
  (∑ j : Fin N,
    (fidelityTerm metric (d j) (u j) +
      ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
      β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
    lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2

theorem augLagrangian_def (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y =
      (∑ j : Fin N,
        (fidelityTerm metric (d j) (u j) +
          ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
          β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
        lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2 := rfl

/-- Extended-real augmented Lagrangian `\mathcal{L} : \cdots → EReal` capturing the IPM domain
singularity `+∞` when `d_{j,k} > 0` and `(u_j)_k = 0`. -/
noncomputable def augLagrangianEReal (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : EReal :=
  (∑ j : Fin N, fidelityTermEReal metric (d j) (u j)) +
    (((∑ j : Fin N,
      (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
      lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2 : ℝ) : EReal)

theorem augLagrangianEReal_def (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    augLagrangianEReal m n N metric S d lam α β₁ β₂ u ω v z Λ y =
      (∑ j : Fin N, fidelityTermEReal metric (d j) (u j)) +
        (((∑ j : Fin N,
          (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
            β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
          lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ +
          β₂ / 2 * ‖v - grad2D n z‖ ^ 2 : ℝ) : EReal) :=
  rfl

theorem augLagrangianEReal_eq_coe (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (hguard : metric = .ipm → ∀ j k, 0 < d j k → u j k ≠ 0) :
    augLagrangianEReal m n N metric S d lam α β₁ β₂ u ω v z Λ y =
      ((augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y : ℝ) : EReal) := by
  rw [augLagrangianEReal_def, augLagrangian_def]
  have hf : (∑ j : Fin N, fidelityTermEReal metric (d j) (u j)) =
      ((∑ j : Fin N, fidelityTerm metric (d j) (u j) : ℝ) : EReal) := by
    rw [coe_sum_finset]
    exact Finset.sum_congr rfl fun j _ ↦ fidelityTermEReal_eq_coe metric (d j) fun hm ↦ hguard hm j
  rw [hf, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp_rw [Finset.sum_add_distrib]
  ring

theorem augLagrangian_ge_lowerBound (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 ≤ lam) (hα : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (hguard : metric = .ipm → ∀ j k, 0 < d j k → u j k ≠ 0) :
    (∑ j : Fin N, (fidelityLowerBound metric (d j) - 1 / (2 * β₁) * ‖Λ j‖ ^ 2)) -
        1 / (2 * β₂) * ‖y‖ ^ 2 ≤
      augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y := by
  rw [augLagrangian_def]
  have h1 : ∀ j : Fin N,
      fidelityLowerBound metric (d j) - 1 / (2 * β₁) * ‖Λ j‖ ^ 2 ≤
        fidelityTerm metric (d j) (u j) + ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
          β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2 := fun j ↦ by
    have hcomp := complete_square_real hβ₁.ne' (Λ j) (u j - dftEquiv m (probeMaskMul (S j) ω z))
    have hfid := fidelityTerm_ge_lowerBound metric (hd j) (u j) (fun hm ↦ hguard hm j)
    have hsq : 0 ≤ β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z) + β₁⁻¹ • Λ j‖ ^ 2 :=
      mul_nonneg (half_pos hβ₁).le (sq_nonneg _)
    linarith
  have h2 : -(1 / (2 * β₂) * ‖y‖ ^ 2) ≤
      ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2 := by
    have hcomp := complete_square_real hβ₂.ne' y (v - grad2D n z)
    have hsq : 0 ≤ β₂ / 2 * ‖v - grad2D n z + β₂⁻¹ • y‖ ^ 2 :=
      mul_nonneg (half_pos hβ₂).le (sq_nonneg _)
    linarith
  have hreg : 0 ≤ lam * aitvReg α v := mul_nonneg hlam (aitvReg_nonneg hα v)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h1 j
  linarith

/-! ### Exact Wirtinger/Real Gradients and KKT Conditions -/

/-- Exact gradient `\nabla_\omega \mathcal{L}(u, \omega, v, z, \Lambda, y)` of the augmented
Lagrangian with respect to `ω`. -/
noncomputable def gradOmegaAugLagrangian (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  -∑ j : Fin N,
    β₁ • vecMul (vecConj (maskMul (S j) z))
      ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)

theorem gradOmegaAugLagrangian_def (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m))) (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    gradOmegaAugLagrangian m n N S β₁ u ω z Λ =
      -∑ j : Fin N,
        β₁ • vecMul (vecConj (maskMul (S j) z))
          ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z) := rfl

/-- Exact gradient `\nabla_z \mathcal{L}(u, \omega, v, z, \Lambda, y)` of the augmented
Lagrangian with respect to `z`. -/
noncomputable def gradZAugLagrangian (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    EuclideanSpace ℂ (Fin (n * n)) :=
  (-∑ j : Fin N,
    β₁ • probeMaskAdjMul (S j) ω
      ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)) -
    β₂ • (grad2DTranspose n (v + β₂⁻¹ • y) + laplacian2D n z)

theorem gradZAugLagrangian_def (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y =
      (-∑ j : Fin N,
        β₁ • probeMaskAdjMul (S j) ω
          ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)) -
        β₂ • (grad2DTranspose n (v + β₂⁻¹ • y) + laplacian2D n z) := rfl

private lemma hasGradientAt_of_quad_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {g x : H} {M : ℝ} (hM : 0 ≤ M)
    (hrem : ∀ x' : H, ‖f x' - f x - ⟪g, x' - x⟫_ℝ‖ ≤ M * ‖x' - x‖ ^ 2) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (M + 1), div_pos hc (by positivity), fun x' hx' ↦ ?_⟩
  rw [dist_eq_norm] at hx'
  have h1 := hrem x'
  have h2 : M * ‖x' - x‖ ≤ c := by
    calc M * ‖x' - x‖ ≤ (M + 1) * ‖x' - x‖ := by
          gcongr; linarith [norm_nonneg (x' - x)]
      _ ≤ (M + 1) * (c / (M + 1)) := by gcongr
      _ = c := mul_div_cancel₀ _ (by positivity)
  calc ‖f x' - f x - ⟪g, x' - x⟫_ℝ‖
      ≤ M * ‖x' - x‖ ^ 2 := h1
    _ = (M * ‖x' - x‖) * ‖x' - x‖ := by ring
    _ ≤ c * ‖x' - x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem augLagrangian_omega_sub_eq (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω' ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    augLagrangian m n N metric S d lam α β₁ β₂ u ω' v z Λ y -
      augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y =
        ⟪gradOmegaAugLagrangian m n N S β₁ u ω z Λ, ω' - ω⟫_ℝ +
          β₁ / 2 * ∑ j : Fin N, ‖vecMul (ω' - ω) (maskMul (S j) z)‖ ^ 2 := by
  have hterm : ∀ j : Fin N,
      (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω' z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω' z)‖ ^ 2) -
      (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2) =
      ⟪-(β₁ • vecMul (vecConj (maskMul (S j) z))
          ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)), ω' - ω⟫_ℝ +
        β₁ / 2 * ‖vecMul (ω' - ω) (maskMul (S j) z)‖ ^ 2 := fun j ↦ by
    set w := u j + β₁⁻¹ • Λ j
    set a := probeMaskMul (S j) ω z
    set δa := vecMul (ω' - ω) (maskMul (S j) z)
    have ha_diff : probeMaskMul (S j) ω' z - a = δa := by
      simp only [a, δa, probeMaskMul_def, sub_vecMul]
    have hL : ∀ ω₀,
        ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω₀ z)⟫_ℝ +
          β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω₀ z)‖ ^ 2 =
        β₁ / 2 * ‖(dftEquiv m).symm w - probeMaskMul (S j) ω₀ z‖ ^ 2 -
          1 / (2 * β₁) * ‖Λ j‖ ^ 2 := fun ω₀ ↦ by
      have hiso :
          ‖u j - dftEquiv m (probeMaskMul (S j) ω₀ z) + β₁⁻¹ • Λ j‖ =
            ‖(dftEquiv m).symm w - probeMaskMul (S j) ω₀ z‖ := by
        calc ‖u j - dftEquiv m (probeMaskMul (S j) ω₀ z) + β₁⁻¹ • Λ j‖
            = ‖dftEquiv m ((dftEquiv m).symm w - probeMaskMul (S j) ω₀ z)‖ := by
              rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
              congr 1; simp [w]; abel
          _ = ‖(dftEquiv m).symm w - probeMaskMul (S j) ω₀ z‖ := (dftEquiv m).norm_map _
      rw [complete_square_real hβ₁, hiso]
    rw [hL ω', hL ω]
    have hsplit : (dftEquiv m).symm w - probeMaskMul (S j) ω' z =
        ((dftEquiv m).symm w - a) - δa := by
      rw [← ha_diff]; abel
    rw [hsplit, norm_sub_sq_real]
    have hinn : ⟪(dftEquiv m).symm w - a, δa⟫_ℝ =
        ⟪vecMul (vecConj (maskMul (S j) z)) ((dftEquiv m).symm w - a), ω' - ω⟫_ℝ := by
      dsimp only [δa]
      rw [vecMul_comm (ω' - ω), inner_vecMul_right_real]
    rw [inner_neg_left, real_inner_smul_left, hinn]
    ring
  rw [augLagrangian_def, augLagrangian_def]
  have hdiff_sum :
      ((∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
        ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω' z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω' z)‖ ^ 2)) +
        lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2) -
      ((∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
        ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
        lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2) =
      ∑ j : Fin N,
        ((⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω' z)⟫_ℝ +
            β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω' z)‖ ^ 2) -
          (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
            β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) := by
    simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← sum_inner, Finset.sum_neg_distrib, ← Finset.mul_sum,
    gradOmegaAugLagrangian_def]

theorem hasGradientAt_augLagrangian_omega (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ : ℝ} (hβ₁ : β₁ ≠ 0) (β₂ : ℝ)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    HasGradientAt (fun ω' ↦ augLagrangian m n N metric S d lam α β₁ β₂ u ω' v z Λ y)
      (gradOmegaAugLagrangian m n N S β₁ u ω z Λ) ω := by
  let M : ℝ := |β₁| / 2 * ∑ j : Fin N, ‖maskMul (S j) z‖ ^ 2
  refine hasGradientAt_of_quad_bound (M := M) (by positivity) fun ω' ↦ ?_
  rw [augLagrangian_omega_sub_eq m n N metric S d lam α hβ₁ u ω' ω v z Λ y]
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_nn : 0 ≤ ∑ j : Fin N, ‖vecMul (ω' - ω) (maskMul (S j) z)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_of_nonneg hsum_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc ‖vecMul (ω' - ω) (maskMul (S j) z)‖ ^ 2
      = ‖vecMul (maskMul (S j) z) (ω' - ω)‖ ^ 2 := by rw [vecMul_comm]
    _ ≤ (linfNorm (maskMul (S j) z) * ‖ω' - ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_vecMul_le_linfNorm_mul _ _) 2
    _ ≤ (‖maskMul (S j) z‖ * ‖ω' - ω‖) ^ 2 := by
        refine pow_le_pow_left₀ (mul_nonneg (linfNorm_nonneg _) (norm_nonneg _)) ?_ 2
        exact mul_le_mul_of_nonneg_right (linfNorm_le_norm _) (norm_nonneg _)
    _ = ‖maskMul (S j) z‖ ^ 2 * ‖ω' - ω‖ ^ 2 := by ring

theorem augLagrangian_z_sub_eq (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z' z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    augLagrangian m n N metric S d lam α β₁ β₂ u ω v z' Λ y -
      augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y =
        ⟪gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y, z' - z⟫_ℝ +
          (β₁ / 2 * ∑ j : Fin N, ‖probeMaskMul (S j) ω (z' - z)‖ ^ 2 +
            β₂ / 2 * ‖grad2D n (z' - z)‖ ^ 2) := by
  have h1 : ∀ j : Fin N,
      (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z')⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z')‖ ^ 2) -
      (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2) =
      ⟪-(β₁ • probeMaskAdjMul (S j) ω
          ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)), z' - z⟫_ℝ +
        β₁ / 2 * ‖probeMaskMul (S j) ω (z' - z)‖ ^ 2 := fun j ↦ by
    set w := u j + β₁⁻¹ • Λ j
    set a := probeMaskMul (S j) ω z
    set δa := probeMaskMul (S j) ω (z' - z)
    have ha_diff : probeMaskMul (S j) ω z' - a = δa :=
      (probeMaskMul_sub_right (S j) ω z' z).symm
    have hL : ∀ z₀,
        ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z₀)⟫_ℝ +
          β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z₀)‖ ^ 2 =
        β₁ / 2 * ‖(dftEquiv m).symm w - probeMaskMul (S j) ω z₀‖ ^ 2 -
          1 / (2 * β₁) * ‖Λ j‖ ^ 2 := fun z₀ ↦ by
      have hiso :
          ‖u j - dftEquiv m (probeMaskMul (S j) ω z₀) + β₁⁻¹ • Λ j‖ =
            ‖(dftEquiv m).symm w - probeMaskMul (S j) ω z₀‖ := by
        calc ‖u j - dftEquiv m (probeMaskMul (S j) ω z₀) + β₁⁻¹ • Λ j‖
            = ‖dftEquiv m ((dftEquiv m).symm w - probeMaskMul (S j) ω z₀)‖ := by
              rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
              congr 1; simp [w]; abel
          _ = ‖(dftEquiv m).symm w - probeMaskMul (S j) ω z₀‖ := (dftEquiv m).norm_map _
      rw [complete_square_real hβ₁, hiso]
    rw [hL z', hL z]
    have hsplit : (dftEquiv m).symm w - probeMaskMul (S j) ω z' =
        ((dftEquiv m).symm w - a) - δa := by
      rw [← ha_diff]; abel
    rw [hsplit, norm_sub_sq_real]
    have hinn : ⟪(dftEquiv m).symm w - a, δa⟫_ℝ =
        ⟪probeMaskAdjMul (S j) ω ((dftEquiv m).symm w - a), z' - z⟫_ℝ := by
      rw [real_inner_comm, inner_probeMaskMul_eq_adj, real_inner_comm]
    rw [inner_neg_left, real_inner_smul_left, hinn]
    ring
  have h2 :
      (⟪y, v - grad2D n z'⟫_ℝ + β₂ / 2 * ‖v - grad2D n z'‖ ^ 2) -
      (⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2) =
      ⟪-(β₂ • (grad2DTranspose n (v + β₂⁻¹ • y) + laplacian2D n z)), z' - z⟫_ℝ +
        β₂ / 2 * ‖grad2D n (z' - z)‖ ^ 2 := by
    have hL : ∀ z₀,
        ⟪y, v - grad2D n z₀⟫_ℝ + β₂ / 2 * ‖v - grad2D n z₀‖ ^ 2 =
        β₂ / 2 * ‖(v + β₂⁻¹ • y) - grad2D n z₀‖ ^ 2 - 1 / (2 * β₂) * ‖y‖ ^ 2 := fun z₀ ↦ by
      rw [complete_square_real hβ₂,
        show (v + β₂⁻¹ • y) - grad2D n z₀ = (v - grad2D n z₀) + β₂⁻¹ • y by abel]
    rw [hL z', hL z]
    have hsplit : (v + β₂⁻¹ • y) - grad2D n z' =
        ((v + β₂⁻¹ • y) - grad2D n z) - grad2D n (z' - z) := by
      rw [map_sub]; abel
    rw [hsplit, norm_sub_sq_real]
    have hinn : ⟪(v + β₂⁻¹ • y) - grad2D n z, grad2D n (z' - z)⟫_ℝ =
        ⟪grad2DTranspose n (v + β₂⁻¹ • y) + laplacian2D n z, z' - z⟫_ℝ := by
      rw [real_inner_comm, inner_grad2D_eq_grad2DTranspose, real_inner_comm, map_sub,
        laplacian2D_eq_neg_gradTranspose_comp_grad2D, ← sub_eq_add_neg]
    rw [inner_neg_left, real_inner_smul_left, hinn]
    ring
  rw [augLagrangian_def, augLagrangian_def]
  have hsum_diff :
      ((∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
        ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z')⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z')‖ ^ 2)) +
        lam * aitvReg α v + ⟪y, v - grad2D n z'⟫_ℝ + β₂ / 2 * ‖v - grad2D n z'‖ ^ 2) -
      ((∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
        ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
        lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2) =
      (∑ j : Fin N,
        ((⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z')⟫_ℝ +
            β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z')‖ ^ 2) -
          (⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
            β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2))) +
      ((⟪y, v - grad2D n z'⟫_ℝ + β₂ / 2 * ‖v - grad2D n z'‖ ^ 2) -
        (⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2)) := by
    have hs : ∀ a1 a2 c b1 b2 : ℝ, (a1 + (c + b1)) - (a2 + (c + b2)) = (a1 - a2) + (b1 - b2) :=
      fun _ _ _ _ _ ↦ by ring
    simp_rw [add_assoc]
    rw [hs, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_diff]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← sum_inner, h2, gradZAugLagrangian_def, inner_sub_left,
    inner_neg_left, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem hasGradientAt_augLagrangian_z (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    HasGradientAt (fun z' ↦ augLagrangian m n N metric S d lam α β₁ β₂ u ω v z' Λ y)
      (gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y) z := by
  let M : ℝ := |β₁| / 2 * ∑ j : Fin N, ‖maskMul (S j)‖ ^ 2 * ‖ω‖ ^ 2 + |β₂| / 2 * 8
  refine hasGradientAt_of_quad_bound (M := M) (by positivity) fun z' ↦ ?_
  rw [augLagrangian_z_sub_eq m n N metric S d lam α hβ₁ hβ₂ u ω v z' z Λ y, add_sub_cancel_left]
  have hnorm_sum :
      ‖β₁ / 2 * ∑ j : Fin N, ‖probeMaskMul (S j) ω (z' - z)‖ ^ 2 +
          β₂ / 2 * ‖grad2D n (z' - z)‖ ^ 2‖ ≤
        |β₁| / 2 * ∑ j : Fin N, ‖probeMaskMul (S j) ω (z' - z)‖ ^ 2 +
          |β₂| / 2 * ‖grad2D n (z' - z)‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (show 0 ≤ ∑ j : Fin N, ‖probeMaskMul (S j) ω (z' - z)‖ ^ 2 from
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg ‖grad2D n (z' - z)‖)]
  refine hnorm_sum.trans ?_
  have h1 : ∀ j : Fin N,
      ‖probeMaskMul (S j) ω (z' - z)‖ ^ 2 ≤ ‖maskMul (S j)‖ ^ 2 * ‖ω‖ ^ 2 * ‖z' - z‖ ^ 2 := by
    intro j
    rw [probeMaskMul_def]
    calc ‖vecMul ω (maskMul (S j) (z' - z))‖ ^ 2
        ≤ (linfNorm ω * ‖maskMul (S j) (z' - z)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_vecMul_le_linfNorm_mul _ _) 2
      _ ≤ (‖ω‖ * (‖maskMul (S j)‖ * ‖z' - z‖)) ^ 2 := by
          refine pow_le_pow_left₀ (mul_nonneg (linfNorm_nonneg _) (norm_nonneg _)) ?_ 2
          exact mul_le_mul (linfNorm_le_norm ω) ((maskMul (S j)).le_opNorm _)
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖maskMul (S j)‖ ^ 2 * ‖ω‖ ^ 2 * ‖z' - z‖ ^ 2 := by ring
  have h2 : ‖grad2D n (z' - z)‖ ^ 2 ≤ 8 * ‖z' - z‖ ^ 2 := by
    calc ‖grad2D n (z' - z)‖ ^ 2
        ≤ (Real.sqrt 8 * ‖z' - z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_grad2D_le n _) 2
      _ = 8 * ‖z' - z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  calc |β₁| / 2 * ∑ j : Fin N, ‖probeMaskMul (S j) ω (z' - z)‖ ^ 2 +
        |β₂| / 2 * ‖grad2D n (z' - z)‖ ^ 2
      ≤ |β₁| / 2 * ∑ j : Fin N, (‖maskMul (S j)‖ ^ 2 * ‖ω‖ ^ 2 * ‖z' - z‖ ^ 2) +
          |β₂| / 2 * (8 * ‖z' - z‖ ^ 2) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h1 j) (by positivity)
    _ = M * ‖z' - z‖ ^ 2 := by
        dsimp [M]; rw [← Finset.sum_mul]; ring

/-- KKT stationarity conditions for the augmented Lagrangian `\mathcal{L}` (`augLagrangian`). -/
def IsKKTPoint (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (uStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ωStar : EuclideanSpace ℂ (Fin (m * m)))
    (vStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (zStar : EuclideanSpace ℂ (Fin (n * n)))
    (ΛStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : Prop :=
  (∀ j : Fin N, uStar j = dftEquiv m (probeMaskMul (S j) ωStar zStar)) ∧
  (vStar = grad2D n zStar) ∧
  (match metric with
    | .agm => ∀ j : Fin N, ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (uStar j k)) ∧
          ∀ k, s k * ((‖uStar j k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + ΛStar j k = 0
    | .ipm => ∀ j : Fin N, (∀ k, 0 < d j k → uStar j k ≠ 0) ∧
        ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (uStar j k)) ∧
            ∀ k, s k *
                ((if d j k = 0 then ‖uStar j k‖ else ‖uStar j k‖ - d j k / ‖uStar j k‖ : ℝ) : ℂ) +
              ΛStar j k = 0) ∧
  ((-(lam⁻¹ • yStar)) ∈ VariationalAnalysis.innerLimitingSubdiff
    (fun v ↦ ((aitvReg α v : ℝ) : EReal)) vStar) ∧
  (gradOmegaAugLagrangian m n N S β₁ uStar ωStar zStar ΛStar = 0) ∧
  (gradZAugLagrangian m n N S β₁ β₂ uStar ωStar vStar zStar ΛStar yStar = 0)

theorem isKKTPoint_def (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ)
    (uStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ωStar : EuclideanSpace ℂ (Fin (m * m)))
    (vStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (zStar : EuclideanSpace ℂ (Fin (n * n)))
    (ΛStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    IsKKTPoint m n N metric S d lam α β₁ β₂ uStar ωStar vStar zStar ΛStar yStar =
      ((∀ j : Fin N, uStar j = dftEquiv m (probeMaskMul (S j) ωStar zStar)) ∧
      (vStar = grad2D n zStar) ∧
      (match metric with
        | .agm => ∀ j : Fin N, ∃ s : EuclideanSpace ℂ (Fin (m * m)),
            (∀ k, s k ∈ signSet (uStar j k)) ∧
              ∀ k, s k * ((‖uStar j k‖ - Real.sqrt (d j k) : ℝ) : ℂ) + ΛStar j k = 0
        | .ipm => ∀ j : Fin N, (∀ k, 0 < d j k → uStar j k ≠ 0) ∧
            ∃ s : EuclideanSpace ℂ (Fin (m * m)),
              (∀ k, s k ∈ signSet (uStar j k)) ∧
                ∀ k, s k * ((if d j k = 0 then ‖uStar j k‖
                    else ‖uStar j k‖ - d j k / ‖uStar j k‖ : ℝ) : ℂ) +
                  ΛStar j k = 0) ∧
      ((-(lam⁻¹ • yStar)) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun v ↦ ((aitvReg α v : ℝ) : EReal)) vStar) ∧
      (gradOmegaAugLagrangian m n N S β₁ uStar ωStar zStar ΛStar = 0) ∧
      (gradZAugLagrangian m n N S β₁ β₂ uStar ωStar vStar zStar ΛStar yStar = 0)) :=
  rfl

end PtychographyModel

end Papers.arxiv_2301_02386
