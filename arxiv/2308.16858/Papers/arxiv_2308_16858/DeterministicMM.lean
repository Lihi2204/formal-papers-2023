module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.MajorizeMinimize
public import Papers.arxiv_2308_16858.CurvatureInversion
public import Papers.arxiv_2308_16858.Majorization

/-!
# Deterministic Gradient Descent, Full MM, QR Inversion, and Subspace MM Algorithms

This module formalizes the deterministic optimization algorithms for sparse SVM training from
Sections 4.1, 4.2, 4.2.1 (including Remark 2), and 4.2.2 of Benfenati et al.,
*Majorization-Minimization for sparse SVMs* (`arXiv:2308.16858v1`), verified under standard Lean
axioms.

## Main declarations

- **Constant-stepsize gradient descent (Section 4.1)**: `gdStep`, `gdIterates`,
  `gdStep_eq_subspaceMMUpdate`, `gdIterates_succ_eq_subspaceMMUpdate`,
  `gdStep_eq_subspaceMMUpdate_steepest`, `gdIterates_succ_eq_subspaceMMUpdate_steepest`,
  `descent_gdStep`, `antitone_gdIterates`.
- **Full MM & isotropic curvature updates (Sections 4.2 & 4.2.1)**: `fullMMStep`,
  `fullMMIterates`, `fullMMStep_eq_subspaceMMUpdate`, `fullMMStep_eq_subspaceMMUpdate_of_posDef`,
  `fullMMIterates_succ_eq_subspaceMMUpdate`, `fullMMIterates_succ_eq_subspaceMMUpdate_of_posDef`,
  `isUniqueMin_fullMMStep`, `isMinOn_fullMMStep`, `isoFullMMStep`, `isoFullMMIterates`,
  `isoFullMMStep_eq_subspaceMMUpdate`, `isoFullMMIterates_succ_eq_subspaceMMUpdate`,
  `isUniqueMin_isoFullMMStep`, `isMinOn_isoFullMMStep`, `isoFullMMStep_eq_qr_spectral`,
  `isoFullMMStep_eq_thin_qr_spectral`, `isoFullMMStep_eq_thin_qr_spectral_of_lt`.
- **Subspace MM, 3MG, and Gradient MM (Section 4.2.2)**: `subspace3MGBasis`, `mm3MGStateStep`,
  `mm3MGStateIterates`, `mm3MGIterates`, `mm3MGMatrix`, `mm3MGIterates_succ_eq_subspaceMMUpdate`,
  `neg_svmGrad_mem_range_3MG`, `neg_svmGrad_mem_range_mm3MGMatrix`, `neg_svmGrad_mem_range_one`,
  `subspaceGradBasis`, `gradMMStep`, `gradMMIterates`, `gradMMStep_eq_subspaceMMUpdate`,
  `gradMMStep_eq_subspaceMMUpdate_of_posDef`, `gradMMIterates_succ_eq_subspaceMMUpdate`,
  `gradMMIterates_succ_eq_subspaceMMUpdate_of_posDef`, `neg_svmGrad_mem_range_gradBasis`.
- **MM trajectories, subspace minimization, descent & monotonicity**:
  `isMMTrajectory_fullMMIterates`, `isMMTrajectory_isoFullMMIterates`, `isMinOn_mm3MGIterates`,
  `isMinOn_gradMMStep`, `isMinOn_gradMMIterates`, `descent_fullMMStep`,
  `descent_isoFullMMStep`, `descent_mm3MGIterates`, `descent_gradMMStep`,
  `antitone_fullMMIterates`, `antitone_isoFullMMIterates`, `antitone_mm3MGIterates`,
  `antitone_gradMMIterates`.

## Source correspondence

- Section 4.1, Eq. (23): `gdStep`, `gdIterates`, `descent_gdStep`, `antitone_gdIterates`.
- Section 4.2, Eq. (24): `fullMMStep`, `fullMMIterates`, `fullMMStep_eq_subspaceMMUpdate`,
  `isUniqueMin_fullMMStep`, `isMMTrajectory_fullMMIterates`, `antitone_fullMMIterates`.
- Section 4.2.1, Eqs. (29)–(34) & Remark 2: `isoFullMMStep`, `isoFullMMIterates`,
  `isoFullMMStep_eq_subspaceMMUpdate`, `isUniqueMin_isoFullMMStep`,
  `isoFullMMStep_eq_qr_spectral`, `isoFullMMStep_eq_thin_qr_spectral`,
  `isoFullMMStep_eq_thin_qr_spectral_of_lt`, `isMMTrajectory_isoFullMMIterates`,
  `antitone_isoFullMMIterates`.
- Section 4.2.2, Eqs. (35)–(38) & special-case remarks: `subspace3MGBasis`, `mm3MGStateStep`,
  `mm3MGStateIterates`, `mm3MGIterates`, `mm3MGMatrix`, `mm3MGIterates_succ_eq_subspaceMMUpdate`,
  `neg_svmGrad_mem_range_3MG`, `neg_svmGrad_mem_range_mm3MGMatrix`, `subspaceGradBasis`,
  `gradMMStep`, `gradMMIterates`, `gradMMStep_eq_subspaceMMUpdate`,
  `neg_svmGrad_mem_range_gradBasis`, `gdStep_eq_subspaceMMUpdate`,
  `gdIterates_succ_eq_subspaceMMUpdate`, `gdStep_eq_subspaceMMUpdate_steepest`,
  `gdIterates_succ_eq_subspaceMMUpdate_steepest`, `antitone_mm3MGIterates`,
  `antitone_gradMMIterates`.

## Source typographical notes

The minor typographical shorthands `θ^{(0)} ∈ ℝ^N` and `θ^{n)}` in Section 4.1 and the
`θ^{(0)} = 0` initialization convention note in Section 4.2.2 are documented in the
corresponding declaration docstrings.
-/

public section

open Matrix Optimization Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2308_16858

/-! ### 1. Constant-Stepsize Gradient Descent -/

section GradientDescent

/-- Single constant-stepsize gradient descent step `θ - α • svmGrad x y φ η θ` on
`EuclideanSpace ℝ (Fin (N + 1))`. (The source writes `θ^{n)}` as a typo for `θ^{(n)}`.) -/
noncomputable def gdStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  θ - α • svmGrad x y φ η θ

/-- Definitional unfolding of `gdStep`. -/
theorem gdStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    gdStep x y φ η α θ = θ - α • svmGrad x y φ η θ := by rfl

/-- Constant-stepsize gradient descent iterates initialized at
`θ₀ : EuclideanSpace ℝ (Fin (N + 1))`. (The source prose writes `θ^{(0)} ∈ ℝ^N` as a
dimension typo; the augmented parameter space has dimension `N + 1`.) -/
noncomputable def gdIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    ℕ → EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec θ₀ (fun _ θ ↦ gdStep x y φ η α θ)

/-- Definitional unfolding of `gdIterates`. -/
theorem gdIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    gdIterates x y φ η α θ₀ = Nat.rec θ₀ (fun _ θ ↦ gdStep x y φ η α θ) := by rfl

@[simp, grind =] theorem gdIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    gdIterates x y φ η α θ₀ 0 = θ₀ := by rfl

@[simp, grind =] theorem gdIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    gdIterates x y φ η α θ₀ (n + 1) = gdStep x y φ η α (gdIterates x y φ η α θ₀ n) := by rfl

private lemma posDef_inv_smul_one {N : ℕ} {α : ℝ} (hα : 0 < α) :
    (α⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (inv_pos.mpr hα)

/-- Viewing constant-stepsize gradient descent with `0 < α` as a full-space `subspaceMMUpdate`
with isotropic curvature `α⁻¹ • 1`. -/
theorem gdStep_eq_subspaceMMUpdate {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) {α : ℝ} (hα : 0 < α)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    gdStep x y φ η α θ =
      subspaceMMUpdate θ (svmGrad x y φ η θ)
        (α⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
  have hinv : (α⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))⁻¹ =
      α • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul,
      Matrix.one_mul]
  rw [gdStep_def, subspaceMMUpdate_full_eq _ _ (posDef_inv_smul_one hα), hinv]
  congr 1; ext i; simp [Matrix.toEuclideanLin]

/-- One-step full-space `subspaceMMUpdate` equation for `gdIterates` when `0 < α`. -/
theorem gdIterates_succ_eq_subspaceMMUpdate {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) {α : ℝ} (hα : 0 < α)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    gdIterates x y φ η α θ₀ (n + 1) =
      subspaceMMUpdate (gdIterates x y φ η α θ₀ n)
        (svmGrad x y φ η (gdIterates x y φ η α θ₀ n))
        (α⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
  gdStep_eq_subspaceMMUpdate x y φ η hα _

/-- One-step sufficient decrease of `gdStep` via Proposition 1's descent-lemma majorant. -/
theorem descent_gdStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {a η μ α : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (hμ : svmGradLipConst x y a η ≤ μ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    svmObjective x y φ η (gdStep x y φ η α θ) +
        α * (1 - α * μ / 2) * ‖svmGrad x y φ η θ‖ ^ 2 ≤
      svmObjective x y φ η θ := by
  rw [gdStep_def]
  exact descent_of_isTangentMajorant_isoMajorant
    (isTangentMajorant_isoMajorant_svmObjective x y hφ ha hη hlip hμ θ) α

/-- Monotone nonincreasing objective values along `gdIterates` when `0 ≤ α` and `α * μ ≤ 2`. -/
theorem antitone_gdIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {a η μ α : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hlip : ∀ u v : ℝ, |deriv φ u - deriv φ v| ≤ a * |u - v|)
    (hμ : svmGradLipConst x y a η ≤ μ) (hα0 : 0 ≤ α) (hαμ : α * μ ≤ 2)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    Antitone (fun n ↦ svmObjective x y φ η (gdIterates x y φ η α θ₀ n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hdesc := descent_gdStep x y hφ ha hη hlip hμ (gdIterates x y φ η α θ₀ n) (α := α)
  have hcoeff : 0 ≤ α * (1 - α * μ / 2) * ‖svmGrad x y φ η (gdIterates x y φ η α θ₀ n)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα0 (by linarith)) (sq_nonneg _)
  rw [gdIterates_succ]
  linarith

end GradientDescent

/-! ### 2. Full MM and Isotropic Curvature Inversion Updates -/

section FullMM

/-- Single full-space MM quadratic update `θ - (curvMatrix x y ψ η ε θ)⁻¹ (svmGrad x y φ η θ)`. -/
noncomputable def fullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  θ - (curvMatrix x y ψ η ε θ)⁻¹.toEuclideanLin (svmGrad x y φ η θ)

/-- Definitional unfolding of `fullMMStep`. -/
theorem fullMMStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    fullMMStep x y φ η ψ ε θ =
      θ - (curvMatrix x y ψ η ε θ)⁻¹.toEuclideanLin (svmGrad x y φ η θ) := by rfl

/-- Full-space MM quadratic iterate sequence initialized at `θ₀`. -/
noncomputable def fullMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    ℕ → EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec θ₀ (fun _ θ ↦ fullMMStep x y φ η ψ ε θ)

/-- Definitional unfolding of `fullMMIterates`. -/
theorem fullMMIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    fullMMIterates x y φ η ψ ε θ₀ = Nat.rec θ₀ (fun _ θ ↦ fullMMStep x y φ η ψ ε θ) := by rfl

@[simp, grind =] theorem fullMMIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    fullMMIterates x y φ η ψ ε θ₀ 0 = θ₀ := by rfl

@[simp, grind =] theorem fullMMIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    fullMMIterates x y φ η ψ ε θ₀ (n + 1) =
      fullMMStep x y φ η ψ ε (fullMMIterates x y φ η ψ ε θ₀ n) := by rfl

/-- Full-space `subspaceMMUpdate` representation of `fullMMStep` under positive definiteness of
`curvMatrix`. -/
theorem fullMMStep_eq_subspaceMMUpdate_of_posDef {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) {θ : EuclideanSpace ℝ (Fin (N + 1))} (hpos : (curvMatrix x y ψ η ε θ).PosDef) :
    fullMMStep x y φ η ψ ε θ =
      subspaceMMUpdate θ (svmGrad x y φ η θ) (curvMatrix x y ψ η ε θ)
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
  rw [fullMMStep_def, subspaceMMUpdate_full_eq _ _ hpos]

/-- Full-space `subspaceMMUpdate` representation of `fullMMStep` when all feature curvature weights
`ψ (thetaW θ i) + η` and `ε` are strictly positive. -/
theorem fullMMStep_eq_subspaceMMUpdate {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ}
    {θ : EuclideanSpace ℝ (Fin (N + 1))}
    (hw : ∀ i : Fin N, 0 < ψ (thetaW θ i) + η) (hε : 0 < ε) :
    fullMMStep x y φ η ψ ε θ =
      subspaceMMUpdate θ (svmGrad x y φ η θ) (curvMatrix x y ψ η ε θ)
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
  fullMMStep_eq_subspaceMMUpdate_of_posDef x y φ η ψ ε (posDef_curvMatrix x y ψ η ε θ hw hε)

/-- One-step `subspaceMMUpdate` equation for `fullMMIterates` under positive definiteness. -/
theorem fullMMIterates_succ_eq_subspaceMMUpdate_of_posDef {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ)
    (hpos : (curvMatrix x y ψ η ε (fullMMIterates x y φ η ψ ε θ₀ n)).PosDef) :
    fullMMIterates x y φ η ψ ε θ₀ (n + 1) =
      subspaceMMUpdate (fullMMIterates x y φ η ψ ε θ₀ n)
        (svmGrad x y φ η (fullMMIterates x y φ η ψ ε θ₀ n))
        (curvMatrix x y ψ η ε (fullMMIterates x y φ η ψ ε θ₀ n))
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
  fullMMStep_eq_subspaceMMUpdate_of_posDef x y φ η ψ ε hpos

/-- One-step `subspaceMMUpdate` equation for `fullMMIterates` under strictly positive diagonal
curvature weights and `0 < ε`. -/
theorem fullMMIterates_succ_eq_subspaceMMUpdate {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    {ε : ℝ} (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ)
    (hw : ∀ i : Fin N, 0 < ψ (thetaW (fullMMIterates x y φ η ψ ε θ₀ n) i) + η)
    (hε : 0 < ε) :
    fullMMIterates x y φ η ψ ε θ₀ (n + 1) =
      subspaceMMUpdate (fullMMIterates x y φ η ψ ε θ₀ n)
        (svmGrad x y φ η (fullMMIterates x y φ η ψ ε θ₀ n))
        (curvMatrix x y ψ η ε (fullMMIterates x y φ η ψ ε θ₀ n))
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
  fullMMStep_eq_subspaceMMUpdate x y φ η ψ hw hε

/-- Unique global minimization characterization of `fullMMStep` for the anisotropic quadratic
majorant when `∀ i, 0 < ψ (thetaW θ i) + η` and `0 < ε`. -/
theorem isUniqueMin_fullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ} {θ ϑ : EuclideanSpace ℝ (Fin (N + 1))}
    (hw : ∀ i : Fin N, 0 < ψ (thetaW θ i) + η) (hε : 0 < ε) :
    IsMinOn
        (fun z ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
          (curvMatrix x y ψ η ε) z θ) Set.univ ϑ ↔
      ϑ = fullMMStep x y φ η ψ ε θ := by
  rw [fullMMStep_def]
  exact isUniqueMin_quadMajorant_full (svmObjective x y φ η) (svmGrad x y φ η)
    (posDef_curvMatrix x y ψ η ε θ hw hε) ϑ

/-- `fullMMStep` globally minimizes the anisotropic quadratic majorant when
`∀ i, 0 < ψ (thetaW θ i) + η` and `0 < ε`. -/
theorem isMinOn_fullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ} {θ : EuclideanSpace ℝ (Fin (N + 1))}
    (hw : ∀ i : Fin N, 0 < ψ (thetaW θ i) + η) (hε : 0 < ε) :
    IsMinOn
      (fun z ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
        (curvMatrix x y ψ η ε) z θ) Set.univ (fullMMStep x y φ η ψ ε θ) :=
  (isUniqueMin_fullMMStep x y φ η ψ hw hε).mpr rfl

/-- Single isotropically regularized full-space MM update
`θ - (isoCurvMatrix x y ψ η ε θ)⁻¹ (svmGrad x y φ η θ)`. -/
noncomputable def isoFullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  θ - (isoCurvMatrix x y ψ η ε θ)⁻¹.toEuclideanLin (svmGrad x y φ η θ)

/-- Definitional unfolding of `isoFullMMStep`. -/
theorem isoFullMMStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    isoFullMMStep x y φ η ψ ε θ =
      θ - (isoCurvMatrix x y ψ η ε θ)⁻¹.toEuclideanLin (svmGrad x y φ η θ) := by rfl

/-- Isotropically regularized full-space MM iterate sequence initialized at `θ₀`. -/
noncomputable def isoFullMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) : ℕ → EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec θ₀ (fun _ θ ↦ isoFullMMStep x y φ η ψ ε θ)

/-- Definitional unfolding of `isoFullMMIterates`. -/
theorem isoFullMMIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    isoFullMMIterates x y φ η ψ ε θ₀ =
      Nat.rec θ₀ (fun _ θ ↦ isoFullMMStep x y φ η ψ ε θ) := by rfl

@[simp, grind =] theorem isoFullMMIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    isoFullMMIterates x y φ η ψ ε θ₀ 0 = θ₀ := by rfl

@[simp, grind =] theorem isoFullMMIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    isoFullMMIterates x y φ η ψ ε θ₀ (n + 1) =
      isoFullMMStep x y φ η ψ ε (isoFullMMIterates x y φ η ψ ε θ₀ n) := by rfl

/-- Full-space `subspaceMMUpdate` representation of `isoFullMMStep` for arbitrary `ψ, η` whenever
`0 < ε`. -/
theorem isoFullMMStep_eq_subspaceMMUpdate {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    isoFullMMStep x y φ η ψ ε θ =
      subspaceMMUpdate θ (svmGrad x y φ η θ) (isoCurvMatrix x y ψ η ε θ)
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
  rw [isoFullMMStep_def, subspaceMMUpdate_full_eq _ _ (posDef_isoCurvMatrix x y ψ η hε θ)]

/-- One-step `subspaceMMUpdate` equation for `isoFullMMIterates` whenever `0 < ε`. -/
theorem isoFullMMIterates_succ_eq_subspaceMMUpdate {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    isoFullMMIterates x y φ η ψ ε θ₀ (n + 1) =
      subspaceMMUpdate (isoFullMMIterates x y φ η ψ ε θ₀ n)
        (svmGrad x y φ η (isoFullMMIterates x y φ η ψ ε θ₀ n))
        (isoCurvMatrix x y ψ η ε (isoFullMMIterates x y φ η ψ ε θ₀ n))
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
  isoFullMMStep_eq_subspaceMMUpdate x y φ η ψ hε _

/-- Unique global minimization characterization of `isoFullMMStep` for the isotropic curvature
majorant whenever `0 < ε`. -/
theorem isUniqueMin_isoFullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (θ ϑ : EuclideanSpace ℝ (Fin (N + 1))) :
    IsMinOn
        (fun z ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
          (isoCurvMatrix x y ψ η ε) z θ) Set.univ ϑ ↔
      ϑ = isoFullMMStep x y φ η ψ ε θ := by
  rw [isoFullMMStep_def]
  exact isUniqueMin_quadMajorant_full (svmObjective x y φ η) (svmGrad x y φ η)
    (posDef_isoCurvMatrix x y ψ η hε θ) ϑ

/-- `isoFullMMStep` globally minimizes the isotropic curvature majorant whenever `0 < ε`. -/
theorem isMinOn_isoFullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    IsMinOn
      (fun z ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
        (isoCurvMatrix x y ψ η ε) z θ) Set.univ (isoFullMMStep x y φ η ψ ε θ) :=
  (isUniqueMin_isoFullMMStep x y φ η ψ hε θ _).mpr rfl

/-- **Full-QR spectral evaluation of `isoFullMMStep` without explicit matrix inversion**:
data-only orthogonal factors `Q, U` and nonnegative eigenvalues `lam` evaluate `isoFullMMStep`
for every `φ, η, ψ, ε > 0`, and `θ` via orthogonal transforms and diagonal scaling. -/
theorem isoFullMMStep_eq_qr_spectral {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ,
    ∃ (R : Matrix (Fin (N + 1)) (Fin K) ℝ),
    ∃ U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ,
    ∃ (lam : Fin (N + 1) → ℝ),
      R.IsUpperTrapezoidal ∧
      (designMatrix x y)ᵀ = Q * R ∧
      R * Rᵀ = U * Matrix.diagonal lam * Uᵀ ∧
      (∀ j : Fin (N + 1), 0 ≤ lam j) ∧
      (Q * U) ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ ∧
      ∀ (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ}, 0 < ε →
        ∀ θ : EuclideanSpace ℝ (Fin (N + 1)),
          isoFullMMStep x y φ η ψ ε θ =
            θ - (Q * U).toEuclideanLin
              ((Matrix.diagonal
                  (fun j ↦ (2 * lam j + sigmaMaxDiag (curvDiag ψ η ε θ))⁻¹)).toEuclideanLin
                ((Q * U)ᵀ.toEuclideanLin (svmGrad x y φ η θ))) := by
  obtain ⟨Q, hQ, R, U, hU, lam, hR_trap, hQR, hRR, hlam_nn, hQU, _⟩ :=
    exists_qr_spectral_inv_designMatrix x y
  refine ⟨Q, hQ, R, U, hU, lam, hR_trap, hQR, hRR, hlam_nn, hQU, fun φ η ψ ε hε θ ↦ ?_⟩
  have hσ : 0 < sigmaMaxDiag (curvDiag ψ η ε θ) := by
    rw [curvDiag_def]
    exact pos_sigmaMaxDiag_snoc _ hε
  rw [isoFullMMStep_def, isoCurvMatrix_def]
  congr 1; ext j
  have hmv := congr_fun
    (inv_isoGramMatrix_mulVec_eq_spectral hQ hU hQR hRR hσ (svmGrad x y φ η θ).ofLp) j
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    using hmv

/-- **Thin-QR $K \times K$ spectral evaluation of `isoFullMMStep` without explicit matrix
inversion** when `K ≤ N + 1`: data-only factors `Q₁, R₁, U₁` and `lam₁ : Fin K → ℝ` evaluate
`isoFullMMStep` via orthogonal projection onto `Fin K` and its orthogonal complement. -/
theorem isoFullMMStep_eq_thin_qr_spectral {K N : ℕ} (hKN : K ≤ N + 1)
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    ∃ (Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ) (R₁ : Matrix (Fin K) (Fin K) ℝ),
    ∃ U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ,
    ∃ (lam₁ : Fin K → ℝ),
      Q₁.IsUnitaryCols ∧
      R₁.IsUpperTriangular ∧
      (designMatrix x y)ᵀ = Q₁ * R₁ ∧
      R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ ∧
      (∀ k : Fin K, 0 ≤ lam₁ k) ∧
      (Q₁ * U₁).IsUnitaryCols ∧
      ∀ (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ}, 0 < ε →
        ∀ θ : EuclideanSpace ℝ (Fin (N + 1)),
          let σ := sigmaMaxDiag (curvDiag ψ η ε θ)
          let g := svmGrad x y φ η θ
          let proj : EuclideanSpace ℝ (Fin K) := (Q₁ * U₁)ᵀ.toEuclideanLin g
          isoFullMMStep x y φ η ψ ε θ =
            θ - (σ⁻¹ • (g - (Q₁ * U₁).toEuclideanLin proj) +
              (Q₁ * U₁).toEuclideanLin
                ((Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹)).toEuclideanLin proj)) := by
  obtain ⟨Q₁, R₁, U₁, hU₁, lam₁, hQ₁, hR₁_tri, hQR₁, hR₁_spec, hlam₁_nn, hQU₁, _⟩ :=
    exists_thin_qr_spectral_inv_designMatrix hKN x y
  refine ⟨Q₁, R₁, U₁, hU₁, lam₁, hQ₁, hR₁_tri, hQR₁, hR₁_spec, hlam₁_nn, hQU₁,
    fun φ η ψ ε hε θ ↦ ?_⟩
  have hσ : 0 < sigmaMaxDiag (curvDiag ψ η ε θ) := by
    rw [curvDiag_def]
    exact pos_sigmaMaxDiag_snoc _ hε
  rw [isoFullMMStep_def, isoCurvMatrix_def]
  congr 1; ext j
  have hmv := congr_fun
    (inv_isoGramMatrix_mulVec_eq_thin_spectral hQ₁ hU₁ hQR₁ hR₁_spec hσ
      (svmGrad x y φ η θ).ofLp) j
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    using hmv

/-- Specialization of `isoFullMMStep_eq_thin_qr_spectral` to the low-sample regime `K < N`. -/
theorem isoFullMMStep_eq_thin_qr_spectral_of_lt {K N : ℕ} (hKN : K < N)
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    ∃ (Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ) (R₁ : Matrix (Fin K) (Fin K) ℝ),
    ∃ U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ,
    ∃ (lam₁ : Fin K → ℝ),
      Q₁.IsUnitaryCols ∧
      R₁.IsUpperTriangular ∧
      (designMatrix x y)ᵀ = Q₁ * R₁ ∧
      R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ ∧
      (∀ k : Fin K, 0 ≤ lam₁ k) ∧
      (Q₁ * U₁).IsUnitaryCols ∧
      ∀ (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ}, 0 < ε →
        ∀ θ : EuclideanSpace ℝ (Fin (N + 1)),
          let σ := sigmaMaxDiag (curvDiag ψ η ε θ)
          let g := svmGrad x y φ η θ
          let proj : EuclideanSpace ℝ (Fin K) := (Q₁ * U₁)ᵀ.toEuclideanLin g
          isoFullMMStep x y φ η ψ ε θ =
            θ - (σ⁻¹ • (g - (Q₁ * U₁).toEuclideanLin proj) +
              (Q₁ * U₁).toEuclideanLin
                ((Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹)).toEuclideanLin proj)) :=
  isoFullMMStep_eq_thin_qr_spectral (by omega) x y

end FullMM

/-! ### 3. Subspace Acceleration: 3MG and Gradient MM -/

section SubspaceMM3MGAndGradMM

/-- Two-column 3MG subspace basis `[-g | dPrev]` in `Matrix (Fin (N + 1)) (Fin 2) ℝ`. -/
def subspace3MGBasis {N : ℕ} (g dPrev : EuclideanSpace ℝ (Fin (N + 1))) :
    Matrix (Fin (N + 1)) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then -g i else dPrev i

/-- Definitional unfolding of `subspace3MGBasis`. -/
theorem subspace3MGBasis_def {N : ℕ} (g dPrev : EuclideanSpace ℝ (Fin (N + 1))) :
    subspace3MGBasis g dPrev = Matrix.of fun i j ↦ if j = 0 then -g i else dPrev i := by rfl

@[simp, grind =] theorem subspace3MGBasis_apply_zero {N : ℕ}
    (g dPrev : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin (N + 1)) :
    subspace3MGBasis g dPrev i 0 = -g i := by simp [subspace3MGBasis_def]

@[simp, grind =] theorem subspace3MGBasis_apply_one {N : ℕ}
    (g dPrev : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin (N + 1)) :
    subspace3MGBasis g dPrev i 1 = dPrev i := by simp [subspace3MGBasis_def]

/-- Single 3MG state transition on `(θ, θPrev)`: updates `θNext` via `subspaceMMUpdate` over
`[-svmGrad x y φ η θ | θ - θPrev]` and shifts the previous iterate to `θ`. -/
noncomputable def mm3MGStateStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1)) :=
  let D := subspace3MGBasis (svmGrad x y φ η p.1) (p.1 - p.2)
  (subspaceMMUpdate p.1 (svmGrad x y φ η p.1) (curvMatrix x y ψ η ε p.1) D, p.1)

/-- Definitional unfolding of `mm3MGStateStep`. -/
theorem mm3MGStateStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    mm3MGStateStep x y φ η ψ ε p =
      (subspaceMMUpdate p.1 (svmGrad x y φ η p.1) (curvMatrix x y ψ η ε p.1)
        (subspace3MGBasis (svmGrad x y φ η p.1) (p.1 - p.2)), p.1) := by rfl

@[simp, grind =] theorem mm3MGStateStep_fst {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    (mm3MGStateStep x y φ η ψ ε p).1 =
      subspaceMMUpdate p.1 (svmGrad x y φ η p.1) (curvMatrix x y ψ η ε p.1)
        (subspace3MGBasis (svmGrad x y φ η p.1) (p.1 - p.2)) := by rfl

@[simp, grind =] theorem mm3MGStateStep_snd {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    (mm3MGStateStep x y φ η ψ ε p).2 = p.1 := by rfl

/-- 3MG state trajectory `(θ^{(n)}, θ^{(n-1)})` initialized at `(θ₀, θ₀)`. (Note: the source
text writes `θ^{(0)} = 0` for the initialization convention; here `θ^{(-1)} = θ^{(0)}` so the
initial memory direction `θ^{(0)} - θ^{(-1)}` vanishes for any `θ₀`.) -/
noncomputable def mm3MGStateIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    ℕ → EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec (θ₀, θ₀) (fun _ p ↦ mm3MGStateStep x y φ η ψ ε p)

/-- Definitional unfolding of `mm3MGStateIterates`. -/
theorem mm3MGStateIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    mm3MGStateIterates x y φ η ψ ε θ₀ =
      Nat.rec (θ₀, θ₀) (fun _ p ↦ mm3MGStateStep x y φ η ψ ε p) := by rfl

@[simp, grind =] theorem mm3MGStateIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    mm3MGStateIterates x y φ η ψ ε θ₀ 0 = (θ₀, θ₀) := by rfl

@[simp, grind =] theorem mm3MGStateIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    mm3MGStateIterates x y φ η ψ ε θ₀ (n + 1) =
      mm3MGStateStep x y φ η ψ ε (mm3MGStateIterates x y φ η ψ ε θ₀ n) := by rfl

/-- Sequence of 3MG parameter iterates `θ^{(n)} = (mm3MGStateIterates ... n).1`. -/
noncomputable def mm3MGIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (n : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  (mm3MGStateIterates x y φ η ψ ε θ₀ n).1

/-- Definitional unfolding of `mm3MGIterates`. -/
theorem mm3MGIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    mm3MGIterates x y φ η ψ ε θ₀ n = (mm3MGStateIterates x y φ η ψ ε θ₀ n).1 := by rfl

@[simp, grind =] theorem mm3MGIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    mm3MGIterates x y φ η ψ ε θ₀ 0 = θ₀ := by rfl

/-- Second component of `mm3MGStateIterates` at `n = 0`. -/
theorem mm3MGStateIterates_snd_zero {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    (mm3MGStateIterates x y φ η ψ ε θ₀ 0).2 = θ₀ := by rfl

/-- Second component of `mm3MGStateIterates` at `n + 1` equals the previous iterate. -/
theorem mm3MGStateIterates_snd_succ {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    (mm3MGStateIterates x y φ η ψ ε θ₀ (n + 1)).2 = mm3MGIterates x y φ η ψ ε θ₀ n := by rfl

/-- Subspace matrix `D^{(n)} = [-∇Φ(θ^{(n)}) | θ^{(n)} - θ^{(n-1)}]` generated at step `n` of
3MG. -/
noncomputable def mm3MGMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (n : ℕ) : Matrix (Fin (N + 1)) (Fin 2) ℝ :=
  subspace3MGBasis (svmGrad x y φ η (mm3MGIterates x y φ η ψ ε θ₀ n))
    (mm3MGIterates x y φ η ψ ε θ₀ n - (mm3MGStateIterates x y φ η ψ ε θ₀ n).2)

/-- Definitional unfolding of `mm3MGMatrix`. -/
theorem mm3MGMatrix_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    mm3MGMatrix x y φ η ψ ε θ₀ n =
      subspace3MGBasis (svmGrad x y φ η (mm3MGIterates x y φ η ψ ε θ₀ n))
        (mm3MGIterates x y φ η ψ ε θ₀ n - (mm3MGStateIterates x y φ η ψ ε θ₀ n).2) := by rfl

/-- At `n = 0`, the memory column `θ^{(0)} - θ^{(-1)}` vanishes. -/
theorem mm3MGMatrix_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    mm3MGMatrix x y φ η ψ ε θ₀ 0 = subspace3MGBasis (svmGrad x y φ η θ₀) 0 := by
  simp [mm3MGMatrix_def]

/-- At `n + 1`, `mm3MGMatrix` has second column `θ^{(n+1)} - θ^{(n)}`. -/
theorem mm3MGMatrix_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    mm3MGMatrix x y φ η ψ ε θ₀ (n + 1) =
      subspace3MGBasis (svmGrad x y φ η (mm3MGIterates x y φ η ψ ε θ₀ (n + 1)))
        (mm3MGIterates x y φ η ψ ε θ₀ (n + 1) - mm3MGIterates x y φ η ψ ε θ₀ n) := by
  simp [mm3MGMatrix_def, mm3MGIterates_def]

/-- Exact `subspaceMMUpdate` recurrence for `mm3MGIterates`. -/
theorem mm3MGIterates_succ_eq_subspaceMMUpdate {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    mm3MGIterates x y φ η ψ ε θ₀ (n + 1) =
      subspaceMMUpdate (mm3MGIterates x y φ η ψ ε θ₀ n)
        (svmGrad x y φ η (mm3MGIterates x y φ η ψ ε θ₀ n))
        (curvMatrix x y ψ η ε (mm3MGIterates x y φ η ψ ε θ₀ n))
        (mm3MGMatrix x y φ η ψ ε θ₀ n) := by rfl

/-- The negative gradient `-(svmGrad x y φ η θ)` belongs to the column space of
`subspace3MGBasis (svmGrad x y φ η θ) dPrev` (realized by `[1, 0]`). -/
theorem neg_svmGrad_mem_range_3MG {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ dPrev : EuclideanSpace ℝ (Fin (N + 1))) :
    -(svmGrad x y φ η θ) ∈
      LinearMap.range (subspace3MGBasis (svmGrad x y φ η θ) dPrev).toEuclideanLin := by
  refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The negative gradient at `mm3MGIterates ... n` belongs to the column space of
`mm3MGMatrix ... n`. -/
theorem neg_svmGrad_mem_range_mm3MGMatrix {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    -(svmGrad x y φ η (mm3MGIterates x y φ η ψ ε θ₀ n)) ∈
      LinearMap.range (mm3MGMatrix x y φ η ψ ε θ₀ n).toEuclideanLin := by
  rw [mm3MGMatrix_def]
  exact neg_svmGrad_mem_range_3MG x y φ η _ _

/-- Every `-(svmGrad x y φ η θ)` belongs to the range of
`(1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ).toEuclideanLin`. -/
theorem neg_svmGrad_mem_range_one {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    -(svmGrad x y φ η θ) ∈
      LinearMap.range (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ).toEuclideanLin := by
  refine ⟨-(svmGrad x y φ η θ), ?_⟩
  ext i
  simp [Matrix.toEuclideanLin]

/-- One-column negative-gradient subspace matrix `[-g]` in `Matrix (Fin (N + 1)) (Fin 1) ℝ`. -/
def subspaceGradBasis {N : ℕ} (g : EuclideanSpace ℝ (Fin (N + 1))) :
    Matrix (Fin (N + 1)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ -g i

/-- Definitional unfolding of `subspaceGradBasis`. -/
theorem subspaceGradBasis_def {N : ℕ} (g : EuclideanSpace ℝ (Fin (N + 1))) :
    subspaceGradBasis g = Matrix.of fun i _ ↦ -g i := by rfl

@[simp, grind =] theorem subspaceGradBasis_apply {N : ℕ} (g : EuclideanSpace ℝ (Fin (N + 1)))
    (i : Fin (N + 1)) (j : Fin 1) :
    subspaceGradBasis g i j = -g i := by rfl

/-- Single Gradient-MM step (exact quadratic line search along `-svmGrad x y φ η θ` with
curvature matrix `curvMatrix x y ψ η ε θ`). -/
noncomputable def gradMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  let g := svmGrad x y φ η θ
  θ - (‖g‖ ^ 2 / ⟪g, (curvMatrix x y ψ η ε θ).toEuclideanLin g⟫_ℝ) • g

/-- Definitional unfolding of `gradMMStep`. -/
theorem gradMMStep_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    gradMMStep x y φ η ψ ε θ =
      let g := svmGrad x y φ η θ
      θ - (‖g‖ ^ 2 / ⟪g, (curvMatrix x y ψ η ε θ).toEuclideanLin g⟫_ℝ) • g := by rfl

/-- Gradient-MM iterate sequence initialized at `θ₀`. -/
noncomputable def gradMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    ℕ → EuclideanSpace ℝ (Fin (N + 1)) :=
  Nat.rec θ₀ (fun _ θ ↦ gradMMStep x y φ η ψ ε θ)

/-- Definitional unfolding of `gradMMIterates`. -/
theorem gradMMIterates_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    gradMMIterates x y φ η ψ ε θ₀ = Nat.rec θ₀ (fun _ θ ↦ gradMMStep x y φ η ψ ε θ) := by rfl

@[simp, grind =] theorem gradMMIterates_zero {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) :
    gradMMIterates x y φ η ψ ε θ₀ 0 = θ₀ := by rfl

@[simp, grind =] theorem gradMMIterates_succ {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    gradMMIterates x y φ η ψ ε θ₀ (n + 1) =
      gradMMStep x y φ η ψ ε (gradMMIterates x y φ η ψ ε θ₀ n) := by rfl

/-- Subspace-MM characterization of `gradMMStep` under positive definiteness of `curvMatrix`. -/
theorem gradMMStep_eq_subspaceMMUpdate_of_posDef {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) {θ : EuclideanSpace ℝ (Fin (N + 1))} (hpos : (curvMatrix x y ψ η ε θ).PosDef) :
    gradMMStep x y φ η ψ ε θ =
      subspaceMMUpdate θ (svmGrad x y φ η θ) (curvMatrix x y ψ η ε θ)
        (subspaceGradBasis (svmGrad x y φ η θ)) := by
  rw [gradMMStep_def, subspaceGradBasis_def, subspaceMMUpdate_steepest_eq _ _ hpos]

/-- Subspace-MM characterization of `gradMMStep` when `∀ i, 0 < ψ (thetaW θ i) + η` and
`0 < ε`. -/
theorem gradMMStep_eq_subspaceMMUpdate {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) {ε : ℝ}
    {θ : EuclideanSpace ℝ (Fin (N + 1))}
    (hw : ∀ i : Fin N, 0 < ψ (thetaW θ i) + η) (hε : 0 < ε) :
    gradMMStep x y φ η ψ ε θ =
      subspaceMMUpdate θ (svmGrad x y φ η θ) (curvMatrix x y ψ η ε θ)
        (subspaceGradBasis (svmGrad x y φ η θ)) :=
  gradMMStep_eq_subspaceMMUpdate_of_posDef x y φ η ψ ε (posDef_curvMatrix x y ψ η ε θ hw hε)

/-- One-step `subspaceMMUpdate` equation for `gradMMIterates` under positive definiteness. -/
theorem gradMMIterates_succ_eq_subspaceMMUpdate_of_posDef {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ)
    (hpos : (curvMatrix x y ψ η ε (gradMMIterates x y φ η ψ ε θ₀ n)).PosDef) :
    gradMMIterates x y φ η ψ ε θ₀ (n + 1) =
      subspaceMMUpdate (gradMMIterates x y φ η ψ ε θ₀ n)
        (svmGrad x y φ η (gradMMIterates x y φ η ψ ε θ₀ n))
        (curvMatrix x y ψ η ε (gradMMIterates x y φ η ψ ε θ₀ n))
        (subspaceGradBasis (svmGrad x y φ η (gradMMIterates x y φ η ψ ε θ₀ n))) :=
  gradMMStep_eq_subspaceMMUpdate_of_posDef x y φ η ψ ε hpos

/-- One-step `subspaceMMUpdate` equation for `gradMMIterates` under strictly positive diagonal
curvature weights and `0 < ε`. -/
theorem gradMMIterates_succ_eq_subspaceMMUpdate {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ)
    {ε : ℝ} (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ)
    (hw : ∀ i : Fin N, 0 < ψ (thetaW (gradMMIterates x y φ η ψ ε θ₀ n) i) + η)
    (hε : 0 < ε) :
    gradMMIterates x y φ η ψ ε θ₀ (n + 1) =
      subspaceMMUpdate (gradMMIterates x y φ η ψ ε θ₀ n)
        (svmGrad x y φ η (gradMMIterates x y φ η ψ ε θ₀ n))
        (curvMatrix x y ψ η ε (gradMMIterates x y φ η ψ ε θ₀ n))
        (subspaceGradBasis (svmGrad x y φ η (gradMMIterates x y φ η ψ ε θ₀ n))) :=
  gradMMStep_eq_subspaceMMUpdate x y φ η ψ hw hε

/-- Viewing `gdStep` (`0 < α`) as a steepest-direction `subspaceMMUpdate` with isotropic matrix
`α⁻¹ • 1` and `subspaceGradBasis (svmGrad x y φ η θ)`. -/
theorem gdStep_eq_subspaceMMUpdate_steepest {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) {α : ℝ} (hα : 0 < α)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    gdStep x y φ η α θ =
      subspaceMMUpdate θ (svmGrad x y φ η θ)
        (α⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
        (subspaceGradBasis (svmGrad x y φ η θ)) := by
  rw [gdStep_def, subspaceGradBasis_def, subspaceMMUpdate_steepest_eq _ _ (posDef_inv_smul_one hα)]
  set g := svmGrad x y φ η θ
  by_cases hg : g = 0
  · simp [hg]
  · have hlin : (α⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)).toEuclideanLin g = α⁻¹ • g := by
      ext i; simp [Matrix.toEuclideanLin]
    have hnorm_ne : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
    congr 2; field_simp [hα.ne', hnorm_ne]

/-- One-step steepest-direction `subspaceMMUpdate` equation for `gdIterates` when `0 < α`. -/
theorem gdIterates_succ_eq_subspaceMMUpdate_steepest {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ)
    {α : ℝ} (hα : 0 < α) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ) :
    gdIterates x y φ η α θ₀ (n + 1) =
      subspaceMMUpdate (gdIterates x y φ η α θ₀ n)
        (svmGrad x y φ η (gdIterates x y φ η α θ₀ n))
        (α⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
        (subspaceGradBasis (svmGrad x y φ η (gdIterates x y φ η α θ₀ n))) :=
  gdStep_eq_subspaceMMUpdate_steepest x y φ η hα _

/-- The negative gradient `-(svmGrad x y φ η θ)` belongs to the range of
`subspaceGradBasis (svmGrad x y φ η θ)`. -/
theorem neg_svmGrad_mem_range_gradBasis {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    -(svmGrad x y φ η θ) ∈
      LinearMap.range (subspaceGradBasis (svmGrad x y φ η θ)).toEuclideanLin := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), ?_⟩
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    subspaceGradBasis_def]

end SubspaceMM3MGAndGradMM

/-! ### 4. Subspace Minimization, MM Trajectories, Descent, and Monotonicity -/

section DescentAndMonotonicity

private lemma isMinOn_subspaceMMUpdate_range {κ : Type*} [Fintype κ] [DecidableEq κ]
    {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) (φ : ℝ → ℝ) (η : ℝ)
    {A : EuclideanSpace ℝ (Fin (N + 1)) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {θ : EuclideanSpace ℝ (Fin (N + 1))} (hpos : (A θ).PosDef)
    (D : Matrix (Fin (N + 1)) κ ℝ) :
    IsMinOn
      (fun ϑ ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) A ϑ θ)
      (Set.range fun u : EuclideanSpace ℝ κ ↦ θ + D.toEuclideanLin u)
      (subspaceMMUpdate θ (svmGrad x y φ η θ) (A θ) D) := by
  let uStar : EuclideanSpace ℝ κ :=
    -((Dᵀ * A θ * D).hermitianPseudoInverse.toEuclideanLin
      (Dᵀ.toEuclideanLin (svmGrad x y φ η θ)))
  have hEq : θ + D.toEuclideanLin uStar = subspaceMMUpdate θ (svmGrad x y φ η θ) (A θ) D := by
    rw [subspaceMMUpdate_def, map_neg]; abel
  intro ϑ hϑ; rcases hϑ with ⟨u, rfl⟩; rw [← hEq]
  exact isMinOn_subspaceMMUpdate (svmObjective x y φ η) (svmGrad x y φ η) hpos D
    (Set.mem_univ u)

private lemma antitone_subspaceMM_of_majorant {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) {φ : ℝ → ℝ} {η : ℝ}
    {A : EuclideanSpace ℝ (Fin (N + 1)) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (D : ∀ n, Matrix (Fin (N + 1)) (κ n) ℝ) {θ : ℕ → EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n : ℕ, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) A) (θ n))
    (hpos : ∀ n : ℕ, (A (θ n)).PosDef)
    (hstep : ∀ n : ℕ, θ (n + 1) = subspaceMMUpdate (θ n) (svmGrad x y φ η (θ n)) (A (θ n)) (D n)) :
    Antitone (fun n ↦ svmObjective x y φ η (θ n)) := by
  refine Optimization.IsTangentMajorant.antitone hmaj fun n ↦ ?_
  rw [hstep n, subspaceMMUpdate_quadMajorant_eq (svmObjective x y φ η) (svmGrad x y φ η)
    (hpos n) (D n), quadMajorant_self]
  have hnn : 0 ≤ ⟪subspaceMMUpdate (θ n) (svmGrad x y φ η (θ n)) (A (θ n)) (D n) - θ n,
      (A (θ n)).toEuclideanLin
        (subspaceMMUpdate (θ n) (svmGrad x y φ η (θ n)) (A (θ n)) (D n) - θ n)⟫_ℝ := by
    have hpsd := (hpos n).posSemidef.dotProduct_mulVec_nonneg
      (subspaceMMUpdate (θ n) (svmGrad x y φ η (θ n)) (A (θ n)) (D n) - θ n).ofLp
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, star_trivial, mul_comm] using hpsd
  linarith

/-- `fullMMIterates` forms an `IsMMTrajectory` for `svmObjective` and `curvMatrix` under
tangent-majorant and positive-definiteness assumptions. -/
theorem isMMTrajectory_fullMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n : ℕ, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε))
      (fullMMIterates x y φ η ψ ε θ₀ n))
    (hpos : ∀ n : ℕ, (curvMatrix x y ψ η ε (fullMMIterates x y φ η ψ ε θ₀ n)).PosDef) :
    IsMMTrajectory (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε))
      (fullMMIterates x y φ η ψ ε θ₀) :=
  isMMTrajectory_iff.mpr ⟨hmaj, fun n ↦
    (isUniqueMin_quadMajorant_full (svmObjective x y φ η) (svmGrad x y φ η) (hpos n) _).mpr rfl⟩

/-- One-step objective descent for `fullMMStep` under tangent-majorant and positive-definiteness
assumptions. -/
theorem descent_fullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} {θ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε)) θ)
    (hpos : (curvMatrix x y ψ η ε θ).PosDef) :
    svmObjective x y φ η (fullMMStep x y φ η ψ ε θ) ≤ svmObjective x y φ η θ := by
  have hmin : IsMinOn
      (fun z ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
        (curvMatrix x y ψ η ε) z θ) Set.univ (fullMMStep x y φ η ψ ε θ) :=
    (isUniqueMin_quadMajorant_full (svmObjective x y φ η) (svmGrad x y φ η) hpos _).mpr rfl
  exact hmaj.descent (hmin (Set.mem_univ θ))

/-- Monotone nonincreasing objective values along `fullMMIterates` under tangent-majorant and
positive-definiteness assumptions. -/
theorem antitone_fullMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} {θ₀ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n : ℕ, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε))
      (fullMMIterates x y φ η ψ ε θ₀ n))
    (hpos : ∀ n : ℕ, (curvMatrix x y ψ η ε (fullMMIterates x y φ η ψ ε θ₀ n)).PosDef) :
    Antitone (fun n ↦ svmObjective x y φ η (fullMMIterates x y φ η ψ ε θ₀ n)) :=
  antitone_subspaceMM_of_majorant x y
    (fun _ ↦ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) hmaj hpos
    (fun n ↦ fullMMIterates_succ_eq_subspaceMMUpdate_of_posDef x y φ η ψ ε θ₀ n (hpos n))

/-- `isoFullMMIterates` forms an `IsMMTrajectory` for `svmObjective` and `isoCurvMatrix` under
tangent-majorant assumptions and `0 < ε`. -/
theorem isMMTrajectory_isoFullMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ₀ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n : ℕ, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (isoCurvMatrix x y ψ η ε))
      (isoFullMMIterates x y φ η ψ ε θ₀ n)) :
    IsMMTrajectory (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (isoCurvMatrix x y ψ η ε))
      (isoFullMMIterates x y φ η ψ ε θ₀) :=
  isMMTrajectory_iff.mpr ⟨hmaj, fun _ ↦ isMinOn_isoFullMMStep x y φ η ψ hε _⟩

/-- One-step objective descent for `isoFullMMStep` under tangent-majorant assumption and
`0 < ε`. -/
theorem descent_isoFullMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (isoCurvMatrix x y ψ η ε)) θ) :
    svmObjective x y φ η (isoFullMMStep x y φ η ψ ε θ) ≤ svmObjective x y φ η θ :=
  hmaj.descent ((isMinOn_isoFullMMStep x y φ η ψ hε θ) (Set.mem_univ θ))

/-- Monotone nonincreasing objective values along `isoFullMMIterates` under tangent-majorant
assumptions and `0 < ε`. -/
theorem antitone_isoFullMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {θ₀ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n : ℕ, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (isoCurvMatrix x y ψ η ε))
      (isoFullMMIterates x y φ η ψ ε θ₀ n)) :
    Antitone (fun n ↦ svmObjective x y φ η (isoFullMMIterates x y φ η ψ ε θ₀ n)) :=
  antitone_subspaceMM_of_majorant x y
    (fun _ ↦ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) hmaj
    (fun _ ↦ posDef_isoCurvMatrix x y ψ η hε _)
    (isoFullMMIterates_succ_eq_subspaceMMUpdate x y φ η ψ hε θ₀)

/-- Each 3MG iterate `mm3MGIterates ... (n + 1)` minimizes `quadMajorant` over the affine
subspace `{θ^{(n)} + D^{(n)} u | u}` when `curvMatrix` is positive definite at `θ^{(n)}`. -/
theorem isMinOn_mm3MGIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ)
    (hpos : (curvMatrix x y ψ η ε (mm3MGIterates x y φ η ψ ε θ₀ n)).PosDef) :
    IsMinOn
      (fun ϑ ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
        (curvMatrix x y ψ η ε) ϑ (mm3MGIterates x y φ η ψ ε θ₀ n))
      (Set.range fun u : EuclideanSpace ℝ (Fin 2) ↦
        mm3MGIterates x y φ η ψ ε θ₀ n + (mm3MGMatrix x y φ η ψ ε θ₀ n).toEuclideanLin u)
      (mm3MGIterates x y φ η ψ ε θ₀ (n + 1)) := by
  rw [mm3MGIterates_succ_eq_subspaceMMUpdate]
  exact isMinOn_subspaceMMUpdate_range x y φ η hpos _

/-- One-step objective descent along `mm3MGIterates` via `isMinOn_mm3MGIterates` (evaluating at
`u = 0`) and `IsTangentMajorant.descent`. -/
theorem descent_mm3MGIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} {θ₀ : EuclideanSpace ℝ (Fin (N + 1))} {n : ℕ}
    (hmaj : IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε))
      (mm3MGIterates x y φ η ψ ε θ₀ n))
    (hpos : (curvMatrix x y ψ η ε (mm3MGIterates x y φ η ψ ε θ₀ n)).PosDef) :
    svmObjective x y φ η (mm3MGIterates x y φ η ψ ε θ₀ (n + 1)) ≤
      svmObjective x y φ η (mm3MGIterates x y φ η ψ ε θ₀ n) :=
  hmaj.descent ((isMinOn_mm3MGIterates x y φ η ψ ε θ₀ n hpos) ⟨0, by simp⟩)

/-- Monotone nonincreasing objective values along `mm3MGIterates` under tangent-majorant and
positive-definiteness assumptions. -/
theorem antitone_mm3MGIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} {θ₀ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n : ℕ, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε))
      (mm3MGIterates x y φ η ψ ε θ₀ n))
    (hpos : ∀ n : ℕ, (curvMatrix x y ψ η ε (mm3MGIterates x y φ η ψ ε θ₀ n)).PosDef) :
    Antitone (fun n ↦ svmObjective x y φ η (mm3MGIterates x y φ η ψ ε θ₀ n)) :=
  antitone_subspaceMM_of_majorant x y (mm3MGMatrix x y φ η ψ ε θ₀) hmaj hpos
    (mm3MGIterates_succ_eq_subspaceMMUpdate x y φ η ψ ε θ₀)

/-- `gradMMStep` minimizes `quadMajorant` over the negative-gradient line
`{θ + (subspaceGradBasis (svmGrad ... θ)) u | u}` under positive definiteness of `curvMatrix`. -/
theorem isMinOn_gradMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1)))
    (hpos : (curvMatrix x y ψ η ε θ).PosDef) :
    IsMinOn
      (fun ϑ ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
        (curvMatrix x y ψ η ε) ϑ θ)
      (Set.range fun u : EuclideanSpace ℝ (Fin 1) ↦
        θ + (subspaceGradBasis (svmGrad x y φ η θ)).toEuclideanLin u)
      (gradMMStep x y φ η ψ ε θ) := by
  rw [gradMMStep_eq_subspaceMMUpdate_of_posDef x y φ η ψ ε hpos]
  exact isMinOn_subspaceMMUpdate_range x y φ η hpos _

/-- Each Gradient-MM iterate `gradMMIterates ... (n + 1)` minimizes `quadMajorant` over the
negative-gradient line through `gradMMIterates ... n`. -/
theorem isMinOn_gradMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (n : ℕ)
    (hpos : (curvMatrix x y ψ η ε (gradMMIterates x y φ η ψ ε θ₀ n)).PosDef) :
    IsMinOn
      (fun ϑ ↦ quadMajorant (svmObjective x y φ η) (svmGrad x y φ η)
        (curvMatrix x y ψ η ε) ϑ (gradMMIterates x y φ η ψ ε θ₀ n))
      (Set.range fun u : EuclideanSpace ℝ (Fin 1) ↦
        gradMMIterates x y φ η ψ ε θ₀ n +
          (subspaceGradBasis (svmGrad x y φ η (gradMMIterates x y φ η ψ ε θ₀ n))).toEuclideanLin u)
      (gradMMIterates x y φ η ψ ε θ₀ (n + 1)) :=
  isMinOn_gradMMStep x y φ η ψ ε _ hpos

/-- One-step objective descent for `gradMMStep` via `isMinOn_gradMMStep` (evaluating at `u = 0`)
and `IsTangentMajorant.descent`. -/
theorem descent_gradMMStep {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} {θ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε)) θ)
    (hpos : (curvMatrix x y ψ η ε θ).PosDef) :
    svmObjective x y φ η (gradMMStep x y φ η ψ ε θ) ≤ svmObjective x y φ η θ :=
  hmaj.descent ((isMinOn_gradMMStep x y φ η ψ ε θ hpos) ⟨0, by simp⟩)

/-- Monotone nonincreasing objective values along `gradMMIterates` under tangent-majorant and
positive-definiteness assumptions. -/
theorem antitone_gradMMIterates {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} {η : ℝ} {ψ : ℝ → ℝ} {ε : ℝ} {θ₀ : EuclideanSpace ℝ (Fin (N + 1))}
    (hmaj : ∀ n : ℕ, IsTangentMajorant (svmObjective x y φ η)
      (quadMajorant (svmObjective x y φ η) (svmGrad x y φ η) (curvMatrix x y ψ η ε))
      (gradMMIterates x y φ η ψ ε θ₀ n))
    (hpos : ∀ n : ℕ, (curvMatrix x y ψ η ε (gradMMIterates x y φ η ψ ε θ₀ n)).PosDef) :
    Antitone (fun n ↦ svmObjective x y φ η (gradMMIterates x y φ η ψ ε θ₀ n)) :=
  antitone_subspaceMM_of_majorant x y
    (fun n ↦ subspaceGradBasis (svmGrad x y φ η (gradMMIterates x y φ η ψ ε θ₀ n))) hmaj hpos
    (fun n ↦ gradMMIterates_succ_eq_subspaceMMUpdate_of_posDef x y φ η ψ ε θ₀ n (hpos n))

end DescentAndMonotonicity

end Papers.arxiv_2308_16858
