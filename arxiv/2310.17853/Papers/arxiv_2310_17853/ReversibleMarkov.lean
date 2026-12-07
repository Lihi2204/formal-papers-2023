module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Rahman polynomials",
   arXiv:2310.17853 (arXiv:2310.17853v2), https://arxiv.org/abs/2310.17853, DOI:
   https://doi.org/10.1007/s11139-024-00966-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2310_17853.Defs
import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Reversible Markov Chains and Rahman Convolution Kernels

Spectral theory of finite-state reversible Markov chains and normalization, positivity,
primitivity, conservation of probability, and detailed balance for the Rahman kernels
$K_n^{(1)}, K_n^{(2)}$ of Ryu Sasaki, *Rahman polynomials*, `arXiv:2310.17853v2`, formalized
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17853.isSymm_symmetrizedMatrix`, `isHermitian_symmetrizedMatrix`,
  `eq_diagonal_mul_symmetrizedMatrix_mul_diagonal`, `isProbDist_markovStep`,
  `isProbDist_markovChain`, `isLeftEigenvector_const_one`, `isRightEigenvector_reversible_one`,
  `mem_spectrum_im_eq_zero_of_reversible`, `rightEigenvalue_bounds`, `leftEigenvalue_bounds`,
  `charpoly_rootMultiplicity_one`, `tendsto_markovChain_stationary`: reversible Markov chain
  spectral properties and stationary convergence.
- `Papers.arxiv_2310_17853.rightEigenbasis`, `symmetrizedEigenbasis`,
  `leftEigenvector_orthogonal_of_ne_eigenvalue`, `leftEigenvector_orthogonal_of_injective`:
  induced right and symmetrized eigenbases and left-eigenvector orthogonality relations.
- `Papers.arxiv_2310_17853.rahmanKernel1_pos`, `rahmanKernel2_pos_iff`,
  `rahmanKernel2_pos_of_n_le_one`, `rahmanKernel2_counterexample_dim2`, `rahmanKernel2_sq_pos`,
  `isPrimitive_rahmanKernel2`, `isConservationOfProb_rahmanKernel1`,
  `isConservationOfProb_rahmanKernel2`, `isPositiveMarkovMatrix_rahmanKernel1`,
  `isPrimitive_rahmanKernel1`, `mem_colStochastic_rahmanKernel2`: positivity, primitivity, and
  conservation of probability for $K_n^{(1)}, K_n^{(2)}$.
- `Papers.arxiv_2310_17853.revEta1_identities`, `one_sub_sum_revEta2`,
  `multinomOddsWeight_eq_multinomWeight`, `beta_odds_correspondence`,
  `revEta1_odds_correspondence`, `revEta2_odds_correspondence`, `isReversible_rahmanKernel1`,
  `isReversible_rahmanKernel2`: reversible multinomial distributions and detailed balance.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17853v2`):

- `\label{conspr}`--`\label{symm}` (`main.tex:190-224`): `isProbDist_markovStep`,
  `isProbDist_markovChain`, `isSymm_symmetrizedMatrix`, `isHermitian_symmetrizedMatrix`,
  `eq_diagonal_mul_symmetrizedMatrix_mul_diagonal`.
- `\label{eig1}`, `\label{unitleft}` (`main.tex:230-264`):
  `mem_spectrum_im_eq_zero_of_reversible`, `rightEigenvalue_bounds`, `leftEigenvalue_bounds`,
  `isRightEigenvector_reversible_one`, `charpoly_rootMultiplicity_one`,
  `tendsto_markovChain_stationary`, `isLeftEigenvector_const_one`.
- `\label{lefttheo}`, `\label{vmort}` (`main.tex:268-299`):
  `rightEigenbasis`, `symmetrizedEigenbasis`, `isRightEigenvector_rightEigenbasis`,
  `isRightEigenvector_symmetrizedEigenbasis`, `leftEigenvector_orthogonal_of_ne_eigenvalue`,
  `leftEigenvector_orthogonal_of_injective`.
- `\label{Kn1def}`--`\label{Kn2rev}` (`main.tex:321-466`): `rahmanKernel1_pos`,
  `rahmanKernel2_pos_iff`, `rahmanKernel2_counterexample_dim2`, `isPrimitive_rahmanKernel2`,
  `isConservationOfProb_rahmanKernel1`, `isConservationOfProb_rahmanKernel2`,
  `isPositiveMarkovMatrix_rahmanKernel1`, `isPrimitive_rahmanKernel1`,
  `mem_colStochastic_rahmanKernel2`, `revEta1_identities`, `one_sub_sum_revEta2`,
  `multinomOddsWeight_eq_multinomWeight`, `beta_odds_correspondence`, `revEta1_odds_correspondence`,
  `revEta2_odds_correspondence`, `isReversible_rahmanKernel1`, `isReversible_rahmanKernel2`.

## Formalization notes

See `Papers/arxiv_2310_17853/README.md#formalization-notes`: $K_n^{(2)}$ in `\label{Kn2def}`
fails single-step strict positivity for $n \ge 2$ (`rahmanKernel2_counterexample_dim2`), with
sharp characterization `rahmanKernel2_pos_iff` and two-step positivity `rahmanKernel2_sq_pos`.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_17853
open Finset Filter Matrix Polynomial

/-! ### Section 2.1: General Discrete-Time Reversible Markov Chains -/
section PointwiseSymmetrized
variable {ι ι' : Type*} {K : Matrix ι ι ℝ} {π : ι → ℝ}
private lemma symmetrizedMatrix_symm_apply (hπ : ∀ x, 0 < π x) (hrev : IsReversible K π)
    (x y : ι) : symmetrizedMatrix K π x y = symmetrizedMatrix K π y x := by
  rw [isReversible_iff] at hrev; simp only [symmetrizedMatrix_apply]
  have := (Real.sqrt_pos.mpr (hπ x)).ne'; have := (Real.sqrt_pos.mpr (hπ y)).ne'
  have hxy := hrev x y
  rw [← Real.mul_self_sqrt (hπ y).le, ← Real.mul_self_sqrt (hπ x).le] at hxy
  field_simp; linarith
/-- Detailed balance with a strictly positive weight `π` implies `Matrix.IsSymm` for
`symmetrizedMatrix K π`. -/
theorem isSymm_symmetrizedMatrix (hπ : ∀ x, 0 < π x) (hrev : IsReversible K π) :
    (symmetrizedMatrix K π).IsSymm :=
  Matrix.ext fun x y ↦ symmetrizedMatrix_symm_apply hπ hrev y x
/-- Detailed balance with a strictly positive weight `π` implies `Matrix.IsHermitian` for
`symmetrizedMatrix K π`. -/
theorem isHermitian_symmetrizedMatrix (hπ : ∀ x, 0 < π x) (hrev : IsReversible K π) :
    (symmetrizedMatrix K π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMatrix hπ hrev)
/-- Strict positivity of `K` and `π` yields strict entrywise positivity of `symmetrizedMatrix`. -/
theorem symmetrizedMatrix_pos (hK : ∀ x y, 0 < K x y) (hπ : ∀ x, 0 < π x) (x y : ι) :
    0 < symmetrizedMatrix K π x y := by
  rw [symmetrizedMatrix_apply]; have := Real.sqrt_pos.mpr (hπ x)
  have := Real.sqrt_pos.mpr (hπ y); have := hK x y; positivity
private def mulWeightLinearEquiv {w : ι → ℝ} (hw : ∀ x, w x ≠ 0) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  { toFun := fun f x ↦ f x * w x, invFun := fun g x ↦ g x * (w x)⁻¹
    map_add' := fun f g ↦ funext fun x ↦ add_mul (f x) (g x) (w x)
    map_smul' := fun c f ↦ funext fun x ↦ mul_assoc c (f x) (w x)
    left_inv := fun f ↦ funext fun x ↦ by simp [hw x]
    right_inv := fun g ↦ funext fun x ↦ by simp [hw x] }
/-- Basis of right eigenvectors `x ↦ b m x * π x` induced by a left eigenbasis `b`. -/
def rightEigenbasis (b : Module.Basis ι' ℝ (ι → ℝ)) (hπ : ∀ x, 0 < π x) :
    Module.Basis ι' ℝ (ι → ℝ) := b.map (mulWeightLinearEquiv fun x ↦ (hπ x).ne')
/-- Unapplied definitional unfolding of `rightEigenbasis`. -/
theorem rightEigenbasis_def (b : Module.Basis ι' ℝ (ι → ℝ)) (hπ : ∀ x, 0 < π x) (m : ι') :
    rightEigenbasis b hπ m = fun x ↦ b m x * π x := (rfl)
@[simp, grind =] theorem rightEigenbasis_apply (b : Module.Basis ι' ℝ (ι → ℝ))
    (hπ : ∀ x, 0 < π x) (m : ι') (x : ι) : rightEigenbasis b hπ m x = b m x * π x := (rfl)
/-- Basis of eigenvectors `x ↦ b m x * √(π x)` of `symmetrizedMatrix K π` induced by `b`. -/
def symmetrizedEigenbasis (b : Module.Basis ι' ℝ (ι → ℝ)) (hπ : ∀ x, 0 < π x) :
    Module.Basis ι' ℝ (ι → ℝ) := b.map (mulWeightLinearEquiv fun x ↦ (Real.sqrt_pos.mpr (hπ x)).ne')
/-- Unapplied definitional unfolding of `symmetrizedEigenbasis`. -/
theorem symmetrizedEigenbasis_def (b : Module.Basis ι' ℝ (ι → ℝ)) (hπ : ∀ x, 0 < π x) (m : ι') :
    symmetrizedEigenbasis b hπ m = fun x ↦ b m x * Real.sqrt (π x) := (rfl)
@[simp, grind =] theorem symmetrizedEigenbasis_apply (b : Module.Basis ι' ℝ (ι → ℝ))
    (hπ : ∀ x, 0 < π x) (m : ι') (x : ι) :
    symmetrizedEigenbasis b hπ m x = b m x * Real.sqrt (π x) := (rfl)
end PointwiseSymmetrized

section GeneralReversibleMarkov
variable {ι ι' : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
/-- One-step evolution under a column-stochastic matrix preserves probability distributions. -/
theorem isProbDist_markovStep [DecidableEq ι] {p : ι → ℝ}
    (hK : K ∈ Matrix.colStochastic ℝ ι) (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (markovStep K p) := by
  rw [markovStep_def]
  exact ProbabilityTheory.isProbDist_iff.mpr
    ⟨Matrix.nonneg_mulVec_of_mem_colStochastic hK hp.nonneg,
      (Matrix.sum_mulVec_of_mem_colStochastic hK).trans hp.sum_eq_one⟩
/-- Multi-step Markov chain evolution preserves probability distributions at every step `ℓ`. -/
theorem isProbDist_markovChain [DecidableEq ι] {p₀ : ι → ℝ}
    (hK : K ∈ Matrix.colStochastic ℝ ι) (hp₀ : ProbabilityTheory.IsProbDist p₀) (ℓ : ℕ) :
    ProbabilityTheory.IsProbDist (markovChain K p₀ ℓ) := by
  induction ℓ with
  | zero => simpa [markovChain_zero] using hp₀
  | succ ℓ ih => rw [markovChain_succ]; exact isProbDist_markovStep hK ih
/-- Diagonal similarity relating `K` and `symmetrizedMatrix K π` when `π` is strictly positive. -/
theorem eq_diagonal_mul_symmetrizedMatrix_mul_diagonal [DecidableEq ι] (hπ : ∀ x, 0 < π x) :
    K = diagonal (fun x ↦ Real.sqrt (π x)) * symmetrizedMatrix K π *
      diagonal (fun x ↦ (Real.sqrt (π x))⁻¹) := by
  ext x y; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, symmetrizedMatrix_apply]
  have := (Real.sqrt_pos.mpr (hπ x)).ne'; have := (Real.sqrt_pos.mpr (hπ y)).ne'; field_simp
private lemma charpoly_eq_symmetrizedMatrix_charpoly [DecidableEq ι] (hπ : ∀ x, 0 < π x) :
    K.charpoly = (symmetrizedMatrix K π).charpoly := by
  have hd : diagonal (fun x ↦ (Real.sqrt (π x))⁻¹) * diagonal (fun x ↦ Real.sqrt (π x)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congr_arg diagonal (funext fun x ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ x)).ne')
  conv_lhs => rw [eq_diagonal_mul_symmetrizedMatrix_mul_diagonal (K := K) hπ]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hd, Matrix.one_mul]
/-- Constant-one is a left `1`-eigenvector of any probability-conserving matrix `K`. -/
theorem isLeftEigenvector_const_one (hK : IsConservationOfProb K) :
    IsLeftEigenvector K (fun _ ↦ 1) 1 := by
  rw [isConservationOfProb_iff] at hK; rw [isLeftEigenvector_iff]; intro y; simp [hK y]
/-- Any reversible weight of a probability-conserving matrix is a right `1`-eigenvector. -/
theorem isRightEigenvector_reversible_one (hK : IsConservationOfProb K) (hrev : IsReversible K π) :
    IsRightEigenvector K π 1 := by
  rw [isConservationOfProb_iff] at hK; rw [isReversible_iff] at hrev; rw [isRightEigenvector_iff]
  intro x; simp_rw [hrev x, ← Finset.sum_mul, hK x]
/-- Multiplying a left eigenvector of a reversible matrix `K` by `π` gives a right eigenvector. -/
theorem isRightEigenvector_mul_pi_of_left {v : ι → ℝ} {κ : ℝ} (hrev : IsReversible K π)
    (hv : IsLeftEigenvector K v κ) : IsRightEigenvector K (fun x ↦ v x * π x) κ := by
  rw [isReversible_iff] at hrev; rw [isLeftEigenvector_iff] at hv; rw [isRightEigenvector_iff]
  intro x; simp_rw [show ∀ y, K x y * (v y * π y) = (K y x * v y) * π x from
    fun y ↦ by linear_combination v y * hrev x y, ← Finset.sum_mul, hv x, mul_assoc]
/-- Multiplying a left eigenvector of reversible `K` by `√π` gives an eigenvector of `T`. -/
theorem isSymmetrizedEigenvector_of_left {v : ι → ℝ} {κ : ℝ} (hπ : ∀ x, 0 < π x)
    (hrev : IsReversible K π) (hv : IsLeftEigenvector K v κ) :
    IsRightEigenvector (symmetrizedMatrix K π) (fun x ↦ v x * Real.sqrt (π x)) κ := by
  rw [isReversible_iff] at hrev; rw [isLeftEigenvector_iff] at hv; rw [isRightEigenvector_iff]
  intro x; have hsx := (Real.sqrt_pos.mpr (hπ x)).ne'; have hsqx := Real.mul_self_sqrt (hπ x).le
  simp_rw [show ∀ y, symmetrizedMatrix K π x y * (v y * Real.sqrt (π y)) =
      (Real.sqrt (π x))⁻¹ * (K y x * v y) * π x from fun y ↦ by
    rw [symmetrizedMatrix_apply]; linear_combination (Real.sqrt (π x))⁻¹ * v y *
      (K x y * Real.mul_self_sqrt (hπ y).le + hrev x y), ← Finset.sum_mul, ← Finset.mul_sum, hv x]
  linear_combination -(Real.sqrt (π x))⁻¹ * κ * v x * hsqx +
    κ * v x * Real.sqrt (π x) * inv_mul_cancel₀ hsx
/-- Symmetry of `symmetrizedMatrix K π` for strictly positive `π` identifies its left and right
eigenvectors. -/
theorem isLeftEigenvector_symmetrizedMatrix_iff {w : ι → ℝ} {κ : ℝ} (hπ : ∀ x, 0 < π x)
    (hrev : IsReversible K π) :
    IsLeftEigenvector (symmetrizedMatrix K π) w κ ↔
      IsRightEigenvector (symmetrizedMatrix K π) w κ := by
  simp only [isLeftEigenvector_iff, isRightEigenvector_iff]; exact forall_congr' fun x ↦ by
    rw [Finset.sum_congr rfl fun y _ ↦ by rw [symmetrizedMatrix_symm_apply hπ hrev y x]]
/-- Every vector of `rightEigenbasis b hπ` is a right eigenvector of `K`. -/
theorem isRightEigenvector_rightEigenbasis (hπ : ∀ x, 0 < π x) (hrev : IsReversible K π)
    (b : Module.Basis ι' ℝ (ι → ℝ)) {κ : ι' → ℝ} (hb : ∀ m, IsLeftEigenvector K (b m) (κ m))
    (m : ι') : IsRightEigenvector K (rightEigenbasis b hπ m) (κ m) :=
  isRightEigenvector_mul_pi_of_left hrev (hb m)
/-- Every vector of `symmetrizedEigenbasis b hπ` is an eigenvector of `symmetrizedMatrix K π`. -/
theorem isRightEigenvector_symmetrizedEigenbasis (hπ : ∀ x, 0 < π x) (hrev : IsReversible K π)
    (b : Module.Basis ι' ℝ (ι → ℝ)) {κ : ι' → ℝ} (hb : ∀ m, IsLeftEigenvector K (b m) (κ m))
    (m : ι') : IsRightEigenvector (symmetrizedMatrix K π) (symmetrizedEigenbasis b hπ m) (κ m) :=
  isSymmetrizedEigenvector_of_left hπ hrev (hb m)
/-- Left eigenvectors of a reversible matrix with distinct eigenvalues are `π`-orthogonal. -/
theorem leftEigenvector_orthogonal_of_ne_eigenvalue {v₁ v₂ : ι → ℝ} {κ₁ κ₂ : ℝ}
    (hrev : IsReversible K π) (hv₁ : IsLeftEigenvector K v₁ κ₁)
    (hv₂ : IsLeftEigenvector K v₂ κ₂) (hne : κ₁ ≠ κ₂) : ∑ x, v₁ x * v₂ x * π x = 0 := by
  rw [isReversible_iff] at hrev; rw [isLeftEigenvector_iff] at hv₁ hv₂
  have h1 : κ₁ * ∑ y, v₁ y * v₂ y * π y = ∑ x, ∑ y, K x y * v₁ x * v₂ y * π y := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show κ₁ * (v₁ y * v₂ y * π y) = (κ₁ * v₁ y) * (v₂ y * π y) by ring, ← hv₁ y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : κ₂ * ∑ x, v₁ x * v₂ x * π x = ∑ x, ∑ y, K x y * v₁ x * v₂ y * π y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show κ₂ * (v₁ x * v₂ x * π x) = (v₁ x * π x) * (κ₂ * v₂ x) by ring, ← hv₂ x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by linear_combination -(v₁ x * v₂ y * hrev x y)
  exact (mul_eq_zero.mp (by linarith : (κ₁ - κ₂) * ∑ x, v₁ x * v₂ x * π x = 0)).resolve_left
    (sub_ne_zero.mpr hne)
/-- Under non-degenerate (injective) eigenvalues, left eigenvectors are pairwise `π`-orthogonal. -/
theorem leftEigenvector_orthogonal_of_injective {v : ι' → ι → ℝ} {κ : ι' → ℝ}
    (hrev : IsReversible K π) (hv : ∀ m, IsLeftEigenvector K (v m) (κ m))
    (hκ : Function.Injective κ) {m m' : ι'} (hne : m ≠ m') : ∑ x, v m x * v m' x * π x = 0 :=
  leftEigenvector_orthogonal_of_ne_eigenvalue hrev (hv m) (hv m') (hκ.ne hne)
/-- Every strictly positive Markov matrix is primitive (`k = 1`). -/
theorem IsPositiveMarkovMatrix.isPrimitive [DecidableEq ι] (hK : IsPositiveMarkovMatrix K) :
    K.IsPrimitive := let hp := ((isPositiveMarkovMatrix_iff K).mp hK).1
  ⟨fun i j ↦ (hp i j).le, 1, Nat.one_pos, fun i j ↦ by simpa [pow_one] using hp i j⟩
/-- Every element of `spectrum ℂ (K.map Complex.ofReal)` is real (`μ.im = 0`). -/
theorem mem_spectrum_im_eq_zero_of_reversible [DecidableEq ι] (hπ : ∀ x, 0 < π x)
    (hrev : IsReversible K π) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (K.map Complex.ofReal)) : μ.im = 0 := by
  let hT := isHermitian_symmetrizedMatrix hπ hrev; rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    show K.map Complex.ofReal = K.map Complex.ofRealHom from rfl, Matrix.charpoly_map,
    charpoly_eq_symmetrizedMatrix_charpoly hπ, hT.charpoly_eq, Polynomial.IsRoot.def,
    ← Polynomial.coe_mapRingHom, map_prod] at hμ
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hμ
  rcases Finset.prod_eq_zero_iff.mp hμ with ⟨i, _, hi⟩
  exact sub_eq_zero.mp hi ▸ Complex.ofReal_im (hT.eigenvalues i)
/-- Every complex eigenvalue of a matrix reversible with respect to `π > 0` is real (`μ.im = 0`). -/
theorem eigenvalue_im_eq_zero_of_reversible (hπ : ∀ x, 0 < π x) (hrev : IsReversible K π)
    {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0) (hKz : K.map Complex.ofReal *ᵥ z = μ • z) : μ.im = 0 := by
  classical
  refine mem_spectrum_im_eq_zero_of_reversible hπ hrev ?_
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]; exact ⟨z, hz, by
    simp [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, hKz]⟩
/-- Spectral bounds `-1 < μ ≤ 1` for right eigenvalues of a primitive reversible Markov matrix. -/
theorem rightEigenvalue_bounds [DecidableEq ι] {w : ι → ℝ} {μ : ℝ} (hπ : IsPosProbDist π)
    (hK : IsConservationOfProb K) (hprim : K.IsPrimitive) (hrev : IsReversible K π)
    (hw : w ≠ 0) (heig : IsRightEigenvector K w μ) : -1 < μ ∧ μ ≤ 1 := by
  by_cases hμ1 : μ = 1
  · subst hμ1; norm_num
  · have hKπ := (isRightEigenvector_iff_mulVec K π 1).mp (isRightEigenvector_reversible_one hK hrev)
    rw [isRightEigenvector_iff] at heig; rw [isPosProbDist_iff] at hπ
    have hz : (fun x ↦ (w x : ℂ)) ≠ 0 := fun h0 ↦
      hw (funext fun x ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 x))
    have hKz : K.map Complex.ofReal *ᵥ (fun x ↦ (w x : ℂ)) = (μ : ℂ) • (fun x ↦ (w x : ℂ)) :=
      funext fun x ↦ by simpa [Matrix.mulVec, dotProduct] using congr_arg Complex.ofReal (heig x)
    have hlt := hprim.norm_lt_of_mulVec_eq_smul hπ.1 hKπ hz hKz (hμ1 ∘ Complex.ofReal_inj.mp)
    rw [Complex.norm_real, Real.norm_eq_abs] at hlt; exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
/-- Spectral bounds `-1 < μ ≤ 1` for left eigenvalues of a primitive reversible Markov matrix. -/
theorem leftEigenvalue_bounds [DecidableEq ι] {v : ι → ℝ} {μ : ℝ} (hπ : IsPosProbDist π)
    (hK : IsConservationOfProb K) (hprim : K.IsPrimitive) (hrev : IsReversible K π)
    (hv : v ≠ 0) (heig : IsLeftEigenvector K v μ) : -1 < μ ∧ μ ≤ 1 :=
  rightEigenvalue_bounds hπ hK hprim hrev (fun h0 ↦ hv <| funext fun x ↦
    (mul_eq_zero.mp (congr_fun h0 x)).resolve_right (((isPosProbDist_iff π).mp hπ).1 x).ne')
    (isRightEigenvector_mul_pi_of_left hrev heig)
private lemma pow_mulVec_one_smul [DecidableEq ι] {w : ι → ℝ}
    (hw : K *ᵥ w = (1 : ℝ) • w) (k : ℕ) : (K ^ k) *ᵥ w = (1 : ℝ) • w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, one_smul, hw]
/-- Geometric simplicity of right eigenvalue `1`: every right `1`-eigenvector is `c • π`. -/
theorem exists_eq_smul_of_isRightEigenvector_one [DecidableEq ι] {w : ι → ℝ}
    (hπ : IsPosProbDist π) (hK : IsConservationOfProb K) (hprim : K.IsPrimitive)
    (hrev : IsReversible K π) (hw : IsRightEigenvector K w 1) : ∃ c : ℝ, w = c • π := by
  obtain ⟨_, k, _, hk_pos⟩ := hprim
  exact Matrix.exists_eq_smul_of_mulVec_eq_smul hk_pos ((isPosProbDist_iff π).mp hπ).1
    (pow_mulVec_one_smul
      ((isRightEigenvector_iff_mulVec K π 1).mp (isRightEigenvector_reversible_one hK hrev)) k)
    (pow_mulVec_one_smul ((isRightEigenvector_iff_mulVec K w 1).mp hw) k)
/-- Geometric simplicity of left eigenvalue `1`: every left `1`-eigenvector is constant. -/
theorem exists_eq_const_of_isLeftEigenvector_one [DecidableEq ι] {v : ι → ℝ}
    (hπ : IsPosProbDist π) (hK : IsConservationOfProb K) (hprim : K.IsPrimitive)
    (hrev : IsReversible K π) (hv : IsLeftEigenvector K v 1) : ∃ c : ℝ, v = fun _ ↦ c := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isRightEigenvector_one hπ hK hprim hrev
    (isRightEigenvector_mul_pi_of_left hrev hv)
  exact ⟨c, funext fun x ↦ mul_right_cancel₀ (((isPosProbDist_iff π).mp hπ).1 x).ne'
    (congr_fun hc x)⟩
private lemma rootMultiplicity_prod_X_sub_C {α : Type*} (s : Finset α) (f : α → ℝ) (a : ℝ) :
    (∏ i ∈ s, (X - C (f i))).rootMultiplicity a = ∑ i ∈ s, if a = f i then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.rootMultiplicity_mul (mul_ne_zero
      (Polynomial.X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C, ih]
/-- Algebraic simplicity (`rootMultiplicity = 1`) of eigenvalue `1` in `K.charpoly`. -/
theorem charpoly_rootMultiplicity_one [DecidableEq ι] (hπ : IsPosProbDist π)
    (hK : IsConservationOfProb K) (hprim : K.IsPrimitive) (hrev : IsReversible K π) :
    K.charpoly.rootMultiplicity 1 = 1 := by
  obtain ⟨hπ_pos, hπ_sum⟩ := (isPosProbDist_iff π).mp hπ
  have hpos : 0 < K.charpoly.rootMultiplicity 1 := by
    rw [Polynomial.rootMultiplicity_pos K.charpoly_monic.ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨π, fun h0 ↦ by simp [h0] at hπ_sum, by simp [Matrix.sub_mulVec,
      Algebra.algebraMap_eq_smul_one,
      (isRightEigenvector_iff_mulVec K π 1).mp (isRightEigenvector_reversible_one hK hrev)]⟩
  let hT := isHermitian_symmetrizedMatrix hπ_pos hrev; have hcard : K.charpoly.rootMultiplicity 1 =
      (Finset.univ.filter fun i : ι ↦ (1 : ℝ) = hT.eigenvalues i).card := by
    rw [charpoly_eq_symmetrizedMatrix_charpoly hπ_pos, hT.charpoly_eq]
    change (∏ i : ι, (X - C (hT.eigenvalues i))).rootMultiplicity 1 = _
    rw [rootMultiplicity_prod_X_sub_C, Finset.sum_boole, Nat.cast_id]
  have hKu : ∀ j, hT.eigenvalues j = 1 →
      ∃ c : ℝ, c ≠ 0 ∧ (⇑(hT.eigenvectorBasis j) : ι → ℝ) = fun x ↦ c * Real.sqrt (π x) := by
    intro j hj; let u : ι → ℝ := ⇑(hT.eigenvectorBasis j)
    have hTj := hT.mulVec_eigenvectorBasis j; rw [hj, one_smul] at hTj
    have hw : IsRightEigenvector K (fun y ↦ Real.sqrt (π y) * u y) 1 :=
      (isRightEigenvector_iff _ _ _).mpr fun x ↦ by
        have hTjx : ∑ y, symmetrizedMatrix K π x y * u y = u x := congr_fun hTj x
        simp_rw [show ∀ y, K x y * (Real.sqrt (π y) * u y) =
            Real.sqrt (π x) * (symmetrizedMatrix K π x y * u y) from fun y ↦ by
          rw [symmetrizedMatrix_apply]; have := (Real.sqrt_pos.mpr (hπ_pos x)).ne'
          have := (Real.sqrt_pos.mpr (hπ_pos y)).ne'; field_simp, ← Finset.mul_sum, hTjx, one_mul]
    obtain ⟨c, hc⟩ := exists_eq_smul_of_isRightEigenvector_one hπ hK hprim hrev hw
    have hfun : u = fun x ↦ c * Real.sqrt (π x) := funext fun x ↦
      mul_left_cancel₀ (Real.sqrt_pos.mpr (hπ_pos x)).ne' <| by
        have hcx : Real.sqrt (π x) * u x = c * π x := congr_fun hc x
        linear_combination hcx - c * Real.mul_self_sqrt (hπ_pos x).le
    exact ⟨c, fun hc0 ↦ hT.eigenvectorBasis.toBasis.ne_zero j
      (by ext x; simpa [u, hc0] using congr_fun hfun x), hfun⟩
  refine le_antisymm (hcard ▸ Finset.card_le_one.mpr fun i hi j hj ↦ ?_) hpos; by_contra hne
  obtain ⟨c₁, hc₁_ne, hc₁⟩ := hKu i (Finset.mem_filter.mp hi).2.symm
  obtain ⟨c₂, hc₂_ne, hc₂⟩ := hKu j (Finset.mem_filter.mp hj).2.symm
  have horth : inner ℝ (hT.eigenvectorBasis i) (hT.eigenvectorBasis j) = 0 :=
    hT.eigenvectorBasis.orthonormal.2 hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at horth
  change ∑ x, (⇑(hT.eigenvectorBasis j) : ι → ℝ) x *
    (⇑(hT.eigenvectorBasis i) : ι → ℝ) x = 0 at horth
  simp_rw [hc₁, hc₂, show ∀ x, (c₂ * Real.sqrt (π x)) * (c₁ * Real.sqrt (π x)) =
    (c₂ * c₁) * (Real.sqrt (π x) * Real.sqrt (π x)) from fun _ ↦ by ring,
    Real.mul_self_sqrt (hπ_pos _).le, ← Finset.mul_sum, hπ_sum, mul_one] at horth
  exact mul_ne_zero hc₂_ne hc₁_ne horth
/-- Convergence of a primitive reversible Markov chain to its stationary distribution `π`. -/
theorem tendsto_markovChain_stationary [DecidableEq ι] {p₀ : ι → ℝ}
    (hK : K ∈ Matrix.colStochastic ℝ ι) (hprim : K.IsPrimitive) (hπ : IsPosProbDist π)
    (hrev : IsReversible K π) (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : ι) :
    Tendsto (fun ℓ ↦ markovChain K p₀ ℓ x) atTop (nhds (π x)) := by
  obtain ⟨hπ_pos, hπ_sum⟩ := (isPosProbDist_iff π).mp hπ
  have : Nonempty ι := hp₀.nonempty
  have hcons : IsConservationOfProb K :=
    (isConservationOfProb_iff K).mpr (Matrix.sum_col_of_mem_colStochastic hK)
  have hpow := hprim.tendsto_pow_smul_vecMulVec zero_lt_one hπ_pos
    ((isRightEigenvector_iff_mulVec K π 1).mp (isRightEigenvector_reversible_one hcons hrev))
    ((isLeftEigenvector_iff_transpose_mulVec K (fun _ ↦ 1) 1).mp
      (isLeftEigenvector_const_one hcons)) (by simpa [dotProduct] using hπ_sum)
  simp only [inv_one, one_smul] at hpow
  have hc : Continuous fun M : Matrix ι ι ℝ ↦ ∑ y, M x y * p₀ y := by fun_prop
  have hlim := (hc.tendsto _).comp hpow
  have hval : (∑ y, vecMulVec π (fun _ : ι ↦ (1 : ℝ)) x y * p₀ y) = π x := by
    simp only [Matrix.vecMulVec_apply, mul_one, ← Finset.mul_sum, hp₀.sum_eq_one]
  rw [hval] at hlim; exact hlim.congr fun ℓ ↦ by rw [markovChain_eq_pow_mulVec]; rfl
/-- Specialization of eigenvalue bounds to a strictly positive reversible Markov matrix. -/
theorem eigenvalue_bounds_of_positiveMarkov {v : ι → ℝ} {μ : ℝ} (hK : IsPositiveMarkovMatrix K)
    (hπ : IsPosProbDist π) (hrev : IsReversible K π) (hv : v ≠ 0)
    (heig : IsLeftEigenvector K v μ) : -1 < μ ∧ μ ≤ 1 := by
  classical
  exact leftEigenvalue_bounds hπ ((isPositiveMarkovMatrix_iff K).mp hK).2
    hK.isPrimitive hrev hv heig
/-- Specialization of algebraic simplicity of `1` to a strictly positive Markov matrix. -/
theorem charpoly_rootMultiplicity_one_of_positiveMarkov [DecidableEq ι]
    (hK : IsPositiveMarkovMatrix K) (hπ : IsPosProbDist π) (hrev : IsReversible K π) :
    K.charpoly.rootMultiplicity 1 = 1 :=
  charpoly_rootMultiplicity_one hπ ((isPositiveMarkovMatrix_iff K).mp hK).2 hK.isPrimitive hrev
/-- Specialization of stationary convergence to a strictly positive reversible Markov matrix. -/
theorem tendsto_markovChain_stationary_of_positiveMarkov {p₀ : ι → ℝ}
    (hK : IsPositiveMarkovMatrix K) (hπ : IsPosProbDist π) (hrev : IsReversible K π)
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : ι) :
    Tendsto (fun ℓ ↦ markovChain K p₀ ℓ x) atTop (nhds (π x)) := by
  classical
  exact tendsto_markovChain_stationary hK.mem_colStochastic hK.isPrimitive hπ hrev hp₀ x
end GeneralReversibleMarkov

/-! ### Section 2.2: Rahman Convolution Kernels and Detailed Balance -/
section RahmanKernels
variable {n : ℕ} {α β : Fin n → ℝ}
private lemma binomWeight_nonneg (x y : ℕ) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    0 ≤ binomWeight x y a := by rw [binomWeight_def]; have := sub_nonneg.mpr ha₁; positivity
/-- Strict positivity of `binomWeight x y a` when `x ≤ y` and `0 < a < 1`. -/
theorem binomWeight_pos {x y : ℕ} (hxy : x ≤ y) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    0 < binomWeight x y a := by
  rw [binomWeight_def]; have := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos hxy)
  have := sub_pos.mpr ha₁; positivity
/-- Binomial normalization $\sum_{x=0}^y W_1(x; y, a) = 1$. -/
theorem sum_binomWeight_eq_one (y : ℕ) (a : ℝ) :
    ∑ x ∈ Finset.range (y + 1), binomWeight x y a = 1 := by
  rw [Finset.sum_congr rfl fun x _ ↦ show binomWeight x y a =
    a ^ x * (1 - a) ^ (y - x) * (y.choose x : ℝ) by rw [binomWeight_def]; ring,
    ← add_pow, add_sub_cancel, one_pow]
private lemma sum_prod_binomWeight_eq_one {N : ℕ} (y : simplexLattice n N) (α : Fin n → ℝ) :
    ∑ z ∈ simplexLattice n N, (∏ i, binomWeight (z i) (y.1 i) (α i)) = 1 := by
  let B : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (y.1 i + 1)
  have hsub : B ⊆ simplexLattice n N := fun z hz ↦ mem_simplexLattice.mpr <|
    (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp hz i))).trans (mem_simplexLattice.mp y.2)
  have hzero : ∀ z ∈ simplexLattice n N, z ∉ B → ∏ i, binomWeight (z i) (y.1 i) (α i) = 0 := by
    intro z _ hzB; rw [Fintype.mem_piFinset] at hzB; push Not at hzB; obtain ⟨i, hi⟩ := hzB
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (binomWeight_of_gt (Nat.succ_le_iff.mp (not_lt.mp (mt Finset.mem_range.mpr hi))) (α i))
  rw [← Finset.sum_subset hsub hzero, ← Finset.prod_univ_sum (fun i ↦ Finset.range (y.1 i + 1))
    (fun i k ↦ binomWeight k (y.1 i) (α i))]
  exact Finset.prod_eq_one fun i _ ↦ sum_binomWeight_eq_one (y.1 i) (α i)
private lemma multinomWeight_nonneg (x : Fin n → ℕ) (N : ℕ) (hβ₀ : ∀ i, 0 ≤ β i)
    (hβ₁ : ∑ i, β i ≤ 1) : 0 ≤ multinomWeight x N β := by
  rw [multinomWeight_def]; have := sub_nonneg.mpr hβ₁
  have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ pow_nonneg (hβ₀ i) (x i); positivity
/-- Strict positivity of `multinomWeight x N β` when `∑ i, x i ≤ N`, `0 < β_i`, `∑_i β_i < 1`. -/
theorem multinomWeight_pos {N : ℕ} {x : Fin n → ℕ} (hx : ∑ i, x i ≤ N)
    (hβ₀ : ∀ i, 0 < β i) (hβ₁ : ∑ i, β i < 1) : 0 < multinomWeight x N β := by
  rw [multinomWeight_def]; have := Nat.cast_pos (α := ℝ).mpr (simplexChoose_pos hx)
  have := sub_pos.mpr hβ₁
  have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ pow_pos (hβ₀ i) (x i); positivity
/-- Multinomial normalization $\sum_{\bm{x} \in \mathcal{X}} W_n(\bm{x}; N, \bm{\beta}) = 1$. -/
theorem sum_multinomWeight_eq_one (N : ℕ) (hβ₀ : ∀ i, 0 ≤ β i) (hβ₁ : ∑ i, β i ≤ 1) :
    ∑ x ∈ simplexLattice n N, multinomWeight x N β = 1 := by
  set w : Fin (n + 1) → NNReal :=
    @Fin.cons n (fun _ ↦ NNReal) ⟨1 - ∑ i, β i, sub_nonneg.mpr hβ₁⟩ fun i ↦ ⟨β i, hβ₀ i⟩
  rw [← Finset.sum_coe_sort (simplexLattice n N),
    Fintype.sum_equiv (simplexLatticeEquivPiAntidiag n N) (fun x ↦ multinomWeight x.1 N β)
      (fun y ↦ TauCeti.Probability.multinomialWeightReal w y.1) (fun x ↦ by
        rw [simplexLatticeEquivPiAntidiag_apply]
        exact multinomWeight_eq_tauCeti (mem_simplexLattice.mp x.2) hβ₀ hβ₁),
    Finset.sum_coe_sort _ (TauCeti.Probability.multinomialWeightReal w)]
  have htau := TauCeti.Probability.sum_multinomialWeightReal N w
  rw [Fin.sum_univ_succ, show (w 0 : ℝ) + ∑ i : Fin n, (w i.succ : ℝ) = 1 by
    change (1 - ∑ i, β i) + ∑ i, β i = 1; ring, one_pow] at htau; convert htau using 2; ext; simp
/-- `simplexMultinomDist N η` is a positive probability distribution for `0 < η_i`, `∑ η_i < 1`. -/
theorem isPosProbDist_simplexMultinomDist (N : ℕ) {η : Fin n → ℝ}
    (hη₀ : ∀ i, 0 < η i) (hη₁ : ∑ i, η i < 1) : IsPosProbDist (simplexMultinomDist N η) := by
  rw [isPosProbDist_iff]; refine ⟨fun x ↦ simplexMultinomDist_apply N η x ▸
    multinomWeight_pos (mem_simplexLattice.mp x.2) hη₀ hη₁, ?_⟩
  simp only [simplexMultinomDist_apply]
  rw [Finset.sum_coe_sort (simplexLattice n N) (fun x ↦ multinomWeight x N η)]
  exact sum_multinomWeight_eq_one N (fun i ↦ (hη₀ i).le) hη₁.le
/-- Equivalence between `multinomOddsWeight` at `q_i = β_i / (1 - ∑_k β_k)` and `multinomWeight`. -/
theorem multinomOddsWeight_eq_multinomWeight (x : Fin n → ℕ) (N : ℕ) (hβ : ∑ k, β k ≠ 1) :
    multinomOddsWeight x N (fun i ↦ β i / (1 - ∑ k, β k)) = multinomWeight x N β := by
  by_cases hx : ∑ i, x i ≤ N
  · rw [multinomOddsWeight_def, multinomWeight_def]; set b₀ : ℝ := 1 - ∑ k, β k
    have hb₀ : b₀ ≠ 0 := sub_ne_zero.mpr hβ.symm; have hqsum : 1 + ∑ i, β i / b₀ = b₀⁻¹ := by
      rw [← Finset.sum_div]; field_simp; linarith [show b₀ + ∑ i, β i = 1 from sub_add_cancel _ _]
    simp_rw [div_pow]; rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hqsum, inv_pow]
    have hpow : b₀ ^ (N - ∑ i, x i) * b₀ ^ ∑ i, x i = b₀ ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hx]
    field_simp; linear_combination (simplexChoose N x : ℝ) * (∏ i, β i ^ x i) * hpow.symm
  · push Not at hx; simp [multinomOddsWeight_def, multinomWeight_of_gt hx, simplexChoose_of_gt hx]
/-- Bijective odds-parameter correspondence $q_i = \frac{\beta_i}{1 - |\beta|} \iff
\beta_i = \frac{q_i}{1 + |q|}$. -/
theorem beta_odds_correspondence {β q : Fin n → ℝ} (hβ : ∑ k, β k ≠ 1) (hq : 1 + ∑ k, q k ≠ 0) :
    (∀ i, q i = β i / (1 - ∑ k, β k)) ↔ ∀ i, β i = q i / (1 + ∑ k, q k) := by
  have hb₀ : 1 - ∑ k, β k ≠ 0 := sub_ne_zero.mpr hβ.symm
  constructor
  · intro h i; have hs : 1 + ∑ k, q k = (1 - ∑ k, β k)⁻¹ := by
      simp_rw [h, ← Finset.sum_div]; field_simp; ring
    rw [h i, hs, div_inv_eq_mul, div_mul_cancel₀ _ hb₀]
  · intro h i; have hs : 1 - ∑ k, β k = (1 + ∑ k, q k)⁻¹ := by
      simp_rw [h, ← Finset.sum_div]; field_simp; ring
    rw [h i, hs, div_inv_eq_mul, div_mul_cancel₀ _ hq]
private lemma odds_correspondence_of_eq {n : ℕ} {η r : Fin n → ℝ} (hr_pos : 0 < 1 + ∑ k, r k)
    (hη : ∀ i, η i = r i / (1 + ∑ k, r k)) :
    ∀ i, r i = η i / (1 - ∑ k, η k) := by
  have hη_sum : ∑ k, η k ≠ 1 := by
    have : 1 - ∑ k, η k = (1 + ∑ k, r k)⁻¹ := by
      simp_rw [hη, ← Finset.sum_div]; field_simp [hr_pos.ne']; ring
    intro heq; rw [heq, sub_self] at this; exact (inv_pos.mpr hr_pos).ne' this.symm
  exact (beta_odds_correspondence hη_sum hr_pos.ne').mpr hη
/-- Odds-form parameter correspondence for Type (1) reversibility:
$r_i = q_i (1 + p_i)$ with $q_i = \frac{\beta_i}{1 - |\beta|}$ and
$p_i = \frac{\alpha_i}{1 - \alpha_i}$ yields $\eta^{(1)}_i = \frac{r_i}{1 + |r|}$. -/
theorem revEta1_odds_correspondence (h : IsValidRahmanParams α β) :
    let q : Fin n → ℝ := fun i ↦ β i / (1 - ∑ k, β k)
    let p : Fin n → ℝ := fun i ↦ α i / (1 - α i)
    let r : Fin n → ℝ := fun i ↦ q i * (1 + p i)
    (∀ i, revEta1 α β i = r i / (1 + ∑ k, r k)) ∧
      (∀ i, r i = revEta1 α β i / (1 - ∑ k, revEta1 α β k)) ∧
      ∀ i, α i = p i / (1 + p i) := by
  obtain ⟨hα, hβ, hβsum⟩ := (isValidRahmanParams_iff α β).mp h
  have hb₀ : 1 - ∑ k, β k ≠ 0 := sub_ne_zero.mpr hβsum.ne'
  have hα₁ : ∀ i, 1 - α i ≠ 0 := fun i ↦ (sub_pos.mpr (hα i).2).ne'
  intro q p r
  have hr_eq : ∀ i, r i = β i / (1 - α i) / (1 - ∑ k, β k) := fun i ↦ by
    simp only [r, q, p]; field_simp [hb₀, hα₁ i]; ring
  have h1r : 1 + ∑ k, r k = revDenom1 α β / (1 - ∑ k, β k) := by
    simp_rw [hr_eq, ← Finset.sum_div, revDenom1_def]
    have hsum : ∑ k, β k / (1 - α k) = ∑ k, β k + ∑ k, α k * β k / (1 - α k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hα₁ k]; ring
    field_simp [hb₀]; rw [hsum]; ring
  have h1r_pos : 0 < 1 + ∑ k, r k := by
    rw [h1r, revDenom1_def]
    refine div_pos ?_ (sub_pos.mpr hβsum)
    have : 0 ≤ ∑ k, α k * β k / (1 - α k) := Finset.sum_nonneg fun k _ ↦
      div_nonneg (mul_nonneg (hα k).1.le (hβ k).1.le) (sub_pos.mpr (hα k).2).le
    linarith
  have hη : ∀ i, revEta1 α β i = r i / (1 + ∑ k, r k) := fun i ↦ by
    rw [revEta1_apply, div_eq_mul_inv, hr_eq, h1r]; field_simp [hb₀]
  refine ⟨hη, odds_correspondence_of_eq h1r_pos hη, fun i ↦ ?_⟩
  simp only [p]; field_simp [hα₁ i]; ring
/-- Odds-form parameter correspondence for Type (2) reversibility:
$r_i = \frac{q_i (1 + p_i)}{1 + |q|} = \frac{\beta_i}{1 - \alpha_i}$ yields
$\eta^{(2)}_i = \frac{r_i}{1 + |r|}$. -/
theorem revEta2_odds_correspondence (h : IsValidRahmanParams α β) :
    let q : Fin n → ℝ := fun i ↦ β i / (1 - ∑ k, β k)
    let p : Fin n → ℝ := fun i ↦ α i / (1 - α i)
    let r : Fin n → ℝ := fun i ↦ q i * (1 + p i) / (1 + ∑ k, q k)
    (∀ i, revEta2 α β i = r i / (1 + ∑ k, r k)) ∧
      (∀ i, r i = revEta2 α β i / (1 - ∑ k, revEta2 α β k)) ∧
      ∀ i, r i = β i / (1 - α i) := by
  obtain ⟨hα, hβ, hβsum⟩ := (isValidRahmanParams_iff α β).mp h
  have hb₀ : 1 - ∑ k, β k ≠ 0 := sub_ne_zero.mpr hβsum.ne'
  have hα₁ : ∀ i, 1 - α i ≠ 0 := fun i ↦ (sub_pos.mpr (hα i).2).ne'
  intro q p r
  have hqsum : 1 + ∑ k, q k = (1 - ∑ k, β k)⁻¹ := by
    simp_rw [q, ← Finset.sum_div]; field_simp [hb₀]; ring
  have hr_eq : ∀ i, r i = β i / (1 - α i) := fun i ↦ by
    simp only [r, q, p, hqsum]; field_simp [hb₀, hα₁ i]; ring
  have h1r : 1 + ∑ k, r k = revDenom2 α β := by simp_rw [hr_eq, revDenom2_def]
  have h1r_pos : 0 < 1 + ∑ k, r k := by
    rw [h1r, revDenom2_def]
    have : 0 ≤ ∑ k, β k / (1 - α k) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (hβ k).1.le (sub_pos.mpr (hα k).2).le
    linarith
  have hη : ∀ i, revEta2 α β i = r i / (1 + ∑ k, r k) := fun i ↦ by
    rw [revEta2_apply, hr_eq, h1r]; ring
  exact ⟨hη, odds_correspondence_of_eq h1r_pos hη, hr_eq⟩
private lemma sum_sub_of_le {x z : Fin n → ℕ} (hz : ∀ i, z i ≤ x i) :
    ∑ i, (x - z) i = ∑ i, x i - ∑ i, z i := by
  have : (∑ i, (x - z) i) + ∑ i, z i = ∑ i, x i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hz i)
  omega
private lemma kernelTerm_nonneg {M : ℕ} (h : IsValidRahmanParams α β) (x y z : Fin n → ℕ) :
    0 ≤ (if ∀ i, z i ≤ x i then
      multinomWeight (x - z) M β * ∏ i, binomWeight (z i) (y i) (α i) else 0) := by
  obtain ⟨hα, hβ, hβsum⟩ := (isValidRahmanParams_iff α β).mp h; split_ifs
  · exact mul_nonneg (multinomWeight_nonneg _ _ (fun i ↦ (hβ i).1.le) hβsum.le)
      (Finset.prod_nonneg fun i _ ↦ binomWeight_nonneg _ _ (hα i).1.le (hα i).2.le)
  · exact le_rfl
/-- Strict entrywise positivity of $K_n^{(1)}$ on `simplexLattice n N`. -/
theorem rahmanKernel1_pos (N : ℕ) (h : IsValidRahmanParams α β) (x y : simplexLattice n N) :
    0 < rahmanKernel1 N α β x y := by
  obtain ⟨hα, hβ, hβsum⟩ := (isValidRahmanParams_iff α β).mp h; rw [rahmanKernel1_apply]
  refine Finset.sum_pos' (fun z _ ↦ kernelTerm_nonneg h x.1 y.1 z)
    ⟨0, zero_mem_simplexLattice n N, ?_⟩
  simp only [Pi.zero_apply, Nat.zero_le, implies_true, ↓reduceIte, Finset.sum_const_zero, tsub_zero]
  exact mul_pos (multinomWeight_pos (mem_simplexLattice.mp x.2) (fun i ↦ (hβ i).1) hβsum)
    (Finset.prod_pos fun i _ ↦ binomWeight_pos (Nat.zero_le _) (hα i).1 (hα i).2)
/-- Entrywise nonnegativity of $K_n^{(2)}$ on `simplexLattice n N`. -/
theorem rahmanKernel2_nonneg (N : ℕ) (h : IsValidRahmanParams α β) (x y : simplexLattice n N) :
    0 ≤ rahmanKernel2 N α β x y := by
  rw [rahmanKernel2_apply]; exact Finset.sum_nonneg fun z _ ↦ kernelTerm_nonneg h x.1 y.1 z
/-- Single-step positivity: $K_n^{(2)}(\bm{x}, \bm{y}) > 0 \iff \sum_i \max(x_i, y_i) \le N$. -/
theorem rahmanKernel2_pos_iff (N : ℕ) (h : IsValidRahmanParams α β) (x y : simplexLattice n N) :
    0 < rahmanKernel2 N α β x y ↔ ∑ i, max (x.1 i) (y.1 i) ≤ N := by
  obtain ⟨hα, hβ, hβsum⟩ := (isValidRahmanParams_iff α β).mp h; constructor
  · intro hpos; by_contra! hgt; refine hpos.ne' ?_
    rw [rahmanKernel2_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_; split_ifs with hzx
    · by_cases hzy : ∀ i, z i ≤ y.1 i
      · have hle : ∑ i, max (x.1 i) (y.1 i) ≤ ∑ i, (x.1 - z) i + ∑ i, y.1 i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ by
            have := hzx i; have := hzy i; simp only [Pi.sub_apply]; omega
        have := mem_simplexLattice.mp y.2; rw [multinomWeight_of_gt (by omega), zero_mul]
      · push Not at hzy; obtain ⟨i, hi⟩ := hzy
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (binomWeight_of_gt hi (α i)), mul_zero]
    · rfl
  · intro hmax; rw [rahmanKernel2_apply]; let z : Fin n → ℕ := fun i ↦ min (x.1 i) (y.1 i)
    refine Finset.sum_pos' (fun w _ ↦ kernelTerm_nonneg h x.1 y.1 w) ⟨z, mem_simplexLattice.mpr <|
      (Finset.sum_le_sum fun i _ ↦ Nat.min_le_left _ _).trans (mem_simplexLattice.mp x.2), ?_⟩
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (fun i ↦ Nat.min_le_left _ _) hnot]
    have hxz : ∑ i, (x.1 - z) i ≤ N - ∑ i, y.1 i := by
      have : (∑ i, (x.1 - z) i) + ∑ i, y.1 i = ∑ i, max (x.1 i) (y.1 i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [z, Pi.sub_apply]; omega
      omega
    exact mul_pos (multinomWeight_pos hxz (fun i ↦ (hβ i).1) hβsum)
      (Finset.prod_pos fun i _ ↦ binomWeight_pos (Nat.min_le_right _ _) (hα i).1 (hα i).2)
/-- For $n \le 1$, $K_n^{(2)}$ is strictly positive at every entry in a single step. -/
theorem rahmanKernel2_pos_of_n_le_one (hn : n ≤ 1) (N : ℕ) (h : IsValidRahmanParams α β)
    (x y : simplexLattice n N) : 0 < rahmanKernel2 N α β x y := by
  rw [rahmanKernel2_pos_iff N h x y]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp
  · simp only [Fin.sum_univ_one]; exact max_le
      (by simpa [Fin.sum_univ_one] using mem_simplexLattice.mp x.2)
      (by simpa [Fin.sum_univ_one] using mem_simplexLattice.mp y.2)
/-- Explicit $n = 2, N = 1$ witness showing $K_2^{(2)}((1, 0), (0, 1)) = 0$ for valid parameters. -/
theorem rahmanKernel2_counterexample_dim2 :
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 3]; let β : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let e₀ : simplexLattice 2 1 := ⟨![1, 0], by simp [Fin.sum_univ_two]⟩
    let e₁ : simplexLattice 2 1 := ⟨![0, 1], by simp [Fin.sum_univ_two]⟩
    IsValidRahmanParams α β ∧ rahmanKernel2 1 α β e₀ e₁ = 0 := by
  dsimp only; have hv : IsValidRahmanParams (![(1 : ℝ) / 2, 1 / 3]) (![(1 : ℝ) / 4, 1 / 4]) := by
    rw [isValidRahmanParams_iff, Fin.forall_fin_two, Fin.forall_fin_two, Fin.sum_univ_two]; norm_num
  refine ⟨hv, le_antisymm (not_lt.mp ?_) (rahmanKernel2_nonneg 1 hv _ _)⟩
  rw [rahmanKernel2_pos_iff 1 hv]; decide
/-- Strict entrywise positivity of the two-step transition matrix $(K_n^{(2)})^2$. -/
theorem rahmanKernel2_sq_pos (N : ℕ) (h : IsValidRahmanParams α β) (x y : simplexLattice n N) :
    0 < ((rahmanKernel2 N α β) ^ 2) x y := by
  rw [sq, Matrix.mul_apply]; let o : simplexLattice n N := ⟨0, zero_mem_simplexLattice n N⟩
  refine Finset.sum_pos'
    (fun w _ ↦ mul_nonneg (rahmanKernel2_nonneg N h x w) (rahmanKernel2_nonneg N h w y))
    ⟨o, Finset.mem_univ o, mul_pos ?_ ?_⟩
  · rw [rahmanKernel2_pos_iff N h x o]; simpa [o] using mem_simplexLattice.mp x.2
  · rw [rahmanKernel2_pos_iff N h o y]; simpa [o] using mem_simplexLattice.mp y.2
/-- Primitivity of $K_n^{(2)}$ on `simplexLattice n N` (`k = 2`). -/
theorem isPrimitive_rahmanKernel2 (N : ℕ) (h : IsValidRahmanParams α β) :
    (rahmanKernel2 N α β).IsPrimitive :=
  ⟨rahmanKernel2_nonneg N h, 2, by decide, rahmanKernel2_sq_pos N h⟩
private lemma sum_kernel_col {N : ℕ} (h : IsValidRahmanParams α β) (y : simplexLattice n N)
    (M : (Fin n → ℕ) → ℕ)
    (hM : ∀ z ∈ simplexLattice n N, (∀ i, z i ≤ y.1 i) → M z + ∑ i, z i ≤ N) :
    ∑ x : simplexLattice n N, ∑ z ∈ simplexLattice n N, (if ∀ i, z i ≤ x.1 i then
      multinomWeight (x.1 - z) (M z) β * ∏ i, binomWeight (z i) (y.1 i) (α i) else 0) = 1 := by
  obtain ⟨_, hβ, hβsum⟩ := (isValidRahmanParams_iff α β).mp h; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun z hz ↦ ?_).trans (sum_prod_binomWeight_eq_one y α)
  simp_rw [← ite_zero_mul, ← Finset.sum_mul]; by_cases hzy : ∀ i, z i ≤ y.1 i
  · suffices ∑ x : simplexLattice n N,
        (if ∀ i, z i ≤ x.1 i then multinomWeight (x.1 - z) (M z) β else 0) = 1 by rw [this, one_mul]
    rw [Finset.sum_coe_sort (simplexLattice n N)
      (fun x ↦ if ∀ i, z i ≤ x i then multinomWeight (x - z) (M z) β else 0)]
    let shift : (Fin n → ℕ) → (Fin n → ℕ) := fun w i ↦ w i + z i
    have himg : (simplexLattice n (M z)).image shift ⊆ simplexLattice n N := fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx; rw [mem_simplexLattice] at hw ⊢
      have := hM z hz hzy; have : ∑ i, shift w i = ∑ i, w i + ∑ i, z i := Finset.sum_add_distrib
      omega
    have hzero : ∀ x ∈ simplexLattice n N, x ∉ (simplexLattice n (M z)).image shift →
        (if ∀ i, z i ≤ x i then multinomWeight (x - z) (M z) β else 0) = 0 := fun x _ hx_not ↦ by
      split_ifs with hzx
      · exact multinomWeight_of_gt (not_le.mp (mt mem_simplexLattice.mpr fun hm ↦ hx_not <|
          Finset.mem_image.mpr ⟨x - z, hm, funext fun i ↦ Nat.sub_add_cancel (hzx i)⟩)) β
      · rfl
    rw [← Finset.sum_subset himg hzero, Finset.sum_image (g := shift) fun _ _ _ _ heq ↦
      funext fun i ↦ Nat.add_right_cancel (congr_fun heq i), Finset.sum_congr rfl fun w _ ↦ by
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (fun i ↦ Nat.le_add_left (z i) (w i)) hnot,
          show shift w - z = w from funext fun i ↦ Nat.add_sub_cancel (w i) (z i)]]
    exact sum_multinomWeight_eq_one (M z) (fun i ↦ (hβ i).1.le) hβsum.le
  · push Not at hzy; obtain ⟨i, hi⟩ := hzy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (binomWeight_of_gt hi (α i)), mul_zero]
/-- Conservation of probability $\sum_{\bm{x} \in \mathcal{X}} K_n^{(1)}(\bm{x}, \bm{y}) = 1$. -/
theorem isConservationOfProb_rahmanKernel1 (N : ℕ) (h : IsValidRahmanParams α β) :
    IsConservationOfProb (rahmanKernel1 N α β) := by
  rw [isConservationOfProb_iff]; intro y; simp only [rahmanKernel1_apply]
  exact sum_kernel_col h y (fun z ↦ N - ∑ i, z i) fun _ hz _ ↦ by
    have := mem_simplexLattice.mp hz; omega
/-- Conservation of probability $\sum_{\bm{x} \in \mathcal{X}} K_n^{(2)}(\bm{x}, \bm{y}) = 1$. -/
theorem isConservationOfProb_rahmanKernel2 (N : ℕ) (h : IsValidRahmanParams α β) :
    IsConservationOfProb (rahmanKernel2 N α β) := by
  rw [isConservationOfProb_iff]; intro y; simp only [rahmanKernel2_apply]
  exact sum_kernel_col h y (fun _ ↦ N - ∑ i, y.1 i) fun _ _ hzy ↦ by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hzy i
    have := mem_simplexLattice.mp y.2; omega
/-- $K_n^{(1)}$ is a strictly positive Markov transition matrix. -/
theorem isPositiveMarkovMatrix_rahmanKernel1 (N : ℕ) (h : IsValidRahmanParams α β) :
    IsPositiveMarkovMatrix (rahmanKernel1 N α β) :=
  (isPositiveMarkovMatrix_iff _).mpr ⟨rahmanKernel1_pos N h, isConservationOfProb_rahmanKernel1 N h⟩
/-- Primitivity of $K_n^{(1)}$ on `simplexLattice n N` (`k = 1`). -/
theorem isPrimitive_rahmanKernel1 (N : ℕ) (h : IsValidRahmanParams α β) :
    (rahmanKernel1 N α β).IsPrimitive := (isPositiveMarkovMatrix_rahmanKernel1 N h).isPrimitive
/-- $K_n^{(2)}$ is a column-stochastic transition matrix. -/
theorem mem_colStochastic_rahmanKernel2 (N : ℕ) (h : IsValidRahmanParams α β) :
    rahmanKernel2 N α β ∈ Matrix.colStochastic ℝ (simplexLattice n N) :=
  Matrix.mem_colStochastic_iff_sum.mpr
    ⟨rahmanKernel2_nonneg N h,
      (isConservationOfProb_iff _).mp (isConservationOfProb_rahmanKernel2 N h)⟩
private lemma revDenom1_pos (h : IsValidRahmanParams α β) : 0 < revDenom1 α β := by
  obtain ⟨hα, hβ, _⟩ := (isValidRahmanParams_iff α β).mp h; rw [revDenom1_def]
  have : 0 ≤ ∑ k, α k * β k / (1 - α k) := Finset.sum_nonneg fun k _ ↦ by
    have := sub_pos.mpr (hα k).2; have := (hα k).1; have := (hβ k).1; positivity
  linarith
/-- Normalization identities for the Type (1) parameters `revEta1 α β`. -/
theorem revEta1_identities (h : IsValidRahmanParams α β) :
    (∀ i, (1 - α i) / β i * revEta1 α β i = (revDenom1 α β)⁻¹) ∧
      1 - ∑ i, revEta1 α β i = (1 - ∑ i, β i) / revDenom1 α β ∧
      1 - ∑ k, α k * revEta1 α β k = (revDenom1 α β)⁻¹ := by
  have := (revDenom1_pos h).ne'; obtain ⟨hα, hβ, _⟩ := (isValidRahmanParams_iff α β).mp h
  refine ⟨fun i ↦ by rw [revEta1_apply]; have := (sub_pos.mpr (hα i).2).ne'
                     have := (hβ i).1.ne'; field_simp, ?_, ?_⟩
  · simp only [revEta1_apply, ← Finset.sum_mul]
    rw [show ∑ i, β i / (1 - α i) = ∑ i, β i + (revDenom1 α β - 1) by
      rw [revDenom1_def, add_sub_cancel_left, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by have := (sub_pos.mpr (hα i).2).ne'; field_simp; ring]
    field_simp; ring
  · simp_rw [revEta1_apply, show ∀ k, α k * (β k / (1 - α k) * (revDenom1 α β)⁻¹) =
      (α k * β k / (1 - α k)) * (revDenom1 α β)⁻¹ from fun _ ↦ by ring, ← Finset.sum_mul,
      show ∑ k, α k * β k / (1 - α k) = revDenom1 α β - 1 by rw [revDenom1_def]; ring]
    field_simp; ring
private lemma isValidRahmanParams_of_pos_sum_lt {η : Fin n → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i < 1) (hη : ∀ i, 0 < η i) (hsum : ∑ i, η i < 1) :
    IsValidRahmanParams α η := (isValidRahmanParams_iff α η).mpr ⟨hα, fun i ↦ ⟨hη i,
  lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ (hη j).le) (Finset.mem_univ i)) hsum⟩, hsum⟩
/-- The Type (1) reversible parameter vector `revEta1 α β` satisfies `IsValidRahmanParams`. -/
theorem isValidRahmanParams_revEta1 (h : IsValidRahmanParams α β) :
    IsValidRahmanParams α (revEta1 α β) := by
  obtain ⟨hα, hβ, hβsum⟩ := (isValidRahmanParams_iff α β).mp h; have := revDenom1_pos h
  refine isValidRahmanParams_of_pos_sum_lt hα (fun i ↦ ?_) ?_
  · rw [revEta1_apply]; have := sub_pos.mpr (hα i).2; have := (hβ i).1; positivity
  · have := sub_pos.mpr hβsum
    have : 0 < 1 - ∑ i, revEta1 α β i := by rw [(revEta1_identities h).2.1]; positivity
    linarith
/-- `simplexMultinomDist N (revEta1 α β)` is a strictly positive probability distribution. -/
theorem isPosProbDist_simplexMultinomDist_revEta1 (N : ℕ) (h : IsValidRahmanParams α β) :
    IsPosProbDist (simplexMultinomDist N (revEta1 α β)) := by
  obtain ⟨_, hη, hηsum⟩ := (isValidRahmanParams_iff α _).mp (isValidRahmanParams_revEta1 h)
  exact isPosProbDist_simplexMultinomDist N (fun i ↦ (hη i).1) hηsum
private lemma revDenom2_pos (h : IsValidRahmanParams α β) : 0 < revDenom2 α β := by
  obtain ⟨hα, hβ, _⟩ := (isValidRahmanParams_iff α β).mp h; rw [revDenom2_def]
  have : 0 ≤ ∑ k, β k / (1 - α k) := Finset.sum_nonneg fun k _ ↦ by
    have := sub_pos.mpr (hα k).2; have := (hβ k).1; positivity
  linarith
/-- Normalization identity `1 - ∑ i, revEta2 α β i = (revDenom2 α β)⁻¹` for Type (2). -/
theorem one_sub_sum_revEta2 (h : IsValidRahmanParams α β) :
    1 - ∑ i, revEta2 α β i = (revDenom2 α β)⁻¹ := by
  have := (revDenom2_pos h).ne'; simp only [revEta2_apply, ← Finset.sum_mul,
    show ∑ i, β i / (1 - α i) = revDenom2 α β - 1 by rw [revDenom2_def]; ring]; field_simp; ring
/-- The Type (2) reversible parameter vector `revEta2 α β` satisfies `IsValidRahmanParams`. -/
theorem isValidRahmanParams_revEta2 (h : IsValidRahmanParams α β) :
    IsValidRahmanParams α (revEta2 α β) := by
  obtain ⟨hα, hβ, _⟩ := (isValidRahmanParams_iff α β).mp h; have := revDenom2_pos h
  refine isValidRahmanParams_of_pos_sum_lt hα (fun i ↦ ?_) ?_
  · rw [revEta2_apply]; have := sub_pos.mpr (hα i).2; have := (hβ i).1; positivity
  · have : 0 < 1 - ∑ i, revEta2 α β i := by rw [one_sub_sum_revEta2 h]; positivity
    linarith
/-- `simplexMultinomDist N (revEta2 α β)` is a strictly positive probability distribution. -/
theorem isPosProbDist_simplexMultinomDist_revEta2 (N : ℕ) (h : IsValidRahmanParams α β) :
    IsPosProbDist (simplexMultinomDist N (revEta2 α β)) := by
  obtain ⟨_, hη, hηsum⟩ := (isValidRahmanParams_iff α _).mp (isValidRahmanParams_revEta2 h)
  exact isPosProbDist_simplexMultinomDist N (fun i ↦ (hη i).1) hηsum
private lemma comb_symm_eq {N M₁ M₂ : ℕ} {x y z : Fin n → ℕ}
    (hxN : ∑ i, x i ≤ N) (hyN : ∑ i, y i ≤ N) (hzx : ∀ i, z i ≤ x i) (hzy : ∀ i, z i ≤ y i)
    (hxM : ∑ i, (x - z) i ≤ M₁) (hyM : ∑ i, (y - z) i ≤ M₂)
    (hfac : M₁.factorial * (M₂ - ∑ i, (y - z) i).factorial * (N - ∑ i, x i).factorial =
      M₂.factorial * (M₁ - ∑ i, (x - z) i).factorial * (N - ∑ i, y i).factorial) :
    (simplexChoose M₁ (x - z) : ℝ) * (∏ i, ((y i).choose (z i) : ℝ)) * (simplexChoose N y : ℝ) =
      (simplexChoose M₂ (y - z) : ℝ) * (∏ i, ((x i).choose (z i) : ℝ)) *
        (simplexChoose N x : ℝ) := by
  norm_cast; have hstep : ∀ (M : ℕ) (u v : Fin n → ℕ), ∑ i, v i ≤ N → (∀ i, z i ≤ v i) →
      ∑ i, (u - z) i ≤ M → (simplexChoose M (u - z) * (∏ i, (v i).choose (z i)) *
        simplexChoose N v) * ((M - ∑ i, (u - z) i).factorial * (N - ∑ i, v i).factorial *
          ∏ i, ((u i - z i).factorial * (v i - z i).factorial * (z i).factorial)) =
        M.factorial * N.factorial := fun M u v hvN hzv huM ↦ by
    calc _ = (simplexChoose M (u - z) *
          ((M - ∑ i, (u - z) i).factorial * ∏ i, (u i - z i).factorial)) *
        (simplexChoose N v * ((N - ∑ i, v i).factorial *
          ∏ i, ((v i).choose (z i) * (z i).factorial * (v i - z i).factorial))) := by
          simp_rw [Finset.prod_mul_distrib]; ring
      _ = M.factorial * N.factorial := by
          have hsu := simplexChoose_mul_factorial huM; simp only [Pi.sub_apply] at hsu ⊢
          rw [hsu, Finset.prod_congr rfl fun i _ ↦
            Nat.choose_mul_factorial_mul_factorial (hzv i), simplexChoose_mul_factorial hvN]
  have h1 := hstep M₁ x y hyN hzy hxM; have h2 := hstep M₂ y x hxN hzx hyM
  have hp : (∏ i, ((y i - z i).factorial * (x i - z i).factorial * (z i).factorial)) =
      ∏ i, ((x i - z i).factorial * (y i - z i).factorial * (z i).factorial) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hp] at h2; let F := (M₁ - ∑ i, (x - z) i).factorial * (M₂ - ∑ i, (y - z) i).factorial *
    (N - ∑ i, x i).factorial * (N - ∑ i, y i).factorial *
    ∏ i, ((x i - z i).factorial * (y i - z i).factorial * (z i).factorial)
  refine Nat.eq_of_mul_eq_mul_right (by dsimp only [F]; positivity : 0 < F) ?_
  dsimp only [F]; zify at h1 h2 hfac ⊢
  linear_combination (M₂ - ∑ i, (y - z) i).factorial * (N - ∑ i, x i).factorial * h1 -
    (M₁ - ∑ i, (x - z) i).factorial * (N - ∑ i, y i).factorial * h2 + N.factorial * hfac
private lemma weight_prod_eq {N M : ℕ} {η : Fin n → ℝ} (hα : ∀ i, 1 - α i ≠ 0)
    {c DInv : ℝ} (hη₀ : 1 - ∑ i, η i = c * DInv) (hη : ∀ i, η i = β i / (1 - α i) * DInv)
    {x y z : Fin n → ℕ} (hyN : ∑ i, y i ≤ N) (hzy : ∀ i, z i ≤ y i) :
    multinomWeight (x - z) M β * (∏ i, binomWeight (z i) (y i) (α i)) * multinomWeight y N η =
      ((simplexChoose M (x - z) : ℝ) * (∏ i, ((y i).choose (z i) : ℝ)) * (simplexChoose N y : ℝ)) *
        ((1 - ∑ i, β i) ^ (M - ∑ i, (x - z) i) * c ^ (N - ∑ i, y i)) * (DInv ^ N *
          ∏ i, (β i ^ (x i - z i) * β i ^ (y i - z i) * (α i * (β i / (1 - α i))) ^ z i)) := by
  have hbin : (∏ i, binomWeight (z i) (y i) (α i)) =
      (∏ i, ((y i).choose (z i) : ℝ)) * ∏ i, (α i ^ z i * (1 - α i) ^ (y i - z i)) := by
    simp_rw [binomWeight_def, mul_assoc]; exact Finset.prod_mul_distrib
  rw [hbin, multinomWeight_def, multinomWeight_def, hη₀]; simp_rw [Pi.sub_apply, hη]
  have heta : (c * DInv) ^ (N - ∑ i, y i) * ∏ i, (β i / (1 - α i) * DInv) ^ y i =
      c ^ (N - ∑ i, y i) * DInv ^ N * ∏ i, (β i / (1 - α i)) ^ y i := by
    rw [mul_pow]; simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hp : DInv ^ (N - ∑ i, y i) * DInv ^ ∑ i, y i = DInv ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hyN]
    linear_combination c ^ (N - ∑ i, y i) * (∏ i, (β i / (1 - α i)) ^ y i) * hp
  have hcoord : (∏ i, β i ^ (x i - z i)) * (∏ i, (α i ^ z i * (1 - α i) ^ (y i - z i))) *
      (∏ i, (β i / (1 - α i)) ^ y i) =
      ∏ i, (β i ^ (x i - z i) * β i ^ (y i - z i) * (α i * (β i / (1 - α i))) ^ z i) := by
    simp_rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (β i / (1 - α i)) ^ y i =
      (β i / (1 - α i)) ^ (y i - z i) * (β i / (1 - α i)) ^ z i by
      rw [← pow_add, Nat.sub_add_cancel (hzy i)], div_pow, mul_pow]
    have hcancel := mul_div_cancel₀ (β i ^ (y i - z i)) (pow_ne_zero (y i - z i) (hα i))
    linear_combination β i ^ (x i - z i) * α i ^ z i * (β i / (1 - α i)) ^ z i * hcancel
  rw [mul_assoc (simplexChoose N y : ℝ), heta]
  linear_combination ((simplexChoose M (fun i ↦ x i - z i) : ℝ) *
    (∏ i, ((y i).choose (z i) : ℝ)) * (simplexChoose N y : ℝ)) *
    ((1 - ∑ i, β i) ^ (M - ∑ i, (x i - z i)) * c ^ (N - ∑ i, y i)) * DInv ^ N * hcoord
private lemma term_rev_ite {N M₁ M₂ : ℕ} {η : Fin n → ℝ} {x y z : Fin n → ℕ}
    (h : (∀ i, z i ≤ x i) → (∀ i, z i ≤ y i) →
      multinomWeight (x - z) M₁ β * (∏ i, binomWeight (z i) (y i) (α i)) * multinomWeight y N η =
      multinomWeight (y - z) M₂ β * (∏ i, binomWeight (z i) (x i) (α i)) * multinomWeight x N η) :
    (if ∀ i, z i ≤ x i then
      multinomWeight (x - z) M₁ β * ∏ i, binomWeight (z i) (y i) (α i) else 0) *
      multinomWeight y N η = (if ∀ i, z i ≤ y i then
      multinomWeight (y - z) M₂ β * ∏ i, binomWeight (z i) (x i) (α i) else 0) *
      multinomWeight x N η := by
  have hb0 : ∀ {u : Fin n → ℕ}, ¬ (∀ i, z i ≤ u i) → ∏ i, binomWeight (z i) (u i) (α i) = 0 := by
    intro u hu; push Not at hu; rcases hu with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (binomWeight_of_gt hi (α i))
  split_ifs with hzx hzy
  · exact h hzx hzy
  · rw [hb0 hzy, mul_zero, zero_mul, zero_mul]
  · rw [hb0 hzx, mul_zero, zero_mul, zero_mul]
  · simp
private lemma sub_le_and_eq {x z : Fin n → ℕ} {M : ℕ} (hzx : ∀ i, z i ≤ x i)
    (h : ∑ i, x i ≤ M + ∑ i, z i) :
    ∑ i, (x - z) i ≤ M ∧ M - ∑ i, (x - z) i = M + ∑ i, z i - ∑ i, x i := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hzx i; rw [sum_sub_of_le hzx]; omega
/-- Detailed balance of $K_n^{(1)}$ with respect to `simplexMultinomDist N (revEta1 α β)`. -/
theorem isReversible_rahmanKernel1 (N : ℕ) (h : IsValidRahmanParams α β) :
    IsReversible (rahmanKernel1 N α β) (simplexMultinomDist N (revEta1 α β)) := by
  have hα : ∀ i, 1 - α i ≠ 0 :=
    fun i ↦ (sub_pos.mpr (((isValidRahmanParams_iff α β).mp h).1 i).2).ne'
  have hη₀ : 1 - ∑ i, revEta1 α β i = (1 - ∑ i, β i) * (revDenom1 α β)⁻¹ := by
    rw [(revEta1_identities h).2.1, div_eq_mul_inv]
  rw [isReversible_iff]; intro x y
  simp only [rahmanKernel1_apply, simplexMultinomDist_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ term_rev_ite fun hzx hzy ↦ ?_
  have hxN := mem_simplexLattice.mp x.2; have hyN := mem_simplexLattice.mp y.2
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hzx i
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hzy i
  obtain ⟨hxM, hsubx⟩ := sub_le_and_eq hzx (M := N - ∑ i, z i) (by omega)
  obtain ⟨hyM, hsuby⟩ := sub_le_and_eq hzy (M := N - ∑ i, z i) (by omega)
  rw [show N - ∑ i, z i + ∑ i, z i = N by omega] at hsubx hsuby
  rw [weight_prod_eq hα hη₀ (revEta1_apply α β) hyN hzy,
    weight_prod_eq hα hη₀ (revEta1_apply α β) hxN hzx,
    comb_symm_eq hxN hyN hzx hzy hxM hyM (by rw [hsubx, hsuby]; ring), hsubx, hsuby,
    mul_comm ((1 - ∑ i, β i) ^ (N - ∑ i, x.1 i)), Finset.prod_congr rfl fun i _ ↦
      congr_arg (· * (α i * (β i / (1 - α i))) ^ z i) (mul_comm _ _)]
/-- Detailed balance of $K_n^{(2)}$ with respect to `simplexMultinomDist N (revEta2 α β)`. -/
theorem isReversible_rahmanKernel2 (N : ℕ) (h : IsValidRahmanParams α β) :
    IsReversible (rahmanKernel2 N α β) (simplexMultinomDist N (revEta2 α β)) := by
  have hα : ∀ i, 1 - α i ≠ 0 :=
    fun i ↦ (sub_pos.mpr (((isValidRahmanParams_iff α β).mp h).1 i).2).ne'
  have hη₀ : 1 - ∑ i, revEta2 α β i = 1 * (revDenom2 α β)⁻¹ := by
    rw [one_sub_sum_revEta2 h, one_mul]
  rw [isReversible_iff]; intro x y
  simp only [rahmanKernel2_apply, simplexMultinomDist_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ term_rev_ite fun hzx hzy ↦ ?_
  have hxN := mem_simplexLattice.mp x.2; have hyN := mem_simplexLattice.mp y.2
  by_cases hxyN : ∑ i, x.1 i + ∑ i, y.1 i ≤ N + ∑ i, z i
  · obtain ⟨hxM, hsubx⟩ := sub_le_and_eq hzx (M := N - ∑ i, y.1 i) (by omega)
    obtain ⟨hyM, hsuby⟩ := sub_le_and_eq hzy (M := N - ∑ i, x.1 i) (by omega)
    have hsub : (N - ∑ i, y.1 i) - ∑ i, (x.1 - z) i = (N - ∑ i, x.1 i) - ∑ i, (y.1 - z) i := by
      omega
    rw [weight_prod_eq hα hη₀ (revEta2_apply α β) hyN hzy,
      weight_prod_eq hα hη₀ (revEta2_apply α β) hxN hzx,
      comb_symm_eq hxN hyN hzx hzy hxM hyM (by rw [hsub]; ring), hsub, one_pow, one_pow,
      Finset.prod_congr rfl fun i _ ↦
        congr_arg (· * (α i * (β i / (1 - α i))) ^ z i) (mul_comm _ _)]
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hzx i
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hzy i
    have hgx : N - ∑ i, y.1 i < ∑ i, (x.1 - z) i := by rw [sum_sub_of_le hzx]; omega
    have hgy : N - ∑ i, x.1 i < ∑ i, (y.1 - z) i := by rw [sum_sub_of_le hzy]; omega
    rw [multinomWeight_of_gt hgx, multinomWeight_of_gt hgy]; ring
end RahmanKernels
end Papers.arxiv_2310_17853
