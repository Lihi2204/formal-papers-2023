module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2308_06478.TensorPreliminaries

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Thompson Metric on Positive Definite Complex Matrices and Tensors

Thompson dominance ratio and Thompson metric on positive definite complex matrices/tensors from
Section 3.1 of Shih-Yu Chang, *Tail bounds for Multivariate Random Tensor Means*
(`arXiv:2308.06478v1`), including its spectral characterization, Euclidean operator-norm identity,
metric axioms, invertible congruence and inversion invariance, and a sharp `2 × 2` counterexample
to the unsymmetrized `eigMax`-log expression.

## Main declarations

- `thompsonRatio`, `thompsonRatio_def`, `thompsonRatio_smul`, `thompsonRatio_eq_eigMax`,
  `thompsonRatio_conj_isUnit`, `thompsonRatio_pos`, `le_thompsonRatio_smul`,
  `le_smul_iff_thompsonRatio_le`, `thompsonRatio_self`.
- `thompsonMetric`, `thompsonMetric_def`, `thompsonMetric_comm`, `thompsonMetric_smul`,
  `thompsonMetric_conj_isUnit`, `thompsonMetric_self`, `thompsonMetric_le_iff`,
  `thompsonMetric_nonneg`, `thompsonMetric_lt_iff`, `thompsonMetric_eq_zero_iff`,
  `thompsonMetric_pos_iff`, `thompsonMetric_triangle`, `thompsonMetric_inv`,
  `thompsonMetric_eq_max_eigMax_neg_eigMin_log`, `thompsonMetric_eq_l2_opNorm_log`,
  `not_thompsonMetric_eq_eigMax_log_fin_two`.

## Source correspondence

- Eq. (5) (Section 3.1): `thompsonRatio`, `thompsonMetric`,
  `thompsonMetric_eq_max_eigMax_neg_eigMin_log`, `thompsonMetric_eq_l2_opNorm_log`,
  `not_thompsonMetric_eq_eigMax_log_fin_two`.

## Formalization Notes

In Eq. (5) (Section 3.1, `arXiv:2308.06478v1`), the first expression writes
$\lambda_{\max}(\log(\mathcal{X}^{-1/2} \star_N \mathcal{Y} \star_N \mathcal{X}^{-1/2}))$ while
the second writes $\log \max\{\alpha(\mathcal{X}/\mathcal{Y}), \alpha(\mathcal{Y}/\mathcal{X})\}$.
When $\mathcal{Y} \prec \mathcal{X}$, the first is negative whereas the Thompson distance is
positive (`not_thompsonMetric_eq_eigMax_log_fin_two`); the matching spectral expression is
$\max\{\lambda_{\max}(L), -\lambda_{\min}(L)\} = \|L\|_2$
(`thompsonMetric_eq_max_eigMax_neg_eigMin_log`, `thompsonMetric_eq_l2_opNorm_log`).
-/

public section

noncomputable section

open Finset Filter Matrix Set TauCeti Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2308_06478

/-! ### Square-Root Sandwiches and Functional Calculus Helpers -/

section Helpers
private lemma real_smul_le_smul {n : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℂ}
    (h : A ≤ B) : c • A ≤ c • B :=
  Matrix.le_iff.mpr (smul_sub c B A ▸ (Matrix.le_iff.mp h).smul hc)
private lemma conj_le_conj_hermitian {m : Type*} [Fintype m] {C A B : Matrix m m ℂ}
    (hC : C.IsHermitian) (hAB : A ≤ B) : C * A * C ≤ C * B * C :=
  Matrix.le_iff.mpr ((show C * B * C - C * A * C = C * (B - A) * Cᴴ by
    rw [hC.eq, Matrix.mul_sub, Matrix.sub_mul]) ▸
    (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same C)
private lemma posDef_conj_hermitian {m : Type*} [Fintype m] {C A : Matrix m m ℂ}
    (hC : C.PosDef) (hA : A.PosDef) : (C * A * C).PosDef := by
  classical
  exact (show C * A * C = Cᴴ * A * C by rw [hC.isHermitian.eq]) ▸
    hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC.isUnit)
variable {m : Type*} [Fintype m] [DecidableEq m]
private lemma posDef_sqrt_inv_conj {X A : Matrix m m ℂ} (hX : X.PosDef) (hA : A.PosDef) :
    (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹).PosDef :=
  posDef_conj_hermitian (by rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)) hA
private lemma sqrt_mul_sqrt_inv {X : Matrix m m ℂ} (hX : X.PosDef) :
    CFC.sqrt X * CFC.sqrt X⁻¹ = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, ← hX.rpow_neg, ← CFC.rpow_add hX.isUnit,
    add_neg_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]
private lemma sqrt_inv_mul_sqrt {X : Matrix m m ℂ} (hX : X.PosDef) :
    CFC.sqrt X⁻¹ * CFC.sqrt X = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, ← hX.rpow_neg, ← CFC.rpow_add hX.isUnit,
    neg_add_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]
private lemma sqrt_inv_conj_self {X : Matrix m m ℂ} (hX : X.PosDef) :
    CFC.sqrt X⁻¹ * X * CFC.sqrt X⁻¹ = 1 := by
  conv_lhs => enter [1, 2]; rw [← CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg]
  calc CFC.sqrt X⁻¹ * (CFC.sqrt X * CFC.sqrt X) * CFC.sqrt X⁻¹
      = (CFC.sqrt X⁻¹ * CFC.sqrt X) * (CFC.sqrt X * CFC.sqrt X⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [sqrt_inv_mul_sqrt hX, sqrt_mul_sqrt_inv hX, Matrix.mul_one]
private lemma sqrt_conj_sqrt_inv_conj {X : Matrix m m ℂ} (hX : X.PosDef) (A : Matrix m m ℂ) :
    CFC.sqrt X * (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹) * CFC.sqrt X = A := by
  calc _ = (CFC.sqrt X * CFC.sqrt X⁻¹) * A * (CFC.sqrt X⁻¹ * CFC.sqrt X) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [sqrt_mul_sqrt_inv hX, sqrt_inv_mul_sqrt hX, Matrix.one_mul, Matrix.mul_one]

private lemma le_iff_sqrt_inv_conj_le {Y : Matrix m m ℂ} (hY : Y.PosDef) (A B : Matrix m m ℂ) :
    A ≤ B ↔ CFC.sqrt Y⁻¹ * A * CFC.sqrt Y⁻¹ ≤ CFC.sqrt Y⁻¹ * B * CFC.sqrt Y⁻¹ := by
  have h1 := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y⁻¹)).isHermitian
  have h2 := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  refine ⟨conj_le_conj_hermitian h1, fun h ↦ ?_⟩
  have h3 := conj_le_conj_hermitian h2 h
  rwa [sqrt_conj_sqrt_inv_conj hY A, sqrt_conj_sqrt_inv_conj hY B] at h3

private lemma posDef_sub_iff_sqrt_inv_conj {Y : Matrix m m ℂ} (hY : Y.PosDef) (A B : Matrix m m ℂ) :
    (B - A).PosDef ↔
      (CFC.sqrt Y⁻¹ * B * CFC.sqrt Y⁻¹ - CFC.sqrt Y⁻¹ * A * CFC.sqrt Y⁻¹).PosDef := by
  rw [show CFC.sqrt Y⁻¹ * B * CFC.sqrt Y⁻¹ - CFC.sqrt Y⁻¹ * A * CFC.sqrt Y⁻¹ =
    CFC.sqrt Y⁻¹ * (B - A) * CFC.sqrt Y⁻¹ by rw [Matrix.mul_sub, Matrix.sub_mul]]
  refine ⟨posDef_sqrt_inv_conj hY, fun h ↦ ?_⟩
  have h3 := posDef_conj_hermitian (C := CFC.sqrt Y)
    (by rw [CFC.sqrt_eq_rpow]; exact hY.rpow_posDef (1 / 2)) h
  rwa [sqrt_conj_sqrt_inv_conj hY (B - A)] at h3

private lemma cfc_smul_one (f : ℝ → ℝ) (c : ℝ) :
    cfc f (c • (1 : Matrix m m ℂ)) = f c • (1 : Matrix m m ℂ) := by
  simpa [Algebra.algebraMap_eq_smul_one] using cfc_algebraMap (A := Matrix m m ℂ) c f

private lemma isHermitian_cfc (A : Matrix m m ℂ) (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

private lemma eig_cfc_of_monotoneOn [Nonempty m] {S : Matrix m m ℂ} (hS : S.PosDef)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioi 0)) :
    eigMax (cfc f S) = f (eigMax S) ∧ eigMin (cfc f S) = f (eigMin S) := by
  have hL := isHermitian_cfc S f
  have hmax_m : eigMax S ∈ spectrum ℝ S :=
    hS.isHermitian.spectrum_real_eq_range_eigenvalues ▸ exists_eigenvalues_eq_eigMax hS.isHermitian
  have hmin_m : eigMin S ∈ spectrum ℝ S :=
    hS.isHermitian.spectrum_real_eq_range_eigenvalues ▸ exists_eigenvalues_eq_eigMin hS.isHermitian
  have hconst (r : ℝ) : cfc (fun _ : ℝ ↦ r) S = r • 1 := by
    rw [cfc_const r S hS.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  refine ⟨le_antisymm ((eigMax_le_iff hL _).mpr ?_) ?_,
    le_antisymm ?_ ((le_eigMin_iff hL _).mpr ?_)⟩
  · rw [← hconst]; refine (cfc_le_iff f _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _) hS.isHermitian.isSelfAdjoint).mpr fun x hx ↦
      hf (hS.isStrictlyPositive.spectrum_pos hx) (eigMax_pos hS) <|
        (le_algebraMap_iff_spectrum_le (R := ℝ) (ha := hS.isHermitian.isSelfAdjoint)).mp
          (by simpa [Algebra.algebraMap_eq_smul_one] using le_eigMax_smul_one hS.isHermitian) x hx
  · exact (cfc_le_iff f _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _) hS.isHermitian.isSelfAdjoint).mp
      ((hconst _).symm ▸ le_eigMax_smul_one hL) (eigMax S) hmax_m
  · exact (cfc_le_iff _ f S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _) hS.isHermitian.isSelfAdjoint).mp
      ((hconst _).symm ▸ eigMin_smul_one_le hL) (eigMin S) hmin_m
  · rw [← hconst]; refine (cfc_le_iff _ f S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _) hS.isHermitian.isSelfAdjoint).mpr fun x hx ↦
      hf (eigMin_pos hS) (hS.isStrictlyPositive.spectrum_pos hx) <|
        (algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hS.isHermitian.isSelfAdjoint)).mp
          (by simpa [Algebra.algebraMap_eq_smul_one] using eigMin_smul_one_le hS.isHermitian) x hx

end Helpers

/-! ### Thompson Ratio and Thompson Metric -/

section ThompsonMetric

variable {n : Type*}

/-- One-sided Loewner dominance ratio $\alpha(X / Y) = \inf\{\alpha > 0 \mid X \le \alpha Y\}$. -/
@[nolint defsWithUnderscore]
def thompsonRatio (X Y : Matrix n n ℂ) : ℝ := sInf {α : ℝ | 0 < α ∧ X ≤ α • Y}

lemma thompsonRatio_def (X Y : Matrix n n ℂ) :
    thompsonRatio X Y = sInf {α : ℝ | 0 < α ∧ X ≤ α • Y} := by rfl

/-- Positive scalar invariance `thompsonRatio (c • X) (c • Y) = thompsonRatio X Y` (`0 < c`). -/
theorem thompsonRatio_smul {c : ℝ} (hc : 0 < c) (X Y : Matrix n n ℂ) :
    thompsonRatio (c • X) (c • Y) = thompsonRatio X Y := by
  rw [thompsonRatio_def, thompsonRatio_def]; congr 1; ext α
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [smul_comm c α] using real_smul_le_smul hc.le h⟩
  have h1 := real_smul_le_smul (inv_nonneg.mpr hc.le) h
  rwa [inv_smul_smul₀ hc.ne', smul_comm α c, inv_smul_smul₀ hc.ne'] at h1

/-- The Thompson metric $d_T(X, Y) = \log \max\{\alpha(X / Y), \alpha(Y / X)\}$ on `Matrix n n ℂ`.
-/
@[nolint defsWithUnderscore]
def thompsonMetric (X Y : Matrix n n ℂ) : ℝ :=
  Real.log (max (thompsonRatio X Y) (thompsonRatio Y X))

lemma thompsonMetric_def (X Y : Matrix n n ℂ) :
    thompsonMetric X Y = Real.log (max (thompsonRatio X Y) (thompsonRatio Y X)) := by rfl

/-- Symmetry `thompsonMetric X Y = thompsonMetric Y X`. -/
theorem thompsonMetric_comm (X Y : Matrix n n ℂ) : thompsonMetric X Y = thompsonMetric Y X := by
  rw [thompsonMetric_def, thompsonMetric_def, max_comm]

/-- Positive scalar invariance `thompsonMetric (c • X) (c • Y) = thompsonMetric X Y` (`0 < c`). -/
theorem thompsonMetric_smul {c : ℝ} (hc : 0 < c) (X Y : Matrix n n ℂ) :
    thompsonMetric (c • X) (c • Y) = thompsonMetric X Y := by
  rw [thompsonMetric_def, thompsonRatio_smul hc, thompsonRatio_smul hc, ← thompsonMetric_def]

section Fintype
variable [Fintype n] [DecidableEq n]

/-- On `[Nonempty n]`, `thompsonRatio X Y = eigMax (CFC.sqrt Y⁻¹ * X * CFC.sqrt Y⁻¹)` for `PosDef`
matrices. -/
theorem thompsonRatio_eq_eigMax [Nonempty n] {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    thompsonRatio X Y = eigMax (CFC.sqrt Y⁻¹ * X * CFC.sqrt Y⁻¹) := by
  set S : Matrix n n ℂ := CFC.sqrt Y⁻¹ * X * CFC.sqrt Y⁻¹
  have hS : S.PosDef := posDef_sqrt_inv_conj hY hX
  have hset : {α : ℝ | 0 < α ∧ X ≤ α • Y} = Set.Ici (eigMax S) := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [le_iff_sqrt_inv_conj_le hY X (α • Y), Matrix.mul_smul, Matrix.smul_mul,
      sqrt_inv_conj_self hY, ← eigMax_le_iff hS.isHermitian α]
    exact ⟨And.right, fun h ↦ ⟨(eigMax_pos hS).trans_le h, h⟩⟩
  rw [thompsonRatio_def, hset, csInf_Ici]

/-- Invertible congruence invariance of `thompsonRatio`. -/
theorem thompsonRatio_conj_isUnit {Z : Matrix n n ℂ} (hZ : IsUnit Z) (X Y : Matrix n n ℂ) :
    thompsonRatio (Zᴴ * X * Z) (Zᴴ * Y * Z) = thompsonRatio X Y := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hZinv : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z hZdet
  have hZinvH : (Z⁻¹)ᴴ * Zᴴ = 1 := by rw [← conjTranspose_mul, hZinv, conjTranspose_one]
  rw [thompsonRatio_def, thompsonRatio_def]; congr 1; ext α
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun h ↦ Matrix.le_iff.mpr ?_, fun h ↦ Matrix.le_iff.mpr ?_⟩
  · have hconj := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same Z⁻¹
    have hsimp : (Z⁻¹)ᴴ * (α • (Zᴴ * Y * Z) - Zᴴ * X * Z) * Z⁻¹ = α • Y - X := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hZinvH, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hZinv, Matrix.mul_one]
    exact hsimp ▸ hconj
  · exact (show α • (Zᴴ * Y * Z) - Zᴴ * X * Z = Zᴴ * (α • Y - X) * Z by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]) ▸
      (Matrix.le_iff.mp h).conjTranspose_mul_mul_same Z

/-- Invertible congruence invariance of `thompsonMetric` for `IsUnit Z`. -/
theorem thompsonMetric_conj_isUnit {Z : Matrix n n ℂ} (hZ : IsUnit Z) (X Y : Matrix n n ℂ) :
    thompsonMetric (Zᴴ * X * Z) (Zᴴ * Y * Z) = thompsonMetric X Y := by
  rw [thompsonMetric_def, thompsonRatio_conj_isUnit hZ, thompsonRatio_conj_isUnit hZ,
    ← thompsonMetric_def]
end Fintype

section Finite
variable [Finite n] [Nonempty n]

/-- On `[Finite n] [Nonempty n]`, `0 < thompsonRatio X Y` for positive definite `X` and `Y`. -/
theorem thompsonRatio_pos {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    0 < thompsonRatio X Y := by
  cases nonempty_fintype n; classical
  exact thompsonRatio_eq_eigMax hX hY ▸ eigMax_pos (posDef_sqrt_inv_conj hY hX)

/-- On `[Finite n] [Nonempty n]`, `X ≤ thompsonRatio X Y • Y` for positive definite `X` and `Y`. -/
theorem le_thompsonRatio_smul {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    X ≤ thompsonRatio X Y • Y := by
  cases nonempty_fintype n; classical
  rw [thompsonRatio_eq_eigMax hX hY, le_iff_sqrt_inv_conj_le hY, Matrix.mul_smul,
    Matrix.smul_mul, sqrt_inv_conj_self hY]
  exact le_eigMax_smul_one (posDef_sqrt_inv_conj hY hX).isHermitian

/-- On `[Finite n] [Nonempty n]`, `X ≤ α • Y ↔ thompsonRatio X Y ≤ α` for `PosDef` `X, Y`. -/
theorem le_smul_iff_thompsonRatio_le {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {α : ℝ} : X ≤ α • Y ↔ thompsonRatio X Y ≤ α := by
  cases nonempty_fintype n; classical
  rw [thompsonRatio_eq_eigMax hX hY, le_iff_sqrt_inv_conj_le hY, Matrix.mul_smul,
    Matrix.smul_mul, sqrt_inv_conj_self hY,
    ← eigMax_le_iff (posDef_sqrt_inv_conj hY hX).isHermitian α]

@[simp, grind =] theorem thompsonRatio_self {X : Matrix n n ℂ} (hX : X.PosDef) :
    thompsonRatio X X = 1 := by
  cases nonempty_fintype n; classical
  rw [thompsonRatio_eq_eigMax hX hX, sqrt_inv_conj_self hX, eigMax_one]

@[simp, grind =] theorem thompsonMetric_self {X : Matrix n n ℂ} (hX : X.PosDef) :
    thompsonMetric X X = 0 := by
  rw [thompsonMetric_def, thompsonRatio_self hX, max_self, Real.log_one]

/-- Exponential Loewner-order characterization of `thompsonMetric X Y ≤ κ`. -/
theorem thompsonMetric_le_iff {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) {κ : ℝ} :
    thompsonMetric X Y ≤ κ ↔ Real.exp (-κ) • X ≤ Y ∧ Y ≤ Real.exp κ • X := by
  have hm_pos : 0 < max (thompsonRatio X Y) (thompsonRatio Y X) :=
    lt_max_of_lt_left (thompsonRatio_pos hX hY)
  rw [thompsonMetric_def, Real.log_le_iff_le_exp hm_pos, max_le_iff,
    ← le_smul_iff_thompsonRatio_le hX hY, ← le_smul_iff_thompsonRatio_le hY hX]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := real_smul_le_smul (Real.exp_pos (-κ)).le h
    rwa [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at h1
  · have h1 := real_smul_le_smul (Real.exp_pos κ).le h
    rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h1

/-- Nonnegativity of `thompsonMetric X Y` for positive definite `X` and `Y`. -/
theorem thompsonMetric_nonneg {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    0 ≤ thompsonMetric X Y := by
  cases nonempty_fintype n; classical
  set κ := thompsonMetric X Y
  obtain ⟨h1, h2⟩ := (thompsonMetric_le_iff hX hY).mp (le_refl κ)
  have heig := eigMax_mono (hX.smul (Real.exp_pos (-κ))).isHermitian (h1.trans h2)
  rw [eigMax_smul_of_nonneg hX.isHermitian (Real.exp_pos (-κ)).le,
    eigMax_smul_of_nonneg hX.isHermitian (Real.exp_pos κ).le] at heig
  linarith [Real.exp_le_exp.mp (le_of_mul_le_mul_right heig (eigMax_pos hX))]

private lemma thompsonRatio_lt_iff_posDef_sub {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {α : ℝ} : thompsonRatio X Y < α ↔ (α • Y - X).PosDef := by
  cases nonempty_fintype n; classical
  set S : Matrix n n ℂ := CFC.sqrt Y⁻¹ * X * CFC.sqrt Y⁻¹
  have hS : S.PosDef := posDef_sqrt_inv_conj hY hX
  rw [thompsonRatio_eq_eigMax hX hY, posDef_sub_iff_sqrt_inv_conj hY X (α • Y),
    Matrix.mul_smul, Matrix.smul_mul, sqrt_inv_conj_self hY]
  refine ⟨fun hlt ↦ ?_, fun hpd ↦ ?_⟩
  · rw [show α • (1 : Matrix n n ℂ) - S =
      (α - eigMax S) • (1 : Matrix n n ℂ) + (eigMax S • (1 : Matrix n n ℂ) - S) by
        rw [sub_smul]; abel]
    exact (PosDef.one.smul (sub_pos.mpr hlt)).add_posSemidef
      (Matrix.le_iff.mp (le_eigMax_smul_one hS.isHermitian))
  · have hmin_pos : 0 < eigMin (α • (1 : Matrix n n ℂ) - S) := eigMin_pos hpd
    have hle := eigMin_smul_one_le hpd.isHermitian
    have hSle : S ≤ (α - eigMin (α • (1 : Matrix n n ℂ) - S)) • (1 : Matrix n n ℂ) := by
      rw [Matrix.le_iff] at hle ⊢; convert hle using 1; rw [sub_smul]; abel
    exact ((eigMax_le_iff hS.isHermitian _).mpr hSle).trans_lt (by linarith)

/-- Strict exponential Loewner-order characterization of `thompsonMetric X Y < κ`. -/
theorem thompsonMetric_lt_iff {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) {κ : ℝ} :
    thompsonMetric X Y < κ ↔
      (Y - Real.exp (-κ) • X).PosDef ∧ (Real.exp κ • X - Y).PosDef := by
  have hm_pos : 0 < max (thompsonRatio X Y) (thompsonRatio Y X) :=
    lt_max_of_lt_left (thompsonRatio_pos hX hY)
  rw [thompsonMetric_def, Real.log_lt_iff_lt_exp hm_pos, max_lt_iff,
    thompsonRatio_lt_iff_posDef_sub hX hY, thompsonRatio_lt_iff_posDef_sub hY hX]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h.smul (Real.exp_pos (-κ)) using 1
    rw [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · convert h.smul (Real.exp_pos κ) using 1
    rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- Point separation `thompsonMetric X Y = 0 ↔ X = Y` on positive definite matrices. -/
theorem thompsonMetric_eq_zero_iff {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    thompsonMetric X Y = 0 ↔ X = Y := by
  cases nonempty_fintype n
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ thompsonMetric_self hX⟩
  obtain ⟨h1, h2⟩ := (thompsonMetric_le_iff hX hY).mp h.le
  simp only [neg_zero, Real.exp_zero, one_smul] at h1 h2; exact le_antisymm h1 h2

/-- Strict positivity `0 < thompsonMetric X Y ↔ X ≠ Y` on positive definite matrices. -/
theorem thompsonMetric_pos_iff {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    0 < thompsonMetric X Y ↔ X ≠ Y := by
  rw [lt_iff_le_and_ne, and_iff_right (thompsonMetric_nonneg hX hY), ne_comm, ne_eq, ne_eq,
    not_iff_not, thompsonMetric_eq_zero_iff hX hY]

/-- Triangle inequality for `thompsonMetric` on positive definite matrices. -/
theorem thompsonMetric_triangle {X Y Z : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) (hZ : Z.PosDef) :
    thompsonMetric X Z ≤ thompsonMetric X Y + thompsonMetric Y Z := by
  set κ₁ := thompsonMetric X Y; set κ₂ := thompsonMetric Y Z
  obtain ⟨hXY1, hXY2⟩ := (thompsonMetric_le_iff hX hY).mp (le_refl κ₁)
  obtain ⟨hYZ1, hYZ2⟩ := (thompsonMetric_le_iff hY hZ).mp (le_refl κ₂)
  rw [thompsonMetric_le_iff hX hZ]
  exact ⟨(show Real.exp (-(κ₁ + κ₂)) • X = Real.exp (-κ₂) • (Real.exp (-κ₁) • X) by
      rw [smul_smul, ← Real.exp_add]; congr 2; ring).trans_le
      ((real_smul_le_smul (Real.exp_pos (-κ₂)).le hXY1).trans hYZ1),
    hYZ2.trans ((real_smul_le_smul (Real.exp_pos κ₂).le hXY2).trans_eq
      (by rw [smul_smul, ← Real.exp_add, add_comm]))⟩
end Finite

section SpectralThompsonMetric
variable [Fintype n] [DecidableEq n] [Nonempty n]

/-- Inversion isometry `thompsonMetric X⁻¹ Y⁻¹ = thompsonMetric X Y` on `PosDef` matrices. -/
theorem thompsonMetric_inv {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    thompsonMetric X⁻¹ Y⁻¹ = thompsonMetric X Y := by
  have haux : ∀ {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef),
      thompsonMetric A⁻¹ B⁻¹ ≤ thompsonMetric A B := fun {A B} hA hB ↦ by
    set κ := thompsonMetric A B
    obtain ⟨h1, h2⟩ := (thompsonMetric_le_iff hA hB).mp (le_refl κ)
    rw [thompsonMetric_le_iff hA.inv hB.inv]
    have hinv_smul : ∀ r : ℝ, (Real.exp r • A)⁻¹ = Real.exp (-r) • A⁻¹ := fun r ↦
      Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
          smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul])
    exact ⟨hinv_smul κ ▸ hB.inv_le_inv h2,
      by simpa [hinv_smul (-κ)] using (hA.smul (Real.exp_pos (-κ))).inv_le_inv h1⟩
  refine le_antisymm (haux hX hY) ?_
  have hrev := haux hX.inv hY.inv
  rwa [Matrix.nonsing_inv_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit),
    Matrix.nonsing_inv_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit)] at hrev

/-- Spectral formula `thompsonMetric X Y = max (eigMax L) (-eigMin L)` for
`L = cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)`. -/
theorem thompsonMetric_eq_max_eigMax_neg_eigMin_log {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    thompsonMetric X Y =
      max (eigMax (cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)))
        (-eigMin (cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹))) := by
  set S : Matrix n n ℂ := CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹
  have hS : S.PosDef := posDef_sqrt_inv_conj hX hY
  have hlog_mono : MonotoneOn Real.log (Ioi 0) := fun _ ha _ _ hab ↦ Real.log_le_log ha hab
  have hXY : thompsonRatio X Y = (eigMin S)⁻¹ := by
    refine le_antisymm ?_ ?_
    · rw [← le_smul_iff_thompsonRatio_le hX hY, le_iff_sqrt_inv_conj_le hX, Matrix.mul_smul,
        Matrix.smul_mul, sqrt_inv_conj_self hX]
      simpa [inv_smul_smul₀ (eigMin_pos hS).ne'] using
        real_smul_le_smul (inv_nonneg.mpr (eigMin_pos hS).le) (eigMin_smul_one_le hS.isHermitian)
    · have hle := le_thompsonRatio_smul hX hY; have hr_pos := thompsonRatio_pos hX hY
      rw [le_iff_sqrt_inv_conj_le hX, Matrix.mul_smul, Matrix.smul_mul,
        sqrt_inv_conj_self hX] at hle
      have hm := real_smul_le_smul (inv_nonneg.mpr hr_pos.le) hle
      rw [inv_smul_smul₀ hr_pos.ne'] at hm
      exact (inv_le_comm₀ hr_pos (eigMin_pos hS)).mp ((le_eigMin_iff hS.isHermitian _).mpr hm)
  obtain ⟨hmax_L, hmin_L⟩ := eig_cfc_of_monotoneOn hS hlog_mono
  rw [thompsonMetric_def, hXY, thompsonRatio_eq_eigMax hY hX,
    hlog_mono.map_max (inv_pos.mpr (eigMin_pos hS)) (eigMax_pos hS), Real.log_inv, max_comm,
    hmax_L, hmin_L]

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm formula `thompsonMetric X Y = ‖cfc Real.log (CFC.sqrt X⁻¹ * Y *
CFC.sqrt X⁻¹)‖` on `[Nonempty n]` and positive definite `X, Y`. -/
theorem thompsonMetric_eq_l2_opNorm_log {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    thompsonMetric X Y = ‖cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)‖ := by
  set S : Matrix n n ℂ := CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹
  set L : Matrix n n ℂ := cfc Real.log S
  have hL : L.IsHermitian := isHermitian_cfc S Real.log
  rw [thompsonMetric_eq_max_eigMax_neg_eigMin_log hX hY, hL.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₁, hi₁⟩ := exists_eigenvalues_eq_eigMax hL
    obtain ⟨i₂, hi₂⟩ := exists_eigenvalues_eq_eigMin hL
    exact max_le (hi₁.symm.trans_le ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hL.eigenvalues i₁)))
      ((by rw [hi₂] : -eigMin L = -hL.eigenvalues i₂).trans_le ((neg_le_abs _).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hL.eigenvalues i₂)))
  · refine (pi_norm_le_iff_of_nonneg (thompsonMetric_eq_max_eigMax_neg_eigMin_log hX hY ▸
      thompsonMetric_nonneg hX hY)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [eigMin_le_eigenvalues hL i, le_max_right (eigMax L) (-eigMin L)],
      (le_eigMax_eigenvalues hL i).trans (le_max_left _ _)⟩

end SpectralThompsonMetric

/-- **Sharp `2 × 2` counterexample to the unsymmetrized `eigMax` log formula**: for positive
definite `X = Real.exp 1 • 1` and `Y = 1` in `Matrix (Fin 2) (Fin 2) ℂ`,
`eigMax (cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)) = -1` while `thompsonMetric X Y = 1`. -/
theorem not_thompsonMetric_eq_eigMax_log_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℂ := Real.exp 1 • 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 1
    X.PosDef ∧ Y.PosDef ∧
      eigMax (cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)) = -1 ∧
      thompsonMetric X Y = 1 ∧
      thompsonMetric X Y ≠ eigMax (cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)) := by
  intro X Y
  have hX : X.PosDef := PosDef.one.smul (Real.exp_pos 1)
  have hY : Y.PosDef := PosDef.one
  have hXinv : X⁻¹ = Real.exp (-1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.inv_eq_right_inv <| by
    dsimp [X]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
  have hsand : CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹ =
      Real.exp (-1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [Y]; rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg, hXinv]
  have hneg1 : ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp
  have hlog_max : eigMax (cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)) = -1 := by
    rw [hsand, cfc_smul_one Real.log (Real.exp (-1)), Real.log_exp, hneg1, eigMax_neg, eigMin_one]
  have hlog_min : eigMin (cfc Real.log (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)) = -1 := by
    rw [hsand, cfc_smul_one Real.log (Real.exp (-1)), Real.log_exp, hneg1, eigMin_neg, eigMax_one]
  have hd : thompsonMetric X Y = 1 := by
    rw [thompsonMetric_eq_max_eigMax_neg_eigMin_log hX hY, hlog_max, hlog_min]; norm_num
  exact ⟨hX, hY, hlog_max, hd, by rw [hd, hlog_max]; norm_num⟩

end ThompsonMetric

end Papers.arxiv_2308_06478
