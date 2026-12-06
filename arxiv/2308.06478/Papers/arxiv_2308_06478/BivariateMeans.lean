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

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import Papers.arxiv_2308_06478.ThompsonMetric

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Kubo–Ando Representing Functions and Bivariate Operator Means

Kubo–Ando representing functions, Hansen–Pedersen contraction and operator concavity, strict
monotonicity for non-constant representing functions, and bivariate Kubo–Ando operator means from
Section 3.1 of Shih-Yu Chang, *Tail bounds for Multivariate Random Tensor Means*
(`arXiv:2308.06478v1`).

## Main declarations

- `IsKuboAndoRepFun`, `IsKuboAndoRepFun.conj_cfc_le_cfc_conj`,
  `IsKuboAndoRepFun.concaveOn_cfc`, `IsKuboAndoRepFun.concaveOn`,
  `transposeRepFun`, `adjointRepFun`, `rpowRepFun`, `rpowInvRepFun`,
  `IsPowerMonotoneIncreasing`, `IsNonConstantRepFun`,
  `IsKuboAndoRepFun.strictMonoOn`, `kuboAndoMean`.
- `kuboAndoMean_posDef`, `one_kuboAndoMean_smul_one`, `IsKuboAndoRepFun.kuboAndoMean_one_one`,
  `kuboAndoMean_self`, `kuboAndoMean_eq_transpose`, `kuboAndoMean_mono`,
  `posDef_kuboAndoMean_sub_right`, `conj_kuboAndoMean_of_isUnit`, `kuboAndoMean_smul`,
  `kuboAndoMeanPSD`, `tendsto_kuboAndoMean_add_smul_one`, `kuboAndoMeanPSD_eq_kuboAndoMean`,
  `kuboAndoMeanPSD_posSemidef`, `kuboAndoMeanPSD_mono`, `kuboAndoMeanPSD_self`,
  `mul_kuboAndoMeanPSD_mul_le`, `mul_kuboAndoMean_mul_le`, `mul_kuboAndoMean_mul_eq_of_posDef`,
  `exists_strict_mul_kuboAndoMean_mul_lt_fin_two`, `kuboAndoMean_inv`, `continuousOn_kuboAndoMean`,
  `measurable_kuboAndoMean_ite`, `kuboAndoMean_rpow_eq_weightedGeometricMean`.

## Source correspondence

- Bivariate Kubo–Ando axioms (i)–(iv) (Section 3.1, Eq. 6) and Eq. (8):
  `IsKuboAndoRepFun`, `kuboAndoMean`, `kuboAndoMeanPSD`, `kuboAndoMean_mono`,
  `kuboAndoMeanPSD_mono`, `conj_kuboAndoMean_of_isUnit`, `mul_kuboAndoMeanPSD_mul_le`,
  `mul_kuboAndoMean_mul_le`, `mul_kuboAndoMean_mul_eq_of_posDef`, `continuousOn_kuboAndoMean`,
  `IsKuboAndoRepFun.kuboAndoMean_one_one`.
- Eq. (29): `kuboAndoMean_rpow_eq_weightedGeometricMean`.

## Formalization Notes

In Eq. (8) (Section 3.1, `arXiv:2308.06478v1`), the outer/inner exponents
$\pm 1/2$ are transposed relative to $\mathcal{X}^{1/2} g(\mathcal{X}^{-1/2} \mathcal{Y}
\mathcal{X}^{-1/2}) \mathcal{X}^{1/2}$.
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory Set TauCeti Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2308_06478

/-! ### Square-Root Sandwiches and Functional Calculus Helpers -/

section Helpers
private lemma conjTranspose_real_smul {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    (r • M)ᴴ = r • Mᴴ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r M, conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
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
private lemma inv_sqrt_inv_conj {X Y : Matrix m m ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)⁻¹ = CFC.sqrt X * Y⁻¹ * CFC.sqrt X :=
  Matrix.inv_eq_right_inv <| by
    have hYinv := Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit)
    calc _ = CFC.sqrt X⁻¹ * (Y * ((CFC.sqrt X⁻¹ * CFC.sqrt X) * Y⁻¹)) * CFC.sqrt X := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [sqrt_inv_mul_sqrt hX, Matrix.one_mul, hYinv, Matrix.mul_one,
            sqrt_inv_mul_sqrt hX]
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
private lemma posDef_cfc_of_pos {A : Matrix m m ℂ} (hA : A.PosDef) {f : ℝ → ℝ}
    (hf : ∀ x > 0, 0 < f x) : (cfc f A).PosDef :=
  isStrictlyPositive_iff_posDef.mp <|
    (cfc_isStrictlyPositive_iff f A (hf := A.finite_real_spectrum.continuousOn f)
      (ha := hA.isHermitian.isSelfAdjoint)).mpr
      fun x hx ↦ hf x (hA.isStrictlyPositive.spectrum_pos hx)
end Helpers

/-! ### Kubo–Ando Representing Functions, Hansen–Pedersen Contraction, and Bivariate Means -/

section KuboAndoRepFun

/-- A Kubo–Ando operator-mean representing function on $(0, \infty)$: nonnegative, continuous on
$(0, \infty)$, normalized by $g(1) = 1$, and operator monotone on positive definite complex
matrices of every finite dimension. -/
@[nolint defsWithUnderscore] def IsKuboAndoRepFun (g : ℝ → ℝ) : Prop :=
  (∀ x > 0, 0 ≤ g x) ∧ ContinuousOn g (Ioi 0) ∧ g 1 = 1 ∧
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef → A ≤ B → cfc g A ≤ cfc g B

lemma isKuboAndoRepFun_def (g : ℝ → ℝ) :
    IsKuboAndoRepFun g = ((∀ x > 0, 0 ≤ g x) ∧ ContinuousOn g (Ioi 0) ∧ g 1 = 1 ∧
      ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ),
        A.PosDef → B.PosDef → A ≤ B → cfc g A ≤ cfc g B) := by rfl

@[grind =] theorem isKuboAndoRepFun_iff {g : ℝ → ℝ} :
    IsKuboAndoRepFun g ↔ (∀ x > 0, 0 ≤ g x) ∧ ContinuousOn g (Ioi 0) ∧ g 1 = 1 ∧
      ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ),
        A.PosDef → B.PosDef → A ≤ B → cfc g A ≤ cfc g B := Iff.rfl

private lemma real_le_of_smul_one_le {a b : ℝ}
    (h : a • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ b • 1) : a ≤ b := by
  have h0 := (Matrix.le_iff.mp h).re_dotProduct_nonneg (fun _ ↦ 1)
  simpa [dotProduct, mulVec, Complex.real_smul] using h0

/-- Operator monotonicity of `IsKuboAndoRepFun g` on `Matrix m m ℂ` for any finite `m`. -/
theorem IsKuboAndoRepFun.cfc_mono {m : Type*} [Fintype m] [DecidableEq m] {g : ℝ → ℝ}
    (hg : IsKuboAndoRepFun g) {A B : Matrix m m ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : cfc g A ≤ cfc g B := by
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let V : Matrix m (Fin (Fintype.card m)) ℂ := (1 : Matrix m m ℂ).submatrix id e.symm
  have hVH : Vᴴ = (1 : Matrix m m ℂ).submatrix e.symm id := by
    ext j i; simp [V, Matrix.one_apply, eq_comm]
  have hVV' : V * Vᴴ = 1 := by
    rw [hVH]; ext i₁ i₂
    simp only [V, Matrix.submatrix_mul_equiv (1 : Matrix m m ℂ) (1 : Matrix m m ℂ) id e.symm id,
      Matrix.mul_one, Matrix.submatrix_id_id]
  have hV'V : Vᴴ * V = 1 := by
    rw [hVH]; ext j₁ j₂
    simp only [V, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have hsum := Fintype.sum_equiv e
      (fun i ↦ (if e.symm j₁ = i then (1 : ℂ) else 0) * if i = e.symm j₂ then 1 else 0)
      (fun j ↦ (if e.symm j₁ = e.symm j then (1 : ℂ) else 0) *
        if e.symm j = e.symm j₂ then 1 else 0)
      (fun i ↦ by simp [e.symm_apply_apply])
    rw [hsum]; simp [e.symm.injective.eq_iff]
  have hV_inj : Function.Injective V.mulVec := fun x y hxy ↦ by
    calc x = Vᴴ *ᵥ (V *ᵥ x) := by rw [Matrix.mulVec_mulVec, hV'V, Matrix.one_mulVec]
      _ = y := by rw [hxy, Matrix.mulVec_mulVec, hV'V, Matrix.one_mulVec]
  have hA' : (Vᴴ * A * V).PosDef := hA.conjTranspose_mul_mul_same hV_inj
  have hB' : (Vᴴ * B * V).PosDef := hB.conjTranspose_mul_mul_same hV_inj
  have hAB' : Vᴴ * A * V ≤ Vᴴ * B * V := Matrix.le_iff.mpr ((show Vᴴ * B * V - Vᴴ * A * V =
    Vᴴ * (B - A) * V by rw [Matrix.mul_sub, Matrix.sub_mul]) ▸
    (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same V)
  have hcfc_eq : ∀ {M : Matrix m m ℂ} (hM : M.IsHermitian) (hM' : (Vᴴ * M * V).IsHermitian),
      cfc g M = V * cfc g (Vᴴ * M * V) * Vᴴ := fun {M} hM hM' ↦ by
    have hinter : M * V = V * (Vᴴ * M * V) := by
      calc M * V = (1 * M) * V := by rw [Matrix.one_mul]
        _ = (V * Vᴴ * M) * V := by rw [hVV']
        _ = V * (Vᴴ * M * V) := by simp only [Matrix.mul_assoc]
    have hc := hM.cfc_mul_eq_mul_cfc hM' hinter g
    calc cfc g M = (cfc g M * V) * Vᴴ := by rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
      _ = V * cfc g (Vᴴ * M * V) * Vᴴ := by rw [hc]
  rw [hcfc_eq hA.isHermitian hA'.isHermitian, hcfc_eq hB.isHermitian hB'.isHermitian, Matrix.le_iff]
  exact (show V * cfc g (Vᴴ * B * V) * Vᴴ - V * cfc g (Vᴴ * A * V) * Vᴴ =
    V * (cfc g (Vᴴ * B * V) - cfc g (Vᴴ * A * V)) * Vᴴ by rw [Matrix.mul_sub, Matrix.sub_mul]) ▸
    (Matrix.le_iff.mp (hg.2.2.2 _ _ _ hA' hB' hAB')).mul_mul_conjTranspose_same V

/-- Scalar monotonicity of a Kubo–Ando representing function on $(0, \infty)$. -/
theorem IsKuboAndoRepFun.monotoneOn {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    MonotoneOn g (Ioi 0) := fun x hx y hy hxy ↦ by
  have hcfc := hg.2.2.2 1 _ _ (PosDef.one.smul hx) (PosDef.one.smul hy)
    (Matrix.le_iff.mpr (by rw [← sub_smul]; exact PosDef.one.posSemidef.smul (sub_nonneg.mpr hxy)))
  rw [cfc_smul_one, cfc_smul_one] at hcfc; exact real_le_of_smul_one_le hcfc

/-- Continuity of `A ↦ cfc g A` on `{A | A.PosDef}` for `IsKuboAndoRepFun g`. -/
theorem IsKuboAndoRepFun.continuousOn_cfc {m : Type*} [Fintype m] [DecidableEq m]
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    ContinuousOn (cfc g : Matrix m m ℂ → Matrix m m ℂ) {A | A.PosDef} := fun M₀ hM₀ ↦ by
  rcases isEmpty_or_nonempty m with hE | hNE
  · exact (continuous_const (y := (0 : Matrix m m ℂ))).continuousWithinAt.congr
      (fun _ _ ↦ Subsingleton.elim _ _) (Subsingleton.elim _ _)
  set a : ℝ := eigMin M₀ / 2
  let ga : ℝ → ℝ := fun x ↦ g (max x a)
  have hga_cont : Continuous ga := hg.2.1.comp_continuous (continuous_id.max continuous_const)
    fun x ↦ lt_of_lt_of_le (half_pos (eigMin_pos hM₀)) (le_max_right x a)
  have hc_ga : ContinuousWithinAt (cfc ga) {A : Matrix m m ℂ | A.PosDef} M₀ :=
    ((TauCeti.continuousOn_matrix_cfc hga_cont) M₀ hM₀.isHermitian).mono
      fun _ (hA : Matrix.PosDef _) ↦ hA.isHermitian
  have heig_cont : ContinuousWithinAt eigMin {A : Matrix m m ℂ | A.PosDef} M₀ :=
    (continuousOn_eigMin_isHermitian M₀ hM₀.isHermitian).mono
      fun _ (hA : Matrix.PosDef _) ↦ hA.isHermitian
  have heq : ∀ {M : Matrix m m ℂ}, M.PosDef → a < eigMin M → cfc g M = cfc ga M :=
    fun {M} hM haM ↦ cfc_congr fun x hx ↦ by
      have hx_ge := (algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hM.isHermitian.isSelfAdjoint)).mp
        (by simpa [Algebra.algebraMap_eq_smul_one] using eigMin_smul_one_le hM.isHermitian) x hx
      simp [ga, max_eq_left (haM.le.trans hx_ge)]
  refine hc_ga.congr_of_eventuallyEq ?_ (heq hM₀ (half_lt_self (eigMin_pos hM₀)))
  filter_upwards [self_mem_nhdsWithin,
    heig_cont.tendsto.eventually_const_lt (half_lt_self (eigMin_pos hM₀))] with M hM haM
  exact heq hM haM

private lemma cfc_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    {D U : Matrix m m ℂ} (hD : D.IsHermitian) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (f : ℝ → ℝ) : cfc f (Uᴴ * D * U) = Uᴴ * cfc f D * U := by
  have hc := (isHermitian_conjTranspose_mul_mul U hD).cfc_mul_eq_mul_cfc hD
    (by rw [Matrix.mul_assoc, hU₂, Matrix.mul_one]) f
  rw [← Matrix.mul_one (cfc f (Uᴴ * D * U)), ← hU₁, ← Matrix.mul_assoc, hc]

private lemma inl_conj_fromBlocks {m : Type*} [Fintype m] [DecidableEq m]
    (P Q R S : Matrix m m ℂ) :
    (fromRows (1 : Matrix m m ℂ) (0 : Matrix m m ℂ))ᴴ * fromBlocks P Q R S *
      fromRows (1 : Matrix m m ℂ) (0 : Matrix m m ℂ) = P := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]

private lemma inr_conj_fromBlocks {m : Type*} [Fintype m] [DecidableEq m]
    (P Q R S : Matrix m m ℂ) :
    (fromRows (0 : Matrix m m ℂ) (1 : Matrix m m ℂ))ᴴ * fromBlocks P Q R S *
      fromRows (0 : Matrix m m ℂ) (1 : Matrix m m ℂ) = S := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]

private lemma cfc_fromBlocks_diag {m : Type*} [Fintype m] [DecidableEq m]
    {D₁ D₂ : Matrix m m ℂ} (hD₁ : D₁.IsHermitian) (hD₂ : D₂.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks D₁ 0 0 D₂) = fromBlocks (cfc f D₁) 0 0 (cfc f D₂) := by
  have hD : (fromBlocks D₁ 0 0 D₂).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, hD₁.eq, hD₂.eq, conjTranspose_zero]
  let ι₁ : Matrix (m ⊕ m) m ℂ := fromRows 1 0
  let ι₂ : Matrix (m ⊕ m) m ℂ := fromRows 0 1
  have hc₁ := hD.cfc_mul_eq_mul_cfc hD₁
    (by ext (i | i) j <;> simp [ι₁, Matrix.mul_apply, Matrix.one_apply] :
      fromBlocks D₁ 0 0 D₂ * ι₁ = ι₁ * D₁) f
  have hc₂ := hD.cfc_mul_eq_mul_cfc hD₂
    (by ext (i | i) j <;> simp [ι₂, Matrix.mul_apply, Matrix.one_apply] :
      fromBlocks D₁ 0 0 D₂ * ι₂ = ι₂ * D₂) f
  ext (i | i) (j | j)
  · simpa [ι₁, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₁ (Sum.inl i)) j
  · simpa [ι₂, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₂ (Sum.inl i)) j
  · simpa [ι₁, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₁ (Sum.inr i)) j
  · simpa [ι₂, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₂ (Sum.inr i)) j

private lemma IsKuboAndoRepFun.conj_cfc_add_le_cfc {m : Type*} [Fintype m] [DecidableEq m]
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) {A₁ A₂ C : Matrix m m ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hC : Cᴴ * C ≤ 1) :
    let S := CFC.sqrt (1 - Cᴴ * C)
    Cᴴ * cfc g A₁ * C + S * cfc g A₂ * S ≤ cfc g (Cᴴ * A₁ * C + S * A₂ * S) := by
  intro S
  have hS_psd : (1 - Cᴴ * C).PosSemidef := Matrix.le_iff.mp hC
  have hT_psd : (1 - C * Cᴴ).PosSemidef := by
    open scoped Matrix.Norms.L2Operator in
    have hn1 : ‖Cᴴ * C‖ ≤ 1 := (posSemidef_conjTranspose_mul_self C).l2_opNorm_le_one_iff.mpr hC
    have hn2 : ‖C * Cᴴ‖ ≤ 1 := by
      rwa [← star_eq_conjTranspose, CStarRing.norm_self_mul_star,
        ← CStarRing.norm_star_mul_self, star_eq_conjTranspose]
    exact Matrix.le_iff.mp ((posSemidef_self_mul_conjTranspose C).l2_opNorm_le_one_iff.mp hn2)
  let T : Matrix m m ℂ := CFC.sqrt (1 - C * Cᴴ)
  have hSh : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hTh : T.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hSS : S * S = 1 - Cᴴ * C := CFC.sqrt_mul_sqrt_self _ hS_psd.nonneg
  have hTT : T * T = 1 - C * Cᴴ := CFC.sqrt_mul_sqrt_self _ hT_psd.nonneg
  have hTC : T * C = C * S := by
    have hinter : (1 - C * Cᴴ) * C = C * (1 - Cᴴ * C) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hc := hT_psd.isHermitian.cfc_mul_eq_mul_cfc hS_psd.isHermitian hinter
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2))
    rwa [← CFC.rpow_eq_cfc_real hT_psd.nonneg, ← CFC.rpow_eq_cfc_real hS_psd.nonneg,
      ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow] at hc
  have hCT : Cᴴ * T = S * Cᴴ := by
    have h0 := congrArg conjTranspose hTC
    rwa [conjTranspose_mul, conjTranspose_mul, hTh.eq, hSh.eq] at h0
  let U : Matrix (m ⊕ m) (m ⊕ m) ℂ := fromBlocks C T S (-Cᴴ)
  have hUH : Uᴴ = fromBlocks Cᴴ S T (-C) := by simp [U, fromBlocks_conjTranspose, hSh.eq, hTh.eq]
  have hU₁ : Uᴴ * U = 1 := by
    rw [hUH]; simp [U, fromBlocks_multiply, hSS, hTT, hCT, hTC, ← fromBlocks_one]
  have hU₂ : U * Uᴴ = 1 := by
    rw [hUH]; simp [U, fromBlocks_multiply, hSS, hTT, hCT, hTC, ← fromBlocks_one]
  have hD_pd : (fromBlocks A₁ 0 0 A₂).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (by rw [IsHermitian, fromBlocks_conjTranspose, hA₁.isHermitian.eq, hA₂.isHermitian.eq,
        conjTranspose_zero]) fun x hx ↦ ?_
    let x₁ : m → ℂ := x ∘ Sum.inl; let x₂ : m → ℂ := x ∘ Sum.inr
    rw [show star x ⬝ᵥ fromBlocks A₁ 0 0 A₂ *ᵥ x =
      star x₁ ⬝ᵥ A₁ *ᵥ x₁ + star x₂ ⬝ᵥ A₂ *ᵥ x₂ by simp [x₁, x₂, dotProduct, mulVec, fromBlocks]]
    have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h0; push Not at h0; apply hx; ext (i | i)
      · exact congrFun h0.1 i
      · exact congrFun h0.2 i
    exact hne.elim
      (fun hx₁ ↦ add_pos_of_pos_of_nonneg (hA₁.dotProduct_mulVec_pos hx₁)
        (hA₂.posSemidef.dotProduct_mulVec_nonneg x₂))
      (fun hx₂ ↦ add_pos_of_nonneg_of_pos (hA₁.posSemidef.dotProduct_mulVec_nonneg x₁)
        (hA₂.dotProduct_mulVec_pos hx₂))
  have hUDU_pd : (Uᴴ * fromBlocks A₁ 0 0 A₂ * U).PosDef :=
    hD_pd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one Uᴴ hU₂))
  let B₁ : Matrix m m ℂ := Cᴴ * A₁ * C + S * A₂ * S
  let B₂ : Matrix m m ℂ := T * A₁ * T + C * A₂ * Cᴴ
  have hUDU_eq : Uᴴ * fromBlocks A₁ 0 0 A₂ * U =
      fromBlocks B₁ (Cᴴ * A₁ * T - S * A₂ * Cᴴ) (T * A₁ * C - C * A₂ * S) B₂ := by
    rw [hUH]; simp [U, B₁, B₂, fromBlocks_multiply, sub_eq_add_neg, Matrix.mul_assoc]
  have hB₁_pd : B₁.PosDef := by
    have hinj : Function.Injective
        (fromRows (1 : Matrix m m ℂ) (0 : Matrix m m ℂ)).mulVec := fun x y hxy ↦ by
      ext i
      simpa [mulVec, dotProduct, Matrix.one_apply, Fintype.sum_sum_type] using
        congrFun hxy (Sum.inl i)
    have h := hUDU_pd.conjTranspose_mul_mul_same hinj
    rwa [hUDU_eq, inl_conj_fromBlocks] at h
  have hB₂_pd : B₂.PosDef := by
    have hinj : Function.Injective
        (fromRows (0 : Matrix m m ℂ) (1 : Matrix m m ℂ)).mulVec := fun x y hxy ↦ by
      ext i
      simpa [mulVec, dotProduct, Matrix.one_apply, Fintype.sum_sum_type] using
        congrFun hxy (Sum.inr i)
    have h := hUDU_pd.conjTranspose_mul_mul_same hinj
    rwa [hUDU_eq, inr_conj_fromBlocks] at h
  have hδ_ineq : ∀ {δ : ℝ}, 0 < δ →
      Cᴴ * cfc g A₁ * C + S * cfc g A₂ * S ≤ cfc g ((1 + δ) • B₁) := fun {δ} hδ ↦ by
    have h1δ : 0 < 1 + δ := by linarith
    have h1δi : 0 < 1 + δ⁻¹ := by positivity
    let R₁ := CFC.sqrt A₁; let R₂ := CFC.sqrt A₂
    have hR₁h := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₁)).isHermitian
    have hR₂h := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₂)).isHermitian
    let W : Matrix (m ⊕ m) (m ⊕ m) ℂ := fromBlocks (Real.sqrt δ • (R₁ * C))
      (-(Real.sqrt δ⁻¹ • (R₁ * T))) (Real.sqrt δ • (R₂ * S)) (Real.sqrt δ⁻¹ • (R₂ * Cᴴ))
    have hsd : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
    have hsdi : Real.sqrt δ⁻¹ * Real.sqrt δ⁻¹ = δ⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hδ.le)
    have hs1 : Real.sqrt δ * Real.sqrt δ⁻¹ = 1 := by
      rw [← Real.sqrt_mul hδ.le, mul_inv_cancel₀ hδ.ne', Real.sqrt_one]
    have hWH : Wᴴ = fromBlocks (Real.sqrt δ • (Cᴴ * R₁)) (Real.sqrt δ • (S * R₂))
        (-(Real.sqrt δ⁻¹ • (T * R₁))) (Real.sqrt δ⁻¹ • (C * R₂)) := by
      rw [fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_real_smul,
        conjTranspose_real_smul, conjTranspose_real_smul, conjTranspose_real_smul,
        conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        hR₁h.eq, hR₂h.eq, hTh.eq, hSh.eq, conjTranspose_conjTranspose]
    have hmul1 : ∀ X Y : Matrix m m ℂ, (X * R₁) * (R₁ * Y) = X * A₁ * Y := fun X Y ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R₁, CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg,
        ← Matrix.mul_assoc]
    have hmul2 : ∀ X Y : Matrix m m ℂ, (X * R₂) * (R₂ * Y) = X * A₂ * Y := fun X Y ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R₂, CFC.sqrt_mul_sqrt_self A₂ hA₂.posSemidef.nonneg,
        ← Matrix.mul_assoc]
    have hW_eq : fromBlocks ((1 + δ) • B₁) 0 0 ((1 + δ⁻¹) • B₂) -
        Uᴴ * fromBlocks A₁ 0 0 A₂ * U = Wᴴ * W := by
      have hs2 : Real.sqrt δ⁻¹ * Real.sqrt δ = 1 := by rw [mul_comm, hs1]
      rw [hUDU_eq, hWH]
      simp only [W, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, hsd, hsdi, hs1, hs2,
        hmul1, hmul2, B₁, B₂, add_smul, one_smul]
      ext (i | i) (j | j) <;> simp <;> abel
    have hle_blk : Uᴴ * fromBlocks A₁ 0 0 A₂ * U ≤
        fromBlocks ((1 + δ) • B₁) 0 0 ((1 + δ⁻¹) • B₂) :=
      Matrix.le_iff.mpr (hW_eq ▸ posSemidef_conjTranspose_mul_self W)
    have hR_pd : (fromBlocks ((1 + δ) • B₁) 0 0 ((1 + δ⁻¹) • B₂)).PosDef := by
      simpa only [add_sub_cancel] using hUDU_pd.add_posSemidef (Matrix.le_iff.mp hle_blk)
    have hcfc_le := hg.cfc_mono hUDU_pd hR_pd hle_blk
    rw [cfc_unitary_conj hD_pd.isHermitian hU₁ hU₂ g,
      cfc_fromBlocks_diag hA₁.isHermitian hA₂.isHermitian g,
      cfc_fromBlocks_diag (hB₁_pd.smul h1δ).isHermitian (hB₂_pd.smul h1δi).isHermitian g] at hcfc_le
    have h11 := (Matrix.le_iff.mp hcfc_le).conjTranspose_mul_mul_same
      (fromRows (1 : Matrix m m ℂ) (0 : Matrix m m ℂ))
    have hUblk : Uᴴ * fromBlocks (cfc g A₁) 0 0 (cfc g A₂) * U =
        fromBlocks (Cᴴ * cfc g A₁ * C + S * cfc g A₂ * S)
          (Cᴴ * cfc g A₁ * T - S * cfc g A₂ * Cᴴ) (T * cfc g A₁ * C - C * cfc g A₂ * S)
          (T * cfc g A₁ * T + C * cfc g A₂ * Cᴴ) := by
      rw [hUH]; simp [U, fromBlocks_multiply, sub_eq_add_neg, Matrix.mul_assoc]
    rw [hUblk, Matrix.mul_sub, Matrix.sub_mul, inl_conj_fromBlocks, inl_conj_fromBlocks] at h11
    exact Matrix.le_iff.mpr h11
  have hpath : Tendsto (fun δ : ℝ ↦ (1 + δ) • B₁) (𝓝[>] 0) (𝓝 B₁) := by
    have h0 : Continuous (fun δ : ℝ ↦ (1 + δ) • B₁) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((hg.continuousOn_cfc B₁ hB₁_pd).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath
      (by filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) using
        hB₁_pd.smul (by linarith)))) ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) using hδ_ineq hδ

/-- **Hansen–Pedersen operator contraction inequality**: for `IsKuboAndoRepFun g`, positive
definite `A`, and `Cᴴ * C ≤ 1` with `(Cᴴ * A * C).PosDef`, `Cᴴ * cfc g A * C ≤ cfc g (Cᴴ * A * C)`.
-/
theorem IsKuboAndoRepFun.conj_cfc_le_cfc_conj {m : Type*} [Fintype m] [DecidableEq m]
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) {A C : Matrix m m ℂ}
    (hA : A.PosDef) (hCAC : (Cᴴ * A * C).PosDef) (hC : Cᴴ * C ≤ 1) :
    Cᴴ * cfc g A * C ≤ cfc g (Cᴴ * A * C) := by
  let S : Matrix m m ℂ := CFC.sqrt (1 - Cᴴ * C)
  have hSh : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hpath : Tendsto (fun η : ℝ ↦ Cᴴ * A * C + S * (η • 1) * S) (𝓝[>] 0) (𝓝 (Cᴴ * A * C)) := by
    have h0 : Continuous (fun η : ℝ ↦ Cᴴ * A * C + S * (η • (1 : Matrix m m ℂ)) * S) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ((hg.continuousOn_cfc _ hCAC).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath
      (by filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          exact hCAC.add_posSemidef (by
            simpa only [hSh.eq] using
              (PosDef.one.smul hη).posSemidef.mul_mul_conjTranspose_same S)))) ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hdrop : (0 : Matrix m m ℂ) ≤ S * cfc g (η • 1) * S := by
    rw [cfc_smul_one g η, nonneg_iff_posSemidef]
    simpa only [hSh.eq] using (PosDef.one.posSemidef.smul (hg.1 η hη)).mul_mul_conjTranspose_same S
  exact (le_add_of_nonneg_right hdrop).trans (hg.conj_cfc_add_le_cfc hA (PosDef.one.smul hη) hC)

/-- Operator concavity of `cfc g` on `{A : Matrix m m ℂ | A.PosDef}` for `IsKuboAndoRepFun g`. -/
theorem IsKuboAndoRepFun.concaveOn_cfc {m : Type*} [Fintype m] [DecidableEq m]
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    ConcaveOn ℝ {A : Matrix m m ℂ | A.PosDef} (cfc g) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  have hsmul_conj : ∀ {r : ℝ} (_ : 0 ≤ r) (M : Matrix m m ℂ),
      (Real.sqrt r • (1 : Matrix m m ℂ))ᴴ * M * (Real.sqrt r • 1) = r • M := fun {r} hr M ↦ by
    rw [conjTranspose_real_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hr]
  let C : Matrix m m ℂ := Real.sqrt a • 1
  have h1CC : (1 : Matrix m m ℂ) - Cᴴ * C = b • 1 := by
    dsimp only [C]
    simpa [show b = 1 - a by linarith, sub_smul] using congrArg ((1 : Matrix m m ℂ) - ·)
      (hsmul_conj ha 1)
  have hC_le : Cᴴ * C ≤ 1 := Matrix.le_iff.mpr (h1CC ▸ PosDef.one.posSemidef.smul hb)
  have hS : CFC.sqrt (1 - Cᴴ * C) = Real.sqrt b • 1 := by
    rw [h1CC, CFC.sqrt_eq_rpow, PosDef.one.smul_rpow hb_pos, CFC.one_rpow, Real.sqrt_eq_rpow]
  have hstep := hg.conj_cfc_add_le_cfc hA₁ hA₂ hC_le; dsimp only [C] at hstep
  have hSb : ∀ M : Matrix m m ℂ,
      (Real.sqrt b • (1 : Matrix m m ℂ)) * M * (Real.sqrt b • 1) = b • M := fun M ↦ by
    simpa [conjTranspose_real_smul] using hsmul_conj hb M
  rwa [hS, hsmul_conj ha, hsmul_conj ha, hSb, hSb] at hstep

/-- Scalar concavity of a Kubo–Ando representing function `g` on $(0, \infty)$. -/
theorem IsKuboAndoRepFun.concaveOn {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hg.concaveOn_cfc.2 (PosDef.one.smul hx : (x • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef)
    (PosDef.one.smul hy) ha hb hab
  simp only [smul_smul, ← add_smul, cfc_smul_one] at h; exact real_le_of_smul_one_le h

/-- Strict positivity of any Kubo–Ando representing function `g` on $(0, \infty)$. -/
theorem IsKuboAndoRepFun.pos {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) {x : ℝ} (hx : 0 < x) :
    0 < g x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · exact zero_lt_one.trans_le (hg.2.2.1 ▸ hg.monotoneOn zero_lt_one hx hx1)
  · set ε : ℝ := x / 2
    have hε_pos : 0 < ε := half_pos hx
    have hε_lt : ε < 1 := (half_lt_self hx).trans hx1
    set t : ℝ := (x - ε) / (1 - ε)
    have ht0 : 0 < t := div_pos (by dsimp [ε]; linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have hcomb : (1 - t) * ε + t = x := by
      dsimp [t]; field_simp [(sub_pos.mpr hε_lt).ne']; ring
    have hconc := hg.concaveOn.2 hε_pos zero_lt_one ht1 ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hg.2.2.1, mul_one] at hconc
    rw [hcomb] at hconc
    linarith [mul_nonneg ht1 (hg.1 ε hε_pos), ht0]

/-- Transpose representing function $g^\circ(x) = x g(x^{-1})$. -/
@[nolint defsWithUnderscore] def transposeRepFun (g : ℝ → ℝ) : ℝ → ℝ := fun x ↦ x * g x⁻¹
lemma transposeRepFun_def (g : ℝ → ℝ) : transposeRepFun g = fun x ↦ x * g x⁻¹ := by rfl
@[simp, grind =] theorem transposeRepFun_apply (g : ℝ → ℝ) (x : ℝ) :
    transposeRepFun g x = x * g x⁻¹ := by rfl

private lemma cfc_posDef_inv_eq {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (f : ℝ → ℝ) :
    cfc f M⁻¹ = cfc (fun x ↦ f x⁻¹) M := by
  let u : (Matrix m m ℂ)ˣ := hM.isUnit.unit
  have hu : (u : Matrix m m ℂ) = M := IsUnit.unit_spec hM.isUnit
  have hu_inv : (↑u⁻¹ : Matrix m m ℂ) = M⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [← hu, Units.mul_inv])).symm
  have hinv : M⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) M := by
    rw [← hu_inv, ← hu]; exact (cfc_inv_id (R := ℝ) u (hu ▸ hM.isHermitian.isSelfAdjoint)).symm
  rw [hinv, ← cfc_comp f (fun x : ℝ ↦ x⁻¹) M hM.isHermitian.isSelfAdjoint
    ((M.finite_real_spectrum.image _).continuousOn f) (M.finite_real_spectrum.continuousOn _)]; rfl

private lemma cfc_transposeRepFun_eq {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (g : ℝ → ℝ) :
    cfc (transposeRepFun g) M = CFC.sqrt M * cfc g M⁻¹ * CFC.sqrt M := by
  have hsqrt : CFC.sqrt M = cfc (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) M := by
    rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hM.posSemidef.nonneg]
  rw [hsqrt, cfc_posDef_inv_eq hM g,
    ← _root_.cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
      (M.finite_real_spectrum.continuousOn _),
    ← _root_.cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
      (M.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  have hx_pos := hM.isStrictlyPositive.spectrum_pos hx
  calc transposeRepFun g x = (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) * g x⁻¹ := by
        rw [transposeRepFun_apply, ← Real.rpow_add hx_pos, add_halves, Real.rpow_one]
    _ = x ^ ((1 : ℝ) / 2) * g x⁻¹ * x ^ ((1 : ℝ) / 2) := by ring

/-- If `g` is a Kubo–Ando representing function, so is `transposeRepFun g`. -/
theorem isKuboAndoRepFun_transposeRepFun {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    IsKuboAndoRepFun (transposeRepFun g) := by
  refine ⟨fun x hx ↦ mul_nonneg hx.le (hg.1 x⁻¹ (inv_pos.mpr hx)),
    continuousOn_id.mul (hg.2.1.comp (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx)
      fun _ hx ↦ inv_pos.mpr hx), by simp [hg.2.2.1], fun d A B hA hB hAB ↦ ?_⟩
  let C : Matrix (Fin d) (Fin d) ℂ := CFC.sqrt A * CFC.sqrt B⁻¹
  have hCH : Cᴴ = CFC.sqrt B⁻¹ * CFC.sqrt A := by
    simp [C, conjTranspose_mul, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B⁻¹)).isHermitian.eq]
  have hCAinvC : Cᴴ * A⁻¹ * C = B⁻¹ := by
    rw [hCH]; dsimp only [C]
    have hmid : CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
      simpa [Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)]
        using sqrt_inv_conj_self hA.inv
    calc _ = CFC.sqrt B⁻¹ * (CFC.sqrt A * A⁻¹ * CFC.sqrt A) * CFC.sqrt B⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [hmid, Matrix.mul_one, CFC.sqrt_mul_sqrt_self B⁻¹ hB.inv.posSemidef.nonneg]
  have hCC : Cᴴ * C ≤ 1 := by
    rw [hCH]; dsimp only [C]
    calc CFC.sqrt B⁻¹ * CFC.sqrt A * (CFC.sqrt A * CFC.sqrt B⁻¹)
        = CFC.sqrt B⁻¹ * A * CFC.sqrt B⁻¹ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (CFC.sqrt A),
              CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
      _ ≤ 1 := (conj_le_conj_hermitian
            (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B⁻¹)).isHermitian hAB).trans_eq
            (sqrt_inv_conj_self hB)
  have hhp := hg.conj_cfc_le_cfc_conj hA.inv (hCAinvC ▸ hB.inv) hCC
  rw [hCAinvC] at hhp
  have hconj := conj_le_conj_hermitian
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian hhp
  have hlhs : CFC.sqrt B * (Cᴴ * cfc g A⁻¹ * C) * CFC.sqrt B =
      CFC.sqrt A * cfc g A⁻¹ * CFC.sqrt A := by
    rw [hCH]; dsimp only [C]
    calc _ = (CFC.sqrt B * CFC.sqrt B⁻¹) * (CFC.sqrt A * cfc g A⁻¹ * CFC.sqrt A) *
            (CFC.sqrt B⁻¹ * CFC.sqrt B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [sqrt_mul_sqrt_inv hB, sqrt_inv_mul_sqrt hB, Matrix.one_mul, Matrix.mul_one]
  rwa [hlhs, ← cfc_transposeRepFun_eq hA g, ← cfc_transposeRepFun_eq hB g] at hconj

/-- Adjoint representing function $g^*(x) = g(x^{-1})^{-1}$. -/
@[nolint defsWithUnderscore] def adjointRepFun (g : ℝ → ℝ) : ℝ → ℝ := fun x ↦ (g x⁻¹)⁻¹
lemma adjointRepFun_def (g : ℝ → ℝ) : adjointRepFun g = fun x ↦ (g x⁻¹)⁻¹ := by rfl
@[simp, grind =] theorem adjointRepFun_apply (g : ℝ → ℝ) (x : ℝ) :
    adjointRepFun g x = (g x⁻¹)⁻¹ := by rfl

private lemma inv_cfc_eq_cfc_inv {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) :
    (cfc f M)⁻¹ = cfc (fun x ↦ (f x)⁻¹) M := by
  apply Matrix.inv_eq_right_inv
  rw [← _root_.cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
    (M.finite_real_spectrum.continuousOn _)]
  have h1 : cfc (fun x ↦ f x * (f x)⁻¹) M = cfc (fun _ : ℝ ↦ (1 : ℝ)) M :=
    cfc_congr fun x hx ↦ mul_inv_cancel₀ (hf x (hM.isStrictlyPositive.spectrum_pos hx)).ne'
  rw [h1, cfc_const 1 M hM.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]

/-- If `g` is a Kubo–Ando representing function, so is `adjointRepFun g`. -/
theorem isKuboAndoRepFun_adjointRepFun {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    IsKuboAndoRepFun (adjointRepFun g) := by
  refine ⟨fun x hx ↦ inv_nonneg.mpr (hg.1 x⁻¹ (inv_pos.mpr hx)),
    ContinuousOn.inv₀ (hg.2.1.comp (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx)
      fun _ hx ↦ inv_pos.mpr hx) (fun _ hx ↦ (hg.pos (inv_pos.mpr hx)).ne'),
    by simp [hg.2.2.1], fun d A B hA hB hAB ↦ ?_⟩
  have hstep := (posDef_cfc_of_pos hB.inv fun _ hx ↦ hg.pos hx).inv_le_inv
    (hg.2.2.2 d _ _ hB.inv hA.inv (hA.inv_le_inv hAB))
  rwa [inv_cfc_eq_cfc_inv hA.inv (fun _ hx ↦ hg.pos hx),
    inv_cfc_eq_cfc_inv hB.inv (fun _ hx ↦ hg.pos hx),
    cfc_posDef_inv_eq hA (fun x ↦ (g x)⁻¹), cfc_posDef_inv_eq hB (fun x ↦ (g x)⁻¹)] at hstep

/-- Power-deformed representing function $g_p(x) = g(x^p)$. -/
@[nolint defsWithUnderscore] def rpowRepFun (g : ℝ → ℝ) (p : ℝ) : ℝ → ℝ := fun x ↦ g (x ^ p)
lemma rpowRepFun_def (g : ℝ → ℝ) (p : ℝ) : rpowRepFun g p = fun x ↦ g (x ^ p) := by rfl
@[simp, grind =] theorem rpowRepFun_apply (g : ℝ → ℝ) (p x : ℝ) :
    rpowRepFun g p x = g (x ^ p) := by rfl

/-- Reciprocal-power-deformed representing function $g_{1/p}(x) = g(x^{1/p})$. -/
@[nolint defsWithUnderscore]
def rpowInvRepFun (g : ℝ → ℝ) (p : ℝ) : ℝ → ℝ := fun x ↦ g (x ^ (1 / p))
lemma rpowInvRepFun_def (g : ℝ → ℝ) (p : ℝ) :
    rpowInvRepFun g p = fun x ↦ g (x ^ (1 / p)) := by rfl
@[simp, grind =] theorem rpowInvRepFun_apply (g : ℝ → ℝ) (p x : ℝ) :
    rpowInvRepFun g p x = g (x ^ (1 / p)) := by rfl

/-- For `0 < p ≤ 1` and `IsKuboAndoRepFun g`, `rpowRepFun g p` satisfies `IsKuboAndoRepFun`. -/
theorem isKuboAndoRepFun_rpowRepFun {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : IsKuboAndoRepFun (rpowRepFun g p) := by
  refine ⟨fun x hx ↦ hg.1 _ (Real.rpow_pos_of_pos hx p),
    hg.2.1.comp (Real.continuous_rpow_const hp0.le).continuousOn
      (fun _ hx ↦ Real.rpow_pos_of_pos hx p), by simp [hg.2.2.1], fun d A B hA hB hAB ↦ ?_⟩
  have hstep := hg.2.2.2 d _ _ (hA.rpow_posDef p) (hB.rpow_posDef p)
    (hA.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one ⟨hp0.le, hp1⟩ hAB)
  have hcomp : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef),
      cfc g (M ^ p) = cfc (rpowRepFun g p) M := fun {M} hM ↦ by
    rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, ← cfc_comp g (fun x : ℝ ↦ x ^ p) M
      hM.isHermitian.isSelfAdjoint ((M.finite_real_spectrum.image _).continuousOn g)
      (M.finite_real_spectrum.continuousOn _)]; rfl
  rwa [hcomp hA, hcomp hB] at hstep

/-- For `1 ≤ p` and `IsKuboAndoRepFun g`, `rpowInvRepFun g p` satisfies `IsKuboAndoRepFun`. -/
theorem isKuboAndoRepFun_rpowInvRepFun {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {p : ℝ} (hp : 1 ≤ p) : IsKuboAndoRepFun (rpowInvRepFun g p) :=
  isKuboAndoRepFun_rpowRepFun hg (one_div_pos.mpr (zero_lt_one.trans_le hp))
    (div_le_one_of_le₀ hp (zero_le_one.trans hp))

/-- For `q ∈ [0, 1]`, `fun x ↦ x ^ q` satisfies `IsKuboAndoRepFun`. -/
theorem isKuboAndoRepFun_rpow {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    IsKuboAndoRepFun (fun x : ℝ ↦ x ^ q) := by
  refine ⟨fun x hx ↦ Real.rpow_nonneg hx.le q,
    (Real.continuous_rpow_const hq.1).continuousOn, Real.one_rpow q, fun d A B hA hB hAB ↦ ?_⟩
  rw [← CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, ← CFC.rpow_eq_cfc_real hB.posSemidef.nonneg]
  exact hA.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one hq hAB

/-- Power monotone increasing (p.m.i.) property $g(x)^p \le g(x^p)$ for all $x > 0$ and $p \ge 1$.
-/
@[nolint defsWithUnderscore] def IsPowerMonotoneIncreasing (g : ℝ → ℝ) : Prop :=
  ∀ x > 0, ∀ p ≥ (1 : ℝ), g x ^ p ≤ g (x ^ p)
lemma isPowerMonotoneIncreasing_def (g : ℝ → ℝ) :
    IsPowerMonotoneIncreasing g = ∀ x > 0, ∀ p ≥ (1 : ℝ), g x ^ p ≤ g (x ^ p) := by rfl
@[grind =] theorem isPowerMonotoneIncreasing_iff {g : ℝ → ℝ} :
    IsPowerMonotoneIncreasing g ↔ ∀ x > 0, ∀ p ≥ (1 : ℝ), g x ^ p ≤ g (x ^ p) := Iff.rfl

/-- Reverse p.m.i. inequality `g (x ^ p) ≤ g x ^ p` for `0 < p ≤ 1` and `x > 0`. -/
theorem IsPowerMonotoneIncreasing.apply_rpow_le_of_le_one {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hpmi : IsPowerMonotoneIncreasing g) {x p : ℝ} (hx : 0 < x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    g (x ^ p) ≤ g x ^ p := by
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hstep := hpmi (x ^ p) hxp p⁻¹ ((one_le_inv₀ hp0).mpr hp1)
  rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hstep
  have hgxp_nn : 0 ≤ g (x ^ p) := hg.1 _ hxp
  exact (Real.rpow_inv_rpow hgxp_nn hp0.ne').symm.trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg hgxp_nn p⁻¹) hstep hp0.le)

/-- Every real power function `fun x ↦ x ^ q` satisfies `IsPowerMonotoneIncreasing`. -/
theorem isPowerMonotoneIncreasing_rpow (q : ℝ) :
    IsPowerMonotoneIncreasing (fun x : ℝ ↦ x ^ q) := fun x hx p _ ↦ by
  dsimp only; rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, mul_comm]

/-- Non-constant representing function predicate $\exists x > 0,\; g(x) \ne 1$. -/
@[nolint defsWithUnderscore] def IsNonConstantRepFun (g : ℝ → ℝ) : Prop := ∃ x > 0, g x ≠ 1
lemma isNonConstantRepFun_def (g : ℝ → ℝ) : IsNonConstantRepFun g = ∃ x > 0, g x ≠ 1 := by rfl
@[grind =] theorem isNonConstantRepFun_iff {g : ℝ → ℝ} :
    IsNonConstantRepFun g ↔ ∃ x > 0, g x ≠ 1 := Iff.rfl

/-- For `q ≠ 0`, `fun x ↦ x ^ q` satisfies `IsNonConstantRepFun`. -/
theorem isNonConstantRepFun_rpow {q : ℝ} (hq : q ≠ 0) :
    IsNonConstantRepFun (fun x : ℝ ↦ x ^ q) := by
  refine ⟨2, zero_lt_two, fun h ↦ hq ?_⟩
  have hlog := congrArg Real.log h; rw [Real.log_rpow zero_lt_two, Real.log_one] at hlog
  exact (mul_eq_zero.mp hlog).resolve_right (Real.log_pos one_lt_two).ne'

/-- `adjointRepFun` preserves `IsNonConstantRepFun`. -/
theorem isNonConstantRepFun_adjointRepFun {g : ℝ → ℝ} (hg_nc : IsNonConstantRepFun g) :
    IsNonConstantRepFun (adjointRepFun g) := by
  obtain ⟨x, hx, hgx⟩ := hg_nc
  exact ⟨x⁻¹, inv_pos.mpr hx, by simp [adjointRepFun_apply, inv_inv, hgx]⟩

private lemma cfc_diagonal_fin_two (f : ℝ → ℝ) (w u : ℝ) :
    cfc f (diagonal ![(w : ℂ), (u : ℂ)]) = diagonal ![(f w : ℂ), (f u : ℂ)] := by
  have hH : (diagonal ![(w : ℂ), (u : ℂ)]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hdiag : ∀ (d : Fin 2 → ℂ) (j : Fin 2),
      (diagonal d).toEuclideanLin ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis j) =
        d j • (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis j := fun d j ↦ by
    apply WithLp.ofLp_injective 2; ext i
    rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single,
      Pi.single_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext fun j ↦ ?_
  fin_cases j
  · exact (hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hdiag _ 0)).trans
      (hdiag ![(f w : ℂ), (f u : ℂ)] 0).symm
  · exact (hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hdiag _ 1)).trans
      (hdiag ![(f w : ℂ), (f u : ℂ)] 1).symm

/-- Every non-constant Kubo–Ando representing function `g` is strictly monotone on $(0, \infty)$. -/
theorem IsKuboAndoRepFun.strictMonoOn {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) : StrictMonoOn g (Ioi 0) := by
  by_contra hnot
  have hnot_pair : ∃ x₀ > 0, ∃ y₀ > x₀, g x₀ = g y₀ := by
    by_contra hall; push Not at hall; apply hnot
    exact fun x hx y hy hxy ↦ lt_of_le_of_ne (hg.monotoneOn hx hy hxy.le) (hall x hx y hxy)
  obtain ⟨x₀, hx₀, y₀, hxy₀, heq₀⟩ := hnot_pair
  set c : ℝ := g x₀
  have htail : ∀ z ≥ x₀, g z = c := fun z hz ↦ by
    rcases le_or_gt z y₀ with hzy | hzy
    · exact le_antisymm (heq₀ ▸ hg.monotoneOn (hx₀.trans_le hz) (hx₀.trans hxy₀) hzy)
        (hg.monotoneOn hx₀ (hx₀.trans_le hz) hz)
    · set t : ℝ := (y₀ - x₀) / (z - x₀)
      have ht0 : 0 < t := div_pos (by linarith) (by linarith)
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      have hcomb : (1 - t) * x₀ + t * z = y₀ := by
        dsimp [t]; field_simp [(sub_pos.mpr (hxy₀.trans hzy)).ne']; ring
      have hconc := hg.concaveOn.2 hx₀ (hx₀.trans (hxy₀.trans hzy)) ht1 ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconc; rw [hcomb, ← heq₀] at hconc
      exact le_antisymm (le_of_mul_le_mul_left (by dsimp [c] at *; linarith) ht0)
        (hg.monotoneOn hx₀ (hx₀.trans_le hz) hz)
  have hmax : ∀ z > 0, g z ≤ c := fun z hz ↦
    (le_or_gt x₀ z).elim (fun hxz ↦ (htail z hxz).le) (fun hxz ↦ hg.monotoneOn hz hx₀ hxz.le)
  have hhalve : ∀ {a : ℝ}, 0 < a → (∀ z ≥ a, g z = c) → ∀ z ≥ a / 2, g z = c := fun {a} ha hga ↦ by
    suffices hhalf : g (a / 2) = c from fun z hz ↦ le_antisymm (hmax z ((half_pos ha).trans_le hz))
      (hhalf ▸ hg.monotoneOn (half_pos ha) ((half_pos ha).trans_le hz) hz)
    by_contra hne_half
    have hlt_half : g (a / 2) < c := lt_of_le_of_ne (hmax (a / 2) (half_pos ha)) hne_half
    set w : ℝ := a / 4; set δ : ℝ := a / 8
    have hw_pos : 0 < w := by dsimp [w]; positivity
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(w : ℂ), (a : ℂ)]
    let v : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let E : Matrix (Fin 2) (Fin 2) ℂ := v * vᴴ
    let B : Matrix (Fin 2) (Fin 2) ℂ := A + δ • E
    have hA_pd : A.PosDef := PosDef.diagonal fun i ↦ by
      fin_cases i <;> exact RCLike.pos_iff.mpr ⟨by simpa using (by positivity), by simp⟩
    have hE_psd : E.PosSemidef := posSemidef_self_mul_conjTranspose v
    have hB_pd : B.PosDef := hA_pd.add_posSemidef (hE_psd.smul hδ_pos.le)
    have hcfc_le := hg.2.2.2 2 A B hA_pd hB_pd
      (Matrix.le_iff.mpr (by simpa [B] using hE_psd.smul hδ_pos.le))
    have hB00 : eigMin B ≤ w + δ := by
      have h0 := (Matrix.le_iff.mp (eigMin_smul_one_le hB_pd.isHermitian)).re_dotProduct_nonneg
        (Pi.single 0 1)
      simpa [B, A, E, v, dotProduct, mulVec, Pi.single_apply, Fin.sum_univ_two, Matrix.diagonal,
        Matrix.mul_apply, Complex.real_smul] using h0
    have hB11 : a + δ ≤ eigMax B := by
      have h0 := (Matrix.le_iff.mp (le_eigMax_smul_one hB_pd.isHermitian)).re_dotProduct_nonneg
        (Pi.single 1 1)
      simpa [B, A, E, v, dotProduct, mulVec, Pi.single_apply, Fin.sum_univ_two, Matrix.diagonal,
        Matrix.mul_apply, Complex.real_smul] using h0
    have hgap : 0 < eigMax B - eigMin B := by dsimp [w, δ] at hB00 hB11; linarith
    have hg_min_lt : g (eigMin B) < c :=
      (hg.monotoneOn (eigMin_pos hB_pd) (half_pos ha) (by dsimp [w, δ] at hB00; linarith)).trans_lt
        hlt_half
    set s : ℝ := (c - g (eigMin B)) / (eigMax B - eigMin B)
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hg_min_lt) hgap
    have hspec_two : ∀ x ∈ spectrum ℝ B, x = eigMin B ∨ x = eigMax B := fun x hx ↦ by
      rw [hB_pd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_eigMin hB_pd.isHermitian
      obtain ⟨i₁, hi₁⟩ := exists_eigenvalues_eq_eigMax hB_pd.isHermitian
      have hne_idx : i₀ ≠ i₁ := fun h ↦ by rw [h, hi₁] at hi₀; linarith
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨i₁, rfl⟩ with rfl | rfl
      all_goals first | exact absurd rfl hne_idx | exact Or.inl hi₀ | exact Or.inr hi₁
    have hcfc_sec : cfc g B ≤ (c - s * eigMax B) • 1 + s • B := by
      have hsB : s • B = cfc (fun x : ℝ ↦ s * x) B := by
        conv_lhs => enter [2]; rw [← cfc_id' ℝ B hB_pd.isHermitian.isSelfAdjoint]
        rw [← cfc_const_mul s (fun x : ℝ ↦ x) B (B.finite_real_spectrum.continuousOn _)]
      have hrhs : (c - s * eigMax B) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • B =
          cfc (fun x : ℝ ↦ (c - s * eigMax B) + s * x) B := by
        have hconst := cfc_const (c - s * eigMax B) B hB_pd.isHermitian.isSelfAdjoint
        rw [Algebra.algebraMap_eq_smul_one] at hconst
        rw [hsB, ← hconst]
        exact (cfc_add (f := fun _ : ℝ ↦ c - s * eigMax B) (g := fun x : ℝ ↦ s * x)
          (a := B) (B.finite_real_spectrum.continuousOn _)
          (B.finite_real_spectrum.continuousOn _)).symm
      rw [hrhs]
      refine (cfc_le_iff g _ B (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _) hB_pd.isHermitian.isSelfAdjoint).mpr fun x hx ↦ ?_
      rcases hspec_two x hx with rfl | rfl
      · dsimp [s]; field_simp [hgap.ne']; ring_nf; exact le_rfl
      · have hm := hmax (eigMax B) (eigMax_pos hB_pd); linarith
    have h11 := (Matrix.le_iff.mp (hcfc_le.trans hcfc_sec)).re_dotProduct_nonneg (Pi.single 1 1)
    rw [show A = diagonal ![(w : ℂ), (a : ℂ)] from rfl, cfc_diagonal_fin_two] at h11
    have h11' : 0 ≤ (c - s * eigMax B + s * (a + δ)) - c := by
      have h11s : c ≤ c - s * eigMax B + (s * a + s * δ) := by
        simpa [B, A, E, v, dotProduct, mulVec, Pi.single_apply, Fin.sum_univ_two, Matrix.diagonal,
          Matrix.mul_apply, Complex.real_smul, hga a le_rfl] using h11
      linarith
    have hmax_eq : eigMax B = a + δ := le_antisymm (by nlinarith) hB11
    set y : ℝ := (a - w) / δ + 1
    have hquad := (Matrix.le_iff.mp (le_eigMax_smul_one hB_pd.isHermitian)).re_dotProduct_nonneg
      ![1, (y : ℂ)]
    rw [hmax_eq] at hquad
    have hquad' : 0 ≤ (a - w) - 2 * δ * y := by
      have hqs : y * δ + δ * y ≤ a - w := by
        simpa [B, A, E, v, dotProduct, mulVec, Fin.sum_univ_two, Matrix.diagonal, Matrix.mul_apply,
          Complex.real_smul] using hquad
      linarith
    have hdy : δ * y = a - w + δ := by dsimp [y]; field_simp [hδ_pos.ne']
    have haw : 0 < a - w := by dsimp [w]; linarith
    linarith
  have hpow : ∀ m : ℕ, ∀ z ≥ x₀ / (2 : ℝ) ^ m, g z = c := fun m ↦ by
    induction m with
    | zero => simpa using htail
    | succ m ih =>
      convert hhalve (div_pos hx₀ (pow_pos zero_lt_two m)) ih using 2; rw [pow_succ, div_div]
  have hall_one : ∀ t > 0, g t = c := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos ht hx₀) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ (pow_pos zero_lt_two m) hx₀, one_mul] at hm
    exact hpow m t ((div_le_iff₀ (pow_pos zero_lt_two m)).mpr hm.le)
  obtain ⟨t, ht, hgt⟩ := hg_nc
  exact hgt ((hall_one t ht).trans ((hall_one 1 zero_lt_one).symm.trans hg.2.2.1))

/-- Strict operator monotonicity `(B - A).PosDef → (cfc g B - cfc g A).PosDef` for non-constant
`IsKuboAndoRepFun g`. -/
theorem IsKuboAndoRepFun.posDef_cfc_sub_cfc {m : Type*} [Fintype m] [DecidableEq m]
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosDef) :
    (cfc g B - cfc g A).PosDef := by
  have hsmono := hg.strictMonoOn hg_nc
  rcases isEmpty_or_nonempty m with hE | hNE
  · exact PosDef.of_dotProduct_mulVec_pos ((isHermitian_cfc B g).sub (isHermitian_cfc A g))
      fun x hx ↦ absurd (Subsingleton.elim x 0) hx
  set ε : ℝ := eigMin (B - A)
  have hε_pos : 0 < ε := eigMin_pos hBA
  have hAε_le_B : A + ε • 1 ≤ B := by
    have hle := eigMin_smul_one_le hBA.isHermitian
    rw [Matrix.le_iff] at hle ⊢; convert hle using 1; abel
  have hshift_eq : cfc g (A + ε • 1) = cfc (fun x ↦ g (x + ε)) A := by
    have h1 : A + ε • 1 = cfc (fun x : ℝ ↦ x + ε) A := by
      have hid := cfc_id' ℝ A hA.isHermitian.isSelfAdjoint
      have hc := cfc_const ε A hA.isHermitian.isSelfAdjoint
      rw [Algebra.algebraMap_eq_smul_one] at hc
      have hadd := cfc_add (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ ε) (a := A)
        (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
      rw [hid, hc] at hadd; exact hadd.symm
    rw [h1, ← cfc_comp g (fun x : ℝ ↦ x + ε) A hA.isHermitian.isSelfAdjoint
      ((A.finite_real_spectrum.image _).continuousOn g)
      (A.finite_real_spectrum.continuousOn _)]; rfl
  have hdiff_pd : (cfc g (A + ε • 1) - cfc g A).PosDef := by
    rw [hshift_eq, ← cfc_sub (fun x : ℝ ↦ g (x + ε)) g (a := A)
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    exact posDef_cfc_of_pos hA fun x hx ↦
      sub_pos.mpr (hsmono hx (Set.mem_Ioi.mpr (by linarith)) (by linarith))
  have hstep := hg.cfc_mono (hA.add (PosDef.one.smul hε_pos)) hB hAε_le_B
  rw [show cfc g B - cfc g A =
    (cfc g (A + ε • 1) - cfc g A) + (cfc g B - cfc g (A + ε • 1)) by abel]
  exact hdiff_pd.add_posSemidef (Matrix.le_iff.mp hstep)

end KuboAndoRepFun

section BivariateKuboAndoMean

/-- The positive definite cone `{A : Matrix n n ℂ | A.PosDef}` is Borel measurable. -/
theorem measurableSet_posDef {n : Type*} [Finite n] :
    MeasurableSet {A : Matrix n n ℂ | A.PosDef} := by
  cases nonempty_fintype n
  have heq : {A : Matrix n n ℂ | A.PosDef} =
      {A | A.IsHermitian} ∩ {A | ∀ x : n → ℂ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ A *ᵥ x)} := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hA ↦ ⟨hA.isHermitian, fun x hx ↦ hA.re_dotProduct_pos hx⟩,
      fun ⟨hAH, hpos⟩ ↦ PosDef.of_dotProduct_mulVec_pos hAH fun x hx ↦
        RCLike.pos_iff.mpr ⟨hpos x hx, hAH.im_star_dotProduct_mulVec_self x⟩⟩
  rw [heq]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet.inter
    (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℂ)).measurableSet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Kubo–Ando bivariate operator mean
$X \sigma_g Y = X^{1/2} g(X^{-1/2} Y X^{-1/2}) X^{1/2}$ on `Matrix n n ℂ`. -/
@[nolint defsWithUnderscore] def kuboAndoMean (g : ℝ → ℝ) (X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt X * cfc g (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹) * CFC.sqrt X

lemma kuboAndoMean_def (g : ℝ → ℝ) (X Y : Matrix n n ℂ) :
    kuboAndoMean g X Y = CFC.sqrt X * cfc g (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹) * CFC.sqrt X := by
  rfl

/-- Positive definiteness of `kuboAndoMean g X Y` for `IsKuboAndoRepFun g` and positive definite
`X, Y`. -/
theorem kuboAndoMean_posDef {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) : (kuboAndoMean g X Y).PosDef :=
  posDef_conj_hermitian (by rw [CFC.sqrt_eq_rpow]; exact hX.rpow_posDef (1 / 2))
    (posDef_cfc_of_pos (posDef_sqrt_inv_conj hX hY) fun _ hx ↦ hg.pos hx)

/-- Representing-function recovery identity `1 σ_g (x • 1) = g x • 1`. -/
theorem one_kuboAndoMean_smul_one (g : ℝ → ℝ) (x : ℝ) :
    kuboAndoMean g (1 : Matrix n n ℂ) (x • 1) = g x • 1 := by
  rw [kuboAndoMean_def, inv_one, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, cfc_smul_one]

/-- Normalization `1 σ_g 1 = 1` for `IsKuboAndoRepFun g`. -/
@[simp, grind =] theorem IsKuboAndoRepFun.kuboAndoMean_one_one {g : ℝ → ℝ}
    (hg : IsKuboAndoRepFun g) : kuboAndoMean g (1 : Matrix n n ℂ) 1 = 1 := by
  simpa [hg.2.2.1] using one_kuboAndoMean_smul_one (n := n) g 1

/-- Idempotence `X σ_g X = X` on positive definite matrices for `IsKuboAndoRepFun g`. -/
@[simp, grind =] theorem kuboAndoMean_self {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X : Matrix n n ℂ} (hX : X.PosDef) : kuboAndoMean g X X = X := by
  rw [kuboAndoMean_def, sqrt_inv_conj_self hX,
    show (1 : Matrix n n ℂ) = (1 : ℝ) • 1 by rw [one_smul], cfc_smul_one, hg.2.2.1, one_smul,
    Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg]

/-- Transpose symmetry identity `X σ_g Y = Y σ_{transposeRepFun g} X` for positive definite `X, Y`.
-/
theorem kuboAndoMean_eq_transpose (g : ℝ → ℝ) {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    kuboAndoMean g X Y = kuboAndoMean (transposeRepFun g) Y X := by
  set S : Matrix n n ℂ := CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹
  set M : Matrix n n ℂ := CFC.sqrt Y⁻¹ * X * CFC.sqrt Y⁻¹
  have hS : S.PosDef := posDef_sqrt_inv_conj hX hY
  have hM : M.PosDef := posDef_sqrt_inv_conj hY hX
  let W : Matrix n n ℂ := CFC.sqrt X * CFC.sqrt Y⁻¹
  have hinter : S⁻¹ * W = W * M := by
    rw [inv_sqrt_inv_conj hX hY]; dsimp [W, M]
    calc _ = CFC.sqrt X * Y⁻¹ * (CFC.sqrt X * CFC.sqrt X) * CFC.sqrt Y⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt X * (CFC.sqrt Y⁻¹ * CFC.sqrt Y⁻¹) * X * CFC.sqrt Y⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg,
              CFC.sqrt_mul_sqrt_self Y⁻¹ hY.inv.posSemidef.nonneg]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hc := hS.inv.isHermitian.cfc_mul_eq_mul_cfc hM.isHermitian hinter (fun t : ℝ ↦ g t⁻¹)
  rw [cfc_posDef_inv_eq hS (fun t : ℝ ↦ g t⁻¹),
    show cfc (fun x : ℝ ↦ g x⁻¹⁻¹) S = cfc g S from cfc_congr fun _ _ ↦ by simp] at hc
  have hYM : CFC.sqrt Y * M = X * CFC.sqrt Y⁻¹ := by
    dsimp [M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sqrt_mul_sqrt_inv hY, Matrix.one_mul]
  rw [kuboAndoMean_def, kuboAndoMean_def]
  calc CFC.sqrt X * cfc g S * CFC.sqrt X
      = CFC.sqrt X * (cfc g S * W) * CFC.sqrt Y := by
          dsimp [W]
          calc CFC.sqrt X * cfc g S * CFC.sqrt X
              = CFC.sqrt X * cfc g S * CFC.sqrt X * (CFC.sqrt Y⁻¹ * CFC.sqrt Y) := by
                  rw [sqrt_inv_mul_sqrt hY, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt X * CFC.sqrt X) * CFC.sqrt Y⁻¹) * cfc (fun t : ℝ ↦ g t⁻¹) M * CFC.sqrt Y := by
          rw [hc]; simp only [W, Matrix.mul_assoc]
    _ = CFC.sqrt Y * (M * cfc (fun t : ℝ ↦ g t⁻¹) M) * CFC.sqrt Y := by
          rw [CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg, ← hYM]; simp only [Matrix.mul_assoc]
    _ = CFC.sqrt Y * cfc (transposeRepFun g) M * CFC.sqrt Y := by rw [hM.isHermitian.mul_cfc]; rfl

/-- Joint Loewner monotonicity of `kuboAndoMean g` on positive definite matrices. -/
theorem kuboAndoMean_mono {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X₁ X₂ Y₁ Y₂ : Matrix n n ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    kuboAndoMean g X₁ Y₁ ≤ kuboAndoMean g X₂ Y₂ := by
  have hright : ∀ {f : ℝ → ℝ} (hf : IsKuboAndoRepFun f) {P Q₁ Q₂ : Matrix n n ℂ},
      P.PosDef → Q₁.PosDef → Q₂.PosDef → Q₁ ≤ Q₂ →
      kuboAndoMean f P Q₁ ≤ kuboAndoMean f P Q₂ :=
    fun {f} hf {P Q₁ Q₂} hP hQ₁ hQ₂ hQ ↦
      conj_le_conj_hermitian (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
        (hf.cfc_mono (posDef_sqrt_inv_conj hP hQ₁) (posDef_sqrt_inv_conj hP hQ₂)
          (conj_le_conj_hermitian (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P⁻¹)).isHermitian hQ))
  refine (hright hg hX₁ hY₁ hY₂ hY).trans ?_
  rw [kuboAndoMean_eq_transpose g hX₁ hY₂, kuboAndoMean_eq_transpose g hX₂ hY₂]
  exact hright (isKuboAndoRepFun_transposeRepFun hg) hY₂ hX₁ hX₂ hX

/-- Strict right-argument monotonicity `(Y₂ - Y₁).PosDef → (kuboAndoMean g X Y₂ -
kuboAndoMean g X Y₁).PosDef` for non-constant `g`. -/
theorem posDef_kuboAndoMean_sub_right {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {X Y₁ Y₂ : Matrix n n ℂ}
    (hX : X.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) (hY : (Y₂ - Y₁).PosDef) :
    (kuboAndoMean g X Y₂ - kuboAndoMean g X Y₁).PosDef := by
  rw [kuboAndoMean_def, kuboAndoMean_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact posDef_conj_hermitian (by rw [CFC.sqrt_eq_rpow]; exact hX.rpow_posDef (1 / 2))
    (hg.posDef_cfc_sub_cfc hg_nc (posDef_sqrt_inv_conj hX hY₁)
      (posDef_sqrt_inv_conj hX hY₂) ((posDef_sub_iff_sqrt_inv_conj hX Y₁ Y₂).mp hY))

/-- Invertible congruence equivariance `Zᴴ * kuboAndoMean g X Y * Z =
kuboAndoMean g (Zᴴ * X * Z) (Zᴴ * Y * Z)` for `IsUnit Z`. -/
theorem conj_kuboAndoMean_of_isUnit (g : ℝ → ℝ) {X Y Z : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) (hZ : IsUnit Z) :
    Zᴴ * kuboAndoMean g X Y * Z = kuboAndoMean g (Zᴴ * X * Z) (Zᴴ * Y * Z) := by
  set X' : Matrix n n ℂ := Zᴴ * X * Z with hX'_def
  have hX' : X'.PosDef := hX.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hZ)
  let U : Matrix n n ℂ := CFC.sqrt X'⁻¹ * Zᴴ * CFC.sqrt X
  have hUH : Uᴴ = CFC.sqrt X * Z * CFC.sqrt X'⁻¹ := by
    simp [U, conjTranspose_mul, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X'⁻¹)).isHermitian.eq, Matrix.mul_assoc]
  have hUU' : U * Uᴴ = 1 := by
    rw [hUH]
    calc _ = CFC.sqrt X'⁻¹ * (Zᴴ * (CFC.sqrt X * CFC.sqrt X) * Z) * CFC.sqrt X'⁻¹ := by
            simp only [U, Matrix.mul_assoc]
      _ = 1 := by
            rw [CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg, ← hX'_def, sqrt_inv_conj_self hX']
  have hU'U : Uᴴ * U = 1 := mul_eq_one_comm.mp hUU'
  have hS : U * (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹) * Uᴴ =
      CFC.sqrt X'⁻¹ * (Zᴴ * Y * Z) * CFC.sqrt X'⁻¹ := by
    rw [hUH]; dsimp [U]
    calc _ = CFC.sqrt X'⁻¹ * Zᴴ * ((CFC.sqrt X * CFC.sqrt X⁻¹) * Y * (CFC.sqrt X⁻¹ * CFC.sqrt X)) *
            Z * CFC.sqrt X'⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [sqrt_mul_sqrt_inv hX, sqrt_inv_mul_sqrt hX, Matrix.one_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hcfc_U := cfc_unitary_conj (U := Uᴴ) (posDef_sqrt_inv_conj hX hY).isHermitian
    (by simpa using hUU') (by simpa using hU'U) g
  rw [conjTranspose_conjTranspose, hS] at hcfc_U
  rw [kuboAndoMean_def, kuboAndoMean_def]
  change Zᴴ * (CFC.sqrt X * cfc g (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹) * CFC.sqrt X) * Z =
    CFC.sqrt X' * cfc g (CFC.sqrt X'⁻¹ * (Zᴴ * Y * Z) * CFC.sqrt X'⁻¹) * CFC.sqrt X'
  rw [hcfc_U]
  have hleft : CFC.sqrt X' * U = Zᴴ * CFC.sqrt X := by
    simp only [U, ← Matrix.mul_assoc, sqrt_mul_sqrt_inv hX', Matrix.one_mul]
  have hright : Uᴴ * CFC.sqrt X' = CFC.sqrt X * Z := by
    rw [hUH, Matrix.mul_assoc, Matrix.mul_assoc, sqrt_inv_mul_sqrt hX', Matrix.mul_one]
  calc Zᴴ * (CFC.sqrt X * cfc g (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹) * CFC.sqrt X) * Z
      = (CFC.sqrt X' * U) * cfc g (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹) * (Uᴴ * CFC.sqrt X') := by
          rw [hleft, hright]; simp only [Matrix.mul_assoc]
    _ = CFC.sqrt X' * (U * cfc g (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹) * Uᴴ) * CFC.sqrt X' := by
          simp only [Matrix.mul_assoc]

/-- Positive scalar homogeneity `kuboAndoMean g (c • X) (c • Y) = c • kuboAndoMean g X Y` (`0 < c`).
-/
theorem kuboAndoMean_smul (g : ℝ → ℝ) {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {c : ℝ} (hc : 0 < c) :
    kuboAndoMean g (c • X) (c • Y) = c • kuboAndoMean g X Y := by
  let Z : Matrix n n ℂ := Real.sqrt c • 1
  have hZ : Z.PosDef := PosDef.one.smul (Real.sqrt_pos.mpr hc)
  have hconj : ∀ M : Matrix n n ℂ, Zᴴ * M * Z = c • M := fun M ↦ by
    rw [conjTranspose_real_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hc.le]
  have h := (conj_kuboAndoMean_of_isUnit g hX hY hZ.isUnit).symm
  rwa [hconj, hconj, hconj] at h

/-- Invertible congruence equality `Z * kuboAndoMean g X Y * Z =
kuboAndoMean g (Z * X * Z) (Z * Y * Z)` when `Z.PosDef`. -/
theorem mul_kuboAndoMean_mul_eq_of_posDef (g : ℝ → ℝ) {X Y Z : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) (hZ : Z.PosDef) :
    Z * kuboAndoMean g X Y * Z = kuboAndoMean g (Z * X * Z) (Z * Y * Z) := by
  have h := conj_kuboAndoMean_of_isUnit g hX hY hZ.isUnit
  rwa [hZ.isHermitian.eq] at h

/-- Adjoint inversion law `(kuboAndoMean g X Y)⁻¹ = kuboAndoMean (adjointRepFun g) X⁻¹ Y⁻¹` for
`IsKuboAndoRepFun g` and positive definite `X, Y`. -/
theorem kuboAndoMean_inv {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (kuboAndoMean g X Y)⁻¹ = kuboAndoMean (adjointRepFun g) X⁻¹ Y⁻¹ := by
  set S : Matrix n n ℂ := CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹
  have hS : S.PosDef := posDef_sqrt_inv_conj hX hY
  have hXii := Matrix.nonsing_inv_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit)
  have hadj_S : cfc (adjointRepFun g) S⁻¹ = (cfc g S)⁻¹ := by
    rw [cfc_posDef_inv_eq hS (adjointRepFun g), inv_cfc_eq_cfc_inv hS (fun _ hx ↦ hg.pos hx)]
    exact cfc_congr fun t _ ↦ by simp [adjointRepFun_apply, inv_inv]
  rw [kuboAndoMean_def, kuboAndoMean_def, hXii, ← inv_sqrt_inv_conj hX hY, hadj_S]
  apply Matrix.inv_eq_right_inv
  have hcfc_pd := posDef_cfc_of_pos hS (fun _ hx ↦ hg.pos hx)
  have hcfc_inv :=
    Matrix.mul_nonsing_inv (cfc g S) ((Matrix.isUnit_iff_isUnit_det _).mp hcfc_pd.isUnit)
  calc _ = CFC.sqrt X * (cfc g S * ((CFC.sqrt X * CFC.sqrt X⁻¹) * (cfc g S)⁻¹)) * CFC.sqrt X⁻¹ := by
          simp only [S, Matrix.mul_assoc]
    _ = 1 := by rw [sqrt_mul_sqrt_inv hX, Matrix.one_mul, hcfc_inv, Matrix.mul_one,
          sqrt_mul_sqrt_inv hX]

/-- Borel measurability of matrix inversion on `Matrix n n ℂ`. -/
theorem measurable_matrix_inv : Measurable (fun M : Matrix n n ℂ ↦ M⁻¹) := by
  have heq : (fun M : Matrix n n ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext1 M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

/-- Joint continuity of `kuboAndoMean g` on `{P | P.1.PosDef ∧ P.2.PosDef}`. -/
theorem continuousOn_kuboAndoMean {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    ContinuousOn (fun P : Matrix n n ℂ × Matrix n n ℂ ↦ kuboAndoMean g P.1 P.2)
      {P | P.1.PosDef ∧ P.2.PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  let dom : Set (Matrix n n ℂ × Matrix n n ℂ) := {P | P.1.PosDef ∧ P.2.PosDef}
  have hsqrt : ContinuousOn (CFC.sqrt : Matrix n n ℂ → Matrix n n ℂ) {M | M.PosDef} :=
    (contDiffOn_sqrt (n := n) (𝕜 := ℂ) (k := 1)).continuousOn
  have hinv : ContinuousOn (fun M : Matrix n n ℂ ↦ M⁻¹) {M | M.PosDef} := fun M hM ↦
    (continuousAt_id.matrix_inv fun h0 ↦ by
      have hp := (RCLike.pos_iff.mp hM.det_pos).1
      change M.det = 0 at h0; rw [h0] at hp; exact lt_irrefl 0 hp).continuousWithinAt
  have hsqrt_fst : ContinuousOn (fun P : Matrix n n ℂ × Matrix n n ℂ ↦ CFC.sqrt P.1) dom :=
    hsqrt.comp continuous_fst.continuousOn fun _ hP ↦ hP.1
  have hsqrt_inv : ContinuousOn (fun P : Matrix n n ℂ × Matrix n n ℂ ↦ CFC.sqrt P.1⁻¹) dom :=
    hsqrt.comp (hinv.comp continuous_fst.continuousOn fun _ hP ↦ hP.1) fun _ hP ↦ hP.1.inv
  have hcfc_sand : ContinuousOn
      (fun P : Matrix n n ℂ × Matrix n n ℂ ↦ cfc g (CFC.sqrt P.1⁻¹ * P.2 * CFC.sqrt P.1⁻¹)) dom :=
    hg.continuousOn_cfc.comp ((hsqrt_inv.mul continuous_snd.continuousOn).mul hsqrt_inv)
      fun _ hP ↦ posDef_sqrt_inv_conj hP.1 hP.2
  exact (hsqrt_fst.mul hcfc_sand).mul hsqrt_fst

/-- Borel measurability of the positive-definite-guarded `kuboAndoMean g`. -/
theorem measurable_kuboAndoMean_ite {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) :
    Measurable (fun P : Matrix n n ℂ × Matrix n n ℂ ↦
      @ite _ (P.1.PosDef ∧ P.2.PosDef) (Classical.propDecidable _)
        (kuboAndoMean g P.1 P.2) 1) := by
  classical
  convert (continuousOn_kuboAndoMean (n := n) hg).measurable_piecewise
    (continuousOn_const (c := (1 : Matrix n n ℂ)))
    ((measurableSet_posDef.preimage measurable_fst).inter
      (measurableSet_posDef.preimage measurable_snd)) using 1
  ext1 P; simp [Set.piecewise]

/-- Canonical Kubo–Ando monotone continuity extension of `kuboAndoMean g` to positive
semidefinite matrices:
$\lim_{\varepsilon \downarrow 0} (X + \varepsilon I) \sigma_g (Y + \varepsilon I)$. -/
@[nolint defsWithUnderscore] def kuboAndoMeanPSD (g : ℝ → ℝ) (X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ kuboAndoMean g (X + ε • 1) (Y + ε • 1)

lemma kuboAndoMeanPSD_def (g : ℝ → ℝ) (X Y : Matrix n n ℂ) : kuboAndoMeanPSD g X Y =
    Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ kuboAndoMean g (X + ε • 1) (Y + ε • 1) := by rfl

omit [Fintype n] in
private lemma posDef_add_pos_smul_one {X : Matrix n n ℂ} (hX : X.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) : (X + ε • (1 : Matrix n n ℂ)).PosDef := by
  rw [add_comm]; exact (PosDef.one.smul hε).add_posSemidef hX

omit [Fintype n] in
private lemma add_smul_one_le_add_smul_one {X : Matrix n n ℂ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    X + ε₁ • (1 : Matrix n n ℂ) ≤ X + ε₂ • (1 : Matrix n n ℂ) := Matrix.le_iff.mpr <|
  (show (X + ε₂ • (1 : Matrix n n ℂ)) - (X + ε₁ • (1 : Matrix n n ℂ)) = (ε₂ - ε₁) • 1 by
    rw [sub_smul]; abel) ▸ PosDef.one.posSemidef.smul (sub_nonneg.mpr hε)

private lemma tendsto_nhdsGT_of_monotoneOn_nonneg {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Ioi 0)) (hnn : ∀ ε > 0, 0 ≤ φ ε) :
    ∃ L : ℝ, Tendsto φ (𝓝[>] 0) (𝓝 L) := by
  let L : ℝ := sInf (φ '' Ioi 0)
  have hBdd : BddBelow (φ '' Ioi 0) := ⟨0, by rintro _ ⟨ε, hε, rfl⟩; exact hnn ε hε⟩
  have hne : (φ '' Ioi 0).Nonempty := ⟨φ 1, 1, zero_lt_one, rfl⟩
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun η hη ↦ ?_⟩
  obtain ⟨_, ⟨ε₀, hε₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hη)
  refine ⟨ε₀, hε₀, fun ε hε hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
  have := csInf_le hBdd ⟨ε, hε, rfl⟩; have := hmono hε hε₀ hdist.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma re_im_entry_from_quadForm {M : Matrix n n ℂ} (hM : M.IsHermitian) (i j : n) :
    let e : n → n → ℂ := fun k ↦ Pi.single k 1
    (M i j).re = (RCLike.re (star (e i + e j) ⬝ᵥ M *ᵥ (e i + e j)) -
        RCLike.re (star (e i) ⬝ᵥ M *ᵥ e i) - RCLike.re (star (e j) ⬝ᵥ M *ᵥ e j)) / 2 ∧
      (M i j).im = (RCLike.re (star (e i) ⬝ᵥ M *ᵥ e i) + RCLike.re (star (e j) ⬝ᵥ M *ᵥ e j) -
        RCLike.re (star (e i + Complex.I • e j) ⬝ᵥ M *ᵥ (e i + Complex.I • e j))) / 2 := by
  intro e
  have hsingle : ∀ a b : n, star (e a) ⬝ᵥ M *ᵥ e b = M a b := fun a b ↦ by
    rw [dotProduct]
    refine (Finset.sum_eq_single a (fun x _ hx ↦ by simp [e, Pi.single_eq_of_ne hx])
      (fun h ↦ absurd (Finset.mem_univ a) h)).trans (by simp [e])
  have hji : M j i = star (M i j) := (congrFun (congrFun hM.eq j) i).symm
  have hs : star (e i + Complex.I • e j) = star (e i) + (-Complex.I) • star (e j) := by ext k; simp
  constructor
  · rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsingle, hsingle, hsingle, hsingle]; simp [Complex.add_re, hji]; ring
  · rw [hs, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      hsingle, hsingle, hsingle, hsingle]; simp [Complex.add_re, Complex.mul_re, hji]; ring

/-- Monotone continuity convergence of `ε ↦ kuboAndoMean g (X + ε • 1) (Y + ε • 1)` as `ε → 0⁺`
for any `IsKuboAndoRepFun g` and positive semidefinite `X, Y`. -/
theorem tendsto_kuboAndoMean_add_smul_one {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ kuboAndoMean g (X + ε • 1) (Y + ε • 1))
      (𝓝[>] 0) (𝓝 (kuboAndoMeanPSD g X Y)) := by
  let f : ℝ → Matrix n n ℂ := fun ε ↦ kuboAndoMean g (X + ε • 1) (Y + ε • 1)
  have hf_pd : ∀ {ε : ℝ}, 0 < ε → (f ε).PosDef := fun {ε} hε ↦
    kuboAndoMean_posDef hg (posDef_add_pos_smul_one hX hε) (posDef_add_pos_smul_one hY hε)
  have hf_mono : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → f ε₁ ≤ f ε₂ := fun hε₁ hle ↦
    kuboAndoMean_mono hg (posDef_add_pos_smul_one hX hε₁)
      (posDef_add_pos_smul_one hX (hε₁.trans_le hle)) (posDef_add_pos_smul_one hY hε₁)
      (posDef_add_pos_smul_one hY (hε₁.trans_le hle))
      (add_smul_one_le_add_smul_one hle) (add_smul_one_le_add_smul_one hle)
  have hquad_lim : ∀ v : n → ℂ, ∃ L : ℝ,
      Tendsto (fun ε : ℝ ↦ RCLike.re (star v ⬝ᵥ f ε *ᵥ v)) (𝓝[>] 0) (𝓝 L) := fun v ↦
    tendsto_nhdsGT_of_monotoneOn_nonneg (fun ε₁ hε₁ ε₂ _ hle ↦ by
      simpa [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] using
        (Matrix.le_iff.mp (hf_mono hε₁ hle)).re_dotProduct_nonneg v)
      fun ε hε ↦ (hf_pd hε).posSemidef.re_dotProduct_nonneg v
  let e : n → n → ℂ := fun k ↦ Pi.single k 1
  have hentry : ∀ i j : n, ∃ z : ℂ, Tendsto (fun ε : ℝ ↦ f ε i j) (𝓝[>] 0) (𝓝 z) := fun i j ↦ by
    obtain ⟨Lii, hLii⟩ := hquad_lim (e i); obtain ⟨Ljj, hLjj⟩ := hquad_lim (e j)
    obtain ⟨Ls, hLs⟩ := hquad_lim (e i + e j); obtain ⟨Li, hLi⟩ := hquad_lim (e i + Complex.I • e j)
    have hre : Tendsto (fun ε : ℝ ↦ (f ε i j).re) (𝓝[>] 0) (𝓝 ((Ls - Lii - Ljj) / 2)) :=
      (((hLs.sub hLii).sub hLjj).div_const 2).congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦
        (re_im_entry_from_quadForm (hf_pd hε).isHermitian i j).1.symm)
    have him : Tendsto (fun ε : ℝ ↦ (f ε i j).im) (𝓝[>] 0) (𝓝 ((Lii + Ljj - Li) / 2)) :=
      (((hLii.add hLjj).sub hLi).div_const 2).congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦
        (re_im_entry_from_quadForm (hf_pd hε).isHermitian i j).2.symm)
    refine ⟨((Ls - Lii - Ljj) / 2 : ℝ) + ((Lii + Ljj - Li) / 2 : ℝ) * Complex.I, ?_⟩
    exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul
        (tendsto_const_nhds (x := Complex.I))))).congr fun ε ↦ by simp [Complex.re_add_im]
  choose L hL using hentry
  have hL_tendsto : Tendsto f (𝓝[>] 0) (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hL i j
  rw [kuboAndoMeanPSD_def, hL_tendsto.limUnder_eq]; exact hL_tendsto

omit [Fintype n] in
private lemma tendsto_add_smul_one {A : Matrix n n ℂ} :
    Tendsto (fun ε : ℝ ↦ A + ε • (1 : Matrix n n ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
  have hc : Continuous fun ε : ℝ ↦ A + ε • (1 : Matrix n n ℂ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_of_tendsto {f : ℝ → Matrix n n ℂ} {L : Matrix n n ℂ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, (f ε).IsHermitian) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    L.IsHermitian := by
  have hcont : Tendsto (fun ε ↦ (f ε)ᴴ) (𝓝[>] 0) (𝓝 Lᴴ) :=
    continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique (hcont.congr' (hf.mono fun _ hε ↦ hε.eq)) hlim

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_of_tendsto {n : Type*} [Finite n] {f : ℝ → Matrix n n ℂ}
    {L : Matrix n n ℂ} (hf : ∀ᶠ ε in 𝓝[>] 0, (f ε).PosSemidef) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    L.PosSemidef := by
  cases nonempty_fintype n
  have hLH := isHermitian_of_tendsto (hf.mono fun _ h ↦ h.isHermitian) hlim
  refine PosSemidef.of_dotProduct_mulVec_nonneg hLH fun v ↦ ?_
  have hquad : Tendsto (fun ε ↦ RCLike.re (star v ⬝ᵥ f ε *ᵥ v)) (𝓝[>] 0)
      (𝓝 (RCLike.re (star v ⬝ᵥ L *ᵥ v))) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((continuous_const.dotProduct continuous_id).continuousAt.tendsto.comp
        ((continuous_id.matrix_mulVec continuous_const).continuousAt.tendsto.comp hlim))
  exact RCLike.nonneg_iff.mpr ⟨ge_of_tendsto hquad (hf.mono fun _ hε ↦ hε.re_dotProduct_nonneg v),
    hLH.im_star_dotProduct_mulVec_self v⟩

omit [Fintype n] [DecidableEq n] in
private lemma le_of_tendsto_le {n : Type*} [Finite n] {f g : ℝ → Matrix n n ℂ}
    {A B : Matrix n n ℂ} (hfg : ∀ᶠ ε in 𝓝[>] 0, f ε ≤ g ε)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 A)) (hg : Tendsto g (𝓝[>] 0) (𝓝 B)) : A ≤ B :=
  Matrix.le_iff.mpr (posSemidef_of_tendsto (hfg.mono fun _ h ↦ Matrix.le_iff.mp h) (hg.sub hf))

/-- On positive definite matrices, `kuboAndoMeanPSD` agrees with `kuboAndoMean`. -/
theorem kuboAndoMeanPSD_eq_kuboAndoMean {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    kuboAndoMeanPSD g X Y = kuboAndoMean g X Y := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact Subsingleton.elim _ _
  have hlim := tendsto_kuboAndoMean_add_smul_one hg hX.posSemidef hY.posSemidef
  have hle_lo : kuboAndoMean g X Y ≤ kuboAndoMeanPSD g X Y :=
    le_of_tendsto_le (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
      have h1 : ∀ A : Matrix n n ℂ, A ≤ A + ε • (1 : Matrix n n ℂ) := fun A ↦
        Matrix.le_iff.mpr (by simpa using PosDef.one.posSemidef.smul hε.le)
      exact kuboAndoMean_mono hg hX (posDef_add_pos_smul_one hX.posSemidef hε) hY
        (posDef_add_pos_smul_one hY.posSemidef hε) (h1 X) (h1 Y)) tendsto_const_nhds hlim
  let c : ℝ := min (eigMin X) (eigMin Y)
  have hc : 0 < c := lt_min (eigMin_pos hX) (eigMin_pos hY)
  have hle_smul : ∀ {A : Matrix n n ℂ} {ε : ℝ}, 0 < ε → A.PosDef → c ≤ eigMin A →
      A + ε • (1 : Matrix n n ℂ) ≤ (1 + ε / c) • A := fun {A ε} hε hA hcA ↦ by
    have hcA' := (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact PosDef.one.posSemidef.smul (sub_nonneg.mpr hcA))).trans
      (eigMin_smul_one_le hA.isHermitian)
    exact Matrix.le_iff.mpr <| (show (1 + ε / c) • A - (A + ε • (1 : Matrix n n ℂ)) =
      (ε / c) • (A - c • 1) by rw [add_smul, one_smul, smul_sub, smul_smul,
        div_mul_cancel₀ _ hc.ne']; abel) ▸ (Matrix.le_iff.mp hcA').smul (div_nonneg hε.le hc.le)
  have hlim_smul : Tendsto (fun ε : ℝ ↦ (1 + ε / c) • kuboAndoMean g X Y) (𝓝[>] (0 : ℝ))
      (𝓝 (kuboAndoMean g X Y)) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      (1 + ε / c) • kuboAndoMean g X Y).tendsto 0).mono_left nhdsWithin_le_nhds
  have hle_hi : kuboAndoMeanPSD g X Y ≤ kuboAndoMean g X Y :=
    le_of_tendsto_le (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
      have h1ec : 0 < 1 + ε / c := by positivity
      exact (kuboAndoMean_mono hg (posDef_add_pos_smul_one hX.posSemidef hε) (hX.smul h1ec)
        (posDef_add_pos_smul_one hY.posSemidef hε) (hY.smul h1ec)
        (hle_smul hε hX (min_le_left _ _)) (hle_smul hε hY (min_le_right _ _))).trans_eq
        (kuboAndoMean_smul g hX hY h1ec)) hlim hlim_smul
  exact le_antisymm hle_hi hle_lo

/-- Positive semidefiniteness of `kuboAndoMeanPSD g X Y` for positive semidefinite `X, Y`. -/
theorem kuboAndoMeanPSD_posSemidef {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (kuboAndoMeanPSD g X Y).PosSemidef :=
  posSemidef_of_tendsto (eventually_nhdsWithin_of_forall fun _ hε ↦
    (kuboAndoMean_posDef hg (posDef_add_pos_smul_one hX hε)
      (posDef_add_pos_smul_one hY hε)).posSemidef)
    (tendsto_kuboAndoMean_add_smul_one hg hX hY)

/-- Joint Loewner monotonicity of `kuboAndoMeanPSD g` on positive semidefinite matrices. -/
theorem kuboAndoMeanPSD_mono {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X₁ X₂ Y₁ Y₂ : Matrix n n ℂ}
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef) (hY₁ : Y₁.PosSemidef) (hY₂ : Y₂.PosSemidef)
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    kuboAndoMeanPSD g X₁ Y₁ ≤ kuboAndoMeanPSD g X₂ Y₂ := by
  have h1 := tendsto_kuboAndoMean_add_smul_one hg hX₁ hY₁
  have h2 := tendsto_kuboAndoMean_add_smul_one hg hX₂ hY₂
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      kuboAndoMean g (X₁ + ε • 1) (Y₁ + ε • 1) ≤ kuboAndoMean g (X₂ + ε • 1) (Y₂ + ε • 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hXε : X₁ + ε • (1 : Matrix n n ℂ) ≤ X₂ + ε • (1 : Matrix n n ℂ) :=
      Matrix.le_iff.mpr (by simpa [add_sub_add_right_eq_sub] using Matrix.le_iff.mp hX)
    have hYε : Y₁ + ε • (1 : Matrix n n ℂ) ≤ Y₂ + ε • (1 : Matrix n n ℂ) :=
      Matrix.le_iff.mpr (by simpa [add_sub_add_right_eq_sub] using Matrix.le_iff.mp hY)
    exact kuboAndoMean_mono hg (posDef_add_pos_smul_one hX₁ hε) (posDef_add_pos_smul_one hX₂ hε)
      (posDef_add_pos_smul_one hY₁ hε) (posDef_add_pos_smul_one hY₂ hε) hXε hYε
  exact le_of_tendsto_le hle h1 h2

/-- Idempotence `kuboAndoMeanPSD g X X = X` on positive semidefinite matrices. -/
@[simp, grind =] theorem kuboAndoMeanPSD_self {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : kuboAndoMeanPSD g X X = X := by
  have hlim : Tendsto (fun ε : ℝ ↦ kuboAndoMean g (X + ε • 1) (X + ε • 1)) (𝓝[>] 0) (𝓝 X) :=
    tendsto_add_smul_one.congr' (eventually_nhdsWithin_of_forall fun _ hε ↦
      (kuboAndoMean_self hg (posDef_add_pos_smul_one hX hε)).symm)
  exact tendsto_nhds_unique (tendsto_kuboAndoMean_add_smul_one hg hX hX) hlim

omit [Fintype n] [DecidableEq n] in
private lemma eventually_le_add_smul_one_of_tendsto {n : Type*} [Finite n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {A : Matrix n n ℂ} (hH : ∀ᶠ ε in 𝓝[>] 0, (M ε - A).IsHermitian)
    (hlim : Tendsto M (𝓝[>] 0) (𝓝 A)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0, M ε ≤ A + δ • (1 : Matrix n n ℂ) := by
  cases nonempty_fintype n
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact Eventually.of_forall fun _ ↦ le_of_eq (Subsingleton.elim _ _)
  have h0 : Tendsto (fun ε : ℝ ↦ M ε - A) (𝓝[>] 0) (𝓝 0) := by
    simpa using hlim.sub (tendsto_const_nhds (x := A))
  have heig : Tendsto (fun ε : ℝ ↦ eigMax (M ε - A)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (continuousOn_eigMax_isHermitian (n := n) (𝕜 := ℂ) 0 isHermitian_zero).tendsto
    rw [eigMax_zero] at hc
    exact hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hH)
  filter_upwards [hH, heig.eventually_lt_const hδ] with ε hεH hε_lt
  have hle : M ε - A ≤ δ • (1 : Matrix n n ℂ) :=
    (le_eigMax_smul_one hεH).trans (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact PosDef.one.posSemidef.smul (sub_nonneg.mpr hε_lt.le)))
  rw [Matrix.le_iff] at hle ⊢; convert hle using 1; abel

omit [DecidableEq n] in
private lemma posSemidef_conj_of_posSemidef {X Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hZ : Z.PosSemidef) : (Z * X * Z).PosSemidef := by
  rw [show Z * X * Z = Z * X * Zᴴ by rw [hZ.isHermitian.eq]]
  exact hX.mul_mul_conjTranspose_same Z

/-- Positive semidefinite transformer inequality on the Kubo–Ando extension: for every
`IsKuboAndoRepFun g` and arbitrary positive semidefinite matrices `X, Y, Z` (including singular
`Z`), `Z * kuboAndoMeanPSD g X Y * Z ≤ kuboAndoMeanPSD g (Z * X * Z) (Z * Y * Z)`. -/
theorem mul_kuboAndoMeanPSD_mul_le {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {X Y Z : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (hZ : Z.PosSemidef) :
    Z * kuboAndoMeanPSD g X Y * Z ≤ kuboAndoMeanPSD g (Z * X * Z) (Z * Y * Z) := by
  have hZXZ_psd := posSemidef_conj_of_posSemidef hX hZ
  have hZYZ_psd := posSemidef_conj_of_posSemidef hY hZ
  have hLHS_lim : Tendsto (fun ε : ℝ ↦
      (Z + ε • 1) * kuboAndoMean g (X + ε • 1) (Y + ε • 1) * (Z + ε • 1)) (𝓝[>] 0)
      (𝓝 (Z * kuboAndoMeanPSD g X Y * Z)) :=
    (tendsto_add_smul_one.mul (tendsto_kuboAndoMean_add_smul_one hg hX hY)).mul tendsto_add_smul_one
  have hH : ∀ {M : Matrix n n ℂ}, M.PosSemidef → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((Z + ε • 1) * (M + ε • 1) * (Z + ε • 1) - Z * M * Z).IsHermitian := fun hM ↦
    Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (posSemidef_conj_of_posSemidef
      (posDef_add_pos_smul_one hM hε).posSemidef
      (posDef_add_pos_smul_one hZ hε).posSemidef).isHermitian.sub
      (posSemidef_conj_of_posSemidef hM hZ).isHermitian
  have h_delta : ∀ δ : ℝ, 0 < δ → Z * kuboAndoMeanPSD g X Y * Z ≤
      kuboAndoMean g (Z * X * Z + δ • 1) (Z * Y * Z + δ • 1) := fun δ hδ ↦ by
    have hlim_prod : ∀ {M : Matrix n n ℂ},
        Tendsto (fun ε : ℝ ↦ (Z + ε • 1) * (M + ε • 1) * (Z + ε • 1)) (𝓝[>] 0) (𝓝 (Z * M * Z)) :=
      fun {M} ↦ ((tendsto_add_smul_one (A := Z)).mul (tendsto_add_smul_one (A := M))).mul
        (tendsto_add_smul_one (A := Z))
    have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (Z + ε • 1) * kuboAndoMean g (X + ε • 1) (Y + ε • 1) * (Z + ε • 1) ≤
          kuboAndoMean g (Z * X * Z + δ • 1) (Z * Y * Z + δ • 1) := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_le_add_smul_one_of_tendsto (hH hX) (hlim_prod (M := X)) hδ,
        eventually_le_add_smul_one_of_tendsto (hH hY) (hlim_prod (M := Y)) hδ] with ε hε hleX hleY
      have hZε := posDef_add_pos_smul_one hZ hε
      rw [mul_kuboAndoMean_mul_eq_of_posDef g (posDef_add_pos_smul_one hX hε)
        (posDef_add_pos_smul_one hY hε) hZε]
      exact kuboAndoMean_mono hg (posDef_conj_hermitian hZε (posDef_add_pos_smul_one hX hε))
        (posDef_add_pos_smul_one hZXZ_psd hδ)
        (posDef_conj_hermitian hZε (posDef_add_pos_smul_one hY hε))
        (posDef_add_pos_smul_one hZYZ_psd hδ) hleX hleY
    exact le_of_tendsto_le hle_ev hLHS_lim
      (tendsto_const_nhds (x := kuboAndoMean g (Z * X * Z + δ • 1) (Z * Y * Z + δ • 1)))
  refine le_of_tendsto_le (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ h_delta δ hδ)
    (tendsto_const_nhds (x := Z * kuboAndoMeanPSD g X Y * Z))
    (tendsto_kuboAndoMean_add_smul_one hg hZXZ_psd hZYZ_psd)

/-- Positive semidefinite transformer inequality `Z * kuboAndoMean g X Y * Z ≤
kuboAndoMeanPSD g (Z * X * Z) (Z * Y * Z)` for positive definite `X, Y` and arbitrary positive
semidefinite `Z` (including singular `Z`). -/
theorem mul_kuboAndoMean_mul_le {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) {X Y Z : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) (hZ : Z.PosSemidef) :
    Z * kuboAndoMean g X Y * Z ≤ kuboAndoMeanPSD g (Z * X * Z) (Z * Y * Z) := by
  rw [← kuboAndoMeanPSD_eq_kuboAndoMean hg hX hY]
  exact mul_kuboAndoMeanPSD_mul_le hg hX.posSemidef hY.posSemidef hZ

/-- Concrete `2 × 2` witness confirming strict PSD transformer inequality for singular `Z`. -/
theorem exists_strict_mul_kuboAndoMean_mul_lt_fin_two :
    ∃ (g : ℝ → ℝ) (X Y Z : Matrix (Fin 2) (Fin 2) ℂ),
      IsKuboAndoRepFun g ∧ X.PosDef ∧ Y.PosDef ∧ Z.PosSemidef ∧ ¬ Z.PosDef ∧
      Z * kuboAndoMean g X Y * Z ≤ kuboAndoMeanPSD g (Z * X * Z) (Z * Y * Z) ∧
      Z * kuboAndoMean g X Y * Z ≠ kuboAndoMeanPSD g (Z * X * Z) (Z * Y * Z) := by
  let g : ℝ → ℝ := fun t ↦ t ^ ((1 : ℝ) / 2)
  have hg : IsKuboAndoRepFun g := isKuboAndoRepFun_rpow ⟨by norm_num, by norm_num⟩
  let U : Matrix (Fin 2) (Fin 2) ℂ := (1 / 5 : ℂ) • Matrix.of ![![(3 : ℂ), 4], ![-4, 3]]
  have hUH : Uᴴ = (1 / 5 : ℂ) • Matrix.of ![![(3 : ℂ), -4], ![4, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  have hUUH : U * Uᴴ = 1 := by rw [hUH]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hUHU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUH
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 4]
  have hD_pd : D.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let Y : Matrix (Fin 2) (Fin 2) ℂ := U * D * Uᴴ
  have hY_pd : Y.PosDef := (show Y = (Uᴴ)ᴴ * D * Uᴴ by rw [conjTranspose_conjTranspose]) ▸
    hD_pd.conjTranspose_mul_mul_same fun x y hxy ↦ by
      calc x = U *ᵥ (Uᴴ *ᵥ x) := by rw [Matrix.mulVec_mulVec, hUUH, Matrix.one_mulVec]
        _ = y := by rw [hxy, Matrix.mulVec_mulVec, hUUH, Matrix.one_mulVec]
  let Z : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
  have hZ_psd : Z.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hZ_not_pd : ¬ Z.PosDef := fun hZ ↦ by
    have h1 := (RCLike.pos_iff.mp (hZ.dotProduct_mulVec_pos (x := ![(0 : ℂ), 1])
      (by intro h; have := congrFun h 1; simp at this))).1
    simp [Z, dotProduct, mulVec] at h1
  have hsqrt_Y : kuboAndoMean g 1 Y = U * diagonal ![(1 : ℂ), 2] * Uᴴ := by
    have hc : cfc g Y = U * cfc g D * Uᴴ := by
      simpa [conjTranspose_conjTranspose, Y] using cfc_unitary_conj (D := D) (U := Uᴴ)
        hD_pd.isHermitian (by simpa using hUUH) (by simpa using hUHU) g
    have hcfcD : cfc g D = diagonal ![(1 : ℂ), 2] := by
      rw [show D = diagonal ![((1 : ℝ) : ℂ), ((4 : ℝ) : ℂ)] by simp [D], cfc_diagonal_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [g]
      norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [kuboAndoMean_def, inv_one, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, hc, hcfcD]
  have hLHS00 : (Z * kuboAndoMean g 1 Y * Z) 0 0 = (41 / 25 : ℂ) := by
    rw [hsqrt_Y, hUH]; simp [Z, U, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hY00 : Y 0 0 = (73 / 25 : ℂ) := by dsimp [Y]; rw [hUH]; simp [D, U, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have hZXZ_eq : Z * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Z = diagonal ![((1 : ℝ) : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hZYZ_eq : Z * Y * Z = diagonal ![((73 / 25 : ℝ) : ℂ), 0] := by ext i j; fin_cases i <;>
    fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two, hY00]
  have hRHS00 : (kuboAndoMeanPSD g (Z * 1 * Z) (Z * Y * Z)) 0 0 = (Real.sqrt (73 / 25) : ℂ) := by
    have hlim00 := (continuous_apply 0).continuousAt.tendsto.comp
      ((continuous_apply 0).continuousAt.tendsto.comp (tendsto_kuboAndoMean_add_smul_one hg
        (posSemidef_conj_of_posSemidef PosDef.one.posSemidef hZ_psd)
        (posSemidef_conj_of_posSemidef hY_pd.posSemidef hZ_psd)))
    have heq_eps : ∀ ε : ℝ, 0 < ε → (kuboAndoMean g (Z * 1 * Z + ε • 1) (Z * Y * Z + ε • 1)) 0 0 =
        ((Real.sqrt ((1 + ε)⁻¹ * (73 / 25 + ε)) * (1 + ε) : ℝ) : ℂ) := fun ε hε ↦ by
      have hdiag : ∀ x : ℝ, diagonal ![(x : ℂ), 0] + ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![((x + ε : ℝ) : ℂ), ((ε : ℝ) : ℂ)] := fun x ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
      have hAinv : (diagonal ![((1 + ε : ℝ) : ℂ), ((ε : ℝ) : ℂ)])⁻¹ =
          diagonal ![(((1 + ε)⁻¹ : ℝ) : ℂ), ((ε⁻¹ : ℝ) : ℂ)] := Matrix.inv_eq_right_inv <| by
        have h1e : (1 + (ε : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + ε : ℝ) ≠ 0)
        have he0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h1e, mul_inv_cancel₀ he0]
      have hsqrt_diag : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → CFC.sqrt (diagonal ![(a : ℂ), (b : ℂ)]) =
          diagonal ![(Real.sqrt a : ℂ), (Real.sqrt b : ℂ)] := fun a b ha hb ↦ by
        rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real (PosSemidef.diagonal fun i ↦ by
          fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by assumption, rfl⟩).nonneg,
          cfc_diagonal_fin_two]; simp [Real.sqrt_eq_rpow]
      rw [kuboAndoMean_def, hZXZ_eq, hZYZ_eq, hdiag 1, hdiag (73 / 25), hAinv,
        hsqrt_diag (1 + ε) ε (by linarith) hε.le,
        hsqrt_diag (1 + ε)⁻¹ ε⁻¹ (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr hε.le)]
      have hdm : ∀ a b : ℝ, 0 < a → (Real.sqrt a)⁻¹ * b * (Real.sqrt a)⁻¹ = a⁻¹ * b := fun a b ha ↦
        by rw [mul_comm (Real.sqrt a)⁻¹, mul_assoc, ← mul_inv, Real.mul_self_sqrt ha.le, mul_comm]
      have h0c := congrArg ((↑) : ℝ → ℂ) (hdm (1 + ε) (73 / 25 + ε) (by linarith))
      push_cast at h0c
      have h1c := congrArg ((↑) : ℝ → ℂ) ((hdm ε ε hε).trans (inv_mul_cancel₀ hε.ne'))
      push_cast at h1c
      have hsand' : diagonal ![(Real.sqrt (1 + ε)⁻¹ : ℂ), (Real.sqrt ε⁻¹ : ℂ)] *
          diagonal ![((73 / 25 + ε : ℝ) : ℂ), ((ε : ℝ) : ℂ)] *
          diagonal ![(Real.sqrt (1 + ε)⁻¹ : ℂ), (Real.sqrt ε⁻¹ : ℂ)] =
          diagonal ![(((1 + ε)⁻¹ * (73 / 25 + ε) : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sqrt_inv, h0c, h1c]
      have h2c := congrArg ((↑) : ℝ → ℂ) <| show Real.sqrt (1 + ε) *
          ((1 + ε)⁻¹ * (73 / 25 + ε)) ^ (2⁻¹ : ℝ) * Real.sqrt (1 + ε) =
          Real.sqrt ((1 + ε)⁻¹ * (73 / 25 + ε)) * (1 + ε) by
        rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          mul_comm (Real.sqrt (1 + ε)), mul_assoc, Real.mul_self_sqrt (by linarith)]
      push_cast at h2c
      rw [hsand', cfc_diagonal_fin_two]; simp [g, Matrix.mul_apply, Fin.sum_univ_two, h2c]
    have hcont_rhs : Tendsto (fun ε : ℝ ↦
        ((Real.sqrt ((1 + ε)⁻¹ * (73 / 25 + ε)) * (1 + ε) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Real.sqrt (73 / 25) : ℂ)) := by
      convert (by fun_prop (disch := norm_num) : ContinuousAt (fun ε : ℝ ↦
        ((Real.sqrt ((1 + ε)⁻¹ * (73 / 25 + ε)) * (1 + ε) : ℝ) : ℂ))
        0).continuousWithinAt.tendsto using 2; simp
    exact tendsto_nhds_unique hlim00
      (hcont_rhs.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (heq_eps ε hε).symm))
  refine ⟨g, 1, Y, Z, hg, PosDef.one, hY_pd, hZ_psd, hZ_not_pd,
    mul_kuboAndoMean_mul_le hg PosDef.one hY_pd hZ_psd, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) heq
  rw [hLHS00, hRHS00] at h00
  have hsq := congrArg (· ^ 2) (by simpa using h00 : (41 / 25 : ℝ) = Real.sqrt (73 / 25))
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Coincidence of `kuboAndoMean (fun x ↦ x ^ q) X Y` with `weightedGeometricMean q X Y` on
positive definite matrices for every real exponent `q`. -/
theorem kuboAndoMean_rpow_eq_weightedGeometricMean {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) (q : ℝ) :
    kuboAndoMean (fun x : ℝ ↦ x ^ q) X Y = weightedGeometricMean q X Y := by
  have hsand := posDef_conj_hermitian (hX.rpow_posDef (-(1 / 2 : ℝ))) hY
  rw [kuboAndoMean_def, weightedGeometricMean_def, CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow,
    ← hX.rpow_neg, neg_div, CFC.rpow_eq_cfc_real hsand.posSemidef.nonneg]

end BivariateKuboAndoMean
end Papers.arxiv_2308_06478
