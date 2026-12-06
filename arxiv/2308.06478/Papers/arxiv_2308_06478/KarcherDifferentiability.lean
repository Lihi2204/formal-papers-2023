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

public import Papers.arxiv_2308_06478.KarcherMean
public import Papers.arxiv_2308_06478.PrederivativeImplicit

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference
import TauCeti.Analysis.SpecialFunctions.Exponential.Map
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity and Differentiability of Multivariate Karcher Means

Section 4 of Shih-Yu Chang,
*Tail bounds for Multivariate Random Tensor Means* (`arXiv:2308.06478v1`):
- Square-root representability: commuting case and sharp
  `Fin 2` counterexample showing no open neighborhood in $S_{\mathrm{PD}}$ satisfies it.
- Concrete Karcher map `karcherMap` / `karcherMapHerm`, joint $C^m$/analytic smoothness, and
  invertibility
  of $D_2 F_{\bm{w}}(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))$.

Concrete Lemmas 3–4, Theorem 2 (in operator norm and arbitrary definite unitarily invariant norms),
global $C^\infty$/analytic regularity, and RTT continuity follow in
`Papers/arxiv_2308_06478/KarcherRegularity.lean`.

## Formalization Notes
In Section 4 of `arXiv:2308.06478v1`, the assumption that
every distinct pair in an open neighborhood $D \subset S_{\mathrm{PD}}$ is square-root
representable fails for all $n \ge 2$ (`not_isSquareRootRepresentable_fin_two`,
`exists_not_isSquareRootRepresentable_in_open_nhds_fin_two`). Using the Fréchet derivative of
$F_{\bm{w}}$, Lemma 3, Lemma 4, and Theorem 2 hold unconditionally on $S_{\mathrm{PD}}$ (proved in
`Papers/arxiv_2308_06478/KarcherRegularity.lean`).
See `README.md#formalization-notes`.
-/
public section
noncomputable section
open Finset Filter Matrix MeasureTheory NormedSpace Set TauCeti Topology
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace MatrixOrder
namespace Papers.arxiv_2308_06478
open scoped Matrix.Norms.L2Operator

/-! ### Matrix Algebra, Square Root, and Logarithm Helpers -/
section Helpers

private lemma isHermitian_real_smul_add {n : Type*} {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (r : ℝ) (hB : B.IsHermitian) : (A + r • B).IsHermitian :=
  hA.add <| by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact isHermitian_iff_isSelfAdjoint.mpr
      (IsSelfAdjoint.smul (Complex.conj_ofReal r) (isHermitian_iff_isSelfAdjoint.mp hB))
private lemma selfAdjointPartL_coe_of_isHermitian {n : Type*} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) :
    ((selfAdjointPartL ℝ (Matrix n n ℂ) M : selfAdjoint _) : Matrix n n ℂ) = M :=
  congrArg Subtype.val ((isHermitian_iff_isSelfAdjoint.mp hM).selfAdjointPart_apply ℝ)
private lemma posDef_conj_hermitian' {n : Type*} [Fintype n] {C A : Matrix n n ℂ}
    (hC : C.PosDef) (hA : A.PosDef) : (C * A * C).PosDef := by
  classical
  exact (show C * A * C = Cᴴ * A * C by rw [hC.isHermitian.eq]) ▸
    hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC.isUnit)
private lemma hasDerivAt_matrix_mul {n : Type*} [Fintype n]
    {f g : ℝ → Matrix n n ℂ} {f' g' : Matrix n n ℂ} {t : ℝ} :
    HasDerivAt f f' t → HasDerivAt g g' t →
      HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  classical
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal; intro hf hg; exact hf.mul hg

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sqrt_inv_mul_sqrt' {X : Matrix n n ℂ} (hX : X.PosDef) :
    CFC.sqrt X⁻¹ * CFC.sqrt X = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, ← hX.rpow_neg, ← CFC.rpow_add hX.isUnit,
    neg_add_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]
private lemma inv_sqrt_inv_conj' {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)⁻¹ = CFC.sqrt X * Y⁻¹ * CFC.sqrt X :=
  Matrix.inv_eq_right_inv <| by
    have hYinv := Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt X⁻¹) (CFC.sqrt X), sqrt_inv_mul_sqrt' hX, Matrix.one_mul,
      ← Matrix.mul_assoc Y Y⁻¹, hYinv, Matrix.one_mul, sqrt_inv_mul_sqrt' hX]
private lemma cfc_posDef_inv_eq' {M : Matrix n n ℂ} (hM : M.PosDef) (f : ℝ → ℝ) :
    cfc f M⁻¹ = cfc (fun x ↦ f x⁻¹) M := by
  let u : (Matrix n n ℂ)ˣ := hM.isUnit.unit; have hu : (u : Matrix n n ℂ) = M := hM.isUnit.unit_spec
  have hinv : M⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) M := by
    rw [← (Matrix.inv_eq_right_inv (by rw [← hu, Units.mul_inv])).symm, ← hu]
    exact (cfc_inv_id (R := ℝ) u (hu ▸ hM.isHermitian.isSelfAdjoint)).symm
  rw [hinv, ← cfc_comp f (fun x : ℝ ↦ x⁻¹) M hM.isHermitian.isSelfAdjoint
    ((M.finite_real_spectrum.image _).continuousOn f) (M.finite_real_spectrum.continuousOn _)]; rfl
private lemma cfc_log_inv' {M : Matrix n n ℂ} (hM : M.PosDef) :
    cfc Real.log M⁻¹ = -cfc Real.log M := by
  rw [cfc_posDef_inv_eq' hM Real.log, ← neg_one_smul ℝ (cfc Real.log M),
    ← cfc_const_mul (-1) Real.log M (M.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by rw [Real.log_inv, neg_one_mul]
private lemma cfc_sqrt_one_eq : CFC.sqrt (1 : Matrix n n ℂ) = 1 := by
  simpa only [Matrix.mul_one] using
    CFC.sqrt_mul_self (1 : Matrix n n ℂ) (PosDef.one (n := n) (R := ℂ)).posSemidef.nonneg
private lemma cfc_real_log_isHermitian (M : Matrix n n ℂ) : (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)
private lemma exp_conj_unitary {U X : Matrix n n ℂ} (hUU' : U * Uᴴ = 1) (hU'U : Uᴴ * U = 1) :
    exp (U * X * Uᴴ) = U * exp X * Uᴴ := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let φ : Matrix n n ℂ →ₐ[ℝ] Matrix n n ℂ :=
    { toFun := fun M ↦ U * M * Uᴴ, map_one' := by simp [hUU'], map_zero' := by simp
      map_mul' := fun A B ↦ by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUU'] }
  exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) φ
    ((continuous_const.mul continuous_id).mul continuous_const) X (by
      rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).symm
private lemma unitary_conj_cfc_log {U B : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hB : B.PosDef) : U * cfc Real.log B * Uᴴ = cfc Real.log (U * B * Uᴴ) := by
  have hUU' : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  have hU'U : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1
  have hherm : (U * cfc Real.log B * Uᴴ).IsHermitian := by
    simpa [conjTranspose_conjTranspose] using
      isHermitian_conjTranspose_mul_mul Uᴴ (cfc_real_log_isHermitian B)
  rw [← show exp (U * cfc Real.log B * Uᴴ) = U * B * Uᴴ by
    rw [exp_conj_unitary hUU' hU'U, hB.exp_cfc_log], hherm.cfc_log_exp]
private lemma matrix_mul_inv_self_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : S * S⁻¹ = 1 :=
  Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
private lemma matrix_inv_mul_self_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : S⁻¹ * S = 1 :=
  Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
private lemma matrix_inv_inv_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : (S⁻¹)⁻¹ = S :=
  Matrix.nonsing_inv_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
private lemma matrix_mul_inv_rev_posDef {A B C : Matrix n n ℂ} :
    (A * B * C)⁻¹ = C⁻¹ * B⁻¹ * A⁻¹ := by
  rw [Matrix.mul_inv_rev (A * B) C, Matrix.mul_inv_rev A B, Matrix.mul_assoc]
private lemma contDiffOn_matrix_sqrt {m : ℕ∞ω} :
    ContDiffOn ℝ m (CFC.sqrt : Matrix n n ℂ → Matrix n n ℂ) {P : Matrix n n ℂ | P.PosDef} :=
  (Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℂ) (k := m)).restrict_scalars ℝ
private lemma contDiffOn_matrix_cfc_log {m : ℕ∞ω} :
    ContDiffOn ℝ m (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ) {P : Matrix n n ℂ | P.PosDef} :=
  (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℂ) (k := m)).restrict_scalars ℝ
private lemma contDiffOn_matrix_inv {m : ℕ∞ω} :
    ContDiffOn ℝ m (fun P : Matrix n n ℂ ↦ P⁻¹) {P : Matrix n n ℂ | P.PosDef} :=
  ((Matrix.contDiffOn_rpow (-1 : ℝ) (n := n) (𝕜 := ℂ) (k := m)).congr fun P hP ↦ by
    rw [hP.rpow_neg, CFC.rpow_one P⁻¹ hP.inv.posSemidef.nonneg]).restrict_scalars ℝ
private lemma differentiableAt_herm_of_contDiffOn {f : Matrix n n ℂ → Matrix n n ℂ}
    (hf : ContDiffOn ℝ 1 f {P : Matrix n n ℂ | P.PosDef})
    {X : selfAdjoint (Matrix n n ℂ)} (hX : (X : Matrix n n ℂ).PosDef) :
    DifferentiableAt ℝ (fun Z : selfAdjoint (Matrix n n ℂ) ↦ f (Z : Matrix n n ℂ)) X :=
  (((hf.comp (selfAdjoint.contDiff_subtype_val ℝ).contDiffOn fun _ hZ ↦ hZ).contDiffAt
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds hX)).differentiableAt one_ne_zero)

private lemma conj_eigenvectorUnitary_exp {L : Matrix n n ℂ} (hL : L.IsHermitian) :
    (hL.eigenvectorUnitary : Matrix n n ℂ)ᴴ * exp L * (hL.eigenvectorUnitary : Matrix n n ℂ) =
      diagonal (fun a ↦ (Real.exp (hL.eigenvalues a) : ℂ)) := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = hL.eigenvectorUnitary := ⟨_, rfl⟩
  have hU'U : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hL.eigenvectorUnitary
    rw [star_eq_conjTranspose, ← hU] at h; exact h
  have hUU' : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hL.eigenvectorUnitary
    rw [Unitary.coe_star, star_eq_conjTranspose, ← hU] at h; exact h
  have hφL : Uᴴ * L * U = diagonal (fun a ↦ (hL.eigenvalues a : ℂ)) := by
    have h0 := hL.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose,
      ← hU] at h0
    exact h0
  have hmap : exp (Uᴴ * L * U) = Uᴴ * exp L * U := by
    have h1 := exp_conj_unitary (U := Uᴴ) (X := L)
      (by simpa [conjTranspose_conjTranspose] using hU'U)
      (by simpa [conjTranspose_conjTranspose] using hUU')
    simpa [conjTranspose_conjTranspose] using h1
  rw [← hU, ← hmap, hφL, Matrix.exp_diagonal, Pi.exp_def]
  congr 1; ext a
  exact (congrFun Complex.exp_eq_exp_ℂ.symm _).trans (Complex.ofReal_exp _).symm

private lemma conj_eigenvectorUnitary_expFDeriv {L : Matrix n n ℂ} (hL : L.IsHermitian)
    (Z : Matrix n n ℂ) :
    (hL.eigenvectorUnitary : Matrix n n ℂ)ᴴ * TauCeti.expFDeriv ℂ L Z *
      (hL.eigenvectorUnitary : Matrix n n ℂ) =
      Matrix.of (fun a b ↦ ((dslope Real.exp (hL.eigenvalues a) (hL.eigenvalues b) : ℝ) : ℂ) *
        ((hL.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Z *
          (hL.eigenvectorUnitary : Matrix n n ℂ)) a b) := by
  have h0 := hL.expFDeriv_eigenbasis Z
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
    star_star, star_eq_conjTranspose] at h0
  exact h0

private lemma hasDerivAt_matrix_exp {g : ℝ → Matrix n n ℂ} {g' : Matrix n n ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ exp (g s)) (TauCeti.expFDeriv ℂ (g t) g') t := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  exact ((TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (g t)).restrictScalars ℝ).comp_hasDerivAt t hg

end Helpers

/-! ### Square-Root Representability and `Fin 2` Erratum -/

section SquareRootRepresentability

/-- **Square-root representability**:
$X' - X'' = (X'^{1/2} - X''^{1/2})(X'^{1/2} + X''^{1/2} + C)$ for some matrix $C$. -/
@[nolint defsWithUnderscore]
def IsSquareRootRepresentable {n : Type*} [Fintype n] [DecidableEq n]
    (X' X'' : Matrix n n ℂ) : Prop :=
  ∃ C : Matrix n n ℂ, X' - X'' = (CFC.sqrt X' - CFC.sqrt X'') * (CFC.sqrt X' + CFC.sqrt X'' + C)

/-- Definitional unfolding of `IsSquareRootRepresentable`. -/
lemma isSquareRootRepresentable_def {n : Type*} [Fintype n] [DecidableEq n]
    (X' X'' : Matrix n n ℂ) : IsSquareRootRepresentable X' X'' = ∃ C : Matrix n n ℂ,
      X' - X'' = (CFC.sqrt X' - CFC.sqrt X'') * (CFC.sqrt X' + CFC.sqrt X'' + C) := by
  unfold IsSquareRootRepresentable; rfl

/-- Characterization of `IsSquareRootRepresentable`. -/
theorem isSquareRootRepresentable_iff {n : Type*} [Fintype n] [DecidableEq n]
    (X' X'' : Matrix n n ℂ) : IsSquareRootRepresentable X' X'' ↔ ∃ C : Matrix n n ℂ,
      X' - X'' = (CFC.sqrt X' - CFC.sqrt X'') * (CFC.sqrt X' + CFC.sqrt X'' + C) :=
  (isSquareRootRepresentable_def X' X'').to_iff

/-- **Commuting remark**: if $X', X''$ are positive
definite and commute ($X' X'' = X'' X'$), then they are square-root representable with $C = 0$. -/
theorem isSquareRootRepresentable_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {X' X'' : Matrix n n ℂ} (hX' : X'.PosDef) (hX'' : X''.PosDef)
    (hcomm : X' * X'' = X'' * X') : IsSquareRootRepresentable X' X'' := by
  have hsqrt_comm : CFC.sqrt X' * CFC.sqrt X'' = CFC.sqrt X'' * CFC.sqrt X' := by
    rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hX'.posSemidef.nonneg,
      CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hX''.posSemidef.nonneg]
    exact (_root_.Commute.cfc_real (_root_.Commute.cfc_real hcomm _).symm _).symm.eq
  exact ⟨0, by rw [add_zero, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
    CFC.sqrt_mul_sqrt_self X' hX'.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self X'' hX''.posSemidef.nonneg, hsqrt_comm]; abel⟩

private lemma posDef_fin_two_of_hermitian_of_re_pos {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (h00 : 0 < RCLike.re (A 0 0))
    (hdet : 0 < RCLike.re (A 0 0) * RCLike.re (A 1 1) - Complex.normSq (A 0 1)) :
    A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
  simp only [RCLike.re_eq_complex_re] at h00 hdet
  have h10 : A 1 0 = star (A 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq 1) 0).symm
  have h00_im : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hA.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11_im : (A 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hA.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have hsq : (A 0 0).re * RCLike.re (star x ⬝ᵥ A *ᵥ x) =
      ((A 0 0).re * (x 0).re + (A 0 1 * x 1).re) ^ 2 +
        ((A 0 0).re * (x 0).im + (A 0 1 * x 1).im) ^ 2 +
        ((A 0 0).re * (A 1 1).re - Complex.normSq (A 0 1)) * Complex.normSq (x 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, h10,
      RCLike.re_eq_complex_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    nlinarith [h00_im, h11_im]
  have hprod_pos : 0 < (A 0 0).re * RCLike.re (star x ⬝ᵥ A *ᵥ x) := by
    rw [hsq]; by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
      simp only [hx1, Complex.normSq_zero, mul_zero, add_zero, Complex.zero_re, Complex.zero_im]
      rw [show ((A 0 0).re * (x 0).re) ^ 2 + ((A 0 0).re * (x 0).im) ^ 2 =
        (A 0 0).re ^ 2 * Complex.normSq (x 0) by simp only [Complex.normSq_apply]; ring]
      exact mul_pos (sq_pos_of_pos h00) (Complex.normSq_pos.mpr hx0)
    · have h1 : 0 ≤ ((A 0 0).re * (x 0).re + (A 0 1 * x 1).re) ^ 2 +
          ((A 0 0).re * (x 0).im + (A 0 1 * x 1).im) ^ 2 := by positivity
      have h2 : 0 < ((A 0 0).re * (A 1 1).re - Complex.normSq (A 0 1)) * Complex.normSq (x 1) := by
        simpa only [RCLike.re_eq_complex_re] using mul_pos hdet (Complex.normSq_pos.mpr hx1)
      linarith
  exact RCLike.pos_iff.mpr
    ⟨(mul_pos_iff_of_pos_left h00).mp hprod_pos, hA.im_star_dotProduct_mulVec_self x⟩

/-- **Sharp `2 × 2` counterexample to square-root representability**: there exist positive
definite $2 \times 2$ complex
matrices $X' \ne X''$ that are not square-root representable. -/
theorem not_isSquareRootRepresentable_fin_two :
    ∃ X' X'' : Matrix (Fin 2) (Fin 2) ℂ,
      X'.PosDef ∧ X''.PosDef ∧ X' ≠ X'' ∧ ¬ IsSquareRootRepresentable X' X'' := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 1]
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ : Fin 2 ↦ 1
  let S₂ : Matrix (Fin 2) (Fin 2) ℂ := S₁ - ((1 / 4 : ℝ) : ℂ) • J
  have hS₁_pd : S₁.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₂_herm : S₂.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [S₂, S₁, J]
  have hS₂_pd : S₂.PosDef := posDef_fin_two_of_hermitian_of_re_pos hS₂_herm
    (by simp [S₂, S₁, J]; norm_num) (by simp [S₂, S₁, J, Complex.normSq_apply]; norm_num)
  let X' := S₁ * S₁; let X'' := S₂ * S₂
  have hdet_S : (S₁ - S₂).det = 0 := by rw [Matrix.det_fin_two]; simp [S₂, S₁, J]
  have hdet_X : (X' - X'').det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [X', X'', S₂, S₁, J, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, diagonal_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨X', X'', by simpa [X'] using posDef_conj_hermitian' hS₁_pd PosDef.one,
    by simpa [X''] using posDef_conj_hermitian' hS₂_pd PosDef.one,
    fun heq ↦ hdet_X (by rw [heq, sub_self, det_zero]), fun ⟨C, hC⟩ ↦ ?_⟩
  rw [CFC.sqrt_mul_self S₁ hS₁_pd.posSemidef.nonneg,
    CFC.sqrt_mul_self S₂ hS₂_pd.posSemidef.nonneg] at hC
  have hdet_eq := congrArg Matrix.det hC
  rw [Matrix.det_mul, hdet_S, zero_mul] at hdet_eq; exact hdet_X hdet_eq

private lemma exists_not_isSquareRootRepresentable_nhds_of_ne_eigenvalues
    {X₁ : Matrix (Fin 2) (Fin 2) ℂ} (hX₁ : X₁.PosDef)
    (hS₁_pd : (CFC.sqrt X₁).PosDef)
    (heig_ne : hS₁_pd.isHermitian.eigenvalues 0 ≠ hS₁_pd.isHermitian.eigenvalues 1)
    {D : Set (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))}
    (hD_open : IsOpen D) (hX₁_D : (⟨X₁, isHermitian_iff_isSelfAdjoint.mp hX₁.isHermitian⟩ :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) ∈ D) :
    ∃ X' X'' : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      X' ∈ D ∧ X'' ∈ D ∧ X' ≠ X'' ∧ ¬ IsSquareRootRepresentable (X' : Matrix (Fin 2) (Fin 2) ℂ)
        (X'' : Matrix (Fin 2) (Fin 2) ℂ) := by
  let S₁ := CFC.sqrt X₁
  have hS₁_herm := hS₁_pd.isHermitian
  let U : Matrix (Fin 2) (Fin 2) ℂ := hS₁_herm.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hS₁_herm.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hS₁_herm.eigenvectorUnitary
  let μ := hS₁_herm.eigenvalues; let Λ : Matrix (Fin 2) (Fin 2) ℂ := diagonal (RCLike.ofReal ∘ μ)
  have hS₁_diag : Uᴴ * S₁ * U = Λ := by
    simpa [U, Λ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hS₁_herm.conjStarAlgAut_star_eigenvectorUnitary
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ : Fin 2 ↦ 1
  have hJ_herm : J.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  let St : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ S₁ + t • (U * J * Uᴴ)
  let Xt : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ St t * St t
  have hSt_herm : ∀ t : ℝ, (St t).IsHermitian := fun t ↦ isHermitian_real_smul_add hS₁_herm t
    (by simpa using isHermitian_conjTranspose_mul_mul Uᴴ hJ_herm)
  let St_sa : ℝ → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := fun t ↦
    ⟨St t, isHermitian_iff_isSelfAdjoint.mp (hSt_herm t)⟩
  let Xt_sa : ℝ → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := fun t ↦
    ⟨Xt t, isHermitian_iff_isSelfAdjoint.mp (by
      dsimp only [Xt]; rw [Matrix.IsHermitian, conjTranspose_mul, (hSt_herm t).eq])⟩
  have hSt_cont_raw : Continuous St :=
    Continuous.add continuous_const (continuous_id.smul continuous_const)
  have hSt_sa_cont : Continuous St_sa :=
    Continuous.subtype_mk hSt_cont_raw fun t ↦ isHermitian_iff_isSelfAdjoint.mp (hSt_herm t)
  have hXt_sa_cont : Continuous Xt_sa :=
    Continuous.subtype_mk (hSt_cont_raw.mul hSt_cont_raw) fun t ↦
      isHermitian_iff_isSelfAdjoint.mp (by
        rw [Matrix.IsHermitian, Pi.mul_apply, conjTranspose_mul, (hSt_herm t).eq])
  have hS_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (St t).PosDef :=
    hSt_sa_cont.continuousAt.preimage_mem_nhds
      (Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds (by
        rw [Set.mem_ofPred_eq, show (St_sa 0 : Matrix (Fin 2) (Fin 2) ℂ) = S₁ by simp [St_sa, St]]
        exact hS₁_pd))
  have hX_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Xt_sa t ∈ D :=
    hXt_sa_cont.continuousAt.preimage_mem_nhds
      (hD_open.mem_nhds (by
        have hXt0 : Xt_sa 0 = ⟨X₁, isHermitian_iff_isSelfAdjoint.mp hX₁.isHermitian⟩ := by
          ext; simp [Xt_sa, Xt, St, S₁, CFC.sqrt_mul_sqrt_self X₁ hX₁.posSemidef.nonneg]
        rwa [hXt0]))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hS_ev hX_ev)
  set t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ_pos
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ_pos
  have hdet_S : (St t - S₁).det = 0 := by
    rw [show St t - S₁ = (t : ℂ) • (U * J * Uᴴ) by
        dsimp only [St]; rw [add_sub_cancel_left, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl,
      Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
      show J.det = 0 by rw [Matrix.det_fin_two]; simp [J], mul_zero, zero_mul, mul_zero]
  have hconj_X : Uᴴ * (Xt t - X₁) * U = (Λ + (t : ℂ) • J) * (Λ + (t : ℂ) • J) - Λ * Λ := by
    have hSt_conj : Uᴴ * St t * U = Λ + (t : ℂ) • J := by
      dsimp only [St]; rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hS₁_diag,
        show Uᴴ * (U * J * Uᴴ) * U = (Uᴴ * U) * J * (Uᴴ * U) by simp only [Matrix.mul_assoc],
        hU'U, Matrix.one_mul, Matrix.mul_one]; rfl
    have hX₁_conj : Uᴴ * X₁ * U = Λ * Λ := by
      calc Uᴴ * X₁ * U = (Uᴴ * S₁ * U) * (Uᴴ * S₁ * U) := by
            rw [← CFC.sqrt_mul_sqrt_self X₁ hX₁.posSemidef.nonneg]; change Uᴴ * (S₁ * S₁) * U = _
            calc Uᴴ * (S₁ * S₁) * U = Uᴴ * S₁ * (U * Uᴴ) * S₁ * U := by
                  rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = (Uᴴ * S₁ * U) * (Uᴴ * S₁ * U) := by simp only [Matrix.mul_assoc]
        _ = Λ * Λ := by rw [hS₁_diag]
    calc Uᴴ * (Xt t - X₁) * U = Uᴴ * (St t * St t) * U - Uᴴ * X₁ * U := by
          dsimp only [Xt]; rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (Uᴴ * St t * U) * (Uᴴ * St t * U) - Uᴴ * X₁ * U := by
          congr 1
          calc Uᴴ * (St t * St t) * U = Uᴴ * St t * (U * Uᴴ) * St t * U := by
                rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Uᴴ * St t * U) * (Uᴴ * St t * U) := by simp only [Matrix.mul_assoc]
      _ = (Λ + (t : ℂ) • J) * (Λ + (t : ℂ) • J) - Λ * Λ := by rw [hSt_conj, hX₁_conj]
  have hdet_conj : (Uᴴ * (Xt t - X₁) * U).det ≠ 0 := by
    rw [hconj_X, Matrix.det_fin_two]
    simp only [Λ, J, Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, Matrix.of_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Fin.sum_univ_two, smul_eq_mul, mul_one, zero_add, add_zero, mul_zero, zero_mul,
      sub_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
    rw [show (((μ 0 : ℂ) + t) * ((μ 0 : ℂ) + t) + (t : ℂ) * t - (μ 0 : ℂ) * μ 0) *
        ((t : ℂ) * t + ((μ 1 : ℂ) + t) * ((μ 1 : ℂ) + t) - (μ 1 : ℂ) * μ 1) -
        (((μ 0 : ℂ) + t) * t + (t : ℂ) * ((μ 1 : ℂ) + t)) *
          ((t : ℂ) * ((μ 0 : ℂ) + t) + ((μ 1 : ℂ) + t) * t) =
        -((t : ℂ) ^ 2 * ((μ 0 : ℂ) - (μ 1 : ℂ)) ^ 2) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
      (pow_ne_zero 2 (sub_ne_zero.mpr (Complex.ofReal_injective.ne heig_ne))))
  have hdet_X : (Xt t - X₁).det ≠ 0 := fun h0 ↦ hdet_conj <| by
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
  let X₁_sa : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨X₁, isHermitian_iff_isSelfAdjoint.mp hX₁.isHermitian⟩
  refine ⟨Xt_sa t, X₁_sa, (hδ ht_mem).2, hX₁_D, fun heq ↦ hdet_X (by
    rw [show Xt t - X₁ = (Xt_sa t : Matrix _ _ ℂ) - (X₁_sa : Matrix _ _ ℂ) from rfl,
      heq, sub_self, det_zero]), fun ⟨C, hC⟩ ↦ ?_⟩
  change Xt t - X₁ = (CFC.sqrt (Xt t) - CFC.sqrt X₁) * (CFC.sqrt (Xt t) + CFC.sqrt X₁ + C) at hC
  rw [CFC.sqrt_mul_self (St t) (hδ ht_mem).1.posSemidef.nonneg] at hC
  have hdet_eq := congrArg Matrix.det hC
  rw [Matrix.det_mul, hdet_S, zero_mul] at hdet_eq; exact hdet_X hdet_eq

/-- **No open square-root representable neighborhood**:
for every positive definite $2 \times 2$ Hermitian matrix $X_0$ and every open neighborhood $D$ of
$X_0$ in the Hermitian positive definite cone, there exist distinct $X', X'' \in D$ that are not
square-root representable. -/
theorem exists_not_isSquareRootRepresentable_in_open_nhds_fin_two
    {X₀ : Matrix (Fin 2) (Fin 2) ℂ} (hX₀ : X₀.PosDef)
    {D : Set (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))}
    (hD_open : IsOpen D) (hX₀_D : (⟨X₀, isHermitian_iff_isSelfAdjoint.mp hX₀.isHermitian⟩ :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) ∈ D) :
    ∃ X' X'' : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      X' ∈ D ∧ X'' ∈ D ∧ X' ≠ X'' ∧ ¬ IsSquareRootRepresentable (X' : Matrix (Fin 2) (Fin 2) ℂ)
        (X'' : Matrix (Fin 2) (Fin 2) ℂ) := by
  let S₀ := CFC.sqrt X₀
  have hS₀_pd : S₀.PosDef := by
    rw [show S₀ = X₀ ^ (1 / 2 : ℝ) from CFC.sqrt_eq_rpow]; exact hX₀.rpow_posDef (1 / 2)
  by_cases heig : hS₀_pd.isHermitian.eigenvalues 0 ≠ hS₀_pd.isHermitian.eigenvalues 1
  · exact exists_not_isSquareRootRepresentable_nhds_of_ne_eigenvalues hX₀ hS₀_pd heig hD_open hX₀_D
  · push Not at heig
    let c := hS₀_pd.isHermitian.eigenvalues 0
    let U₀ : Matrix (Fin 2) (Fin 2) ℂ := hS₀_pd.isHermitian.eigenvectorUnitary
    have hU₀_mul : U₀ * U₀ᴴ = 1 := Unitary.coe_mul_star_self hS₀_pd.isHermitian.eigenvectorUnitary
    have hS₀_scalar : S₀ = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h0 : U₀ᴴ * S₀ * U₀ = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [show (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal (RCLike.ofReal ∘ hS₀_pd.isHermitian.eigenvalues) by
            ext i j; fin_cases i <;> fin_cases j <;> simp [c, heig]]
        simpa [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
          hS₀_pd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      calc S₀ = U₀ * (U₀ᴴ * S₀ * U₀) * U₀ᴴ := by
            simp only [Matrix.mul_assoc, hU₀_mul, Matrix.mul_one]
            rw [← Matrix.mul_assoc U₀, hU₀_mul, Matrix.one_mul]
        _ = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [h0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU₀_mul]
    have hc_ne : c ≠ 0 := fun hc0 ↦ hS₀_pd.isUnit.ne_zero <| by
      rw [hS₀_scalar, hc0, Complex.ofReal_zero, zero_smul]
    have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    have hX₀_scalar : X₀ = (c ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← CFC.sqrt_mul_sqrt_self X₀ hX₀.posSemidef.nonneg]; change S₀ * S₀ = _
      rw [hS₀_scalar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
    let E₁₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
    have hE₁₁_herm : E₁₁.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁]
    let curve : ℝ → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := fun s ↦
      ⟨X₀ + s • E₁₁,
        isHermitian_iff_isSelfAdjoint.mp (isHermitian_real_smul_add hX₀.isHermitian s hE₁₁_herm)⟩
    have hcurve_cont : Continuous curve := Continuous.subtype_mk
      (Continuous.add continuous_const (continuous_id.smul continuous_const)) _
    have hcurve0 : curve 0 = ⟨X₀, isHermitian_iff_isSelfAdjoint.mp hX₀.isHermitian⟩ := by
      ext; simp [curve]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (hcurve_cont.continuousAt.preimage_mem_nhds (hD_open.mem_nhds (by rwa [hcurve0])))
    set s : ℝ := δ / 2; have hs_pos : 0 < s := half_pos hδ_pos
    have hX₁_D : curve s ∈ D := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact half_lt_self hδ_pos)
    let X₁ := X₀ + s • E₁₁
    have hX₁_eq : X₁ = diagonal ![((c ^ 2 + s : ℝ) : ℂ), ((c ^ 2 : ℝ) : ℂ)] := by
      dsimp only [X₁]; rw [hX₀_scalar, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁]
    have hX₁_pd : X₁.PosDef := by
      rw [hX₁_eq]; refine PosDef.diagonal fun i ↦ ?_
      fin_cases i
      · exact RCLike.pos_iff.mpr ⟨by simp [-Complex.ofReal_pow]; linarith [hc_sq_pos, hs_pos],
          by simp [-Complex.ofReal_pow]⟩
      · exact RCLike.pos_iff.mpr ⟨by simp [-Complex.ofReal_pow, hc_sq_pos],
          by simp [-Complex.ofReal_pow]⟩
    let R₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      diagonal ![(Real.sqrt (c ^ 2 + s) : ℂ), (Real.sqrt (c ^ 2) : ℂ)]
    have hR₁_pd : R₁.PosDef := by
      refine PosDef.diagonal fun i ↦ ?_
      fin_cases i
      · simpa [R₁] using Real.sqrt_pos.mpr (by linarith [hc_sq_pos, hs_pos] : 0 < c ^ 2 + s)
      · simpa [R₁] using Real.sqrt_pos.mpr hc_sq_pos
    have hR₁_sq : R₁ * R₁ = X₁ := by
      rw [hX₁_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [R₁, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by linarith [hc_sq_pos, hs_pos] : 0 ≤ c ^ 2 + s),
          Real.mul_self_sqrt hc_sq_pos.le]
    have hS₁'_pd : (CFC.sqrt X₁).PosDef := by
      rw [CFC.sqrt_eq_rpow]; exact hX₁_pd.rpow_posDef (1 / 2)
    have heig₁_ne : hS₁'_pd.isHermitian.eigenvalues 0 ≠ hS₁'_pd.isHermitian.eigenvalues 1 := by
      intro heq₁
      have hspec_range := hS₁'_pd.isHermitian.spectrum_real_eq_range_eigenvalues
      let dvec : Fin 2 → ℝ := ![Real.sqrt (c ^ 2 + s), Real.sqrt (c ^ 2)]
      have hS₁'_eq : CFC.sqrt X₁ = R₁ := hR₁_sq ▸ CFC.sqrt_mul_self R₁ hR₁_pd.posSemidef.nonneg
      have hdiag_mem : ∀ i : Fin 2, dvec i ∈ spectrum ℝ (CFC.sqrt X₁) := fun i ↦ by
        have hS₁'_diag : CFC.sqrt X₁ = diagonal (RCLike.ofReal ∘ dvec) := by
          rw [hS₁'_eq]; ext a b; fin_cases a <;> fin_cases b <;> simp [R₁, dvec]
        rw [hS₁'_diag, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]; intro hu
        exact hu.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
          by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one])
      obtain ⟨j₀, hj₀⟩ := hspec_range.subset (hdiag_mem 0)
      obtain ⟨j₁, hj₁⟩ := hspec_range.subset (hdiag_mem 1)
      have hall_eq : hS₁'_pd.isHermitian.eigenvalues j₀ = hS₁'_pd.isHermitian.eigenvalues j₁ := by
        fin_cases j₀ <;> fin_cases j₁ <;> simp [heq₁]
      have hd01 : dvec 0 = dvec 1 := hj₀.symm.trans (hall_eq.trans hj₁)
      simp only [dvec, Matrix.cons_val_zero, Matrix.cons_val_one] at hd01
      linarith [(Real.sqrt_inj (by linarith [hc_sq_pos, hs_pos]) hc_sq_pos.le).mp hd01]
    exact exists_not_isSquareRootRepresentable_nhds_of_ne_eigenvalues
      hX₁_pd hS₁'_pd heig₁_ne hD_open hX₁_D

end SquareRootRepresentability

/-! ### Concrete Karcher Map $F_{\bm{w}}(\underline{\mathcal{A}}, \mathcal{X})$ and Smoothness -/

section KarcherMapSmoothness

/-- The open cone of positive definite Hermitian matrices in `selfAdjoint (Matrix n n ℂ)`. -/
@[nolint defsWithUnderscore]
def posDefHermSet (n : Type*) : Set (selfAdjoint (Matrix n n ℂ)) :=
  {P | (P : Matrix n n ℂ).PosDef}

/-- Definitional unfolding of `posDefHermSet`. -/
lemma posDefHermSet_def (n : Type*) :
    posDefHermSet n = {P : selfAdjoint (Matrix n n ℂ) | (P : Matrix n n ℂ).PosDef} := by
  unfold posDefHermSet; rfl

/-- Membership in `posDefHermSet n` is positive definiteness of the underlying matrix. -/
@[simp] theorem mem_posDefHermSet_iff {n : Type*} (P : selfAdjoint (Matrix n n ℂ)) :
    P ∈ posDefHermSet n ↔ (P : Matrix n n ℂ).PosDef := by
  rw [posDefHermSet_def, Set.mem_ofPred_eq]

/-- The positive definite cone `posDefHermSet n` is open in `selfAdjoint (Matrix n n ℂ)`. -/
theorem isOpen_posDefHermSet (n : Type*) [Finite n] : IsOpen (posDefHermSet n) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint

/-- The open product cone of `k`-tuples of positive definite Hermitian matrices. -/
@[nolint defsWithUnderscore]
def posDefHermTupleSet (n : Type*) (k : ℕ) :
    Set (Fin k → selfAdjoint (Matrix n n ℂ)) := {A | ∀ i, A i ∈ posDefHermSet n}

/-- Definitional unfolding of `posDefHermTupleSet`. -/
lemma posDefHermTupleSet_def (n : Type*) (k : ℕ) : posDefHermTupleSet n k =
    {A : Fin k → selfAdjoint (Matrix n n ℂ) | ∀ i, A i ∈ posDefHermSet n} := by
  unfold posDefHermTupleSet; rfl

/-- Membership in `posDefHermTupleSet n k`. -/
@[simp] theorem mem_posDefHermTupleSet_iff {n : Type*} {k : ℕ}
    (A : Fin k → selfAdjoint (Matrix n n ℂ)) :
    A ∈ posDefHermTupleSet n k ↔ ∀ i, (A i : Matrix n n ℂ).PosDef := by
  simp [posDefHermTupleSet_def]

/-- `posDefHermTupleSet n k` is open in `Fin k → selfAdjoint (Matrix n n ℂ)`. -/
theorem isOpen_posDefHermTupleSet (n : Type*) [Finite n] (k : ℕ) :
    IsOpen (posDefHermTupleSet n k) := by
  have heq : posDefHermTupleSet n k = Set.pi Set.univ (fun _ : Fin k ↦ posDefHermSet n) := by
    ext A; simp [posDefHermTupleSet_def]
  rw [heq]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_posDefHermSet n

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- **Karcher equation map**:
$F_{\bm{w}}(\mathcal{A}_1, \ldots, \mathcal{A}_k, \mathcal{X}) =
\sum_{i=1}^k w_i \log(\mathcal{X}^{1/2} \mathcal{A}_i^{-1} \mathcal{X}^{1/2})$. -/
@[nolint defsWithUnderscore]
def karcherMap (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, w i • cfc Real.log (CFC.sqrt X * (A i)⁻¹ * CFC.sqrt X)

/-- Definitional unfolding of `karcherMap`. -/
lemma karcherMap_def (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    karcherMap w A X = ∑ i, w i • cfc Real.log (CFC.sqrt X * (A i)⁻¹ * CFC.sqrt X) := by
  unfold karcherMap; rfl

/-- Application formula for `karcherMap`. -/
theorem karcherMap_apply (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    karcherMap w A X = ∑ i, w i • cfc Real.log (CFC.sqrt X * (A i)⁻¹ * CFC.sqrt X) :=
  karcherMap_def w A X

/-- `karcherMap w A X` is always Hermitian. -/
theorem karcherMap_isHermitian (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    (karcherMap w A X).IsHermitian := by
  rw [karcherMap_apply]
  refine Finset.sum_induction (p := Matrix.IsHermitian) _ (fun _ _ ha hb ↦ ha.add hb)
    isHermitian_zero fun i _ ↦ ?_
  rw [isHermitian_iff_isSelfAdjoint, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact IsSelfAdjoint.smul (Complex.conj_ofReal _)
    (isHermitian_iff_isSelfAdjoint.mp (cfc_real_log_isHermitian _))

/-- Relation between `karcherMap` and the Karcher equation on positive definite matrices. -/
theorem karcherMap_eq_neg_karcherEq (w : Fin k → ℝ) {A : Fin k → Matrix n n ℂ}
    (hA : ∀ i, (A i).PosDef) {X : Matrix n n ℂ} (hX : X.PosDef) :
    karcherMap w A X = -(∑ i, w i • cfc Real.log (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹)) := by
  rw [karcherMap_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS : (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹).PosDef :=
    posDef_conj_hermitian' (by rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)) (hA i)
  rw [← inv_sqrt_inv_conj' hX (hA i), cfc_log_inv' hS, smul_neg]

/-- At `X = karcherMean w A`, `karcherMap w A X = 0`. -/
theorem karcherMap_karcherMean_eq_zero {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    karcherMap w A (karcherMean w A) = 0 := by
  have _ := hw.neZero; rw [karcherMap_eq_neg_karcherEq w hA (karcherMean_posDef hw hA),
    karcherMean_eq_zero hw hA, neg_zero]

/-- Any positive definite solution `X` of `karcherMap w A X = 0` equals `karcherMean w A`. -/
theorem eq_karcherMean_of_karcherMap_eq_zero {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) {X : Matrix n n ℂ} (hX : X.PosDef)
    (hK : karcherMap w A X = 0) : X = karcherMean w A := by
  have _ := hw.neZero; rw [karcherMap_eq_neg_karcherEq w hA hX, neg_eq_zero] at hK
  exact eq_karcherMean_of_posDef_eq hw hA hX hK

/-- The Karcher map restricted to the Hermitian space `selfAdjoint (Matrix n n ℂ)`. -/
@[nolint defsWithUnderscore]
def karcherMapHerm (w : Fin k → ℝ) (A : Fin k → selfAdjoint (Matrix n n ℂ))
    (X : selfAdjoint (Matrix n n ℂ)) : selfAdjoint (Matrix n n ℂ) :=
  ⟨karcherMap w (fun i ↦ (A i : Matrix n n ℂ)) (X : Matrix n n ℂ),
    isHermitian_iff_isSelfAdjoint.mp (karcherMap_isHermitian _ _ _)⟩

/-- Definitional unfolding of `karcherMapHerm`. -/
lemma karcherMapHerm_def (w : Fin k → ℝ) (A : Fin k → selfAdjoint (Matrix n n ℂ))
    (X : selfAdjoint (Matrix n n ℂ)) :
    karcherMapHerm w A X = ⟨karcherMap w (fun i ↦ (A i : Matrix n n ℂ)) (X : Matrix n n ℂ),
      isHermitian_iff_isSelfAdjoint.mp (karcherMap_isHermitian _ _ _)⟩ := by
  unfold karcherMapHerm; rfl

/-- The underlying matrix of `karcherMapHerm w A X` is `karcherMap w ...`. -/
@[simp] theorem coe_karcherMapHerm (w : Fin k → ℝ) (A : Fin k → selfAdjoint (Matrix n n ℂ))
    (X : selfAdjoint (Matrix n n ℂ)) : (karcherMapHerm w A X : Matrix n n ℂ) =
      karcherMap w (fun i ↦ (A i : Matrix n n ℂ)) (X : Matrix n n ℂ) :=
  congrArg Subtype.val (karcherMapHerm_def w A X)

/-- `karcherMapHerm w A X = 0` iff `karcherMap` of the underlying matrices vanishes. -/
theorem karcherMapHerm_eq_zero_iff (w : Fin k → ℝ) (A : Fin k → selfAdjoint (Matrix n n ℂ))
    (X : selfAdjoint (Matrix n n ℂ)) : karcherMapHerm w A X = 0 ↔
      karcherMap w (fun i ↦ (A i : Matrix n n ℂ)) (X : Matrix n n ℂ) = 0 := Subtype.ext_iff

/-- **Joint $C^m$ / analytic smoothness of `karcherMapHerm`**: for every regularity order
`m : ℕ∞ω` (including `⊤` and `ω`), `Function.uncurry (karcherMapHerm w)` is `ContDiffOn ℝ m`
on `posDefHermTupleSet n k ×ˢ posDefHermSet n`. -/
theorem contDiffOn_karcherMapHerm {m : ℕ∞ω} (w : Fin k → ℝ) :
    ContDiffOn ℝ m (Function.uncurry (karcherMapHerm w))
      (posDefHermTupleSet n k ×ˢ posDefHermSet n) := by
  let dom := posDefHermTupleSet n k ×ˢ posDefHermSet n
  have hval : ContDiff ℝ m (Subtype.val : selfAdjoint (Matrix n n ℂ) → Matrix n n ℂ) :=
    selfAdjoint.contDiff_subtype_val ℝ
  have hsqrt_X : ContDiffOn ℝ m (fun p : (Fin k → selfAdjoint (Matrix n n ℂ)) ×
      selfAdjoint (Matrix n n ℂ) ↦ CFC.sqrt (p.2 : Matrix n n ℂ)) dom :=
    contDiffOn_matrix_sqrt.comp (hval.comp contDiff_snd).contDiffOn fun _ hp ↦ hp.2
  have hsum : ContDiffOn ℝ m (fun p : (Fin k → selfAdjoint (Matrix n n ℂ)) ×
      selfAdjoint (Matrix n n ℂ) ↦
        karcherMap w (fun i ↦ (p.1 i : Matrix n n ℂ)) (p.2 : Matrix n n ℂ)) dom := by
    simpa only [karcherMap_apply] using ContDiffOn.sum fun i _ ↦ by
      have hAi_inv : ContDiffOn ℝ m (fun p : (Fin k → selfAdjoint (Matrix n n ℂ)) ×
          selfAdjoint (Matrix n n ℂ) ↦ (p.1 i : Matrix n n ℂ)⁻¹) dom :=
        contDiffOn_matrix_inv.comp (hval.comp ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
          (φ := fun _ ↦ selfAdjoint (Matrix n n ℂ)) i).contDiff.comp contDiff_fst)).contDiffOn
          fun _ hp ↦ hp.1 i
      exact (contDiffOn_matrix_cfc_log.comp ((hsqrt_X.mul hAi_inv).mul hsqrt_X) fun _ hp ↦
        posDef_conj_hermitian'
          (by rw [CFC.sqrt_eq_rpow]; exact hp.2.rpow_posDef (1 / 2)) (hp.1 i).inv).const_smul (w i)
  refine ((selfAdjointPartL ℝ (Matrix n n ℂ)).contDiff.comp_contDiffOn hsum).congr fun p _ ↦
    ((isHermitian_iff_isSelfAdjoint.mp (karcherMap_isHermitian _ _ _)).selfAdjointPart_apply ℝ).symm

end KarcherMapSmoothness

/-! ### Exact Partial Derivative of `karcherMapHerm` at `karcherMean` and Invertibility -/

section PartialDerivativeInvertibility

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- The Karcher mean on the Hermitian space `selfAdjoint (Matrix n n ℂ)`. -/
@[nolint defsWithUnderscore]
def karcherMeanHerm (w : Fin k → ℝ) (A : Fin k → selfAdjoint (Matrix n n ℂ)) :
    selfAdjoint (Matrix n n ℂ) :=
  selfAdjointPartL ℝ (Matrix n n ℂ) (karcherMean w (fun i ↦ (A i : Matrix n n ℂ)))

/-- Definitional unfolding of `karcherMeanHerm`. -/
lemma karcherMeanHerm_def (w : Fin k → ℝ) (A : Fin k → selfAdjoint (Matrix n n ℂ)) :
    karcherMeanHerm w A =
      selfAdjointPartL ℝ (Matrix n n ℂ) (karcherMean w (fun i ↦ (A i : Matrix n n ℂ))) := by
  unfold karcherMeanHerm; rfl

private lemma hasFDerivAt_karcherMapHerm_snd (w : Fin k → ℝ)
    {A : Fin k → selfAdjoint (Matrix n n ℂ)} (hA : ∀ i, (A i : Matrix n n ℂ).PosDef)
    {X : selfAdjoint (Matrix n n ℂ)} (hX : (X : Matrix n n ℂ).PosDef) :
    HasFDerivAt (karcherMapHerm w A) (fderiv ℝ (karcherMapHerm w A) X) X :=
  ((((contDiffOn_karcherMapHerm (n := n) (m := 1) w).comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hZ ↦ ⟨(mem_posDefHermTupleSet_iff A).mpr hA, hZ⟩).contDiffAt
      ((isOpen_posDefHermSet n).mem_nhds hX)).differentiableAt one_ne_zero).hasFDerivAt

/-- On positive definite tuples, the underlying matrix of `karcherMeanHerm w A` is
`karcherMean w ...`. -/
@[simp] theorem coe_karcherMeanHerm_of_posDef {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → selfAdjoint (Matrix n n ℂ)} (hA : ∀ i, (A i : Matrix n n ℂ).PosDef) :
    (karcherMeanHerm w A : Matrix n n ℂ) = karcherMean w (fun i ↦ (A i : Matrix n n ℂ)) :=
  have _ := hw.neZero; selfAdjointPartL_coe_of_isHermitian (karcherMean_posDef hw hA).isHermitian

/-- `karcherMeanHerm w A` lies in `posDefHermSet n` on positive definite tuples. -/
theorem karcherMeanHerm_mem_posDefHermSet {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → selfAdjoint (Matrix n n ℂ)} (hA : ∀ i, (A i : Matrix n n ℂ).PosDef) :
    karcherMeanHerm w A ∈ posDefHermSet n :=
  have _ := hw.neZero
  (mem_posDefHermSet_iff _).mpr ((coe_karcherMeanHerm_of_posDef hw hA).symm ▸
    karcherMean_posDef hw hA)

/-- `karcherMapHerm w A (karcherMeanHerm w A) = 0` on positive definite tuples. -/
theorem karcherMapHerm_karcherMeanHerm_eq_zero {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → selfAdjoint (Matrix n n ℂ)} (hA : ∀ i, (A i : Matrix n n ℂ).PosDef) :
    karcherMapHerm w A (karcherMeanHerm w A) = 0 := by
  rw [karcherMapHerm_eq_zero_iff, coe_karcherMeanHerm_of_posDef hw hA]
  exact karcherMap_karcherMean_eq_zero hw hA

/-- Uniqueness of `karcherMeanHerm w A` as a zero of `karcherMapHerm w A` in `posDefHermSet n`. -/
theorem eq_karcherMeanHerm_of_karcherMapHerm_eq_zero {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → selfAdjoint (Matrix n n ℂ)}
    (hA : ∀ i, (A i : Matrix n n ℂ).PosDef) {X : selfAdjoint (Matrix n n ℂ)}
    (hX : X ∈ posDefHermSet n) (hK : karcherMapHerm w A X = 0) : X = karcherMeanHerm w A := by
  ext1; rw [coe_karcherMeanHerm_of_posDef hw hA]
  exact eq_karcherMean_of_karcherMap_eq_zero hw hA hX ((karcherMapHerm_eq_zero_iff w A X).mp hK)

private lemma re_trace_mul_pos_of_expFDeriv_eq {L K Z : Matrix n n ℂ}
    (hL : L.IsHermitian) (hK : K.IsHermitian) (hKne : K ≠ 0)
    (heq : TauCeti.expFDeriv ℂ L Z = (1 / 2 : ℝ) • (K * exp L + exp L * K)) :
    0 < RCLike.re (K * Z).trace := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = hL.eigenvectorUnitary := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : n → ℝ, d = hL.eigenvalues := ⟨_, rfl⟩
  have hUU' : U * Uᴴ = 1 := hU ▸ Unitary.coe_mul_star_self hL.eigenvectorUnitary
  let conjU : Matrix n n ℂ → Matrix n n ℂ := fun M ↦ Uᴴ * M * U
  have hconj_mul : ∀ A B : Matrix n n ℂ, conjU (A * B) = conjU A * conjU B := fun A B ↦ by
    dsimp only [conjU]
    calc Uᴴ * (A * B) * U = Uᴴ * A * (U * Uᴴ) * B * U := by
          rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * A * U) * (Uᴴ * B * U) := by simp only [Matrix.mul_assoc]
  have he_lhs : conjU (TauCeti.expFDeriv ℂ L Z) =
      Matrix.of (fun a b ↦ ((dslope Real.exp (d a) (d b) : ℝ) : ℂ) * conjU Z a b) := by
    dsimp only [conjU]; rw [hU, hd]; exact conj_eigenvectorUnitary_expFDeriv hL Z
  have hExpU : conjU (exp L) = diagonal (fun a ↦ (Real.exp (d a) : ℂ)) := by
    dsimp only [conjU]; rw [hU, hd]; exact conj_eigenvectorUnitary_exp hL
  have he_rhs : conjU ((1 / 2 : ℝ) • (K * exp L + exp L * K)) =
      (1 / 2 : ℝ) • (conjU K * diagonal (fun a ↦ (Real.exp (d a) : ℂ)) +
        diagonal (fun a ↦ (Real.exp (d a) : ℂ)) * conjU K) := by
    dsimp only [conjU]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    change (1 / 2 : ℝ) • (conjU (K * exp L) + conjU (exp L * K)) = _
    rw [hconj_mul, hconj_mul, hExpU]
  let c : n → n → ℝ := fun a b ↦
    ((Real.exp (d a) + Real.exp (d b)) / 2) / dslope Real.exp (d a) (d b)
  have hentry : ∀ a b : n, conjU Z a b = (c a b : ℂ) * conjU K a b := fun a b ↦ by
    have heq' : conjU (TauCeti.expFDeriv ℂ L Z) =
        conjU ((1 / 2 : ℝ) • (K * exp L + exp L * K)) := congrArg conjU heq
    rw [he_lhs, he_rhs] at heq'
    have h0 := congrFun (congrFun heq' a) b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] at h0
    have hpos : ((dslope Real.exp (d a) (d b) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.dslope_exp_pos (d a) (d b)).ne'
    have h0' : ((dslope Real.exp (d a) (d b) : ℝ) : ℂ) * conjU Z a b =
        (((Real.exp (d a) + Real.exp (d b)) / 2 : ℝ) : ℂ) * conjU K a b := by
      rw [h0, Complex.ofReal_div, Complex.ofReal_add]; norm_num; ring
    rw [← mul_div_cancel_left₀ (conjU Z a b) hpos, h0']; dsimp only [c]; push_cast; ring
  have heK_herm : (conjU K).IsHermitian := isHermitian_conjTranspose_mul_mul U hK
  have htr_eq : (K * Z).trace = (conjU K * conjU Z).trace := by
    calc (K * Z).trace = (K * Z * (U * Uᴴ)).trace := by rw [hUU', Matrix.mul_one]
      _ = (Uᴴ * (K * Z * U)).trace := by
          rw [show K * Z * (U * Uᴴ) = (K * Z * U) * Uᴴ by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
      _ = (conjU K * conjU Z).trace := by
          dsimp only [conjU]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hUU', Matrix.one_mul]
  have hre_sum : RCLike.re (K * Z).trace =
      ∑ b : n, ∑ a : n, c a b * Complex.normSq (conjU K a b) := by
    rw [htr_eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, RCLike.re_eq_complex_re]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hconj_ba : conjU K b a = star (conjU K a b) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun heK_herm.eq b) a).symm
    rw [hconj_ba, hentry a b, Complex.star_def,
      show starRingEnd ℂ (conjU K a b) * ((c a b : ℂ) * conjU K a b) =
        (c a b : ℂ) * (starRingEnd ℂ (conjU K a b) * conjU K a b) by ring,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_sum]
  have hc_pos : ∀ a b, 0 < c a b := fun a b ↦
    div_pos (by linarith [Real.exp_pos (d a), Real.exp_pos (d b)]) (Real.dslope_exp_pos (d a) (d b))
  have heK_ne : conjU K ≠ 0 := fun h0 ↦ hKne <| by
    have h1 : U * conjU K * Uᴴ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    dsimp only [conjU] at h1
    calc K = (U * Uᴴ) * K * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * K * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := h1
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : n, conjU K a b ≠ 0 := by
    by_contra hall; push Not at hall; exact heK_ne (Matrix.ext hall)
  have hnonneg : ∀ a b, 0 ≤ c a b * Complex.normSq (conjU K a b) := fun a b ↦
    mul_nonneg (hc_pos a b).le (Complex.normSq_nonneg _)
  exact (mul_pos (hc_pos a₀ b₀) (Complex.normSq_pos.mpr hab₀)).trans_le
    ((Finset.single_le_sum (f := fun a : n ↦ c a b₀ * Complex.normSq (conjU K a b₀))
      (fun a _ ↦ hnonneg a b₀) (Finset.mem_univ a₀)).trans
      (Finset.single_le_sum (f := fun b : n ↦ ∑ a : n, c a b * Complex.normSq (conjU K a b))
        (fun b _ ↦ Finset.sum_nonneg fun a _ ↦ hnonneg a b) (Finset.mem_univ b₀)))

private lemma karcherMap_conj_unitary_of_posDef (w : Fin k → ℝ)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {S M : Matrix n n ℂ} (hS : S.PosDef) (hM : M.PosDef) :
    let U := (CFC.sqrt (S * M * S))⁻¹ * (S * CFC.sqrt M)
    U ∈ unitaryGroup n ℂ ∧
      karcherMap w A (S * M * S) = U * karcherMap w (fun i ↦ S⁻¹ * A i * S⁻¹) M * Uᴴ := by
  intro U; have hγ : (S * M * S).PosDef := posDef_conj_hermitian' hS hM
  have hP : (CFC.sqrt (S * M * S)).PosDef := by
    rw [CFC.sqrt_eq_rpow]; exact hγ.rpow_posDef (1 / 2)
  have hMrt : (CFC.sqrt M).PosDef := by rw [CFC.sqrt_eq_rpow]; exact hM.rpow_posDef (1 / 2)
  let Q := S * CFC.sqrt M
  have hQQ' : Q * Qᴴ = CFC.sqrt (S * M * S) * CFC.sqrt (S * M * S) := by
    have h1 : Q * Qᴴ = S * (CFC.sqrt M * (CFC.sqrt M)ᴴ) * Sᴴ := by
      simp only [Q, conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hMrt.isHermitian.eq, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg,
      hS.isHermitian.eq, CFC.sqrt_mul_sqrt_self (S * M * S) hγ.posSemidef.nonneg]
  have hUU' : U * Uᴴ = 1 := by
    let P := CFC.sqrt (S * M * S)
    have h1 : U * Uᴴ = P⁻¹ * (Q * Qᴴ) * (P⁻¹)ᴴ := by
      simp only [U, Q, P, conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hQQ', hP.inv.isHermitian.eq]
    calc P⁻¹ * (P * P) * P⁻¹ = (P⁻¹ * P) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [matrix_inv_mul_self_of_posDef hP, matrix_mul_inv_self_of_posDef hP,
          Matrix.one_mul]
  have hU_mem : U ∈ unitaryGroup n ℂ := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨mul_eq_one_comm.mp hUU', hUU'⟩
  refine ⟨hU_mem, ?_⟩
  have hPU : CFC.sqrt (S * M * S) * U = Q := by
    dsimp only [U]; rw [← Matrix.mul_assoc, matrix_mul_inv_self_of_posDef hP, Matrix.one_mul]
  have hUP : Uᴴ * CFC.sqrt (S * M * S) = Qᴴ := by rw [← hP.isHermitian.eq, ← conjTranspose_mul, hPU]
  have hQ' : Qᴴ = CFC.sqrt M * S := by
    simp [Q, conjTranspose_mul, hMrt.isHermitian.eq, hS.isHermitian.eq]
  rw [karcherMap_apply, karcherMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg_pd : (CFC.sqrt M * (S⁻¹ * A i * S⁻¹)⁻¹ * CFC.sqrt M).PosDef :=
    posDef_conj_hermitian' hMrt (posDef_conj_hermitian' hS.inv (hA i)).inv
  rw [Matrix.mul_smul, Matrix.smul_mul, unitary_conj_cfc_log hU_mem harg_pd]; congr 2
  have hAtilde_inv : (S⁻¹ * A i * S⁻¹)⁻¹ = S * (A i)⁻¹ * S := by
    rw [matrix_mul_inv_rev_posDef, matrix_inv_inv_of_posDef hS]
  let P := CFC.sqrt (S * M * S)
  calc P * (A i)⁻¹ * P = (U * Uᴴ) * (P * (A i)⁻¹ * P) * (U * Uᴴ) := by
        rw [hUU', Matrix.one_mul, Matrix.mul_one]
    _ = U * ((Uᴴ * P) * (A i)⁻¹ * (P * U)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (CFC.sqrt M * (S⁻¹ * A i * S⁻¹)⁻¹ * CFC.sqrt M) * Uᴴ := by
        rw [hUP, hPU, hQ', hAtilde_inv]; simp only [Q, Matrix.mul_assoc]

private lemma differentiableAt_herm_curve {f : Matrix n n ℂ → Matrix n n ℂ}
    (hf : ContDiffOn ℝ 1 f {P : Matrix n n ℂ | P.PosDef})
    {γ : ℝ → Matrix n n ℂ} (hγ_diff : DifferentiableAt ℝ γ 0)
    (hγ_herm : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).IsHermitian) (hγ0 : (γ 0).PosDef) :
    DifferentiableAt ℝ (fun t ↦ f (γ t)) 0 := by
  let γ_sa : ℝ → selfAdjoint (Matrix n n ℂ) := fun t ↦ selfAdjointPartL ℝ (Matrix n n ℂ) (γ t)
  have hcoe : ∀ᶠ t in 𝓝 (0 : ℝ), (γ_sa t : Matrix n n ℂ) = γ t :=
    hγ_herm.mono fun t ht ↦ selfAdjointPartL_coe_of_isHermitian ht
  have h0 : (γ_sa 0 : Matrix n n ℂ).PosDef := by
    dsimp only [γ_sa]; rw [hcoe.self_of_nhds]; exact hγ0
  exact ((differentiableAt_herm_of_contDiffOn hf h0).comp 0
    ((selfAdjointPartL ℝ (Matrix n n ℂ)).differentiableAt.comp 0 hγ_diff)).congr_of_eventuallyEq
    (hcoe.mono fun t ht ↦ by dsimp only [Function.comp_apply]; rw [ht])

omit [Fintype n] [DecidableEq n] in
private lemma posDef_eventually_nhds_zero [Finite n] {C : ℝ → Matrix n n ℂ}
    (hCc : Continuous C) (hCh : ∀ t, (C t).IsHermitian) (hC0 : (C 0).PosDef) :
    {t : ℝ | (C t).PosDef} ∈ 𝓝 (0 : ℝ) := by
  let f : ℝ → selfAdjoint (Matrix n n ℂ) :=
    fun t ↦ ⟨C t, isHermitian_iff_isSelfAdjoint.mp (hCh t)⟩
  have hfc : Continuous f := Continuous.subtype_mk hCc _
  have h1 := hfc.continuousAt.preimage_mem_nhds
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds (by rw [Set.mem_ofPred_eq]; exact hC0))
  filter_upwards [h1] with t ht
  exact (Set.mem_ofPred_eq
    (p := fun A : selfAdjoint (Matrix n n ℂ) ↦ (A : Matrix n n ℂ).PosDef)).mp ht

private lemma deriv_cfc_log_sqrt_conj_at_one {B₀ K : Matrix n n ℂ}
    (hB₀ : B₀.PosDef) (hK : K.IsHermitian) :
    let g := fun t : ℝ ↦ cfc Real.log (CFC.sqrt (1 + t • K) * B₀ * CFC.sqrt (1 + t • K))
    DifferentiableAt ℝ g 0 ∧
      TauCeti.expFDeriv ℂ (g 0) (deriv g 0) = (1 / 2 : ℝ) • (K * exp (g 0) + exp (g 0) * K) := by
  intro g; let M : ℝ → Matrix n n ℂ := fun t ↦ 1 + t • K
  have hM_herm : ∀ t : ℝ, (M t).IsHermitian :=
    fun t ↦ isHermitian_real_smul_add isHermitian_one t hK
  have hM0_pd : (M 0).PosDef := by dsimp only [M]; rw [zero_smul, add_zero]; exact PosDef.one
  have hM_diff : Differentiable ℝ M := by dsimp only [M]; fun_prop
  have hs_nhds : {t : ℝ | (M t).PosDef} ∈ 𝓝 (0 : ℝ) :=
    posDef_eventually_nhds_zero hM_diff.continuous hM_herm hM0_pd
  have hsqrtM_diffAt : DifferentiableAt ℝ (fun t ↦ CFC.sqrt (M t)) 0 :=
    differentiableAt_herm_curve contDiffOn_matrix_sqrt (hM_diff 0)
      (Eventually.of_forall hM_herm) hM0_pd
  let B : ℝ → Matrix n n ℂ := fun t ↦ CFC.sqrt (M t) * B₀ * CFC.sqrt (M t)
  have hg_diffAt : DifferentiableAt ℝ g 0 :=
    differentiableAt_herm_curve contDiffOn_matrix_cfc_log
      ((hsqrtM_diffAt.mul_const B₀).mul hsqrtM_diffAt)
      (Filter.Eventually.mono hs_nhds fun _ ht ↦ (posDef_conj_hermitian'
        (by rw [CFC.sqrt_eq_rpow]; exact ht.rpow_posDef (1 / 2)) hB₀).isHermitian)
      (by simpa [B, M, cfc_sqrt_one_eq] using hB₀)
  refine ⟨hg_diffAt, ?_⟩
  let W := deriv (fun t ↦ CFC.sqrt (M t)) 0
  have hW_deriv : HasDerivAt (fun t ↦ CFC.sqrt (M t)) W 0 := hsqrtM_diffAt.hasDerivAt
  have hW_eq : W = (1 / 2 : ℝ) • K := by
    have hsq : HasDerivAt (fun t ↦ CFC.sqrt (M t) * CFC.sqrt (M t)) (W * 1 + 1 * W) 0 := by
      simpa [M, cfc_sqrt_one_eq] using hasDerivAt_matrix_mul hW_deriv hW_deriv
    have hM_deriv : HasDerivAt M K 0 := by
      simpa [M] using ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add (1 : Matrix n n ℂ)
    have h2W : W * 1 + 1 * W = K := hsq.unique (hM_deriv.congr_of_eventuallyEq (by
      filter_upwards [hs_nhds] with t ht using CFC.sqrt_mul_sqrt_self (M t) ht.posSemidef.nonneg))
    rw [Matrix.mul_one, Matrix.one_mul, ← two_smul ℝ W] at h2W
    calc W = (1 / 2 : ℝ) • ((2 : ℝ) • W) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • K := by rw [h2W]
  have hB0_exp : B₀ = exp (g 0) := by
    have h0 : g 0 = cfc Real.log B₀ := by
      dsimp only [g]; rw [zero_smul, add_zero, cfc_sqrt_one_eq, Matrix.one_mul, Matrix.mul_one]
    rw [h0]; exact hB₀.exp_cfc_log.symm
  have hB_deriv : HasDerivAt B ((1 / 2 : ℝ) • (K * exp (g 0) + exp (g 0) * K)) 0 := by
    have h1 := hasDerivAt_matrix_mul (hW_deriv.mul_const B₀) hW_deriv
    simp only [M, zero_smul, add_zero, cfc_sqrt_one_eq, hW_eq, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at h1
    rw [← hB0_exp]; exact h1
  refine (hasDerivAt_matrix_exp hg_diffAt.hasDerivAt).unique (hB_deriv.congr_of_eventuallyEq ?_)
  filter_upwards [hs_nhds] with t ht
  exact (posDef_conj_hermitian'
    (by rw [CFC.sqrt_eq_rpow]; exact ht.rpow_posDef (1 / 2)) hB₀).exp_cfc_log

/-- **Injectivity of the partial Fréchet derivative of `karcherMapHerm` at `karcherMeanHerm`**:
at $\hat{\mathcal{X}} = \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}})$, the derivative
$D_2 F_{\bm{w}}(\hat{\mathcal{A}}, \hat{\mathcal{X}})$ is injective on the Hermitian space. -/
theorem fderiv_karcherMapHerm_injective {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    Function.Injective (fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)) := by
  obtain ⟨hw_nonneg, _⟩ := isProbabilityWeights_iff.mp hw
  let Xhat_sa := karcherMeanHerm w Ahat
  have hXhat_pd : (Xhat_sa : Matrix n n ℂ).PosDef := karcherMeanHerm_mem_posDefHermSet hw hAhat
  rw [injective_iff_map_eq_zero]; intro H_sa hLH
  let H : Matrix n n ℂ := (H_sa : Matrix n n ℂ)
  have hH_herm : H.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr H_sa.prop
  let S : Matrix n n ℂ := CFC.sqrt (Xhat_sa : Matrix n n ℂ)
  have hS_pd : S.PosDef := by
    rw [show S = (Xhat_sa : Matrix n n ℂ) ^ (1 / 2 : ℝ) from CFC.sqrt_eq_rpow]
    exact hXhat_pd.rpow_posDef (1 / 2)
  have hSS : S * S = (Xhat_sa : Matrix n n ℂ) := CFC.sqrt_mul_sqrt_self _ hXhat_pd.posSemidef.nonneg
  let K : Matrix n n ℂ := S⁻¹ * H * S⁻¹
  have hK_herm : K.IsHermitian := by
    simpa [K, hS_pd.inv.isHermitian.eq] using isHermitian_conjTranspose_mul_mul S⁻¹ hH_herm
  have hH_from_K : H = S * K * S := by
    simp only [K, Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S⁻¹,
      matrix_mul_inv_self_of_posDef hS_pd, Matrix.one_mul, matrix_inv_mul_self_of_posDef hS_pd,
      Matrix.mul_one]
  suffices hK0 : K = 0 by ext1; change H = 0; rw [hH_from_K, hK0, Matrix.mul_zero, Matrix.zero_mul]
  let Atilde : Fin k → Matrix n n ℂ := fun i ↦ S⁻¹ * (Ahat i : Matrix n n ℂ) * S⁻¹
  have hAtilde_pd : ∀ i, (Atilde i).PosDef := fun i ↦ posDef_conj_hermitian' hS_pd.inv (hAhat i)
  have hkarcher_Atilde_one : karcherMap w Atilde 1 = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      ((karcherMapHerm_eq_zero_iff w Ahat Xhat_sa).mp
        (karcherMapHerm_karcherMeanHerm_eq_zero hw hAhat))
    dsimp only [Atilde, S]; rw [cfc_sqrt_one_eq, Matrix.one_mul, Matrix.mul_one,
      matrix_mul_inv_rev_posDef, matrix_inv_inv_of_posDef hS_pd]
  let M : ℝ → Matrix n n ℂ := fun t ↦ 1 + t • K; let γ : ℝ → Matrix n n ℂ := fun t ↦ S * M t * S
  have hM_herm : ∀ t : ℝ, (M t).IsHermitian :=
    fun t ↦ isHermitian_real_smul_add isHermitian_one t hK_herm
  have hγ_herm : ∀ t : ℝ, (γ t).IsHermitian := fun t ↦ by
    simpa [γ, hS_pd.isHermitian.eq] using isHermitian_conjTranspose_mul_mul S (hM_herm t)
  have hγ_deriv_raw : HasDerivAt γ H (0 : ℝ) := by
    have h1 : HasDerivAt M K (0 : ℝ) := by
      simpa [M] using ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add (1 : Matrix n n ℂ)
    simpa [γ, hH_from_K.symm] using (h1.const_mul S).mul_const S
  have hFγ_deriv : HasDerivAt
      (fun t ↦ karcherMap w (fun i ↦ (Ahat i : Matrix n n ℂ)) (γ t)) 0 (0 : ℝ) := by
    have hγ0 : (⟨γ 0, isHermitian_iff_isSelfAdjoint.mp (hγ_herm 0)⟩ :
        selfAdjoint (Matrix n n ℂ)) = Xhat_sa := by ext1; simp [γ, M, hSS]
    have hcurve : HasDerivAt (fun t : ℝ ↦ (⟨γ t, isHermitian_iff_isSelfAdjoint.mp (hγ_herm t)⟩ :
        selfAdjoint (Matrix n n ℂ))) H_sa (0 : ℝ) := by
      have h1 := (selfAdjointPartL ℝ (Matrix n n ℂ)).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv_raw
      rw [show selfAdjointPartL ℝ (Matrix n n ℂ) H = H_sa by
        ext1; exact selfAdjointPartL_coe_of_isHermitian hH_herm] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        ((isHermitian_iff_isSelfAdjoint.mp (hγ_herm t)).selfAdjointPart_apply ℝ).symm)
    have hγ0_pd : ((⟨γ 0, isHermitian_iff_isSelfAdjoint.mp (hγ_herm 0)⟩ :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).PosDef := by rwa [hγ0]
    have hc := (hasFDerivAt_karcherMapHerm_snd w hAhat hγ0_pd).comp_hasDerivAt (0 : ℝ) hcurve
    rw [hγ0, hLH] at hc
    exact (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hM0_pd : (M 0).PosDef := by dsimp only [M]; rw [zero_smul, add_zero]; exact PosDef.one
  have hγ0_pd : (γ 0).PosDef := by simpa [γ, M, hSS] using hXhat_pd
  have hM_diff : Differentiable ℝ M := by dsimp only [M]; fun_prop
  have hγ_diff : Differentiable ℝ γ := by dsimp only [γ, M]; fun_prop
  have hs_nhds : {t : ℝ | (M t).PosDef ∧ (γ t).PosDef} ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (posDef_eventually_nhds_zero hM_diff.continuous hM_herm hM0_pd)
      (posDef_eventually_nhds_zero hγ_diff.continuous hγ_herm hγ0_pd)
  let g : Fin k → ℝ → Matrix n n ℂ := fun i t ↦
    cfc Real.log (CFC.sqrt (M t) * (Atilde i)⁻¹ * CFC.sqrt (M t))
  have hg_props : ∀ i : Fin k, DifferentiableAt ℝ (g i) 0 ∧
      TauCeti.expFDeriv ℂ (g i 0) (deriv (g i) 0) =
        (1 / 2 : ℝ) • (K * exp (g i 0) + exp (g i 0) * K) := fun i ↦
    deriv_cfc_log_sqrt_conj_at_one (hAtilde_pd i).inv hK_herm
  let Z : Fin k → Matrix n n ℂ := fun i ↦ deriv (g i) 0
  have hF_Atilde_deriv : HasDerivAt (fun t ↦ karcherMap w Atilde (M t)) (∑ i, w i • Z i) 0 :=
    (HasDerivAt.sum (u := Finset.univ) fun i _ ↦
      (hg_props i).1.hasDerivAt.const_smul (w i)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [karcherMap_apply, g, Finset.sum_apply])
  let U : ℝ → Matrix n n ℂ := fun t ↦ (CFC.sqrt (γ t))⁻¹ * (S * CFC.sqrt (M t))
  have hU0 : U 0 = 1 := by
    simp only [U, γ, M, zero_smul, add_zero, Matrix.mul_one, hSS, cfc_sqrt_one_eq]
    exact matrix_inv_mul_self_of_posDef hS_pd
  have hU_diffAt : DifferentiableAt ℝ U 0 :=
    (differentiableAt_herm_curve contDiffOn_matrix_inv
      (differentiableAt_herm_curve contDiffOn_matrix_sqrt (hγ_diff 0)
        (Eventually.of_forall hγ_herm) hγ0_pd)
      (Filter.Eventually.mono hs_nhds fun t ht ↦
        (by rw [CFC.sqrt_eq_rpow]; exact ht.2.rpow_posDef (1 / 2) :
          (CFC.sqrt (γ t)).PosDef).isHermitian)
      (by rw [CFC.sqrt_eq_rpow]; exact hγ0_pd.rpow_posDef (1 / 2))).mul
      ((differentiableAt_herm_curve contDiffOn_matrix_sqrt (hM_diff 0)
        (Eventually.of_forall hM_herm) hM0_pd).const_mul S)
  let adjCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    { toFun := fun P ↦ Pᴴ, map_add' := conjTranspose_add, cont := continuous_id.matrix_conjTranspose
      map_smul' := fun r P ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), conjTranspose_smul, RCLike.star_def,
          RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ), RingHom.id_apply] }
  have hadj_apply : ∀ P : Matrix n n ℂ, adjCLM P = Pᴴ := fun _ ↦ rfl
  have hprod_deriv : HasDerivAt
      (fun t ↦ U t * karcherMap w Atilde (M t) * (U t)ᴴ) (∑ i, w i • Z i) (0 : ℝ) := by
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hU_diffAt.hasDerivAt hF_Atilde_deriv)
      (adjCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hU_diffAt.hasDerivAt)
    simp only [Function.comp_apply, hadj_apply,
      show karcherMap w Atilde (M 0) = 0 by simpa [M] using hkarcher_Atilde_one,
      hU0, conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add] at h1
    exact h1
  have hsumZ : ∑ i, w i • Z i = 0 :=
    hprod_deriv.unique (hFγ_deriv.congr_of_eventuallyEq (by
      filter_upwards [hs_nhds] with t ht
      exact (karcherMap_conj_unitary_of_posDef w hAhat hS_pd ht.1).2.symm))
  by_contra hKne; obtain ⟨i₀, hi₀⟩ := hw.exists_pos
  have hpos_i : ∀ i, 0 < RCLike.re (K * Z i).trace := fun i ↦
    re_trace_mul_pos_of_expFDeriv_eq (cfc_real_log_isHermitian _) hK_herm hKne (hg_props i).2
  have htr_pos : 0 < ∑ i, w i * RCLike.re (K * Z i).trace := Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hw_nonneg i) (hpos_i i).le) ⟨i₀, mem_univ i₀, mul_pos hi₀ (hpos_i i₀)⟩
  have htr_zero : ∑ i, w i * RCLike.re (K * Z i).trace = 0 := by
    have h0 := congrArg (fun P : Matrix n n ℂ ↦ RCLike.re (K * P).trace) hsumZ
    rw [Matrix.mul_sum, trace_sum, map_sum, Matrix.mul_zero, trace_zero, map_zero] at h0
    simp only [RCLike.re_eq_complex_re] at h0 ⊢
    rw [← h0]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [trace_smul]
  linarith

/-- The partial Fréchet derivative `fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)`
packaged as a continuous `ℝ`-linear equivalence on `selfAdjoint (Matrix n n ℂ)`. -/
@[nolint defsWithUnderscore]
def fderivEquiv_karcherMapHerm {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    selfAdjoint (Matrix n n ℂ) ≃L[ℝ] selfAdjoint (Matrix n n ℂ) :=
  let : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)))
  ContinuousLinearEquiv.ofBijective (fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat))
    (LinearMap.ker_eq_bot.mpr (fderiv_karcherMapHerm_injective hw hAhat))
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (fderiv_karcherMapHerm_injective hw hAhat)))

/-- Definitional unfolding of `fderivEquiv_karcherMapHerm`. -/
lemma fderivEquiv_karcherMapHerm_def {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    (fderivEquiv_karcherMapHerm hw hAhat :
      selfAdjoint (Matrix n n ℂ) →L[ℝ] selfAdjoint (Matrix n n ℂ)) =
      fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat) := by
  unfold fderivEquiv_karcherMapHerm; dsimp only; rfl

/-- Underlying continuous linear map of `fderivEquiv_karcherMapHerm`. -/
@[simp] theorem coe_fderivEquiv_karcherMapHerm {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)} (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    (fderivEquiv_karcherMapHerm hw hAhat :
      selfAdjoint (Matrix n n ℂ) →L[ℝ] selfAdjoint (Matrix n n ℂ)) =
      fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat) :=
  fderivEquiv_karcherMapHerm_def hw hAhat

/-- For nonempty index type `n`, the surjectivity measure $\gamma(D_2 F_{\bm{w}})$ at
$(\hat{\mathcal{A}}, \mathfrak{G}_{\bm{w}}(\hat{\mathcal{A}}))$ is strictly positive. -/
theorem surjectivityMeasure_fderiv_karcherMapHerm_pos [Nonempty n] {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {Ahat : Fin k → selfAdjoint (Matrix n n ℂ)}
    (hAhat : ∀ i, (Ahat i : Matrix n n ℂ).PosDef) :
    0 < surjectivityMeasure (fderiv ℝ (karcherMapHerm w Ahat) (karcherMeanHerm w Ahat)) := by
  let : Nontrivial (selfAdjoint (Matrix n n ℂ)) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩⟩
  have h := surjectivityMeasure_pos_of_equiv (fderivEquiv_karcherMapHerm hw hAhat)
  exact h.1.trans_le (coe_fderivEquiv_karcherMapHerm hw hAhat ▸ h.2)

end PartialDerivativeInvertibility

end Papers.arxiv_2308_06478
