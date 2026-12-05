module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09203.InvariantHermitian
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Proof I: Nonexistence of Invariant Kähler Metrics via Dolbeault PDE and Matrix Reduction

Formalization under standard Lean axioms of the first proof (coordinate Dolbeault PDE and
matrix reduction) of Theorem 1.1: nonexistence of left-invariant Kähler metrics on simply
connected complex almost Abelian Lie groups `SimpConnAlmostAbelian ℵ`.

## Main declarations

* `Papers.«arxiv-2308.09203».omegaHatMatrix`,
  `Papers.«arxiv-2308.09203».conjTranspose_omegaHatMatrix`,
  `Papers.«arxiv-2308.09203».isUnit_omegaHatMatrix`,
  `Papers.«arxiv-2308.09203».jordanBlockEmbed`,
  `Papers.«arxiv-2308.09203».xiMatrix`,
  `Papers.«arxiv-2308.09203».gammaMatrix`,
  `Papers.«arxiv-2308.09203».conjTranspose_gammaMatrix`,
  `Papers.«arxiv-2308.09203».smul_hermitianCoordMatrix_eq_gammaMatrix`,
  `Papers.«arxiv-2308.09203».mextDerivₗ_mapCoeff_ofReal_fundamentalForm_eq_del_add_delBar`,
  `Papers.«arxiv-2308.09203».commute_neg_jordanBlockEmbed_leftInvFormMatrix`,
  `Papers.«arxiv-2308.09203».hasDerivAt_leftInvFormMatrix`,
  `Papers.«arxiv-2308.09203».neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero`,
  `Papers.«arxiv-2308.09203».gammaMatrix_mul_neg_jordanBlockEmbed_conj_eq_zero`,
  `Papers.«arxiv-2308.09203».neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero_iff`,
  `Papers.«arxiv-2308.09203».neg_jordanBlockEmbed_transpose_mul_omegaHatMatrix_eq_zero`,
  `Papers.«arxiv-2308.09203».not_exists_isLeftInvariant_isKahler_proofI`,
  `Papers.«arxiv-2308.09203».omegaHatMatrix_conjTranspose_ne_self`,
  `Papers.«arxiv-2308.09203».gammaMatrix_conjTranspose_ne_self`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 4, Proof I of Theorem 1.1 (`project_B-AMS.tex`,
lines 563–723): Dolbeault decomposition $d = \partial + \bar{\partial}$, coordinate PDEs
(`\eqref{SystemOfPDEs}`, `\eqref{CaseiPDEs}`–`\eqref{CaseiiibPDEs}`,
`\eqref{GammaHoloPDE}`–`\eqref{GammaAntiHoloPDE}`), matrix representation
$\Gamma = X^\top \widehat{\omega} \overline{X}$ (`\eqref{matrixGamma}`), matrix PDEs
`\eqref{GammaiiiaEq}` and `\eqref{GammaiiibEq}`, commutation `\eqref{sec}`, and invertible
matrix cancellation `\eqref{ContradictionEq}`.

## Formalization notes

See `README.md#formalization-notes` for details: in Proof I (lines 572 and 676 of
`arXiv:2308.09203v1`), $\widehat{\omega} = \frac{i}{2}\widehat{h}$ and
$\Gamma = X^\top \widehat{\omega} \overline{X}$ are skew-Hermitian
($\overline{\widehat{\omega}}^\top = -\widehat{\omega}$ and $\overline{\Gamma}^\top = -\Gamma$)
rather than Hermitian (`omegaHatMatrix_conjTranspose_ne_self` and
`gammaMatrix_conjTranspose_ne_self`), and in lines 602, 606, and 610 the third wedge factor is
$d\overline{z}^b$. The conclusion remains valid via skew-Hermitian conjugate transposition
(`conjTranspose_gammaMatrix` and `neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero_iff`).
-/

public section

open Bundle ContinuousLinearMap Function Manifold
open scoped ComplexConjugate ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Operator
open scoped Topology TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

/-- Constant skew-Hermitian coframe coefficient matrix
$\widehat{\omega} = \frac{i}{2} \widehat{h}(1)$ of a `HermitianMetric` on
`SimpConnAlmostAbelian ℵ`. -/
def omegaHatMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  (Complex.I / 2) • hermitianFrameMatrix ℵ h 1

/-- Definitional unfolding of `omegaHatMatrix`. -/
theorem omegaHatMatrix_def (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    omegaHatMatrix ℵ h = (Complex.I / 2) • hermitianFrameMatrix ℵ h 1 := by
  rfl

@[simp, grind =]
theorem omegaHatMatrix_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (i j : FrameIdx ℵ) :
    omegaHatMatrix ℵ h i j = (Complex.I / 2) * hermitianFrameMatrix ℵ h 1 i j := by
  rfl

/-- Skew-Hermitian symmetry $(\widehat{\omega})^* = -\widehat{\omega}$ of `omegaHatMatrix` under
standard Lean axioms. -/
theorem conjTranspose_omegaHatMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    (omegaHatMatrix ℵ h)ᴴ = -omegaHatMatrix ℵ h := by
  rw [omegaHatMatrix_def, Matrix.conjTranspose_smul, (isHermitian_hermitianFrameMatrix ℵ h 1).eq]
  have hc : star (Complex.I / 2) = -(Complex.I / 2) := by
    rw [RCLike.star_def, map_div₀, Complex.conj_I, map_ofNat, neg_div]
  rw [hc, neg_smul]

/-- Invertibility of `omegaHatMatrix ℵ h` from positive definiteness of `hermitianFrameMatrix`
under standard Lean axioms. -/
theorem isUnit_omegaHatMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    IsUnit (omegaHatMatrix ℵ h) := by
  classical
  rw [omegaHatMatrix_def]
  have hc : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  obtain ⟨u, hu⟩ := (posDef_hermitianFrameMatrix ℵ h 1).isUnit
  refine ⟨{
    val := (Complex.I / 2) • (u : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ)
    inv := (Complex.I / 2)⁻¹ • (↑u⁻¹ : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ)
    val_inv := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul,
        u.mul_inv]
    inv_val := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ hc, one_smul,
        u.inv_mul] }, ?_⟩
  rw [← hu]

/-- $(d+1) \times (d+1)$ block-diagonal embedding $J(\aleph) \oplus 0$ on
`FrameIdx ℵ = Fin (multDim ℵ) ⊕ Unit`. -/
def jordanBlockEmbed (ℵ : MultFunc) : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  Matrix.fromBlocks (jordanMatrix ℵ) 0 0 0

/-- Definitional unfolding of `jordanBlockEmbed`. -/
theorem jordanBlockEmbed_def (ℵ : MultFunc) :
    jordanBlockEmbed ℵ = Matrix.fromBlocks (jordanMatrix ℵ) 0 0 0 := by
  rfl

@[simp, grind =]
theorem jordanBlockEmbed_inl_inl (ℵ : MultFunc) (i j : Fin (multDim ℵ)) :
    jordanBlockEmbed ℵ (Sum.inl i) (Sum.inl j) = jordanMatrix ℵ i j := by
  rfl

@[simp, grind =]
theorem jordanBlockEmbed_inl_inr (ℵ : MultFunc) (i : Fin (multDim ℵ)) (u : Unit) :
    jordanBlockEmbed ℵ (Sum.inl i) (Sum.inr u) = 0 := by
  rfl

@[simp, grind =]
theorem jordanBlockEmbed_inr_inl (ℵ : MultFunc) (u : Unit) (j : Fin (multDim ℵ)) :
    jordanBlockEmbed ℵ (Sum.inr u) (Sum.inl j) = 0 := by
  rfl

@[simp, grind =]
theorem jordanBlockEmbed_inr_inr (ℵ : MultFunc) (u v : Unit) :
    jordanBlockEmbed ℵ (Sum.inr u) (Sum.inr v) = 0 := by
  rfl

/-- `jordanBlockEmbed ℵ` vanishes if and only if `jordanMatrix ℵ` vanishes. -/
@[simp, grind =]
theorem jordanBlockEmbed_eq_zero_iff {ℵ : MultFunc} :
    jordanBlockEmbed ℵ = 0 ↔ jordanMatrix ℵ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · ext i j
    simpa using congrFun (congrFun h0 (Sum.inl i)) (Sum.inl j)
  · ext a b
    rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩ <;> simp [h0]

/-- Auxiliary product matrix $\Xi(t) = \widehat{\omega} \overline{X(t)}$ on `FrameIdx ℵ`. -/
def xiMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  omegaHatMatrix ℵ h * (leftInvFormMatrix ℵ t).map conj

/-- Definitional unfolding of `xiMatrix`. -/
theorem xiMatrix_def (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    xiMatrix ℵ h t = omegaHatMatrix ℵ h * (leftInvFormMatrix ℵ t).map conj := by
  rfl

@[simp, grind =]
theorem xiMatrix_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (t : ℂ) (i b : FrameIdx ℵ) :
    xiMatrix ℵ h t i b =
      ∑ j : FrameIdx ℵ, omegaHatMatrix ℵ h i j * conj (leftInvFormMatrix ℵ t j b) := by
  simp [xiMatrix_def, Matrix.mul_apply]

/-- Coordinate fundamental-form coefficient matrix
$\Gamma(t) = X(t)^\top \widehat{\omega} \overline{X(t)}$ depending on $t \in \mathbb{C}$. -/
def gammaMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ :=
  (leftInvFormMatrix ℵ t).transpose * omegaHatMatrix ℵ h * (leftInvFormMatrix ℵ t).map conj

/-- Definitional unfolding of `gammaMatrix`. -/
theorem gammaMatrix_def (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    gammaMatrix ℵ h t =
      (leftInvFormMatrix ℵ t).transpose * omegaHatMatrix ℵ h *
        (leftInvFormMatrix ℵ t).map conj := by
  rfl

/-- Factorization $\Gamma(t) = X(t)^\top \Xi(t)$ under standard Lean axioms. -/
theorem gammaMatrix_eq_xiMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    gammaMatrix ℵ h t = (leftInvFormMatrix ℵ t).transpose * xiMatrix ℵ h t := by
  rw [gammaMatrix_def, xiMatrix_def, Matrix.mul_assoc]

/-- Entrywise expansion $\Gamma_{ab}(t) = \sum_{i, j} \widehat{\omega}_{ij} X^i_a(t)
\overline{X^j_b(t)}$ under standard Lean axioms. -/
theorem gammaMatrix_apply (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (t : ℂ) (a b : FrameIdx ℵ) :
    gammaMatrix ℵ h t a b =
      ∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
        omegaHatMatrix ℵ h i j * leftInvFormMatrix ℵ t i a *
          conj (leftInvFormMatrix ℵ t j b) := by
  rw [gammaMatrix_eq_xiMatrix, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, xiMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Skew-Hermitian symmetry $(\Gamma(t))^* = -\Gamma(t)$ of `gammaMatrix` under standard Lean
axioms. -/
theorem conjTranspose_gammaMatrix (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    (gammaMatrix ℵ h t)ᴴ = -gammaMatrix ℵ h t := by
  have hmap : ((leftInvFormMatrix ℵ t).map conj)ᴴ = (leftInvFormMatrix ℵ t).transpose := by
    ext a b
    simp [Matrix.conjTranspose_apply]
  have htr : ((leftInvFormMatrix ℵ t).transpose)ᴴ = (leftInvFormMatrix ℵ t).map conj := by
    ext a b
    simp [Matrix.conjTranspose_apply]
  rw [gammaMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hmap, htr,
    conjTranspose_omegaHatMatrix, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- For a left-invariant `HermitianMetric` `h`, scaling `hermitianCoordMatrix ℵ h p` by `I / 2`
equals `gammaMatrix ℵ h p.vert` under standard Lean axioms. -/
theorem smul_hermitianCoordMatrix_eq_gammaMatrix (ℵ : MultFunc)
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)}
    (hinv : h.IsLeftInvariant) (p : SimpConnAlmostAbelian ℵ) :
    (Complex.I / 2) • hermitianCoordMatrix ℵ h p = gammaMatrix ℵ h p.vert := by
  obtain ⟨H, hH⟩ := (isLeftInvariant_hermitianMetric_iff_const_frameMatrix ℵ h).mp hinv
  have hp1 : hermitianFrameMatrix ℵ h p = hermitianFrameMatrix ℵ h 1 :=
    (hH p).trans (hH 1).symm
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, hermitianCoordMatrix_apply,
    eval_eq_sum_hermitianFrameMatrix, hp1, gammaMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha : (leftHoloCoframe ℵ i).1 p ![modelToTangent p (stdTangentBasis ℵ a)] =
      leftInvFormMatrix ℵ p.vert i a := by
    rw [leftHoloCoframe_apply, Matrix.cons_val_zero, tangentToModel_modelToTangent,
      modelToFrameVec_stdTangentBasis]
    simp [Pi.single_apply]
  have hb : (leftAntiHoloCoframe ℵ j).1 p ![modelToTangent p (stdTangentBasis ℵ b)] =
      conj (leftInvFormMatrix ℵ p.vert j b) := by
    rw [leftAntiHoloCoframe_apply, leftHoloCoframe_apply, Matrix.cons_val_zero,
      tangentToModel_modelToTangent, modelToFrameVec_stdTangentBasis]
    simp [Pi.single_apply]
  rw [ha, hb, omegaHatMatrix_apply]
  ring

private theorem almostComplexStruct_eq_ofComplexManifold (ℵ : MultFunc) :
    almostComplexStruct ℵ =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) := by
  refine TauCeti.SmoothAlmostComplexStructure.ext fun p v ↦ ?_
  change ((almostComplexStruct ℵ).toEndomorphism p) v = _
  rw [← modelToTangent_tangentToModel v]
  exact (almostComplexStruct_apply ℵ p (tangentToModel v)).trans
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
      (M := SimpConnAlmostAbelian ℵ) p (tangentToModel v)).symm

/-- Dolbeault decomposition $d \omega_{\mathbb{C}} = \partial \omega_{\mathbb{C}} +
\bar{\partial} \omega_{\mathbb{C}}$ of the complexified fundamental `2`-form on
`SimpConnAlmostAbelian ℵ` under standard Lean axioms. -/
theorem mextDerivₗ_mapCoeff_ofReal_fundamentalForm_eq_del_add_delBar (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    TauCeti.mextDerivₗ 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 2
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm) =
      (almostComplexStruct ℵ).del
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm) +
        (almostComplexStruct ℵ).delBar
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm) := by
  rw [almostComplexStruct_eq_ofComplexManifold]
  exact TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold _

private theorem leftInvVFMatrix_eq_fromBlocks (ℵ : MultFunc) (t : ℂ) :
    leftInvVFMatrix ℵ t = Matrix.fromBlocks (expJ ℵ t) 0 0 1 := by
  rw [leftInvVFMatrix_eq_transpose_rightGenMatrix, rightGenMatrix_def,
    Matrix.fromBlocks_transpose]
  simp

private theorem leftInvFormMatrix_eq_fromBlocks (ℵ : MultFunc) (t : ℂ) :
    leftInvFormMatrix ℵ t = Matrix.fromBlocks (expJ ℵ (-t)) 0 0 1 := by
  have hmul : leftInvVFMatrix ℵ t * Matrix.fromBlocks (expJ ℵ (-t)) 0 0 1 = 1 := by
    rw [leftInvVFMatrix_eq_fromBlocks, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  calc
    leftInvFormMatrix ℵ t = leftInvFormMatrix ℵ t * 1 := (Matrix.mul_one _).symm
    _ = leftInvFormMatrix ℵ t *
          (leftInvVFMatrix ℵ t * Matrix.fromBlocks (expJ ℵ (-t)) 0 0 1) := by rw [hmul]
    _ = (leftInvFormMatrix ℵ t * leftInvVFMatrix ℵ t) *
          Matrix.fromBlocks (expJ ℵ (-t)) 0 0 1 := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.fromBlocks (expJ ℵ (-t)) 0 0 1 := by
          rw [leftInvFormMatrix_mul_leftInvVFMatrix, Matrix.one_mul]

/-- `-jordanBlockEmbed ℵ` commutes with `leftInvFormMatrix ℵ t` for all `t : ℂ` under standard
Lean axioms. -/
theorem commute_neg_jordanBlockEmbed_leftInvFormMatrix (ℵ : MultFunc) (t : ℂ) :
    (-jordanBlockEmbed ℵ) * leftInvFormMatrix ℵ t =
      leftInvFormMatrix ℵ t * (-jordanBlockEmbed ℵ) := by
  simp_rw [leftInvFormMatrix_eq_fromBlocks, jordanBlockEmbed_def]
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [(commute_expJ_jordanMatrix ℵ (-t)).eq]

/-- Transpose commutation $(-J(\aleph) \oplus 0)^\top X(t)^\top =
X(t)^\top (-J(\aleph) \oplus 0)^\top$ under standard Lean axioms. -/
theorem commute_neg_jordanBlockEmbed_transpose_leftInvFormMatrix_transpose
    (ℵ : MultFunc) (t : ℂ) :
    (-jordanBlockEmbed ℵ).transpose * (leftInvFormMatrix ℵ t).transpose =
      (leftInvFormMatrix ℵ t).transpose * (-jordanBlockEmbed ℵ).transpose := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul,
    commute_neg_jordanBlockEmbed_leftInvFormMatrix]

private theorem hasDerivAt_leftInvFormMatrix_apply (ℵ : MultFunc) (i a : FrameIdx ℵ) (t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ leftInvFormMatrix ℵ s i a)
      ((-jordanBlockEmbed ℵ * leftInvFormMatrix ℵ t) i a) t := by
  have hprod : (-jordanBlockEmbed ℵ * leftInvFormMatrix ℵ t) =
      Matrix.fromBlocks (-jordanMatrix ℵ * expJ ℵ (-t)) 0 0 0 := by
    simp_rw [leftInvFormMatrix_eq_fromBlocks, jordanBlockEmbed_def]
    rw [Matrix.neg_mul, Matrix.fromBlocks_multiply]
    ext (i | _) (a | _) <;> simp
  rw [hprod]
  rcases i with i | ⟨⟩ <;> rcases a with a | ⟨⟩
  · have hfun : (fun s : ℂ ↦ leftInvFormMatrix ℵ s (Sum.inl i) (Sum.inl a)) =
        fun s : ℂ ↦ expJ ℵ (-s) i a := by
      funext s
      rw [leftInvFormMatrix_eq_fromBlocks]
      rfl
    have hder : (-jordanMatrix ℵ * expJ ℵ (-t)) i a =
        (expJ ℵ (-t) * jordanMatrix ℵ) i a * (-1) := by
      rw [Matrix.neg_mul, Matrix.neg_apply, (commute_expJ_jordanMatrix ℵ (-t)).eq]
      ring
    rw [hfun]
    change HasDerivAt (fun s : ℂ ↦ expJ ℵ (-s) i a)
      ((-jordanMatrix ℵ * expJ ℵ (-t)) i a) t
    rw [hder]
    have hs0 := (hasDerivAt_expJ_apply ℵ i a (-t)).scomp t (hasDerivAt_neg t)
    rw [smul_eq_mul, mul_comm] at hs0
    exact hs0
  · have hfun : (fun s : ℂ ↦ leftInvFormMatrix ℵ s (Sum.inl i) (Sum.inr ())) = fun _ ↦ 0 := by
      funext s
      rw [leftInvFormMatrix_eq_fromBlocks]
      rfl
    rw [hfun]
    exact hasDerivAt_const t 0
  · have hfun : (fun s : ℂ ↦ leftInvFormMatrix ℵ s (Sum.inr ()) (Sum.inl a)) = fun _ ↦ 0 := by
      funext s
      rw [leftInvFormMatrix_eq_fromBlocks]
      rfl
    rw [hfun]
    exact hasDerivAt_const t 0
  · have hfun : (fun s : ℂ ↦ leftInvFormMatrix ℵ s (Sum.inr ()) (Sum.inr ())) = fun _ ↦ 1 := by
      funext s
      rw [leftInvFormMatrix_eq_fromBlocks]
      rfl
    rw [hfun]
    exact hasDerivAt_const t 1

/-- Complex derivative of $t \mapsto X(t) = \mathrm{leftInvFormMatrix}\ \aleph\ t$:
$X'(t) = (-J(\aleph) \oplus 0) X(t)$ under standard Lean axioms. -/
theorem hasDerivAt_leftInvFormMatrix (ℵ : MultFunc) (t : ℂ) :
    HasDerivAt (leftInvFormMatrix ℵ) (-jordanBlockEmbed ℵ * leftInvFormMatrix ℵ t) t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun a ↦
    hasDerivAt_leftInvFormMatrix_apply ℵ i a t

/-- Equivalence between the holomorphic and antiholomorphic matrix PDEs
$(-J(\aleph) \oplus 0)^\top \Gamma(t) = 0$ and
$\Gamma(t) (\overline{-J(\aleph)} \oplus 0) = 0$ via `conjTranspose_gammaMatrix` under standard
Lean axioms. -/
theorem neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero_iff (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    (-jordanBlockEmbed ℵ).transpose * gammaMatrix ℵ h t = 0 ↔
      gammaMatrix ℵ h t * (-jordanBlockEmbed ℵ).map conj = 0 := by
  have htr : ((-jordanBlockEmbed ℵ).transpose)ᴴ = (-jordanBlockEmbed ℵ).map conj := by
    ext a b
    simp [Matrix.conjTranspose_apply]
  have hct : ((-jordanBlockEmbed ℵ).transpose * gammaMatrix ℵ h t)ᴴ =
      -(gammaMatrix ℵ h t * (-jordanBlockEmbed ℵ).map conj) := by
    rw [Matrix.conjTranspose_mul, conjTranspose_gammaMatrix, htr, Matrix.neg_mul]
  constructor
  · intro h0
    have hc := congrArg Matrix.conjTranspose h0
    rw [hct, Matrix.conjTranspose_zero, neg_eq_zero] at hc
    exact hc
  · intro h0
    rw [← Matrix.conjTranspose_conjTranspose
      ((-jordanBlockEmbed ℵ).transpose * gammaMatrix ℵ h t), hct, h0, neg_zero,
      Matrix.conjTranspose_zero]

private def gammaPairFunc (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (v₀ w₀ : (Fin (multDim ℵ) → ℂ) × ℂ) (t : ℂ) : ℂ :=
  ∑ c : FrameIdx ℵ, ∑ d : FrameIdx ℵ,
    gammaMatrix ℵ h t c d *
      (modelToFrameVec ℵ v₀ c * conj (modelToFrameVec ℵ w₀ d) -
        modelToFrameVec ℵ w₀ c * conj (modelToFrameVec ℵ v₀ d))

private theorem mapCoeff_fundamentalForm_eq_gammaPairFunc (ℵ : MultFunc)
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)}
    (hinv : h.IsLeftInvariant) (q : SimpConnAlmostAbelian ℵ)
    (v₀ w₀ : (Fin (multDim ℵ) → ℂ) × ℂ) :
    (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm).1 q
        ![modelToTangent q v₀, modelToTangent q w₀] =
      gammaPairFunc ℵ h v₀ w₀ q.vert := by
  rw [mapCoeff_ofReal_fundamentalForm_eq_sum_coord_wedge]
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
    smoothComplexSMul_apply, smulSmoothComplexMap_apply,
    TauCeti.SmoothForm.wedgeWith_apply_one_one, ContinuousLinearMap.mul_apply',
    coordHoloOneForm_apply, coordAntiHoloOneForm_apply, Matrix.cons_val_zero,
    tangentToModel_modelToTangent, gammaPairFunc]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hcd := congrFun (congrFun (smul_hermitianCoordMatrix_eq_gammaMatrix ℵ hinv q) c) d
  rw [Matrix.smul_apply, smul_eq_mul] at hcd
  rw [hermitianCoordCoeffSmooth_apply, ← hcd, mul_assoc]

private theorem wirtinger_gammaMatrix_entry (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (a b : FrameIdx ℵ) (t : ℂ) :
    DifferentiableAt ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s a b) t ∧
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s a b) t 1 -
          Complex.I * fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s a b) t Complex.I) =
        ((-jordanBlockEmbed ℵ).transpose * gammaMatrix ℵ h t) a b ∧
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s a b) t 1 +
          Complex.I * fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s a b) t Complex.I) =
        (gammaMatrix ℵ h t * (-jordanBlockEmbed ℵ).map conj) a b := by
  let dX : FrameIdx ℵ → FrameIdx ℵ → ℂ := fun i c ↦
    (-jordanBlockEmbed ℵ * leftInvFormMatrix ℵ t) i c
  let termL : FrameIdx ℵ → FrameIdx ℵ → ℂ →L[ℝ] ℂ := fun i j ↦
    omegaHatMatrix ℵ h i j •
      (conj (leftInvFormMatrix ℵ t j b) •
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dX i a)).restrictScalars ℝ) +
      leftInvFormMatrix ℵ t i a •
        (Complex.conjCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dX j b)).restrictScalars ℝ)))
  have hterm : ∀ i j : FrameIdx ℵ,
      HasFDerivAt (fun s : ℂ ↦ omegaHatMatrix ℵ h i j *
          (leftInvFormMatrix ℵ s i a * conj (leftInvFormMatrix ℵ s j b)))
        (termL i j) t := fun i j ↦ by
    have hia : HasFDerivAt (fun s : ℂ ↦ leftInvFormMatrix ℵ s i a)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dX i a)).restrictScalars ℝ) t := by
      have hd := (hasDerivAt_leftInvFormMatrix_apply ℵ i a t).hasFDerivAt
      rw [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at hd
      exact hd.restrictScalars ℝ
    have hjb0 : HasFDerivAt (fun s : ℂ ↦ leftInvFormMatrix ℵ s j b)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dX j b)).restrictScalars ℝ) t := by
      have hd := (hasDerivAt_leftInvFormMatrix_apply ℵ j b t).hasFDerivAt
      rw [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at hd
      exact hd.restrictScalars ℝ
    have hjb : HasFDerivAt (fun s : ℂ ↦ conj (leftInvFormMatrix ℵ s j b))
        (Complex.conjCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dX j b)).restrictScalars ℝ)) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp t hjb0
    have hprod := (hia.mul hjb).const_smul (omegaHatMatrix ℵ h i j)
    refine hprod.congr_fderiv ?_
    ext z
    simp only [termL, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun s : ℂ ↦ gammaMatrix ℵ h s a b)
      (∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ, termL i j) t := by
    have hs := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (FrameIdx ℵ))) ↦
      HasFDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (FrameIdx ℵ))) ↦ hterm i j
    have hfun : (∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ, fun s : ℂ ↦
        omegaHatMatrix ℵ h i j *
          (leftInvFormMatrix ℵ s i a * conj (leftInvFormMatrix ℵ s j b))) =
        fun s : ℂ ↦ gammaMatrix ℵ h s a b := by
      funext s
      simp only [Finset.sum_apply, gammaMatrix_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hfun] at hs
  refine ⟨hsum.differentiableAt, ?_, ?_⟩
  · rw [hsum.fderiv]
    simp only [sum_apply, termL, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, one_mul,
      map_mul, Complex.conj_I, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hholo : (∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
        (2 : ℂ)⁻¹ * (omegaHatMatrix ℵ h i j *
          (conj (leftInvFormMatrix ℵ t j b) * dX i a +
            leftInvFormMatrix ℵ t i a * conj (dX j b)) -
          Complex.I * (omegaHatMatrix ℵ h i j *
            (conj (leftInvFormMatrix ℵ t j b) * (Complex.I * dX i a) +
              leftInvFormMatrix ℵ t i a * (-Complex.I * conj (dX j b)))))) =
        ∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
          omegaHatMatrix ℵ h i j * dX i a * conj (leftInvFormMatrix ℵ t j b) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination
        -(2 : ℂ)⁻¹ * Complex.I_mul_I * omegaHatMatrix ℵ h i j *
          (conj (leftInvFormMatrix ℵ t j b) * dX i a -
            leftInvFormMatrix ℵ t i a * conj (dX j b))
    rw [hholo]
    have hcomm : ∀ i : FrameIdx ℵ, dX i a =
        (leftInvFormMatrix ℵ t * (-jordanBlockEmbed ℵ)) i a := fun i ↦
      congrFun (congrFun (commute_neg_jordanBlockEmbed_leftInvFormMatrix ℵ t) i) a
    simp_rw [hcomm, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
          omegaHatMatrix ℵ h i j * (leftInvFormMatrix ℵ t i k * (-jordanBlockEmbed ℵ) k a) *
            conj (leftInvFormMatrix ℵ t j b)
        = ∑ i : FrameIdx ℵ, ∑ k : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
            omegaHatMatrix ℵ h i j * (leftInvFormMatrix ℵ t i k * (-jordanBlockEmbed ℵ) k a) *
              conj (leftInvFormMatrix ℵ t j b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : FrameIdx ℵ, ∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
            omegaHatMatrix ℵ h i j * (leftInvFormMatrix ℵ t i k * (-jordanBlockEmbed ℵ) k a) *
              conj (leftInvFormMatrix ℵ t j b) := Finset.sum_comm
      _ = ((-jordanBlockEmbed ℵ).transpose * gammaMatrix ℵ h t) a b := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.transpose_apply, gammaMatrix_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [hsum.fderiv]
    simp only [sum_apply, termL, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, one_mul,
      map_mul, Complex.conj_I, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hanti : (∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
        (2 : ℂ)⁻¹ * (omegaHatMatrix ℵ h i j *
          (conj (leftInvFormMatrix ℵ t j b) * dX i a +
            leftInvFormMatrix ℵ t i a * conj (dX j b)) +
          Complex.I * (omegaHatMatrix ℵ h i j *
            (conj (leftInvFormMatrix ℵ t j b) * (Complex.I * dX i a) +
              leftInvFormMatrix ℵ t i a * (-Complex.I * conj (dX j b)))))) =
        ∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
          omegaHatMatrix ℵ h i j * leftInvFormMatrix ℵ t i a * conj (dX j b) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination
        (2 : ℂ)⁻¹ * Complex.I_mul_I * omegaHatMatrix ℵ h i j *
          (conj (leftInvFormMatrix ℵ t j b) * dX i a -
            leftInvFormMatrix ℵ t i a * conj (dX j b))
    rw [hanti]
    have hcomm : ∀ j : FrameIdx ℵ, dX j b =
        (leftInvFormMatrix ℵ t * (-jordanBlockEmbed ℵ)) j b := fun j ↦
      congrFun (congrFun (commute_neg_jordanBlockEmbed_leftInvFormMatrix ℵ t) j) b
    simp_rw [hcomm, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
    calc
      ∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ, ∑ k : FrameIdx ℵ,
          omegaHatMatrix ℵ h i j * leftInvFormMatrix ℵ t i a *
            (conj (leftInvFormMatrix ℵ t j k) * conj ((-jordanBlockEmbed ℵ) k b))
        = ∑ i : FrameIdx ℵ, ∑ k : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
            omegaHatMatrix ℵ h i j * leftInvFormMatrix ℵ t i a *
              (conj (leftInvFormMatrix ℵ t j k) * conj ((-jordanBlockEmbed ℵ) k b)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : FrameIdx ℵ, ∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
            omegaHatMatrix ℵ h i j * leftInvFormMatrix ℵ t i a *
              (conj (leftInvFormMatrix ℵ t j k) * conj ((-jordanBlockEmbed ℵ) k b)) :=
            Finset.sum_comm
      _ = (gammaMatrix ℵ h t * (-jordanBlockEmbed ℵ).map conj) a b := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.map_apply, gammaMatrix_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem fderiv_gammaPairFunc_eq_zero_of_isKahler (ℵ : MultFunc)
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) (p : SimpConnAlmostAbelian ℵ)
    (u₀ v₀ w₀ : (Fin (multDim ℵ) → ℂ) × ℂ) :
    fderiv ℝ (gammaPairFunc ℵ h v₀ w₀) p.vert u₀.2 -
      fderiv ℝ (gammaPairFunc ℵ h u₀ w₀) p.vert v₀.2 +
      fderiv ℝ (gammaPairFunc ℵ h u₀ v₀) p.vert w₀.2 = 0 := by
  let E := (Fin (multDim ℵ) → ℂ) × ℂ
  let f : E → SimpConnAlmostAbelian ℵ := (SimpConnAlmostAbelian.toProd ℵ).symm
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := contMDiff_id
  let Ω := TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM h.fundamentalForm
  have hΩ_closed : Ω.IsClosed := by
    rw [TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero,
      TauCeti.SmoothForm.mextDerivₗ_mapCoeff,
      (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp (h.isKahler_iff.mp hk), map_zero]
  let ΩE := TauCeti.SmoothForm.mpullback f hf Ω
  have hΩE_closed : ΩE.IsClosed := hΩ_closed.mpullback f hf
  have hconst_mdiff : ∀ z₀ : E,
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y : E ↦ (⟨y, (z₀ : TangentSpace 𝓘(ℝ, E) y)⟩ : TangentBundle 𝓘(ℝ, E) E))
        (SimpConnAlmostAbelian.toProd ℵ p) := fun z₀ ↦ by
    refine ((contMDiffAt_totalSpace_iff (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (n := ∞)).mpr
      ⟨contMDiffAt_id, (contMDiffAt_const (c := z₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only
          erw [trivializationAt_model_space_apply])⟩).mdifferentiableAt (by simp)
  let x₀ : E := SimpConnAlmostAbelian.toProd ℵ p
  have h0 : TauCeti.mextDeriv ΩE.1 x₀ ![u₀, v₀, w₀] = 0 := by
    rw [(TauCeti.SmoothForm.isClosed_def ΩE).mp hΩE_closed]
    rfl
  rw [TauCeti.SmoothForm.mextDeriv_apply_two (U := fun _ ↦ u₀) (V := fun _ ↦ v₀)
      (W := fun _ ↦ w₀) (hconst_mdiff u₀) (hconst_mdiff v₀) (hconst_mdiff w₀)] at h0
  rw [VectorField.mlieBracket_const_model_space, VectorField.mlieBracket_const_model_space,
    VectorField.mlieBracket_const_model_space] at h0
  have hz0 : ∀ z₁ z₂ : E, ΩE.1 x₀ ![0, z₂] = 0 ∧ ΩE.1 x₀ ![z₁, 0] = 0 := fun z₁ z₂ ↦
    ⟨(ΩE.1 x₀).map_coord_zero 0 rfl, (ΩE.1 x₀).map_coord_zero 1 rfl⟩
  rw [(hz0 w₀ w₀).1, (hz0 v₀ v₀).1, (hz0 u₀ u₀).1, sub_zero, add_zero, sub_zero] at h0
  have heval : ∀ a₀ b₀ : E,
      (fun y : E ↦ ΩE.1 y ![a₀, b₀]) = fun y : E ↦ gammaPairFunc ℵ h a₀ b₀ y.2 := by
    intro a₀ b₀
    funext y
    let idT : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) (f y) :=
      ContinuousLinearMap.id ℝ E
    have hmf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) f y idT :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.hasMFDerivAt
    rw [TauCeti.SmoothForm.mpullback_apply, hmf.mfderiv]
    have hΩ : (Ω.1 (f y)) (fun i ↦ idT (![a₀, b₀] i)) =
        (Ω.1 (f y)) ![modelToTangent (f y) a₀, modelToTangent (f y) b₀] := by
      congr 1
    exact hΩ.trans ((mapCoeff_fundamentalForm_eq_gammaPairFunc ℵ hinv (f y) a₀ b₀).trans
      (by rw [SimpConnAlmostAbelian.vert_toProd_symm]))
  have hmfd : ∀ a₀ b₀ c₀ : E,
      mvfderiv 𝓘(ℝ, E) (fun y : E ↦ ΩE.1 y ![a₀, b₀]) x₀ c₀ =
        fderiv ℝ (gammaPairFunc ℵ h a₀ b₀) p.vert c₀.2 := fun a₀ b₀ c₀ ↦ by
    rw [heval a₀ b₀]
    have hgdiff : DifferentiableAt ℝ (gammaPairFunc ℵ h a₀ b₀) x₀.2 := by
      unfold gammaPairFunc
      refine DifferentiableAt.fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun d _ ↦ ?_
      exact (wirtinger_gammaMatrix_entry ℵ h c d x₀.2).1.mul_const _
    have hcomp : HasFDerivAt (fun y : E ↦ gammaPairFunc ℵ h a₀ b₀ y.2)
        ((fderiv ℝ (gammaPairFunc ℵ h a₀ b₀) x₀.2).comp
          (ContinuousLinearMap.snd ℝ (Fin (multDim ℵ) → ℂ) ℂ)) x₀ :=
      hgdiff.hasFDerivAt.comp x₀
        (ContinuousLinearMap.snd ℝ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt
    rw [mvfderiv_eq_fderiv, hcomp.fderiv]
    rfl
  rwa [hmfd v₀ w₀ u₀, hmfd u₀ w₀ v₀, hmfd u₀ v₀ w₀] at h0

private theorem gammaPairFunc_basis (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
    (a b : FrameIdx ℵ) (ca cb : ℂ) (t : ℂ) :
    gammaPairFunc ℵ h (ca • stdTangentBasis ℵ a) (cb • stdTangentBasis ℵ b) t =
      ca * conj cb * gammaMatrix ℵ h t a b - cb * conj ca * gammaMatrix ℵ h t b a := by
  have hterm (x y : FrameIdx ℵ) (cx cy : ℂ) :
      (∑ c : FrameIdx ℵ, ∑ d : FrameIdx ℵ,
        gammaMatrix ℵ h t c d *
          (modelToFrameVec ℵ (cx • stdTangentBasis ℵ x) c *
            conj (modelToFrameVec ℵ (cy • stdTangentBasis ℵ y) d))) =
        cx * conj cy * gammaMatrix ℵ h t x y := by
    simp only [map_smul, modelToFrameVec_stdTangentBasis, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (starRingEnd ℂ), map_zero]
    rw [Finset.sum_eq_single x (fun c _ hc ↦ by simp [hc]) (by simp),
      Finset.sum_eq_single y (fun d _ hd ↦ by simp [hd]) (by simp)]
    simp only [↓reduceIte]
    ring
  simp only [gammaPairFunc, mul_sub, Finset.sum_sub_distrib]
  rw [hterm a b ca cb, hterm b a cb ca]

/-- Holomorphic matrix PDE $(-J(\aleph) \oplus 0)^\top \Gamma(p.\mathrm{vert}) = 0$ derived from
the Kähler condition $d\omega = 0$ across coordinate cases (i)–(iii) under standard Lean axioms. -/
theorem neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero (ℵ : MultFunc)
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) (p : SimpConnAlmostAbelian ℵ) :
    (-jordanBlockEmbed ℵ).transpose * gammaMatrix ℵ h p.vert = 0 := by
  ext a b
  rw [Matrix.zero_apply]
  let n : FrameIdx ℵ := Sum.inr ()
  have hn_snd : (stdTangentBasis ℵ n).2 = 1 := by
    have h1 := modelToFrameVec_stdTangentBasis ℵ n
    have h2 := congrFun h1 n
    simpa [n, Pi.single_apply] using h2
  have hdiffPair (u v : FrameIdx ℵ) (cu cv : ℂ) : DifferentiableAt ℝ
      (gammaPairFunc ℵ h (cu • stdTangentBasis ℵ u) (cv • stdTangentBasis ℵ v)) p.vert := by
    have heq : gammaPairFunc ℵ h (cu • stdTangentBasis ℵ u) (cv • stdTangentBasis ℵ v) =
        fun s : ℂ ↦ cu * conj cv * gammaMatrix ℵ h s u v -
          cv * conj cu * gammaMatrix ℵ h s v u :=
      funext fun s ↦ gammaPairFunc_basis ℵ h u v cu cv s
    rw [heq]
    exact ((wirtinger_gammaMatrix_entry ℵ h u v p.vert).1.const_mul _).sub
      ((wirtinger_gammaMatrix_entry ℵ h v u p.vert).1.const_mul _)
  cases a with
  | inr u =>
    cases u
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp
  | inl i₁ =>
    have ha_snd : (stdTangentBasis ℵ (Sum.inl i₁)).2 = 0 := by
      have h1 := congrFun (modelToFrameVec_stdTangentBasis ℵ (Sum.inl i₁)) n
      simpa [n, Pi.single_apply] using h1
    rw [← (wirtinger_gammaMatrix_entry ℵ h (Sum.inl i₁) b p.vert).2.1]
    cases b with
    | inl i₂ =>
      have hb_snd : (stdTangentBasis ℵ (Sum.inl i₂)).2 = 0 := by
        have h1 := congrFun (modelToFrameVec_stdTangentBasis ℵ (Sum.inl i₂)) n
        simpa [n, Pi.single_apply] using h1
      have hpde (cn ca : ℂ) := fderiv_gammaPairFunc_eq_zero_of_isKahler ℵ hinv hk p
        (cn • stdTangentBasis ℵ n) (ca • stdTangentBasis ℵ (Sum.inl i₁))
        ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₂))
      simp only [Prod.smul_snd, hn_snd, ha_snd, hb_snd, smul_eq_mul, mul_one, mul_zero,
        one_smul, ContinuousLinearMap.map_zero, sub_zero, add_zero] at hpde
      have hg_comb : (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) (Sum.inl i₂)) =
          fun s : ℂ ↦ (2 : ℂ)⁻¹ *
            (gammaPairFunc ℵ h ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₁))
                ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₂)) s -
              Complex.I * gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ (Sum.inl i₁))
                ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₂)) s) := by
        funext s
        rw [gammaPairFunc_basis, gammaPairFunc_basis, map_one, Complex.conj_I]
        ring_nf
        simp [Complex.I_sq]
        ring
      have hd1 := hdiffPair (Sum.inl i₁) (Sum.inl i₂) 1 1
      have hdI := hdiffPair (Sum.inl i₁) (Sum.inl i₂) Complex.I 1
      have hfd : fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) (Sum.inl i₂)) p.vert =
          (2 : ℂ)⁻¹ •
            (fderiv ℝ (gammaPairFunc ℵ h ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₁))
              ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₂))) p.vert -
            Complex.I •
              fderiv ℝ (gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ (Sum.inl i₁))
                ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₂))) p.vert) := by
        rw [hg_comb]
        exact ((hd1.hasFDerivAt.sub (hdI.hasFDerivAt.const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹).fderiv
      have hval : ∀ z : ℂ, (z = 1 ∨ z = Complex.I) →
          fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) (Sum.inl i₂)) p.vert z = 0 := by
        intro z hz
        rw [hfd]
        rcases hz with rfl | rfl
        · have h11 : fderiv ℝ (gammaPairFunc ℵ h (stdTangentBasis ℵ (Sum.inl i₁))
              (stdTangentBasis ℵ (Sum.inl i₂))) p.vert 1 = 0 := by
            simpa using hpde 1 1
          have h1I : fderiv ℝ (gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ (Sum.inl i₁))
              (stdTangentBasis ℵ (Sum.inl i₂))) p.vert 1 = 0 := by
            simpa using hpde 1 Complex.I
          simp only [smul_apply, sub_apply, smul_eq_mul, one_smul]
          rw [h11, h1I]
          simp
        · have hI1 : fderiv ℝ (gammaPairFunc ℵ h (stdTangentBasis ℵ (Sum.inl i₁))
              (stdTangentBasis ℵ (Sum.inl i₂))) p.vert Complex.I = 0 := by
            simpa using hpde Complex.I 1
          have hII : fderiv ℝ (gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ (Sum.inl i₁))
              (stdTangentBasis ℵ (Sum.inl i₂))) p.vert Complex.I = 0 := by
            simpa using hpde Complex.I Complex.I
          simp only [smul_apply, sub_apply, smul_eq_mul, one_smul]
          rw [hI1, hII]
          simp
      rw [hval 1 (Or.inl rfl), hval Complex.I (Or.inr rfl)]
      simp
    | inr u =>
      cases u
      have hpde (ca : ℂ) := fderiv_gammaPairFunc_eq_zero_of_isKahler ℵ hinv hk p
        ((1 : ℂ) • stdTangentBasis ℵ n) (Complex.I • stdTangentBasis ℵ n)
        (ca • stdTangentBasis ℵ (Sum.inl i₁))
      simp only [Prod.smul_snd, hn_snd, ha_snd, smul_eq_mul, mul_one, mul_zero,
        ContinuousLinearMap.map_zero, add_zero] at hpde
      have hcomb1 : (fun s : ℂ ↦ (2 : ℂ)⁻¹ *
          (gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ n)
              ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₁)) s -
            Complex.I * gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ n)
              (Complex.I • stdTangentBasis ℵ (Sum.inl i₁)) s)) =
          fun s : ℂ ↦ Complex.I * gammaMatrix ℵ h s (Sum.inl i₁) n := by
        funext s
        rw [gammaPairFunc_basis, gammaPairFunc_basis, map_one, Complex.conj_I]
        ring_nf
        simp
        ring
      have hcomb2 : (fun s : ℂ ↦ (2 : ℂ)⁻¹ *
          (gammaPairFunc ℵ h ((1 : ℂ) • stdTangentBasis ℵ n)
              ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₁)) s -
            Complex.I * gammaPairFunc ℵ h ((1 : ℂ) • stdTangentBasis ℵ n)
              (Complex.I • stdTangentBasis ℵ (Sum.inl i₁)) s)) =
          fun s : ℂ ↦ -gammaMatrix ℵ h s (Sum.inl i₁) n := by
        funext s
        rw [gammaPairFunc_basis, gammaPairFunc_basis, map_one, Complex.conj_I]
        ring_nf
        simp [Complex.I_sq]
        ring
      have hf1 : fderiv ℝ (fun s : ℂ ↦ Complex.I * gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert =
          (2 : ℂ)⁻¹ •
            (fderiv ℝ (gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ n)
              ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₁))) p.vert -
            Complex.I • fderiv ℝ (gammaPairFunc ℵ h (Complex.I • stdTangentBasis ℵ n)
              (Complex.I • stdTangentBasis ℵ (Sum.inl i₁))) p.vert) := by
        rw [← hcomb1]
        exact (((hdiffPair n (Sum.inl i₁) Complex.I 1).hasFDerivAt.sub
          ((hdiffPair n (Sum.inl i₁) Complex.I Complex.I).hasFDerivAt.const_smul
            Complex.I)).const_smul (2 : ℂ)⁻¹).fderiv
      have hf2 : fderiv ℝ (fun s : ℂ ↦ -gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert =
          (2 : ℂ)⁻¹ •
            (fderiv ℝ (gammaPairFunc ℵ h ((1 : ℂ) • stdTangentBasis ℵ n)
              ((1 : ℂ) • stdTangentBasis ℵ (Sum.inl i₁))) p.vert -
            Complex.I • fderiv ℝ (gammaPairFunc ℵ h ((1 : ℂ) • stdTangentBasis ℵ n)
              (Complex.I • stdTangentBasis ℵ (Sum.inl i₁))) p.vert) := by
        rw [← hcomb2]
        exact (((hdiffPair n (Sum.inl i₁) 1 1).hasFDerivAt.sub
          ((hdiffPair n (Sum.inl i₁) 1 Complex.I).hasFDerivAt.const_smul
            Complex.I)).const_smul (2 : ℂ)⁻¹).fderiv
      have hR1 : fderiv ℝ (fun s : ℂ ↦ Complex.I * gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert =
          Complex.I • fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert :=
        ((wirtinger_gammaMatrix_entry ℵ h (Sum.inl i₁) n p.vert).1.hasFDerivAt.const_smul
          Complex.I).fderiv
      have hR2 : fderiv ℝ (fun s : ℂ ↦ -gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert =
          -fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert :=
        (wirtinger_gammaMatrix_entry ℵ h (Sum.inl i₁) n p.vert).1.hasFDerivAt.neg.fderiv
      have he1 := DFunLike.congr_fun hf1 1
      have he2 := DFunLike.congr_fun hf2 Complex.I
      rw [hR1] at he1
      rw [hR2] at he2
      simp only [smul_apply, sub_apply, neg_apply, smul_eq_mul] at he1 he2
      have hp1 := sub_eq_zero.mp (hpde 1)
      have hpI := sub_eq_zero.mp (hpde Complex.I)
      have hrel : Complex.I * fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert 1 +
          fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert Complex.I = 0 := by
        linear_combination he1 - he2 + (2 : ℂ)⁻¹ * hp1 - (2 : ℂ)⁻¹ * Complex.I * hpI
      calc
        (2 : ℂ)⁻¹ *
            (fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert 1 -
              Complex.I *
                fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert Complex.I)
          = (2 : ℂ)⁻¹ *
              (fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert 1 -
                Complex.I *
                  (-(Complex.I *
                    fderiv ℝ (fun s : ℂ ↦ gammaMatrix ℵ h s (Sum.inl i₁) n) p.vert 1))) := by
              rw [eq_neg_of_add_eq_zero_right hrel]
        _ = 0 := by
              ring_nf
              simp [Complex.I_sq]

/-- Antiholomorphic matrix PDE $\Gamma(p.\mathrm{vert}) (\overline{-J(\aleph)} \oplus 0) = 0$
derived from $d\omega = 0$ under standard Lean axioms. -/
theorem gammaMatrix_mul_neg_jordanBlockEmbed_conj_eq_zero (ℵ : MultFunc)
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) (p : SimpConnAlmostAbelian ℵ) :
    gammaMatrix ℵ h p.vert * (-jordanBlockEmbed ℵ).map conj = 0 :=
  (neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero_iff ℵ h p.vert).mp
    (neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero ℵ hinv hk p)

/-- Matrix cancellation equation $(-J(\aleph) \oplus 0)^\top \widehat{\omega} = 0$ obtained from
`\eqref{GammaiiiaEq}` by cancelling the invertible matrices $X(t)^\top$ and $\overline{X(t)}$
under standard Lean axioms. -/
theorem neg_jordanBlockEmbed_transpose_mul_omegaHatMatrix_eq_zero (ℵ : MultFunc)
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) :
    (-jordanBlockEmbed ℵ).transpose * omegaHatMatrix ℵ h = 0 := by
  have hgamma := neg_jordanBlockEmbed_transpose_mul_gammaMatrix_eq_zero ℵ hinv hk 1
  rw [gammaMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    commute_neg_jordanBlockEmbed_transpose_leftInvFormMatrix_transpose] at hgamma
  have hL : (leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).transpose *
      (leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).transpose = 1 := by
    rw [← Matrix.transpose_mul, leftInvFormMatrix_mul_leftInvVFMatrix, Matrix.transpose_one]
  have hR : ((leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj) *
      ((leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj) = 1 := by
    have hm := congrArg (fun M : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ ↦ M.map conj)
      (leftInvFormMatrix_mul_leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert)
    have hmul : (leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert *
        leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj =
        ((leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj) *
          ((leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj) :=
      Matrix.map_mul
    have hone : (1 : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ).map conj = 1 := by
      ext a b
      simp [Matrix.one_apply]
    exact hmul.symm.trans (hm.trans hone)
  calc
    (-jordanBlockEmbed ℵ).transpose * omegaHatMatrix ℵ h
      = 1 * ((-jordanBlockEmbed ℵ).transpose * omegaHatMatrix ℵ h) * 1 := by
          rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).transpose *
          (leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).transpose) *
          ((-jordanBlockEmbed ℵ).transpose * omegaHatMatrix ℵ h) *
          (((leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj) *
            ((leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj)) := by
          rw [hL, hR]
    _ = (leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).transpose *
          (((leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).transpose *
            (-jordanBlockEmbed ℵ).transpose * omegaHatMatrix ℵ h *
            (leftInvFormMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj)) *
          (leftInvVFMatrix ℵ (1 : SimpConnAlmostAbelian ℵ).vert).map conj := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [hgamma, Matrix.mul_zero, Matrix.zero_mul]

/-- First proof (Dolbeault / matrix PDE reduction) of the nonexistence of left-invariant Kähler
metrics on `SimpConnAlmostAbelian ℵ` for any non-Abelian multiplicity function `ℵ` under standard
Lean axioms. -/
theorem not_exists_isLeftInvariant_isKahler_proofI {ℵ : MultFunc}
    (hℵ : IsAlmostAbelianMult ℵ) :
    ¬ ∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      h.IsLeftInvariant ∧ h.IsKahler := by
  rintro ⟨h, hinv, hk⟩
  have h0 := neg_jordanBlockEmbed_transpose_mul_omegaHatMatrix_eq_zero ℵ hinv hk
  obtain ⟨u, hu⟩ := isUnit_omegaHatMatrix ℵ h
  have htr0 : (-jordanBlockEmbed ℵ).transpose = 0 := by
    calc
      (-jordanBlockEmbed ℵ).transpose
        = (-jordanBlockEmbed ℵ).transpose * (u.val * u.inv) := by
            rw [u.val_inv, Matrix.mul_one]
      _ = ((-jordanBlockEmbed ℵ).transpose * omegaHatMatrix ℵ h) * u.inv := by
            rw [hu, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hjb0 : jordanBlockEmbed ℵ = 0 := by
    have hneg := congrArg Matrix.transpose htr0
    simpa using hneg
  exact isAlmostAbelianMult_iff.mp hℵ (jordanBlockEmbed_eq_zero_iff.mp hjb0)

/-- Counterexample to the Hermitian claim `(omegaHatMatrix ℵ h)ᴴ = omegaHatMatrix ℵ h` in
`arXiv:2308.09203v1`, Proof I: for every `ℵ` and every `HermitianMetric` `h`,
`(omegaHatMatrix ℵ h)ᴴ ≠ omegaHatMatrix ℵ h` (since `omegaHatMatrix ℵ h` is skew-Hermitian and
nonzero). -/
theorem omegaHatMatrix_conjTranspose_ne_self (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    (omegaHatMatrix ℵ h)ᴴ ≠ omegaHatMatrix ℵ h := by
  intro heq
  have hneg : omegaHatMatrix ℵ h = 0 := by
    have hs := (conjTranspose_omegaHatMatrix ℵ h).symm.trans heq
    ext a b
    exact neg_eq_self.mp (congrFun (congrFun hs a) b)
  obtain ⟨u, hu⟩ := isUnit_omegaHatMatrix ℵ h
  have hu0 : u.val = 0 := hu.trans hneg
  have h10 : (1 : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ) = 0 := by
    simpa [hu0] using u.val_inv
  have h01 := congrFun (congrFun h10 (Sum.inr ())) (Sum.inr ())
  simp at h01

/-- Counterexample to the Hermitian claim `(gammaMatrix ℵ h t)ᴴ = gammaMatrix ℵ h t` in
`arXiv:2308.09203v1`, Proof I: for every `ℵ`, every `t : ℂ`, and every `HermitianMetric` `h`,
`(gammaMatrix ℵ h t)ᴴ ≠ gammaMatrix ℵ h t`. -/
theorem gammaMatrix_conjTranspose_ne_self (ℵ : MultFunc)
    (h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) (t : ℂ) :
    (gammaMatrix ℵ h t)ᴴ ≠ gammaMatrix ℵ h t := by
  intro heq
  have hneg : gammaMatrix ℵ h t = 0 := by
    have hs := (conjTranspose_gammaMatrix ℵ h t).symm.trans heq
    ext a b
    exact neg_eq_self.mp (congrFun (congrFun hs a) b)
  have h_entry := congrFun (congrFun hneg (Sum.inr ())) (Sum.inr ())
  rw [gammaMatrix_apply] at h_entry
  have hsum : (∑ i : FrameIdx ℵ, ∑ j : FrameIdx ℵ,
      omegaHatMatrix ℵ h i j * leftInvFormMatrix ℵ t i (Sum.inr ()) *
        conj (leftInvFormMatrix ℵ t j (Sum.inr ()))) =
      omegaHatMatrix ℵ h (Sum.inr ()) (Sum.inr ()) := by
    have hcol : ∀ k : FrameIdx ℵ,
        leftInvFormMatrix ℵ t k (Sum.inr ()) = if k = Sum.inr () then 1 else 0 := fun k ↦ by
      rw [leftInvFormMatrix_eq_fromBlocks]
      cases k <;> simp
    simp_rw [hcol]
    simp
  rw [hsum, omegaHatMatrix_apply, Matrix.zero_apply] at h_entry
  have hc : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  have hf0 : hermitianFrameMatrix ℵ h 1 (Sum.inr ()) (Sum.inr ()) = 0 :=
    (mul_eq_zero.mp h_entry).resolve_left hc
  have hpos := (posDef_hermitianFrameMatrix ℵ h 1).re_dotProduct_pos (x := Pi.single (Sum.inr ()) 1)
    (by intro hx; simpa using congrFun hx (Sum.inr ()))
  have hdot : (star (Pi.single (Sum.inr ()) 1 : FrameIdx ℵ → ℂ)) ⬝ᵥ
      (hermitianFrameMatrix ℵ h 1 *ᵥ Pi.single (Sum.inr ()) 1) =
      hermitianFrameMatrix ℵ h 1 (Sum.inr ()) (Sum.inr ()) := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hdot, hf0] at hpos
  simp at hpos

end Papers.arxiv_2308_09203

end
