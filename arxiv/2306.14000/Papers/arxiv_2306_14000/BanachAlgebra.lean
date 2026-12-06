module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14000.AdmissibleScale
public import Papers.arxiv_2306_14000.SymbolBridge

import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Banach $\star$-Algebra and Symbol Calculus for One-Dimensional Hausdorff Operators

This module formalizes Section 2 of E. Liflyand and A. Mirotin, *On Algebras of Hausdorff
Operators on the Real Line* (`main.tex`, `arXiv:2306.14000`):

1. **Symbol bridge to $C_0(\mathbb{R}, \mathbb{C})$ and $W_0(\mathbb{R})$**: under
   `IsAdmissibleScale a`, the true Mellin symbol components
   `truePhiPos` and `truePhiNeg` coincide with the angular Fourier transforms `fourierC₀Angle` of
   the Radon--Nikodym logarithmic pushforwards `pushforwardKernelPos` and `pushforwardKernelNeg`,
   yielding `C₀(ℝ, ℂ)` symbols `truePhiPosC₀`, `truePhiNegC₀` in `wienerSubalgebraAngle` and
   $2 \times 2$ matrix symbols `trueSymbolC₀ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)` and
   `trueSymbolMatC₀ : Matrix (Fin 2) (Fin 2) C₀(ℝ, ℂ)` intertwining `hausdorffOp` with
   `matrixMulOp` via `mellinSplitEquiv`.
2. **Subalgebra closure and commutativity**: closure of `hausdorffAlgebraSet` under operator
   multiplication and adjoint (`star`) via the convolution pullback formula, commutativity on
   `hausdorffAlgebraSet`, the bundled commutative non-unital $\star$-subalgebra
   `hausdorffSubalgebra`, and its `NonUnitalCommRing` structure.
3. **Symbol calculus homomorphism and norm isometry**: the injective isometric
   $\star$-algebra homomorphism `hausdorffSymbol` from
   `hausdorffSubalgebra a ha` into `C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)` (and `hausdorffSymbolMat` into
   `Matrix (Fin 2) (Fin 2) C₀(ℝ, ℂ)`).
4. **Absence of identity, non-closedness, and non-completeness**: `hausdorffSubalgebra a ha` has no
   left identity, excludes the identity operator on $L^2(\mathbb{R})$, is not norm-closed in
   $\mathcal{L}(L^2(\mathbb{R}))$, and is not a Banach algebra.
5. **Classical case (`a(u) = u⁻¹`) and non-degenerate witnesses**: specialization to
   `classicalHausdorffSubalgebra` and explicit non-degenerate witnesses with nonzero positive and
   negative kernel components for both `u ↦ u⁻¹` and the nonlinear admissible scale
   `u ↦ u⁻¹ + u⁻¹ ^ 3`.

## Main declarations

* `truePhiPos_eq_fourierC₀Angle`,
  `truePhiNeg_eq_fourierC₀Angle`, `truePhiPosC₀`,
  `truePhiNegC₀`, `trueSymbolC₀`,
  `trueSymbolMatC₀`,
  `mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp`,
  `hausdorffOp_pullbackKernel_eq_iff`: `C₀` symbol realization and pullback
  calculus.
* `hausdorffOp_mul_eq_pullback`, `hausdorffOp_star_eq_pullback`,
  `mul_mem_hausdorffAlgebraSet`, `star_mem_hausdorffAlgebraSet`,
  `hausdorffAlgebraSet_comm`, `hausdorffSubalgebra`,
  `hausdorffSubalgebra_mul_comm`,
  `instNonUnitalCommRingHausdorffSubalgebra`: non-unital commutative
  $\star$-subalgebra structure of $\mathcal{A}_a$.
* `hausdorffSymbol`, `hausdorffSymbolMat`,
  `hausdorffSymbol_hausdorffOp`,
  `hausdorffSymbol_pullbackKernel`, `hausdorffSymbol_mul`,
  `norm_hausdorffSymbol`, `isometry_hausdorffSymbol`,
  `hausdorffSymbol_injective`, `hausdorffSymbol_mat_eq`,
  `hausdorffSymbolMat_injective`: symbol calculus $\star$-homomorphism and
  isometry.
* `hausdorffSubalgebra_no_left_identity`,
  `one_notMem_hausdorffAlgebraSet`,
  `not_isClosed_hausdorffAlgebraSet`,
  `not_isComplete_hausdorffAlgebraSet`,
  `not_completeSpace_hausdorffSubalgebra`: non-unitality, non-closedness, and
  non-completeness of $\mathcal{A}_a$.
* `classicalHausdorffSubalgebra`,
  `classicalHausdorffAlgebraSet_comm`,
  `classicalHausdorffSubalgebra_no_left_identity`,
  `one_notMem_classicalHausdorffAlgebraSet`,
  `not_isClosed_classicalHausdorffAlgebraSet`,
  `not_isComplete_classicalHausdorffAlgebraSet`,
  `not_completeSpace_classicalHausdorffSubalgebra`: classical Hausdorff operator
  subalgebra $\mathcal{A}$ (`a(u) = u⁻¹`) and concrete non-degenerate witnesses on `u ↦ u⁻¹` and
  `u ↦ u⁻¹ + u⁻¹ ^ 3`.

## Source correspondence

* `main.tex` (`arXiv:2306.14000v1`):
  * Eq. (4) (`main.tex:122-131`): `hausdorffSymbol`,
    `hausdorffSymbolMat`, `hausdorffSymbol_mul`,
    `hausdorffSymbol_injective`, `hausdorffSymbolMat_injective`.
  * Lemma 1 (`main.tex:145-155`): `norm_hausdorffSymbol`,
    `isometry_hausdorffSymbol`.
  * Theorem 2 (`main.tex:159-233`): `hausdorffSubalgebra`,
    `hausdorffAlgebraSet_comm`, `hausdorffSubalgebra_mul_comm`,
    `hausdorffSubalgebra_no_left_identity`,
    `one_notMem_hausdorffAlgebraSet`,
    `not_isClosed_hausdorffAlgebraSet`.
  * Corollary (lines 236–237): `not_isComplete_hausdorffAlgebraSet`,
    `not_completeSpace_hausdorffSubalgebra`.
  * Example 1 (lines 243–247): `classicalHausdorffSubalgebra`,
    `classicalHausdorffAlgebraSet_comm`,
    `classicalHausdorffSubalgebra_no_left_identity`,
    `one_notMem_classicalHausdorffAlgebraSet`,
    `not_isClosed_classicalHausdorffAlgebraSet`,
    `not_isComplete_classicalHausdorffAlgebraSet`,
    `not_completeSpace_classicalHausdorffSubalgebra`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Matrix
  Matrix.Norms.L2Operator ZeroAtInfty

namespace Papers.arxiv_2306_14000

/-! ### Symbol Bridge to $C_0(\mathbb{R}, \mathbb{C})$ and $W_0(\mathbb{R})$ -/

section SymbolC0Bridge

/-- Agreement between the bounded continuous positive Mellin symbol component `truePhiPos` and the
`toBCF` coercion of the angular Fourier transform of `pushforwardKernelPos`. -/
theorem truePhiPos_eq_fourierC₀Angle (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int : ℝ →ᵇ ℂ) =
      (fourierC₀Angle (pushforwardKernelPos a ha K hK hK_int)).toBCF := by
  ext s
  rw [truePhiPos_apply, ZeroAtInftyContinuousMap.toBCF_apply,
    fourierC₀Angle_pushforwardKernelPos a ha]

/-- Agreement between the bounded continuous negative Mellin symbol component `truePhiNeg` and the
`toBCF` coercion of the angular Fourier transform of `pushforwardKernelNeg`. -/
theorem truePhiNeg_eq_fourierC₀Angle (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int : ℝ →ᵇ ℂ) =
      (fourierC₀Angle (pushforwardKernelNeg a ha K hK hK_int)).toBCF := by
  ext s
  rw [truePhiNeg_apply, ZeroAtInftyContinuousMap.toBCF_apply,
    fourierC₀Angle_pushforwardKernelNeg a ha]

/-- Positive-half-line Mellin symbol component $\widetilde{\varphi}_+$ as an element of
`C₀(ℝ, ℂ)`. -/
def truePhiPosC₀ (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : C₀(ℝ, ℂ) :=
  fourierC₀Angle (pushforwardKernelPos a ha K hK hK_int)

/-- Negative-half-line Mellin symbol component $\widetilde{\varphi}_-$ as an element of
`C₀(ℝ, ℂ)`. -/
def truePhiNegC₀ (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : C₀(ℝ, ℂ) :=
  fourierC₀Angle (pushforwardKernelNeg a ha K hK hK_int)

/-- True $2 \times 2$ circulant Mellin symbol $\widetilde{\Phi}$ as an element of
`C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)`. -/
def trueSymbolC₀ (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) :=
  circulantC₀ (truePhiPosC₀ a ha K hK hK_int) (truePhiNegC₀ a ha K hK hK_int)

/-- True $2 \times 2$ circulant Mellin symbol as a $2 \times 2$ matrix over `C₀(ℝ, ℂ)`. -/
def trueSymbolMatC₀ (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    Matrix (Fin 2) (Fin 2) C₀(ℝ, ℂ) :=
  mat2C0StarAlgEquiv (trueSymbolC₀ a ha K hK hK_int)

@[simp]
theorem truePhiPosC₀_apply (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    truePhiPosC₀ a ha K hK hK_int s =
      ∫ u in Set.Ioi (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [truePhiPosC₀]
  exact fourierC₀Angle_pushforwardKernelPos a ha K hK hK_int s

@[simp]
theorem truePhiNegC₀_apply (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    truePhiNegC₀ a ha K hK hK_int s =
      ∫ u in Set.Iio (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [truePhiNegC₀]
  exact fourierC₀Angle_pushforwardKernelNeg a ha K hK hK_int s

@[simp]
theorem trueSymbolC₀_apply (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    trueSymbolC₀ a _ha K hK hK_int s =
      circulantMat (truePhiPosC₀ a _ha K hK hK_int s) (truePhiNegC₀ a _ha K hK hK_int s) := by
  rw [trueSymbolC₀]
  exact circulantC₀_apply _ _ s

@[simp]
theorem trueSymbolMatC₀_apply (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (i j : Fin 2) (s : ℝ) :
    trueSymbolMatC₀ a _ha K hK hK_int i j s =
      if i = j then truePhiPosC₀ a _ha K hK hK_int s else truePhiNegC₀ a _ha K hK hK_int s := by
  rw [trueSymbolMatC₀, mat2C0StarAlgEquiv_apply, trueSymbolC₀_apply, circulantMat_apply]

/-- Identification of `truePhiPosC₀` as the angular Fourier transform of
`pushforwardKernelPos`. -/
theorem truePhiPosC₀_eq_fourierC₀Angle (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    truePhiPosC₀ a _ha K hK hK_int =
      fourierC₀Angle (pushforwardKernelPos a _ha K hK hK_int) := by
  rw [truePhiPosC₀]

/-- Identification of `truePhiNegC₀` as the angular Fourier transform of
`pushforwardKernelNeg`. -/
theorem truePhiNegC₀_eq_fourierC₀Angle (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    truePhiNegC₀ a _ha K hK hK_int =
      fourierC₀Angle (pushforwardKernelNeg a _ha K hK hK_int) := by
  rw [truePhiNegC₀]

@[simp]
theorem toBCF_truePhiPosC₀ (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (truePhiPosC₀ a ha K hK hK_int).toBCF =
      truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int := by
  rw [truePhiPosC₀]
  exact (truePhiPos_eq_fourierC₀Angle a ha K hK hK_int).symm

@[simp]
theorem toBCF_truePhiNegC₀ (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (truePhiNegC₀ a ha K hK hK_int).toBCF =
      truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int := by
  rw [truePhiNegC₀]
  exact (truePhiNeg_eq_fourierC₀Angle a ha K hK hK_int).symm

@[simp]
theorem toBCF_trueSymbolC₀ (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (trueSymbolC₀ a ha K hK hK_int).toBCF =
      trueSymbolBCF K a hK ha.measurable ha.ae_ne_zero hK_int := by
  ext s i j
  rw [ZeroAtInftyContinuousMap.toBCF_apply, trueSymbolC₀_apply a ha, trueSymbolBCF_apply,
    circulantMat_apply, circulantMat_apply]
  simp only [truePhiPosC₀_apply a ha, truePhiNegC₀_apply a ha, truePhiPos_apply, truePhiNeg_apply]

/-- The positive `C₀` symbol component of `hausdorffOp K a ...` belongs to
`wienerSubalgebraAngle`. -/
theorem truePhiPosC₀_mem_wienerSubalgebraAngle (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    truePhiPosC₀ a _ha K hK hK_int ∈ wienerSubalgebraAngle := by
  rw [truePhiPosC₀]
  exact fourierC₀Angle_mem_wienerSubalgebraAngle _

/-- The negative `C₀` symbol component of `hausdorffOp K a ...` belongs to
`wienerSubalgebraAngle`. -/
theorem truePhiNegC₀_mem_wienerSubalgebraAngle (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    truePhiNegC₀ a _ha K hK hK_int ∈ wienerSubalgebraAngle := by
  rw [truePhiNegC₀]
  exact fourierC₀Angle_mem_wienerSubalgebraAngle _

/-- Conjugation by `mellinSplitEquiv` carries `hausdorffOp K a ...` to `matrixMulOp` of the
`C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)` symbol `trueSymbolC₀ a ha K hK hK_int`. -/
theorem mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp (a : ℝ → ℝ)
    (ha : IsAdmissibleScale a) (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasHausdorffWeight K a) :
    mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) =
      matrixMulOp (trueSymbolC₀ a ha K hK hK_int) := by
  rw [conj_mellinSplitEquiv_hausdorffOp K a hK ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int,
    matrixMulOp_eq_matrixMulOpBCF, toBCF_trueSymbolC₀]

/-- The positive `C₀` symbol component of a `pullbackKernel a ha kPos kNeg` equals
`fourierC₀Angle kPos`. -/
@[simp]
theorem truePhiPosC₀_pullbackKernel (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    truePhiPosC₀ a _ha (pullbackKernel a _ha kPos kNeg)
        (measurable_pullbackKernel a _ha kPos kNeg)
        (hasHausdorffWeight_pullbackKernel a _ha kPos kNeg) =
      fourierC₀Angle kPos := by
  rw [truePhiPosC₀, pushforwardKernelPos_pullbackKernel]

/-- The negative `C₀` symbol component of a `pullbackKernel a ha kPos kNeg` equals
`fourierC₀Angle kNeg`. -/
@[simp]
theorem truePhiNegC₀_pullbackKernel (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    truePhiNegC₀ a _ha (pullbackKernel a _ha kPos kNeg)
        (measurable_pullbackKernel a _ha kPos kNeg)
        (hasHausdorffWeight_pullbackKernel a _ha kPos kNeg) =
      fourierC₀Angle kNeg := by
  rw [truePhiNegC₀, pushforwardKernelNeg_pullbackKernel]

/-- The full `C₀` matrix symbol of a `pullbackKernel a ha kPos kNeg` equals
`circulantC₀ (fourierC₀Angle kPos) (fourierC₀Angle kNeg)`. -/
@[simp]
theorem trueSymbolC₀_pullbackKernel (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    trueSymbolC₀ a _ha (pullbackKernel a _ha kPos kNeg)
        (measurable_pullbackKernel a _ha kPos kNeg)
        (hasHausdorffWeight_pullbackKernel a _ha kPos kNeg) =
      circulantC₀ (fourierC₀Angle kPos) (fourierC₀Angle kNeg) := by
  ext s i j
  rw [trueSymbolC₀_apply a _ha, circulantC₀_apply, truePhiPosC₀_pullbackKernel,
    truePhiNegC₀_pullbackKernel]

/-- Equality of generalized Hausdorff operators generated by `pullbackKernel` pairs is equivalent
to equality of the generating `L1ConvStarAlgebra ℝ` pairs. -/
theorem hausdorffOp_pullbackKernel_eq_iff (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (k₁ l₁ k₂ l₂ : L1ConvStarAlgebra ℝ) :
    hausdorffOp (pullbackKernel a ha k₁ l₁) a (measurable_pullbackKernel a ha k₁ l₁)
          ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha k₁ l₁) =
        hausdorffOp (pullbackKernel a ha k₂ l₂) a (measurable_pullbackKernel a ha k₂ l₂)
          ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha k₂ l₂) ↔
      k₁ = k₂ ∧ l₁ = l₂ := by
  rw [hausdorffOp_eq_iff_truePhi _ _ ha.measurable ha.ae_odd ha.ae_pos_Ioi _ _,
    ← toBCF_truePhiPosC₀ a ha, ← toBCF_truePhiPosC₀ a ha,
    ← toBCF_truePhiNegC₀ a ha, ← toBCF_truePhiNegC₀ a ha,
    truePhiPosC₀_pullbackKernel, truePhiPosC₀_pullbackKernel,
    truePhiNegC₀_pullbackKernel, truePhiNegC₀_pullbackKernel,
    (ZeroAtInftyContinuousMap.toBCF_injective ℝ ℂ).eq_iff,
    (ZeroAtInftyContinuousMap.toBCF_injective ℝ ℂ).eq_iff,
    fourierC₀Angle_injective.eq_iff, fourierC₀Angle_injective.eq_iff]

/-- A generalized Hausdorff operator with kernel `K` coincides with the pullback operator of
`(kPos, kNeg)` if and only if `(kPos, kNeg)` equals the logarithmic pushforwards of `K`. -/
theorem hausdorffOp_eq_pullbackKernel_iff (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int =
        hausdorffOp (pullbackKernel a ha kPos kNeg) a (measurable_pullbackKernel a ha kPos kNeg)
          ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha kPos kNeg) ↔
      pushforwardKernelPos a ha K hK hK_int = kPos ∧
        pushforwardKernelNeg a ha K hK hK_int = kNeg := by
  rw [hausdorffOp_eq_iff_truePhi _ _ ha.measurable ha.ae_odd ha.ae_pos_Ioi _ _,
    ← toBCF_truePhiPosC₀ a ha, ← toBCF_truePhiPosC₀ a ha,
    ← toBCF_truePhiNegC₀ a ha, ← toBCF_truePhiNegC₀ a ha,
    truePhiPosC₀_pullbackKernel, truePhiNegC₀_pullbackKernel,
    (ZeroAtInftyContinuousMap.toBCF_injective ℝ ℂ).eq_iff,
    (ZeroAtInftyContinuousMap.toBCF_injective ℝ ℂ).eq_iff]
  change fourierC₀Angle (pushforwardKernelPos a ha K hK hK_int) = fourierC₀Angle kPos ∧
      fourierC₀Angle (pushforwardKernelNeg a ha K hK hK_int) = fourierC₀Angle kNeg ↔ _
  rw [fourierC₀Angle_injective.eq_iff, fourierC₀Angle_injective.eq_iff]

end SymbolC0Bridge

/-! ### Multiplicative and Star Closure, Commutativity, and `hausdorffSubalgebra` -/

section SubalgebraStructure

/-- Composition of two generalized Hausdorff operators with the same admissible scaling `a` is a
generalized Hausdorff operator whose kernel is the logarithmic pullback of the circulant
convolution product. -/
theorem hausdorffOp_mul_eq_pullback (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K L : ℝ → ℂ) (hK : Measurable K) (hL : Measurable L)
    (hK_int : HasHausdorffWeight K a) (hL_int : HasHausdorffWeight L a) :
    hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int *
        hausdorffOp L a hL ha.measurable ha.ae_ne_zero hL_int =
      hausdorffOp
        (pullbackKernel a ha
          (pushforwardKernelPos a ha K hK hK_int * pushforwardKernelPos a ha L hL hL_int +
            pushforwardKernelNeg a ha K hK hK_int * pushforwardKernelNeg a ha L hL hL_int)
          (pushforwardKernelPos a ha K hK hK_int * pushforwardKernelNeg a ha L hL hL_int +
            pushforwardKernelNeg a ha K hK hK_int * pushforwardKernelPos a ha L hL hL_int))
        a (measurable_pullbackKernel a ha _ _) ha.measurable ha.ae_ne_zero
        (hasHausdorffWeight_pullbackKernel a ha _ _) := by
  refine EquivLike.injective mellinSplitEquiv.conjStarAlgEquiv ?_
  rw [map_mul mellinSplitEquiv.conjStarAlgEquiv,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp a ha K hK hK_int,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp a ha L hL hL_int,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp a ha _ _ _,
    ← map_mul matrixMulOp, trueSymbolC₀_pullbackKernel]
  congr 1
  ext s i j
  simp only [mul_apply, add_apply, trueSymbolC₀_apply, circulantC₀_apply, circulantMat_mul, map_add,
    map_mul, truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle]

/-- The adjoint (`star`) of a generalized Hausdorff operator with admissible scaling `a` is a
generalized Hausdorff operator whose kernel is the logarithmic pullback of the starred
`L1ConvStarAlgebra ℝ` kernels. -/
theorem hausdorffOp_star_eq_pullback (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    star (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) =
      hausdorffOp
        (pullbackKernel a ha
          (star (pushforwardKernelPos a ha K hK hK_int))
          (star (pushforwardKernelNeg a ha K hK hK_int)))
        a (measurable_pullbackKernel a ha _ _) ha.measurable ha.ae_ne_zero
        (hasHausdorffWeight_pullbackKernel a ha _ _) := by
  refine EquivLike.injective mellinSplitEquiv.conjStarAlgEquiv ?_
  rw [map_star mellinSplitEquiv.conjStarAlgEquiv,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp a ha K hK hK_int,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp a ha _ _ _,
    ← map_star matrixMulOp, trueSymbolC₀_pullbackKernel]
  congr 1
  ext s i j
  simp only [ZeroAtInftyContinuousMap.coe_star, Pi.star_apply, trueSymbolC₀_apply,
    circulantC₀_apply, circulantMat_star, map_star, truePhiPosC₀_eq_fourierC₀Angle,
    truePhiNegC₀_eq_fourierC₀Angle]

/-- Closure of `hausdorffAlgebraSet` under operator multiplication when `a` is admissible. -/
theorem mul_mem_hausdorffAlgebraSet {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    (h₂ : T₂ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    T₁ * T₂ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  rw [mem_hausdorffAlgebraSet_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨K, hK, hK_int, rfl⟩
  rcases h₂ with ⟨L, hL, hL_int, rfl⟩
  exact ⟨_, measurable_pullbackKernel a ha _ _, hasHausdorffWeight_pullbackKernel a ha _ _,
    hausdorffOp_mul_eq_pullback a ha K L hK hL hK_int hL_int⟩

/-- Closure of `hausdorffAlgebraSet` under operator adjoint (`star`) when `a` is admissible. -/
theorem star_mem_hausdorffAlgebraSet {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    star T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  rw [mem_hausdorffAlgebraSet_iff] at h ⊢
  rcases h with ⟨K, hK, hK_int, rfl⟩
  exact ⟨_, measurable_pullbackKernel a ha _ _, hasHausdorffWeight_pullbackKernel a ha _ _,
    hausdorffOp_star_eq_pullback a ha K hK hK_int⟩

/-- Commutativity of operators in `hausdorffAlgebraSet` when `a` is admissible. -/
theorem hausdorffAlgebraSet_comm {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    (h₂ : T₂ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    T₁ * T₂ = T₂ * T₁ := by
  rw [mem_hausdorffAlgebraSet_iff] at h₁ h₂
  rcases h₁ with ⟨K, hK, hK_int, rfl⟩
  rcases h₂ with ⟨L, hL, hL_int, rfl⟩
  exact hausdorffOp_comm K L a hK hL ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int hL_int

/-- The non-unital complex $\star$-subalgebra $\mathcal{A}_a$ of bounded linear operators on
$L^2(\mathbb{R})$ formed by generalized Hausdorff operators with admissible scaling `a`. -/
def hausdorffSubalgebra (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    NonUnitalStarSubalgebra ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero
  zero_mem' := zero_mem_hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero
  add_mem' h₁ h₂ := add_mem_hausdorffAlgebraSet h₁ h₂
  mul_mem' h₁ h₂ := mul_mem_hausdorffAlgebraSet ha h₁ h₂
  smul_mem' c _ h := smul_mem_hausdorffAlgebraSet c h
  star_mem' h := star_mem_hausdorffAlgebraSet ha h

@[simp]
theorem coe_hausdorffSubalgebra (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) :
    ((hausdorffSubalgebra a _ha : NonUnitalStarSubalgebra ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) :
      Set (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) =
      hausdorffAlgebraSet a _ha.measurable _ha.ae_ne_zero := by
  rw [hausdorffSubalgebra]
  rfl

@[simp]
theorem mem_hausdorffSubalgebra_iff (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    T ∈ hausdorffSubalgebra a ha ↔ T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  rw [← SetLike.mem_coe, coe_hausdorffSubalgebra a ha]

/-- Multiplication in `hausdorffSubalgebra a ha` is commutative. -/
theorem hausdorffSubalgebra_mul_comm (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T₁ T₂ : hausdorffSubalgebra a ha) : T₁ * T₂ = T₂ * T₁ :=
  Subtype.ext (hausdorffAlgebraSet_comm ha
    ((mem_hausdorffSubalgebra_iff a ha _).mp T₁.2)
    ((mem_hausdorffSubalgebra_iff a ha _).mp T₂.2))

/-- Commutative non-unital ring instance on `hausdorffSubalgebra a ha`, extending the
`NonUnitalStarSubalgebra` ring instance without a typeclass diamond. -/
instance instNonUnitalCommRingHausdorffSubalgebra (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    NonUnitalCommRing (hausdorffSubalgebra a ha) :=
  { (inferInstance : NonUnitalRing (hausdorffSubalgebra a ha)) with
    mul_comm := hausdorffSubalgebra_mul_comm a ha }

example (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    (instNonUnitalCommRingHausdorffSubalgebra a ha).toNonUnitalRing =
      NonUnitalStarSubalgebra.toNonUnitalRing (hausdorffSubalgebra a ha) :=
  rfl

example (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    (instNonUnitalCommRingHausdorffSubalgebra a ha).toAddCommGroup =
      (inferInstance : AddCommGroup (hausdorffSubalgebra a ha)) :=
  rfl

example (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    (instNonUnitalCommRingHausdorffSubalgebra a ha).toMul =
      (inferInstance : Mul (hausdorffSubalgebra a ha)) :=
  rfl

end SubalgebraStructure

/-! ### Symbol Calculus Homomorphism and Exact Isometry -/

section SymbolHomomorphism

private lemma matrixMulOp_injective :
    Function.Injective (matrixMulOp :
      C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) →
        (Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) →L[ℂ]
          Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ))) := by
  intro Φ Ψ h
  have h0 : matrixMulOp (Φ - Ψ) = 0 := by rw [map_sub, h, sub_self]
  have hnorm : ‖Φ - Ψ‖ = 0 := by rw [← norm_matrixMulOp, h0, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private noncomputable def symbolOfMem {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) :=
  let h := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hT
  trueSymbolC₀ a ha h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose

private lemma symbolOfMem_hausdorffOp {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    {K : ℝ → ℂ} (hK : Measurable K) (hK_int : HasHausdorffWeight K a)
    (hEq : T = hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) :
    symbolOfMem ha hT = trueSymbolC₀ a ha K hK hK_int := by
  rw [symbolOfMem]
  let h := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hT
  let K₀ := h.choose
  let hK₀ := h.choose_spec.choose
  let hW₀ := h.choose_spec.choose_spec.choose
  have hT₀ : T = hausdorffOp K₀ a hK₀ ha.measurable ha.ae_ne_zero hW₀ :=
    h.choose_spec.choose_spec.choose_spec
  have hOp : hausdorffOp K₀ a hK₀ ha.measurable ha.ae_ne_zero hW₀ =
      hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int := hT₀.symm.trans hEq
  have hM : matrixMulOp (trueSymbolC₀ a ha K₀ hK₀ hW₀) =
      matrixMulOp (trueSymbolC₀ a ha K hK hK_int) := by
    rw [← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp,
      ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp, hOp]
  exact matrixMulOp_injective hM

private lemma matrixMulOp_symbolOfSub {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) :
    matrixMulOp (symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)) =
      mellinSplitEquiv.conjStarAlgEquiv
        (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
  have hT := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)
  rcases hT with ⟨K, hK, hK_int, hEq⟩
  rw [symbolOfMem_hausdorffOp ha _ hK hK_int hEq, hEq,
    mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp]

private lemma trueSymbolC₀_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    trueSymbolC₀ a ha 0 measurable_zero (HasHausdorffWeight.zero a) = 0 := by
  ext s i j
  rw [trueSymbolC₀_apply, zero_apply, Matrix.zero_apply,
    truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle,
    pushforwardKernelPos_zero, pushforwardKernelNeg_zero,
    map_zero, zero_apply, circulantMat_zero, Matrix.zero_apply]

private lemma trueSymbolC₀_add {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {K₁ K₂ : ℝ → ℂ} (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    trueSymbolC₀ a ha (K₁ + K₂) (hK₁.add hK₂) (h₁.add h₂) =
      trueSymbolC₀ a ha K₁ hK₁ h₁ + trueSymbolC₀ a ha K₂ hK₂ h₂ := by
  ext s
  rw [trueSymbolC₀_apply, add_apply, trueSymbolC₀_apply, trueSymbolC₀_apply,
    circulantMat_add, truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle,
    pushforwardKernelPos_add, pushforwardKernelNeg_add, map_add, map_add, add_apply, add_apply,
    truePhiPosC₀_eq_fourierC₀Angle, truePhiPosC₀_eq_fourierC₀Angle,
    truePhiNegC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle]

private lemma trueSymbolC₀_smul {a : ℝ → ℝ} (ha : IsAdmissibleScale a) (c : ℂ)
    {K : ℝ → ℂ} (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    trueSymbolC₀ a ha (c • K) (hK.const_smul c) (hK_int.smul c) =
      c • trueSymbolC₀ a ha K hK hK_int := by
  ext s
  rw [trueSymbolC₀_apply, smul_apply, trueSymbolC₀_apply, circulantMat_smul,
    truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle,
    pushforwardKernelPos_smul, pushforwardKernelNeg_smul, map_smul, map_smul,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle]

private lemma symbolOfSub_zero {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp (0 : hausdorffSubalgebra a ha).2) =
      0 := by
  rw [symbolOfMem_hausdorffOp ha _ measurable_zero (HasHausdorffWeight.zero a)
      (by rw [ZeroMemClass.coe_zero, hausdorffOp_zero]),
    trueSymbolC₀_zero]

private lemma symbolOfSub_add {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    (T₁ T₂ : hausdorffSubalgebra a ha) :
    symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp (T₁ + T₂).2) =
      symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T₁.2) +
        symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T₂.2) := by
  obtain ⟨K₁, hK₁, hW₁, h₁⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp T₁.2)
  obtain ⟨K₂, hK₂, hW₂, h₂⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp T₂.2)
  rw [symbolOfMem_hausdorffOp ha _ hK₁ hW₁ h₁, symbolOfMem_hausdorffOp ha _ hK₂ hW₂ h₂,
    symbolOfMem_hausdorffOp ha _ (hK₁.add hK₂) (hW₁.add hW₂)
      (by rw [NonUnitalStarSubalgebra.coe_add, h₁, h₂, hausdorffOp_add]),
    trueSymbolC₀_add]

private lemma symbolOfSub_mul {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    (T₁ T₂ : hausdorffSubalgebra a ha) :
    symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp (T₁ * T₂).2) =
      symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T₁.2) *
        symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T₂.2) := by
  obtain ⟨K₁, hK₁, hW₁, h₁⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp T₁.2)
  obtain ⟨K₂, hK₂, hW₂, h₂⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp T₂.2)
  rw [symbolOfMem_hausdorffOp ha _ hK₁ hW₁ h₁, symbolOfMem_hausdorffOp ha _ hK₂ hW₂ h₂,
    symbolOfMem_hausdorffOp ha _ (measurable_pullbackKernel a ha _ _)
      (hasHausdorffWeight_pullbackKernel a ha _ _)
      (by rw [NonUnitalStarSubalgebra.coe_mul, h₁, h₂, hausdorffOp_mul_eq_pullback]),
    trueSymbolC₀_pullbackKernel]
  ext s i j
  simp only [mul_apply, add_apply, trueSymbolC₀_apply, circulantC₀_apply, circulantMat_mul, map_add,
    map_mul, truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle]

private lemma symbolOfSub_smul {a : ℝ → ℝ} (ha : IsAdmissibleScale a) (c : ℂ)
    (T : hausdorffSubalgebra a ha) :
    symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp (c • T).2) =
      c • symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T.2) := by
  obtain ⟨K, hK, hW, h⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)
  rw [symbolOfMem_hausdorffOp ha _ hK hW h,
    symbolOfMem_hausdorffOp ha _ (hK.const_smul c) (hW.smul c)
      (by rw [NonUnitalStarSubalgebra.coe_smul, h, hausdorffOp_smul]),
    trueSymbolC₀_smul]

private lemma symbolOfSub_star {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) :
    symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp (star T).2) =
      star (symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)) := by
  obtain ⟨K, hK, hW, h⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)
  rw [symbolOfMem_hausdorffOp ha _ hK hW h,
    symbolOfMem_hausdorffOp ha _ (measurable_pullbackKernel a ha _ _)
      (hasHausdorffWeight_pullbackKernel a ha _ _)
      (by rw [StarMemClass.coe_star, h, hausdorffOp_star_eq_pullback]),
    trueSymbolC₀_pullbackKernel]
  ext s i j
  simp only [ZeroAtInftyContinuousMap.coe_star, Pi.star_apply, trueSymbolC₀_apply,
    circulantC₀_apply, circulantMat_star, map_star, truePhiPosC₀_eq_fourierC₀Angle,
    truePhiNegC₀_eq_fourierC₀Angle]

/-- The symbol calculus map $\mathrm{Smb} : \mathcal{A}_a \to C_0(\mathbb{R}, M_2(\mathbb{C}))$
sending a generalized Hausdorff operator to its $2 \times 2$ circulant Mellin symbol, as a
non-unital $\mathbb{C}$-$\star$-algebra homomorphism. -/
def hausdorffSymbol (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    hausdorffSubalgebra a ha →⋆ₙₐ[ℂ] C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun T := symbolOfMem ha ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)
  map_zero' := symbolOfSub_zero ha
  map_add' := symbolOfSub_add ha
  map_mul' := symbolOfSub_mul ha
  map_smul' := symbolOfSub_smul ha
  map_star' := symbolOfSub_star ha

/-- Evaluation of `hausdorffSymbol a ha` on `hausdorffOp K a ...` equals `trueSymbolC₀ a ha K ...`.
-/
@[simp]
theorem hausdorffSymbol_hausdorffOp (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    hausdorffSymbol a ha
        ⟨hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int,
          (mem_hausdorffSubalgebra_iff a ha _).mpr
            (hausdorffOp_mem_hausdorffAlgebraSet K a hK ha.measurable ha.ae_ne_zero hK_int)⟩ =
      trueSymbolC₀ a ha K hK hK_int := by
  rw [hausdorffSymbol]
  exact symbolOfMem_hausdorffOp ha
    ((mem_hausdorffSubalgebra_iff a ha _).mp
      ((mem_hausdorffSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet K a hK ha.measurable ha.ae_ne_zero hK_int)))
    hK hK_int rfl

/-- Evaluation of `hausdorffSymbol a ha` on a `pullbackKernel a ha kPos kNeg` operator equals
`circulantC₀ (fourierC₀Angle kPos) (fourierC₀Angle kNeg)`. -/
theorem hausdorffSymbol_pullbackKernel (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    hausdorffSymbol a ha
        ⟨hausdorffOp (pullbackKernel a ha kPos kNeg) a
            (measurable_pullbackKernel a ha kPos kNeg) ha.measurable ha.ae_ne_zero
            (hasHausdorffWeight_pullbackKernel a ha kPos kNeg),
          (mem_hausdorffSubalgebra_iff a ha _).mpr
            (hausdorffOp_mem_hausdorffAlgebraSet _ a _ ha.measurable ha.ae_ne_zero _)⟩ =
      circulantC₀ (fourierC₀Angle kPos) (fourierC₀Angle kNeg) := by
  rw [hausdorffSymbol_hausdorffOp a ha, trueSymbolC₀_pullbackKernel]

/-- Multiplicativity of `hausdorffSymbol a ha`. -/
theorem hausdorffSymbol_mul (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T₁ T₂ : hausdorffSubalgebra a ha) :
    hausdorffSymbol a ha (T₁ * T₂) = hausdorffSymbol a ha T₁ * hausdorffSymbol a ha T₂ :=
  map_mul (hausdorffSymbol a ha) T₁ T₂

/-- Intertwining identity `matrixMulOp (hausdorffSymbol a ha T) = mellinSplitEquiv.conj T`. -/
theorem matrixMulOp_hausdorffSymbol (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) :
    matrixMulOp (hausdorffSymbol a ha T) =
      mellinSplitEquiv.conjStarAlgEquiv
        (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [hausdorffSymbol]
  exact matrixMulOp_symbolOfSub ha T

/-- Exact norm isometry of `hausdorffSymbol`:
`‖hausdorffSymbol a ha T‖ = ‖(T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume)‖`. -/
theorem norm_hausdorffSymbol (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) :
    ‖hausdorffSymbol a ha T‖ =
      ‖(T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))‖ := by
  rcases T with ⟨T₀, hT₀⟩
  have hmem := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSubalgebra_iff a ha _).mp hT₀)
  rcases hmem with ⟨K, hK, hK_int, rfl⟩
  rw [hausdorffSymbol_hausdorffOp,
    ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, toBCF_trueSymbolC₀,
    norm_hausdorffOp_eq_trueSymbol K a hK ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int]

/-- `hausdorffSymbol a ha` is an isometry from `hausdorffSubalgebra a ha` into
`C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem isometry_hausdorffSymbol (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    Isometry (hausdorffSymbol a ha) := by
  refine Isometry.of_dist_eq fun T₁ T₂ ↦ ?_
  rw [dist_eq_norm, ← map_sub, norm_hausdorffSymbol a ha (T₁ - T₂),
    NonUnitalStarSubalgebra.coe_sub, ← dist_eq_norm]
  rfl

/-- `hausdorffSymbol a ha` is injective. -/
theorem hausdorffSymbol_injective (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    Function.Injective (hausdorffSymbol a ha) :=
  (isometry_hausdorffSymbol a ha).injective

/-- Matrix-valued symbol calculus homomorphism
`hausdorffSymbolMat : hausdorffSubalgebra a ha →⋆ₙₐ[ℂ] Matrix (Fin 2) (Fin 2) C₀(ℝ, ℂ)`. -/
def hausdorffSymbolMat (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    hausdorffSubalgebra a ha →⋆ₙₐ[ℂ] Matrix (Fin 2) (Fin 2) C₀(ℝ, ℂ) :=
  mat2C0StarAlgEquiv.toNonUnitalStarAlgHom.comp (hausdorffSymbol a ha)

/-- Compatibility between `hausdorffSymbolMat` and `hausdorffSymbol` via `mat2C0StarAlgEquiv`. -/
theorem hausdorffSymbol_mat_eq (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a _ha) :
    hausdorffSymbolMat a _ha T = mat2C0StarAlgEquiv (hausdorffSymbol a _ha T) := by
  rw [hausdorffSymbolMat]
  rfl

/-- Evaluation of `hausdorffSymbolMat a ha` on `hausdorffOp K a ...` equals
`trueSymbolMatC₀ a ha K ...`. -/
@[simp]
theorem hausdorffSymbolMat_hausdorffOp (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    hausdorffSymbolMat a ha
        ⟨hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int,
          (mem_hausdorffSubalgebra_iff a ha _).mpr
            (hausdorffOp_mem_hausdorffAlgebraSet K a hK ha.measurable ha.ae_ne_zero hK_int)⟩ =
      trueSymbolMatC₀ a ha K hK hK_int := by
  rw [hausdorffSymbol_mat_eq a ha, hausdorffSymbol_hausdorffOp, trueSymbolMatC₀]

/-- `hausdorffSymbolMat a ha` is injective. -/
theorem hausdorffSymbolMat_injective (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    Function.Injective (hausdorffSymbolMat a ha) :=
  mat2C0StarAlgEquiv.injective.comp (hausdorffSymbol_injective a ha)

end SymbolHomomorphism

/-! ### Non-Unitality, Non-Closedness, and Non-Completeness -/

section BanachFailure

/-- `hausdorffSubalgebra a ha` has no left (hence no two-sided) multiplicative identity. -/
theorem hausdorffSubalgebra_no_left_identity (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (U : hausdorffSubalgebra a ha) :
    ∃ T : hausdorffSubalgebra a ha, U * T ≠ T := by
  rcases U with ⟨U₀, hU₀⟩
  have hmem := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp
    ((mem_hausdorffSubalgebra_iff a ha _).mp hU₀)
  rcases hmem with ⟨K, hK, hK_int, rfl⟩
  let u : wienerSubalgebraAngle :=
    ⟨truePhiPosC₀ a ha K hK hK_int, truePhiPosC₀_mem_wienerSubalgebraAngle a ha K hK hK_int⟩
  obtain ⟨f, hf⟩ := wienerSubalgebraAngle_no_left_identity u
  obtain ⟨k, hk⟩ := (mem_wienerSubalgebraAngle_iff _).mp f.2
  refine ⟨⟨hausdorffOp (pullbackKernel a ha k 0) a (measurable_pullbackKernel a ha k 0)
      ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha k 0),
    (mem_hausdorffSubalgebra_iff a ha _).mpr
      (hausdorffOp_mem_hausdorffAlgebraSet _ a _ ha.measurable ha.ae_ne_zero _)⟩, ?_⟩
  intro hmul
  apply hf
  apply Subtype.ext
  ext s
  have hsym := congrArg (fun S : hausdorffSubalgebra a ha ↦ hausdorffSymbol a ha S s 0 0) hmul
  rw [hausdorffSymbol_mul, FunLike.coe_mul, Pi.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, hausdorffSymbol_hausdorffOp, hausdorffSymbol_pullbackKernel] at hsym
  simp only [trueSymbolC₀_apply, circulantC₀_apply, circulantMat_apply, map_zero,
    zero_apply, mul_zero, add_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq, hk] at hsym
  exact hsym

/-- The identity operator on $L^2(\mathbb{R})$ does not belong to `hausdorffAlgebraSet`. -/
theorem one_notMem_hausdorffAlgebraSet (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∉
      hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  intro h1
  rw [mem_hausdorffAlgebraSet_iff] at h1
  rcases h1 with ⟨K, hK, hK_int, h1⟩
  let Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ :=
    1 - (trueSymbolC₀ a ha K hK hK_int).toBCF
  have hM : matrixMulOpBCF Φ = 0 := by
    rw [show Φ = 1 - (trueSymbolC₀ a ha K hK hK_int).toBCF from rfl, map_sub, map_one,
      ← matrixMulOp_eq_matrixMulOpBCF, ← mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp, ← h1,
      map_one, sub_self]
  have hΦ : Φ = 0 := by
    have hn : ‖Φ‖ = 0 := by rw [← norm_matrixMulOpBCF, hM, norm_zero]
    exact norm_eq_zero.mp hn
  have hsym : (trueSymbolC₀ a ha K hK hK_int).toBCF = 1 :=
    (sub_eq_zero.mp hΦ).symm
  obtain ⟨s, hs⟩ := Real.exists_ne_one_of_zeroAtInfty (truePhiPosC₀ a ha K hK hK_int)
  apply hs
  have h00 := congrArg (fun Ψ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Ψ s 0 0) hsym
  simpa only [ZeroAtInftyContinuousMap.toBCF_apply, trueSymbolC₀_apply, circulantMat_apply,
    ↓reduceIte, FunLike.coe_one, Pi.one_apply, Matrix.one_apply_eq] using h00

private lemma isometry_circulantC₀_zero_right :
    Isometry (fun g : C₀(ℝ, ℂ) ↦ circulantC₀ g 0) := by
  refine Isometry.of_dist_eq fun g₁ g₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : circulantC₀ g₁ 0 - circulantC₀ g₂ 0 = circulantC₀ (g₁ - g₂) 0 := by
    ext s i j
    simp only [sub_apply, circulantC₀_apply, zero_apply, Matrix.sub_apply, circulantMat_apply]
    split_ifs <;> simp
  rw [hsub]
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun s ↦ ?_
    rw [circulantC₀_apply, zero_apply, norm_circulantMat, add_zero, sub_zero, max_self]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm (g₁ - g₂) s
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun s ↦ ?_
    have hs := ZeroAtInftyContinuousMap.norm_coe_le_norm (circulantC₀ (g₁ - g₂) 0) s
    simpa only [circulantC₀_apply, zero_apply, norm_circulantMat, add_zero, sub_zero,
      max_self] using hs

/-- `hausdorffAlgebraSet` is not closed in the operator norm topology on
$\mathcal{L}(L^2(\mathbb{R}))$. -/
theorem not_isClosed_hausdorffAlgebraSet (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    ¬ IsClosed (hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) := by
  intro hclosed
  have hex : ∃ f : C₀(ℝ, ℂ),
      f ∈ closure (wienerSubalgebraAngle : Set C₀(ℝ, ℂ)) \
        (wienerSubalgebraAngle : Set C₀(ℝ, ℂ)) := by
    by_contra hnot
    push Not at hnot
    apply not_isClosed_wienerSubalgebraAngle
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm (fun f hf ↦ ?_) subset_closure
    by_contra hf_not
    exact hnot f ⟨hf, hf_not⟩
  rcases hex with ⟨f, hf_clos, hf_notMem⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hf_clos
  have hk_ex : ∀ n : ℕ, ∃ k : L1ConvStarAlgebra ℝ, fourierC₀Angle k = u n := fun n ↦
    (mem_wienerSubalgebraAngle_iff _).mp (hu_mem n)
  choose k hk using hk_ex
  let T : ℕ → hausdorffSubalgebra a ha := fun n ↦
    ⟨hausdorffOp (pullbackKernel a ha (k n) 0) a (measurable_pullbackKernel a ha (k n) 0)
        ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha (k n) 0),
      (mem_hausdorffSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet _ a _ ha.measurable ha.ae_ne_zero _)⟩
  have hdist_T : ∀ m n : ℕ,
      dist ((T m : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)))
        (T n : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        dist (u m) (u n) := by
    intro m n
    change dist (T m) (T n) = dist (u m) (u n)
    rw [← (isometry_hausdorffSymbol a ha).dist_eq (T m) (T n)]
    dsimp only [T]
    rw [hausdorffSymbol_pullbackKernel, hausdorffSymbol_pullbackKernel, map_zero, hk m, hk n]
    exact isometry_circulantC₀_zero_right.dist_eq (u m) (u n)
  have hT_cauchy :
      CauchySeq
        (fun n ↦ (T n : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [hdist_T m n]; exact hN m hm n hn⟩
  obtain ⟨L₀, hL₀_lim⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  have hL₀_mem : L₀ ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero :=
    hclosed.mem_of_tendsto hL₀_lim
      (Eventually.of_forall fun n ↦ (mem_hausdorffSubalgebra_iff a ha _).mp (T n).2)
  let L : hausdorffSubalgebra a ha := ⟨L₀, (mem_hausdorffSubalgebra_iff a ha _).mpr hL₀_mem⟩
  have hL_lim : Tendsto T atTop (𝓝 L) := tendsto_subtype_rng.mpr hL₀_lim
  have hsym_lim₁ : Tendsto (fun n ↦ hausdorffSymbol a ha (T n)) atTop
      (𝓝 (hausdorffSymbol a ha L)) :=
    ((isometry_hausdorffSymbol a ha).continuous.tendsto L).comp hL_lim
  have hsym_lim₂ : Tendsto (fun n ↦ hausdorffSymbol a ha (T n)) atTop
      (𝓝 (circulantC₀ f 0)) := by
    have heq : (fun n ↦ hausdorffSymbol a ha (T n)) = fun n ↦ circulantC₀ (u n) 0 := by
      funext n
      dsimp only [T]
      rw [hausdorffSymbol_pullbackKernel, map_zero, hk n]
    rw [heq]
    exact (isometry_circulantC₀_zero_right.continuous.tendsto f).comp hu_lim
  have hsym_eq : hausdorffSymbol a ha L = circulantC₀ f 0 :=
    tendsto_nhds_unique hsym_lim₁ hsym_lim₂
  have hL_ex := (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hL₀_mem
  rcases hL_ex with ⟨K_L, hK_L, hK_L_int, hL_eq⟩
  have hL_sub : L = ⟨hausdorffOp K_L a hK_L ha.measurable ha.ae_ne_zero hK_L_int,
      (mem_hausdorffSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet K_L a hK_L ha.measurable ha.ae_ne_zero hK_L_int)⟩ :=
    Subtype.ext hL_eq
  rw [hL_sub, hausdorffSymbol_hausdorffOp] at hsym_eq
  have hf_eq : f = truePhiPosC₀ a ha K_L hK_L hK_L_int := by
    ext s
    have h00 := congrArg (fun Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ↦ Φ s 0 0) hsym_eq
    simpa only [trueSymbolC₀_apply, circulantC₀_apply, circulantMat_apply, ↓reduceIte]
      using h00.symm
  rw [hf_eq] at hf_notMem
  exact hf_notMem (truePhiPosC₀_mem_wienerSubalgebraAngle a ha K_L hK_L hK_L_int)

/-- `hausdorffAlgebraSet` is not complete in the operator norm topology on
$\mathcal{L}(L^2(\mathbb{R}))$. -/
theorem not_isComplete_hausdorffAlgebraSet (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    ¬ IsComplete (hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) := fun hcomp ↦
  not_isClosed_hausdorffAlgebraSet a ha hcomp.isClosed

/-- `hausdorffSubalgebra a ha` is not a complete normed algebra (not Banach). -/
theorem not_completeSpace_hausdorffSubalgebra (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    ¬ CompleteSpace (hausdorffSubalgebra a ha) := by
  intro hcomp
  apply not_isComplete_hausdorffAlgebraSet a ha
  rw [← coe_hausdorffSubalgebra a ha]
  exact completeSpace_coe_iff_isComplete.mp hcomp

end BanachFailure

/-! ### Classical Hausdorff Algebra (`a(u) = u⁻¹`) and Non-Degenerate Witnesses -/

section ClassicalAndWitnesses

/-- The non-unital complex $\star$-subalgebra $\mathcal{A}$ of classical Hausdorff operators
`hausdorffClassicalOp K` on $L^2(\mathbb{R})$ (`a(u) = u⁻¹`). -/
def classicalHausdorffSubalgebra :
    NonUnitalStarSubalgebra ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  (hausdorffSubalgebra (fun u ↦ u⁻¹) isAdmissibleScale_inv).copy
    classicalHausdorffAlgebraSet
    (by
      rw [coe_hausdorffSubalgebra]
      exact classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero)

@[simp]
theorem coe_classicalHausdorffSubalgebra :
    ((classicalHausdorffSubalgebra : NonUnitalStarSubalgebra ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) :
      Set (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) =
      classicalHausdorffAlgebraSet := by
  rw [classicalHausdorffSubalgebra, NonUnitalStarSubalgebra.coe_copy]

@[simp]
theorem mem_classicalHausdorffSubalgebra_iff
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    T ∈ classicalHausdorffSubalgebra ↔ T ∈ classicalHausdorffAlgebraSet := by
  rw [← SetLike.mem_coe, coe_classicalHausdorffSubalgebra]

/-- Identification between `classicalHausdorffSubalgebra` and `hausdorffSubalgebra` at
`a(u) = u⁻¹`. -/
theorem classicalHausdorffSubalgebra_eq :
    classicalHausdorffSubalgebra =
      hausdorffSubalgebra (fun u ↦ u⁻¹) isAdmissibleScale_inv := by
  rw [classicalHausdorffSubalgebra]
  exact NonUnitalStarSubalgebra.copy_eq _ _ _

private lemma mem_classical_iff_mem_inv
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    T ∈ classicalHausdorffSubalgebra ↔
      T ∈ hausdorffSubalgebra (fun u ↦ u⁻¹) isAdmissibleScale_inv := by
  rw [mem_classicalHausdorffSubalgebra_iff, mem_hausdorffSubalgebra_iff,
    classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero]

/-- Commutativity of `classicalHausdorffAlgebraSet`. -/
theorem classicalHausdorffAlgebraSet_comm
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : T₁ ∈ classicalHausdorffAlgebraSet) (h₂ : T₂ ∈ classicalHausdorffAlgebraSet) :
    T₁ * T₂ = T₂ * T₁ := by
  rw [classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero] at h₁ h₂
  exact hausdorffAlgebraSet_comm isAdmissibleScale_inv h₁ h₂

/-- Commutative non-unital ring instance on `classicalHausdorffSubalgebra`, extending the
`NonUnitalStarSubalgebra` ring instance without a typeclass diamond. -/
instance instNonUnitalCommRingClassicalHausdorffSubalgebra :
    NonUnitalCommRing classicalHausdorffSubalgebra :=
  { (inferInstance : NonUnitalRing classicalHausdorffSubalgebra) with
    mul_comm := fun T₁ T₂ ↦ Subtype.ext (classicalHausdorffAlgebraSet_comm
      ((mem_classicalHausdorffSubalgebra_iff _).mp T₁.2)
      ((mem_classicalHausdorffSubalgebra_iff _).mp T₂.2)) }

example :
    instNonUnitalCommRingClassicalHausdorffSubalgebra.toNonUnitalRing =
      NonUnitalStarSubalgebra.toNonUnitalRing classicalHausdorffSubalgebra :=
  rfl

/-- `classicalHausdorffSubalgebra` has no left (hence no two-sided) multiplicative identity. -/
theorem classicalHausdorffSubalgebra_no_left_identity (U : classicalHausdorffSubalgebra) :
    ∃ T : classicalHausdorffSubalgebra, U * T ≠ T := by
  let U' : hausdorffSubalgebra (fun u ↦ u⁻¹) isAdmissibleScale_inv :=
    ⟨U.1, (mem_classical_iff_mem_inv _).mp U.2⟩
  obtain ⟨T', hT'⟩ := hausdorffSubalgebra_no_left_identity _ isAdmissibleScale_inv U'
  refine ⟨⟨T'.1, (mem_classical_iff_mem_inv _).mpr T'.2⟩, ?_⟩
  intro hmul
  apply hT'
  have hv := congrArg Subtype.val hmul
  rw [NonUnitalStarSubalgebra.coe_mul] at hv
  exact Subtype.ext hv

/-- The identity operator on $L^2(\mathbb{R})$ does not belong to
`classicalHausdorffAlgebraSet`. -/
theorem one_notMem_classicalHausdorffAlgebraSet :
    (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∉
      classicalHausdorffAlgebraSet := by
  rw [classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero]
  exact one_notMem_hausdorffAlgebraSet _ isAdmissibleScale_inv

/-- `classicalHausdorffAlgebraSet` is not closed in $\mathcal{L}(L^2(\mathbb{R}))$. -/
theorem not_isClosed_classicalHausdorffAlgebraSet :
    ¬ IsClosed classicalHausdorffAlgebraSet := by
  rw [classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero]
  exact not_isClosed_hausdorffAlgebraSet _ isAdmissibleScale_inv

/-- `classicalHausdorffAlgebraSet` is not complete in $\mathcal{L}(L^2(\mathbb{R}))$. -/
theorem not_isComplete_classicalHausdorffAlgebraSet :
    ¬ IsComplete classicalHausdorffAlgebraSet := by
  rw [classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero]
  exact not_isComplete_hausdorffAlgebraSet _ isAdmissibleScale_inv

/-- `classicalHausdorffSubalgebra` is not a complete normed algebra (not Banach). -/
theorem not_completeSpace_classicalHausdorffSubalgebra :
    ¬ CompleteSpace classicalHausdorffSubalgebra := by
  intro hcomp
  apply not_isComplete_classicalHausdorffAlgebraSet
  rw [← coe_classicalHausdorffSubalgebra]
  exact completeSpace_coe_iff_isComplete.mp hcomp

/-- Explicit non-degenerate witness kernel
$K(u) = \mathbf{1}_{[1, 2]}(u) + \frac{1}{2} \mathbf{1}_{[-2, -1]}(u)$ supported on both
positive and negative half-lines. -/
def witnessKernel (u : ℝ) : ℂ :=
  Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ (1 : ℂ)) u +
    Set.indicator (Set.Icc (-2 : ℝ) (-1)) (fun _ ↦ (1 / 2 : ℂ)) u

/-- Borel measurability of `witnessKernel`. -/
theorem measurable_witnessKernel : Measurable witnessKernel :=
  (measurable_const.indicator measurableSet_Icc).add
    (measurable_const.indicator measurableSet_Icc)

/-- `witnessKernel` satisfies `HasHausdorffWeight witnessKernel a` for every admissible scaling
function `a`. -/
theorem hasHausdorffWeight_witnessKernel (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    HasHausdorffWeight witnessKernel a := by
  rw [hasHausdorffWeight_def]
  let B : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
  have hB_meas : MeasurableSet B := measurableSet_Icc.union measurableSet_Icc
  have hB_vol : volume B < ∞ :=
    measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top
  let C : ℝ := (Real.sqrt (a 2))⁻¹
  have hC_int : Integrable (Set.indicator B (fun _ : ℝ ↦ C)) volume :=
    (integrableOn_const hB_vol.ne).integrable_indicator hB_meas
  have hmeas : Measurable (fun u : ℝ ↦ witnessKernel u / ((Real.sqrt |a u| : ℝ) : ℂ)) :=
    measurable_witnessKernel.div
      (Complex.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.comp ha.measurable).sqrt)
  refine hC_int.mono' hmeas.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have ha2_pos : 0 < a 2 := ha.pos_of_pos (by norm_num)
  by_cases hu : u ∈ B
  · rw [Set.indicator_of_mem hu, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases hu with hu_neg | hu_pos
    · have hmu_pos : 0 < -u := by linarith [hu_neg.2]
      have hmu_le : -u ≤ 2 := by linarith [hu_neg.1]
      have hle : a 2 ≤ |a u| := by
        rw [← ha.abs_neg (by linarith [hu_neg.2]), abs_of_pos (ha.pos_of_pos hmu_pos)]
        exact ha.strictAntiOn.antitoneOn (Set.mem_Ioi.2 hmu_pos) (Set.mem_Ioi.2 (by norm_num))
          hmu_le
      have hsq : Real.sqrt (a 2) ≤ Real.sqrt |a u| := Real.sqrt_le_sqrt hle
      have hnot : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [hu_neg.2, h.1]
      have hK_norm : ‖witnessKernel u‖ = 1 / 2 := by
        rw [witnessKernel, Set.indicator_of_notMem hnot, Set.indicator_of_mem hu_neg, zero_add]
        norm_num
      rw [hK_norm, div_eq_mul_inv]
      have hinv : (Real.sqrt |a u|)⁻¹ ≤ C :=
        inv_anti₀ (Real.sqrt_pos.2 ha2_pos) hsq
      exact (mul_le_of_le_one_left (inv_nonneg.2 (Real.sqrt_nonneg _)) (by norm_num)).trans hinv
    · have hu_pos' : 0 < u := by linarith [hu_pos.1]
      have hle : a 2 ≤ |a u| := by
        rw [abs_of_pos (ha.pos_of_pos hu_pos')]
        exact ha.strictAntiOn.antitoneOn (Set.mem_Ioi.2 hu_pos') (Set.mem_Ioi.2 (by norm_num))
          hu_pos.2
      have hsq : Real.sqrt (a 2) ≤ Real.sqrt |a u| := Real.sqrt_le_sqrt hle
      have hnot : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [hu_pos.1, h.2]
      have hK_norm : ‖witnessKernel u‖ = 1 := by
        rw [witnessKernel, Set.indicator_of_mem hu_pos, Set.indicator_of_notMem hnot, add_zero,
          norm_one]
      rw [hK_norm, one_div]
      exact inv_anti₀ (Real.sqrt_pos.2 ha2_pos) hsq
  · rw [Set.indicator_of_notMem hu]
    have h1 : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ hu (Or.inr h)
    have h2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ hu (Or.inl h)
    simp [witnessKernel, h1, h2]

private lemma witnessKernel_truePhiPosC₀_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    ∃ r : ℝ, 0 < r ∧
      truePhiPosC₀ a ha witnessKernel measurable_witnessKernel
        (hasHausdorffWeight_witnessKernel a ha) 0 = (r : ℂ) := by
  have hint : IntegrableOn (fun u : ℝ ↦ (Real.sqrt (a u))⁻¹) (Set.Icc (1 : ℝ) 2) volume := by
    have hnorm := ((hasHausdorffWeight_witnessKernel a ha).norm_integrable).integrableOn
      (s := Set.Icc (1 : ℝ) 2)
    refine hnorm.congr_fun (fun u hu ↦ ?_) measurableSet_Icc
    dsimp only
    have hu_pos : 0 < u := by linarith [hu.1]
    have hnot : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [hu.1, h.2]
    rw [witnessKernel, Set.indicator_of_mem hu, Set.indicator_of_notMem hnot, add_zero, norm_one,
      one_div, abs_of_pos (ha.pos_of_pos hu_pos)]
  let r : ℝ := ∫ u in Set.Icc (1 : ℝ) 2, (Real.sqrt (a u))⁻¹
  refine ⟨r, ?_, ?_⟩
  · have ha1_pos : 0 < Real.sqrt (a 1) := Real.sqrt_pos.2 (ha.pos_of_pos (by norm_num))
    have hconst : IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (a 1))⁻¹) (Set.Icc (1 : ℝ) 2) volume :=
      integrableOn_const measure_Icc_lt_top.ne
    have hle : ∫ _ in Set.Icc (1 : ℝ) 2, (Real.sqrt (a 1))⁻¹ ≤ r := by
      refine setIntegral_mono_on hconst hint measurableSet_Icc fun u hu ↦ ?_
      have hpos_u : 0 < a u := ha.pos_of_pos (by linarith [hu.1])
      have hau_le : a u ≤ a 1 := ha.strictAntiOn.antitoneOn
        (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by linarith [hu.1])) hu.1
      exact inv_anti₀ (Real.sqrt_pos.2 hpos_u) (Real.sqrt_le_sqrt hau_le)
    have hvol : ∫ _ in Set.Icc (1 : ℝ) 2, (Real.sqrt (a 1))⁻¹ = (Real.sqrt (a 1))⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc]
      norm_num
    rw [hvol] at hle
    exact lt_of_lt_of_le (inv_pos.2 ha1_pos) hle
  · rw [truePhiPosC₀_apply]
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) :=
      fun u hu ↦ Set.mem_Ioi.2 (by linarith [hu.1])
    have heq_set : Set.Ioi (0 : ℝ) ∩ Set.Icc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 :=
      Set.inter_eq_right.2 hsub
    have hind : Set.EqOn
        (fun u : ℝ ↦ (witnessKernel u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ) * Complex.I))
        (Set.indicator (Set.Icc (1 : ℝ) 2) (fun u : ℝ ↦ (((Real.sqrt (a u))⁻¹ : ℝ) : ℂ)))
        (Set.Ioi 0) := by
      intro u hu
      by_cases hu1 : u ∈ Set.Icc (1 : ℝ) 2
      · have hnot2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [hu1.1, h.2]
        have hu_pos : 0 < u := by linarith [hu1.1]
        simp [witnessKernel, hu1, hnot2, abs_of_pos (ha.pos_of_pos hu_pos), Complex.cpow_zero]
      · have hnot2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [Set.mem_Ioi.mp hu, h.2]
        simp [witnessKernel, hu1, hnot2]
    rw [setIntegral_congr_fun measurableSet_Ioi hind,
      setIntegral_indicator measurableSet_Icc, heq_set]
    exact integral_ofReal

private lemma witnessKernel_truePhiNegC₀_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    ∃ r : ℝ, 0 < r ∧
      truePhiNegC₀ a ha witnessKernel measurable_witnessKernel
        (hasHausdorffWeight_witnessKernel a ha) 0 = (r : ℂ) := by
  obtain ⟨r₀, hr₀_pos, hr₀_eq⟩ := witnessKernel_truePhiPosC₀_zero a ha
  refine ⟨1 / 2 * r₀, mul_pos (by norm_num) hr₀_pos, ?_⟩
  let g : ℝ → ℂ :=
    Set.indicator (Set.Icc (1 : ℝ) 2) (fun u ↦ (((Real.sqrt (a u))⁻¹ : ℝ) : ℂ))
  have hpos_eq : truePhiPosC₀ a ha witnessKernel measurable_witnessKernel
      (hasHausdorffWeight_witnessKernel a ha) 0 = ∫ u : ℝ, g u := by
    rw [truePhiPosC₀_apply]
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) :=
      fun u hu ↦ Set.mem_Ioi.2 (by linarith [hu.1])
    have heq_set : Set.Ioi (0 : ℝ) ∩ Set.Icc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 :=
      Set.inter_eq_right.2 hsub
    have hind : Set.EqOn
        (fun u : ℝ ↦ (witnessKernel u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ) * Complex.I))
        g (Set.Ioi 0) := by
      intro u hu
      by_cases hu1 : u ∈ Set.Icc (1 : ℝ) 2
      · have hnot2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [hu1.1, h.2]
        have hu_pos : 0 < u := by linarith [hu1.1]
        simp [g, witnessKernel, hu1, hnot2, abs_of_pos (ha.pos_of_pos hu_pos), Complex.cpow_zero]
      · have hnot2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [Set.mem_Ioi.mp hu, h.2]
        simp [g, witnessKernel, hu1, hnot2]
    rw [setIntegral_congr_fun measurableSet_Ioi hind,
      setIntegral_indicator measurableSet_Icc, heq_set, ← integral_indicator measurableSet_Icc]
  have hneg_eq : truePhiNegC₀ a ha witnessKernel measurable_witnessKernel
      (hasHausdorffWeight_witnessKernel a ha) 0 = ∫ u : ℝ, (1 / 2 : ℂ) * g (-u) := by
    rw [truePhiNegC₀_apply, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu0 : u ∈ Set.Iio (0 : ℝ)
    · rw [Set.indicator_of_mem hu0]
      by_cases hu2 : u ∈ Set.Icc (-2 : ℝ) (-1)
      · have hnot1 : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [hu2.2, h.1]
        have hmu1 : -u ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hu2.2], by linarith [hu2.1]⟩
        have hmu_pos : 0 < -u := by linarith [hu2.2]
        have habs : |a u| = a (-u) := by
          rw [← ha.abs_neg (ne_of_lt (Set.mem_Iio.mp hu0)), abs_of_pos (ha.pos_of_pos hmu_pos)]
        simp [g, witnessKernel, hnot1, hu2, hmu1, habs, Complex.cpow_zero, div_eq_mul_inv]
      · have hnot1 : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [Set.mem_Iio.mp hu0, h.1]
        have hmu_not : -u ∉ Set.Icc (1 : ℝ) 2 :=
          fun h ↦ hu2 ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [g, witnessKernel, hnot1, hu2, hmu_not]
    · have hmu_not : -u ∉ Set.Icc (1 : ℝ) 2 := by
        have h0le : 0 ≤ u := not_lt.mp (Set.mem_Iio.not.mp hu0)
        intro h
        linarith [h.1]
      simp [g, Set.indicator_of_notMem hu0, hmu_not]
  rw [hneg_eq, integral_const_mul, integral_neg_eq_self, ← hpos_eq, hr₀_eq]
  push_cast
  ring

/-- Concrete non-degenerate operator in `hausdorffSubalgebra a ha` built from `witnessKernel`. -/
def witnessOp (a : ℝ → ℝ) (ha : IsAdmissibleScale a) : hausdorffSubalgebra a ha :=
  ⟨hausdorffOp witnessKernel a measurable_witnessKernel ha.measurable ha.ae_ne_zero
      (hasHausdorffWeight_witnessKernel a ha),
    (mem_hausdorffSubalgebra_iff a ha _).mpr
      (hausdorffOp_mem_hausdorffAlgebraSet witnessKernel a measurable_witnessKernel
        ha.measurable ha.ae_ne_zero (hasHausdorffWeight_witnessKernel a ha))⟩

/-- Positive symbol component of `witnessOp a ha` is nonzero. -/
theorem truePhiPosC₀_witnessKernel_ne_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    truePhiPosC₀ a ha witnessKernel measurable_witnessKernel
        (hasHausdorffWeight_witnessKernel a ha) ≠ 0 := by
  intro h0
  obtain ⟨r, hr_pos, hr_eq⟩ := witnessKernel_truePhiPosC₀_zero a ha
  have hval := congrArg (fun f : C₀(ℝ, ℂ) ↦ f 0) h0
  rw [hr_eq, zero_apply, Complex.ofReal_eq_zero] at hval
  linarith

/-- Negative symbol component of `witnessOp a ha` is nonzero. -/
theorem truePhiNegC₀_witnessKernel_ne_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    truePhiNegC₀ a ha witnessKernel measurable_witnessKernel
        (hasHausdorffWeight_witnessKernel a ha) ≠ 0 := by
  intro h0
  obtain ⟨r, hr_pos, hr_eq⟩ := witnessKernel_truePhiNegC₀_zero a ha
  have hval := congrArg (fun f : C₀(ℝ, ℂ) ↦ f 0) h0
  rw [hr_eq, zero_apply, Complex.ofReal_eq_zero] at hval
  linarith

/-- `witnessOp a ha` is nonzero for every admissible scaling function `a`. -/
theorem witnessOp_ne_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) : witnessOp a ha ≠ 0 := by
  intro h0
  apply truePhiPosC₀_witnessKernel_ne_zero a ha
  have hsym := congrArg (fun S : hausdorffSubalgebra a ha ↦ hausdorffSymbol a ha S) h0
  rw [witnessOp, hausdorffSymbol_hausdorffOp, map_zero] at hsym
  ext s
  have h00 := congrArg (fun Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ↦ Φ s 0 0) hsym
  simpa only [trueSymbolC₀_apply, circulantMat_apply, ↓reduceIte, zero_apply,
    Matrix.zero_apply] using h00

/-- The square `witnessOp a ha * witnessOp a ha` is nonzero (both diagonal and off-diagonal
symbol entries at `s = 0` are strictly positive). -/
theorem witnessOp_mul_self_ne_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    witnessOp a ha * witnessOp a ha ≠ 0 := by
  intro h0
  obtain ⟨r₁, hr₁_pos, hr₁_eq⟩ := witnessKernel_truePhiPosC₀_zero a ha
  obtain ⟨r₂, hr₂_pos, hr₂_eq⟩ := witnessKernel_truePhiNegC₀_zero a ha
  have hsym := congrArg (fun S : hausdorffSubalgebra a ha ↦ hausdorffSymbol a ha S 0 0 0) h0
  rw [hausdorffSymbol_mul, FunLike.coe_mul, Pi.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, witnessOp, hausdorffSymbol_hausdorffOp, map_zero (hausdorffSymbol a ha)]
    at hsym
  simp only [trueSymbolC₀_apply, circulantMat_apply, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, zero_apply, Matrix.zero_apply] at hsym
  rw [hr₁_eq, hr₂_eq] at hsym
  norm_cast at hsym
  nlinarith

/-- The symbol of `witnessOp a ha` under `hausdorffSymbol a ha` is nonzero with nonzero diagonal
and off-diagonal entries at `0`. -/
theorem hausdorffSymbol_witnessOp_ne_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    hausdorffSymbol a ha (witnessOp a ha) ≠ 0 ∧
      hausdorffSymbol a ha (witnessOp a ha) 0 0 0 ≠ 0 ∧
      hausdorffSymbol a ha (witnessOp a ha) 0 0 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply witnessOp_ne_zero a ha
    exact hausdorffSymbol_injective a ha (h0.trans (map_zero _).symm)
  · obtain ⟨r, hr_pos, hr_eq⟩ := witnessKernel_truePhiPosC₀_zero a ha
    rw [witnessOp, hausdorffSymbol_hausdorffOp, trueSymbolC₀_apply, circulantMat_apply]
    simp only [↓reduceIte, hr_eq]
    exact Complex.ofReal_ne_zero.2 hr_pos.ne'
  · obtain ⟨r, hr_pos, hr_eq⟩ := witnessKernel_truePhiNegC₀_zero a ha
    rw [witnessOp, hausdorffSymbol_hausdorffOp, trueSymbolC₀_apply, circulantMat_apply]
    simp only [Fin.reduceEq, ↓reduceIte, hr_eq]
    exact Complex.ofReal_ne_zero.2 hr_pos.ne'

/-- Concrete non-degenerate operator in `classicalHausdorffSubalgebra` (`a(u) = u⁻¹`). -/
def witnessClassicalOp : classicalHausdorffSubalgebra :=
  ⟨(witnessOp (fun u ↦ u⁻¹) isAdmissibleScale_inv :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
    (mem_classical_iff_mem_inv _).mpr (witnessOp (fun u ↦ u⁻¹) isAdmissibleScale_inv).2⟩

/-- `witnessClassicalOp` is nonzero in `classicalHausdorffSubalgebra`. -/
theorem witnessClassicalOp_ne_zero : witnessClassicalOp ≠ 0 := by
  intro h0
  apply witnessOp_ne_zero (fun u ↦ u⁻¹) isAdmissibleScale_inv
  have hv := congrArg Subtype.val h0
  rw [witnessClassicalOp, ZeroMemClass.coe_zero] at hv
  exact Subtype.ext hv

/-- `witnessClassicalOp * witnessClassicalOp` is nonzero in `classicalHausdorffSubalgebra`. -/
theorem witnessClassicalOp_mul_self_ne_zero :
    witnessClassicalOp * witnessClassicalOp ≠ 0 := by
  intro h0
  apply witnessOp_mul_self_ne_zero (fun u ↦ u⁻¹) isAdmissibleScale_inv
  have hv := congrArg Subtype.val h0
  rw [NonUnitalStarSubalgebra.coe_mul, witnessClassicalOp, ZeroMemClass.coe_zero] at hv
  exact Subtype.ext hv

/-- Non-vanishing of `hausdorffSymbol` on the classical scale `u ↦ u⁻¹` witness. -/
theorem hausdorffSymbol_witnessClassicalOp_ne_zero :
    hausdorffSymbol (fun u : ℝ ↦ u⁻¹) isAdmissibleScale_inv
        (witnessOp (fun u ↦ u⁻¹) isAdmissibleScale_inv) ≠ 0 ∧
      hausdorffSymbol (fun u : ℝ ↦ u⁻¹) isAdmissibleScale_inv
        (witnessOp (fun u ↦ u⁻¹) isAdmissibleScale_inv) 0 0 0 ≠ 0 ∧
      hausdorffSymbol (fun u : ℝ ↦ u⁻¹) isAdmissibleScale_inv
        (witnessOp (fun u ↦ u⁻¹) isAdmissibleScale_inv) 0 0 1 ≠ 0 :=
  hausdorffSymbol_witnessOp_ne_zero (fun u ↦ u⁻¹) isAdmissibleScale_inv

/-- Concrete non-degenerate operator in `hausdorffSubalgebra` for the nonlinear admissible scale
`u ↦ u⁻¹ + u⁻¹ ^ 3`. -/
def witnessInvCubeOp :
    hausdorffSubalgebra (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube :=
  witnessOp (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube

/-- `witnessInvCubeOp` is nonzero. -/
theorem witnessInvCubeOp_ne_zero : witnessInvCubeOp ≠ 0 :=
  witnessOp_ne_zero (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube

/-- `witnessInvCubeOp * witnessInvCubeOp` is nonzero. -/
theorem witnessInvCubeOp_mul_self_ne_zero : witnessInvCubeOp * witnessInvCubeOp ≠ 0 :=
  witnessOp_mul_self_ne_zero (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube

/-- The symbol of `witnessInvCubeOp` under `hausdorffSymbol` is nonzero with nonzero diagonal and
off-diagonal entries at `0`. -/
theorem hausdorffSymbol_witnessInvCubeOp_ne_zero :
    hausdorffSymbol (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube
        witnessInvCubeOp ≠ 0 ∧
      hausdorffSymbol (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube
        witnessInvCubeOp 0 0 0 ≠ 0 ∧
      hausdorffSymbol (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube
        witnessInvCubeOp 0 0 1 ≠ 0 := by
  rw [witnessInvCubeOp]
  exact hausdorffSymbol_witnessOp_ne_zero
    (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube

end ClassicalAndWitnesses

end Papers.arxiv_2306_14000

end
