module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted Euclidean Geometry and Symmetrizer Similarity Bridges

This module develops the $H$-weighted inner-product geometry and positive-definite square-root
similarity bridges used throughout `arXiv:2312.15546v1` (*Runge-Kutta methods are stable*, Eitan
Tadmor, 2023) under standard Lean axioms:

- Positive-definite Hermitian symmetrizers $H \in M_n(\mathbb{C})$, the $H$-weighted sesquilinear
  pairing $\langle x, y \rangle_H = \langle x, H y \rangle$, seminorm $|x|_H$, induced operator
  norm $\|A\|_H$, weighted numerical range $W_H(A)$, and weighted numerical radius $r_H(A)$.
- Exact similarity bridges via $H^{1/2} A H^{-1/2}$ (`sqrtConj H A`) connecting $W_H(A)$, $r_H(A)$,
  and $\|A\|_H$ to `Matrix.numericalRange`, `Matrix.numericalRadius`, and the Euclidean $\ell^2$
  operator norm.
- Condition-number norm equivalence inequalities under $0 < K_H^{-1} I \le H \le K_H I$.

## Main declarations

- `Papers.«arxiv-2312.15546».weightedInner`, `Papers.«arxiv-2312.15546».weightedNorm`,
  `Papers.«arxiv-2312.15546».weightedOpNorm`, `Papers.«arxiv-2312.15546».weightedNumericalRange`,
  `Papers.«arxiv-2312.15546».weightedNumericalRadius`: $H$-weighted geometry on
  `EuclideanSpace ℂ n`.
- `Papers.«arxiv-2312.15546».sqrtConj`, `Papers.«arxiv-2312.15546».sqrtConjAlgHom`: similarity
  transform $H^{1/2} A H^{-1/2}$ and its algebra homomorphism, norm, and numerical-range
  equivalences.
- `Papers.«arxiv-2312.15546».l2_opNorm_le_mul_weightedOpNorm`,
  `Papers.«arxiv-2312.15546».weightedOpNorm_le_mul_l2_opNorm`: operator-norm equivalence under
  uniform symmetrizer bounds.

## Source correspondence

- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 302–331 (`\label{eq:negative}`,
  `\label{eq:stable}`).
- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 621–672 (Section 3.1–3.2: weighted Euclidean space,
  $W_H(A)$, and $r_H(A)$).

## Formalization notes

None in this module (see `Defs.lean` and `README.md#formalization-notes` for Equation (1.4)).
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise Polynomial

namespace Papers.arxiv_2312_15546

/-! ### Euclidean Linear Map Helpers and Weighted Inner-Product Geometry -/

section WeightedGeometry

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma one_toEuclideanLin_apply (x : EuclideanSpace ℂ n) :
    (1 : Matrix n n ℂ).toEuclideanLin x = x := by
  simp [toEuclideanLin, toLpLin_one]

private lemma mul_toEuclideanLin_apply (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [toEuclideanLin, toLpLin_mul_same]

theorem inner_toEuclideanLin_eq_dotProduct {m : Type*} [Fintype m] (A : Matrix m n ℂ)
    (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply,
    ← RCLike.star_def, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The $H$-weighted sesquilinear pairing $\langle x, H y \rangle_{\mathbb{C}}$ on
`EuclideanSpace ℂ n`. -/
def weightedInner (H : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) : ℂ :=
  ⟪x, H.toEuclideanLin y⟫_ℂ

theorem weightedInner_def (H : Matrix n n ℂ) :
    weightedInner H = fun x y ↦ ⟪x, H.toEuclideanLin y⟫_ℂ := by rfl

theorem weightedInner_apply (H : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    weightedInner H x y = ⟪x, H.toEuclideanLin y⟫_ℂ := by rfl

@[simp]
theorem weightedInner_one (x y : EuclideanSpace ℂ n) :
    weightedInner (1 : Matrix n n ℂ) x y = ⟪x, y⟫_ℂ := by
  rw [weightedInner_apply, one_toEuclideanLin_apply]

@[simp]
theorem weightedInner_zero_left (H : Matrix n n ℂ) (y : EuclideanSpace ℂ n) :
    weightedInner H 0 y = 0 := by
  simp [weightedInner_apply]

@[simp]
theorem weightedInner_zero_right (H : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    weightedInner H x 0 = 0 := by
  simp [weightedInner_apply]

theorem weightedInner_add_left (H : Matrix n n ℂ) (x₁ x₂ y : EuclideanSpace ℂ n) :
    weightedInner H (x₁ + x₂) y = weightedInner H x₁ y + weightedInner H x₂ y := by
  rw [weightedInner_apply, weightedInner_apply, weightedInner_apply, inner_add_left]

theorem weightedInner_add_right (H : Matrix n n ℂ) (x y₁ y₂ : EuclideanSpace ℂ n) :
    weightedInner H x (y₁ + y₂) = weightedInner H x y₁ + weightedInner H x y₂ := by
  rw [weightedInner_apply, weightedInner_apply, weightedInner_apply, map_add, inner_add_right]

theorem weightedInner_smul_left (H : Matrix n n ℂ) (c : ℂ) (x y : EuclideanSpace ℂ n) :
    weightedInner H (c • x) y = star c * weightedInner H x y := by
  rw [weightedInner_apply, weightedInner_apply, inner_smul_left]; rfl

theorem weightedInner_smul_right (H : Matrix n n ℂ) (c : ℂ) (x y : EuclideanSpace ℂ n) :
    weightedInner H x (c • y) = c * weightedInner H x y := by
  rw [weightedInner_apply, weightedInner_apply, map_smul, inner_smul_right]

theorem weightedInner_conj_symm {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x y : EuclideanSpace ℂ n) :
    star (weightedInner H x y) = weightedInner H y x := by
  rw [weightedInner_apply, weightedInner_apply, RCLike.star_def, inner_conj_symm,
    ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]

/-- The $H$-weighted Euclidean seminorm $|x|_H = \sqrt{\mathrm{Re}\,\langle x, H x \rangle}$. -/
def weightedNorm (H : Matrix n n ℂ) (x : EuclideanSpace ℂ n) : ℝ :=
  Real.sqrt (RCLike.re (weightedInner H x x))

theorem weightedNorm_def (H : Matrix n n ℂ) :
    weightedNorm H = fun x ↦ Real.sqrt (RCLike.re (weightedInner H x x)) := by rfl

theorem weightedNorm_apply (H : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    weightedNorm H x = Real.sqrt (RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ) := by rfl

@[simp]
theorem weightedNorm_one (x : EuclideanSpace ℂ n) :
    weightedNorm (1 : Matrix n n ℂ) x = ‖x‖ := by
  rw [weightedNorm_apply, one_toEuclideanLin_apply, inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

theorem weightedNorm_nonneg (H : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    0 ≤ weightedNorm H x := by
  rw [weightedNorm_apply]
  exact Real.sqrt_nonneg _

@[simp]
theorem weightedNorm_zero (H : Matrix n n ℂ) :
    weightedNorm H 0 = 0 := by
  simp [weightedNorm_apply]

theorem weightedNorm_smul (H : Matrix n n ℂ) (c : ℂ) (x : EuclideanSpace ℂ n) :
    weightedNorm H (c • x) = ‖c‖ * weightedNorm H x := by
  have hre : RCLike.re (weightedInner H (c • x) (c • x)) =
      ‖c‖ ^ 2 * RCLike.re (weightedInner H x x) := by
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_assoc]
    have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul']
      norm_cast
    rw [hc]
    exact Complex.re_ofReal_mul (‖c‖ ^ 2) (weightedInner H x x)
  rw [weightedNorm_apply, weightedNorm_apply, ← weightedInner_apply, ← weightedInner_apply, hre,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

theorem re_weightedInner_self_nonneg {H : Matrix n n ℂ} (hH : 0 ≤ H) (x : EuclideanSpace ℂ n) :
    0 ≤ RCLike.re (weightedInner H x x) := by
  rw [Matrix.nonneg_iff_posSemidef] at hH
  rw [weightedInner_apply, inner_toEuclideanLin_eq_dotProduct]
  exact hH.re_dotProduct_nonneg x.ofLp

/-- Loewner nonnegativity $0 \le M$ holds if and only if $M$ is Hermitian and
$\mathrm{Re}\,\langle x, M x \rangle \ge 0$ for all $x$. -/
theorem nonneg_iff_isHermitian_and_re_weightedInner_nonneg {M : Matrix n n ℂ} :
    0 ≤ M ↔ M.IsHermitian ∧ ∀ x : EuclideanSpace ℂ n, 0 ≤ RCLike.re (weightedInner M x x) := by
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hM, hq⟩
    exact ⟨hM, fun x ↦ by
      rw [weightedInner_apply, inner_toEuclideanLin_eq_dotProduct]
      exact (RCLike.nonneg_iff.mp (hq x.ofLp)).1⟩
  · rintro ⟨hM, hq⟩
    refine ⟨hM, fun v ↦ ?_⟩
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hre : 0 ≤ RCLike.re (star v ⬝ᵥ M *ᵥ v) := by
      have hx := hq x
      rw [weightedInner_apply, inner_toEuclideanLin_eq_dotProduct] at hx
      exact hx
    have hsym := weightedInner_conj_symm hM x x
    have him : RCLike.im (star v ⬝ᵥ M *ᵥ v) = 0 := by
      have h := congrArg Complex.im hsym
      simp only [x, weightedInner_apply, inner_toEuclideanLin_eq_dotProduct, RCLike.star_def,
        Complex.conj_im] at h
      change (star v ⬝ᵥ M *ᵥ v).im = 0
      linarith
    exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

theorem sq_weightedNorm {H : Matrix n n ℂ} (hH : 0 ≤ H) (x : EuclideanSpace ℂ n) :
    weightedNorm H x ^ 2 = RCLike.re (weightedInner H x x) := by
  rw [weightedNorm_apply, ← weightedInner_apply]
  exact Real.sq_sqrt (re_weightedInner_self_nonneg hH x)

theorem weightedInner_self_eq_sq {H : Matrix n n ℂ} (hH : 0 ≤ H) (x : EuclideanSpace ℂ n) :
    weightedInner H x x = ((weightedNorm H x ^ 2 : ℝ) : ℂ) := by
  have hsym := weightedInner_conj_symm (Matrix.nonneg_iff_posSemidef.mp hH).isHermitian x x
  have him : (weightedInner H x x).im = 0 := by
    have h := congrArg Complex.im hsym
    simp only [RCLike.star_def, Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (sq_weightedNorm hH x).symm
  · rw [Complex.ofReal_im]; exact him

theorem re_weightedInner_le_of_le {A B : Matrix n n ℂ} (hAB : A ≤ B) (x : EuclideanSpace ℂ n) :
    RCLike.re (weightedInner A x x) ≤ RCLike.re (weightedInner B x x) := by
  have hsub : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hnn := re_weightedInner_self_nonneg hsub x
  have hexp : weightedInner (B - A) x x = weightedInner B x x - weightedInner A x x := by
    rw [weightedInner_apply, weightedInner_apply, weightedInner_apply, map_sub,
      LinearMap.sub_apply, inner_sub_right]
  rw [hexp, map_sub] at hnn
  linarith

theorem weightedNorm_eq_zero_iff {H : Matrix n n ℂ} (hH : H.PosDef) (x : EuclideanSpace ℂ n) :
    weightedNorm H x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hx
    have hpos : 0 < RCLike.re (star x.ofLp ⬝ᵥ H *ᵥ x.ofLp) :=
      hH.re_dotProduct_pos (fun h ↦ hx (by ext i; exact congrFun h i))
    rw [← inner_toEuclideanLin_eq_dotProduct, ← weightedInner_apply,
      ← sq_weightedNorm (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef), h0] at hpos
    norm_num at hpos
  · rintro rfl; exact weightedNorm_zero H

private lemma re_weightedInner_real_smul_one (r : ℝ) (x : EuclideanSpace ℂ n) :
    RCLike.re (weightedInner (r • (1 : Matrix n n ℂ)) x x) = r * ‖x‖ ^ 2 := by
  have hmat : (r • (1 : Matrix n n ℂ)) = (r : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [weightedInner_apply, hmat, map_smul, LinearMap.smul_apply, one_toEuclideanLin_apply,
    inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq]

theorem norm_sq_le_mul_weightedNorm_sq {H : Matrix n n ℂ} {K_H : ℝ} (hK : 0 < K_H)
    (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H) (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 ≤ K_H * weightedNorm H x ^ 2 := by
  have hH0 : 0 ≤ H := le_trans (by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hK.le)) hlo
  have hle := re_weightedInner_le_of_le hlo x
  rw [re_weightedInner_real_smul_one, ← sq_weightedNorm hH0] at hle
  exact (inv_mul_le_iff₀ hK).mp hle

theorem weightedNorm_sq_le_mul_norm_sq {H : Matrix n n ℂ} {K_H : ℝ} (hH : 0 ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (x : EuclideanSpace ℂ n) :
    weightedNorm H x ^ 2 ≤ K_H * ‖x‖ ^ 2 := by
  have hle := re_weightedInner_le_of_le hhi x
  rwa [re_weightedInner_real_smul_one, ← sq_weightedNorm hH] at hle

theorem norm_le_sqrt_mul_weightedNorm {H : Matrix n n ℂ} {K_H : ℝ} (hK : 0 < K_H)
    (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H) (x : EuclideanSpace ℂ n) :
    ‖x‖ ≤ Real.sqrt K_H * weightedNorm H x := by
  have h := Real.sqrt_le_sqrt (norm_sq_le_mul_weightedNorm_sq hK hlo x)
  rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_mul hK.le,
    Real.sqrt_sq (weightedNorm_nonneg H x)] at h

theorem weightedNorm_le_sqrt_mul_norm {H : Matrix n n ℂ} {K_H : ℝ} (hK : 0 ≤ K_H) (hH : 0 ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (x : EuclideanSpace ℂ n) :
    weightedNorm H x ≤ Real.sqrt K_H * ‖x‖ := by
  have h := Real.sqrt_le_sqrt (weightedNorm_sq_le_mul_norm_sq hH hhi x)
  rwa [Real.sqrt_sq (weightedNorm_nonneg H x), Real.sqrt_mul hK,
    Real.sqrt_sq (norm_nonneg x)] at h

/-- The $H$-weighted induced operator norm
$\|A\|_H = \sup_{|x|_H = 1} |A x|_H$ on `Matrix n n ℂ`. -/
def weightedOpNorm (H A : Matrix n n ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℂ n,
    weightedNorm H x = 1 ∧ r = weightedNorm H (A.toEuclideanLin x)}

theorem weightedOpNorm_def (H A : Matrix n n ℂ) :
    weightedOpNorm H A = sSup {r : ℝ | ∃ x : EuclideanSpace ℂ n,
      weightedNorm H x = 1 ∧ r = weightedNorm H (A.toEuclideanLin x)} := by rfl

/-- The $H$-weighted numerical range
$W_H(A) = \{\langle x, H A x \rangle : |x|_H = 1\} \subseteq \mathbb{C}$. -/
def weightedNumericalRange (H A : Matrix n n ℂ) : Set ℂ :=
  {z : ℂ | ∃ x : EuclideanSpace ℂ n,
    weightedNorm H x = 1 ∧ weightedInner H x (A.toEuclideanLin x) = z}

theorem weightedNumericalRange_def (H A : Matrix n n ℂ) :
    weightedNumericalRange H A = {z : ℂ | ∃ x : EuclideanSpace ℂ n,
      weightedNorm H x = 1 ∧ weightedInner H x (A.toEuclideanLin x) = z} := by rfl

@[simp, grind =]
theorem mem_weightedNumericalRange_iff {H A : Matrix n n ℂ} {z : ℂ} :
    z ∈ weightedNumericalRange H A ↔
      ∃ x : EuclideanSpace ℂ n,
        weightedNorm H x = 1 ∧ weightedInner H x (A.toEuclideanLin x) = z := by rfl

@[simp]
theorem weightedNumericalRange_one (A : Matrix n n ℂ) :
    weightedNumericalRange (1 : Matrix n n ℂ) A = A.numericalRange := by
  ext z
  simp only [mem_weightedNumericalRange_iff, weightedNorm_one, weightedInner_one,
    Matrix.mem_numericalRange_iff]

/-- The $H$-weighted numerical radius $r_H(A) = \sup_{z \in W_H(A)} |z|$. -/
def weightedNumericalRadius (H A : Matrix n n ℂ) : ℝ :=
  sSup (norm '' weightedNumericalRange H A)

theorem weightedNumericalRadius_def (H A : Matrix n n ℂ) :
    weightedNumericalRadius H A = sSup (norm '' weightedNumericalRange H A) := by rfl

@[simp]
theorem weightedNumericalRadius_one (A : Matrix n n ℂ) :
    weightedNumericalRadius (1 : Matrix n n ℂ) A = A.numericalRadius := by
  rw [weightedNumericalRadius_def, weightedNumericalRange_one, Matrix.numericalRadius_def]

end WeightedGeometry

/-! ### Square-Root Similarity Bridges (`H^{1/2} A H^{-1/2}`) -/

section SqrtBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Similarity transform $H^{1/2} A H^{-1/2}$ associated with a positive-definite Hermitian
symmetrizer $H \in M_n(\mathbb{C})$. -/
def sqrtConj (H A : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt H * A * (CFC.sqrt H)⁻¹

theorem sqrtConj_def (H A : Matrix n n ℂ) :
    sqrtConj H A = CFC.sqrt H * A * (CFC.sqrt H)⁻¹ := by rfl

theorem sqrtConj_apply (H A : Matrix n n ℂ) :
    sqrtConj H A = CFC.sqrt H * A * (CFC.sqrt H)⁻¹ := by rfl

private lemma isUnit_cfc_sqrt {H : Matrix n n ℂ} (hH : H.PosDef) :
    IsUnit (CFC.sqrt H) := by
  exact hH.isStrictlyPositive.isUnit_cfcSqrt H

private lemma mul_inv_cfc_sqrt {H : Matrix n n ℂ} (hH : H.PosDef) :
    CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hH))

private lemma inv_mul_cfc_sqrt {H : Matrix n n ℂ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hH))

@[simp]
theorem sqrtConj_zero (H : Matrix n n ℂ) :
    sqrtConj H 0 = 0 := by
  simp [sqrtConj_apply]

theorem sqrtConj_one {H : Matrix n n ℂ} (hH : H.PosDef) :
    sqrtConj H 1 = 1 := by
  rw [sqrtConj_apply, mul_one, mul_inv_cfc_sqrt hH]

theorem sqrtConj_add (H A B : Matrix n n ℂ) :
    sqrtConj H (A + B) = sqrtConj H A + sqrtConj H B := by
  simp [sqrtConj_apply, mul_add, add_mul]

theorem sqrtConj_sub (H A B : Matrix n n ℂ) :
    sqrtConj H (A - B) = sqrtConj H A - sqrtConj H B := by
  simp [sqrtConj_apply, mul_sub, sub_mul]

theorem sqrtConj_smul {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (H : Matrix n n ℂ) (c : R) (A : Matrix n n ℂ) :
    sqrtConj H (c • A) = c • sqrtConj H A := by
  rw [sqrtConj_apply, sqrtConj_apply, Algebra.smul_def, Algebra.smul_def, ← Matrix.mul_assoc,
    ← Algebra.commutes c (CFC.sqrt H), Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem sqrtConj_mul {H : Matrix n n ℂ} (hH : H.PosDef) (A B : Matrix n n ℂ) :
    sqrtConj H (A * B) = sqrtConj H A * sqrtConj H B := by
  calc sqrtConj H (A * B)
      = CFC.sqrt H * (A * B) * (CFC.sqrt H)⁻¹ := sqrtConj_apply H (A * B)
    _ = CFC.sqrt H * A * ((CFC.sqrt H)⁻¹ * CFC.sqrt H) * B * (CFC.sqrt H)⁻¹ := by
          rw [inv_mul_cfc_sqrt hH, mul_one]
          simp only [Matrix.mul_assoc]
    _ = sqrtConj H A * sqrtConj H B := by
          simp only [sqrtConj_apply, Matrix.mul_assoc]

theorem sqrtConj_pow {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) (k : ℕ) :
    sqrtConj H (A ^ k) = (sqrtConj H A) ^ k := by
  induction k with
  | zero => exact sqrtConj_one hH
  | succ k ih => rw [pow_succ, sqrtConj_mul hH, ih, pow_succ]

/-- Bundled $\mathbb{R}$-algebra endomorphism $A \mapsto H^{1/2} A H^{-1/2}$ for $H > 0$. -/
def sqrtConjAlgHom {H : Matrix n n ℂ} (hH : H.PosDef) :
    Matrix n n ℂ →ₐ[ℝ] Matrix n n ℂ where
  toFun := sqrtConj H
  map_one' := sqrtConj_one hH
  map_mul' := sqrtConj_mul hH
  map_zero' := sqrtConj_zero H
  map_add' := sqrtConj_add H
  commutes' r := by
    have hr : (algebraMap ℝ (Matrix n n ℂ)) r = r • (1 : Matrix n n ℂ) :=
      Algebra.algebraMap_eq_smul_one r
    rw [hr, sqrtConj_smul, sqrtConj_one hH]

@[simp]
theorem sqrtConjAlgHom_apply {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    sqrtConjAlgHom hH A = sqrtConj H A := by rfl

theorem sqrtConj_aeval {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) (P : ℝ[X]) :
    sqrtConj H (Polynomial.aeval A P) = Polynomial.aeval (sqrtConj H A) P := by
  simpa using (Polynomial.aeval_algHom_apply (sqrtConjAlgHom hH) A P).symm

theorem sqrtConj_aeval_complex {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) (P : ℂ[X]) :
    sqrtConj H (Polynomial.aeval A P) = Polynomial.aeval (sqrtConj H A) P := by
  let φ : Matrix n n ℂ →ₐ[ℂ] Matrix n n ℂ :=
    { toFun := sqrtConj H
      map_one' := sqrtConj_one hH
      map_mul' := sqrtConj_mul hH
      map_zero' := sqrtConj_zero H
      map_add' := sqrtConj_add H
      commutes' c := by
        have hc : (algebraMap ℂ (Matrix n n ℂ)) c = c • (1 : Matrix n n ℂ) :=
          Algebra.algebraMap_eq_smul_one c
        rw [hc, sqrtConj_smul, sqrtConj_one hH] }
  exact (Polynomial.aeval_algHom_apply φ A P).symm

theorem weightedInner_eq_inner_sqrt {H : Matrix n n ℂ} (hH : 0 ≤ H)
    (x y : EuclideanSpace ℂ n) :
    weightedInner H x y =
      ⟪(CFC.sqrt H).toEuclideanLin x, (CFC.sqrt H).toEuclideanLin y⟫_ℂ := by
  have hmul : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH
  have hsym : (CFC.sqrt H)ᴴ = CFC.sqrt H :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  calc
    weightedInner H x y
        = ⟪x, H.toEuclideanLin y⟫_ℂ := weightedInner_apply H x y
    _ = ⟪x, (CFC.sqrt H * CFC.sqrt H).toEuclideanLin y⟫_ℂ := by rw [hmul]
    _ = ⟪x, (CFC.sqrt H).toEuclideanLin ((CFC.sqrt H).toEuclideanLin y)⟫_ℂ := by
          rw [mul_toEuclideanLin_apply]
    _ = ⟪x, ((CFC.sqrt H)ᴴ).toEuclideanLin ((CFC.sqrt H).toEuclideanLin y)⟫_ℂ := by
          nth_rw 1 [hsym]
    _ = ⟪(CFC.sqrt H).toEuclideanLin x, (CFC.sqrt H).toEuclideanLin y⟫_ℂ := by
          rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem weightedNorm_eq_norm_sqrt {H : Matrix n n ℂ} (hH : 0 ≤ H)
    (x : EuclideanSpace ℂ n) :
    weightedNorm H x = ‖(CFC.sqrt H).toEuclideanLin x‖ := by
  rw [weightedNorm_apply, ← weightedInner_apply, weightedInner_eq_inner_sqrt hH,
    inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma sqrtConj_toEuclideanLin_sqrt {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (sqrtConj H A).toEuclideanLin ((CFC.sqrt H).toEuclideanLin x) =
      (CFC.sqrt H).toEuclideanLin (A.toEuclideanLin x) := by
  rw [sqrtConj_apply, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply,
    ← mul_toEuclideanLin_apply ((CFC.sqrt H)⁻¹) (CFC.sqrt H) x, inv_mul_cfc_sqrt hH,
    one_toEuclideanLin_apply]

/-- Under $H > 0$, the $H$-weighted numerical range coincides with the Euclidean numerical range of
$H^{1/2} A H^{-1/2}$. -/
theorem weightedNumericalRange_eq_sqrtConj {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) :
    weightedNumericalRange H A = (sqrtConj H A).numericalRange := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  ext z
  simp only [mem_weightedNumericalRange_iff, Matrix.mem_numericalRange_iff]
  constructor
  · rintro ⟨x, hx1, hxz⟩
    refine ⟨(CFC.sqrt H).toEuclideanLin x, ?_, ?_⟩
    · rwa [← weightedNorm_eq_norm_sqrt hH0]
    · rw [← hxz, weightedInner_eq_inner_sqrt hH0, sqrtConj_toEuclideanLin_sqrt hH]
  · rintro ⟨y, hy1, hyz⟩
    refine ⟨((CFC.sqrt H)⁻¹).toEuclideanLin y, ?_, ?_⟩
    · rw [weightedNorm_eq_norm_sqrt hH0, ← mul_toEuclideanLin_apply,
        mul_inv_cfc_sqrt hH, one_toEuclideanLin_apply]
      exact hy1
    · have hinv : (CFC.sqrt H).toEuclideanLin (((CFC.sqrt H)⁻¹).toEuclideanLin y) = y := by
        rw [← mul_toEuclideanLin_apply, mul_inv_cfc_sqrt hH, one_toEuclideanLin_apply]
      have hsq :
          (CFC.sqrt H).toEuclideanLin (A.toEuclideanLin (((CFC.sqrt H)⁻¹).toEuclideanLin y)) =
            (sqrtConj H A).toEuclideanLin y := by
        rw [sqrtConj_apply, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
      rw [weightedInner_eq_inner_sqrt hH0, hinv, hsq, hyz]

/-- Under $H > 0$, the $H$-weighted numerical radius coincides with the Euclidean numerical radius
of $H^{1/2} A H^{-1/2}$. -/
theorem weightedNumericalRadius_eq_sqrtConj {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) :
    weightedNumericalRadius H A = (sqrtConj H A).numericalRadius := by
  rw [weightedNumericalRadius_def, weightedNumericalRange_eq_sqrtConj hH,
    Matrix.numericalRadius_def]

/-- Under $H > 0$, the $H$-weighted operator norm coincides with the Euclidean $\ell^2$ operator
norm of $H^{1/2} A H^{-1/2}$. -/
theorem weightedOpNorm_eq_sqrtConj {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    weightedOpNorm H A = ‖sqrtConj H A‖ := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  have hset : {r : ℝ | ∃ x : EuclideanSpace ℂ n,
      weightedNorm H x = 1 ∧ r = weightedNorm H (A.toEuclideanLin x)} =
      {r : ℝ | ∃ y : EuclideanSpace ℂ n,
        ‖y‖ = 1 ∧ r = ‖(sqrtConj H A).toEuclideanLin y‖} := by
    ext r
    constructor
    · rintro ⟨x, hx1, rfl⟩
      refine ⟨(CFC.sqrt H).toEuclideanLin x, ?_, ?_⟩
      · rwa [← weightedNorm_eq_norm_sqrt hH0]
      · rw [weightedNorm_eq_norm_sqrt hH0, sqrtConj_toEuclideanLin_sqrt hH]
    · rintro ⟨y, hy1, rfl⟩
      refine ⟨((CFC.sqrt H)⁻¹).toEuclideanLin y, ?_, ?_⟩
      · rw [weightedNorm_eq_norm_sqrt hH0, ← mul_toEuclideanLin_apply,
          mul_inv_cfc_sqrt hH, one_toEuclideanLin_apply]
        exact hy1
      · have hsq :
            (CFC.sqrt H).toEuclideanLin (A.toEuclideanLin (((CFC.sqrt H)⁻¹).toEuclideanLin y)) =
              (sqrtConj H A).toEuclideanLin y := by
          rw [sqrtConj_apply, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
        rw [weightedNorm_eq_norm_sqrt hH0, hsq]
  rw [weightedOpNorm_def, hset]
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) (sqrtConj H A)
  have hT_eq : ‖sqrtConj H A‖ = ‖T‖ := (l2_opNorm_toEuclideanCLM _).symm
  rw [hT_eq]
  rcases isEmpty_or_nonempty n with hn | hn
  · have hemp : {r : ℝ | ∃ y : EuclideanSpace ℂ n,
        ‖y‖ = 1 ∧ r = ‖(sqrtConj H A).toEuclideanLin y‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro y hy; simp [Subsingleton.elim y 0] at hy
    rw [hemp, Real.sSup_empty]
    have hT0 : T = 0 := Subsingleton.elim _ _
    simp [hT0]
  · apply le_antisymm
    · refine csSup_le ?_ ?_
      · obtain ⟨i⟩ := hn
        refine ⟨_, EuclideanSpace.single i 1, by simp, rfl⟩
      · rintro r ⟨y, hy1, rfl⟩
        simpa [T, toEuclideanCLM_apply, hy1] using T.le_opNorm y
    · refine ContinuousLinearMap.opNorm_le_bound T ?_ fun y ↦ ?_
      · obtain ⟨i⟩ := hn
        have hbdd : BddAbove {r : ℝ | ∃ y : EuclideanSpace ℂ n,
            ‖y‖ = 1 ∧ r = ‖(sqrtConj H A).toEuclideanLin y‖} := by
          refine ⟨‖T‖, ?_⟩
          rintro r ⟨z, hz1, rfl⟩
          simpa [T, toEuclideanCLM_apply, hz1] using T.le_opNorm z
        exact (norm_nonneg _).trans (le_csSup hbdd ⟨EuclideanSpace.single i 1, by simp, rfl⟩)
      · by_cases hy : y = 0
        · simp [hy]
        · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
          let u : EuclideanSpace ℂ n := (‖y‖ : ℂ)⁻¹ • y
          have hu1 : ‖u‖ = 1 := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hny,
              inv_mul_cancel₀ hny.ne']
          have hbdd : BddAbove {r : ℝ | ∃ z : EuclideanSpace ℂ n,
              ‖z‖ = 1 ∧ r = ‖(sqrtConj H A).toEuclideanLin z‖} := by
            refine ⟨‖T‖, ?_⟩
            rintro r ⟨z, hz1, rfl⟩
            simpa [T, toEuclideanCLM_apply, hz1] using T.le_opNorm z
          have hle := le_csSup hbdd ⟨u, hu1, rfl⟩
          have hy_eq : y = (‖y‖ : ℂ) • u := by
            simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hny.ne')]
          have hTy : ‖T y‖ = ‖(sqrtConj H A).toEuclideanLin u‖ * ‖y‖ := by
            change ‖(sqrtConj H A).toEuclideanLin y‖ = _
            conv_lhs => rw [hy_eq]
            rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hny, mul_comm]
          rw [hTy]
          exact mul_le_mul_of_nonneg_right hle hny.le

@[simp]
theorem weightedOpNorm_one (A : Matrix n n ℂ) :
    weightedOpNorm (1 : Matrix n n ℂ) A = ‖A‖ := by
  have h1 : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  have hsqrt1 : CFC.sqrt (1 : Matrix n n ℂ) = 1 := CFC.sqrt_one
  have hinv1 : (1 : Matrix n n ℂ)⁻¹ = 1 := by
    rw [← one_mul (1 : Matrix n n ℂ)⁻¹, Matrix.mul_nonsing_inv 1 (by simp)]
  rw [weightedOpNorm_eq_sqrtConj h1, sqrtConj_apply, hsqrt1, one_mul, hinv1, mul_one]

theorem weightedOpNorm_nonneg {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    0 ≤ weightedOpNorm H A := by
  rw [weightedOpNorm_eq_sqrtConj hH]; exact norm_nonneg _

theorem weightedNorm_toEuclideanLin_le {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    weightedNorm H (A.toEuclideanLin x) ≤ weightedOpNorm H A * weightedNorm H x := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  rw [weightedNorm_eq_norm_sqrt hH0, weightedNorm_eq_norm_sqrt hH0, weightedOpNorm_eq_sqrtConj hH,
    ← sqrtConj_toEuclideanLin_sqrt hH, l2_opNorm_def]
  exact (toEuclideanCLM (n := n) (𝕜 := ℂ) (sqrtConj H A)).le_opNorm _

theorem weightedOpNorm_le_of_forall {H : Matrix n n ℂ} (hH : H.PosDef) {A : Matrix n n ℂ}
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℂ n, weightedNorm H (A.toEuclideanLin x) ≤ c * weightedNorm H x) :
    weightedOpNorm H A ≤ c := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  rw [weightedOpNorm_eq_sqrtConj hH, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y ↦ ?_
  have hxy := h (((CFC.sqrt H)⁻¹).toEuclideanLin y)
  have hinv : (CFC.sqrt H).toEuclideanLin (((CFC.sqrt H)⁻¹).toEuclideanLin y) = y := by
    rw [← mul_toEuclideanLin_apply, mul_inv_cfc_sqrt hH, one_toEuclideanLin_apply]
  rw [weightedNorm_eq_norm_sqrt hH0, weightedNorm_eq_norm_sqrt hH0,
    ← sqrtConj_toEuclideanLin_sqrt hH, hinv] at hxy
  exact hxy

theorem weightedOpNorm_mul_le {H : Matrix n n ℂ} (hH : H.PosDef) (A B : Matrix n n ℂ) :
    weightedOpNorm H (A * B) ≤ weightedOpNorm H A * weightedOpNorm H B := by
  rw [weightedOpNorm_eq_sqrtConj hH, weightedOpNorm_eq_sqrtConj hH,
    weightedOpNorm_eq_sqrtConj hH, sqrtConj_mul hH]
  exact norm_mul_le _ _

theorem weightedOpNorm_pow_le {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) (k : ℕ) :
    weightedOpNorm H (A ^ k) ≤ weightedOpNorm H A ^ k := by
  rcases k with _ | k
  · rw [pow_zero, pow_zero, weightedOpNorm_eq_sqrtConj hH, sqrtConj_one hH]
    exact Matrix.l2_opNorm_one_le
  · rw [weightedOpNorm_eq_sqrtConj hH, weightedOpNorm_eq_sqrtConj hH, sqrtConj_pow hH]
    exact norm_pow_le' _ (Nat.succ_pos k)

theorem l2_opNorm_le_mul_weightedOpNorm {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (A : Matrix n n ℂ) :
    ‖A‖ ≤ K_H * weightedOpNorm H A := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hK.le (weightedOpNorm_nonneg hH A)) fun x ↦ ?_
  calc ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) A) x‖
      = ‖A.toEuclideanLin x‖ := rfl
    _ ≤ Real.sqrt K_H * weightedNorm H (A.toEuclideanLin x) :=
        norm_le_sqrt_mul_weightedNorm hK hlo _
    _ ≤ Real.sqrt K_H * (weightedOpNorm H A * weightedNorm H x) :=
        mul_le_mul_of_nonneg_left (weightedNorm_toEuclideanLin_le hH A x) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt K_H * (weightedOpNorm H A * (Real.sqrt K_H * ‖x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (weightedNorm_le_sqrt_mul_norm hK.le hH0 hhi x)
            (weightedOpNorm_nonneg hH A)) (Real.sqrt_nonneg _)
    _ = (Real.sqrt K_H * Real.sqrt K_H) * weightedOpNorm H A * ‖x‖ := by ring
    _ = K_H * weightedOpNorm H A * ‖x‖ := by rw [Real.mul_self_sqrt hK.le]

theorem weightedOpNorm_le_mul_l2_opNorm {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (A : Matrix n n ℂ) :
    weightedOpNorm H A ≤ K_H * ‖A‖ := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  refine weightedOpNorm_le_of_forall hH (mul_nonneg hK.le (norm_nonneg A)) fun x ↦ ?_
  have hAx : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
    simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm x
  calc weightedNorm H (A.toEuclideanLin x)
      ≤ Real.sqrt K_H * ‖A.toEuclideanLin x‖ := weightedNorm_le_sqrt_mul_norm hK.le hH0 hhi _
    _ ≤ Real.sqrt K_H * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left hAx (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt K_H * (‖A‖ * (Real.sqrt K_H * weightedNorm H x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_weightedNorm hK hlo x) (norm_nonneg A))
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt K_H * Real.sqrt K_H) * ‖A‖ * weightedNorm H x := by ring
    _ = K_H * ‖A‖ * weightedNorm H x := by rw [Real.mul_self_sqrt hK.le]

theorem weightedNumericalRange_smul (H : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) :
    weightedNumericalRange H (c • A) = c • weightedNumericalRange H A := by
  ext z
  simp only [mem_weightedNumericalRange_iff, Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx1, rfl⟩
    refine ⟨weightedInner H x (A.toEuclideanLin x), ⟨x, hx1, rfl⟩, ?_⟩
    rw [map_smul, LinearMap.smul_apply, weightedInner_smul_right, smul_eq_mul]
  · rintro ⟨w, ⟨x, hx1, rfl⟩, rfl⟩
    refine ⟨x, hx1, ?_⟩
    rw [map_smul, LinearMap.smul_apply, weightedInner_smul_right, smul_eq_mul]

theorem weightedNumericalRange_real_smul (H : Matrix n n ℂ) (c : ℝ) (A : Matrix n n ℂ) :
    weightedNumericalRange H (c • A) = (c : ℂ) • weightedNumericalRange H A := by
  have hc : (c • A : Matrix n n ℂ) = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [hc, weightedNumericalRange_smul]

theorem weightedNumericalRadius_nonneg {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    0 ≤ weightedNumericalRadius H A := by
  rw [weightedNumericalRadius_eq_sqrtConj hH]
  exact Matrix.numericalRadius_nonneg _

theorem weightedNumericalRadius_le_weightedOpNorm {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) :
    weightedNumericalRadius H A ≤ weightedOpNorm H A := by
  rw [weightedNumericalRadius_eq_sqrtConj hH, weightedOpNorm_eq_sqrtConj hH]
  exact Matrix.numericalRadius_le_l2_opNorm _

theorem weightedOpNorm_le_two_mul_weightedNumericalRadius {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) :
    weightedOpNorm H A ≤ 2 * weightedNumericalRadius H A := by
  rw [weightedOpNorm_eq_sqrtConj hH, weightedNumericalRadius_eq_sqrtConj hH]
  have h := Matrix.half_mul_l2_opNorm_le_numericalRadius (sqrtConj H A)
  linarith

theorem weightedNumericalRadius_real_smul {H : Matrix n n ℂ} (hH : H.PosDef)
    (c : ℝ) (A : Matrix n n ℂ) :
    weightedNumericalRadius H (c • A) = |c| * weightedNumericalRadius H A := by
  have hc : (c • A : Matrix n n ℂ) = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [hc, weightedNumericalRadius_eq_sqrtConj hH, weightedNumericalRadius_eq_sqrtConj hH,
    sqrtConj_smul, Matrix.numericalRadius_smul, Complex.norm_real, Real.norm_eq_abs]

end SqrtBridge

end Papers.arxiv_2312_15546
