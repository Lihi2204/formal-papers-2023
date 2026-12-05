module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Cem Güneri, Tekgül
   Kalaycı, "On the hull and complementarity of one generator quasi-cyclic codes and
   four-circulant codes", arXiv:2307.05449 (v1), https://arxiv.org/abs/2307.05449. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.LinearCombination
public import Papers.arxiv_2307_05449.DoubleCirculant

/-!
# Section 4: Four-Circulant Codes (`arXiv:2307.05449v1`)

This module formalizes Section 4 of Zohreh Aliabadi, Cem Güneri, and Tekgül Kalaycı,
*"On the hull and complementarity of one generator quasi-cyclic codes and four-circulant codes"*
(`arXiv:2307.05449v1`):

1. **Four-circulant (FC) codes (`Section 4, p. 8`, Equation (10))**:
   - Polynomial and `Rm F m` generator rows `fcPolyRow1`, `fcPolyRow2`, `fcGenRow1`, `fcGenRow2`
   - `fourCirculantRmSubmodule`, `fourCirculantParamMap`, `ker_fourCirculantParamMap`,
     `fourCirculantCode`, `isQCCode_fourCirculantCode`
   - Dimension formula `dim_F C = 2m` (`finrank_fourCirculantCode`)
   - Constituent `2 × 4` generator matrices (Equation (11)) and Gram identity
     `G(α, α⁻¹) G(α⁻¹, α)ᵀ = A(α) I₂` (`fcConstituentMatrix`,
     `fcConstituentMatrix_mul_transpose`, Equations (12)–(13))
2. **Theorem 4.1 (`\label{4CHULL}`, `Section 4, p. 8`)**:
   For a four-circulant code `C` of length `4m` over `F` with defining polynomials `a₁(x), a₂(x)`
   and `u(x) = gcd(1 + a₁(x) a₁(x^{m-1}) + a₂(x) a₂(x^{m-1}), x^m - 1)` (`fcHullGcd`), the hull
   dimension is `h(C) = 2 deg u(x)` (`hullDim_fourCirculantCode`). In particular, a four-circulant
   code cannot have odd-dimensional hull (`even_hullDim_fourCirculantCode`,
   `not_odd_hullDim_fourCirculantCode`).
3. **Corollary 4.2 (`Section 4, p. 9`)**:
   `C` is LCD if and only if `gcd(1 + a₁(x) a₁(x^{m-1}) + a₂(x) a₂(x^{m-1}), x^m - 1) = 1`
   (`isLCD_fourCirculantCode_iff`).
4. **Theorem 4.3 (`\label{FCLCP}`, `Section 4, p. 9`)**:
   For two four-circulant codes `C` and `D` of length `4m` over `F` with defining polynomials
   `(a₁(x), a₂(x))` and `(b₁(x), b₂(x))`, and `c₁(x) = b₁(x) - a₁(x)`, `c₂(x) = b₂(x) - a₂(x)`,
   `(C, D)` is an LCP of codes if and only if
   `gcd(c₁(x) c₁(x^{m-1}) + c₂(x) c₂(x^{m-1}), x^m - 1) = 1`
   (`isLCP_fourCirculantCode_iff`), together with the `4 × 4` stacked constituent matrix
   determinant identity (`det_fcStackedConstituentMatrix`).
5. **Concrete verified examples (`Section 4, pp. 9–11`)**:
   Explicit witnesses for LCD, positive even hull dimension, and LCP four-circulant codes.
-/

@[expose] public section

namespace Papers.arxiv_2307_05449

open Polynomial Matrix Submodule

noncomputable section

/-! ### 1. Four-circulant codes, dimension `2m`, and constituent `2 × 4` matrices -/

section FourCirculantBasic

variable {F : Type*} [Field F] {m : ℕ}

/-- First polynomial generator tuple `(1, 0, a₁(x), a₂(x)) ∈ F[X]^4` of a four-circulant code
(`Equation (10), Section 4, p. 8`). -/
def fcPolyRow1 (a₁ a₂ : F[X]) : Fin 4 → F[X] :=
  ![1, 0, a₁, a₂]

/-- Second polynomial generator tuple `(0, 1, -a₂(x^{m-1}), a₁(x^{m-1})) ∈ F[X]^4` of a
four-circulant code (`Equation (10), Section 4, p. 8`). -/
def fcPolyRow2 (m : ℕ) (a₁ a₂ : F[X]) : Fin 4 → F[X] :=
  ![0, 1, -polyInvSubst m a₂, polyInvSubst m a₁]

/-- First `Rm F m`-generator row `(1, 0, a₁(x), a₂(x)) ∈ (Rm F m)^4` of a four-circulant code. -/
def fcGenRow1 (m : ℕ) (a₁ a₂ : F[X]) : Fin 4 → Rm F m :=
  fun j ↦ toRm m (fcPolyRow1 a₁ a₂ j)

/-- Second `Rm F m`-generator row `(0, 1, -a₂(x^{m-1}), a₁(x^{m-1})) ∈ (Rm F m)^4` of a
four-circulant code. -/
def fcGenRow2 (m : ℕ) (a₁ a₂ : F[X]) : Fin 4 → Rm F m :=
  fun j ↦ toRm m (fcPolyRow2 m a₁ a₂ j)

/-- The `2`-generator `Rm F m`-submodule of `(Rm F m)^4` defining a four-circulant code with
generator polynomials `(a₁(x), a₂(x))` (`Section 4, p. 8`). -/
def fourCirculantRmSubmodule (m : ℕ) (a₁ a₂ : F[X]) :
    Submodule (Rm F m) (Fin 4 → Rm F m) :=
  Submodule.span (Rm F m) {fcGenRow1 m a₁ a₂, fcGenRow2 m a₁ a₂}

/-- The `F`-linear parameterization `(Rm F m × Rm F m) →ₗ[F] (Fin 4 → Rm F m)` sending
`(r₁, r₂) ↦ r₁ · fcGenRow1 m a₁ a₂ + r₂ · fcGenRow2 m a₁ a₂`. -/
def fourCirculantParamMap (m : ℕ) (a₁ a₂ : F[X]) :
    (Rm F m × Rm F m) →ₗ[F] (Fin 4 → Rm F m) where
  toFun r j := r.1 * fcGenRow1 m a₁ a₂ j + r.2 * fcGenRow2 m a₁ a₂ j
  map_add' r s := by ext j; dsimp; ring
  map_smul' c r := by
    ext j
    dsimp
    rw [smul_add, smul_mul_assoc, smul_mul_assoc]

/-- Coordinate `0` of `fourCirculantParamMap m a₁ a₂ (r₁, r₂)` is `r₁`. -/
@[simp]
theorem fourCirculantParamMap_apply_zero (m : ℕ) (a₁ a₂ : F[X]) (r : Rm F m × Rm F m) :
    fourCirculantParamMap m a₁ a₂ r 0 = r.1 := by
  change r.1 * toRm m 1 + r.2 * toRm m 0 = r.1
  rw [map_one, map_zero, mul_one, mul_zero, add_zero]

/-- Coordinate `1` of `fourCirculantParamMap m a₁ a₂ (r₁, r₂)` is `r₂`. -/
@[simp]
theorem fourCirculantParamMap_apply_one (m : ℕ) (a₁ a₂ : F[X]) (r : Rm F m × Rm F m) :
    fourCirculantParamMap m a₁ a₂ r 1 = r.2 := by
  change r.1 * toRm m 0 + r.2 * toRm m 1 = r.2
  rw [map_zero, map_one, mul_zero, mul_one, zero_add]

/-- The parameterization `fourCirculantParamMap m a₁ a₂` has trivial kernel. -/
theorem ker_fourCirculantParamMap (m : ℕ) (a₁ a₂ : F[X]) :
    LinearMap.ker (fourCirculantParamMap m a₁ a₂) = ⊥ := by
  rw [eq_bot_iff]
  intro ⟨r₁, r₂⟩ hr
  rw [LinearMap.mem_ker] at hr
  have h0 := congrFun hr 0
  have h1 := congrFun hr 1
  rw [fourCirculantParamMap_apply_zero, Pi.zero_apply] at h0
  rw [fourCirculantParamMap_apply_one, Pi.zero_apply] at h1
  exact Prod.ext h0 h1

/-- The range of `fourCirculantParamMap m a₁ a₂` is
`(fourCirculantRmSubmodule m a₁ a₂).restrictScalars F`. -/
theorem range_fourCirculantParamMap (m : ℕ) (a₁ a₂ : F[X]) :
    LinearMap.range (fourCirculantParamMap m a₁ a₂) =
      (fourCirculantRmSubmodule m a₁ a₂).restrictScalars F := by
  ext v
  rw [LinearMap.mem_range, Submodule.restrictScalars_mem, fourCirculantRmSubmodule,
    Submodule.mem_span_pair]
  refine ⟨fun ⟨⟨r₁, r₂⟩, hr⟩ ↦ ⟨r₁, r₂, hr⟩, fun ⟨r₁, r₂, hr⟩ ↦ ⟨(r₁, r₂), hr⟩⟩

/-- **Four-circulant (FC) code (`Section 4, p. 8`, Equation (10))**: the 2-generator 4-QC code of
length `4m` over `F` corresponding under `qcPolyEquiv F m 4` to
`fourCirculantRmSubmodule m a₁ a₂`. -/
def fourCirculantCode (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    TauCeti.LinearCode F (Fin m × Fin 4) :=
  Submodule.map (qcPolyEquiv F m 4).symm.toLinearMap
    ((fourCirculantRmSubmodule m a₁ a₂).restrictScalars F)

/-- Every four-circulant code is a 4-QC code (`IsQCCode`). -/
theorem isQCCode_fourCirculantCode (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    IsQCCode (fourCirculantCode m a₁ a₂) :=
  isQCCode_map_qcPolyEquiv_symm (fourCirculantRmSubmodule m a₁ a₂)

/-- Characterization of codewords in `fourCirculantCode m a₁ a₂`. -/
theorem mem_fourCirculantCode_iff (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) (c : Fin m × Fin 4 → F) :
    c ∈ fourCirculantCode m a₁ a₂ ↔
      ∃ f₁ f₂ : F[X],
        c = (qcPolyEquiv F m 4).symm
          (fun j ↦ toRm m (f₁ * fcPolyRow1 a₁ a₂ j + f₂ * fcPolyRow2 m a₁ a₂ j)) := by
  rw [fourCirculantCode, Submodule.mem_map, ← range_fourCirculantParamMap]
  constructor
  · rintro ⟨v, ⟨⟨r₁, r₂⟩, rfl⟩, rfl⟩
    obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
    refine ⟨f₁, f₂, congrArg (qcPolyEquiv F m 4).symm (funext fun j ↦ ?_)⟩
    change toRm m f₁ * toRm m (fcPolyRow1 a₁ a₂ j) +
        toRm m f₂ * toRm m (fcPolyRow2 m a₁ a₂ j) =
      toRm m (f₁ * fcPolyRow1 a₁ a₂ j + f₂ * fcPolyRow2 m a₁ a₂ j)
    rw [map_add, map_mul, map_mul]
  · rintro ⟨f₁, f₂, rfl⟩
    refine ⟨fourCirculantParamMap m a₁ a₂ (toRm m f₁, toRm m f₂), ⟨(toRm m f₁, toRm m f₂), rfl⟩,
      congrArg (qcPolyEquiv F m 4).symm (funext fun j ↦ ?_)⟩
    change toRm m f₁ * toRm m (fcPolyRow1 a₁ a₂ j) +
        toRm m f₂ * toRm m (fcPolyRow2 m a₁ a₂ j) =
      toRm m (f₁ * fcPolyRow1 a₁ a₂ j + f₂ * fcPolyRow2 m a₁ a₂ j)
    rw [map_add, map_mul, map_mul]

/-- **Dimension of a Four-Circulant Code (`Section 4, p. 8`)**: `dim_F C = 2m`. -/
@[simp]
theorem finrank_fourCirculantCode (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    Module.finrank F (fourCirculantCode m a₁ a₂) = 2 * m := by
  have heq_map :
      Module.finrank F (fourCirculantCode m a₁ a₂) =
        Module.finrank F ((fourCirculantRmSubmodule m a₁ a₂).restrictScalars F) := by
    unfold fourCirculantCode
    exact LinearEquiv.finrank_map_eq (qcPolyEquiv F m 4).symm
      ((fourCirculantRmSubmodule m a₁ a₂).restrictScalars F)
  have hrn := LinearMap.finrank_range_add_finrank_ker (fourCirculantParamMap m a₁ a₂)
  rw [range_fourCirculantParamMap, ker_fourCirculantParamMap, finrank_bot, add_zero,
    Module.finrank_prod] at hrn
  have hrm_dim : Module.finrank F (Rm F m) = m :=
    (LinearEquiv.finrank_eq (TauCeti.cyclicQuotLinearEquiv F m).symm).trans
      (Module.finrank_fin_fun F)
  rw [heq_map, hrn, hrm_dim, two_mul]

/-- **Constituent `2 × 4` Generator Matrix (`Equation (11), Section 4, p. 8`)**:
at a root `α` of `x^m - 1` with reciprocal `α⁻¹`, the constituent generator matrix is
`![![1, 0, a₁(α), a₂(α)], ![0, 1, -a₂(α⁻¹), a₁(α⁻¹)]]`. -/
def fcConstituentMatrix (a₁_α a₂_α a₁_inv a₂_inv : F) : Matrix (Fin 2) (Fin 4) F :=
  ![![1, 0, a₁_α, a₂_α], ![0, 1, -a₂_inv, a₁_inv]]

/-- **Constituent Gram Matrix Identity (`Section 4, p. 8`, proof of Theorem 4.1)**:
For `G = fcConstituentMatrix a₁_α a₂_α a₁_inv a₂_inv` and the reciprocal matrix
`G' = fcConstituentMatrix a₁_inv a₂_inv a₁_α a₂_α`,
`G * G'ᵀ = (1 + a₁_α * a₁_inv + a₂_α * a₂_inv) • 1`. -/
theorem fcConstituentMatrix_mul_transpose (a₁_α a₂_α a₁_inv a₂_inv : F) :
    fcConstituentMatrix a₁_α a₂_α a₁_inv a₂_inv *
        (fcConstituentMatrix a₁_inv a₂_inv a₁_α a₂_α).transpose =
      (1 + a₁_α * a₁_inv + a₂_α * a₂_inv) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  dsimp [fcConstituentMatrix, Matrix.transpose]
  fin_cases i <;> fin_cases j <;> simp <;> ring

end FourCirculantBasic

/-! ### 2. Theorem 4.1 and Corollary 4.2 (Hull Dimension and LCD Criterion for FC Codes) -/

section HullAndLCD

variable {F : Type*} [Field F]

/-- The hull polynomial `A(x) = 1 + a₁(x) a₁(x^{m-1}) + a₂(x) a₂(x^{m-1})` of a four-circulant code
(`Theorem 4.1, Section 4, p. 8`). -/
def fcHullPoly (m : ℕ) (a₁ a₂ : F[X]) : F[X] :=
  1 + a₁ * polyInvSubst m a₁ + a₂ * polyInvSubst m a₂

/-- The monic hull GCD `u(x) = gcd(1 + a₁(x) a₁(x^{m-1}) + a₂(x) a₂(x^{m-1}), x^m - 1)` of a
four-circulant code (`Theorem 4.1, Section 4, p. 8`). -/
def fcHullGcd (m : ℕ) (a₁ a₂ : F[X]) : F[X] :=
  gcdWithXMPowSubOne m (fcHullPoly m a₁ a₂)

private theorem toRm_sum_fcPolyRow1_mul_inv_fcPolyRow1 (m : ℕ) (a₁ a₂ : F[X]) :
    toRm m (∑ j : Fin 4, fcPolyRow1 a₁ a₂ j * polyInvSubst m (fcPolyRow1 a₁ a₂ j)) =
      toRm m (fcHullPoly m a₁ a₂) := by
  rw [Fin.sum_univ_four]
  dsimp [fcPolyRow1, fcHullPoly]
  rw [polyInvSubst_one, polyInvSubst_zero]
  congr 1
  ring

private theorem toRm_sum_fcPolyRow2_mul_inv_fcPolyRow1 (m : ℕ) (a₁ a₂ : F[X]) :
    toRm m (∑ j : Fin 4, fcPolyRow2 m a₁ a₂ j * polyInvSubst m (fcPolyRow1 a₁ a₂ j)) = 0 := by
  rw [Fin.sum_univ_four]
  dsimp [fcPolyRow1, fcPolyRow2]
  rw [polyInvSubst_one, polyInvSubst_zero]
  have : (0 : F[X]) * 1 + 1 * 0 + -polyInvSubst m a₂ * polyInvSubst m a₁ +
      polyInvSubst m a₁ * polyInvSubst m a₂ = 0 := by ring
  rw [this, map_zero]

private theorem toRm_sum_fcPolyRow1_mul_inv_fcPolyRow2 (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    toRm m (∑ j : Fin 4, fcPolyRow1 a₁ a₂ j * polyInvSubst m (fcPolyRow2 m a₁ a₂ j)) = 0 := by
  rw [Fin.sum_univ_four]
  dsimp [fcPolyRow1, fcPolyRow2]
  rw [polyInvSubst_zero, polyInvSubst_one, polyInvSubst_neg]
  simp only [map_add, map_mul, map_neg, map_zero, map_one,
    toRm_polyInvSubst_polyInvSubst]
  ring

private theorem toRm_sum_fcPolyRow2_mul_inv_fcPolyRow2 (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    toRm m (∑ j : Fin 4, fcPolyRow2 m a₁ a₂ j * polyInvSubst m (fcPolyRow2 m a₁ a₂ j)) =
      toRm m (fcHullPoly m a₁ a₂) := by
  rw [Fin.sum_univ_four]
  dsimp [fcPolyRow2, fcHullPoly]
  rw [polyInvSubst_zero, polyInvSubst_one, polyInvSubst_neg]
  simp only [map_add, map_mul, map_neg, map_zero, map_one,
    toRm_polyInvSubst_polyInvSubst]
  ring

/-- Characterization of Euclidean dual membership for codewords of `fourCirculantCode m a₁ a₂`:
`(qcPolyEquiv F m 4).symm (fourCirculantParamMap m a₁ a₂ (r₁, r₂)) ∈
  (fourCirculantCode m a₁ a₂).euclideanDual`
if and only if `r₁ * toRm m (fcHullPoly m a₁ a₂) = 0 ∧ r₂ * toRm m (fcHullPoly m a₁ a₂) = 0`. -/
theorem mem_euclideanDual_fourCirculantCode_iff (m : ℕ) [NeZero m] (a₁ a₂ : F[X])
    (r₁ r₂ : Rm F m) :
    (qcPolyEquiv F m 4).symm (fourCirculantParamMap m a₁ a₂ (r₁, r₂)) ∈
      (fourCirculantCode m a₁ a₂).euclideanDual ↔
    r₁ * toRm m (fcHullPoly m a₁ a₂) = 0 ∧ r₂ * toRm m (fcHullPoly m a₁ a₂) = 0 := by
  obtain ⟨f₁, rfl⟩ : ∃ f₁, toRm m f₁ = r₁ := Ideal.Quotient.mk_surjective r₁
  obtain ⟨f₂, rfl⟩ : ∃ f₂, toRm m f₂ = r₂ := Ideal.Quotient.mk_surjective r₂
  set w : Fin 4 → F[X] := fun j ↦ f₁ * fcPolyRow1 a₁ a₂ j + f₂ * fcPolyRow2 m a₁ a₂ j
  have hparam :
      fourCirculantParamMap m a₁ a₂ (toRm m f₁, toRm m f₂) = fun j ↦ toRm m (w j) := by
    ext j
    change toRm m f₁ * toRm m (fcPolyRow1 a₁ a₂ j) +
        toRm m f₂ * toRm m (fcPolyRow2 m a₁ a₂ j) =
      toRm m (f₁ * fcPolyRow1 a₁ a₂ j + f₂ * fcPolyRow2 m a₁ a₂ j)
    rw [map_add, map_mul, map_mul]
  rw [hparam, Submodule.mem_euclideanDual]
  have hquant :
      (∀ x ∈ fourCirculantCode m a₁ a₂,
        x ⬝ᵥ (qcPolyEquiv F m 4).symm (fun j ↦ toRm m (w j)) = 0) ↔
      (∀ k₁ k₂ : F[X],
        (qcPolyEquiv F m 4).symm (fun j ↦ toRm m (w j)) ⬝ᵥ
          (qcPolyEquiv F m 4).symm
            (fun j ↦ toRm m (k₁ * fcPolyRow1 a₁ a₂ j + k₂ * fcPolyRow2 m a₁ a₂ j)) = 0) := by
    constructor
    · intro h k₁ k₂
      rw [dotProduct_comm]
      exact h _ ((mem_fourCirculantCode_iff m a₁ a₂ _).mpr ⟨k₁, k₂, rfl⟩)
    · intro h x hx
      obtain ⟨k₁, k₂, rfl⟩ := (mem_fourCirculantCode_iff m a₁ a₂ x).mp hx
      rw [dotProduct_comm]
      exact h k₁ k₂
  rw [hquant]
  set A := fcHullPoly m a₁ a₂
  have hdot : ∀ k₁ k₂ : F[X],
      (qcPolyEquiv F m 4).symm (fun j ↦ toRm m (w j)) ⬝ᵥ
        (qcPolyEquiv F m 4).symm
          (fun j ↦ toRm m (k₁ * fcPolyRow1 a₁ a₂ j + k₂ * fcPolyRow2 m a₁ a₂ j)) =
      rmCoeffZero F m
        (toRm m (polyInvSubst m k₁) * (toRm m f₁ * toRm m A) +
          toRm m (polyInvSubst m k₂) * (toRm m f₂ * toRm m A)) := by
    intro k₁ k₂
    have hu : ∀ j : Fin 4,
        qcPolyEquiv F m 4 ((qcPolyEquiv F m 4).symm (fun j' ↦ toRm m (w j'))) j =
          toRm m (w j) := fun j ↦
      congrFun ((qcPolyEquiv F m 4).apply_symm_apply _) j
    have hv : ∀ j : Fin 4,
        qcPolyEquiv F m 4
          ((qcPolyEquiv F m 4).symm
            (fun j' ↦ toRm m (k₁ * fcPolyRow1 a₁ a₂ j' + k₂ * fcPolyRow2 m a₁ a₂ j'))) j =
          toRm m (k₁ * fcPolyRow1 a₁ a₂ j + k₂ * fcPolyRow2 m a₁ a₂ j) := fun j ↦
      congrFun ((qcPolyEquiv F m 4).apply_symm_apply _) j
    rw [dotProduct_eq_rmCoeffZero_sum _ _ w
      (fun j ↦ k₁ * fcPolyRow1 a₁ a₂ j + k₂ * fcPolyRow2 m a₁ a₂ j) hu hv]
    congr 1
    have hsum_split :
        (∑ j : Fin 4,
          w j * polyInvSubst m (k₁ * fcPolyRow1 a₁ a₂ j + k₂ * fcPolyRow2 m a₁ a₂ j)) =
        polyInvSubst m k₁ * f₁ *
            (∑ j : Fin 4, fcPolyRow1 a₁ a₂ j * polyInvSubst m (fcPolyRow1 a₁ a₂ j)) +
          polyInvSubst m k₁ * f₂ *
            (∑ j : Fin 4, fcPolyRow2 m a₁ a₂ j * polyInvSubst m (fcPolyRow1 a₁ a₂ j)) +
          polyInvSubst m k₂ * f₁ *
            (∑ j : Fin 4, fcPolyRow1 a₁ a₂ j * polyInvSubst m (fcPolyRow2 m a₁ a₂ j)) +
          polyInvSubst m k₂ * f₂ *
            (∑ j : Fin 4, fcPolyRow2 m a₁ a₂ j * polyInvSubst m (fcPolyRow2 m a₁ a₂ j)) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [w]
      rw [polyInvSubst_add, polyInvSubst_mul, polyInvSubst_mul]
      ring
    rw [hsum_split]
    simp only [map_add, map_mul,
      toRm_sum_fcPolyRow1_mul_inv_fcPolyRow1,
      toRm_sum_fcPolyRow2_mul_inv_fcPolyRow1,
      toRm_sum_fcPolyRow1_mul_inv_fcPolyRow2,
      toRm_sum_fcPolyRow2_mul_inv_fcPolyRow2]
    ring
  simp_rw [hdot]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← forall_rmCoeffZero_toRm_mul_eq_zero_iff]
      intro k
      have hk := h (polyInvSubst m k) 0
      rw [toRm_polyInvSubst_polyInvSubst, polyInvSubst_zero, map_zero, zero_mul, add_zero] at hk
      exact hk
    · rw [← forall_rmCoeffZero_toRm_mul_eq_zero_iff]
      intro k
      have hk := h 0 (polyInvSubst m k)
      rw [polyInvSubst_zero, map_zero, zero_mul, zero_add, toRm_polyInvSubst_polyInvSubst] at hk
      exact hk
  · rintro ⟨h1, h2⟩ k₁ k₂
    rw [h1, h2, mul_zero, mul_zero, add_zero, map_zero]

/-- **Theorem 4.1 (`\label{4CHULL}`, `arXiv:2307.05449v1`, Section 4, p. 8)**:
Let `C` be a four-circulant code of length `4m` over `F` with defining polynomials `a₁(x), a₂(x)`
and `u(x) = gcd(1 + a₁(x) a₁(x^{m-1}) + a₂(x) a₂(x^{m-1}), x^m - 1)` (`fcHullGcd m a₁ a₂`).
Then `h(C) = 2 deg u(x)`. -/
theorem hullDim_fourCirculantCode (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    (fourCirculantCode m a₁ a₂).hullDim = 2 * (fcHullGcd m a₁ a₂).natDegree := by
  set A := fcHullPoly m a₁ a₂
  set U := LinearMap.ker (rmMulRightLinearMap m A)
  let Φ : (Rm F m × Rm F m) →ₗ[F] Fin m × Fin 4 → F :=
    (qcPolyEquiv F m 4).symm.toLinearMap ∘ₗ fourCirculantParamMap m a₁ a₂
  have hker_Φ : LinearMap.ker Φ = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    simp only [Φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff] at hr
    have hmem : r ∈ LinearMap.ker (fourCirculantParamMap m a₁ a₂) := hr
    rwa [ker_fourCirculantParamMap] at hmem
  have himg_eq :
      Submodule.map Φ (U.prod U) = (fourCirculantCode m a₁ a₂).euclideanHull := by
    ext c
    rw [Submodule.mem_map, Submodule.mem_euclideanHull]
    constructor
    · rintro ⟨⟨r₁, r₂⟩, ⟨hr₁, hr₂⟩, rfl⟩
      change r₁ * toRm m A = 0 at hr₁
      change r₂ * toRm m A = 0 at hr₂
      refine ⟨?_, (mem_euclideanDual_fourCirculantCode_iff m a₁ a₂ r₁ r₂).mpr ⟨hr₁, hr₂⟩⟩
      rw [fourCirculantCode, Submodule.mem_map, ← range_fourCirculantParamMap]
      exact ⟨fourCirculantParamMap m a₁ a₂ (r₁, r₂), ⟨(r₁, r₂), rfl⟩, rfl⟩
    · rintro ⟨hcC, hcD⟩
      rw [fourCirculantCode, Submodule.mem_map, ← range_fourCirculantParamMap] at hcC
      rcases hcC with ⟨v, ⟨⟨r₁, r₂⟩, rfl⟩, rfl⟩
      obtain ⟨hr₁, hr₂⟩ :=
        (mem_euclideanDual_fourCirculantCode_iff m a₁ a₂ r₁ r₂).mp hcD
      exact ⟨(r₁, r₂), ⟨hr₁, hr₂⟩, rfl⟩
  let ΦU : (U.prod U) →ₗ[F] Fin m × Fin 4 → F := Φ.domRestrict (U.prod U)
  have hrange_ΦU : LinearMap.range ΦU = (fourCirculantCode m a₁ a₂).euclideanHull := by
    rw [← himg_eq]
    ext c
    simp [ΦU, Submodule.mem_map]
  have hker_ΦU : LinearMap.ker ΦU = ⊥ := by
    rw [eq_bot_iff]
    intro ⟨r, hr⟩ h0
    rw [LinearMap.mem_ker] at h0
    have hΦr : r ∈ LinearMap.ker Φ := h0
    rw [hker_Φ, Submodule.mem_bot] at hΦr
    exact Subtype.ext hΦr
  have hrn := LinearMap.finrank_range_add_finrank_ker ΦU
  rw [hrange_ΦU, hker_ΦU, finrank_bot, add_zero] at hrn
  have hprod_dim :
      Module.finrank F (U.prod U) = 2 * (fcHullGcd m a₁ a₂).natDegree := by
    have hU : Module.finrank F U = (fcHullGcd m a₁ a₂).natDegree :=
      finrank_ker_rmMulRightLinearMap A
    have hequiv : (U.prod U : Submodule F (Rm F m × Rm F m)) ≃ₗ[F] (U × U) :=
      Submodule.prodEquiv U U
    rw [LinearEquiv.finrank_eq hequiv, Module.finrank_prod, hU, two_mul]
  rw [Submodule.hullDim_def, hrn, hprod_dim]

/-- **Even Hull Dimension of Four-Circulant Codes (`Theorem 4.1, Section 4, p. 8`)**:
Every four-circulant code has even hull dimension. -/
theorem even_hullDim_fourCirculantCode (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    Even (fourCirculantCode m a₁ a₂).hullDim := by
  rw [hullDim_fourCirculantCode]
  exact even_two_mul _

/-- **No Odd-Dimensional Hull for Four-Circulant Codes (`Theorem 4.1, Section 4, p. 8`)**:
A four-circulant code cannot have odd-dimensional hull. -/
theorem not_odd_hullDim_fourCirculantCode (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    ¬ Odd (fourCirculantCode m a₁ a₂).hullDim :=
  Nat.not_odd_iff_even.mpr (even_hullDim_fourCirculantCode m a₁ a₂)

/-- **Corollary 4.2 (`arXiv:2307.05449v1`, Section 4, p. 9)**:
The four-circulant code `C` with defining polynomials `a₁(x), a₂(x)` is LCD if and only if
`gcd(1 + a₁(x) a₁(x^{m-1}) + a₂(x) a₂(x^{m-1}), x^m - 1) = 1`. -/
theorem isLCD_fourCirculantCode_iff (m : ℕ) [NeZero m] (a₁ a₂ : F[X]) :
    (fourCirculantCode m a₁ a₂).IsLCD ↔ fcHullGcd m a₁ a₂ = 1 := by
  rw [Submodule.isLCD_iff_hullDim_eq_zero, hullDim_fourCirculantCode, mul_eq_zero,
    or_iff_right (by omega : (2 : ℕ) ≠ 0)]
  have hmon : (fcHullGcd m a₁ a₂).Monic := monic_gcdWithXMPowSubOne _
  constructor
  · exact Polynomial.eq_one_of_monic_natDegree_zero hmon
  · intro h1; rw [h1, natDegree_one]

end HullAndLCD

/-! ### 3. Theorem 4.3 (LCP of Four-Circulant Codes) and Concrete Witnesses -/

section FourCirculantLCP

variable {F : Type*} [Field F]

/-- **Theorem 4.3 (`\label{FCLCP}`, `arXiv:2307.05449v1`, Section 4, p. 9)**:
Let `C` and `D` be four-circulant codes of length `4m` over `F` with defining polynomials
`(a₁(x), a₂(x))` and `(b₁(x), b₂(x))`, and let `c₁(x) = b₁(x) - a₁(x)` and
`c₂(x) = b₂(x) - a₂(x)`. Then `(C, D)` is an LCP of codes if and only if
`gcd(c₁(x) c₁(x^{m-1}) + c₂(x) c₂(x^{m-1}), x^m - 1) = 1`. -/
theorem isLCP_fourCirculantCode_iff (m : ℕ) [NeZero m] (a₁ a₂ b₁ b₂ : F[X]) :
    IsLCP (fourCirculantCode m a₁ a₂) (fourCirculantCode m b₁ b₂) ↔
      gcdWithXMPowSubOne m
        ((b₁ - a₁) * polyInvSubst m (b₁ - a₁) +
          (b₂ - a₂) * polyInvSubst m (b₂ - a₂)) = 1 := by
  have hdim_sum :
      Module.finrank F (fourCirculantCode m a₁ a₂) +
        Module.finrank F (fourCirculantCode m b₁ b₂) =
      Fintype.card (Fin m × Fin 4) := by
    rw [finrank_fourCirculantCode, finrank_fourCirculantCode, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    omega
  rw [isLCP_iff_inf_eq_bot_of_finrank_add_eq hdim_sum]
  set c₁ := b₁ - a₁
  set c₂ := b₂ - a₂
  have hdet_eq :
      c₁ * polyInvSubst m c₁ - c₂ * -polyInvSubst m c₂ =
        c₁ * polyInvSubst m c₁ + c₂ * polyInvSubst m c₂ := by ring
  rw [← hdet_eq,
    ← rmMatrix2x2_ker_eq_bot_iff c₁ c₂ (-polyInvSubst m c₂) (polyInvSubst m c₁)]
  constructor
  · intro hinf r₁ r₂ h1 h2
    have hmem_inf :
        (qcPolyEquiv F m 4).symm (fourCirculantParamMap m a₁ a₂ (r₁, r₂)) ∈
          fourCirculantCode m a₁ a₂ ⊓ fourCirculantCode m b₁ b₂ := by
      rw [Submodule.mem_inf]
      refine ⟨?_, ?_⟩
      · rw [fourCirculantCode, Submodule.mem_map, ← range_fourCirculantParamMap]
        exact ⟨fourCirculantParamMap m a₁ a₂ (r₁, r₂), ⟨(r₁, r₂), rfl⟩, rfl⟩
      · rw [fourCirculantCode, Submodule.mem_map, ← range_fourCirculantParamMap]
        refine ⟨fourCirculantParamMap m b₁ b₂ (r₁, r₂), ⟨(r₁, r₂), rfl⟩,
          congrArg (qcPolyEquiv F m 4).symm (funext fun j ↦ ?_)⟩
        fin_cases j
        · simp
        · simp
        · change r₁ * toRm m b₁ + r₂ * toRm m (-polyInvSubst m b₂) =
            r₁ * toRm m a₁ + r₂ * toRm m (-polyInvSubst m a₂)
          have h1' :
              (r₁ * toRm m b₁ + r₂ * toRm m (-polyInvSubst m b₂)) -
                (r₁ * toRm m a₁ + r₂ * toRm m (-polyInvSubst m a₂)) =
              r₁ * toRm m c₁ + r₂ * toRm m (-polyInvSubst m c₂) := by
            dsimp [c₁, c₂]
            rw [polyInvSubst_sub]
            simp only [map_sub, map_neg]
            ring
          exact sub_eq_zero.mp (h1'.trans h1)
        · change r₁ * toRm m b₂ + r₂ * toRm m (polyInvSubst m b₁) =
            r₁ * toRm m a₂ + r₂ * toRm m (polyInvSubst m a₁)
          have h2' :
              (r₁ * toRm m b₂ + r₂ * toRm m (polyInvSubst m b₁)) -
                (r₁ * toRm m a₂ + r₂ * toRm m (polyInvSubst m a₁)) =
              r₁ * toRm m c₂ + r₂ * toRm m (polyInvSubst m c₁) := by
            dsimp [c₁, c₂]
            rw [polyInvSubst_sub]
            simp only [map_sub]
            ring
          exact sub_eq_zero.mp (h2'.trans h2)
    rw [hinf, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem_inf
    have hker : (r₁, r₂) ∈ LinearMap.ker (fourCirculantParamMap m a₁ a₂) := hmem_inf
    rw [ker_fourCirculantParamMap, Submodule.mem_bot, Prod.ext_iff] at hker
    exact hker
  · intro hker
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases hx with ⟨hxC, hxD⟩
    rw [fourCirculantCode, Submodule.mem_map, ← range_fourCirculantParamMap] at hxC
    rw [fourCirculantCode, Submodule.mem_map, ← range_fourCirculantParamMap] at hxD
    rcases hxC with ⟨v, ⟨⟨r₁, r₂⟩, rfl⟩, rfl⟩
    rcases hxD with ⟨w, ⟨⟨s₁, s₂⟩, rfl⟩, hweq⟩
    have hvw :
        fourCirculantParamMap m b₁ b₂ (s₁, s₂) =
          fourCirculantParamMap m a₁ a₂ (r₁, r₂) :=
      (qcPolyEquiv F m 4).symm.injective hweq
    have hs₁ : s₁ = r₁ := by
      have h0 := congrFun hvw 0
      simpa using h0
    have hs₂ : s₂ = r₂ := by
      have h1 := congrFun hvw 1
      simpa using h1
    rw [hs₁, hs₂] at hvw
    have h2 := congrFun hvw 2
    have h3 := congrFun hvw 3
    change r₁ * toRm m b₁ + r₂ * toRm m (-polyInvSubst m b₂) =
      r₁ * toRm m a₁ + r₂ * toRm m (-polyInvSubst m a₂) at h2
    change r₁ * toRm m b₂ + r₂ * toRm m (polyInvSubst m b₁) =
      r₁ * toRm m a₂ + r₂ * toRm m (polyInvSubst m a₁) at h3
    have h_eq1 : r₁ * toRm m c₁ + r₂ * toRm m (-polyInvSubst m c₂) = 0 := by
      calc
        r₁ * toRm m c₁ + r₂ * toRm m (-polyInvSubst m c₂) =
            (r₁ * toRm m b₁ + r₂ * toRm m (-polyInvSubst m b₂)) -
              (r₁ * toRm m a₁ + r₂ * toRm m (-polyInvSubst m a₂)) := by
          dsimp [c₁, c₂]
          rw [polyInvSubst_sub]
          simp only [map_sub, map_neg]
          ring
        _ = 0 := sub_eq_zero.mpr h2
    have h_eq2 : r₁ * toRm m c₂ + r₂ * toRm m (polyInvSubst m c₁) = 0 := by
      calc
        r₁ * toRm m c₂ + r₂ * toRm m (polyInvSubst m c₁) =
            (r₁ * toRm m b₂ + r₂ * toRm m (polyInvSubst m b₁)) -
              (r₁ * toRm m a₂ + r₂ * toRm m (polyInvSubst m a₁)) := by
          dsimp [c₁, c₂]
          rw [polyInvSubst_sub]
          simp only [map_sub]
          ring
        _ = 0 := sub_eq_zero.mpr h3
    obtain ⟨rfl, rfl⟩ := hker r₁ r₂ h_eq1 h_eq2
    rw [Submodule.mem_bot, Prod.mk_zero_zero, map_zero, map_zero]

/-- **Stacked `4 × 4` Constituent Matrix (`Theorem 4.3 proof, Section 4, p. 9`)**:
the `4 × 4` matrix formed by stacking the constituent `2 × 4` generator matrices of `C` and `D` at
a root `α` of `x^m - 1` and its reciprocal `α⁻¹`. -/
def fcStackedConstituentMatrix (a₁_α a₂_α a₁_inv a₂_inv b₁_α b₂_α b₁_inv b₂_inv : F) :
    Matrix (Fin 4) (Fin 4) F :=
  ![![1, 0, a₁_α, a₂_α],
    ![0, 1, -a₂_inv, a₁_inv],
    ![1, 0, b₁_α, b₂_α],
    ![0, 1, -b₂_inv, b₁_inv]]

/-- **Determinant of the Stacked `4 × 4` Constituent Matrix (`Theorem 4.3 proof, Section 4,
pp. 9–10`)**:
`det (fcStackedConstituentMatrix a₁_α a₂_α a₁_inv a₂_inv b₁_α b₂_α b₁_inv b₂_inv) =
  (b₁_α - a₁_α) * (b₁_inv - a₁_inv) + (b₂_α - a₂_α) * (b₂_inv - a₂_inv)`. -/
theorem det_fcStackedConstituentMatrix
    (a₁_α a₂_α a₁_inv a₂_inv b₁_α b₂_α b₁_inv b₂_inv : F) :
    (fcStackedConstituentMatrix a₁_α a₂_α a₁_inv a₂_inv b₁_α b₂_α b₁_inv b₂_inv).det =
      (b₁_α - a₁_α) * (b₁_inv - a₁_inv) + (b₂_α - a₂_α) * (b₂_inv - a₂_inv) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  dsimp [fcStackedConstituentMatrix, Matrix.submatrix, Fin.succAbove]
  simp
  ring

/-- **Concrete Four-Circulant Witnesses (`Section 4`)**:
For any field `F` and any `m ≠ 0`:
1. `(a₁, a₂) = (0, 0)` gives an LCD four-circulant code `fourCirculantCode m 0 0` of dimension `2m`
   with `hullDim = 0`.
2. `(a₁, a₂) = (0, 0)` and `(b₁, b₂) = (1, 0)` give an LCP of four-circulant codes
   `IsLCP (fourCirculantCode m 0 0) (fourCirculantCode m 1 0)`. -/
theorem fourCirculantCode_zero_isLCD_and_isLCP (m : ℕ) [NeZero m] :
    (fourCirculantCode m (0 : F[X]) 0).hullDim = 0 ∧
      (fourCirculantCode m (0 : F[X]) 0).IsLCD ∧
      IsLCP (fourCirculantCode m (0 : F[X]) 0) (fourCirculantCode m (1 : F[X]) 0) := by
  have hu : fcHullGcd m (0 : F[X]) 0 = 1 := by
    unfold fcHullGcd fcHullPoly
    rw [zero_mul, add_zero, add_zero]
    have hd : gcdWithXMPowSubOne m (1 : F[X]) ∣ 1 := gcdWithXMPowSubOne_dvd_left 1
    exact Polynomial.eq_one_of_monic_natDegree_zero (monic_gcdWithXMPowSubOne 1)
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr hd))
  have hhull : (fourCirculantCode m (0 : F[X]) 0).hullDim = 0 := by
    rw [hullDim_fourCirculantCode, hu, natDegree_one, mul_zero]
  have hlcd : (fourCirculantCode m (0 : F[X]) 0).IsLCD :=
    (isLCD_fourCirculantCode_iff m 0 0).mpr hu
  have hlcp : IsLCP (fourCirculantCode m (0 : F[X]) 0) (fourCirculantCode m (1 : F[X]) 0) := by
    rw [isLCP_fourCirculantCode_iff]
    rw [sub_zero, sub_self, polyInvSubst_one, mul_one, zero_mul, add_zero]
    have hd : gcdWithXMPowSubOne m (1 : F[X]) ∣ 1 := gcdWithXMPowSubOne_dvd_left 1
    exact Polynomial.eq_one_of_monic_natDegree_zero (monic_gcdWithXMPowSubOne 1)
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr hd))
  exact ⟨hhull, hlcd, hlcp⟩

/-- **Table 6 Witness (`\label{BINFCLCD}`, `arXiv:2307.05449v1`, Section 4, p. 9)**:
Over `𝔽₂` (`ZMod 2`), for `m = 3` and `(a₁(X), a₂(X)) = (X + 1, X^2 + X)`, the binary
four-circulant code `fourCirculantCode 3 a₁ a₂` of length `12` and dimension `6` is LCD. -/
theorem table6_m3_binary_fc_isLCD :
    (fourCirculantCode 3 (X + 1 : (ZMod 2)[X]) (X ^ 2 + X)).IsLCD := by
  rw [isLCD_fourCirculantCode_iff]
  unfold fcHullGcd fcHullPoly
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hPR :
      toRm 3 (1 + (X + 1) * polyInvSubst 3 (X + 1) +
        (X ^ 2 + X) * polyInvSubst 3 (X ^ 2 + X) : (ZMod 2)[X]) = toRm 3 1 := by
    simp only [polyInvSubst_add, polyInvSubst_pow, polyInvSubst_X, polyInvSubst_one]
    rw [toRm_eq_iff_dvd_sub]
    refine ⟨X ^ 3 + X ^ 2 + X + 1, ?_⟩
    linear_combination (X ^ 3 + X ^ 2 + X + 1) * h2
  exact gcdWithXMPowSubOne_eq_of_toRm_eq_and_bezout monic_one hPR dvd_rfl (one_dvd _)
    (by ring : (1 : (ZMod 2)[X]) * 1 + 0 * (X ^ 3 - 1) = 1)

/-- **Table 7 Witness (`\label{TERFCLCD}`, `arXiv:2307.05449v1`, Section 4, p. 9)**:
Over `𝔽₃` (`ZMod 3`), for `m = 4` and `(a₁(X), a₂(X)) = (2 X^3 + X^2 + 1, 2 X^3 + 1)`, the ternary
four-circulant code `fourCirculantCode 4 a₁ a₂` of length `16` and dimension `8` is LCD. -/
theorem table7_m4_ternary_fc_isLCD :
    (fourCirculantCode 4 (2 * X ^ 3 + X ^ 2 + 1 : (ZMod 3)[X]) (2 * X ^ 3 + 1)).IsLCD := by
  rw [isLCD_fourCirculantCode_iff]
  unfold fcHullGcd fcHullPoly
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 3)[X] 3)
  have h2_eq : (2 : (ZMod 3)[X]) = C (2 : ZMod 3) := (map_ofNat C 2).symm
  set a₁ : (ZMod 3)[X] := 2 * X ^ 3 + X ^ 2 + 1
  set a₂ : (ZMod 3)[X] := 2 * X ^ 3 + 1
  have ha1_inv : toRm 4 (polyInvSubst 4 a₁) = toRm 4 (X ^ 2 + 2 * X + 1) := by
    dsimp [a₁]
    rw [h2_eq]
    simp only [polyInvSubst_add, polyInvSubst_mul, polyInvSubst_C, polyInvSubst_one, map_add,
      map_mul, map_one,
      toRm_polyInvSubst_X_pow (m := 4) (k := 3) (by decide) (by decide),
      toRm_polyInvSubst_X_pow (m := 4) (k := 2) (by decide) (by decide), map_pow]
    ring
  have ha2_inv : toRm 4 (polyInvSubst 4 a₂) = toRm 4 (2 * X + 1) := by
    dsimp [a₂]
    rw [h2_eq]
    simp only [polyInvSubst_add, polyInvSubst_mul, polyInvSubst_C, polyInvSubst_one, map_add,
      map_mul, map_one,
      toRm_polyInvSubst_X_pow (m := 4) (k := 3) (by decide) (by decide), map_pow]
    ring
  have hPR :
      toRm 4 (1 + a₁ * polyInvSubst 4 a₁ + a₂ * polyInvSubst 4 a₂) =
        toRm 4 (2 * X ^ 2 : (ZMod 3)[X]) := by
    rw [map_add, map_add, map_one, map_mul, map_mul, ha1_inv, ha2_inv, ← map_mul, ← map_mul,
      ← map_one (toRm 4), ← map_add, ← map_add, toRm_eq_iff_dvd_sub]
    refine ⟨2 * X, ?_⟩
    dsimp [a₁, a₂]
    linear_combination (3 * X ^ 4 + 2 * X ^ 3 + 2 * X + 1) * h3
  have hbez : (2 * X ^ 2) * (2 * X ^ 2) + (-1 : (ZMod 3)[X]) * (X ^ 4 - 1) = 1 := by
    linear_combination X ^ 4 * h3
  exact gcdWithXMPowSubOne_eq_of_toRm_eq_and_bezout monic_one hPR (one_dvd _) (one_dvd _) hbez

end FourCirculantLCP

end

end Papers.arxiv_2307_05449
