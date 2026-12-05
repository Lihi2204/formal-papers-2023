module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuhira Nagano, "On Riemann type relations
   for theta functions on bounded symmetric domains of type I", arXiv:2301.09243,
   https://arxiv.org/abs/2301.09243, DOI: https://doi.org/10.1016/j.laa.2023.05.003. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Quadratic.Radicand

import TauCeti.Algebra.Squarefree

/-!
# Imaginary Quadratic Fields, Integral Matrix Lattices, and Dual Scaling

Algebraic number-theoretic and matrix-lattice foundations for theta functions over an imaginary
quadratic field $K = \mathbb{Q}(\sqrt{-d})$ ($d > 0$ squarefree):

1. Canonical model `ImagQuadField` of $\mathbb{Q}(\sqrt{-d})$, classification
   `existsUnique_imagQuadField_algEquiv`, upper-half-plane embedding
   `imagQuadToComplex`, matrix map `mapImagQuadComplex`, integer-ring
   generator `imagQuadDelta`, $\mathbb{Z}$-basis equivalence
   `ringOfIntegersCoordEquiv` ($\mathfrak{O}_K = \mathbb{Z} + \delta \mathbb{Z}$),
   squared modulus `imagQuadDeltaNormSq`, coset divisibility
   `isIntegral_div_natCast_mul_imagQuadDelta_iff`, and unit norm identity
   `mul_star_coe_unit_eq_one`.
2. Integral matrix subgroup `intMatAddSubgroup`, additive equivalence
   `intMatAddEquiv`, right translates `rightMulIntMatAddSubgroup`, and
   finite abelian quotient groups `thetaGroupG1` ($G_1$) and
   `thetaGroupG2` ($G_2$) with denominator clearing
   `exists_pos_nat_smul_mem_intMatAddSubgroup` and finiteness instances
   `instFiniteThetaGroupG1`, `instFiniteThetaGroupG2`.
3. Literal dual scaling `hatMat` ($\widehat{B}$) versus repaired dual scaling
   `tildeMat` ($\widetilde{B} = (\sqrt{-d})^{-1}\widehat{B}$), exact characterization
   `lemRingInt_hatMat_iff`, counterexamples `not_lemRingInt_literal_two`
   and `not_lemRingInt_literal_three`, the $d = 1$ literal case
   `lemRingInt_literal_one`, and the sharp repaired equivalence
   `lemRingInt_repaired`.

## Main declarations

* `ImagQuadField`, `existsUnique_imagQuadField_algEquiv`
* `imagQuadToComplex`, `mapImagQuadComplex`
* `imagQuadDelta`, `imagQuadDeltaNormSq`,
  `ringOfIntegersCoordEquiv`
* `isIntegral_div_natCast_mul_imagQuadDelta_iff`, `mul_star_coe_unit_eq_one`
* `intMatAddSubgroup`, `intMatAddEquiv`,
  `rightMulIntMatAddSubgroup`
* `thetaGroupG1`, `thetaGroupG2`, `instFiniteThetaGroupG1`,
  `instFiniteThetaGroupG2`
* `hatMat`, `tildeMat`, `lemRingInt_hatMat_iff`,
  `not_lemRingInt_literal_two`, `not_lemRingInt_literal_three`,
  `lemRingInt_literal_one`, `lemRingInt_repaired`

## Source correspondence

* Section 1.1 setup (lines 291–300): `ImagQuadField`, `imagQuadDelta`,
  `ringOfIntegersCoordEquiv`, `imagQuadDeltaNormSq`.
* Dual scaling and groups $G_1, G_2$ in `\label{ThmRiemannRel}` and Remark 1.1 (lines 359–395,
  509–513): `hatMat`, `tildeMat`, `thetaGroupG1`,
  `thetaGroupG2`, `instFiniteThetaGroupG1`,
  `instFiniteThetaGroupG2`.
* Lemma `\label{LemRingInt}` (lines 463–506): `lemRingInt_hatMat_iff`,
  `not_lemRingInt_literal_two`, `not_lemRingInt_literal_three`,
  `lemRingInt_literal_one`, `lemRingInt_repaired`.
* Unit norm for `\label{ThetaRed}` (lines 533–538): `mul_star_coe_unit_eq_one`.
* Coset divisibility for `\label{Prop01}`, and Section 2.2 (lines 897–1112):
  `isIntegral_div_natCast_mul_imagQuadDelta_iff`.

## Formalization Notes

* **Erratum 1 (`\label{LemRingInt}`, lines 359–366, 463–506)**: With $\widehat{B} = B$
  ($-d \not\equiv 1 \pmod{4}$) or $\widehat{B} = 2B$ ($-d \equiv 1 \pmod{4}$), integrality of
  $\mathrm{Re}\,\mathrm{Tr}({}^t\overline{M}\widehat{B})$ for all
  $B \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1}$ characterizes
  $\sqrt{-d}\,M \in \mathrm{Mat}(g, h; \mathfrak{O}_K){}^t\overline{T}$
  (`lemRingInt_hatMat_iff`). The literal statement holds for $d = 1$
  (`lemRingInt_literal_one`) and fails for $d > 1$: for $d = 2$ at $M = (\sqrt{-2}/2)$
  (`not_lemRingInt_literal_two`) and for $d = 3$ at $M = (\sqrt{-3}/3)$
  (`not_lemRingInt_literal_three`). Replacing $\widehat{B}$ by
  $\widetilde{B} = (\sqrt{-d})^{-1}\widehat{B}$ (`tildeMat`) repairs the equivalence
  for all positive squarefree $d$ (`lemRingInt_repaired`).
-/

public section

open Complex ComplexConjugate Matrix NumberField Polynomial
open scoped QuadraticAlgebra

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 1. Canonical Imaginary Quadratic Field and Complex Embedding -/

/-- Canonical rational quadratic algebra model $\mathbb{Q}(\sqrt{-d})$ of an imaginary quadratic
field for $d \in \mathbb{N}$, realized as `QuadraticAlgebra ℚ (-(d : ℚ)) 0`. -/
abbrev ImagQuadField (d : ℕ) : Type := QuadraticAlgebra ℚ (-(d : ℚ)) 0

/-- For positive $d$, `-(d : ℚ)` is not a rational square, giving `Field` and `NumberField`
instances on `ImagQuadField d`. -/
scoped instance instFactNotIsSquareNegNatCastRat (d : ℕ) [NeZero d] :
    Fact (¬ IsSquare (-(d : ℚ))) :=
  ⟨by
    have h : (((-(d : ℤ) : ℤ) : ℚ)) = -(d : ℚ) := by push_cast; rfl
    exact h ▸ (Fact.out : ¬ IsSquare (((-(d : ℤ) : ℤ) : ℚ)))⟩

private lemma neg_natCast_rat_nonpos (d : ℕ) : -(d : ℚ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg d)

private lemma neg_natCast_rat_neg (d : ℕ) [NeZero d] : -(d : ℚ) < 0 :=
  neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos d))

private lemma squarefree_neg_natCast {d : ℕ} (hsf : Squarefree d) : Squarefree (-(d : ℤ)) :=
  (Int.squarefree_natCast.mpr hsf).neg

private def imagQuadModelEquiv (d : ℕ) :
    QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0 ≃ₐ[ℚ] ImagQuadField d where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_neg,
      Int.cast_natCast]
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma isIntegral_imagQuadField_iff_eq_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 = 1) (z : ImagQuadField d) :
    IsIntegral ℤ z ↔ (∃ m : ℤ, z.re - z.im = m) ∧ (∃ n : ℤ, 2 * z.im = n) := by
  let φ := (imagQuadModelEquiv d).symm.toAlgHom.restrictScalars ℤ
  rw [← isIntegral_algHom_iff φ (imagQuadModelEquiv d).symm.injective,
    QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one (squarefree_neg_natCast hsf) hd4]; rfl

private lemma isIntegral_imagQuadField_iff_ne_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (z : ImagQuadField d) :
    IsIntegral ℤ z ↔ (∃ m : ℤ, z.re = m) ∧ (∃ n : ℤ, z.im = n) := by
  let φ := (imagQuadModelEquiv d).symm.toAlgHom.restrictScalars ℤ
  rw [← isIntegral_algHom_iff φ (imagQuadModelEquiv d).symm.injective,
    QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one (squarefree_neg_natCast hsf) hd4]; rfl

private lemma one_add_omega_div_two_eq_mk (d : ℕ) [NeZero d] :
    ((1 + QuadraticAlgebra.omega : ImagQuadField d) / 2) = ⟨2⁻¹, 2⁻¹⟩ := by
  rw [div_eq_iff (two_ne_zero : (2 : ImagQuadField d) ≠ 0)]; ext <;> simp

private lemma inv_natCast_imagQuadField (d n : ℕ) [NeZero d] :
    (n : ImagQuadField d)⁻¹ = ⟨(n : ℚ)⁻¹, 0⟩ := by
  change (n : ImagQuadField d)⁻¹ = algebraMap ℚ (ImagQuadField d) (n : ℚ)⁻¹
  rw [map_inv₀, map_natCast]

private lemma isIntegral_intCast_imagQuadField (d : ℕ) (k : ℤ) :
    IsIntegral ℤ (k : ImagQuadField d) := ⟨X - C k, monic_X_sub_C k, by simp⟩

private lemma omega_sq_eq_algebraMap_neg_natCast (d : ℕ) :
    (QuadraticAlgebra.omega : ImagQuadField d) ^ 2 = algebraMap ℤ (ImagQuadField d) (-(d : ℤ)) := by
  ext <;> simp [sq]

private lemma minpoly_integralSqrt_omega_imagQuad (d : ℕ) [NeZero d] :
    minpoly ℤ (integralSqrt (omega_sq_eq_algebraMap_neg_natCast d)) = X ^ 2 - C (-(d : ℤ)) :=
  minpoly_integralSqrt (omega_sq_eq_algebraMap_neg_natCast d)
    (Fact.out : ¬ IsSquare (((-(d : ℤ) : ℤ) : ℚ)))

/-- For positive $d$, `ImagQuadField d` is a totally complex number field. -/
instance instIsTotallyComplexImagQuadField (d : ℕ) [NeZero d] :
    IsTotallyComplex (ImagQuadField d) :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr (neg_natCast_rat_neg d)

/-- The $\mathbb{Q}$-dimension of `ImagQuadField d` is $2$. -/
theorem finrank_imagQuadField (d : ℕ) : Module.finrank ℚ (ImagQuadField d) = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

/-- Every totally complex number field of degree $2$ over $\mathbb{Q}$ is $\mathbb{Q}$-algebra
isomorphic to `ImagQuadField d` for a unique positive squarefree natural number $d$. -/
theorem existsUnique_imagQuadField_algEquiv {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    ∃! d : ℕ, 0 < d ∧ Squarefree d ∧ Nonempty (K ≃ₐ[ℚ] ImagQuadField d) := by
  obtain ⟨D, ⟨hDneg, hDsf, ⟨e⟩⟩, hDuniq⟩ := existsUnique_neg_squarefree_algEquiv hK
  refine ⟨D.natAbs, ?_, ?_⟩
  · have hD : -(D.natAbs : ℤ) = D := by omega
    have hD' : (D.natAbs : ℤ) = -D := by omega
    have hsf : Squarefree D.natAbs := Int.squarefree_natCast.mp (hD'.symm ▸ hDsf.neg)
    obtain ⟨e₀⟩ : Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ ((-(D.natAbs : ℤ) : ℤ) : ℚ) 0) :=
      hD.symm ▸ ⟨e⟩
    exact ⟨by omega, hsf, ⟨e₀.trans (imagQuadModelEquiv D.natAbs)⟩⟩
  · rintro d ⟨_, hdsf, ⟨e'⟩⟩
    have hEq := hDuniq (-(d : ℤ))
      ⟨by omega, squarefree_neg_natCast hdsf, ⟨e'.trans (imagQuadModelEquiv d).symm⟩⟩
    omega

/-- Distinguished $\mathbb{Q}$-algebra embedding of `ImagQuadField d` into $\mathbb{C}$ sending
$\omega = \sqrt{-d}$ to $\sqrt{d}\,i$ in the upper half-plane. -/
noncomputable def imagQuadToComplex (d : ℕ) : ImagQuadField d →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.complexEmbedding (neg_natCast_rat_nonpos d)

private lemma sqrt_neg_neg_natCast (d : ℕ) : Real.sqrt (-Rat.cast (-(d : ℚ))) = Real.sqrt d := by
  congr 1; push_cast; ring

/-- Explicit coordinate formula for `imagQuadToComplex d`. -/
theorem imagQuadToComplex_apply (d : ℕ) (z : ImagQuadField d) :
    imagQuadToComplex d z = (z.re : ℂ) + (z.im : ℂ) * ((Real.sqrt d : ℂ) * Complex.I) := by
  unfold imagQuadToComplex; rw [QuadraticAlgebra.complexEmbedding_apply, sqrt_neg_neg_natCast]

/-- For positive $d$, `imagQuadToComplex d` is injective. -/
theorem imagQuadToComplex_injective (d : ℕ) [NeZero d] :
    Function.Injective (imagQuadToComplex d) := (imagQuadToComplex d).toRingHom.injective

/-- `imagQuadToComplex d` maps $\omega$ to $\sqrt{d}\,i$. -/
@[simp, grind =] theorem imagQuadToComplex_omega (d : ℕ) :
    imagQuadToComplex d (QuadraticAlgebra.omega : ImagQuadField d) =
      (Real.sqrt d : ℂ) * Complex.I := by
  unfold imagQuadToComplex; rw [QuadraticAlgebra.complexEmbedding_omega, sqrt_neg_neg_natCast]

/-- Real part of `imagQuadToComplex d z`. -/
@[simp, grind =] theorem re_imagQuadToComplex (d : ℕ) (z : ImagQuadField d) :
    (imagQuadToComplex d z).re = z.re := by
  unfold imagQuadToComplex; exact QuadraticAlgebra.re_complexEmbedding _ z

/-- Imaginary part of `imagQuadToComplex d z`. -/
@[simp, grind =] theorem im_imagQuadToComplex (d : ℕ) (z : ImagQuadField d) :
    (imagQuadToComplex d z).im = z.im * Real.sqrt d := by
  unfold imagQuadToComplex; rw [QuadraticAlgebra.im_complexEmbedding, sqrt_neg_neg_natCast]

/-- `imagQuadToComplex d` commutes with `star`. -/
@[simp, grind =] theorem imagQuadToComplex_star (d : ℕ) (z : ImagQuadField d) :
    imagQuadToComplex d (star z) = star (imagQuadToComplex d z) := by
  unfold imagQuadToComplex; rw [QuadraticAlgebra.complexEmbedding_star, Complex.star_def]

/-- `imagQuadToComplex d` intertwines `star` with `conj`. -/
theorem imagQuadToComplex_star_eq_conj (d : ℕ) (z : ImagQuadField d) :
    imagQuadToComplex d (star z) = conj (imagQuadToComplex d z) := by
  unfold imagQuadToComplex; exact QuadraticAlgebra.complexEmbedding_star _ z

/-- Squared complex norm of `imagQuadToComplex d z` equals `QuadraticAlgebra.norm z`. -/
theorem norm_sq_imagQuadToComplex (d : ℕ) (z : ImagQuadField d) :
    ‖imagQuadToComplex d z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℚ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_imagQuadToComplex,
    im_imagQuadToComplex, QuadraticAlgebra.norm_def]
  have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  push_cast; linear_combination (z.im : ℝ) ^ 2 * hsq

/-- Entrywise complexification of a matrix over `ImagQuadField d` via `imagQuadToComplex d`. -/
noncomputable def mapImagQuadComplex (d : ℕ) {m n : Type*}
    (M : Matrix m n (ImagQuadField d)) : Matrix m n ℂ := M.map (imagQuadToComplex d)

/-- Definitional unfolding of `mapImagQuadComplex`. -/
theorem mapImagQuadComplex_def (d : ℕ) {m n : Type*} (M : Matrix m n (ImagQuadField d)) :
    mapImagQuadComplex d M = M.map (imagQuadToComplex d) := by unfold mapImagQuadComplex; rfl

/-- Entrywise formula for `mapImagQuadComplex`. -/
@[simp, grind =] theorem mapImagQuadComplex_apply (d : ℕ) {m n : Type*}
    (M : Matrix m n (ImagQuadField d)) (i : m) (j : n) :
    mapImagQuadComplex d M i j = imagQuadToComplex d (M i j) := by unfold mapImagQuadComplex; rfl

/-- Entrywise `imagQuadToComplex d` intertwines conjugate transposition. -/
theorem conjTranspose_map_imagQuadToComplex (d : ℕ) {m n : Type*}
    (M : Matrix m n (ImagQuadField d)) :
    (M.map (imagQuadToComplex d))ᴴ = (Mᴴ).map (imagQuadToComplex d) := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- `mapImagQuadComplex` commutes with conjugate transposition. -/
@[simp, grind =] theorem mapImagQuadComplex_conjTranspose (d : ℕ) {m n : Type*}
    (M : Matrix m n (ImagQuadField d)) :
    (mapImagQuadComplex d M)ᴴ = mapImagQuadComplex d (Mᴴ) := by
  rw [mapImagQuadComplex_def, mapImagQuadComplex_def, conjTranspose_map_imagQuadToComplex]

/-- Entrywise `imagQuadToComplex d` preserves matrix multiplication. -/
theorem map_imagQuadToComplex_mul (d : ℕ) {l m n : Type*} [Fintype m]
    (A : Matrix l m (ImagQuadField d)) (B : Matrix m n (ImagQuadField d)) :
    A.map (imagQuadToComplex d) * B.map (imagQuadToComplex d) =
      (A * B).map (imagQuadToComplex d) := by ext i k; simp [Matrix.mul_apply]

/-- `mapImagQuadComplex` preserves matrix multiplication. -/
@[simp, grind =] theorem mapImagQuadComplex_mul (d : ℕ) {l m n : Type*} [Fintype m]
    (A : Matrix l m (ImagQuadField d)) (B : Matrix m n (ImagQuadField d)) :
    mapImagQuadComplex d A * mapImagQuadComplex d B = mapImagQuadComplex d (A * B) := by
  rw [mapImagQuadComplex_def, mapImagQuadComplex_def, mapImagQuadComplex_def,
    map_imagQuadToComplex_mul]

/-- For positive $d$, `mapImagQuadComplex d` is injective. -/
theorem mapImagQuadComplex_injective (d : ℕ) [NeZero d] {m n : Type*} :
    Function.Injective (@mapImagQuadComplex d m n) := fun _ _ h ↦
  Matrix.ext fun i j ↦ imagQuadToComplex_injective d (by simpa using congrArg (fun X ↦ X i j) h)

/-- Matrix trace commutes with entrywise `imagQuadToComplex d`. -/
@[simp, grind =] theorem trace_map_imagQuadToComplex (d : ℕ) {n : Type*} [Fintype n]
    (X : Matrix n n (ImagQuadField d)) :
    Matrix.trace (X.map (imagQuadToComplex d)) = imagQuadToComplex d (Matrix.trace X) := by
  simp [Matrix.trace, Matrix.diag]

/-- Real part of the complex matrix trace $\mathrm{Tr}(M^H B)$ equals the rational real coordinate
of the algebraic matrix trace $\mathrm{Tr}(M^H B)$ in `ImagQuadField d`. -/
@[simp, grind =] theorem re_trace_conjTranspose_mul_map_imagQuadToComplex (d : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] (M B : Matrix m n (ImagQuadField d)) :
    (Matrix.trace ((M.map (imagQuadToComplex d))ᴴ * B.map (imagQuadToComplex d))).re =
      (((Matrix.trace (Mᴴ * B)).re : ℚ) : ℝ) := by
  rw [conjTranspose_map_imagQuadToComplex, map_imagQuadToComplex_mul, trace_map_imagQuadToComplex,
    re_imagQuadToComplex]

/-! ### 2. Ring of Integers Generator `δ`, `|δ|²`, Coordinate Equivalence, and Units -/

/-- Integer squared modulus $|\delta|^2 \in \mathbb{N}$ of the canonical generator $\delta$:
$(d + 1) / 4$ when $-d \equiv 1 \pmod{4}$ and $d$ otherwise. -/
def imagQuadDeltaNormSq (d : ℕ) : ℕ := if (-(d : ℤ)) % 4 = 1 then (d + 1) / 4 else d

/-- Definitional unfolding of `imagQuadDeltaNormSq`. -/
theorem imagQuadDeltaNormSq_def (d : ℕ) :
    imagQuadDeltaNormSq d = if (-(d : ℤ)) % 4 = 1 then (d + 1) / 4 else d := by
  unfold imagQuadDeltaNormSq; rfl

/-- Formula for `imagQuadDeltaNormSq d` when $-d \equiv 1 \pmod{4}$. -/
theorem imagQuadDeltaNormSq_of_mod_four_eq_one {d : ℕ} (hd4 : (-(d : ℤ)) % 4 = 1) :
    imagQuadDeltaNormSq d = (d + 1) / 4 := by simp [imagQuadDeltaNormSq_def, hd4]

/-- Formula for `imagQuadDeltaNormSq d` when $-d \not\equiv 1 \pmod{4}$. -/
theorem imagQuadDeltaNormSq_of_mod_four_ne_one {d : ℕ} (hd4 : (-(d : ℤ)) % 4 ≠ 1) :
    imagQuadDeltaNormSq d = d := by simp [imagQuadDeltaNormSq_def, hd4]

/-- For positive $d$, `imagQuadDeltaNormSq d` is strictly positive. -/
theorem imagQuadDeltaNormSq_pos (d : ℕ) [NeZero d] : 0 < imagQuadDeltaNormSq d := by
  have hd : 0 < d := NeZero.pos d
  rw [imagQuadDeltaNormSq_def]; split_ifs <;> omega

/-- `NeZero` instance for `imagQuadDeltaNormSq d` when `[NeZero d]`. -/
instance instNeZeroImagQuadDeltaNormSq (d : ℕ) [NeZero d] : NeZero (imagQuadDeltaNormSq d) :=
  ⟨(imagQuadDeltaNormSq_pos d).ne'⟩

/-- `imagQuadDeltaNormSq d = 1` if and only if $d = 1$ or $d = 3$. -/
theorem imagQuadDeltaNormSq_eq_one_iff {d : ℕ} : imagQuadDeltaNormSq d = 1 ↔ d = 1 ∨ d = 3 := by
  rw [imagQuadDeltaNormSq_def]; split_ifs <;> omega

/-- Canonical generator $\delta \in \mathfrak{O}_K$ for squarefree $d > 0$:
$\delta = (1 + \sqrt{-d}) / 2$ if $-d \equiv 1 \pmod{4}$ and $\delta = \sqrt{-d}$ otherwise. -/
noncomputable def imagQuadDelta (d : ℕ) [NeZero d] (hsf : Squarefree d) : 𝓞 (ImagQuadField d) :=
  have := squarefree_neg_natCast hsf
  if hd4 : (-(d : ℤ)) % 4 = 1 then halfGen (minpoly_integralSqrt_omega_imagQuad d) hd4
  else integralSqrt (omega_sq_eq_algebraMap_neg_natCast d)

/-- When $-d \not\equiv 1 \pmod{4}$, `imagQuadDelta d hsf` coerces to $\omega = \sqrt{-d}$. -/
theorem coe_imagQuadDelta_of_mod_four_ne_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) :
    (imagQuadDelta d hsf : ImagQuadField d) = QuadraticAlgebra.omega := by
  unfold imagQuadDelta
  simp only [hd4, ↓reduceDIte, RingOfIntegers.coe_eq_algebraMap, algebraMap_integralSqrt]

/-- When $-d \equiv 1 \pmod{4}$, `imagQuadDelta d hsf` coerces to $(1 + \omega) / 2$. -/
theorem coe_imagQuadDelta_of_mod_four_eq_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 = 1) :
    (imagQuadDelta d hsf : ImagQuadField d) = (1 + QuadraticAlgebra.omega) / 2 := by
  unfold imagQuadDelta
  simp only [hd4, ↓reduceDIte, coe_halfGen, RingOfIntegers.coe_eq_algebraMap,
    algebraMap_integralSqrt]

private lemma coe_imagQuadDelta_eq_mk {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 = 1) :
    (imagQuadDelta d hsf : ImagQuadField d) = ⟨2⁻¹, 2⁻¹⟩ := by
  rw [coe_imagQuadDelta_of_mod_four_eq_one hsf hd4]; exact one_add_omega_div_two_eq_mk d

/-- Under `imagQuadToComplex d`, `imagQuadDelta d hsf` has strictly positive imaginary part. -/
theorem im_imagQuadToComplex_imagQuadDelta_pos (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    0 < (imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d)).im := by
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · rw [coe_imagQuadDelta_eq_mk hsf hd4, im_imagQuadToComplex]; simpa using NeZero.pos d
  · rw [coe_imagQuadDelta_of_mod_four_ne_one hsf hd4, im_imagQuadToComplex]
    simpa using Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))

/-- `imagQuadDelta d hsf` is nonzero in `ImagQuadField d`. -/
theorem coe_imagQuadDelta_ne_zero (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    (imagQuadDelta d hsf : ImagQuadField d) ≠ 0 := fun h0 ↦ by
  have him := im_imagQuadToComplex_imagQuadDelta_pos d hsf
  rw [h0, map_zero, Complex.zero_im] at him; exact lt_irrefl 0 him

/-- `imagQuadDelta d hsf` is nonzero in $\mathfrak{O}_K$. -/
theorem imagQuadDelta_ne_zero (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    imagQuadDelta d hsf ≠ 0 := fun h0 ↦ coe_imagQuadDelta_ne_zero d hsf (by simp [h0])

/-- Quadratic conjugation `star` on `ImagQuadField d` preserves integrality over $\mathbb{Z}$. -/
@[simp, grind =] theorem isIntegral_star_iff {d : ℕ} {x : ImagQuadField d} :
    IsIntegral ℤ (star x) ↔ IsIntegral ℤ x := by
  let σ := (QuadraticAlgebra.starAlgEquiv :
    ImagQuadField d ≃ₐ[ℚ] ImagQuadField d).toAlgHom.restrictScalars ℤ
  refine ⟨fun h ↦ ?_, fun h ↦ h.map σ⟩
  have hσ : σ (star x) = x := star_star x
  exact hσ ▸ h.map σ

/-- The conjugate $\overline{\delta}$ of `imagQuadDelta d hsf` is integral over $\mathbb{Z}$. -/
theorem isIntegral_star_imagQuadDelta (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    IsIntegral ℤ (star (imagQuadDelta d hsf : ImagQuadField d)) :=
  isIntegral_star_iff.mpr (RingOfIntegers.isIntegral_coe _)

/-- When $-d \not\equiv 1 \pmod{4}$, $\overline{\delta} = -\delta$. -/
theorem star_coe_imagQuadDelta_of_mod_four_ne_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) :
    star (imagQuadDelta d hsf : ImagQuadField d) = -(imagQuadDelta d hsf : ImagQuadField d) := by
  rw [coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]; ext <;> simp

/-- When $-d \equiv 1 \pmod{4}$, $\overline{\delta} = 1 - \delta$. -/
theorem star_coe_imagQuadDelta_of_mod_four_eq_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 = 1) :
    star (imagQuadDelta d hsf : ImagQuadField d) = 1 - (imagQuadDelta d hsf : ImagQuadField d) := by
  rw [coe_imagQuadDelta_eq_mk hsf hd4]
  ext
  · simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one]; norm_num
  · simp

/-- In `ImagQuadField d`, $\delta \overline{\delta} = |\delta|^2$ equals `imagQuadDeltaNormSq d`. -/
theorem mul_star_coe_imagQuadDelta (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    (imagQuadDelta d hsf : ImagQuadField d) * star (imagQuadDelta d hsf : ImagQuadField d) =
      (imagQuadDeltaNormSq d : ImagQuadField d) := by
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · rw [coe_imagQuadDelta_eq_mk hsf hd4, imagQuadDeltaNormSq_of_mod_four_eq_one hd4]
    have hdQ : (4 : ℚ) * (((d + 1) / 4 : ℕ) : ℚ) = (d : ℚ) + 1 := by exact_mod_cast (by omega :
      4 * ((d + 1) / 4) = d + 1)
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.re_natCast]; linarith
    · simp
  · rw [coe_imagQuadDelta_of_mod_four_ne_one hsf hd4, imagQuadDeltaNormSq_of_mod_four_ne_one hd4]
    ext <;> simp

/-- Under `imagQuadToComplex d`, $\|\delta\|^2 = |\delta|^2$ equals `imagQuadDeltaNormSq d`. -/
theorem norm_sq_imagQuadToComplex_imagQuadDelta (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    ‖imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d)‖ ^ 2 =
      (imagQuadDeltaNormSq d : ℝ) := by
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← imagQuadToComplex_star_eq_conj,
    ← map_mul, mul_star_coe_imagQuadDelta, map_natCast, Complex.ofReal_natCast]

/-- When $-d \not\equiv 1 \pmod{4}$, $\delta^2 = -|\delta|^2$ in `ImagQuadField d`. -/
theorem sq_coe_imagQuadDelta_of_mod_four_ne_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) :
    (imagQuadDelta d hsf : ImagQuadField d) ^ 2 = -(imagQuadDeltaNormSq d : ImagQuadField d) := by
  have hmul := mul_star_coe_imagQuadDelta d hsf
  rw [star_coe_imagQuadDelta_of_mod_four_ne_one hsf hd4] at hmul; linear_combination -hmul

/-- When $-d \equiv 1 \pmod{4}$, $\delta^2 = \delta - |\delta|^2$ in `ImagQuadField d`. -/
theorem sq_coe_imagQuadDelta_of_mod_four_eq_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 = 1) :
    (imagQuadDelta d hsf : ImagQuadField d) ^ 2 =
      (imagQuadDelta d hsf : ImagQuadField d) - (imagQuadDeltaNormSq d : ImagQuadField d) := by
  have hmul := mul_star_coe_imagQuadDelta d hsf
  rw [star_coe_imagQuadDelta_of_mod_four_eq_one hsf hd4] at hmul; linear_combination -hmul

/-- Explicit $\mathbb{Z}$-linear isomorphism $\mathbb{Z} \times \mathbb{Z} \simeq_{\mathbb{Z}}
\mathfrak{O}_K$ realizing $\mathfrak{O}_K = \mathbb{Z} + \delta \mathbb{Z}$ via
$(a, b) \mapsto a \cdot 1 + b \cdot \delta$. -/
noncomputable def ringOfIntegersCoordEquiv (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    (ℤ × ℤ) ≃ₗ[ℤ] 𝓞 (ImagQuadField d) := by
  classical
  exact
    { toFun := fun p ↦ p.1 • 1 + p.2 • imagQuadDelta d hsf
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      invFun := fun z ↦
        if hd4 : (-(d : ℤ)) % 4 = 1 then
          have hz := (isIntegral_imagQuadField_iff_eq_one hsf hd4 (z : ImagQuadField d)).mp
            (RingOfIntegers.isIntegral_coe z)
          (hz.1.choose, hz.2.choose)
        else
          have hz := (isIntegral_imagQuadField_iff_ne_one hsf hd4 (z : ImagQuadField d)).mp
            (RingOfIntegers.isIntegral_coe z)
          (hz.1.choose, hz.2.choose)
      left_inv := fun ⟨a, b⟩ ↦ by
        set z : 𝓞 (ImagQuadField d) := a • 1 + b • imagQuadDelta d hsf
        by_cases hd4 : (-(d : ℤ)) % 4 = 1
        · simp only [hd4, ↓reduceDIte]
          set hz := (isIntegral_imagQuadField_iff_eq_one hsf hd4 (z : ImagQuadField d)).mp
            (RingOfIntegers.isIntegral_coe z)
          set m₀ : ℤ := hz.1.choose; set n₀ : ℤ := hz.2.choose
          have h1 : (z : ImagQuadField d).re - (z : ImagQuadField d).im = m₀ := hz.1.choose_spec
          have h2 : 2 * (z : ImagQuadField d).im = n₀ := hz.2.choose_spec
          have hzc : (z : ImagQuadField d) = ⟨a + b * 2⁻¹, b * 2⁻¹⟩ := by
            simp only [z]; push_cast [zsmul_eq_mul, coe_imagQuadDelta_eq_mk hsf hd4]; ext <;> simp
          rw [hzc] at h1 h2; dsimp only at h1 h2
          exact Prod.ext (by exact_mod_cast (by linarith : (m₀ : ℚ) = a))
            (by exact_mod_cast (by linarith : (n₀ : ℚ) = b))
        · simp only [hd4, ↓reduceDIte]
          set hz := (isIntegral_imagQuadField_iff_ne_one hsf hd4 (z : ImagQuadField d)).mp
            (RingOfIntegers.isIntegral_coe z)
          set m₀ : ℤ := hz.1.choose; set n₀ : ℤ := hz.2.choose
          have h1 : (z : ImagQuadField d).re = m₀ := hz.1.choose_spec
          have h2 : (z : ImagQuadField d).im = n₀ := hz.2.choose_spec
          have hzc : (z : ImagQuadField d) = ⟨a, b⟩ := by
            simp only [z]; push_cast [zsmul_eq_mul, coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]
            ext <;> simp
          rw [hzc] at h1 h2; dsimp only at h1 h2
          exact Prod.ext (by exact_mod_cast h1.symm) (by exact_mod_cast h2.symm)
      right_inv := fun z ↦ by
        apply RingOfIntegers.coe_injective
        by_cases hd4 : (-(d : ℤ)) % 4 = 1
        · simp only [hd4, ↓reduceDIte]
          set hz := (isIntegral_imagQuadField_iff_eq_one hsf hd4 (z : ImagQuadField d)).mp
            (RingOfIntegers.isIntegral_coe z)
          set m₀ : ℤ := hz.1.choose; set n₀ : ℤ := hz.2.choose
          have h1 : (z : ImagQuadField d).re - (z : ImagQuadField d).im = m₀ := hz.1.choose_spec
          have h2 : 2 * (z : ImagQuadField d).im = n₀ := hz.2.choose_spec
          have hlhs :
              (((m₀ • 1 + n₀ • imagQuadDelta d hsf : 𝓞 (ImagQuadField d)) : ImagQuadField d)) =
                ⟨m₀ + n₀ * 2⁻¹, n₀ * 2⁻¹⟩ := by
            push_cast [zsmul_eq_mul, coe_imagQuadDelta_eq_mk hsf hd4]; ext <;> simp
          rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, hlhs]
          ext <;> (dsimp only; linarith)
        · simp only [hd4, ↓reduceDIte]
          set hz := (isIntegral_imagQuadField_iff_ne_one hsf hd4 (z : ImagQuadField d)).mp
            (RingOfIntegers.isIntegral_coe z)
          push_cast [zsmul_eq_mul, coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]
          ext <;> simp [← hz.1.choose_spec, ← hz.2.choose_spec] }

/-- Evaluation formula for `ringOfIntegersCoordEquiv`. -/
@[simp, grind =] theorem ringOfIntegersCoordEquiv_apply (d : ℕ) [NeZero d] (hsf : Squarefree d)
    (p : ℤ × ℤ) :
    ringOfIntegersCoordEquiv d hsf p = p.1 • 1 + p.2 • imagQuadDelta d hsf := by
  unfold ringOfIntegersCoordEquiv; rfl

/-- Coercion to `ImagQuadField d` of `ringOfIntegersCoordEquiv d hsf (a, b)`. -/
theorem coe_ringOfIntegersCoordEquiv_apply (d : ℕ) [NeZero d] (hsf : Squarefree d) (a b : ℤ) :
    (ringOfIntegersCoordEquiv d hsf (a, b) : ImagQuadField d) =
      (a : ImagQuadField d) + (b : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) := by
  simp [zsmul_eq_mul]

/-- An element of `ImagQuadField d` (squarefree $d > 0$) is integral over $\mathbb{Z}$ iff it lies
in $\mathbb{Z} + \delta \mathbb{Z}$. -/
theorem isIntegral_iff_exists_int_add_mul_imagQuadDelta {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (x : ImagQuadField d) :
    IsIntegral ℤ x ↔ ∃ a b : ℤ,
      x = (a : ImagQuadField d) +
        (b : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, b, h⟩ ↦ ?_⟩
  · obtain ⟨⟨a, b⟩, hab⟩ := (ringOfIntegersCoordEquiv d hsf).surjective ⟨x, hx⟩
    have hcoe : (ringOfIntegersCoordEquiv d hsf (a, b) : ImagQuadField d) = x :=
      congrArg Subtype.val hab
    exact ⟨a, b, by rw [← hcoe, coe_ringOfIntegersCoordEquiv_apply]⟩
  · rw [h, ← coe_ringOfIntegersCoordEquiv_apply]; exact RingOfIntegers.isIntegral_coe _

private lemma rat_coord_imagQuadDelta_inj {d : ℕ} [NeZero d] (hsf : Squarefree d) {q₁ r₁ q₂ r₂ : ℚ}
    (h : (q₁ : ImagQuadField d) + (r₁ : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) =
      (q₂ : ImagQuadField d) + (r₂ : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hre := congrArg QuadraticAlgebra.re h; have him := congrArg QuadraticAlgebra.im h
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · rw [coe_imagQuadDelta_eq_mk hsf hd4] at hre him
    have him' : r₁ * 2⁻¹ = r₂ * 2⁻¹ := by simpa using him
    have hre' : q₁ + r₁ * 2⁻¹ = q₂ + r₂ * 2⁻¹ := by simpa using hre
    exact ⟨by linarith, by linarith⟩
  · rw [coe_imagQuadDelta_of_mod_four_ne_one hsf hd4] at hre him
    exact ⟨by simpa using hre, by simpa using him⟩

private lemma int_dvd_iff_rat_div_eq_intCast {m : ℕ} (hm : 0 < m) (z : ℤ) :
    (m : ℤ) ∣ z ↔ ∃ k : ℤ, (z : ℚ) / (m : ℚ) = (k : ℚ) := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; push_cast; field_simp⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  rw [div_eq_iff hmQ] at hk; exact_mod_cast (by linarith : (z : ℚ) = (m : ℚ) * (k : ℚ))

/-- **Coset divisibility criterion in $\mathfrak{O}_K$**: for squarefree $d > 0$, positive $m \in
\mathbb{N}$, and $u, v \in \mathbb{Z}$, $(u + v \delta) / (m \delta)$ is an algebraic integer if and
only if $m |\delta|^2 \mid u$ and $m \mid v$. -/
theorem isIntegral_div_natCast_mul_imagQuadDelta_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {m : ℕ} (hm : 0 < m) (u v : ℤ) :
    IsIntegral ℤ
        (((u : ImagQuadField d) +
            (v : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
          ((m : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d))) ↔
      ((m * imagQuadDeltaNormSq d : ℕ) : ℤ) ∣ u ∧ (m : ℤ) ∣ v := by
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  set N : ℕ := imagQuadDeltaNormSq d
  set t : ℤ := if (-(d : ℤ)) % 4 = 1 then 1 else 0
  have hN : 0 < N := imagQuadDeltaNormSq_pos d
  have hmN : 0 < m * N := Nat.mul_pos hm hN
  have hmK : (m : ImagQuadField d) ≠ 0 := by exact_mod_cast hm.ne'
  have hN_K : (N : ImagQuadField d) ≠ 0 := by exact_mod_cast hN.ne'
  have hδK : δ ≠ 0 := coe_imagQuadDelta_ne_zero d hsf
  have hstar : star δ = (t : ImagQuadField d) - δ := by
    by_cases hd4 : (-(d : ℤ)) % 4 = 1
    · simp [t, hd4, δ, star_coe_imagQuadDelta_of_mod_four_eq_one hsf hd4]
    · simp [t, hd4, δ, star_coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]
  have hmul_star : δ * ((t : ImagQuadField d) - δ) = (N : ImagQuadField d) := by
    rw [← hstar]; exact mul_star_coe_imagQuadDelta d hsf
  have hquot :
      ((u : ImagQuadField d) + (v : ImagQuadField d) * δ) / ((m : ImagQuadField d) * δ) =
        (((t : ℚ) * (u : ℚ) / ((m : ℚ) * (N : ℚ)) + (v : ℚ) / (m : ℚ) : ℚ) : ImagQuadField d) +
          ((-(u : ℚ) / ((m : ℚ) * (N : ℚ)) : ℚ) : ImagQuadField d) * δ := by
    push_cast; rw [div_eq_iff (mul_ne_zero hmK hδK)]; field_simp [hmK, hN_K]
    linear_combination -(u : ImagQuadField d) * hmul_star
  rw [hquot, isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf]
  constructor
  · rintro ⟨a, b, hab⟩
    have ⟨hc₁, hc₂⟩ := rat_coord_imagQuadDelta_inj hsf hab
    rw [neg_div] at hc₂
    have hu : ((m * N : ℕ) : ℤ) ∣ u :=
      (int_dvd_iff_rat_div_eq_intCast hmN u).mpr ⟨-b, by push_cast; linarith⟩
    refine ⟨hu, (int_dvd_iff_rat_div_eq_intCast hm v).mpr ⟨a + t * b, ?_⟩⟩
    have hb' : (u : ℚ) / ((m : ℚ) * (N : ℚ)) = -(b : ℚ) := by linarith
    have htu : (t : ℚ) * (u : ℚ) / ((m : ℚ) * (N : ℚ)) = -(t : ℚ) * (b : ℚ) := by
      rw [mul_div_assoc, hb']; ring
    push_cast; linarith
  · rintro ⟨hu, hv⟩
    obtain ⟨k₁, hk₁⟩ := (int_dvd_iff_rat_div_eq_intCast hmN u).mp hu
    obtain ⟨k₂, hk₂⟩ := (int_dvd_iff_rat_div_eq_intCast hm v).mp hv
    push_cast at hk₁
    refine ⟨t * k₁ + k₂, -k₁, ?_⟩
    have htu : (t : ℚ) * (u : ℚ) / ((m : ℚ) * (N : ℚ)) = (t : ℚ) * (k₁ : ℚ) := by
      rw [mul_div_assoc, hk₁]
    congr 1
    · exact_mod_cast (by push_cast; linarith :
        (t : ℚ) * (u : ℚ) / ((m : ℚ) * (N : ℚ)) + (v : ℚ) / (m : ℚ) = ((t * k₁ + k₂ : ℤ) : ℚ))
    · congr 1
      exact_mod_cast (by rw [neg_div]; push_cast; linarith :
        -(u : ℚ) / ((m : ℚ) * (N : ℚ)) = ((-k₁ : ℤ) : ℚ))

private lemma exists_nonneg_int_norm_of_isIntegral {d : ℕ} [NeZero d] {x : ImagQuadField d}
    (hx : IsIntegral ℤ x) : ∃ n : ℤ, 0 ≤ n ∧ QuadraticAlgebra.norm x = (n : ℚ) := by
  have hprod : IsIntegral ℤ (x * star x) := hx.mul (isIntegral_star_iff.mpr hx)
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hprod
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (ImagQuadField d))
      (FaithfulSMul.algebraMap_injective ℚ (ImagQuadField d))).mp hprod)
  have hnn : ((0 : ℤ) : ℚ) ≤ (n : ℚ) := by
    rw [Int.cast_zero, show (n : ℚ) = algebraMap ℤ ℚ n from rfl, hn, QuadraticAlgebra.norm_def]
    nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im, (Nat.cast_nonneg d : (0 : ℚ) ≤ d)]
  exact ⟨n, by exact_mod_cast hnn, hn.symm⟩

/-- Every unit $u \in \mathfrak{O}_K^\times$ of `ImagQuadField d` satisfies $u \overline{u} = 1$. -/
theorem mul_star_coe_unit_eq_one {d : ℕ} [NeZero d] (u : (𝓞 (ImagQuadField d))ˣ) :
    ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) *
      star ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) = 1 := by
  obtain ⟨n, hn0, hn⟩ := exists_nonneg_int_norm_of_isIntegral
    (RingOfIntegers.isIntegral_coe (u : 𝓞 (ImagQuadField d)))
  obtain ⟨m, _, hm⟩ := exists_nonneg_int_norm_of_isIntegral
    (RingOfIntegers.isIntegral_coe (↑u⁻¹ : 𝓞 (ImagQuadField d)))
  have hmul1 : ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) *
      ((↑u⁻¹ : 𝓞 (ImagQuadField d)) : ImagQuadField d) = 1 := by norm_cast; exact Units.mul_inv u
  have hnorm1 : QuadraticAlgebra.norm ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) *
      QuadraticAlgebra.norm ((↑u⁻¹ : 𝓞 (ImagQuadField d)) : ImagQuadField d) = 1 := by
    rw [← map_mul, hmul1, map_one]
  rw [hn, hm] at hnorm1
  have hnm : n * m = 1 := by exact_mod_cast hnorm1
  have hn1 : n = 1 := by rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm with rfl | rfl <;> omega
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hn, hn1, Int.cast_one, map_one]

/-- Every unit $u \in \mathfrak{O}_K^\times$ embeds into the unit circle in $\mathbb{C}$. -/
theorem norm_imagQuadToComplex_unit_eq_one {d : ℕ} [NeZero d] (u : (𝓞 (ImagQuadField d))ˣ) :
    ‖imagQuadToComplex d ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d)‖ = 1 := by
  have hsq : ‖imagQuadToComplex d ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d)‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← imagQuadToComplex_star_eq_conj,
      ← map_mul, mul_star_coe_unit_eq_one, map_one, Complex.ofReal_one]
  nlinarith [norm_nonneg (imagQuadToComplex d ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d))]

/-! ### 3. Integral Matrix Subgroups and Finite Quotient Groups `G₁`, `G₂` -/

/-- Additive subgroup $\mathrm{Mat}(g, h; \mathfrak{O}_K) \subseteq \mathrm{Mat}(g, h; K)$ of
matrices over `ImagQuadField d` with entries integral over $\mathbb{Z}$. -/
def intMatAddSubgroup (d g h : ℕ) [NeZero d] :
    AddSubgroup (Matrix (Fin g) (Fin h) (ImagQuadField d)) where
  carrier := {M | ∀ i j, IsIntegral ℤ (M i j)}
  zero_mem' _ _ := isIntegral_zero
  add_mem' hM hN i j := (hM i j).add (hN i j)
  neg_mem' hM i j := (hM i j).neg

/-- Entrywise characterization of `intMatAddSubgroup`. -/
@[simp, grind =] theorem mem_intMatAddSubgroup_iff {d g h : ℕ} [NeZero d]
    {M : Matrix (Fin g) (Fin h) (ImagQuadField d)} :
    M ∈ intMatAddSubgroup d g h ↔ ∀ i j, IsIntegral ℤ (M i j) := by unfold intMatAddSubgroup; rfl

/-- Membership in `intMatAddSubgroup` via the range of `algebraMap (𝓞 _) _`. -/
theorem mem_intMatAddSubgroup_iff_mem_range {d g h : ℕ} [NeZero d]
    {M : Matrix (Fin g) (Fin h) (ImagQuadField d)} :
    M ∈ intMatAddSubgroup d g h ↔
      ∀ i j, M i j ∈ (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)).range := by
  simp only [mem_intMatAddSubgroup_iff, RingHom.mem_range]
  refine ⟨fun hM i j ↦ ⟨⟨M i j, hM i j⟩, rfl⟩, fun hM i j ↦ ?_⟩
  obtain ⟨z, hz⟩ := hM i j; exact hz ▸ RingOfIntegers.isIntegral_coe z

/-- The identity matrix belongs to `intMatAddSubgroup d h h`. -/
theorem one_mem_intMatAddSubgroup (d h : ℕ) [NeZero d] :
    (1 : Matrix (Fin h) (Fin h) (ImagQuadField d)) ∈ intMatAddSubgroup d h h := by
  rw [mem_intMatAddSubgroup_iff]; intro i j
  by_cases hij : i = j
  · subst hij; simpa using (isIntegral_one : IsIntegral ℤ (1 : ImagQuadField d))
  · simp [Matrix.one_apply_ne hij, isIntegral_zero]

/-- Matrix multiplication preserves integral matrices across compatible dimensions. -/
theorem mul_mem_intMatAddSubgroup {d g h k : ℕ} [NeZero d]
    {M : Matrix (Fin g) (Fin h) (ImagQuadField d)} {N : Matrix (Fin h) (Fin k) (ImagQuadField d)}
    (hM : M ∈ intMatAddSubgroup d g h) (hN : N ∈ intMatAddSubgroup d h k) :
    M * N ∈ intMatAddSubgroup d g k := by
  rw [mem_intMatAddSubgroup_iff] at hM hN ⊢; intro i l; rw [Matrix.mul_apply]
  exact IsIntegral.sum _ fun j _ ↦ (hM i j).mul (hN j l)

/-- Conjugate transposition preserves integral matrices. -/
@[grind =] theorem conjTranspose_mem_intMatAddSubgroup_iff {d g h : ℕ} [NeZero d]
    {M : Matrix (Fin g) (Fin h) (ImagQuadField d)} :
    Mᴴ ∈ intMatAddSubgroup d h g ↔ M ∈ intMatAddSubgroup d g h := by
  simp only [mem_intMatAddSubgroup_iff, Matrix.conjTranspose_apply, isIntegral_star_iff]
  exact ⟨fun hM i j ↦ hM j i, fun hM i j ↦ hM j i⟩

/-- Canonical additive equivalence between `Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))` and
`intMatAddSubgroup d g h`. -/
noncomputable def intMatAddEquiv (d g h : ℕ) [NeZero d] :
    Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) ≃+ ↥(intMatAddSubgroup d g h) where
  toFun N := ⟨N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)),
    mem_intMatAddSubgroup_iff.mpr fun i j ↦ RingOfIntegers.isIntegral_coe (N i j)⟩
  invFun M := Matrix.of fun i j ↦ ⟨M.1 i j, mem_intMatAddSubgroup_iff.mp M.2 i j⟩
  left_inv _ := Matrix.ext fun _ _ ↦ rfl
  right_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ ↦ by simp)

/-- Underlying matrix of `intMatAddEquiv d g h N`. -/
@[simp, grind =] theorem coe_intMatAddEquiv_apply (d g h : ℕ) [NeZero d]
    (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    (intMatAddEquiv d g h N : Matrix (Fin g) (Fin h) (ImagQuadField d)) =
      N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) := by unfold intMatAddEquiv; rfl

/-- Entry coercion of `(intMatAddEquiv d g h).symm M`. -/
@[simp, grind =] theorem coe_intMatAddEquiv_symm_apply_entry (d g h : ℕ) [NeZero d]
    (M : ↥(intMatAddSubgroup d g h)) (i : Fin g) (j : Fin h) :
    (((intMatAddEquiv d g h).symm M i j : 𝓞 (ImagQuadField d)) : ImagQuadField d) = M.1 i j := by
  unfold intMatAddEquiv; rfl

/-- Right-translated integral matrix lattice $\mathrm{Mat}(g, h; \mathfrak{O}_K) S$. -/
def rightMulIntMatAddSubgroup (d g h : ℕ) [NeZero d]
    (S : Matrix (Fin h) (Fin h) (ImagQuadField d)) :
    AddSubgroup (Matrix (Fin g) (Fin h) (ImagQuadField d)) :=
  (intMatAddSubgroup d g h).map (AddMonoidHom.mk' (· * S) fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ S)

/-- Definitional unfolding of `rightMulIntMatAddSubgroup`. -/
theorem rightMulIntMatAddSubgroup_def (d g h : ℕ) [NeZero d]
    (S : Matrix (Fin h) (Fin h) (ImagQuadField d)) :
    rightMulIntMatAddSubgroup d g h S =
      (intMatAddSubgroup d g h).map
        (AddMonoidHom.mk' (· * S) fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ S) := by
  unfold rightMulIntMatAddSubgroup; rfl

/-- Membership characterization in `rightMulIntMatAddSubgroup`. -/
@[simp, grind =] theorem mem_rightMulIntMatAddSubgroup_iff {d g h : ℕ} [NeZero d]
    {S : Matrix (Fin h) (Fin h) (ImagQuadField d)} {M : Matrix (Fin g) (Fin h) (ImagQuadField d)} :
    M ∈ rightMulIntMatAddSubgroup d g h S ↔ ∃ N ∈ intMatAddSubgroup d g h, N * S = M := by
  rw [rightMulIntMatAddSubgroup_def, AddSubgroup.mem_map]; rfl

/-- Right multiplication by `1` recovers `intMatAddSubgroup`. -/
@[simp] theorem rightMulIntMatAddSubgroup_one (d g h : ℕ) [NeZero d] :
    rightMulIntMatAddSubgroup d g h (1 : Matrix (Fin h) (Fin h) (ImagQuadField d)) =
      intMatAddSubgroup d g h := by ext M; simp

/-- For $T \in \mathrm{GL}_h(K)$, $M \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1}$ iff
$M T \in \mathrm{Mat}(g, h; \mathfrak{O}_K)$. -/
theorem mem_rightMulIntMatAddSubgroup_inv_iff {d g h : ℕ} [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (M : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    M ∈ rightMulIntMatAddSubgroup d g h T⁻¹.val ↔ M * T.val ∈ intMatAddSubgroup d g h := by
  rw [mem_rightMulIntMatAddSubgroup_iff]
  refine ⟨fun ⟨N, hN, hNS⟩ ↦ ?_, fun hMT ↦ ⟨M * T.val, hMT, ?_⟩⟩
  · rw [← hNS, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]; exact hN
  · rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- For $T \in \mathrm{GL}_h(K)$, $M \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^H$ iff
$M (T^{-1})^H \in \mathrm{Mat}(g, h; \mathfrak{O}_K)$. -/
theorem mem_rightMulIntMatAddSubgroup_conjTranspose_iff {d g h : ℕ} [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (M : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    M ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ ↔ M * (T⁻¹.val)ᴴ ∈ intMatAddSubgroup d g h := by
  rw [mem_rightMulIntMatAddSubgroup_iff]
  have hmul1 : (T.val)ᴴ * (T⁻¹.val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  have hmul2 : (T⁻¹.val)ᴴ * (T.val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  refine ⟨fun ⟨N, hN, hNT⟩ ↦ ?_, fun hMT ↦ ⟨M * (T⁻¹.val)ᴴ, hMT, ?_⟩⟩
  · rwa [← hNT, Matrix.mul_assoc, hmul1, Matrix.mul_one]
  · rw [Matrix.mul_assoc, hmul2, Matrix.mul_one]

/-- Finite abelian quotient group $G_1 = \mathrm{Mat}(g, h; \mathfrak{O}_K) T^H /
(\mathrm{Mat}(g, h; \mathfrak{O}_K) T^H \cap \mathrm{Mat}(g, h; \mathfrak{O}_K))$. -/
@[expose] def thetaGroupG1 (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) : Type :=
  ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) ⧸
    (intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h (T.val)ᴴ)

/-- Finite abelian quotient group $G_2 = \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1} /
(\mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1} \cap \mathrm{Mat}(g, h; \mathfrak{O}_K))$. -/
@[expose] def thetaGroupG2 (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) : Type :=
  ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val) ⧸
    (intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h T⁻¹.val)

/-- Definitional unfolding of `thetaGroupG1`. -/
theorem thetaGroupG1_def (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    thetaGroupG1 d g h T = (↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) ⧸
      (intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h (T.val)ᴴ)) := rfl

/-- Definitional unfolding of `thetaGroupG2`. -/
theorem thetaGroupG2_def (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    thetaGroupG2 d g h T = (↥(rightMulIntMatAddSubgroup d g h T⁻¹.val) ⧸
      (intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h T⁻¹.val)) := rfl

/-- Additive commutative group structure on `thetaGroupG1 d g h T`. -/
instance instAddCommGroupThetaGroupG1 (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    AddCommGroup (thetaGroupG1 d g h T) := QuotientAddGroup.Quotient.addCommGroup _

/-- Additive commutative group structure on `thetaGroupG2 d g h T`. -/
instance instAddCommGroupThetaGroupG2 (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    AddCommGroup (thetaGroupG2 d g h T) := QuotientAddGroup.Quotient.addCommGroup _

/-- Canonical quotient homomorphism onto `thetaGroupG1 d g h T`. -/
@[expose] def thetaGroupG1Mk (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) →+ thetaGroupG1 d g h T := QuotientAddGroup.mk' _

/-- Canonical quotient homomorphism onto `thetaGroupG2 d g h T`. -/
@[expose] def thetaGroupG2Mk (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val) →+ thetaGroupG2 d g h T := QuotientAddGroup.mk' _

/-- `thetaGroupG1Mk` is surjective. -/
theorem thetaGroupG1Mk_surjective (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    Function.Surjective (thetaGroupG1Mk d g h T) := QuotientAddGroup.mk'_surjective _

/-- `thetaGroupG2Mk` is surjective. -/
theorem thetaGroupG2Mk_surjective (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    Function.Surjective (thetaGroupG2Mk d g h T) := QuotientAddGroup.mk'_surjective _

/-- Kernel characterization of `thetaGroupG1Mk`. -/
@[simp, grind =] theorem thetaGroupG1Mk_eq_zero_iff {d g h : ℕ} [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (x : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ)) :
    thetaGroupG1Mk d g h T x = 0 ↔ x.1 ∈ intMatAddSubgroup d g h := QuotientAddGroup.eq_zero_iff x

/-- Kernel characterization of `thetaGroupG2Mk`. -/
@[simp, grind =] theorem thetaGroupG2Mk_eq_zero_iff {d g h : ℕ} [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) (x : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val)) :
    thetaGroupG2Mk d g h T x = 0 ↔ x.1 ∈ intMatAddSubgroup d g h := QuotientAddGroup.eq_zero_iff x

/-- Equality criterion in `thetaGroupG1` via integral difference. -/
theorem thetaGroupG1Mk_eq_iff {d g h : ℕ} [NeZero d] (T : GL (Fin h) (ImagQuadField d))
    (x y : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ)) :
    thetaGroupG1Mk d g h T x = thetaGroupG1Mk d g h T y ↔ x.1 - y.1 ∈ intMatAddSubgroup d g h := by
  rw [← sub_eq_zero, ← map_sub, thetaGroupG1Mk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Equality criterion in `thetaGroupG2` via integral difference. -/
theorem thetaGroupG2Mk_eq_iff {d g h : ℕ} [NeZero d] (T : GL (Fin h) (ImagQuadField d))
    (x y : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val)) :
    thetaGroupG2Mk d g h T x = thetaGroupG2Mk d g h T y ↔ x.1 - y.1 ∈ intMatAddSubgroup d g h := by
  rw [← sub_eq_zero, ← map_sub, thetaGroupG2Mk_eq_zero_iff, AddSubgroup.coe_sub]

private lemma isIntegral_omega_imagQuadField (d : ℕ) [NeZero d] :
    IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField d) := by
  have h := RingOfIntegers.isIntegral_coe (integralSqrt (omega_sq_eq_algebraMap_neg_natCast d))
  rwa [algebraMap_integralSqrt] at h

/-- Every matrix $S \in \mathrm{Mat}(h, h; K)$ admits a positive integer multiple $m S$ with
entries in $\mathfrak{O}_K$. -/
theorem exists_pos_nat_smul_mem_intMatAddSubgroup (d h : ℕ) [NeZero d]
    (S : Matrix (Fin h) (Fin h) (ImagQuadField d)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℤ) • S ∈ intMatAddSubgroup d h h := by
  let rowProd (i : Fin h) : ℕ := ∏ j : Fin h, (S i j).re.den * (S i j).im.den
  let m : ℕ := ∏ i : Fin h, rowProd i
  have hmpos : 0 < m := Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j _ ↦ Nat.mul_pos (S i j).re.pos (S i j).im.pos
  refine ⟨m, hmpos, mem_intMatAddSubgroup_iff.mpr fun i j ↦ ?_⟩
  obtain ⟨k, hk⟩ : (S i j).re.den * (S i j).im.den ∣ m :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j' ↦ (S i j').re.den * (S i j').im.den)
      (Finset.mem_univ j)) (Finset.dvd_prod_of_mem rowProd (Finset.mem_univ i))
  have hre : ((m : ℤ) : ℚ) * (S i j).re =
      (((S i j).re.num * ((S i j).im.den * k) : ℤ) : ℚ) := by
    have hden : ((S i j).re.den : ℚ) ≠ 0 := by exact_mod_cast (S i j).re.den_ne_zero
    have hnd := (div_eq_iff hden).mp (Rat.num_div_den (S i j).re)
    push_cast [hk]; linear_combination -(((S i j).im.den : ℚ) * (k : ℚ)) * hnd
  have him : ((m : ℤ) : ℚ) * (S i j).im =
      (((S i j).im.num * ((S i j).re.den * k) : ℤ) : ℚ) := by
    have hden : ((S i j).im.den : ℚ) ≠ 0 := by exact_mod_cast (S i j).im.den_ne_zero
    have hnd := (div_eq_iff hden).mp (Rat.num_div_den (S i j).im)
    push_cast [hk]; linear_combination -(((S i j).re.den : ℚ) * (k : ℚ)) * hnd
  have hentry : (((m : ℤ) • S) i j : ImagQuadField d) =
      (((S i j).re.num * ((S i j).im.den * k) : ℤ) : ImagQuadField d) +
        (((S i j).im.num * ((S i j).re.den * k) : ℤ) : ImagQuadField d) * ω := by
    ext
    · simpa [zsmul_eq_mul] using hre
    · simpa [zsmul_eq_mul] using him
  rw [hentry]
  exact (isIntegral_intCast_imagQuadField d _).add
    ((isIntegral_intCast_imagQuadField d _).mul (isIntegral_omega_imagQuadField d))

private lemma finite_quotient_rightMulIntMatAddSubgroup (d g h : ℕ) [NeZero d]
    (S : Matrix (Fin h) (Fin h) (ImagQuadField d)) :
    Finite (↥(rightMulIntMatAddSubgroup d g h S) ⧸
      (intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h S)) := by
  classical
  obtain ⟨m, hmpos, hmS⟩ := exists_pos_nat_smul_mem_intMatAddSubgroup d h S
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
  let b := Module.Free.chooseBasis ℤ (𝓞 (ImagQuadField d))
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 (ImagQuadField d))
  let H := rightMulIntMatAddSubgroup d g h S
  let L := (intMatAddSubgroup d g h).addSubgroupOf H
  let ψ : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) →+ ↥H :=
    { toFun := fun N ↦ ⟨(intMatAddEquiv d g h N).1 * S,
        mem_rightMulIntMatAddSubgroup_iff.mpr ⟨(intMatAddEquiv d g h N).1,
          (intMatAddEquiv d g h N).2, rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.add_mul]) }
  let φ : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) →+ (↥H ⧸ L) :=
    (QuotientAddGroup.mk' L).comp ψ
  have hφ_smul : ∀ Q : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)), φ ((m : ℤ) • Q) = 0 := by
    intro Q; dsimp only [φ, AddMonoidHom.comp_apply]
    rw [map_zsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    change (m : ℤ) • ((intMatAddEquiv d g h Q).1 * S) ∈ intMatAddSubgroup d g h
    rw [← Matrix.mul_smul]; exact mul_mem_intMatAddSubgroup (intMatAddEquiv d g h Q).2 hmS
  refine Finite.of_surjective
    (fun f : Fin g → Fin h → ι → Fin m ↦ φ (Matrix.of fun i j ↦ ∑ a : ι, ((f i j a : ℕ) : ℤ) • b a))
    fun x ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective L x
  obtain ⟨N₀, hN₀, hN₀S⟩ := mem_rightMulIntMatAddSubgroup_iff.mp y.2
  let N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) := (intMatAddEquiv d g h).symm ⟨N₀, hN₀⟩
  let f : Fin g → Fin h → ι → Fin m := fun i j a ↦
    ⟨(b.repr (N i j) a % (m : ℤ)).toNat, by
      have := Int.emod_nonneg (b.repr (N i j) a) hmZ.ne'
      have := Int.emod_lt_of_pos (b.repr (N i j) a) hmZ; omega⟩
  let Q : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) :=
    Matrix.of fun i j ↦ ∑ a : ι, (b.repr (N i j) a / (m : ℤ)) • b a
  let R : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) :=
    Matrix.of fun i j ↦ ∑ a : ι, ((f i j a : ℕ) : ℤ) • b a
  have hdecomp : N = (m : ℤ) • Q + R := Matrix.ext fun i j ↦ by
    simp only [Q, R, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    conv_lhs => rw [← b.sum_repr (N i j)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, ← add_smul]; congr 1
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')]
    exact (Int.mul_ediv_add_emod (b.repr (N i j) a) (m : ℤ)).symm
  have hψN : ψ N = y := Subtype.ext (by
    change (intMatAddEquiv d g h N).1 * S = y.1; rw [← hN₀S]; rfl)
  refine ⟨f, ?_⟩
  change φ R = QuotientAddGroup.mk' L y
  rw [← hψN, ← AddMonoidHom.comp_apply, show (QuotientAddGroup.mk' L).comp ψ = φ from rfl,
    hdecomp, map_add, hφ_smul, zero_add]

/-- The group $G_1$ (`thetaGroupG1 d g h T`) is finite. -/
instance instFiniteThetaGroupG1 (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    Finite (thetaGroupG1 d g h T) :=
  finite_quotient_rightMulIntMatAddSubgroup d g h (T.val)ᴴ

/-- The group $G_2$ (`thetaGroupG2 d g h T`) is finite. -/
instance instFiniteThetaGroupG2 (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    Finite (thetaGroupG2 d g h T) :=
  finite_quotient_rightMulIntMatAddSubgroup d g h T⁻¹.val

/-- The cardinality of `thetaGroupG1 d g h T` is strictly positive. -/
theorem card_thetaGroupG1_pos (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    0 < Nat.card (thetaGroupG1 d g h T) := Nat.card_pos

/-- The cardinality of `thetaGroupG2 d g h T` is strictly positive. -/
theorem card_thetaGroupG2_pos (d g h : ℕ) [NeZero d] (T : GL (Fin h) (ImagQuadField d)) :
    0 < Nat.card (thetaGroupG2 d g h T) := Nat.card_pos

/-- When $T^{-1} \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$, `thetaGroupG2 d g h T` is a
subsingleton. -/
theorem subsingleton_thetaGroupG2_of_inv_mem {d g h : ℕ} [NeZero d]
    {T : GL (Fin h) (ImagQuadField d)} (hT : T⁻¹.val ∈ intMatAddSubgroup d h h) :
    Subsingleton (thetaGroupG2 d g h T) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x', rfl⟩ := thetaGroupG2Mk_surjective d g h T x
  obtain ⟨y', rfl⟩ := thetaGroupG2Mk_surjective d g h T y
  obtain ⟨N₁, hN₁, h₁⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x'.2
  obtain ⟨N₂, hN₂, h₂⟩ := mem_rightMulIntMatAddSubgroup_iff.mp y'.2
  rw [thetaGroupG2Mk_eq_iff, ← h₁, ← h₂]
  exact sub_mem (mul_mem_intMatAddSubgroup hN₁ hT) (mul_mem_intMatAddSubgroup hN₂ hT)

/-- When $T^{-1} \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$, `Nat.card (thetaGroupG2 d g h T) = 1`. -/
theorem card_thetaGroupG2_eq_one_of_inv_mem {d g h : ℕ} [NeZero d]
    {T : GL (Fin h) (ImagQuadField d)} (hT : T⁻¹.val ∈ intMatAddSubgroup d h h) :
    Nat.card (thetaGroupG2 d g h T) = 1 := by
  have := subsingleton_thetaGroupG2_of_inv_mem (g := g) hT; exact Nat.card_unique

/-- When $T \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$, `thetaGroupG1 d g h T` is a subsingleton. -/
theorem subsingleton_thetaGroupG1_of_mem {d g h : ℕ} [NeZero d]
    {T : GL (Fin h) (ImagQuadField d)} (hT : T.val ∈ intMatAddSubgroup d h h) :
    Subsingleton (thetaGroupG1 d g h T) := by
  have hTH : (T.val)ᴴ ∈ intMatAddSubgroup d h h := conjTranspose_mem_intMatAddSubgroup_iff.mpr hT
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x', rfl⟩ := thetaGroupG1Mk_surjective d g h T x
  obtain ⟨y', rfl⟩ := thetaGroupG1Mk_surjective d g h T y
  obtain ⟨N₁, hN₁, h₁⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x'.2
  obtain ⟨N₂, hN₂, h₂⟩ := mem_rightMulIntMatAddSubgroup_iff.mp y'.2
  rw [thetaGroupG1Mk_eq_iff, ← h₁, ← h₂]
  exact sub_mem (mul_mem_intMatAddSubgroup hN₁ hTH) (mul_mem_intMatAddSubgroup hN₂ hTH)

/-- When $T \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$, `Nat.card (thetaGroupG1 d g h T) = 1`. -/
theorem card_thetaGroupG1_eq_one_of_mem {d g h : ℕ} [NeZero d]
    {T : GL (Fin h) (ImagQuadField d)} (hT : T.val ∈ intMatAddSubgroup d h h) :
    Nat.card (thetaGroupG1 d g h T) = 1 := by
  have := subsingleton_thetaGroupG1_of_mem (g := g) hT; exact Nat.card_unique

/-! ### 4. Dual Scaling `hatMat` vs `tildeMat` and Trace-Duality Analysis -/

/-- Literal dual matrix scaling $\widehat{B}$: $2 B$ when $-d \equiv 1 \pmod{4}$ and $B$
otherwise. -/
def hatMat (d : ℕ) {g h : ℕ} (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    Matrix (Fin g) (Fin h) (ImagQuadField d) :=
  if (-(d : ℤ)) % 4 = 1 then (2 : ImagQuadField d) • B else B

/-- Definitional unfolding of `hatMat`. -/
theorem hatMat_def (d : ℕ) {g h : ℕ} (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    hatMat d B = if (-(d : ℤ)) % 4 = 1 then (2 : ImagQuadField d) • B else B := by
  unfold hatMat; rfl

/-- Formula for `hatMat` when $-d \equiv 1 \pmod{4}$. -/
theorem hatMat_of_mod_four_eq_one {d g h : ℕ} (hd4 : (-(d : ℤ)) % 4 = 1)
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) : hatMat d B = (2 : ImagQuadField d) • B := by
  simp [hatMat_def, hd4]

/-- Formula for `hatMat` when $-d \not\equiv 1 \pmod{4}$. -/
theorem hatMat_of_mod_four_ne_one {d g h : ℕ} (hd4 : (-(d : ℤ)) % 4 ≠ 1)
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) : hatMat d B = B := by simp [hatMat_def, hd4]

/-- `hatMat` maps zero to zero. -/
@[simp, grind =] theorem hatMat_zero (d : ℕ) {g h : ℕ} :
    hatMat d (0 : Matrix (Fin g) (Fin h) (ImagQuadField d)) = 0 := by
  rw [hatMat_def]; split_ifs <;> simp

/-- `hatMat` is additive. -/
@[simp, grind =] theorem hatMat_add (d : ℕ) {g h : ℕ}
    (A B : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    hatMat d (A + B) = hatMat d A + hatMat d B := by
  rw [hatMat_def, hatMat_def, hatMat_def]; split_ifs <;> simp [smul_add]

/-- `hatMat` commutes with negation. -/
@[simp, grind =] theorem hatMat_neg (d : ℕ) {g h : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) : hatMat d (-B) = -hatMat d B := by
  rw [hatMat_def, hatMat_def]; split_ifs <;> simp

/-- `hatMat` commutes with subtraction. -/
@[simp, grind =] theorem hatMat_sub (d : ℕ) {g h : ℕ}
    (A B : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    hatMat d (A - B) = hatMat d A - hatMat d B := by
  rw [sub_eq_add_neg, hatMat_add, hatMat_neg, sub_eq_add_neg]

/-- `hatMat` commutes with right matrix multiplication. -/
@[simp, grind =] theorem hatMat_mul_right (d : ℕ) {g h k : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) (C : Matrix (Fin h) (Fin k) (ImagQuadField d)) :
    hatMat d (B * C) = hatMat d B * C := by
  rw [hatMat_def, hatMat_def]; split_ifs <;> simp [Matrix.smul_mul]

/-- `hatMat` commutes with left matrix multiplication. -/
@[grind =] theorem hatMat_mul_left (d : ℕ) {g h k : ℕ}
    (A : Matrix (Fin g) (Fin h) (ImagQuadField d)) (B : Matrix (Fin h) (Fin k) (ImagQuadField d)) :
    hatMat d (A * B) = A * hatMat d B := by
  rw [hatMat_def, hatMat_def]; split_ifs <;> simp [Matrix.mul_smul]

/-- Sharp repaired dual matrix scaling $\widetilde{B} = \omega^{-1} \widehat{B} =
(\sqrt{-d})^{-1} \widehat{B}$. -/
noncomputable def tildeMat (d : ℕ) {g h : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) : Matrix (Fin g) (Fin h) (ImagQuadField d) :=
  (QuadraticAlgebra.omega : ImagQuadField d)⁻¹ • hatMat d B

/-- Definitional unfolding of `tildeMat`. -/
theorem tildeMat_def (d : ℕ) {g h : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    tildeMat d B = (QuadraticAlgebra.omega : ImagQuadField d)⁻¹ • hatMat d B := by
  unfold tildeMat; rfl

/-- `tildeMat` maps zero to zero. -/
@[simp, grind =] theorem tildeMat_zero (d : ℕ) {g h : ℕ} :
    tildeMat d (0 : Matrix (Fin g) (Fin h) (ImagQuadField d)) = 0 := by
  rw [tildeMat_def, hatMat_zero]; exact Matrix.ext fun _ _ ↦ by simp

/-- `tildeMat` is additive. -/
@[simp, grind =] theorem tildeMat_add (d : ℕ) {g h : ℕ}
    (A B : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    tildeMat d (A + B) = tildeMat d A + tildeMat d B := by
  rw [tildeMat_def, tildeMat_def, tildeMat_def, hatMat_add]
  exact Matrix.ext fun _ _ ↦ by simp [mul_add]

/-- `tildeMat` commutes with negation. -/
@[simp, grind =] theorem tildeMat_neg (d : ℕ) {g h : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) : tildeMat d (-B) = -tildeMat d B := by
  rw [tildeMat_def, tildeMat_def, hatMat_neg]; exact Matrix.ext fun _ _ ↦ by simp

/-- `tildeMat` commutes with subtraction. -/
@[simp, grind =] theorem tildeMat_sub (d : ℕ) {g h : ℕ}
    (A B : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    tildeMat d (A - B) = tildeMat d A - tildeMat d B := by
  rw [sub_eq_add_neg, tildeMat_add, tildeMat_neg, sub_eq_add_neg]

/-- `tildeMat` commutes with right matrix multiplication. -/
@[simp, grind =] theorem tildeMat_mul_right (d : ℕ) {g h k : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) (C : Matrix (Fin h) (Fin k) (ImagQuadField d)) :
    tildeMat d (B * C) = tildeMat d B * C := by
  rw [tildeMat_def, tildeMat_def, hatMat_mul_right, Matrix.smul_mul]

/-- `tildeMat` commutes with left matrix multiplication. -/
@[grind =] theorem tildeMat_mul_left (d : ℕ) {g h k : ℕ}
    (A : Matrix (Fin g) (Fin h) (ImagQuadField d)) (B : Matrix (Fin h) (Fin k) (ImagQuadField d)) :
    tildeMat d (A * B) = A * tildeMat d B := by
  rw [tildeMat_def, tildeMat_def, hatMat_mul_left, Matrix.mul_smul]

private def hatScalar (d : ℕ) : ImagQuadField d := if (-(d : ℤ)) % 4 = 1 then 2 else 1

private lemma hatMat_eq_hatScalar_smul (d : ℕ) {g h : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField d)) : hatMat d B = hatScalar d • B := by
  rw [hatMat_def, hatScalar]; split_ifs <;> simp

private lemma scalar_hatScalar_re_isInt_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (s : ImagQuadField d) :
    (∀ ℓ : ImagQuadField d, IsIntegral ℤ ℓ → ∃ k : ℤ, (star s * (hatScalar d * ℓ)).re = (k : ℚ)) ↔
      IsIntegral ℤ ((QuadraticAlgebra.omega : ImagQuadField d) * s) := by
  have hωs : ((QuadraticAlgebra.omega : ImagQuadField d) * s) = ⟨-(d : ℚ) * s.im, s.re⟩ := by
    ext <;> simp
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · have hhat : hatScalar d = 2 := by simp [hatScalar, hd4]
    rw [hhat, isIntegral_imagQuadField_iff_eq_one hsf hd4, hωs]
    constructor
    · intro H
      obtain ⟨k₁, hk₁⟩ := H 1 isIntegral_one
      have hhalf_int : IsIntegral ℤ (⟨2⁻¹, 2⁻¹⟩ : ImagQuadField d) := by
        rw [← coe_imagQuadDelta_eq_mk hsf hd4]; exact RingOfIntegers.isIntegral_coe _
      obtain ⟨k₂, hk₂⟩ := H ⟨2⁻¹, 2⁻¹⟩ hhalf_int
      have hk₁' : 2 * s.re = (k₁ : ℚ) := by simpa [mul_comm] using hk₁
      have hcalc : (star s * (2 * (⟨2⁻¹, 2⁻¹⟩ : ImagQuadField d))).re = s.re + (d : ℚ) * s.im := by
        simp
      exact ⟨⟨-k₂, by push_cast; linarith⟩, ⟨k₁, hk₁'⟩⟩
    · rintro ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ ℓ hℓ
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (isIntegral_imagQuadField_iff_eq_one hsf hd4 ℓ).mp hℓ
      refine ⟨a * n₁ - b * m₁, ?_⟩
      have hcalc : (star s * (2 * ℓ)).re =
          (ℓ.re - ℓ.im) * (2 * s.re) - (2 * ℓ.im) * (-(d : ℚ) * s.im - s.re) := by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
          QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_mul]; ring
      rw [hcalc, ha, hb, hm₁, hn₁]; push_cast; ring
  · have hhat : hatScalar d = 1 := by simp [hatScalar, hd4]
    rw [hhat, isIntegral_imagQuadField_iff_ne_one hsf hd4, hωs]; simp only [one_mul]
    constructor
    · intro H
      obtain ⟨k₁, hk₁⟩ := H 1 isIntegral_one
      obtain ⟨k₂, hk₂⟩ := H ω (isIntegral_omega_imagQuadField d)
      have hk₁' : s.re = (k₁ : ℚ) := by simpa using hk₁
      have hcalc : (star s * (ω : ImagQuadField d)).re = (d : ℚ) * s.im := by simp
      exact ⟨⟨-k₂, by push_cast; linarith⟩, ⟨k₁, hk₁'⟩⟩
    · rintro ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ ℓ hℓ
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (isIntegral_imagQuadField_iff_ne_one hsf hd4 ℓ).mp hℓ
      refine ⟨a * n₁ - b * m₁, ?_⟩
      have hcalc : (star s * ℓ).re = ℓ.re * s.re - ℓ.im * (-(d : ℚ) * s.im) := by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
        ring
      rw [hcalc, ha, hb, hm₁, hn₁]; push_cast; ring

/-- **Exact trace-duality characterization for the literal scaling `hatMat`**: for positive
squarefree $d$, $T \in \mathrm{GL}_h(K)$, and $M \in \mathrm{Mat}(g, h; K)$,
$\mathrm{Re}\,\mathrm{Tr}(M^H \widehat{B}) \in \mathbb{Z}$ for all
$B \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1}$ iff
$\omega \cdot M \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^H$. -/
theorem lemRingInt_hatMat_iff {d g h : ℕ} [NeZero d] (hsf : Squarefree d)
    (T : GL (Fin h) (ImagQuadField d)) (M : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    (∀ B ∈ rightMulIntMatAddSubgroup d g h T⁻¹.val,
        ∃ k : ℤ,
          (Matrix.trace ((M.map (imagQuadToComplex d))ᴴ *
            (hatMat d B).map (imagQuadToComplex d))).re = k) ↔
      (QuadraticAlgebra.omega : ImagQuadField d) • M ∈
        rightMulIntMatAddSubgroup d g h (T.val)ᴴ := by
  set S : Matrix (Fin g) (Fin h) (ImagQuadField d) := M * (T⁻¹.val)ᴴ
  have hMS : M = S * (T.val)ᴴ := by
    have hmul : (T⁻¹.val)ᴴ * (T.val)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    rw [show S * (T.val)ᴴ = M * ((T⁻¹.val)ᴴ * (T.val)ᴴ) from Matrix.mul_assoc _ _ _, hmul,
      Matrix.mul_one]
  have htr_eq : ∀ L : Matrix (Fin g) (Fin h) (ImagQuadField d),
      Matrix.trace (Mᴴ * hatMat d (L * T⁻¹.val)) = Matrix.trace (Sᴴ * hatMat d L) := fun L ↦ by
    rw [hMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hatMat_mul_right,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm _ T⁻¹.val, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  rw [mem_rightMulIntMatAddSubgroup_conjTranspose_iff, Matrix.smul_mul, mem_intMatAddSubgroup_iff]
  change _ ↔ ∀ i j, IsIntegral ℤ (((ω : ImagQuadField d) • S) i j)
  constructor
  · intro H a b
    rw [Matrix.smul_apply, smul_eq_mul, ← scalar_hatScalar_re_isInt_iff hsf]
    intro ℓ hℓ
    let L : Matrix (Fin g) (Fin h) (ImagQuadField d) :=
      Matrix.of fun i j ↦ if i = a ∧ j = b then ℓ else 0
    have hL : L ∈ intMatAddSubgroup d g h := mem_intMatAddSubgroup_iff.mpr fun i j ↦ by
      simp only [L, Matrix.of_apply]; split_ifs
      · exact hℓ
      · exact isIntegral_zero
    obtain ⟨k, hk⟩ := H (L * T⁻¹.val) (mem_rightMulIntMatAddSubgroup_iff.mpr ⟨L, hL, rfl⟩)
    rw [re_trace_conjTranspose_mul_map_imagQuadToComplex, htr_eq L, hatMat_eq_hatScalar_smul] at hk
    have hsingle : Matrix.trace (Sᴴ * (hatScalar d • L)) = star (S a b) * (hatScalar d * ℓ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, L, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [hia]
        · intro ha_univ; exact False.elim (ha_univ (Finset.mem_univ a))
      · intro j _ hjb; exact Finset.sum_eq_zero fun i _ ↦ by simp [hjb]
      · intro hb_univ; exact False.elim (hb_univ (Finset.mem_univ b))
    rw [hsingle] at hk; exact ⟨k, by exact_mod_cast hk⟩
  · intro hωS B hB
    obtain ⟨L, hL, rfl⟩ := mem_rightMulIntMatAddSubgroup_iff.mp hB
    rw [mem_intMatAddSubgroup_iff] at hL
    rw [re_trace_conjTranspose_mul_map_imagQuadToComplex, htr_eq L, hatMat_eq_hatScalar_smul]
    choose K hK using fun i j ↦
      (scalar_hatScalar_re_isInt_iff hsf (S i j)).mpr (hωS i j) (L i j) (hL i j)
    refine ⟨∑ j : Fin h, ∑ i : Fin g, K i j, ?_⟩
    let reHom := QuadraticAlgebra.reₗ (-(d : ℚ)) 0
    have htr_re : (Matrix.trace (Sᴴ * (hatScalar d • L))).re =
        ∑ j : Fin h, ∑ i : Fin g, (K i j : ℚ) := by
      change reHom (Matrix.trace (Sᴴ * (hatScalar d • L))) = _
      rw [Matrix.trace, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hK i j
    exact_mod_cast htr_re

/-- **Counterexample to literal trace duality for $d = 2$ ($-d \not\equiv 1 \pmod{4}$)**: at
$g = h = 1$, $T = 1$, and $M = (\sqrt{-2} / 2)$, $\mathrm{Re}\,\mathrm{Tr}(M^H \widehat{B}) \in
\mathbb{Z}$ holds for all $B \in \mathrm{Mat}(1, 1; \mathfrak{O}_K) T^{-1}$, yet
$M \notin \mathrm{Mat}(1, 1; \mathfrak{O}_K) T^H$. -/
theorem not_lemRingInt_literal_two :
    let M : Matrix (Fin 1) (Fin 1) (ImagQuadField 2) :=
      Matrix.of fun _ _ ↦ (2 : ImagQuadField 2)⁻¹ * QuadraticAlgebra.omega
    let T : GL (Fin 1) (ImagQuadField 2) := 1
    Squarefree 2 ∧ (-(2 : ℤ)) % 4 ≠ 1 ∧
      (∀ B ∈ rightMulIntMatAddSubgroup 2 1 1 T⁻¹.val,
        ∃ k : ℤ,
          (Matrix.trace ((M.map (imagQuadToComplex 2))ᴴ *
            (hatMat 2 B).map (imagQuadToComplex 2))).re = k) ∧
      M ∉ rightMulIntMatAddSubgroup 2 1 1 (T.val)ᴴ := by
  dsimp only
  have hsf2 : Squarefree 2 := Nat.prime_two.squarefree
  have hd4 : (-(2 : ℤ)) % 4 ≠ 1 := by decide
  have hinv2 : (2 : ImagQuadField 2)⁻¹ = ⟨2⁻¹, 0⟩ := inv_natCast_imagQuadField 2 2
  refine ⟨hsf2, hd4, ?_, ?_⟩
  · rw [lemRingInt_hatMat_iff hsf2]
    simp only [Units.val_one, Matrix.conjTranspose_one, rightMulIntMatAddSubgroup_one,
      mem_intMatAddSubgroup_iff]; intro i j
    have hentry : ((ω : ImagQuadField 2) •
        Matrix.of (fun _ _ : Fin 1 ↦ (2 : ImagQuadField 2)⁻¹ * ω)) i j = -1 := by
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hinv2]; ext <;> simp
    rw [hentry]; exact isIntegral_one.neg
  · simp only [Units.val_one, Matrix.conjTranspose_one, rightMulIntMatAddSubgroup_one,
      mem_intMatAddSubgroup_iff]; intro hM
    obtain ⟨_, n, hn⟩ := (isIntegral_imagQuadField_iff_ne_one hsf2 hd4 _).mp (hM 0 0)
    simp only [Matrix.of_apply, hinv2] at hn
    have hn' : (2 : ℚ)⁻¹ = (n : ℚ) := by simpa using hn
    have : (1 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (n : ℚ))
    omega

/-- **Counterexample to literal trace duality for $d = 3$ ($-d \equiv 1 \pmod{4}$)**: at
$g = h = 1$, $T = 1$, and $M = (\sqrt{-3} / 3)$, $\mathrm{Re}\,\mathrm{Tr}(M^H \widehat{B}) \in
\mathbb{Z}$ holds for all $B \in \mathrm{Mat}(1, 1; \mathfrak{O}_K) T^{-1}$, yet
$M \notin \mathrm{Mat}(1, 1; \mathfrak{O}_K) T^H$. -/
theorem not_lemRingInt_literal_three :
    let M : Matrix (Fin 1) (Fin 1) (ImagQuadField 3) :=
      Matrix.of fun _ _ ↦ (3 : ImagQuadField 3)⁻¹ * QuadraticAlgebra.omega
    let T : GL (Fin 1) (ImagQuadField 3) := 1
    Squarefree 3 ∧ (-(3 : ℤ)) % 4 = 1 ∧
      (∀ B ∈ rightMulIntMatAddSubgroup 3 1 1 T⁻¹.val,
        ∃ k : ℤ,
          (Matrix.trace ((M.map (imagQuadToComplex 3))ᴴ *
            (hatMat 3 B).map (imagQuadToComplex 3))).re = k) ∧
      M ∉ rightMulIntMatAddSubgroup 3 1 1 (T.val)ᴴ := by
  dsimp only
  have hsf3 : Squarefree 3 := Nat.prime_three.squarefree
  have hd4 : (-(3 : ℤ)) % 4 = 1 := by decide
  have hinv3 : (3 : ImagQuadField 3)⁻¹ = ⟨3⁻¹, 0⟩ := inv_natCast_imagQuadField 3 3
  refine ⟨hsf3, hd4, ?_, ?_⟩
  · rw [lemRingInt_hatMat_iff hsf3]
    simp only [Units.val_one, Matrix.conjTranspose_one, rightMulIntMatAddSubgroup_one,
      mem_intMatAddSubgroup_iff]; intro i j
    have hentry : ((ω : ImagQuadField 3) •
        Matrix.of (fun _ _ : Fin 1 ↦ (3 : ImagQuadField 3)⁻¹ * ω)) i j = -1 := by
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hinv3]; ext <;> simp
    rw [hentry]; exact isIntegral_one.neg
  · simp only [Units.val_one, Matrix.conjTranspose_one, rightMulIntMatAddSubgroup_one,
      mem_intMatAddSubgroup_iff]; intro hM
    obtain ⟨_, n, hn⟩ := (isIntegral_imagQuadField_iff_eq_one hsf3 hd4 _).mp (hM 0 0)
    simp only [Matrix.of_apply, hinv3] at hn
    have hn' : 2 * (3 : ℚ)⁻¹ = (n : ℚ) := by simpa using hn
    have : (2 : ℤ) = 3 * n := by exact_mod_cast (by linarith : (2 : ℚ) = 3 * (n : ℚ))
    omega

/-- **Literal trace duality for $d = 1$**: when $d = 1$, $\omega = i \in \mathbb{Z}[i]^\times$, so
the literal `hatMat` equivalence holds unconditionally for all $g, h$ and $T$. -/
theorem lemRingInt_literal_one {g h : ℕ} (T : GL (Fin h) (ImagQuadField 1))
    (M : Matrix (Fin g) (Fin h) (ImagQuadField 1)) :
    (∀ B ∈ rightMulIntMatAddSubgroup 1 g h T⁻¹.val,
        ∃ k : ℤ,
          (Matrix.trace ((M.map (imagQuadToComplex 1))ᴴ *
            (hatMat 1 B).map (imagQuadToComplex 1))).re = k) ↔
      M ∈ rightMulIntMatAddSubgroup 1 g h (T.val)ᴴ := by
  rw [lemRingInt_hatMat_iff squarefree_one, mem_rightMulIntMatAddSubgroup_conjTranspose_iff,
    mem_rightMulIntMatAddSubgroup_conjTranspose_iff, Matrix.smul_mul, mem_intMatAddSubgroup_iff,
    mem_intMatAddSubgroup_iff]
  have hω_int : IsIntegral ℤ (ω : ImagQuadField 1) := isIntegral_omega_imagQuadField 1
  have hω_sq : (-(ω : ImagQuadField 1)) * ω = 1 := by ext <;> simp
  refine ⟨fun hωS i j ↦ ?_, fun hS i j ↦ hω_int.mul (hS i j)⟩
  simpa only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hω_sq, one_mul] using
    hω_int.neg.mul (hωS i j)

private lemma omega_ne_zero_imagQuadField (d : ℕ) :
    (QuadraticAlgebra.omega : ImagQuadField d) ≠ 0 := fun h0 ↦ by
  have him := congrArg QuadraticAlgebra.im h0; simp at him

private lemma star_inv_omega_imagQuadField (d : ℕ) [NeZero d] :
    star ((QuadraticAlgebra.omega : ImagQuadField d)⁻¹) =
      -(QuadraticAlgebra.omega : ImagQuadField d)⁻¹ := by
  have hstar : star (ω : ImagQuadField d) = -ω := by ext <;> simp
  rw [star_inv₀, hstar, inv_neg]

/-- **Sharp repaired trace-duality equivalence**: with $\widetilde{B} = \omega^{-1} \widehat{B}$
(`tildeMat d B`), for every positive squarefree $d$, $T \in \mathrm{GL}_h(K)$, and
$M \in \mathrm{Mat}(g, h; K)$, $\mathrm{Re}\,\mathrm{Tr}(M^H \widetilde{B}) \in \mathbb{Z}$ for all
$B \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1}$ iff
$M \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^H$. -/
theorem lemRingInt_repaired {d g h : ℕ} [NeZero d] (hsf : Squarefree d)
    (T : GL (Fin h) (ImagQuadField d)) (M : Matrix (Fin g) (Fin h) (ImagQuadField d)) :
    (∀ B ∈ rightMulIntMatAddSubgroup d g h T⁻¹.val,
        ∃ k : ℤ,
          (Matrix.trace ((M.map (imagQuadToComplex d))ᴴ *
            (tildeMat d B).map (imagQuadToComplex d))).re = k) ↔
      M ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ := by
  set ω₀ : ImagQuadField d := QuadraticAlgebra.omega
  have hω₀ : ω₀ ≠ 0 := omega_ne_zero_imagQuadField d
  set M' : Matrix (Fin g) (Fin h) (ImagQuadField d) := (-ω₀⁻¹) • M
  have hM'_conj : (M')ᴴ = ω₀⁻¹ • Mᴴ := by
    rw [Matrix.conjTranspose_smul, star_neg, star_inv_omega_imagQuadField, neg_neg]
  have hprod : ∀ B : Matrix (Fin g) (Fin h) (ImagQuadField d),
      (M')ᴴ * hatMat d B = Mᴴ * tildeMat d B := fun B ↦ by
    rw [hM'_conj, tildeMat_def, Matrix.smul_mul, Matrix.mul_smul]
  have hωM' : ω₀ • M' = -M := by simp [M', smul_smul, mul_inv_cancel₀ hω₀]
  have hkey := lemRingInt_hatMat_iff hsf T M'
  rw [hωM', neg_mem_iff] at hkey
  refine Iff.trans (forall₂_congr fun B _ ↦ ?_) hkey
  simp only [re_trace_conjTranspose_mul_map_imagQuadToComplex, hprod]

/-- Well-definedness of the trace pairing modulo $\mathrm{Mat}(g, h; \mathfrak{O}_K)$ on $G_2$: if
$M \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^H + \mathrm{Mat}(g, h; \mathfrak{O}_K)$ and
$C \in \mathrm{Mat}(g, h; \mathfrak{O}_K) T^{-1} \cap \mathrm{Mat}(g, h; \mathfrak{O}_K)$, then
$\mathrm{Re}\,\mathrm{Tr}(M^H \widetilde{C}) \in \mathbb{Z}$. -/
theorem exists_int_re_trace_tildeMat_of_mem_sup_of_mem_inf {d g h : ℕ} [NeZero d]
    (hsf : Squarefree d) (T : GL (Fin h) (ImagQuadField d))
    {M C : Matrix (Fin g) (Fin h) (ImagQuadField d)}
    (hM : M ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h)
    (hC : C ∈ rightMulIntMatAddSubgroup d g h T⁻¹.val ⊓ intMatAddSubgroup d g h) :
    ∃ k : ℤ,
      (Matrix.trace ((M.map (imagQuadToComplex d))ᴴ *
        (tildeMat d C).map (imagQuadToComplex d))).re = k := by
  rw [AddSubgroup.mem_sup] at hM
  obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := hM
  obtain ⟨hC₁, hC₂⟩ := hC
  obtain ⟨k₁, hk₁⟩ := (lemRingInt_repaired hsf T M₁).mpr hM₁ C hC₁
  obtain ⟨k₂, hk₂⟩ := (lemRingInt_repaired hsf (1 : GL (Fin h) (ImagQuadField d)) M₂).mpr
    (by simpa using hM₂) C (by simpa using hC₂)
  refine ⟨k₁ + k₂, ?_⟩
  rw [re_trace_conjTranspose_mul_map_imagQuadToComplex] at hk₁ hk₂ ⊢
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, QuadraticAlgebra.re_add]
  push_cast; linarith

end Papers.arxiv_2301_09243

end
