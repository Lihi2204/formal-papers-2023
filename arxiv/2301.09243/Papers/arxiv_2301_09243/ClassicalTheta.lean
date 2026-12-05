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

public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Classical Jacobi and Riemann Theta Relations

This module formalizes the classical genus-$1$ Jacobi theta functions with characteristics, their
quartic Riemann relation and Jacobi four-power identity, the genus-$g$ Riemann quadratic theta
relation on the Siegel upper half-space, and the Jacobi half-angle and Gauss double-angle theta
constant identities together with non-vanishing and distinctness witnesses on the imaginary axis:

1. **Jacobi Theta Functions with Characteristics and Genus-$1$ Bridge**:
   We define `jacobiThetaCharTerm`, `jacobiThetaChar`, and the nullwert `jacobiThetaNull` for binary
   characteristics `a b : ZMod 2`, identify `jacobiThetaChar` for `0 < τ.im` with the genus-$1$
   specialization of `thetaChar 1 Ω (riemannTheta 1 Ω)`, deduce absolute summability, bridge
   `(0, 0)` to Mathlib's `jacobiTheta₂` and `jacobiTheta`, and prove oddness of $\vartheta_{11}$.
2. **Orthogonal Matrix $T_0$, Classical Riemann Quartic Relation, and Jacobi's Identity**:
   We define `riemannOrthogonalT0`, prove `transpose_mul_riemannOrthogonalT0`, establish a
   two-variable Jacobi duplication formula, and deduce the classical quartic Riemann relation
   (`two_mul_jacobiThetaChar_zero_zero_quartic`, `two_mul_prod_jacobiThetaChar_riemannOrthogonalT0`)
   and Jacobi's four-power identity `jacobiThetaNull_zero_zero_pow_four`.
3. **Genus-$g$ Classical Riemann Theta Relations**:
   We verify `riemannTheta_zero_eq_tsum` and `thetaChar_riemannTheta_rat_eq_tsum`, and prove the
   genus-$g$ quadratic relation `thetaChar_riemannTheta_mul_zero_right` (and rational specialization
   `thetaChar_riemannTheta_mul_zero_right_rat`) on the Siegel upper half-space.
4. **Jacobi Half-Angle, Gauss Double Formulas, and Imaginary-Axis Witnesses**:
   We prove the Jacobi half-angle formulas (`jacobiThetaNull_zero_zero_sq`,
   `jacobiThetaNull_one_zero_sq`), Gauss double formulas (`jacobiThetaNull_zero_zero_two_mul_sq`,
   `jacobiThetaNull_zero_one_two_mul_sq`), non-vanishing on `i ℝ_{>0}`, and the fourth-power
   distinctness witness `jacobiThetaNull_one_zero_two_I_pow_four_ne_zero_one` at `τ = 2i`.

## Main declarations

* `jacobiThetaCharTerm`, `jacobiThetaChar`,
  `jacobiThetaNull`, `isSiegelUpperHalf_matrix_of_fin_one`,
  `isSiegelUpperHalf_matrix_of_fin_one_iff`,
  `thetaChar_one_riemannTheta_eq_jacobiThetaChar`,
  `summable_norm_jacobiThetaCharTerm`,
  `summable_jacobiThetaCharTerm`,
  `jacobiThetaChar_zero_zero_eq_jacobiTheta₂`,
  `jacobiThetaNull_zero_zero_eq_jacobiTheta`,
  `jacobiThetaChar_one_one_neg`, `jacobiThetaNull_one_one`
* `riemannOrthogonalT0`, `transpose_riemannOrthogonalT0`,
  `transpose_mul_riemannOrthogonalT0`,
  `riemannOrthogonalT0_mul_transpose`,
  `riemannOrthogonalT0_mulVec_four`,
  `two_mul_jacobiThetaChar_zero_zero_quartic`,
  `two_mul_prod_jacobiThetaChar_riemannOrthogonalT0`,
  `jacobiThetaNull_zero_zero_pow_four`
* `riemannTheta_zero_eq_tsum`,
  `thetaChar_riemannTheta_rat_eq_tsum`,
  `thetaChar_riemannTheta_mul_zero_right`,
  `thetaChar_riemannTheta_mul_zero_right_rat`
* `jacobiThetaNull_zero_zero_sq`, `jacobiThetaNull_one_zero_sq`,
  `jacobiThetaNull_zero_zero_two_mul_sq`,
  `jacobiThetaNull_zero_one_two_mul_sq`,
  `jacobiThetaNull_zero_zero_ofReal_mul_I_ne_zero`,
  `jacobiThetaNull_one_zero_ofReal_mul_I_ne_zero`,
  `jacobiThetaNull_zero_one_two_I_ne_zero`,
  `jacobiThetaNull_zero_one_I_ne_zero`,
  `jacobiThetaNull_one_zero_two_I_pow_four_ne_zero_one`

## Source correspondence

* Equation `\label{JacobiTheta}` and nullwert convention (lines 84–89, 115, 619–620):
  `jacobiThetaCharTerm`, `jacobiThetaChar`,
  `jacobiThetaNull`, `isSiegelUpperHalf_matrix_of_fin_one`,
  `thetaChar_one_riemannTheta_eq_jacobiThetaChar`,
  `summable_norm_jacobiThetaCharTerm`,
  `summable_jacobiThetaCharTerm`,
  `jacobiThetaChar_zero_zero_eq_jacobiTheta₂`,
  `jacobiThetaNull_zero_zero_eq_jacobiTheta`,
  `jacobiThetaChar_one_one_neg`, `jacobiThetaNull_one_one`.
* Equations `\label{TOri}`, and Jacobi identity `[a]` (lines 94–116):
  `riemannOrthogonalT0`, `transpose_mul_riemannOrthogonalT0`,
  `riemannOrthogonalT0_mulVec_four`,
  `two_mul_jacobiThetaChar_zero_zero_quartic`,
  `two_mul_prod_jacobiThetaChar_riemannOrthogonalT0`,
  `jacobiThetaNull_zero_zero_pow_four`.
* Equations `\label{RiemannThetaCon}`, `\label{RiemannQuad}` (lines
  136–141, 599–607, 850–862): `riemannTheta_zero_eq_tsum`,
  `thetaChar_riemannTheta_rat_eq_tsum`,
  `thetaChar_riemannTheta_mul_zero_right`,
  `thetaChar_riemannTheta_mul_zero_right_rat`.
* Equations `\label{Jacobihalf-angle}`, and `2i` witness (lines 869–881):
  `jacobiThetaNull_zero_zero_sq`, `jacobiThetaNull_one_zero_sq`,
  `jacobiThetaNull_zero_zero_two_mul_sq`,
  `jacobiThetaNull_zero_one_two_mul_sq`,
  `jacobiThetaNull_one_zero_two_I_pow_four_ne_zero_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_09243

open AlgebraicGeometry
open scoped BigOperators Matrix Papers.arxiv_2301_09243

/-! ### 1. Jacobi Theta Functions with Characteristics and Genus-1 Bridge -/

section JacobiThetaChar

/-- Single lattice summand `exp(π i (n + a/2)^2 τ + 2π i (n + a/2)(z + b/2))` of the Jacobi theta
series with binary characteristics `a, b ∈ ZMod 2`. -/
noncomputable def jacobiThetaCharTerm (a b : ZMod 2) (z τ : ℂ) (n : ℤ) : ℂ :=
  Complex.exp
    (↑Real.pi * Complex.I * ((n : ℂ) + halfIntBit a) ^ 2 * τ +
      2 * ↑Real.pi * Complex.I * ((n : ℂ) + halfIntBit a) * (z + halfIntBit b))

/-- Unfolding identity for `jacobiThetaCharTerm`. -/
theorem jacobiThetaCharTerm_def (a b : ZMod 2) (z τ : ℂ) (n : ℤ) :
    jacobiThetaCharTerm a b z τ n =
      Complex.exp
        (↑Real.pi * Complex.I * ((n : ℂ) + halfIntBit a) ^ 2 * τ +
          2 * ↑Real.pi * Complex.I * ((n : ℂ) + halfIntBit a) * (z + halfIntBit b)) := (rfl)

@[simp, grind =]
lemma jacobiThetaCharTerm_apply (a b : ZMod 2) (z τ : ℂ) (n : ℤ) :
    jacobiThetaCharTerm a b z τ n =
      Complex.exp
        (↑Real.pi * Complex.I * ((n : ℂ) + halfIntBit a) ^ 2 * τ +
          2 * ↑Real.pi * Complex.I * ((n : ℂ) + halfIntBit a) * (z + halfIntBit b)) := (rfl)

/-- The classical Jacobi theta function with binary characteristics `a, b ∈ ZMod 2`:
`ϑ_{ab}(z, τ) = ∑' n : ℤ, jacobiThetaCharTerm a b z τ n`. -/
noncomputable def jacobiThetaChar (a b : ZMod 2) (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, jacobiThetaCharTerm a b z τ n

/-- Unfolding identity for `jacobiThetaChar`. -/
theorem jacobiThetaChar_def (a b : ZMod 2) (z τ : ℂ) :
    jacobiThetaChar a b z τ = ∑' n : ℤ, jacobiThetaCharTerm a b z τ n := (rfl)

/-- The Jacobi theta nullwert (theta constant) `ϑ_{ab}(τ) = ϑ_{ab}(0, τ)`. -/
noncomputable def jacobiThetaNull (a b : ZMod 2) (τ : ℂ) : ℂ := jacobiThetaChar a b 0 τ

/-- Unfolding identity for `jacobiThetaNull`. -/
theorem jacobiThetaNull_def (a b : ZMod 2) (τ : ℂ) :
    jacobiThetaNull a b τ = jacobiThetaChar a b 0 τ := (rfl)

@[grind =]
lemma jacobiThetaNull_apply (a b : ZMod 2) (τ : ℂ) :
    jacobiThetaNull a b τ = jacobiThetaChar a b 0 τ := (rfl)

@[simp, grind =]
lemma jacobiThetaChar_zero_left (a b : ZMod 2) (τ : ℂ) :
    jacobiThetaChar a b 0 τ = jacobiThetaNull a b τ := (rfl)

/-- A $1 \times 1$ complex matrix `(τ)` belongs to the Siegel upper half-space whenever
`0 < τ.im`. -/
theorem isSiegelUpperHalf_matrix_of_fin_one {τ : ℂ} (hτ : 0 < τ.im) :
    Matrix.IsSiegelUpperHalf (Matrix.of fun _ _ : Fin 1 ↦ τ) := by
  rw [Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, Matrix.IsSymm.ext fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  have hval : x ⬝ᵥ ((Matrix.of fun _ _ : Fin 1 ↦ τ).map Complex.im *ᵥ x) = τ.im * (x 0) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.map_apply, Matrix.of_apply]; ring
  rw [hval]; exact mul_pos hτ (sq_pos_of_ne_zero hx0)

/-- Characterization of Siegel upper half-space membership for a $1 \times 1$ period matrix. -/
theorem isSiegelUpperHalf_matrix_of_fin_one_iff {τ : ℂ} :
    Matrix.IsSiegelUpperHalf (Matrix.of fun _ _ : Fin 1 ↦ τ) ↔ 0 < τ.im := by
  refine ⟨fun h ↦ ?_, isSiegelUpperHalf_matrix_of_fin_one⟩
  have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  simpa [dotProduct, Matrix.mulVec] using h.dotProduct_im_mulVec_pos hne

private lemma halfIntRep_one_const_zero (c : ZMod 2) :
    halfIntRep 1 (fun _ ↦ c) 0 = halfIntBit c := by rw [halfIntRep_apply, halfIntBit_def]

/-- For `0 < τ.im`, the genus-$1$ Riemann theta function with half-integer characteristics
`(a/2, b/2)` at `(z)` coincides with the Jacobi theta function `jacobiThetaChar a b z τ`. -/
theorem thetaChar_one_riemannTheta_eq_jacobiThetaChar {τ : ℂ} (hτ : 0 < τ.im)
    (a b : ZMod 2) (z : ℂ) :
    thetaChar 1 (Matrix.of fun _ _ : Fin 1 ↦ τ)
        (riemannTheta 1 (Matrix.of fun _ _ : Fin 1 ↦ τ))
        (halfIntRep 1 (fun _ ↦ a)) (halfIntRep 1 (fun _ ↦ b)) (fun _ ↦ z) =
      jacobiThetaChar a b z τ := by
  let Ω : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ : Fin 1 ↦ τ
  have hΩ : Matrix.IsSiegelUpperHalf Ω := isSiegelUpperHalf_matrix_of_fin_one hτ
  rw [thetaChar_riemannTheta_eq_tsum 1 hΩ, jacobiThetaChar_def]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hek : e k 0 = k := rfl
  simp only [jacobiThetaCharTerm_apply, quadOmega_apply, bilinOmega_apply, complexDot_apply,
    Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.add_apply, Ω, Matrix.of_apply, hek, halfIntRep_one_const_zero]
  congr 1; ring

private lemma jacobiThetaCharTerm_eq_mul_riemannThetaTerm_one (a b : ZMod 2) (z τ : ℂ) (n : ℤ) :
    jacobiThetaCharTerm a b z τ n =
      Complex.exp
          (↑Real.pi * Complex.I * (halfIntBit a) ^ 2 * τ +
            2 * ↑Real.pi * Complex.I * halfIntBit a * (z + halfIntBit b)) *
        riemannThetaTerm 1 (Matrix.of fun _ _ : Fin 1 ↦ τ)
          (fun _ ↦ z + halfIntBit a * τ + halfIntBit b) (fun _ ↦ n) := by
  simp only [jacobiThetaCharTerm_apply, riemannThetaTerm_apply, quadOmega_apply, bilinOmega_apply,
    complexDot_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply, ← Complex.exp_add]
  congr 1; ring

/-- Absolute convergence of `jacobiThetaCharTerm a b z τ` on the upper half-plane `0 < τ.im`. -/
theorem summable_norm_jacobiThetaCharTerm {τ : ℂ} (hτ : 0 < τ.im) (a b : ZMod 2) (z : ℂ) :
    Summable (fun n : ℤ ↦ ‖jacobiThetaCharTerm a b z τ n‖) := by
  have hΩ := isSiegelUpperHalf_matrix_of_fin_one hτ
  have hinj : Function.Injective (fun n : ℤ ↦ (fun _ : Fin 1 ↦ n)) := fun _ _ h ↦ congrFun h 0
  have h1 := (summable_norm_riemannThetaTerm 1 hΩ
    (fun _ ↦ z + halfIntBit a * τ + halfIntBit b)).comp_injective hinj
  refine (h1.mul_left
    ‖Complex.exp (↑Real.pi * Complex.I * (halfIntBit a) ^ 2 * τ +
      2 * ↑Real.pi * Complex.I * halfIntBit a * (z + halfIntBit b))‖).congr fun n ↦ ?_
  rw [jacobiThetaCharTerm_eq_mul_riemannThetaTerm_one a b z τ n, norm_mul]; rfl

/-- Summability of `jacobiThetaCharTerm a b z τ` on the upper half-plane `0 < τ.im`. -/
theorem summable_jacobiThetaCharTerm {τ : ℂ} (hτ : 0 < τ.im) (a b : ZMod 2) (z : ℂ) :
    Summable (jacobiThetaCharTerm a b z τ) :=
  (summable_norm_jacobiThetaCharTerm hτ a b z).of_norm

/-- At characteristic `(0, 0)`, `jacobiThetaChar 0 0 z τ` coincides with Mathlib's two-variable
Jacobi theta function `jacobiTheta₂ z τ`. -/
theorem jacobiThetaChar_zero_zero_eq_jacobiTheta₂ (z τ : ℂ) :
    jacobiThetaChar 0 0 z τ = jacobiTheta₂ z τ := by
  rw [jacobiThetaChar_def]
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiThetaCharTerm_apply, jacobiTheta₂_term, halfIntBit_zero, add_zero]
  congr 1; ring

/-- At characteristic `(0, 0)`, the nullwert `jacobiThetaNull 0 0 τ` coincides with Mathlib's
one-variable Jacobi theta function `jacobiTheta τ`. -/
theorem jacobiThetaNull_zero_zero_eq_jacobiTheta (τ : ℂ) :
    jacobiThetaNull 0 0 τ = jacobiTheta τ := by
  rw [jacobiThetaNull_def, jacobiThetaChar_zero_zero_eq_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂]

private def negOneSubEquiv : ℤ ≃ ℤ where
  toFun n := -1 - n
  invFun n := -1 - n
  left_inv n := by dsimp only; omega
  right_inv n := by dsimp only; omega

private lemma jacobiThetaCharTerm_one_one_neg (z τ : ℂ) (n : ℤ) :
    jacobiThetaCharTerm 1 1 (-z) τ (-1 - n) = -jacobiThetaCharTerm 1 1 z τ n := by
  simp only [jacobiThetaCharTerm_apply, halfIntBit_one]
  set E : ℂ := ↑Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
    2 * ↑Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)
  have hexp :
      ↑Real.pi * Complex.I * (((-1 - n : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
        2 * ↑Real.pi * Complex.I * (((-1 - n : ℤ) : ℂ) + 1 / 2) * (-z + 1 / 2) =
      E + (((-n - 1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I) := by
    dsimp only [E]; push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_add (((-n - 1 : ℤ) : ℂ) * _),
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

/-- Oddness of the Jacobi theta function $\vartheta_{11}$: `ϑ_{11}(-z, τ) = -ϑ_{11}(z, τ)`. -/
theorem jacobiThetaChar_one_one_neg (z τ : ℂ) :
    jacobiThetaChar 1 1 (-z) τ = -jacobiThetaChar 1 1 z τ := by
  rw [jacobiThetaChar_def, jacobiThetaChar_def, ← negOneSubEquiv.tsum_eq, ← tsum_neg]
  exact tsum_congr fun n ↦ jacobiThetaCharTerm_one_one_neg z τ n

/-- The odd Jacobi theta nullwert $\vartheta_{11}(\tau)$ vanishes identically. -/
@[simp, grind =]
theorem jacobiThetaNull_one_one (τ : ℂ) :
    jacobiThetaNull 1 1 τ = 0 := by
  have h := jacobiThetaChar_one_one_neg 0 τ
  simp only [neg_zero, jacobiThetaChar_zero_left] at h
  linear_combination h / 2

end JacobiThetaChar

/-! ### 2. Orthogonal Matrix $T_0$, Classical Riemann Quartic Relation, and Jacobi Identity -/

section RiemannQuarticAndJacobi

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair zero_ne_one]

private lemma tsum_mul_tsum_reindex_fintype {α β γ : Type*} [Fintype γ]
    {f g : α → ℂ} (hf : Summable (fun x ↦ ‖f x‖)) (hg : Summable (fun x ↦ ‖g x‖))
    (e : γ × β ≃ α × α) :
    (∑' x : α, f x) * (∑' y : α, g y) =
      ∑ d : γ, ∑' q : β, f (e (d, q)).1 * g (e (d, q)).2 := by
  let F : α × α → ℂ := fun p ↦ f p.1 * g p.2
  have hFe : Summable (fun r ↦ F (e r)) :=
    (Equiv.summable_iff e).mpr (summable_mul_of_summable_norm hf hg)
  have hfiber : ∀ d : γ, Summable (fun q : β ↦ F (e (d, q))) :=
    fun d ↦ hFe.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← e.tsum_eq F, hFe.tsum_prod' hfiber, tsum_fintype]

/-- Riemann's $4 \times 4$ orthogonal Walsh–Hadamard matrix
$T_0 = \frac{1}{2}\begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & -1 & 1 & -1 \\ 1 & 1 & -1 & -1 \\
1 & -1 & -1 & 1 \end{pmatrix}$. -/
noncomputable def riemannOrthogonalT0 : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • Matrix.of fun i j : Fin 4 ↦
    (match i, j with
    | 0, _ | 1, 0 | 1, 2 | 2, 0 | 2, 1 | 3, 0 | 3, 3 => 1
    | 1, 1 | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 => -1 : ℂ)

/-- Unfolding identity for `riemannOrthogonalT0`. -/
theorem riemannOrthogonalT0_def :
    riemannOrthogonalT0 =
      (1 / 2 : ℂ) • Matrix.of fun i j : Fin 4 ↦
        (match i, j with
        | 0, _ | 1, 0 | 1, 2 | 2, 0 | 2, 1 | 3, 0 | 3, 3 => 1
        | 1, 1 | 1, 3 | 2, 2 | 2, 3 | 3, 1 | 3, 2 => -1 : ℂ) := (rfl)

/-- Symmetry of `riemannOrthogonalT0`: `T_0ᵀ = T_0`. -/
theorem transpose_riemannOrthogonalT0 :
    riemannOrthogonalT0ᵀ = riemannOrthogonalT0 := by
  ext i j; rw [riemannOrthogonalT0_def]; fin_cases i <;> fin_cases j <;> simp

/-- Orthogonality of `riemannOrthogonalT0`: `T_0ᵀ * T_0 = 1`. -/
theorem transpose_mul_riemannOrthogonalT0 :
    riemannOrthogonalT0ᵀ * riemannOrthogonalT0 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  simp only [Matrix.transpose_apply, riemannOrthogonalT0_def, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Right orthogonality of `riemannOrthogonalT0`: `T_0 * T_0ᵀ = 1`. -/
theorem riemannOrthogonalT0_mul_transpose :
    riemannOrthogonalT0 * riemannOrthogonalT0ᵀ = 1 := by
  rw [transpose_riemannOrthogonalT0]
  simpa only [transpose_riemannOrthogonalT0] using transpose_mul_riemannOrthogonalT0

/-- Action of `riemannOrthogonalT0` on a $4$-vector `![x, y, u, v]`. -/
theorem riemannOrthogonalT0_mulVec_four (x y u v : ℂ) :
    riemannOrthogonalT0.mulVec ![x, y, u, v] =
      ![(x + y + u + v) / 2, (x - y + u - v) / 2,
        (x + y - u - v) / 2, (x - y - u + v) / 2] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, riemannOrthogonalT0_def]
  fin_cases i <;>
    (simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; dsimp; ring)

private def jacobiDupCarry1 (a d : ZMod 2) : ℤ := (1 - (a.val : ℤ)) * (d.val : ℤ)

private def jacobiDupCarry2 (a d : ZMod 2) : ℤ := -(a.val : ℤ) * (1 - (d.val : ℤ))

private def jacobiDupParity (a : ZMod 2) (n₁ n₂ : ℤ) : ZMod 2 :=
  if (n₁ + n₂) % 2 = 0 then a else a + 1

private lemma jacobiDupParity_toFun (a d : ZMod 2) (m₁ m₂ : ℤ) :
    jacobiDupParity a (m₁ + m₂ + jacobiDupCarry1 a d) (m₁ - m₂ + jacobiDupCarry2 a d) = d := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl
  · have hp : (m₁ + m₂ + (m₁ - m₂)) % 2 = 0 := by omega
    dsimp only [jacobiDupParity, jacobiDupCarry1, jacobiDupCarry2]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, neg_zero, zero_mul, add_zero, hp, ↓reduceIte]
  · have hp : (m₁ + m₂ + 1 + (m₁ - m₂)) % 2 ≠ 0 := by omega
    simp [jacobiDupParity, jacobiDupCarry1, jacobiDupCarry2, h1, hp]
  · have hp : (m₁ + m₂ + (m₁ - m₂ + -1)) % 2 ≠ 0 := by omega
    simp [jacobiDupParity, jacobiDupCarry1, jacobiDupCarry2, h1, hp, h11]
  · have hp : (m₁ + m₂ + (m₁ - m₂)) % 2 = 0 := by omega
    dsimp only [jacobiDupParity, jacobiDupCarry1, jacobiDupCarry2]
    simp only [h1, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, hp, ↓reduceIte]

private def jacobiDupEquiv (a : ZMod 2) : ZMod 2 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun r :=
    (r.2.1 + r.2.2 + jacobiDupCarry1 a r.1, r.2.1 - r.2.2 + jacobiDupCarry2 a r.1)
  invFun p :=
    let d := jacobiDupParity a p.1 p.2
    (d,
      (p.1 - jacobiDupCarry1 a d + (p.2 - jacobiDupCarry2 a d)) / 2,
      (p.1 - jacobiDupCarry1 a d - (p.2 - jacobiDupCarry2 a d)) / 2)
  left_inv r := by
    rcases r with ⟨d, ⟨m₁, m₂⟩⟩
    have hd := jacobiDupParity_toFun a d m₁ m₂
    refine Prod.ext hd (Prod.ext ?_ ?_) <;> (dsimp only; rw [hd]; omega)
  right_inv p := by
    rcases p with ⟨n₁, n₂⟩
    have h1 : (1 : ZMod 2).val = 1 := rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      by_cases hp : (n₁ + n₂) % 2 = 0 <;>
      (dsimp only;
        simp only [jacobiDupParity, hp, ↓reduceIte, zero_add, h11, jacobiDupCarry1, jacobiDupCarry2,
          ZMod.val_zero, h1, Nat.cast_zero, Nat.cast_one];
        refine Prod.ext (by omega) (by omega))

private lemma jacobiDupEquiv_coords (a d : ZMod 2) (m₁ m₂ : ℤ) :
    (((jacobiDupEquiv a (d, (m₁, m₂))).1 : ℂ) + halfIntBit a =
        ((m₁ : ℂ) + halfIntBit d) + ((m₂ : ℂ) + halfIntBit (d + a))) ∧
      (((jacobiDupEquiv a (d, (m₁, m₂))).2 : ℂ) + halfIntBit a =
        ((m₁ : ℂ) + halfIntBit d) - ((m₂ : ℂ) + halfIntBit (d + a))) := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
    (simp only [jacobiDupEquiv, Equiv.coe_fn_mk, jacobiDupCarry1, jacobiDupCarry2, ZMod.val_zero,
      h1, Nat.cast_zero, Nat.cast_one, zero_add, add_zero, h11, halfIntBit_zero, halfIntBit_one];
      constructor <;> (push_cast; ring))

private lemma exp_four_pi_I_mul_halfIntBit (d b : ZMod 2) (m₁ : ℤ) :
    Complex.exp (4 * ↑Real.pi * Complex.I * ((m₁ : ℂ) + halfIntBit d) * halfIntBit b) =
      zmod2Sign ℂ (d * b) := by
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [halfIntBit_zero, zmod2Sign_zero]
  · simp only [halfIntBit_zero, halfIntBit_one, add_zero, zero_mul, zmod2Sign_zero]
    rw [show 4 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (1 / 2) =
      (m₁ : ℂ) * (2 * ↑Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  · simp [halfIntBit_zero, zmod2Sign_zero]
  · simp only [halfIntBit_one, mul_one, zmod2Sign_one]
    rw [show 4 * (Real.pi : ℂ) * Complex.I * ((m₁ : ℂ) + 1 / 2) * (1 / 2) =
      (m₁ : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private lemma jacobiThetaCharTerm_mul_same_eq (a b d : ZMod 2) (z₁ z₂ τ : ℂ) (m₁ m₂ : ℤ) :
    jacobiThetaCharTerm a b z₁ τ (jacobiDupEquiv a (d, (m₁, m₂))).1 *
      jacobiThetaCharTerm a b z₂ τ (jacobiDupEquiv a (d, (m₁, m₂))).2 =
    zmod2Sign ℂ (d * b) *
      (jacobiThetaCharTerm d 0 (z₁ + z₂) (2 * τ) m₁ *
        jacobiThetaCharTerm (d + a) 0 (z₁ - z₂) (2 * τ) m₂) := by
  obtain ⟨hc1, hc2⟩ := jacobiDupEquiv_coords a d m₁ m₂
  simp only [jacobiThetaCharTerm_apply, hc1, hc2, halfIntBit_zero, add_zero]
  rw [← exp_four_pi_I_mul_halfIntBit d b m₁, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1; ring

private lemma jacobiThetaChar_mul_same {τ : ℂ} (hτ : 0 < τ.im)
    (a b : ZMod 2) (z₁ z₂ : ℂ) :
    jacobiThetaChar a b z₁ τ * jacobiThetaChar a b z₂ τ =
      jacobiThetaChar 0 0 (z₁ + z₂) (2 * τ) * jacobiThetaChar a 0 (z₁ - z₂) (2 * τ) +
        zmod2Sign ℂ b *
          (jacobiThetaChar 1 0 (z₁ + z₂) (2 * τ) *
            jacobiThetaChar (1 + a) 0 (z₁ - z₂) (2 * τ)) := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos zero_lt_two hτ
  rw [jacobiThetaChar_def, jacobiThetaChar_def,
    tsum_mul_tsum_reindex_fintype (summable_norm_jacobiThetaCharTerm hτ a b z₁)
      (summable_norm_jacobiThetaCharTerm hτ a b z₂) (jacobiDupEquiv a),
    sum_zmod2]
  have hfiber : ∀ d : ZMod 2,
      (∑' q : ℤ × ℤ,
          jacobiThetaCharTerm a b z₁ τ (jacobiDupEquiv a (d, q)).1 *
            jacobiThetaCharTerm a b z₂ τ (jacobiDupEquiv a (d, q)).2) =
        zmod2Sign ℂ (d * b) *
          (jacobiThetaChar d 0 (z₁ + z₂) (2 * τ) *
            jacobiThetaChar (d + a) 0 (z₁ - z₂) (2 * τ)) := by
    intro d
    have hcongr :
        (∑' q : ℤ × ℤ,
            jacobiThetaCharTerm a b z₁ τ (jacobiDupEquiv a (d, q)).1 *
              jacobiThetaCharTerm a b z₂ τ (jacobiDupEquiv a (d, q)).2) =
          ∑' q : ℤ × ℤ,
            zmod2Sign ℂ (d * b) *
              (jacobiThetaCharTerm d 0 (z₁ + z₂) (2 * τ) q.1 *
                jacobiThetaCharTerm (d + a) 0 (z₁ - z₂) (2 * τ) q.2) :=
      tsum_congr fun ⟨m₁, m₂⟩ ↦ jacobiThetaCharTerm_mul_same_eq a b d z₁ z₂ τ m₁ m₂
    rw [hcongr, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm
      (summable_norm_jacobiThetaCharTerm h2τ d 0 (z₁ + z₂))
      (summable_norm_jacobiThetaCharTerm h2τ (d + a) 0 (z₁ - z₂)),
      ← jacobiThetaChar_def, ← jacobiThetaChar_def]
  rw [hfiber 0, hfiber 1]
  simp only [zero_mul, one_mul, zmod2Sign_zero, zero_add]

/-- Classical four-variable Riemann quartic theta relation for Jacobi theta functions:
for `0 < τ.im` and `x, y, u, v ∈ ℂ`, setting `(x', y', u', v') = T_0 (x, y, u, v)`,
`2 ϑ₀₀(x') ϑ₀₀(y') ϑ₀₀(u') ϑ₀₀(v') = ∑_{a,b ∈ {0,1}} ϑ_{ab}(x) ϑ_{ab}(y) ϑ_{ab}(u) ϑ_{ab}(v)`. -/
theorem two_mul_jacobiThetaChar_zero_zero_quartic {τ : ℂ} (hτ : 0 < τ.im) (x y u v : ℂ) :
    2 * (jacobiThetaChar 0 0 ((x + y + u + v) / 2) τ *
          jacobiThetaChar 0 0 ((x - y + u - v) / 2) τ *
          jacobiThetaChar 0 0 ((x + y - u - v) / 2) τ *
          jacobiThetaChar 0 0 ((x - y - u + v) / 2) τ) =
      jacobiThetaChar 0 0 x τ * jacobiThetaChar 0 0 y τ *
        jacobiThetaChar 0 0 u τ * jacobiThetaChar 0 0 v τ +
      jacobiThetaChar 1 0 x τ * jacobiThetaChar 1 0 y τ *
        jacobiThetaChar 1 0 u τ * jacobiThetaChar 1 0 v τ +
      jacobiThetaChar 0 1 x τ * jacobiThetaChar 0 1 y τ *
        jacobiThetaChar 0 1 u τ * jacobiThetaChar 0 1 v τ +
      jacobiThetaChar 1 1 x τ * jacobiThetaChar 1 1 y τ *
        jacobiThetaChar 1 1 u τ * jacobiThetaChar 1 1 v τ := by
  set x' : ℂ := (x + y + u + v) / 2
  set y' : ℂ := (x - y + u - v) / 2
  set u' : ℂ := (x + y - u - v) / 2
  set v' : ℂ := (x - y - u + v) / 2
  have hlhs1 := jacobiThetaChar_mul_same hτ 0 0 x' u'
  rw [show x' + u' = x + y by dsimp only [x', u']; ring,
    show x' - u' = u + v by dsimp only [x', u']; ring,
    add_zero, zmod2Sign_zero, one_mul] at hlhs1
  have hlhs2 := jacobiThetaChar_mul_same hτ 0 0 y' v'
  rw [show y' + v' = x - y by dsimp only [y', v']; ring,
    show y' - v' = u - v by dsimp only [y', v']; ring,
    add_zero, zmod2Sign_zero, one_mul] at hlhs2
  have h00_xy := jacobiThetaChar_mul_same hτ 0 0 x y
  have h00_uv := jacobiThetaChar_mul_same hτ 0 0 u v
  have h10_xy := jacobiThetaChar_mul_same hτ 1 0 x y
  have h10_uv := jacobiThetaChar_mul_same hτ 1 0 u v
  have h01_xy := jacobiThetaChar_mul_same hτ 0 1 x y
  have h01_uv := jacobiThetaChar_mul_same hτ 0 1 u v
  have h11_xy := jacobiThetaChar_mul_same hτ 1 1 x y
  have h11_uv := jacobiThetaChar_mul_same hτ 1 1 u v
  simp only [add_zero, show (1 : ZMod 2) + 1 = 0 from rfl, zmod2Sign_zero, zmod2Sign_one,
    one_mul, neg_one_mul] at h00_xy h00_uv h10_xy h10_uv h01_xy h01_uv h11_xy h11_uv
  set A₀ := jacobiThetaChar 0 0 (x + y) (2 * τ)
  set A₁ := jacobiThetaChar 1 0 (x + y) (2 * τ)
  set B₀ := jacobiThetaChar 0 0 (x - y) (2 * τ)
  set B₁ := jacobiThetaChar 1 0 (x - y) (2 * τ)
  linear_combination
    2 * (jacobiThetaChar 0 0 y' τ * jacobiThetaChar 0 0 v' τ) * hlhs1 +
    2 * (A₀ * jacobiThetaChar 0 0 (u + v) (2 * τ) + A₁ * jacobiThetaChar 1 0 (u + v) (2 * τ)) *
      hlhs2 -
    jacobiThetaChar 0 0 u τ * jacobiThetaChar 0 0 v τ * h00_xy - (A₀ * B₀ + A₁ * B₁) * h00_uv -
    jacobiThetaChar 1 0 u τ * jacobiThetaChar 1 0 v τ * h10_xy - (A₀ * B₁ + A₁ * B₀) * h10_uv -
    jacobiThetaChar 0 1 u τ * jacobiThetaChar 0 1 v τ * h01_xy - (A₀ * B₀ - A₁ * B₁) * h01_uv -
    jacobiThetaChar 1 1 u τ * jacobiThetaChar 1 1 v τ * h11_xy - (A₀ * B₁ - A₁ * B₀) * h11_uv

/-- Matrix-product form of the classical Riemann quartic theta relation via `riemannOrthogonalT0`:
for `0 < τ.im` and `w : Fin 4 → ℂ`,
`2 * ∏ j, ϑ₀₀((T_0 w)_j, τ) = ∑_{a, b ∈ ZMod 2} ∏ j, ϑ_{ab}(w_j, τ)`. -/
theorem two_mul_prod_jacobiThetaChar_riemannOrthogonalT0 {τ : ℂ} (hτ : 0 < τ.im)
    (w : Fin 4 → ℂ) :
    2 * ∏ j : Fin 4, jacobiThetaChar 0 0 (riemannOrthogonalT0.mulVec w j) τ =
      ∑ ab : ZMod 2 × ZMod 2, ∏ j : Fin 4, jacobiThetaChar ab.1 ab.2 (w j) τ := by
  have hw : w = ![w 0, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hw, riemannOrthogonalT0_mulVec_four]
  simp only [Fin.prod_univ_four, Fintype.sum_prod_type, sum_zmod2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination two_mul_jacobiThetaChar_zero_zero_quartic hτ (w 0) (w 1) (w 2) (w 3)

/-- Jacobi's four-power theta identity: for `0 < τ.im`, `ϑ₀₀(τ)^4 = ϑ₁₀(τ)^4 + ϑ₀₁(τ)^4`. -/
theorem jacobiThetaNull_zero_zero_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaNull 0 0 τ ^ 4 = jacobiThetaNull 1 0 τ ^ 4 + jacobiThetaNull 0 1 τ ^ 4 := by
  have h := two_mul_jacobiThetaChar_zero_zero_quartic hτ 0 0 0 0
  simp only [add_zero, sub_zero, zero_div, jacobiThetaChar_zero_left, jacobiThetaNull_one_one,
    mul_zero] at h
  linear_combination h

end RiemannQuarticAndJacobi

/-! ### 3. Genus-$g$ Classical Riemann Theta Relations -/

section GenusGRiemannQuad

/-- Series formula for the genus-$g$ Riemann theta constant `ϑ(Ω) = riemannTheta g Ω 0`:
`riemannTheta g Ω 0 = ∑' n : Fin g → ℤ, exp(π i {}^t n Ω n)`. -/
theorem riemannTheta_zero_eq_tsum (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    riemannTheta g Ω 0 =
      ∑' n : Fin g → ℤ,
        Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ))) := by
  rw [riemannTheta_def]
  exact tsum_congr fun n ↦ by simp [riemannThetaTerm_apply]

/-- Series expansion of the genus-$g$ Riemann theta function with rational characteristics
`a, b : Fin g → ℚ` for `Ω` in the Siegel upper half-space. -/
theorem thetaChar_riemannTheta_rat_eq_tsum (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a b : Fin g → ℚ) (z : Fin g → ℂ) :
    thetaChar g Ω (riemannTheta g Ω) (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ)) z =
      ∑' n : Fin g → ℤ,
        Complex.exp
          (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ) + (a i : ℂ)) +
            2 * ↑Real.pi * Complex.I *
              complexDot g (fun i ↦ (n i : ℂ) + (a i : ℂ)) (z + fun i ↦ (b i : ℂ))) :=
  thetaChar_riemannTheta_eq_tsum g hΩ (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ)) z

private lemma jacobiDupCarry1_zero (d : ZMod 2) : jacobiDupCarry1 0 d = (d.val : ℤ) := by
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;> rfl

private def riemannQuadLatticeEquiv (g : ℕ) :
    (Fin g → ZMod 2) × ((Fin g → ℤ) × (Fin g → ℤ)) ≃ (Fin g → ℤ) × (Fin g → ℤ) where
  toFun r := (fun i ↦ (jacobiDupEquiv 0 (r.1 i, (r.2.1 i, r.2.2 i))).1,
    fun i ↦ (jacobiDupEquiv 0 (r.1 i, (r.2.1 i, r.2.2 i))).2)
  invFun p := (fun i ↦ ((jacobiDupEquiv 0).symm (p.1 i, p.2 i)).1,
    (fun i ↦ ((jacobiDupEquiv 0).symm (p.1 i, p.2 i)).2.1,
     fun i ↦ ((jacobiDupEquiv 0).symm (p.1 i, p.2 i)).2.2))
  left_inv r := by
    have h := fun i ↦ (jacobiDupEquiv 0).left_inv (r.1 i, (r.2.1 i, r.2.2 i))
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst (h i))
      (Prod.ext (funext fun i ↦ congrArg (·.2.1) (h i)) (funext fun i ↦ congrArg (·.2.2) (h i)))
  right_inv p := by
    have h := fun i ↦ (jacobiDupEquiv 0).right_inv (p.1 i, p.2 i)
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst (h i)) (funext fun i ↦ congrArg Prod.snd (h i))

private noncomputable def riemannQuadNullTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ) + a i))

private lemma thetaChar_riemannTheta_zero_zero_eq_tsum_nullTerm (g : ℕ)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Matrix.IsSiegelUpperHalf Ω) (a : Fin g → ℂ) :
    thetaChar g Ω (riemannTheta g Ω) a 0 0 = ∑' n, riemannQuadNullTerm g Ω a n := by
  rw [thetaChar_riemannTheta_eq_tsum g hΩ a 0 0]
  exact tsum_congr fun _ ↦ by simp [riemannQuadNullTerm]

private lemma summable_norm_riemannQuadNullTerm (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a : Fin g → ℂ) :
    Summable (fun n : Fin g → ℤ ↦ ‖riemannQuadNullTerm g Ω a n‖) := by
  refine ((summable_norm_riemannThetaTerm g hΩ (latticePoint g Ω a 0)).mul_left
    ‖Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω a)‖).congr fun n ↦ ?_
  have heq : riemannQuadNullTerm g Ω a n =
      Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω a) *
        riemannThetaTerm g Ω (latticePoint g Ω a 0) n := by
    simp only [riemannQuadNullTerm, riemannThetaTerm_apply, ← Complex.exp_add]
    congr 1
    have hlat : latticePoint g Ω a 0 = Ω.mulVec a := by ext i; simp [latticePoint_apply]
    rw [show (fun i ↦ (n i : ℂ) + a i) = (fun i ↦ (n i : ℂ)) + a from rfl,
      quadOmega_add g hΩ.isSymm _ a, hlat, ← bilinOmega_apply]
    ring
  rw [heq, norm_mul]

private lemma quadOmega_parallelogram_local (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Ω.IsSymm) (u v : Fin g → ℂ) :
    quadOmega g Ω (u + v) + quadOmega g Ω (u - v) =
      quadOmega g ((2 : ℂ) • Ω) u + quadOmega g ((2 : ℂ) • Ω) v := by
  rw [sub_eq_add_neg u v, quadOmega_add g hΩ u v, quadOmega_add g hΩ u (-v)]
  have hbil : bilinOmega g Ω u (-v) = -bilinOmega g Ω u v := by
    simp [bilinOmega_apply, complexDot_apply, Matrix.mulVec_neg]
  have hquad_neg : quadOmega g Ω (-v) = quadOmega g Ω v := by
    simp [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.mulVec_neg]
  have h2 : ∀ w : Fin g → ℂ, quadOmega g ((2 : ℂ) • Ω) w = 2 * quadOmega g Ω w := fun w ↦ by
    simp only [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hbil, hquad_neg, h2 u, h2 v]; ring

/-- Genus-$g$ classical Riemann quadratic theta relation at `(b, z) = (0, 0)`:
for `Ω` in the Siegel upper half-space and arbitrary characteristics `a₁, a₂ : Fin g → ℂ`,
`θ[a₁; 0](0, Ω) * θ[a₂; 0](0, Ω) =
  ∑ d : Fin g → ZMod 2, θ[(d + a₁ + a₂)/2; 0](0, 2Ω) * θ[(d + a₁ - a₂)/2; 0](0, 2Ω)`. -/
theorem thetaChar_riemannTheta_mul_zero_right (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a₁ a₂ : Fin g → ℂ) :
    thetaChar g Ω (riemannTheta g Ω) a₁ 0 0 *
        thetaChar g Ω (riemannTheta g Ω) a₂ 0 0 =
      ∑ d : Fin g → ZMod 2,
        thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
          (fun i ↦ (((d i).val : ℂ) + a₁ i + a₂ i) / 2) 0 0 *
        thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
          (fun i ↦ (((d i).val : ℂ) + a₁ i - a₂ i) / 2) 0 0 := by
  have h2Ω := isSiegelUpperHalf_two_smul g hΩ
  rw [thetaChar_riemannTheta_zero_zero_eq_tsum_nullTerm g hΩ a₁,
    thetaChar_riemannTheta_zero_zero_eq_tsum_nullTerm g hΩ a₂,
    tsum_mul_tsum_reindex_fintype (summable_norm_riemannQuadNullTerm g hΩ a₁)
      (summable_norm_riemannQuadNullTerm g hΩ a₂) (riemannQuadLatticeEquiv g)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  set c₁ : Fin g → ℂ := fun i ↦ (((d i).val : ℂ) + a₁ i + a₂ i) / 2
  set c₂ : Fin g → ℂ := fun i ↦ (((d i).val : ℂ) + a₁ i - a₂ i) / 2
  have hcongr :
      (∑' q : (Fin g → ℤ) × (Fin g → ℤ),
          riemannQuadNullTerm g Ω a₁ (riemannQuadLatticeEquiv g (d, q)).1 *
            riemannQuadNullTerm g Ω a₂ (riemannQuadLatticeEquiv g (d, q)).2) =
        ∑' q : (Fin g → ℤ) × (Fin g → ℤ),
          riemannQuadNullTerm g ((2 : ℂ) • Ω) c₁ q.1 *
            riemannQuadNullTerm g ((2 : ℂ) • Ω) c₂ q.2 := by
    refine tsum_congr fun ⟨m₁, m₂⟩ ↦ ?_
    let u : Fin g → ℂ := fun i ↦ (m₁ i : ℂ) + c₁ i
    let v : Fin g → ℂ := fun i ↦ (m₂ i : ℂ) + c₂ i
    have huv_add : u + v =
        fun i ↦ ((riemannQuadLatticeEquiv g (d, (m₁, m₂))).1 i : ℂ) + a₁ i := by
      ext i
      simp only [u, v, c₁, c₂, riemannQuadLatticeEquiv, jacobiDupEquiv, Equiv.coe_fn_mk,
        jacobiDupCarry1_zero, Pi.add_apply]
      push_cast; ring
    have huv_sub : u - v =
        fun i ↦ ((riemannQuadLatticeEquiv g (d, (m₁, m₂))).2 i : ℂ) + a₂ i := by
      ext i
      simp only [u, v, c₁, c₂, riemannQuadLatticeEquiv, jacobiDupEquiv, Equiv.coe_fn_mk,
        jacobiDupCarry2, ZMod.val_zero, Nat.cast_zero, neg_zero, zero_mul, add_zero, Pi.sub_apply]
      push_cast; ring
    dsimp only [riemannQuadNullTerm]
    rw [← huv_add, ← huv_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (Real.pi : ℂ) * Complex.I * quadOmega_parallelogram_local g hΩ.isSymm u v
  rw [hcongr,
    ← tsum_mul_tsum_of_summable_norm (summable_norm_riemannQuadNullTerm g h2Ω c₁)
      (summable_norm_riemannQuadNullTerm g h2Ω c₂),
    ← thetaChar_riemannTheta_zero_zero_eq_tsum_nullTerm g h2Ω c₁,
    ← thetaChar_riemannTheta_zero_zero_eq_tsum_nullTerm g h2Ω c₂]

/-- Rational-characteristic specialization of the genus-$g$ Riemann quadratic theta relation
`thetaChar_riemannTheta_mul_zero_right`. -/
theorem thetaChar_riemannTheta_mul_zero_right_rat (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a₁ a₂ : Fin g → ℚ) :
    thetaChar g Ω (riemannTheta g Ω) (fun i ↦ (a₁ i : ℂ)) 0 0 *
        thetaChar g Ω (riemannTheta g Ω) (fun i ↦ (a₂ i : ℂ)) 0 0 =
      ∑ d : Fin g → ZMod 2,
        thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
          (fun i ↦ (((((d i).val : ℚ) + a₁ i + a₂ i) / 2 : ℚ) : ℂ)) 0 0 *
        thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
          (fun i ↦ (((((d i).val : ℚ) + a₁ i - a₂ i) / 2 : ℚ) : ℂ)) 0 0 := by
  rw [thetaChar_riemannTheta_mul_zero_right g hΩ (fun i ↦ (a₁ i : ℂ)) (fun i ↦ (a₂ i : ℂ))]
  exact Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl

end GenusGRiemannQuad

/-! ### 4. Jacobi Half-Angle, Gauss Double Formulas, and Distinctness Witness -/

section HalfDoubleAndWitnesses

/-- First Jacobi half-angle formula: for `0 < τ.im`,
`ϑ₀₀(τ)^2 = ϑ₀₀(2τ)^2 + ϑ₁₀(2τ)^2`. -/
theorem jacobiThetaNull_zero_zero_sq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaNull 0 0 τ ^ 2 =
      jacobiThetaNull 0 0 (2 * τ) ^ 2 + jacobiThetaNull 1 0 (2 * τ) ^ 2 := by
  have h := jacobiThetaChar_mul_same hτ 0 0 0 0
  simp only [add_zero, sub_zero, zmod2Sign_zero, one_mul, jacobiThetaChar_zero_left] at h
  linear_combination h

/-- Second Jacobi half-angle formula: for `0 < τ.im`,
`ϑ₁₀(τ)^2 = 2 * ϑ₀₀(2τ) * ϑ₁₀(2τ)`. -/
theorem jacobiThetaNull_one_zero_sq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaNull 1 0 τ ^ 2 =
      2 * jacobiThetaNull 0 0 (2 * τ) * jacobiThetaNull 1 0 (2 * τ) := by
  have h := jacobiThetaChar_mul_same hτ 1 0 0 0
  simp only [add_zero, sub_zero, show (1 : ZMod 2) + 1 = 0 from rfl, zmod2Sign_zero, one_mul,
    jacobiThetaChar_zero_left] at h
  linear_combination h

/-- First Gauss double formula: for `0 < τ.im`,
`ϑ₀₀(2τ)^2 = (ϑ₀₀(τ)^2 + ϑ₀₁(τ)^2) / 2`. -/
theorem jacobiThetaNull_zero_zero_two_mul_sq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaNull 0 0 (2 * τ) ^ 2 =
      (jacobiThetaNull 0 0 τ ^ 2 + jacobiThetaNull 0 1 τ ^ 2) / 2 := by
  have h00 := jacobiThetaChar_mul_same hτ 0 0 0 0
  have h01 := jacobiThetaChar_mul_same hτ 0 1 0 0
  simp only [add_zero, sub_zero, zmod2Sign_zero, zmod2Sign_one, one_mul, neg_one_mul,
    jacobiThetaChar_zero_left] at h00 h01
  linear_combination -(h00 + h01) / 2

private def swapOddSecondEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.1, -1 - q.2)
  invFun q := (q.1, -1 - q.2)
  left_inv q := by refine Prod.ext rfl ?_; dsimp only; omega
  right_inv q := by refine Prod.ext rfl ?_; dsimp only; omega

/-- Second Gauss double formula: for `0 < τ.im`, `ϑ₀₁(2τ)^2 = ϑ₀₀(τ) * ϑ₀₁(τ)`. -/
theorem jacobiThetaNull_zero_one_two_mul_sq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaNull 0 1 (2 * τ) ^ 2 =
      jacobiThetaNull 0 0 τ * jacobiThetaNull 0 1 τ := by
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos zero_lt_two hτ
  symm
  rw [jacobiThetaNull_def, jacobiThetaNull_def, jacobiThetaChar_def, jacobiThetaChar_def,
    tsum_mul_tsum_reindex_fintype (summable_norm_jacobiThetaCharTerm hτ 0 0 0)
      (summable_norm_jacobiThetaCharTerm hτ 0 1 0) (jacobiDupEquiv 0),
    sum_zmod2]
  have heven :
      (∑' q : ℤ × ℤ,
          jacobiThetaCharTerm 0 0 0 τ (jacobiDupEquiv 0 (0, q)).1 *
            jacobiThetaCharTerm 0 1 0 τ (jacobiDupEquiv 0 (0, q)).2) =
        jacobiThetaNull 0 1 (2 * τ) ^ 2 := by
    have hcongr :
        (∑' q : ℤ × ℤ,
            jacobiThetaCharTerm 0 0 0 τ (jacobiDupEquiv 0 (0, q)).1 *
              jacobiThetaCharTerm 0 1 0 τ (jacobiDupEquiv 0 (0, q)).2) =
          ∑' q : ℤ × ℤ,
            jacobiThetaCharTerm 0 1 0 (2 * τ) q.1 * jacobiThetaCharTerm 0 1 0 (2 * τ) q.2 := by
      refine tsum_congr fun ⟨m₁, m₂⟩ ↦ ?_
      simp only [jacobiDupEquiv, Equiv.coe_fn_mk, jacobiDupCarry1, jacobiDupCarry2, ZMod.val_zero,
        Nat.cast_zero, mul_zero, neg_zero, zero_mul, add_zero, jacobiThetaCharTerm_apply,
        halfIntBit_zero, halfIntBit_one, zero_add, ← Complex.exp_add]
      have hexp :
          ↑Real.pi * Complex.I * ((m₁ + m₂ : ℤ) : ℂ) ^ 2 * τ +
            (↑Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) ^ 2 * τ +
              2 * ↑Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) * (1 / 2)) =
          ((↑Real.pi * Complex.I * (m₁ : ℂ) ^ 2 * (2 * τ) +
              2 * ↑Real.pi * Complex.I * (m₁ : ℂ) * (1 / 2)) +
            (↑Real.pi * Complex.I * (m₂ : ℂ) ^ 2 * (2 * τ) +
              2 * ↑Real.pi * Complex.I * (m₂ : ℂ) * (1 / 2))) +
            ((-m₂ : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hcongr,
      ← tsum_mul_tsum_of_summable_norm (summable_norm_jacobiThetaCharTerm h2τ 0 1 0)
        (summable_norm_jacobiThetaCharTerm h2τ 0 1 0),
      ← jacobiThetaChar_def, jacobiThetaChar_zero_left, sq]
  let G : ℤ × ℤ → ℂ := fun q ↦
    jacobiThetaCharTerm 0 0 0 τ (jacobiDupEquiv 0 (1, q)).1 *
      jacobiThetaCharTerm 0 1 0 τ (jacobiDupEquiv 0 (1, q)).2
  have hneg_term : ∀ q : ℤ × ℤ, G (swapOddSecondEquiv q) = -G q := by
    rintro ⟨m₁, m₂⟩
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp only [G, swapOddSecondEquiv, jacobiDupEquiv, Equiv.coe_fn_mk, jacobiDupCarry1,
      jacobiDupCarry2, ZMod.val_zero, h1, Nat.cast_zero, Nat.cast_one, sub_zero, one_mul,
      neg_zero, zero_mul, add_zero, jacobiThetaCharTerm_apply, halfIntBit_zero, halfIntBit_one,
      zero_add, mul_zero, ← Complex.exp_add]
    set E : ℂ := ↑Real.pi * Complex.I * ((m₁ + m₂ + 1 : ℤ) : ℂ) ^ 2 * τ +
      (↑Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) ^ 2 * τ +
        2 * ↑Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) * (1 / 2))
    have hexp :
        ↑Real.pi * Complex.I * ((m₁ + (-1 - m₂) + 1 : ℤ) : ℂ) ^ 2 * τ +
          (↑Real.pi * Complex.I * ((m₁ - (-1 - m₂) : ℤ) : ℂ) ^ 2 * τ +
            2 * ↑Real.pi * Complex.I * ((m₁ - (-1 - m₂) : ℤ) : ℂ) * (1 / 2)) =
        E + ((m₂ : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I) := by
      dsimp only [E]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_add ((m₂ : ℂ) * _),
      Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring
  have hself : (∑' q : ℤ × ℤ, G q) = -(∑' q : ℤ × ℤ, G q) := by
    conv_lhs => rw [← swapOddSecondEquiv.tsum_eq]
    rw [tsum_congr hneg_term, tsum_neg]
  have hodd : (∑' q : ℤ × ℤ, G q) = 0 := by linear_combination hself / 2
  rw [heven, hodd, add_zero]

private lemma exp_neg_three_halves_le : Real.exp (-3 / 2) ≤ 8 / 27 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : (9 / 4 : ℝ) ≤ Real.exp (1 / 2) ^ 2 := by nlinarith
  have h2 : Real.exp (3 / 2) = Real.exp (1 / 2) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (27 / 8 : ℝ) ≤ Real.exp (3 / 2) := by rw [h2]; nlinarith [Real.exp_nonneg (1 / 2)]
  have hprod : Real.exp (-3 / 2) * Real.exp (3 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-3 / 2), h3, hprod]

private lemma jacobiThetaNull_zero_right_ofReal_mul_I_ne_zero (a : ZMod 2) {y : ℝ}
    (hy : 0 < y) :
    jacobiThetaNull a 0 ((y : ℂ) * Complex.I) ≠ 0 := by
  have hτ : 0 < ((y : ℂ) * Complex.I).im := by simpa using hy
  let f : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * y * ((n : ℝ) + (a.val : ℝ) / 2) ^ 2)
  have hterm : ∀ n : ℤ, jacobiThetaCharTerm a 0 0 ((y : ℂ) * Complex.I) n = (f n : ℂ) := by
    intro n
    simp only [jacobiThetaCharTerm_apply, halfIntBit_def, ZMod.val_zero, Nat.cast_zero, zero_div,
      add_zero, mul_zero, Complex.ofReal_exp, f]
    congr 1
    rw [show (Real.pi : ℂ) * Complex.I * ((n : ℂ) + (a.val : ℂ) / 2) ^ 2 * ((y : ℂ) * Complex.I) =
      (Real.pi : ℂ) * (y : ℂ) * ((n : ℂ) + (a.val : ℂ) / 2) ^ 2 * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]
    push_cast; ring
  have hsum : Summable f :=
    (Complex.reCLM.summable ((summable_jacobiThetaCharTerm hτ a 0 0).congr hterm)).congr
      fun _ ↦ by simp
  rw [jacobiThetaNull_def, jacobiThetaChar_def, tsum_congr hterm, ← Complex.ofReal_tsum]
  have hle := hsum.le_tsum (0 : ℤ) (fun _ _ ↦ Real.exp_nonneg _)
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hle))

/-- On the positive imaginary axis `τ = y * i` (`0 < y`), `jacobiThetaNull 0 0 (y * i) ≠ 0`. -/
theorem jacobiThetaNull_zero_zero_ofReal_mul_I_ne_zero {y : ℝ} (hy : 0 < y) :
    jacobiThetaNull 0 0 ((y : ℂ) * Complex.I) ≠ 0 :=
  jacobiThetaNull_zero_right_ofReal_mul_I_ne_zero 0 hy

/-- On the positive imaginary axis `τ = y * i` (`0 < y`), `jacobiThetaNull 1 0 (y * i) ≠ 0`. -/
theorem jacobiThetaNull_one_zero_ofReal_mul_I_ne_zero {y : ℝ} (hy : 0 < y) :
    jacobiThetaNull 1 0 ((y : ℂ) * Complex.I) ≠ 0 :=
  jacobiThetaNull_zero_right_ofReal_mul_I_ne_zero 1 hy

private lemma norm_jacobiThetaCharTerm_two_I (a b : ZMod 2) (n : ℤ) :
    ‖jacobiThetaCharTerm a b 0 (2 * Complex.I) n‖ =
      Real.exp (-2 * Real.pi * ((n : ℝ) + (a.val : ℝ) / 2) ^ 2) := by
  rw [jacobiThetaCharTerm_apply, Complex.norm_exp]
  congr 1
  simp only [halfIntBit_def, zero_add]
  set u : ℝ := (n : ℝ) + (a.val : ℝ) / 2
  set v : ℝ := (b.val : ℝ) / 2
  have hsplit :
      (Real.pi : ℂ) * Complex.I * ((n : ℂ) + (a.val : ℂ) / 2) ^ 2 * (2 * Complex.I) +
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + (a.val : ℂ) / 2) * ((b.val : ℂ) / 2) =
      ((-2 * Real.pi * u ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * u * v : ℝ) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I * ((n : ℂ) + (a.val : ℂ) / 2) ^ 2 * (2 * Complex.I) +
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + (a.val : ℂ) / 2) * ((b.val : ℂ) / 2) =
      2 * (Real.pi : ℂ) * ((n : ℂ) + (a.val : ℂ) / 2) ^ 2 * (Complex.I * Complex.I) +
        2 * (Real.pi : ℂ) * ((n : ℂ) + (a.val : ℂ) / 2) * ((b.val : ℂ) / 2) * Complex.I by ring,
      Complex.I_mul_I]
    dsimp only [u, v]; push_cast; ring
  rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma norm_jacobiThetaNull_one_zero_two_I_le :
    ‖jacobiThetaNull 1 0 (2 * Complex.I)‖ ≤ 16 / 19 := by
  have h2I : 0 < (2 * Complex.I).im := by simp
  have hs := summable_norm_jacobiThetaCharTerm h2I 1 0 0
  set q : ℝ := Real.exp (-3 / 2)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq_le : q ≤ 8 / 27 := exp_neg_three_halves_le
  have hq1 : q < 1 := by linarith
  have h1val : (1 : ZMod 2).val = 1 := rfl
  have hpair_le : ∀ k : ℕ,
      ‖jacobiThetaCharTerm 1 0 0 (2 * Complex.I) k‖ +
        ‖jacobiThetaCharTerm 1 0 0 (2 * Complex.I) (-(k + 1 : ℤ))‖ ≤
        (2 * q) * q ^ k := by
    intro k
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpow : q * q ^ k = Real.exp (-3 / 2 - (3 / 2) * (k : ℝ)) := by
      dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq : (k : ℝ) + 1 / 4 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have hb1 : ‖jacobiThetaCharTerm 1 0 0 (2 * Complex.I) k‖ ≤ q * q ^ k := by
      rw [norm_jacobiThetaCharTerm_two_I, h1val, Nat.cast_one, hpow]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have hb2 : ‖jacobiThetaCharTerm 1 0 0 (2 * Complex.I) (-(k + 1 : ℤ))‖ ≤ q * q ^ k := by
      rw [norm_jacobiThetaCharTerm_two_I, h1val, Nat.cast_one, hpow]
      have hnsq : (((-(k + 1 : ℤ) : ℤ) : ℝ) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 := by
        push_cast; ring
      exact Real.exp_le_exp.mpr (by rw [hnsq]; nlinarith)
    linarith
  have hgeom : Summable (fun k : ℕ ↦ (2 * q) * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (2 * q)
  calc
    ‖jacobiThetaNull 1 0 (2 * Complex.I)‖
      ≤ ∑' n : ℤ, ‖jacobiThetaCharTerm 1 0 0 (2 * Complex.I) n‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' k : ℕ, (‖jacobiThetaCharTerm 1 0 0 (2 * Complex.I) k‖ +
          ‖jacobiThetaCharTerm 1 0 0 (2 * Complex.I) (-(k + 1 : ℤ))‖) :=
        (tsum_nat_add_neg_add_one hs).symm
    _ ≤ ∑' k : ℕ, (2 * q) * q ^ k := Summable.tsum_le_tsum hpair_le hs.nat_add_neg_add_one hgeom
    _ = (2 * q) * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ 16 / 19 := by rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith

private lemma eighteen_div_nineteen_le_norm_jacobiThetaNull_zero_one_two_I :
    (18 / 19 : ℝ) ≤ ‖jacobiThetaNull 0 1 (2 * Complex.I)‖ := by
  have h2I : 0 < (2 * Complex.I).im := by simp
  let g : ℤ → ℂ := jacobiThetaCharTerm 0 1 0 (2 * Complex.I)
  have hg_norm : Summable (fun n : ℤ ↦ ‖g n‖) := summable_norm_jacobiThetaCharTerm h2I 0 1 0
  set q : ℝ := Real.exp (-3 / 2)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq_le : q ≤ 8 / 27 := exp_neg_three_halves_le
  have hq1 : q < 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ q ^ 4 * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (q ^ 4)
  have hray : ∀ {s : ℤ}, s ≠ 0 → s ^ 2 = 1 →
      Summable (fun k : ℕ ↦ g (s * (k + 1 : ℤ))) ∧
        ‖∑' k : ℕ, g (s * (k + 1 : ℤ))‖ ≤ q ^ 4 * (1 - q)⁻¹ := by
    intro s hs0 hs2
    have hsn : Summable (fun k : ℕ ↦ ‖g (s * (k + 1 : ℤ))‖) :=
      hg_norm.comp_injective (fun _ _ h ↦ by
        have hmul := mul_left_cancel₀ hs0 h; omega)
    refine ⟨hsn.of_norm, ?_⟩
    calc
      ‖∑' k : ℕ, g (s * (k + 1 : ℤ))‖ ≤ ∑' k : ℕ, ‖g (s * (k + 1 : ℤ))‖ :=
        norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, q ^ 4 * q ^ k := Summable.tsum_le_tsum (fun k ↦ by
            dsimp only [g]
            rw [norm_jacobiThetaCharTerm_two_I, ZMod.val_zero, Nat.cast_zero, zero_div, add_zero]
            have hpow : q ^ 4 * q ^ k = Real.exp (-6 - (3 / 2) * (k : ℝ)) := by
              dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; norm_num; ring
            have hsq_eq : ((s * (k + 1 : ℤ) : ℤ) : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 := by
              have hs2r : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs2
              push_cast; linear_combination ((k : ℝ) + 1) ^ 2 * hs2r
            rw [hpow, hsq_eq]
            refine Real.exp_le_exp.mpr ?_
            have hpi : 3 < Real.pi := Real.pi_gt_three
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
            nlinarith) hsn hgeom
      _ = q ^ 4 * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  obtain ⟨hp_sum, hp_le⟩ := hray (s := 1) one_ne_zero (by norm_num)
  obtain ⟨hn_sum, hn_le⟩ := hray (s := -1) (by norm_num) (by norm_num)
  simp only [one_mul, neg_one_mul] at hp_sum hp_le hn_sum hn_le
  have hsplit : jacobiThetaNull 0 1 (2 * Complex.I) =
      (∑' k : ℕ, g (k + 1 : ℤ)) + g 0 + (∑' k : ℕ, g (-(k + 1 : ℤ))) := by
    rw [jacobiThetaNull_def, jacobiThetaChar_def]
    exact tsum_of_add_one_of_neg_add_one hp_sum hn_sum
  have hq4_bound : 2 * (q ^ 4 * (1 - q)⁻¹) ≤ 1 / 19 := by
    have hq2 : q ^ 2 ≤ (8 / 27 : ℝ) ^ 2 := by nlinarith
    have hq4 : q ^ 4 ≤ (8 / 27 : ℝ) ^ 4 := by nlinarith
    rw [← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
  have heq1 : (1 : ℂ) = jacobiThetaNull 0 1 (2 * Complex.I) -
      (∑' k : ℕ, g (k + 1 : ℤ)) - (∑' k : ℕ, g (-(k + 1 : ℤ))) := by
    have hg0 : g 0 = 1 := by simp [g]
    rw [hsplit, hg0]; ring
  have hn1 : (1 : ℝ) = ‖jacobiThetaNull 0 1 (2 * Complex.I) -
      (∑' k : ℕ, g (k + 1 : ℤ)) - (∑' k : ℕ, g (-(k + 1 : ℤ)))‖ := by rw [← heq1]; simp
  have ht1 := norm_sub_le (jacobiThetaNull 0 1 (2 * Complex.I) - ∑' k : ℕ, g (k + 1 : ℤ))
    (∑' k : ℕ, g (-(k + 1 : ℤ)))
  have ht2 := norm_sub_le (jacobiThetaNull 0 1 (2 * Complex.I)) (∑' k : ℕ, g (k + 1 : ℤ))
  linarith

/-- Non-vanishing of `jacobiThetaNull 0 1` at `τ = 2i`. -/
theorem jacobiThetaNull_zero_one_two_I_ne_zero :
    jacobiThetaNull 0 1 (2 * Complex.I) ≠ 0 := by
  intro h
  have hle := eighteen_div_nineteen_le_norm_jacobiThetaNull_zero_one_two_I
  rw [h, norm_zero] at hle; linarith

/-- Non-vanishing of `jacobiThetaNull 0 1` at `τ = i`. -/
theorem jacobiThetaNull_zero_one_I_ne_zero :
    jacobiThetaNull 0 1 Complex.I ≠ 0 := by
  intro h
  have hsq := jacobiThetaNull_zero_one_two_mul_sq (τ := Complex.I) (by simp)
  rw [h, mul_zero] at hsq
  exact jacobiThetaNull_zero_one_two_I_ne_zero (eq_zero_of_pow_eq_zero hsq)

/-- Distinctness witness at `τ = 2i`:
`jacobiThetaNull 1 0 (2 * Complex.I) ^ 4 ≠ jacobiThetaNull 0 1 (2 * Complex.I) ^ 4`. -/
theorem jacobiThetaNull_one_zero_two_I_pow_four_ne_zero_one :
    jacobiThetaNull 1 0 (2 * Complex.I) ^ 4 ≠ jacobiThetaNull 0 1 (2 * Complex.I) ^ 4 := by
  intro h
  have hnorm_eq := congrArg norm h
  rw [norm_pow, norm_pow] at hnorm_eq
  have ha := norm_jacobiThetaNull_one_zero_two_I_le
  have hb := eighteen_div_nineteen_le_norm_jacobiThetaNull_zero_one_two_I
  have ha0 : 0 ≤ ‖jacobiThetaNull 1 0 (2 * Complex.I)‖ := norm_nonneg _
  have hsq : ‖jacobiThetaNull 1 0 (2 * Complex.I)‖ ^ 2 <
      ‖jacobiThetaNull 0 1 (2 * Complex.I)‖ ^ 2 := by nlinarith
  nlinarith

end HalfDoubleAndWitnesses

end Papers.arxiv_2301_09243
