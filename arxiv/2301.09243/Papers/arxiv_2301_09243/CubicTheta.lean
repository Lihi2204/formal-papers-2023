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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_09243.QuadraticTheta
import TauCeti.Algebra.Squarefree

/-!
# Cubic Theta Relations for $K = \mathbb{Q}(\sqrt{-3})$

This module formalizes Section 2.3 of Nagano (`arXiv:2301.09243`, lines 1137–1371), deriving
explicit cubic theta relations over the Eisenstein field $K = \mathbb{Q}(\sqrt{-3})$, together
with zero-characteristic brace-matrix specializations and an intended-domain non-vacuity witness on
$\mathbb{H}_{\mathrm{I}}^{(1)}$:

1. **Cubic theta relations for $K = \mathbb{Q}(\sqrt{-3})$ (Section 2.3)**:
   `eisensteinOmega` ($\omega = (-1 + \sqrt{-3})/2 \in \mathfrak{O}_K^\times$),
   `hermitianThetaVec_cubic_rel_negThree` (Proposition 2.4, `\label{PropR-3}` / `\label{Qubic-3}`),
   `hermitianThetaVec_cubic_cube` (`\label{Cor1}`, eq. (2.12)),
   `hermitianThetaVec_cubic_shift_prod` (`\label{Cor2}`, eq. (2.13)), brace theta
   `hermitianThetaBraceNegThree` (`\label{ThetaBmat}`, eq. (2.14)), zero-characteristic
   brace identities `hermitianThetaBraceNegThree_cube_zero` (eq. (2.15)) and
   `hermitianThetaBraceNegThree_shift_prod_zero` (eq. (2.16)), and non-vacuity witness
   `nonvacuity_cubic_rel_negThree`.

## Main declarations

* `eisensteinOmega`, `eisensteinOmegaUnit`, `eisensteinMod3Rep`,
  `eisensteinSqrtNegThreeMod3Rep`
* `cubicThetaT`, `hermitianThetaVec_cubic_rel_negThree`,
  `hermitianThetaVec_cubic_cube`, `hermitianThetaVec_cubic_shift_prod`
* `hermitianThetaBraceNegThree`, `hermitianThetaBraceNegThree_cube_zero`,
  `hermitianThetaBraceNegThree_shift_prod_zero`
* `nonvacuity_cubic_rel_negThree`

## Source correspondence

* Section 2.3 setup & Proposition 2.4 (`\label{PropR-3}`, lines 1137–1213):
  `eisensteinOmega`, `eisensteinOmegaUnit`, `eisensteinMod3Rep`,
  `eisensteinSqrtNegThreeMod3Rep`, `cubicThetaT`,
  `hermitianThetaVec_cubic_rel_negThree`.
* Corollaries `\label{Cor1}` (eq. (2.12), lines 1221–1232) and `\label{Cor2}` (eq. (2.13),
  lines 1239–1251): `hermitianThetaVec_cubic_cube`,
  `hermitianThetaVec_cubic_shift_prod`.
* Brace theta `\label{ThetaBmat}` (eq. (2.14), lines 1273–1290) and specializations
  (eqs. (2.15)–(2.16), lines 1297–1367): `hermitianThetaBraceNegThree`,
  `hermitianThetaBraceNegThree_cube_zero`,
  `hermitianThetaBraceNegThree_shift_prod_zero`.

## Formalization Notes

None.
-/
public section

open Complex Filter Matrix NumberField Polynomial
open scoped ComplexOrder Matrix QuadraticAlgebra

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 1. Arithmetic & Residue Helpers for $K = \mathbb{Q}(\sqrt{-3})$ -/

section CubicHelpers

private lemma intCast_isIntegral (d : ℕ) (k : ℤ) : IsIntegral ℤ (k : ImagQuadField d) :=
  ⟨X - C k, monic_X_sub_C k, by simp⟩

private lemma omega_isIntegral (d : ℕ) :
    IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField d) :=
  ⟨X ^ 2 + C (d : ℤ), monic_X_pow_add_C (d : ℤ) two_ne_zero, by ext <;> simp [sq]⟩

private lemma exists_int_lift_zmod_val {n : ℕ} [NeZero n] (a : ℤ) :
    ∃ q : ℤ, (((a : ZMod n).val : ℤ)) = a + (n : ℤ) * q := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((a : ZMod n).val : ℤ) - a) n).mp
    (by push_cast; simp)
  exact ⟨q, by linarith⟩

private lemma zmod_eq_of_nat_dvd_val_sub {n : ℕ} [NeZero n] {x y : ZMod n}
    (h : (n : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ)) : x = y := by
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h

end CubicHelpers

/-! ### 2. Cubic Theta Relations for $K = \mathbb{Q}(\sqrt{-3})$ (Section 2.3) -/

section CubicEisenstein

private lemma mod_four_neg_three : (-(3 : ℤ)) % 4 = 1 := by decide

/-- Primitive cube root of unity $\omega = \frac{-1 + \sqrt{-3}}{2} \in \mathbb{Q}(\sqrt{-3})$. -/
def eisensteinOmega : ImagQuadField 3 := (-1 + QuadraticAlgebra.omega) / 2

/-- Definitional unfolding of `eisensteinOmega`. -/
theorem eisensteinOmega_def :
    eisensteinOmega = (-1 + QuadraticAlgebra.omega) / 2 := by unfold eisensteinOmega; rfl

/-- Coordinate representation of `eisensteinOmega` as `⟨-2⁻¹, 2⁻¹⟩`. -/
theorem eisensteinOmega_eq_mk : eisensteinOmega = (⟨-2⁻¹, 2⁻¹⟩ : ImagQuadField 3) := by
  rw [eisensteinOmega_def, div_eq_iff (two_ne_zero : (2 : ImagQuadField 3) ≠ 0)]
  apply QuadraticAlgebra.ext <;> simp

/-- Relation $\omega = \delta - 1$ with the canonical integer ring generator $\delta = \frac{1 +
\sqrt{-3}}{2}$. -/
theorem eisensteinOmega_eq_delta_sub_one :
    eisensteinOmega = (imagQuadDelta 3 Nat.prime_three.squarefree : ImagQuadField 3) - 1 := by
  rw [eisensteinOmega_eq_mk,
    coe_imagQuadDelta_of_mod_four_eq_one Nat.prime_three.squarefree mod_four_neg_three]
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_div, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.norm_def]; norm_num
  · simp [QuadraticAlgebra.norm_def]

/-- Quadratic relation $\omega^2 = -1 - \omega$ in `ImagQuadField 3`. -/
@[simp] theorem eisensteinOmega_sq : eisensteinOmega ^ 2 = -1 - eisensteinOmega := by
  rw [eisensteinOmega_eq_mk]; apply QuadraticAlgebra.ext <;> simp [sq] <;> norm_num

/-- Cyclotomic relation $1 + \omega + \omega^2 = 0$. -/
theorem one_add_eisensteinOmega_add_sq :
    1 + eisensteinOmega + eisensteinOmega ^ 2 = 0 := by
  rw [eisensteinOmega_sq]; ring

/-- Cubic root relation $\omega^3 = 1$. -/
@[simp] theorem eisensteinOmega_cube : eisensteinOmega ^ 3 = 1 := by
  rw [eisensteinOmega_eq_mk]; apply QuadraticAlgebra.ext <;> simp [pow_three] <;> norm_num

/-- Quadratic conjugation $\overline{\omega} = \omega^2$. -/
@[simp] theorem star_eisensteinOmega : star eisensteinOmega = eisensteinOmega ^ 2 := by
  rw [eisensteinOmega_eq_mk, sq]; apply QuadraticAlgebra.ext <;> simp <;> norm_num

/-- Difference $\omega - \omega^2 = \sqrt{-3}$. -/
theorem eisensteinOmega_sub_sq :
    eisensteinOmega - eisensteinOmega ^ 2 = (QuadraticAlgebra.omega : ImagQuadField 3) := by
  rw [eisensteinOmega_eq_mk, sq]; apply QuadraticAlgebra.ext <;> simp <;> norm_num

/-- `eisensteinOmega` is an algebraic integer in $\mathfrak{O}_{\mathbb{Q}(\sqrt{-3})}$. -/
theorem isIntegral_eisensteinOmega : IsIntegral ℤ eisensteinOmega := by
  rw [eisensteinOmega_eq_delta_sub_one]
  exact (RingOfIntegers.isIntegral_coe _).sub isIntegral_one

/-- `eisensteinOmega` as an element of $\mathfrak{O}_{\mathbb{Q}(\sqrt{-3})}$. -/
noncomputable def eisensteinOmegaInt : 𝓞 (ImagQuadField 3) :=
  ⟨eisensteinOmega, isIntegral_eisensteinOmega⟩

/-- Coercion of `eisensteinOmegaInt` to `ImagQuadField 3`. -/
@[simp] theorem coe_eisensteinOmegaInt :
    (eisensteinOmegaInt : ImagQuadField 3) = eisensteinOmega := by
  unfold eisensteinOmegaInt; rfl

/-- `eisensteinOmega` as a unit in $\mathfrak{O}_{\mathbb{Q}(\sqrt{-3})}^\times$ with inverse
$\omega^2$. -/
noncomputable def eisensteinOmegaUnit : (𝓞 (ImagQuadField 3))ˣ where
  val := eisensteinOmegaInt
  inv := eisensteinOmegaInt ^ 2
  val_inv := Subtype.ext (by
    calc eisensteinOmega * eisensteinOmega ^ 2 = eisensteinOmega ^ 3 := by ring
      _ = 1 := eisensteinOmega_cube)
  inv_val := Subtype.ext (by
    calc eisensteinOmega ^ 2 * eisensteinOmega = eisensteinOmega ^ 3 := by ring
      _ = 1 := eisensteinOmega_cube)

/-- Coercion of `eisensteinOmegaUnit` to `ImagQuadField 3`. -/
@[simp] theorem coe_eisensteinOmegaUnit :
    ((eisensteinOmegaUnit : 𝓞 (ImagQuadField 3)) : ImagQuadField 3) = eisensteinOmega := by
  unfold eisensteinOmegaUnit eisensteinOmegaInt; rfl

private noncomputable def sqrtNegThreeInt : 𝓞 (ImagQuadField 3) :=
  2 • imagQuadDelta 3 Nat.prime_three.squarefree - 1

private lemma coe_sqrtNegThreeInt :
    (sqrtNegThreeInt : ImagQuadField 3) = (QuadraticAlgebra.omega : ImagQuadField 3) := by
  have h1 : (sqrtNegThreeInt : ImagQuadField 3) =
      2 * (imagQuadDelta 3 Nat.prime_three.squarefree : ImagQuadField 3) - 1 := by
    dsimp only [sqrtNegThreeInt]
    push_cast [nsmul_eq_mul]
    rfl
  rw [h1, coe_imagQuadDelta_of_mod_four_eq_one Nat.prime_three.squarefree mod_four_neg_three]
  apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.norm_def]

/-- Explicit representative in $\mathfrak{O}_{\mathbb{Q}(\sqrt{-3})}$ for a residue class
$r = (r_1, r_2) \in \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z} \simeq
\mathfrak{O}_K / 3\mathfrak{O}_K$, given by $r_1.\mathrm{val} - r_2.\mathrm{val} \cdot \sqrt{-3}$.
-/
noncomputable def eisensteinMod3Rep (r : ZMod 3 × ZMod 3) : 𝓞 (ImagQuadField 3) :=
  (r.1.val : 𝓞 (ImagQuadField 3)) - (r.2.val : 𝓞 (ImagQuadField 3)) * sqrtNegThreeInt

/-- Coercion formula for `eisensteinMod3Rep`. -/
theorem coe_eisensteinMod3Rep (r : ZMod 3 × ZMod 3) :
    (eisensteinMod3Rep r : ImagQuadField 3) =
      (r.1.val : ImagQuadField 3) -
        (r.2.val : ImagQuadField 3) * (QuadraticAlgebra.omega : ImagQuadField 3) := by
  simp only [eisensteinMod3Rep, map_sub, map_mul, map_natCast, coe_sqrtNegThreeInt]

/-- Explicit representative in $\sqrt{-3}\mathfrak{O}_{\mathbb{Q}(\sqrt{-3})}$ for a residue class
$s \in \mathbb{Z}/3\mathbb{Z} \simeq \sqrt{-3}\mathfrak{O}_K / 3\mathfrak{O}_K$, given by
$-s.\mathrm{val} \cdot \sqrt{-3}$. -/
noncomputable def eisensteinSqrtNegThreeMod3Rep (s : ZMod 3) : 𝓞 (ImagQuadField 3) :=
  -((s.val : 𝓞 (ImagQuadField 3)) * sqrtNegThreeInt)

/-- Coercion formula for `eisensteinSqrtNegThreeMod3Rep`. -/
theorem coe_eisensteinSqrtNegThreeMod3Rep (s : ZMod 3) :
    (eisensteinSqrtNegThreeMod3Rep s : ImagQuadField 3) =
      -((s.val : ImagQuadField 3) * (QuadraticAlgebra.omega : ImagQuadField 3)) := by
  simp only [eisensteinSqrtNegThreeMod3Rep, map_neg, map_mul, map_natCast, coe_sqrtNegThreeInt]

private lemma inv_sqrtNegThree_eq :
    ((QuadraticAlgebra.omega : ImagQuadField 3))⁻¹ =
      -(3 : ImagQuadField 3)⁻¹ * (QuadraticAlgebra.omega : ImagQuadField 3) := by
  rw [inv_eq_iff_eq_inv]; symm
  refine inv_eq_of_mul_eq_one_right ?_
  apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.norm_def]

private lemma div_three_eisensteinMod3Rep (r : ZMod 3 × ZMod 3) :
    (eisensteinMod3Rep r : ImagQuadField 3) / 3 =
      (3 : ImagQuadField 3)⁻¹ * ((r.1.val : ImagQuadField 3)) +
        (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * ((r.2.val : ImagQuadField 3)) := by
  rw [coe_eisensteinMod3Rep, div_eq_inv_mul, inv_sqrtNegThree_eq]; ring

private lemma div_three_eisensteinSqrtNegThreeMod3Rep (s : ZMod 3) :
    (eisensteinSqrtNegThreeMod3Rep s : ImagQuadField 3) / 3 =
      (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * ((s.val : ImagQuadField 3)) := by
  rw [coe_eisensteinSqrtNegThreeMod3Rep, div_eq_inv_mul, inv_sqrtNegThree_eq]; ring

private lemma eisenstein_isIntegral_iff_coords (z : ImagQuadField 3) :
    IsIntegral ℤ z ↔ ∃ a b : ℤ,
      z = (a : ImagQuadField 3) + (b : ImagQuadField 3) * eisensteinOmega := by
  rw [isIntegral_iff_exists_int_add_mul_imagQuadDelta Nat.prime_three.squarefree z]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a + b, b, ?_⟩, fun ⟨a, b, hab⟩ ↦ ⟨a - b, b, ?_⟩⟩
  · rw [hab, eisensteinOmega_eq_delta_sub_one]; push_cast; ring
  · rw [hab, eisensteinOmega_eq_delta_sub_one]; push_cast; ring

private lemma eisenstein_coords_unique {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ImagQuadField 3) + (b₁ : ImagQuadField 3) * eisensteinOmega =
      (a₂ : ImagQuadField 3) + (b₂ : ImagQuadField 3) * eisensteinOmega) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  rw [eisensteinOmega_eq_mk] at hre him
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_mul] at hre him
  exact ⟨by exact_mod_cast (by linarith : (a₁ : ℚ) = (a₂ : ℚ)),
    by exact_mod_cast (by linarith : (b₁ : ℚ) = (b₂ : ℚ))⟩

private lemma eisenstein_div_three_isIntegral_iff (x : ImagQuadField 3) :
    IsIntegral ℤ (x / 3) ↔ ∃ a b : ℤ,
      x = (3 * a : ℤ) + (3 * b : ℤ) * eisensteinOmega := by
  rw [eisenstein_isIntegral_iff_coords]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩, fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩⟩
  · rw [div_eq_iff (by norm_num : (3 : ImagQuadField 3) ≠ 0)] at hab
    push_cast; linear_combination hab
  · rw [div_eq_iff (by norm_num : (3 : ImagQuadField 3) ≠ 0)]
    push_cast at hab; linear_combination hab

/-- The $3 \times 3$ transformation matrix
$T = \frac{1}{3}\begin{pmatrix} 1 & 1 & 1 \\ 1 & \omega & \omega^2 \\ 1 & \omega^2 & \omega
\end{pmatrix}$ of Section 2.3. -/
def cubicThetaTMat : Matrix (Fin 3) (Fin 3) (ImagQuadField 3) :=
  (3 : ImagQuadField 3)⁻¹ •
    !![1, 1, 1;
       1, eisensteinOmega, eisensteinOmega ^ 2;
       1, eisensteinOmega ^ 2, eisensteinOmega]

/-- Explicit inverse $T^{-1} = 3 {}^t\overline{T} =
\begin{pmatrix} 1 & 1 & 1 \\ 1 & \omega^2 & \omega \\ 1 & \omega & \omega^2 \end{pmatrix}$. -/
def cubicThetaTInvMat : Matrix (Fin 3) (Fin 3) (ImagQuadField 3) :=
  !![1, 1, 1;
     1, eisensteinOmega ^ 2, eisensteinOmega;
     1, eisensteinOmega, eisensteinOmega ^ 2]

private lemma cubicThetaTMat_mul_inv : cubicThetaTMat * cubicThetaTInvMat = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [cubicThetaTMat, cubicThetaTInvMat, eisensteinOmega_eq_mk,
        Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three, sq, QuadraticAlgebra.norm_def] <;>
      norm_num)

private lemma cubicThetaTInvMat_mul_self : cubicThetaTInvMat * cubicThetaTMat = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [cubicThetaTMat, cubicThetaTInvMat, eisensteinOmega_eq_mk,
        Matrix.mul_apply, Fin.sum_univ_three, sq, QuadraticAlgebra.norm_def] <;>
      norm_num)

/-- `cubicThetaTMat` as an invertible matrix in $\mathrm{GL}_3(\mathbb{Q}(\sqrt{-3}))$. -/
def cubicThetaT : GL (Fin 3) (ImagQuadField 3) where
  val := cubicThetaTMat
  inv := cubicThetaTInvMat
  val_inv := cubicThetaTMat_mul_inv
  inv_val := cubicThetaTInvMat_mul_self

private lemma cubicThetaT_conjTranspose_eq :
    (cubicThetaT.val)ᴴ = (3 : ImagQuadField 3)⁻¹ • cubicThetaTInvMat := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [cubicThetaT, cubicThetaTMat, cubicThetaTInvMat,
        eisensteinOmega_eq_mk, Matrix.conjTranspose_apply, sq, QuadraticAlgebra.norm_def] <;>
      norm_num)

private lemma cubicThetaTInv_conjTranspose_eq :
    (cubicThetaT⁻¹.val)ᴴ = (3 : ImagQuadField 3) • cubicThetaT.val := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [cubicThetaT, cubicThetaTMat, cubicThetaTInvMat,
        eisensteinOmega_eq_mk, Matrix.conjTranspose_apply, sq] <;>
      norm_num)

private lemma cubicThetaT_conjTranspose_mul_three_mul_self :
    (mapImagQuadComplex 3 cubicThetaT.val)ᴴ * ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      mapImagQuadComplex 3 cubicThetaT.val = 1 := by
  have h1 : (mapImagQuadComplex 3 cubicThetaT.val)ᴴ *
      ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      mapImagQuadComplex 3 cubicThetaTInvMat := by
    rw [mapImagQuadComplex_conjTranspose, cubicThetaT_conjTranspose_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, mapImagQuadComplex_def, Matrix.map_apply, cubicThetaTInvMat,
        map_ofNat] <;>
      ring
  rw [h1, mapImagQuadComplex_mul, show cubicThetaTInvMat * cubicThetaT.val = 1 from
    cubicThetaTInvMat_mul_self]
  exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private noncomputable def cubicRowRep (r : ZMod 3 × ZMod 3) (s : ZMod 3) :
    Fin 3 → ImagQuadField 3 :=
  let r₀ : ImagQuadField 3 := (eisensteinMod3Rep r : ImagQuadField 3)
  let c : ImagQuadField 3 := (s.val : ImagQuadField 3)
  ![0, c * eisensteinOmega - r₀, c * eisensteinOmega - r₀ + c]

private lemma cubicRowRep_mem_int (r : ZMod 3 × ZMod 3) (s : ZMod 3) (k : Fin 3) :
    IsIntegral ℤ (cubicRowRep r s k) := by
  fin_cases k <;> dsimp only [cubicRowRep, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact isIntegral_zero
  · exact ((intCast_isIntegral 3 _).mul isIntegral_eisensteinOmega).sub
      (RingOfIntegers.isIntegral_coe _)
  · exact (((intCast_isIntegral 3 _).mul isIntegral_eisensteinOmega).sub
      (RingOfIntegers.isIntegral_coe _)).add (intCast_isIntegral 3 _)

private lemma cubicThetaT_inv_mem_intMat :
    (cubicThetaT)⁻¹.val ∈ intMatAddSubgroup 3 3 3 := by
  rw [mem_intMatAddSubgroup_iff]; intro i j
  change IsIntegral ℤ (cubicThetaTInvMat i j)
  have hsq : IsIntegral ℤ (eisensteinOmega ^ 2) := by
    simpa only [sq] using isIntegral_eisensteinOmega.mul isIntegral_eisensteinOmega
  fin_cases i <;> fin_cases j <;>
    dsimp only [cubicThetaTInvMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals first | exact isIntegral_one | exact isIntegral_eisensteinOmega | exact hsq

private lemma cubicRowRep_mul_invMat (r : ZMod 3 × ZMod 3) (s : ZMod 3) :
    let r₀ : ImagQuadField 3 := (eisensteinMod3Rep r : ImagQuadField 3)
    let s₀ : ImagQuadField 3 := (eisensteinSqrtNegThreeMod3Rep s : ImagQuadField 3)
    (fun k ↦ ∑ l : Fin 3, cubicRowRep r s l * cubicThetaTInvMat l k) =
      ![-2 * r₀ - s₀, r₀, r₀ + s₀] := by
  dsimp only
  have hω_rel : (QuadraticAlgebra.omega : ImagQuadField 3) = 2 * eisensteinOmega + 1 := by
    rw [eisensteinOmega_def]; ring
  funext k; fin_cases k <;>
    simp [cubicRowRep, cubicThetaTInvMat, coe_eisensteinSqrtNegThreeMod3Rep, hω_rel,
      Fin.sum_univ_three] <;>
    ring

private lemma cubic_row_decomp_exists (n : Fin 3 → 𝓞 (ImagQuadField 3)) :
    ∃ (r : ZMod 3 × ZMod 3) (s : ZMod 3),
      ∀ k : Fin 3, IsIntegral ℤ
        (∑ l : Fin 3,
          ((n l : ImagQuadField 3) - cubicRowRep r s l) * (cubicThetaT.val)ᴴ l k) := by
  let u₀ : ImagQuadField 3 :=
    (n 0 : ImagQuadField 3) + (n 1 : ImagQuadField 3) + (n 2 : ImagQuadField 3)
  let u₁ : ImagQuadField 3 := (n 0 : ImagQuadField 3) +
    eisensteinOmega ^ 2 * (n 1 : ImagQuadField 3) + eisensteinOmega * (n 2 : ImagQuadField 3)
  let u₂ : ImagQuadField 3 := (n 0 : ImagQuadField 3) +
    eisensteinOmega * (n 1 : ImagQuadField 3) + eisensteinOmega ^ 2 * (n 2 : ImagQuadField 3)
  have hω_sq_int : IsIntegral ℤ (eisensteinOmega ^ 2) := by
    simpa only [sq] using isIntegral_eisensteinOmega.mul isIntegral_eisensteinOmega
  obtain ⟨a₁, b₁, ha₁b₁⟩ := (eisenstein_isIntegral_iff_coords u₁).mp
    (((RingOfIntegers.isIntegral_coe _).add
      (hω_sq_int.mul (RingOfIntegers.isIntegral_coe _))).add
      (isIntegral_eisensteinOmega.mul (RingOfIntegers.isIntegral_coe _)))
  obtain ⟨x, y, hxy⟩ := (eisenstein_isIntegral_iff_coords _).mp
    ((RingOfIntegers.isIntegral_coe (n 1)).sub (RingOfIntegers.isIntegral_coe (n 2)))
  let r : ZMod 3 × ZMod 3 := (((a₁ + b₁ : ℤ) : ZMod 3), ((b₁ : ℤ) : ZMod 3))
  let s : ZMod 3 := (((-(x + y) : ℤ) : ZMod 3))
  obtain ⟨q₁, hq₁⟩ := exists_int_lift_zmod_val (n := 3) (a₁ + b₁)
  obtain ⟨q₂, hq₂⟩ := exists_int_lift_zmod_val (n := 3) b₁
  obtain ⟨qs, hqs⟩ := exists_int_lift_zmod_val (n := 3) (-(x + y))
  let r₀ : ImagQuadField 3 := (eisensteinMod3Rep r : ImagQuadField 3)
  let s₀ : ImagQuadField 3 := (eisensteinSqrtNegThreeMod3Rep s : ImagQuadField 3)
  have hω_rel : (QuadraticAlgebra.omega : ImagQuadField 3) = 2 * eisensteinOmega + 1 := by
    rw [eisensteinOmega_def]; ring
  have hu₁_sub : IsIntegral ℤ ((u₁ - r₀) / 3) := by
    rw [eisenstein_div_three_isIntegral_iff]
    refine ⟨q₂ - q₁, b₁ + 2 * q₂, ?_⟩
    have hq₁Q : ((r.1.val : ℤ) : ImagQuadField 3) = (a₁ + b₁ : ℤ) + 3 * (q₁ : ℤ) := by
      exact_mod_cast hq₁
    have hq₂Q : ((r.2.val : ℤ) : ImagQuadField 3) = (b₁ : ℤ) + 3 * (q₂ : ℤ) := by
      exact_mod_cast hq₂
    dsimp only [r₀]; rw [coe_eisensteinMod3Rep]
    push_cast at hq₁Q hq₂Q ⊢; rw [ha₁b₁, hq₁Q, hq₂Q, hω_rel]; ring
  have hu₂_sub : IsIntegral ℤ ((u₂ - (r₀ + s₀)) / 3) := by
    rw [eisenstein_div_three_isIntegral_iff]
    refine ⟨-y - q₁ + q₂ + qs, b₁ - y + 2 * q₂ + 2 * qs, ?_⟩
    have hq₁Q : ((r.1.val : ℤ) : ImagQuadField 3) = (a₁ + b₁ : ℤ) + 3 * (q₁ : ℤ) := by
      exact_mod_cast hq₁
    have hq₂Q : ((r.2.val : ℤ) : ImagQuadField 3) = (b₁ : ℤ) + 3 * (q₂ : ℤ) := by
      exact_mod_cast hq₂
    have hqsQ : ((s.val : ℤ) : ImagQuadField 3) = (-(x + y) : ℤ) + 3 * (qs : ℤ) := by
      exact_mod_cast hqs
    have hu₂₁ : u₂ = u₁ + (QuadraticAlgebra.omega : ImagQuadField 3) *
        ((n 1 : ImagQuadField 3) - (n 2 : ImagQuadField 3)) := by
      dsimp only [u₂, u₁]
      linear_combination ((n 1 : ImagQuadField 3) - (n 2 : ImagQuadField 3)) *
        eisensteinOmega_sub_sq
    dsimp only [r₀, s₀]
    rw [hu₂₁, ha₁b₁, hxy, coe_eisensteinMod3Rep, coe_eisensteinSqrtNegThreeMod3Rep]
    push_cast at hq₁Q hq₂Q hqsQ ⊢; rw [hq₁Q, hq₂Q, hqsQ, hω_rel]
    linear_combination (2 * (y : ImagQuadField 3)) * one_add_eisensteinOmega_add_sq
  have hu₀_sub : IsIntegral ℤ ((u₀ - (-2 * r₀ - s₀)) / 3) := by
    have heq : (u₀ - (-2 * r₀ - s₀)) / 3 =
        (n 0 : ImagQuadField 3) - (u₁ - r₀) / 3 - (u₂ - (r₀ + s₀)) / 3 := by
      dsimp only [u₀, u₁, u₂]
      linear_combination (1 / 3 : ImagQuadField 3) *
        ((n 1 : ImagQuadField 3) + (n 2 : ImagQuadField 3)) * one_add_eisensteinOmega_add_sq
    rw [heq]
    exact ((RingOfIntegers.isIntegral_coe _).sub hu₁_sub).sub hu₂_sub
  have hrow := cubicRowRep_mul_invMat r s; dsimp only at hrow
  have hcol : ∀ k : Fin 3,
      (∑ l : Fin 3, ((n l : ImagQuadField 3) - cubicRowRep r s l) * (cubicThetaT.val)ᴴ l k) =
        ((![u₀, u₁, u₂] k) - (![-2 * r₀ - s₀, r₀, r₀ + s₀] k)) / 3 := by
    intro k
    have hsum_n : (∑ l : Fin 3, (n l : ImagQuadField 3) * cubicThetaTInvMat l k) =
        ![u₀, u₁, u₂] k := by
      fin_cases k <;>
        simp [u₀, u₁, u₂, cubicThetaTInvMat, Fin.sum_univ_three] <;> ring
    simp only [sub_mul, Finset.sum_sub_distrib, cubicThetaT_conjTranspose_eq,
      Matrix.smul_apply, smul_eq_mul, mul_left_comm _ (3 : ImagQuadField 3)⁻¹,
      ← Finset.mul_sum, div_eq_mul_inv]
    rw [hsum_n, congrFun hrow k]; ring
  refine ⟨r, s, fun k ↦ ?_⟩
  rw [hcol k]
  fin_cases k
  · exact hu₀_sub
  · exact hu₁_sub
  · exact hu₂_sub

private lemma cubic_row_decomp_unique {r₁ r₂ : ZMod 3 × ZMod 3} {s₁ s₂ : ZMod 3}
    (h : ∀ k : Fin 3, IsIntegral ℤ
      (∑ l : Fin 3,
        (cubicRowRep r₁ s₁ l - cubicRowRep r₂ s₂ l) * (cubicThetaT.val)ᴴ l k)) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hrow1 := cubicRowRep_mul_invMat r₁ s₁; dsimp only at hrow1
  have hrow2 := cubicRowRep_mul_invMat r₂ s₂; dsimp only at hrow2
  have hcol : ∀ k : Fin 3,
      (∑ l : Fin 3,
        (cubicRowRep r₁ s₁ l - cubicRowRep r₂ s₂ l) * (cubicThetaT.val)ᴴ l k) =
        ((![-2 * (eisensteinMod3Rep r₁ : ImagQuadField 3) -
              (eisensteinSqrtNegThreeMod3Rep s₁ : ImagQuadField 3),
            (eisensteinMod3Rep r₁ : ImagQuadField 3),
            (eisensteinMod3Rep r₁ : ImagQuadField 3) +
              (eisensteinSqrtNegThreeMod3Rep s₁ : ImagQuadField 3)] k) -
         (![-2 * (eisensteinMod3Rep r₂ : ImagQuadField 3) -
              (eisensteinSqrtNegThreeMod3Rep s₂ : ImagQuadField 3),
            (eisensteinMod3Rep r₂ : ImagQuadField 3),
            (eisensteinMod3Rep r₂ : ImagQuadField 3) +
              (eisensteinSqrtNegThreeMod3Rep s₂ : ImagQuadField 3)] k)) / 3 := by
    intro k
    have hr1 := congrFun hrow1 k; have hr2 := congrFun hrow2 k
    simp only [sub_mul, Finset.sum_sub_distrib, cubicThetaT_conjTranspose_eq,
      Matrix.smul_apply, smul_eq_mul, mul_left_comm _ (3 : ImagQuadField 3)⁻¹,
      ← Finset.mul_sum, div_eq_mul_inv]
    rw [hr1, hr2]; ring
  have hω_rel : (QuadraticAlgebra.omega : ImagQuadField 3) = 2 * eisensteinOmega + 1 := by
    rw [eisensteinOmega_def]; ring
  have hk1 := h 1; rw [hcol 1] at hk1
  change IsIntegral ℤ
    (((eisensteinMod3Rep r₁ : ImagQuadField 3) - (eisensteinMod3Rep r₂ : ImagQuadField 3)) / 3)
    at hk1
  obtain ⟨ar, br, harbr⟩ := (eisenstein_div_three_isIntegral_iff _).mp hk1
  rw [coe_eisensteinMod3Rep, coe_eisensteinMod3Rep, hω_rel] at harbr
  push_cast at harbr
  have heq_r :
      (((r₁.1.val : ℤ) - (r₁.2.val : ℤ) - ((r₂.1.val : ℤ) - (r₂.2.val : ℤ)) : ℤ) :
          ImagQuadField 3) +
        (((-2 * (r₁.2.val : ℤ) + 2 * (r₂.2.val : ℤ)) : ℤ) : ImagQuadField 3) *
          eisensteinOmega =
        ((3 * ar : ℤ) : ImagQuadField 3) + ((3 * br : ℤ) : ImagQuadField 3) * eisensteinOmega := by
    push_cast; linear_combination harbr
  obtain ⟨ha_eq, hb_eq⟩ := eisenstein_coords_unique heq_r
  have hr_eq : r₁ = r₂ := Prod.ext
    (zmod_eq_of_nat_dvd_val_sub ⟨ar + br + ((r₁.2.val : ℤ) - (r₂.2.val : ℤ)), by omega⟩)
    (zmod_eq_of_nat_dvd_val_sub ⟨br + ((r₁.2.val : ℤ) - (r₂.2.val : ℤ)), by omega⟩)
  subst hr_eq
  have hk2 := h 2; rw [hcol 2] at hk2
  change IsIntegral ℤ
    ((((eisensteinMod3Rep r₁ : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep s₁ : ImagQuadField 3)) -
      ((eisensteinMod3Rep r₁ : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep s₂ : ImagQuadField 3))) / 3) at hk2
  rw [add_sub_add_left_eq_sub] at hk2
  obtain ⟨as, bs, hasbs⟩ := (eisenstein_div_three_isIntegral_iff _).mp hk2
  rw [coe_eisensteinSqrtNegThreeMod3Rep, coe_eisensteinSqrtNegThreeMod3Rep, hω_rel] at hasbs
  push_cast at hasbs
  have heq_s :
      ((((-(s₁.val : ℤ) + (s₂.val : ℤ)) : ℤ) : ImagQuadField 3) +
        (((-2 * (s₁.val : ℤ) + 2 * (s₂.val : ℤ)) : ℤ) : ImagQuadField 3) *
          eisensteinOmega) =
        ((3 * as : ℤ) : ImagQuadField 3) + ((3 * bs : ℤ) : ImagQuadField 3) * eisensteinOmega := by
    push_cast; linear_combination hasbs
  obtain ⟨has_eq, _⟩ := eisenstein_coords_unique heq_s
  exact ⟨rfl, zmod_eq_of_nat_dvd_val_sub ⟨-as, by omega⟩⟩

private noncomputable def cubicRepMat {g : ℕ}
    (p : (Fin g → ZMod 3 × ZMod 3) × (Fin g → ZMod 3)) :
    Matrix (Fin g) (Fin 3) (ImagQuadField 3) :=
  Matrix.of fun j k ↦ cubicRowRep (p.1 j) (p.2 j) k

private noncomputable def cubicRep {g : ℕ}
    (r : Fin g → ZMod 3 × ZMod 3) (s : Fin g → ZMod 3) :
    Matrix (Fin g) (Fin 3) (ImagQuadField 3) :=
  cubicRepMat (r, s) * (cubicThetaT.val)ᴴ

private lemma cubicRep_mem {g : ℕ}
    (r : Fin g → ZMod 3 × ZMod 3) (s : Fin g → ZMod 3) :
    cubicRep r s ∈ rightMulIntMatAddSubgroup 3 g 3 (cubicThetaT.val)ᴴ :=
  mem_rightMulIntMatAddSubgroup_iff.mpr
    ⟨cubicRepMat (r, s),
      mem_intMatAddSubgroup_iff.mpr fun j k ↦ cubicRowRep_mem_int (r j) (s j) k, rfl⟩

private lemma cubicRep_bijective (g : ℕ) :
    Function.Bijective fun p : (Fin g → ZMod 3 × ZMod 3) × (Fin g → ZMod 3) ↦
      thetaGroupG1Mk 3 g 3 cubicThetaT ⟨cubicRep p.1 p.2, cubicRep_mem p.1 p.2⟩ := by
  constructor
  · rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
    rw [thetaGroupG1Mk_eq_iff, mem_intMatAddSubgroup_iff] at h
    have hrs : ∀ j : Fin g, r₁ j = r₂ j ∧ s₁ j = s₂ j := fun j ↦
      cubic_row_decomp_unique fun k ↦ by
        simpa [cubicRep, Matrix.sub_apply, Matrix.mul_apply, cubicRepMat, sub_mul] using h j k
    exact Prod.ext (funext fun j ↦ (hrs j).1) (funext fun j ↦ (hrs j).2)
  · intro γ
    obtain ⟨x, rfl⟩ := thetaGroupG1Mk_surjective 3 g 3 cubicThetaT γ
    obtain ⟨M, hM, hMT⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x.2
    rw [mem_intMatAddSubgroup_iff] at hM
    choose r s hrs using fun j : Fin g ↦
      cubic_row_decomp_exists fun k ↦ ⟨M j k, hM j k⟩
    refine ⟨(r, s), ?_⟩
    rw [thetaGroupG1Mk_eq_iff, ← hMT, mem_intMatAddSubgroup_iff]
    intro j k
    have h0 : IsIntegral ℤ
        (-(∑ l : Fin 3, (M j l - cubicRowRep (r j) (s j) l) * (cubicThetaT.val)ᴴ l k)) :=
      (hrs j k).neg
    have hjk : IsIntegral ℤ
        (∑ l : Fin 3, (cubicRowRep (r j) (s j) l - M j l) * (cubicThetaT.val)ᴴ l k) := by
      simpa only [sub_mul, Finset.sum_sub_distrib, neg_sub] using h0
    have hgoal : (cubicRep r s - M * (cubicThetaT.val)ᴴ) j k =
        ∑ l : Fin 3, (cubicRowRep (r j) (s j) l - M j l) * (cubicThetaT.val)ᴴ l k := by
      simp only [cubicRep, Matrix.sub_apply, Matrix.mul_apply, cubicRepMat, Matrix.of_apply,
        sub_mul, Finset.sum_sub_distrib]
    rwa [hgoal]

/-- **Proposition 2.4 (`\label{PropR-3}`, eq. `\label{Qubic-3}`)**: for $K = \mathbb{Q}(\sqrt{-3})$,
$\alpha_1, \alpha_2, \alpha_3 \in K^g$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$$\Theta\begin{bmatrix} \alpha_1 \\ 0 \end{bmatrix}(W)\,\Theta\begin{bmatrix} \alpha_2 \\ 0
\end{bmatrix}(W)\,\Theta\begin{bmatrix} \alpha_3 \\ 0 \end{bmatrix}(W) =
\sum_{\substack{r \in (\mathfrak{O}_K/3\mathfrak{O}_K)^g \\ s \in (\sqrt{-3}\mathfrak{O}_K /
3\mathfrak{O}_K)^g}}
\Theta\begin{bmatrix} \frac{\alpha_1 + \omega^2\alpha_2 + \omega\alpha_3 + r}{3} \\ 0
\end{bmatrix}(3W) \cdot
\Theta\begin{bmatrix} \frac{\alpha_1 + \omega\alpha_2 + \omega^2\alpha_3 + r + s}{3} \\ 0
\end{bmatrix}(3W) \cdot
\Theta\begin{bmatrix} \frac{\alpha_1 + \alpha_2 + \alpha_3 + r - s}{3} \\ 0 \end{bmatrix}(3W).$$ -/
theorem hermitianThetaVec_cubic_rel_negThree {g : ℕ}
    (α₁ α₂ α₃ : Fin g → ImagQuadField 3)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaVec 3 α₁ 0 W * hermitianThetaVec 3 α₂ 0 W * hermitianThetaVec 3 α₃ 0 W =
      ∑ r : Fin g → ZMod 3 × ZMod 3, ∑ s : Fin g → ZMod 3,
        hermitianThetaVec 3
          (fun j ↦ (α₁ j + eisensteinOmega ^ 2 * α₂ j + eisensteinOmega * α₃ j +
            (eisensteinMod3Rep (r j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) *
        hermitianThetaVec 3
          (fun j ↦ (α₁ j + eisensteinOmega * α₂ j + eisensteinOmega ^ 2 * α₃ j +
            (eisensteinMod3Rep (r j) : ImagQuadField 3) +
            (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) *
        hermitianThetaVec 3
          (fun j ↦ (α₁ j + α₂ j + α₃ j +
            (eisensteinMod3Rep (r j) : ImagQuadField 3) -
            (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) := by
  let A₀ : Matrix (Fin g) (Fin 3) (ImagQuadField 3) :=
    Matrix.of fun j k ↦
      ![(α₁ j + α₂ j + α₃ j) / 3,
        (α₁ j + eisensteinOmega ^ 2 * α₂ j + eisensteinOmega * α₃ j) / 3,
        (α₁ j + eisensteinOmega * α₂ j + eisensteinOmega ^ 2 * α₃ j) / 3] k
  let P : Matrix (Fin 3) (Fin 3) ℂ := (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hPdiag : P = Matrix.diagonal fun _ : Fin 3 ↦ ((3 : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [P, hij]
  have hP : P.PosDef := by
    rw [hPdiag]; exact Matrix.PosDef.diagonal fun _ ↦ RCLike.ofReal_pos.mpr (by norm_num)
  have hA₀_mul : A₀ * (cubicThetaT⁻¹.val)ᴴ =
      Matrix.of fun j k ↦ ![α₁ j, α₂ j, α₃ j] k := by
    apply Matrix.ext; intro j k
    rw [cubicThetaTInv_conjTranspose_eq]
    fin_cases k
    · simp [A₀, cubicThetaT, cubicThetaTMat, Matrix.mul_apply, smul_eq_mul,
        Fin.sum_univ_three, div_eq_mul_inv]; ring
    · suffices (α₁ j + α₂ j + α₃ j) * 3⁻¹ +
          (α₁ j + (-1 - eisensteinOmega) * α₂ j + eisensteinOmega * α₃ j) * 3⁻¹ *
            eisensteinOmega +
          (α₁ j + eisensteinOmega * α₂ j + (-1 - eisensteinOmega) * α₃ j) * 3⁻¹ *
            (-1 - eisensteinOmega) = α₂ j by
        simpa [A₀, cubicThetaT, cubicThetaTMat, Matrix.mul_apply, smul_eq_mul,
          Fin.sum_univ_three, div_eq_mul_inv] using this
      calc (α₁ j + α₂ j + α₃ j) * 3⁻¹ +
              (α₁ j + (-1 - eisensteinOmega) * α₂ j + eisensteinOmega * α₃ j) * 3⁻¹ *
                eisensteinOmega +
              (α₁ j + eisensteinOmega * α₂ j + (-1 - eisensteinOmega) * α₃ j) * 3⁻¹ *
                (-1 - eisensteinOmega)
          = α₂ j + (2 / 3 : ImagQuadField 3) * (α₃ j - α₂ j) *
              (1 + eisensteinOmega + eisensteinOmega ^ 2) := by ring
        _ = α₂ j := by rw [one_add_eisensteinOmega_add_sq]; ring
    · suffices (α₁ j + α₂ j + α₃ j) * 3⁻¹ +
          (α₁ j + (-1 - eisensteinOmega) * α₂ j + eisensteinOmega * α₃ j) * 3⁻¹ *
            (-1 - eisensteinOmega) +
          (α₁ j + eisensteinOmega * α₂ j + (-1 - eisensteinOmega) * α₃ j) * 3⁻¹ *
            eisensteinOmega = α₃ j by
        simpa [A₀, cubicThetaT, cubicThetaTMat, Matrix.mul_apply, smul_eq_mul,
          Fin.sum_univ_three, div_eq_mul_inv] using this
      calc (α₁ j + α₂ j + α₃ j) * 3⁻¹ +
              (α₁ j + (-1 - eisensteinOmega) * α₂ j + eisensteinOmega * α₃ j) * 3⁻¹ *
                (-1 - eisensteinOmega) +
              (α₁ j + eisensteinOmega * α₂ j + (-1 - eisensteinOmega) * α₃ j) * 3⁻¹ *
                eisensteinOmega
          = α₃ j + (2 / 3 : ImagQuadField 3) * (α₂ j - α₃ j) *
              (1 + eisensteinOmega + eisensteinOmega ^ 2) := by ring
        _ = α₃ j := by rw [one_add_eisensteinOmega_add_sq]; ring
  have hrel := hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1 3 cubicThetaT
    cubicThetaT_inv_mem_intMat hP cubicThetaT_conjTranspose_mul_three_mul_self A₀ hW
    (fun p : (Fin g → ZMod 3 × ZMod 3) × (Fin g → ZMod 3) ↦ cubicRep p.1 p.2)
    (fun p ↦ cubicRep_mem p.1 p.2) (cubicRep_bijective g)
  rw [hA₀_mul, hermitianThetaChar_one 3 _ 0 hW, Fin.prod_univ_three] at hrel
  have hcol0 : (fun i : Fin g ↦ (Matrix.of fun j k ↦ ![α₁ j, α₂ j, α₃ j] k) i 0) = α₁ := rfl
  have hcol1 : (fun i : Fin g ↦ (Matrix.of fun j k ↦ ![α₁ j, α₂ j, α₃ j] k) i 1) = α₂ := rfl
  have hcol2 : (fun i : Fin g ↦ (Matrix.of fun j k ↦ ![α₁ j, α₂ j, α₃ j] k) i 2) = α₃ := rfl
  have hzero0 : (fun i : Fin g ↦ (0 : Matrix (Fin g) (Fin 3) (ImagQuadField 3)) i 0) = 0 := rfl
  have hzero1 : (fun i : Fin g ↦ (0 : Matrix (Fin g) (Fin 3) (ImagQuadField 3)) i 1) = 0 := rfl
  have hzero2 : (fun i : Fin g ↦ (0 : Matrix (Fin g) (Fin 3) (ImagQuadField 3)) i 2) = 0 := rfl
  rw [hcol0, hcol1, hcol2, hzero0, hzero1, hzero2] at hrel
  rw [hrel, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hPdiag, hermitianThetaChar_diagonal 3 (fun _ ↦ by norm_num) _ 0 hW, Fin.prod_univ_three]
  simp only [Complex.ofReal_ofNat]
  have hcols : ∀ (j : Fin g) (k : Fin 3),
      (A₀ + cubicRep r s) j k =
      ![(α₁ j + α₂ j + α₃ j + (eisensteinMod3Rep (r j) : ImagQuadField 3) -
          (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3 +
          ((-(eisensteinMod3Rep (r j)) : 𝓞 (ImagQuadField 3)) : ImagQuadField 3),
        (α₁ j + eisensteinOmega ^ 2 * α₂ j + eisensteinOmega * α₃ j +
          (eisensteinMod3Rep (r j) : ImagQuadField 3)) / 3,
        (α₁ j + eisensteinOmega * α₂ j + eisensteinOmega ^ 2 * α₃ j +
          (eisensteinMod3Rep (r j) : ImagQuadField 3) +
          (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3] k := by
    intro j k
    have hrow := congrFun (cubicRowRep_mul_invMat (r j) (s j)) k
    simp only [Matrix.add_apply, cubicRep, Matrix.mul_apply, cubicRepMat, Matrix.of_apply,
      cubicThetaT_conjTranspose_eq, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm _ (3 : ImagQuadField 3)⁻¹ _, ← Finset.mul_sum] at hrow ⊢
    rw [hrow]; fin_cases k <;> simp [A₀, div_eq_mul_inv] <;> ring
  have h0_eq : hermitianThetaVec 3 (fun j ↦ (A₀ + cubicRep r s) j 0) 0 ((3 : ℂ) • W) =
      hermitianThetaVec 3
        (fun j ↦ (α₁ j + α₂ j + α₃ j + (eisensteinMod3Rep (r j) : ImagQuadField 3) -
          (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
        0 ((3 : ℂ) • W) := by
    rw [show (fun j ↦ (A₀ + cubicRep r s) j 0) = _ from funext fun j ↦ hcols j 0]
    exact hermitianThetaVec_add_int 3 _ 0 (fun j ↦ -(eisensteinMod3Rep (r j))) _
  rw [hzero0, hzero1, hzero2,
    show (fun j ↦ (A₀ + cubicRep r s) j 1) = _ from funext fun j ↦ hcols j 1,
    show (fun j ↦ (A₀ + cubicRep r s) j 2) = _ from funext fun j ↦ hcols j 2, h0_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- **Corollary (`\label{Cor1}`, eq. (2.12))**: setting $\alpha_1 = \alpha_2 = \alpha_3 = v$ in
Proposition 2.4 yields the cube identity for $\Theta\bigl[\begin{smallmatrix} v \\ 0
\end{smallmatrix}\bigr](W)$. -/
theorem hermitianThetaVec_cubic_cube {g : ℕ}
    (v : Fin g → ImagQuadField 3)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    (hermitianThetaVec 3 v 0 W) ^ 3 =
      ∑ r : Fin g → ZMod 3 × ZMod 3, ∑ s : Fin g → ZMod 3,
        hermitianThetaVec 3
          (fun j ↦ (eisensteinMod3Rep (r j) : ImagQuadField 3) / 3)
          0 ((3 : ℂ) • W) *
        hermitianThetaVec 3
          (fun j ↦ ((eisensteinMod3Rep (r j) : ImagQuadField 3) +
            (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) *
        hermitianThetaVec 3
          (fun j ↦ v j + ((eisensteinMod3Rep (r j) : ImagQuadField 3) -
            (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) := by
  have h := hermitianThetaVec_cubic_rel_negThree v v v hW
  rw [show hermitianThetaVec 3 v 0 W * hermitianThetaVec 3 v 0 W * hermitianThetaVec 3 v 0 W =
    (hermitianThetaVec 3 v 0 W) ^ 3 by ring] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hf1 : (fun j ↦ (v j + eisensteinOmega ^ 2 * v j + eisensteinOmega * v j +
      (eisensteinMod3Rep (r j) : ImagQuadField 3)) / 3) =
      fun j ↦ (eisensteinMod3Rep (r j) : ImagQuadField 3) / 3 := funext fun j ↦ by
    linear_combination (1 / 3 : ImagQuadField 3) * (v j) * one_add_eisensteinOmega_add_sq
  have hf2 : (fun j ↦ (v j + eisensteinOmega * v j + eisensteinOmega ^ 2 * v j +
      (eisensteinMod3Rep (r j) : ImagQuadField 3) +
      (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3) =
      fun j ↦ ((eisensteinMod3Rep (r j) : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3 := funext fun j ↦ by
    linear_combination (1 / 3 : ImagQuadField 3) * (v j) * one_add_eisensteinOmega_add_sq
  have hf3 : (fun j ↦ (v j + v j + v j + (eisensteinMod3Rep (r j) : ImagQuadField 3) -
      (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3) =
      fun j ↦ v j + ((eisensteinMod3Rep (r j) : ImagQuadField 3) -
        (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3 := funext fun j ↦ by ring
  rw [hf1, hf2, hf3]

/-- **Corollary (`\label{Cor2}`, eq. (2.13))**: setting $\alpha_1 = v$,
$\alpha_2 = v + \frac{1}{\sqrt{-3}}\mathbf{1}$, and $\alpha_3 = v - \frac{1}{\sqrt{-3}}\mathbf{1}$
in Proposition 2.4 yields the shifted cubic product identity. -/
theorem hermitianThetaVec_cubic_shift_prod {g : ℕ}
    (v : Fin g → ImagQuadField 3)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaVec 3 v 0 W *
      hermitianThetaVec 3 (fun j ↦ v j + (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) 0 W *
      hermitianThetaVec 3 (fun j ↦ v j - (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) 0 W =
      ∑ r : Fin g → ZMod 3 × ZMod 3, ∑ s : Fin g → ZMod 3,
        hermitianThetaVec 3
          (fun j ↦ ((-1 : ImagQuadField 3) +
            (eisensteinMod3Rep (r j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) *
        hermitianThetaVec 3
          (fun j ↦ ((1 : ImagQuadField 3) +
            (eisensteinMod3Rep (r j) : ImagQuadField 3) +
            (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) *
        hermitianThetaVec 3
          (fun j ↦ v j + ((eisensteinMod3Rep (r j) : ImagQuadField 3) -
            (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
          0 ((3 : ℂ) • W) := by
  rw [hermitianThetaVec_cubic_rel_negThree v
    (fun j ↦ v j + (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹)
    (fun j ↦ v j - (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) hW]
  have hω_ne : (QuadraticAlgebra.omega : ImagQuadField 3) ≠ 0 := by
    intro h0; have := congrArg QuadraticAlgebra.im h0; simp at this
  have hratio : (eisensteinOmega - eisensteinOmega ^ 2) *
      (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ = 1 := by
    rw [eisensteinOmega_sub_sq, mul_inv_cancel₀ hω_ne]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hf1 : (fun j ↦ (v j +
      eisensteinOmega ^ 2 * (v j + (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) +
      eisensteinOmega * (v j - (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) +
      (eisensteinMod3Rep (r j) : ImagQuadField 3)) / 3) =
      fun j ↦ ((-1 : ImagQuadField 3) +
        (eisensteinMod3Rep (r j) : ImagQuadField 3)) / 3 := funext fun j ↦ by
    linear_combination (1 / 3 : ImagQuadField 3) * (v j) * one_add_eisensteinOmega_add_sq -
      (1 / 3 : ImagQuadField 3) * hratio
  have hf2 : (fun j ↦ (v j +
      eisensteinOmega * (v j + (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) +
      eisensteinOmega ^ 2 * (v j - (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) +
      (eisensteinMod3Rep (r j) : ImagQuadField 3) +
      (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3) =
      fun j ↦ ((1 : ImagQuadField 3) +
        (eisensteinMod3Rep (r j) : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3 := funext fun j ↦ by
    linear_combination (1 / 3 : ImagQuadField 3) * (v j) * one_add_eisensteinOmega_add_sq +
      (1 / 3 : ImagQuadField 3) * hratio
  have hf3 : (fun j ↦ (v j + (v j + (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) +
      (v j - (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) +
      (eisensteinMod3Rep (r j) : ImagQuadField 3) -
      (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3) =
      fun j ↦ v j + ((eisensteinMod3Rep (r j) : ImagQuadField 3) -
        (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3 := funext fun j ↦ by ring
  rw [hf1, hf2, hf3]

/-- **Brace theta function (`\label{ThetaBmat}`, eq. (2.14)) for $K = \mathbb{Q}(\sqrt{-3})$**:
$$\Theta\begin{Bmatrix} \rho_{11}, & \rho_{12} \\ \vdots & \vdots \\ \rho_{g1}, & \rho_{g2}
\end{Bmatrix}(W) = \Theta\begin{bmatrix} \frac{1}{3}\rho_{j,1} + \frac{1}{\sqrt{-3}}\rho_{j,2}
\\ 0 \end{bmatrix}(W)$$
for $\rho : \mathrm{Fin}\,g \to \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def hermitianThetaBraceNegThree {g : ℕ}
    (ρ : Fin g → ZMod 3 × ZMod 3) (W : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  hermitianThetaVec 3
    (fun j ↦ (3 : ImagQuadField 3)⁻¹ * ((ρ j).1.val : ImagQuadField 3) +
      (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * ((ρ j).2.val : ImagQuadField 3))
    0 W

/-- Definitional unfolding of `hermitianThetaBraceNegThree`. -/
theorem hermitianThetaBraceNegThree_def {g : ℕ}
    (ρ : Fin g → ZMod 3 × ZMod 3) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaBraceNegThree ρ W =
      hermitianThetaVec 3
        (fun j ↦ (3 : ImagQuadField 3)⁻¹ * ((ρ j).1.val : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * ((ρ j).2.val : ImagQuadField 3))
        0 W := by unfold hermitianThetaBraceNegThree; rfl

/-- Representative-shift invariance of `hermitianThetaBraceNegThree` under integer lifts. -/
theorem hermitianThetaBraceNegThree_eq_of_int_lift {g : ℕ}
    (ρ : Fin g → ZMod 3 × ZMod 3) (a b : Fin g → ℤ)
    (ha : ∀ j, (a j : ZMod 3) = (ρ j).1) (hb : ∀ j, (b j : ZMod 3) = (ρ j).2)
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec 3
        (fun j ↦ (3 : ImagQuadField 3)⁻¹ * (a j : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * (b j : ImagQuadField 3))
        0 W =
      hermitianThetaBraceNegThree ρ W := by
  rw [hermitianThetaBraceNegThree_def]
  refine hermitianThetaVec_congr_int 3 0 (fun j ↦ ?_) W
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, a j - ((ρ j).1.val : ℤ) = 3 * k₁ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a j - ((ρ j).1.val : ℤ)) 3).mp
      (by push_cast; simp [ha j])
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℤ, b j - ((ρ j).2.val : ℤ) = 3 * k₂ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (b j - ((ρ j).2.val : ℤ)) 3).mp
      (by push_cast; simp [hb j])
  have hk₁Q : (a j : ImagQuadField 3) - ((ρ j).1.val : ImagQuadField 3) = 3 * (k₁ : ℤ) := by
    exact_mod_cast hk₁
  have hk₂Q : (b j : ImagQuadField 3) - ((ρ j).2.val : ImagQuadField 3) = 3 * (k₂ : ℤ) := by
    exact_mod_cast hk₂
  have hdiff :
      ((3 : ImagQuadField 3)⁻¹ * (a j : ImagQuadField 3) +
        (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * (b j : ImagQuadField 3)) -
      ((3 : ImagQuadField 3)⁻¹ * ((ρ j).1.val : ImagQuadField 3) +
        (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * ((ρ j).2.val : ImagQuadField 3)) =
      (k₁ : ImagQuadField 3) -
        (k₂ : ImagQuadField 3) * (QuadraticAlgebra.omega : ImagQuadField 3) := by
    have h1 : (3 : ImagQuadField 3)⁻¹ *
        ((a j : ImagQuadField 3) - ((ρ j).1.val : ImagQuadField 3)) =
        (k₁ : ImagQuadField 3) := by rw [hk₁Q]; ring
    have h2 : (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ *
        ((b j : ImagQuadField 3) - ((ρ j).2.val : ImagQuadField 3)) =
        -(k₂ : ImagQuadField 3) * (QuadraticAlgebra.omega : ImagQuadField 3) := by
      have h3 : (3 : ImagQuadField 3)⁻¹ * 3 = 1 := inv_mul_cancel₀ (by norm_num)
      rw [hk₂Q, inv_sqrtNegThree_eq]
      linear_combination -(k₂ : ImagQuadField 3) * (QuadraticAlgebra.omega : ImagQuadField 3) * h3
    linear_combination h1 + h2
  rw [hdiff]
  exact (intCast_isIntegral 3 k₁).sub ((intCast_isIntegral 3 k₂).mul (omega_isIntegral 3))

/-- **Zero-characteristic cubic brace identity (eq. (2.15))**:
$$\left(\Theta\begin{Bmatrix} 0, & 0 \\ \vdots & \vdots \\ 0, & 0 \end{Bmatrix}(W)\right)^3 =
\sum_{\rho, \sigma}
\Theta\begin{Bmatrix} \rho_{j,1}, & \rho_{j,2} \end{Bmatrix}(3W) \cdot
\Theta\begin{Bmatrix} \rho_{j,1}, & \rho_{j,2} + \sigma_j \end{Bmatrix}(3W) \cdot
\Theta\begin{Bmatrix} \rho_{j,1}, & \rho_{j,2} - \sigma_j \end{Bmatrix}(3W).$$ -/
theorem hermitianThetaBraceNegThree_cube_zero {g : ℕ}
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    (hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (0 : ZMod 3))) W) ^ 3 =
      ∑ ρ : Fin g → ZMod 3 × ZMod 3, ∑ σ : Fin g → ZMod 3,
        hermitianThetaBraceNegThree ρ ((3 : ℂ) • W) *
        hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1, (ρ j).2 + σ j)) ((3 : ℂ) • W) *
        hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1, (ρ j).2 - σ j)) ((3 : ℂ) • W) := by
  have hlhs : hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (0 : ZMod 3))) W =
      hermitianThetaVec 3 (0 : Fin g → ImagQuadField 3) 0 W := by
    rw [hermitianThetaBraceNegThree_def]; congr 1; funext j; simp
  rw [hlhs, hermitianThetaVec_cubic_cube (0 : Fin g → ImagQuadField 3) hW]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hf1 : hermitianThetaVec 3
      (fun j ↦ (eisensteinMod3Rep (ρ j) : ImagQuadField 3) / 3) 0 ((3 : ℂ) • W) =
      hermitianThetaBraceNegThree ρ ((3 : ℂ) • W) := by
    simp_rw [div_three_eisensteinMod3Rep]; rw [hermitianThetaBraceNegThree_def]
  have hf2 : hermitianThetaVec 3
      (fun j ↦ ((eisensteinMod3Rep (ρ j) : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) 0 ((3 : ℂ) • W) =
      hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1, (ρ j).2 + σ j)) ((3 : ℂ) • W) := by
    rw [show (fun j ↦ ((eisensteinMod3Rep (ρ j) : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) =
        fun j ↦ (3 : ImagQuadField 3)⁻¹ * (((ρ j).1.val : ℤ) : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ *
            ((((ρ j).2.val : ℤ) + ((σ j).val : ℤ) : ℤ) : ImagQuadField 3) from funext fun j ↦ by
      rw [add_div, div_three_eisensteinMod3Rep, div_three_eisensteinSqrtNegThreeMod3Rep]
      push_cast; ring]
    exact hermitianThetaBraceNegThree_eq_of_int_lift (fun j ↦ ((ρ j).1, (ρ j).2 + σ j))
      (fun j ↦ (ρ j).1.val) (fun j ↦ ((ρ j).2.val : ℤ) + ((σ j).val : ℤ))
      (fun _ ↦ by simp) (fun _ ↦ by simp) ((3 : ℂ) • W)
  have hf3 : hermitianThetaVec 3
      (fun j ↦ (0 : Fin g → ImagQuadField 3) j +
        ((eisensteinMod3Rep (ρ j) : ImagQuadField 3) -
          (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) 0 ((3 : ℂ) • W) =
      hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1, (ρ j).2 - σ j)) ((3 : ℂ) • W) := by
    rw [show (fun j ↦ (0 : Fin g → ImagQuadField 3) j +
        ((eisensteinMod3Rep (ρ j) : ImagQuadField 3) -
          (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) =
        fun j ↦ (3 : ImagQuadField 3)⁻¹ * (((ρ j).1.val : ℤ) : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ *
            ((((ρ j).2.val : ℤ) - ((σ j).val : ℤ) : ℤ) : ImagQuadField 3) from funext fun j ↦ by
      rw [Pi.zero_apply, zero_add, sub_div, div_three_eisensteinMod3Rep,
        div_three_eisensteinSqrtNegThreeMod3Rep]; push_cast; ring]
    exact hermitianThetaBraceNegThree_eq_of_int_lift (fun j ↦ ((ρ j).1, (ρ j).2 - σ j))
      (fun j ↦ (ρ j).1.val) (fun j ↦ ((ρ j).2.val : ℤ) - ((σ j).val : ℤ))
      (fun _ ↦ by simp) (fun _ ↦ by simp) ((3 : ℂ) • W)
  rw [hf1, hf2, hf3]

/-- **Zero-characteristic shifted cubic brace identity (eq. (2.16))**:
$$\Theta\begin{Bmatrix} 0, & 0 \end{Bmatrix}(W) \cdot
\Theta\begin{Bmatrix} 0, & 1 \end{Bmatrix}(W) \cdot
\Theta\begin{Bmatrix} 0, & -1 \end{Bmatrix}(W) =
\sum_{\rho, \sigma}
\Theta\begin{Bmatrix} \rho_{j,1} - 1, & \rho_{j,2} \end{Bmatrix}(3W) \cdot
\Theta\begin{Bmatrix} \rho_{j,1} + 1, & \rho_{j,2} + \sigma_j \end{Bmatrix}(3W) \cdot
\Theta\begin{Bmatrix} \rho_{j,1}, & \rho_{j,2} - \sigma_j \end{Bmatrix}(3W).$$ -/
theorem hermitianThetaBraceNegThree_shift_prod_zero {g : ℕ}
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (0 : ZMod 3))) W *
      hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (1 : ZMod 3))) W *
      hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (-1 : ZMod 3))) W =
      ∑ ρ : Fin g → ZMod 3 × ZMod 3, ∑ σ : Fin g → ZMod 3,
        hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1 - 1, (ρ j).2)) ((3 : ℂ) • W) *
        hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1 + 1, (ρ j).2 + σ j)) ((3 : ℂ) • W) *
        hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1, (ρ j).2 - σ j)) ((3 : ℂ) • W) := by
  have hl1 : hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (0 : ZMod 3))) W =
      hermitianThetaVec 3 (0 : Fin g → ImagQuadField 3) 0 W := by
    rw [hermitianThetaBraceNegThree_def]; congr 1; funext j; simp
  have hl2 : hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (1 : ZMod 3))) W =
      hermitianThetaVec 3
        (fun j ↦ (0 : Fin g → ImagQuadField 3) j + (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹)
        0 W := by
    rw [hermitianThetaBraceNegThree_def]; congr 1; funext j
    simp [show (1 : ZMod 3).val = 1 by decide]
  have hl3 : hermitianThetaBraceNegThree (fun _ : Fin g ↦ ((0 : ZMod 3), (-1 : ZMod 3))) W =
      hermitianThetaVec 3
        (fun j ↦ (0 : Fin g → ImagQuadField 3) j - (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹)
        0 W := by
    rw [show (fun j : Fin g ↦ (0 : Fin g → ImagQuadField 3) j -
        (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹) =
        fun _ : Fin g ↦ (3 : ImagQuadField 3)⁻¹ * ((0 : ℤ) : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ * ((-1 : ℤ) : ImagQuadField 3) from
      funext fun _ ↦ by simp [sub_eq_add_neg]]
    exact (hermitianThetaBraceNegThree_eq_of_int_lift
      (fun _ : Fin g ↦ ((0 : ZMod 3), (-1 : ZMod 3))) (fun _ ↦ 0) (fun _ ↦ -1)
      (fun _ ↦ by simp) (fun _ ↦ by simp) W).symm
  rw [hl1, hl2, hl3, hermitianThetaVec_cubic_shift_prod (0 : Fin g → ImagQuadField 3) hW]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hf1 : hermitianThetaVec 3
      (fun j ↦ ((-1 : ImagQuadField 3) +
        (eisensteinMod3Rep (ρ j) : ImagQuadField 3)) / 3) 0 ((3 : ℂ) • W) =
      hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1 - 1, (ρ j).2)) ((3 : ℂ) • W) := by
    rw [show (fun j ↦ ((-1 : ImagQuadField 3) +
        (eisensteinMod3Rep (ρ j) : ImagQuadField 3)) / 3) =
        fun j ↦ (3 : ImagQuadField 3)⁻¹ * ((((ρ j).1.val : ℤ) - 1 : ℤ) : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ *
            (((ρ j).2.val : ℤ) : ImagQuadField 3) from
      funext fun j ↦ by rw [add_div, div_three_eisensteinMod3Rep]; push_cast; ring]
    exact hermitianThetaBraceNegThree_eq_of_int_lift (fun j ↦ ((ρ j).1 - 1, (ρ j).2))
      (fun j ↦ ((ρ j).1.val : ℤ) - 1) (fun j ↦ (ρ j).2.val)
      (fun _ ↦ by simp) (fun _ ↦ by simp) ((3 : ℂ) • W)
  have hf2 : hermitianThetaVec 3
      (fun j ↦ ((1 : ImagQuadField 3) +
        (eisensteinMod3Rep (ρ j) : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) 0 ((3 : ℂ) • W) =
      hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1 + 1, (ρ j).2 + σ j)) ((3 : ℂ) • W) := by
    rw [show (fun j ↦ ((1 : ImagQuadField 3) +
        (eisensteinMod3Rep (ρ j) : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) =
        fun j ↦ (3 : ImagQuadField 3)⁻¹ * ((((ρ j).1.val : ℤ) + 1 : ℤ) : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ *
            ((((ρ j).2.val : ℤ) + ((σ j).val : ℤ) : ℤ) : ImagQuadField 3) from funext fun j ↦ by
      rw [add_div, add_div, div_three_eisensteinMod3Rep, div_three_eisensteinSqrtNegThreeMod3Rep]
      push_cast; ring]
    exact hermitianThetaBraceNegThree_eq_of_int_lift (fun j ↦ ((ρ j).1 + 1, (ρ j).2 + σ j))
      (fun j ↦ ((ρ j).1.val : ℤ) + 1) (fun j ↦ ((ρ j).2.val : ℤ) + ((σ j).val : ℤ))
      (fun _ ↦ by simp) (fun _ ↦ by simp) ((3 : ℂ) • W)
  have hf3 : hermitianThetaVec 3
      (fun j ↦ (0 : Fin g → ImagQuadField 3) j +
        ((eisensteinMod3Rep (ρ j) : ImagQuadField 3) -
          (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) 0 ((3 : ℂ) • W) =
      hermitianThetaBraceNegThree (fun j ↦ ((ρ j).1, (ρ j).2 - σ j)) ((3 : ℂ) • W) := by
    rw [show (fun j ↦ (0 : Fin g → ImagQuadField 3) j +
        ((eisensteinMod3Rep (ρ j) : ImagQuadField 3) -
          (eisensteinSqrtNegThreeMod3Rep (σ j) : ImagQuadField 3)) / 3) =
        fun j ↦ (3 : ImagQuadField 3)⁻¹ * (((ρ j).1.val : ℤ) : ImagQuadField 3) +
          (QuadraticAlgebra.omega : ImagQuadField 3)⁻¹ *
            ((((ρ j).2.val : ℤ) - ((σ j).val : ℤ) : ℤ) : ImagQuadField 3) from funext fun j ↦ by
      rw [Pi.zero_apply, zero_add, sub_div, div_three_eisensteinMod3Rep,
        div_three_eisensteinSqrtNegThreeMod3Rep]; push_cast; ring]
    exact hermitianThetaBraceNegThree_eq_of_int_lift (fun j ↦ ((ρ j).1, (ρ j).2 - σ j))
      (fun j ↦ (ρ j).1.val) (fun j ↦ ((ρ j).2.val : ℤ) - ((σ j).val : ℤ))
      (fun _ ↦ by simp) (fun _ ↦ by simp) ((3 : ℂ) • W)
  rw [hf1, hf2, hf3]

end CubicEisenstein


section NonVacuityCubic

private lemma pos_re_and_zero_im_pow_hermitianThetaVec_zero_I_smul_one
    (d : ℕ) [NeZero d] (k : ℕ) :
    let z := (hermitianThetaVec d (0 : Fin 1 → ImagQuadField d) 0
      (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) ^ k
    0 < z.re ∧ z.im = 0 := by
  dsimp only
  have h1 : (((1 : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
      Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simp
  have him0 : (hermitianThetaVec d (0 : Fin 1 → ImagQuadField d) 0
      (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))).im = 0 := by
    rw [← h1]; exact im_hermitianThetaVec_zero_ofReal_smul_I_smul_one d 0 zero_lt_one
  have hre0 : 0 < (hermitianThetaVec d (0 : Fin 1 → ImagQuadField d) 0
      (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))).re := by
    rw [← h1]; exact re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_pos d 0 zero_lt_one
  set z₀ := hermitianThetaVec d (0 : Fin 1 → ImagQuadField d) 0
    (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hz₀ : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simpa using him0)
  rw [hz₀, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨pow_pos hre0 k, rfl⟩

/-- **Intended-domain non-vacuity for the cubic relation (Proposition 2.4 / eq. (2.12))**:
at $g = 1$ and $W = i I_1 \in \mathbb{H}_{\mathrm{I}}^{(1)}$, both sides of
`hermitianThetaVec_cubic_cube` at $v = 0$ agree and have strictly positive real part and zero
imaginary part. -/
theorem nonvacuity_cubic_rel_negThree :
    let W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let lhs := (hermitianThetaVec 3 (0 : Fin 1 → ImagQuadField 3) 0 W) ^ 3
    let rhs := ∑ r : Fin 1 → ZMod 3 × ZMod 3, ∑ s : Fin 1 → ZMod 3,
      hermitianThetaVec 3 (fun j ↦ (eisensteinMod3Rep (r j) : ImagQuadField 3) / 3)
        0 ((3 : ℂ) • W) *
      hermitianThetaVec 3 (fun j ↦ ((eisensteinMod3Rep (r j) : ImagQuadField 3) +
        (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
        0 ((3 : ℂ) • W) *
      hermitianThetaVec 3 (fun j ↦ ((eisensteinMod3Rep (r j) : ImagQuadField 3) -
        (eisensteinSqrtNegThreeMod3Rep (s j) : ImagQuadField 3)) / 3)
        0 ((3 : ℂ) • W)
    W.IsHermitianUpperHalf ∧ lhs = rhs ∧ 0 < rhs.re ∧ rhs.im = 0 := by
  dsimp only
  have hW : (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)).IsHermitianUpperHalf :=
    Matrix.IsHermitianUpperHalf.I_smul_one
  have heq := hermitianThetaVec_cubic_cube (0 : Fin 1 → ImagQuadField 3) hW
  simp only [Pi.zero_apply, zero_add] at heq
  obtain ⟨hpos, him⟩ := pos_re_and_zero_im_pow_hermitianThetaVec_zero_I_smul_one 3 3
  exact ⟨hW, heq, heq ▸ hpos, heq ▸ him⟩


end NonVacuityCubic

end Papers.arxiv_2301_09243

end
