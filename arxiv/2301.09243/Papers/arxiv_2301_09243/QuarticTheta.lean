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
public import Papers.arxiv_2301_09243.CubicTheta

/-!
# Quartic Theta Relations for $K = \mathbb{Q}(\sqrt{-1})$

This module formalizes Section 2.4 of Nagano (`arXiv:2301.09243`, lines 1382–1525), deriving
explicit quartic theta relations over the Gaussian field $K = \mathbb{Q}(\sqrt{-1})$, together
with the zero-characteristic brace-matrix specialization and an intended-domain non-vacuity
witness on $\mathbb{H}_{\mathrm{I}}^{(1)}$:

1. **Quartic theta relations for $K = \mathbb{Q}(\sqrt{-1})$ (Section 2.4)**:
   `gaussianI` ($i = \sqrt{-1} \in \mathbb{Z}[i]^\times$), `gaussianMod4Rep`,
   `gaussianTwoMod4Rep`, `quarticThetaT`, `hermitianThetaVec_quartic_rel_negOne`
   (Proposition 2.5), brace theta `hermitianThetaBraceNegOne`
   (`\label{ThetaBmat1}`, eq. (2.18)), and the zero-characteristic quartic brace identity
   `hermitianThetaBraceNegOne_fourth_zero` (eq. (2.19)).
2. **Intended-domain non-vacuity check**:
   `nonvacuity_quartic_rel_negOne` verifies at $g = 1$ and
   $W = i I_1 \in \mathbb{H}_{\mathrm{I}}^{(1)}$ that the quartic identity is inhabited and its
   common value is a strictly positive real number.

## Main declarations

* `gaussianI`, `gaussianIUnit`, `gaussianMod4Rep`, `gaussianTwoMod4Rep`
* `quarticThetaT`, `hermitianThetaVec_quartic_rel_negOne`
* `hermitianThetaBraceNegOne`, `hermitianThetaBraceNegOne_fourth_zero`
* `nonvacuity_quartic_rel_negOne`

## Source correspondence

* Section 2.4 setup & Proposition 2.5 (`\label{PropG}`, lines 1382–1461):
  `gaussianI`, `gaussianIUnit`, `gaussianMod4Rep`, `gaussianTwoMod4Rep`,
  `quarticThetaT`, `hermitianThetaVec_quartic_rel_negOne`.
* Brace theta `\label{ThetaBmat1}` (eq. (2.18), lines 1470–1488) and quartic brace identity
  (eq. (2.19), lines 1494–1524): `hermitianThetaBraceNegOne`,
  `hermitianThetaBraceNegOne_fourth_zero`.

## Formalization Notes

None.
-/
public section

open Complex Filter Matrix NumberField Polynomial
open scoped ComplexOrder Matrix QuadraticAlgebra

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 1. Arithmetic & Residue Helpers for $K = \mathbb{Q}(\sqrt{-1})$ -/

section QuarticHelpers

private lemma intCast_isIntegral (d : ℕ) (k : ℤ) : IsIntegral ℤ (k : ImagQuadField d) :=
  ⟨X - C k, monic_X_sub_C k, by simp⟩

private lemma exists_int_lift_zmod_val {n : ℕ} [NeZero n] (a : ℤ) :
    ∃ q : ℤ, (((a : ZMod n).val : ℤ)) = a + (n : ℤ) * q := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((a : ZMod n).val : ℤ) - a) n).mp
    (by push_cast; simp)
  exact ⟨q, by linarith⟩

private lemma zmod_eq_of_nat_dvd_val_sub {n : ℕ} [NeZero n] {x y : ZMod n}
    (h : (n : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ)) : x = y := by
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h

end QuarticHelpers

/-! ### 2. Quartic Theta Relations for $K = \mathbb{Q}(\sqrt{-1})$ (Section 2.4) -/

section QuarticGaussian

private lemma squarefree_one_nat' : Squarefree (1 : ℕ) := squarefree_one

private lemma mod_four_neg_one : (-(1 : ℤ)) % 4 ≠ 1 := by decide

/-- Imaginary unit $i = \sqrt{-1} \in \mathbb{Q}(\sqrt{-1})$. -/
def gaussianI : ImagQuadField 1 := QuadraticAlgebra.omega

/-- Definitional unfolding of `gaussianI`. -/
theorem gaussianI_def : gaussianI = QuadraticAlgebra.omega := by unfold gaussianI; rfl

/-- Quadratic relation $i^2 = -1$ in `ImagQuadField 1`. -/
@[simp] theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  rw [gaussianI_def]; apply QuadraticAlgebra.ext <;> simp [sq]

/-- Quadratic conjugation $\overline{i} = -i$. -/
@[simp] theorem star_gaussianI : star gaussianI = -gaussianI := by
  rw [gaussianI_def]; apply QuadraticAlgebra.ext <;> simp

/-- `gaussianI` is an algebraic integer in $\mathbb{Z}[i]$. -/
theorem isIntegral_gaussianI : IsIntegral ℤ gaussianI := by
  rw [gaussianI_def, ← coe_imagQuadDelta_of_mod_four_ne_one squarefree_one_nat' mod_four_neg_one]
  exact RingOfIntegers.isIntegral_coe _

/-- `gaussianI` as an element of $\mathbb{Z}[i] = \mathfrak{O}_{\mathbb{Q}(\sqrt{-1})}$. -/
noncomputable def gaussianIInt : 𝓞 (ImagQuadField 1) :=
  ⟨gaussianI, isIntegral_gaussianI⟩

/-- Coercion of `gaussianIInt` to `ImagQuadField 1`. -/
@[simp] theorem coe_gaussianIInt : (gaussianIInt : ImagQuadField 1) = gaussianI := by
  unfold gaussianIInt; rfl

/-- `gaussianI` as a unit in $\mathbb{Z}[i]^\times$ with inverse $-i$. -/
noncomputable def gaussianIUnit : (𝓞 (ImagQuadField 1))ˣ where
  val := gaussianIInt
  inv := -gaussianIInt
  val_inv := Subtype.ext (by
    calc gaussianI * -gaussianI = -(gaussianI ^ 2) := by ring
      _ = 1 := by rw [gaussianI_sq]; ring)
  inv_val := Subtype.ext (by
    calc -gaussianI * gaussianI = -(gaussianI ^ 2) := by ring
      _ = 1 := by rw [gaussianI_sq]; ring)

/-- Coercion of `gaussianIUnit` to `ImagQuadField 1`. -/
@[simp] theorem coe_gaussianIUnit :
    ((gaussianIUnit : 𝓞 (ImagQuadField 1)) : ImagQuadField 1) = gaussianI := by
  unfold gaussianIUnit gaussianIInt; rfl

/-- Explicit representative in $\mathbb{Z}[i]$ for a residue class
$r = (r_1, r_2) \in \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \simeq
\mathfrak{O}_K / 4\mathfrak{O}_K$, given by $r_1.\mathrm{val} + r_2.\mathrm{val} \cdot i$. -/
noncomputable def gaussianMod4Rep (r : ZMod 4 × ZMod 4) : 𝓞 (ImagQuadField 1) :=
  (r.1.val : 𝓞 (ImagQuadField 1)) + (r.2.val : 𝓞 (ImagQuadField 1)) * gaussianIInt

/-- Coercion formula for `gaussianMod4Rep`. -/
theorem coe_gaussianMod4Rep (r : ZMod 4 × ZMod 4) :
    (gaussianMod4Rep r : ImagQuadField 1) =
      (r.1.val : ImagQuadField 1) + (r.2.val : ImagQuadField 1) * gaussianI := by
  unfold gaussianMod4Rep
  push_cast [coe_gaussianIInt]
  rfl

/-- Explicit representative in $2\mathbb{Z}[i]$ for a residue class
$s = (s_1, s_2) \in \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \simeq
2\mathfrak{O}_K / 4\mathfrak{O}_K$, given by $2(s_1.\mathrm{val} + s_2.\mathrm{val} \cdot i)$. -/
noncomputable def gaussianTwoMod4Rep (s : ZMod 2 × ZMod 2) : 𝓞 (ImagQuadField 1) :=
  2 * ((s.1.val : 𝓞 (ImagQuadField 1)) + (s.2.val : 𝓞 (ImagQuadField 1)) * gaussianIInt)

/-- Coercion formula for `gaussianTwoMod4Rep`. -/
theorem coe_gaussianTwoMod4Rep (s : ZMod 2 × ZMod 2) :
    (gaussianTwoMod4Rep s : ImagQuadField 1) =
      2 * ((s.1.val : ImagQuadField 1) + (s.2.val : ImagQuadField 1) * gaussianI) := by
  unfold gaussianTwoMod4Rep
  push_cast [coe_gaussianIInt]
  rfl

private lemma gaussian_isIntegral_iff_coords (z : ImagQuadField 1) :
    IsIntegral ℤ z ↔ ∃ a b : ℤ,
      z = (a : ImagQuadField 1) + (b : ImagQuadField 1) * gaussianI := by
  rw [isIntegral_iff_exists_int_add_mul_imagQuadDelta squarefree_one_nat' z,
    coe_imagQuadDelta_of_mod_four_ne_one squarefree_one_nat' mod_four_neg_one, gaussianI_def]

private lemma gaussian_coords_unique {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ImagQuadField 1) + (b₁ : ImagQuadField 1) * gaussianI =
      (a₂ : ImagQuadField 1) + (b₂ : ImagQuadField 1) * gaussianI) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  rw [gaussianI_def] at hre him
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.im_omega] at hre him
  exact ⟨by exact_mod_cast (by linarith : (a₁ : ℚ) = (a₂ : ℚ)),
    by exact_mod_cast (by linarith : (b₁ : ℚ) = (b₂ : ℚ))⟩

private lemma gaussian_div_four_isIntegral_iff (x : ImagQuadField 1) :
    IsIntegral ℤ (x / 4) ↔ ∃ a b : ℤ,
      x = (4 * a : ℤ) + (4 * b : ℤ) * gaussianI := by
  rw [gaussian_isIntegral_iff_coords]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩, fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩⟩
  · rw [div_eq_iff (by norm_num : (4 : ImagQuadField 1) ≠ 0)] at hab
    push_cast; linear_combination hab
  · rw [div_eq_iff (by norm_num : (4 : ImagQuadField 1) ≠ 0)]
    push_cast at hab; linear_combination hab

/-- The $4 \times 4$ transformation matrix
$T = \frac{1}{4}\begin{pmatrix} 1 & i & i & -1 \\ i & 1 & -1 & i \\ -i & 1 & -1 & -i \\
1 & -i & -i & -1 \end{pmatrix}$ of Section 2.4. -/
def quarticThetaTMat : Matrix (Fin 4) (Fin 4) (ImagQuadField 1) :=
  (4 : ImagQuadField 1)⁻¹ •
    !![1, gaussianI, gaussianI, -1;
       gaussianI, 1, -1, gaussianI;
       -gaussianI, 1, -1, -gaussianI;
       1, -gaussianI, -gaussianI, -1]

/-- Explicit inverse $T^{-1} = 4 {}^t\overline{T} =
\begin{pmatrix} 1 & -i & i & 1 \\ -i & 1 & 1 & i \\ -i & -1 & -1 & i \\ -1 & -i & i & -1
\end{pmatrix}$. -/
def quarticThetaTInvMat : Matrix (Fin 4) (Fin 4) (ImagQuadField 1) :=
  !![1, -gaussianI, gaussianI, 1;
     -gaussianI, 1, 1, gaussianI;
     -gaussianI, -1, -1, gaussianI;
     -1, -gaussianI, gaussianI, -1]

private lemma quarticThetaTMat_mul_inv : quarticThetaTMat * quarticThetaTInvMat = 1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp only [quarticThetaTMat, quarticThetaTInvMat, gaussianI_def, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.re_inv,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.im_inv, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.im_omega, QuadraticAlgebra.norm_def] <;>
      norm_num)

private lemma quarticThetaTInvMat_mul_self : quarticThetaTInvMat * quarticThetaTMat = 1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp only [quarticThetaTMat, quarticThetaTInvMat, gaussianI_def, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.re_inv,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.im_inv, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.im_omega, QuadraticAlgebra.norm_def] <;>
      norm_num)

/-- `quarticThetaTMat` as an invertible matrix in $\mathrm{GL}_4(\mathbb{Q}(\sqrt{-1}))$. -/
def quarticThetaT : GL (Fin 4) (ImagQuadField 1) where
  val := quarticThetaTMat
  inv := quarticThetaTInvMat
  val_inv := quarticThetaTMat_mul_inv
  inv_val := quarticThetaTInvMat_mul_self

private lemma quarticThetaT_conjTranspose_eq :
    (quarticThetaT.val)ᴴ = (4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [quarticThetaT, quarticThetaTMat,
      quarticThetaTInvMat, gaussianI_def, Matrix.conjTranspose_apply])

private lemma quarticThetaTInv_conjTranspose_eq :
    (quarticThetaT⁻¹.val)ᴴ = (4 : ImagQuadField 1) • quarticThetaT.val := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [quarticThetaT, quarticThetaTMat,
      quarticThetaTInvMat, gaussianI_def, Matrix.conjTranspose_apply])

private lemma quarticThetaT_conjTranspose_mul_four_mul_self :
    (mapImagQuadComplex 1 quarticThetaT.val)ᴴ * ((4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
      mapImagQuadComplex 1 quarticThetaT.val = 1 := by
  have h1 : (mapImagQuadComplex 1 quarticThetaT.val)ᴴ *
      ((4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      mapImagQuadComplex 1 quarticThetaTInvMat := by
    rw [mapImagQuadComplex_conjTranspose, quarticThetaT_conjTranspose_eq]
    ext i j; simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      mapImagQuadComplex_def, Matrix.map_apply, map_ofNat]; ring
  rw [h1, mapImagQuadComplex_mul, show quarticThetaTInvMat * quarticThetaT.val = 1 from
    quarticThetaTInvMat_mul_self]
  exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private noncomputable def quarticRowRep (r : ZMod 4 × ZMod 4) (s₁ s₂ : ZMod 2 × ZMod 2) :
    Fin 4 → ImagQuadField 1 :=
  let r₀ : ImagQuadField 1 := (gaussianMod4Rep r : ImagQuadField 1)
  let h₁ : ImagQuadField 1 :=
    (s₁.1.val : ImagQuadField 1) + (s₁.2.val : ImagQuadField 1) * gaussianI
  let h₂ : ImagQuadField 1 :=
    (s₂.1.val : ImagQuadField 1) + (s₂.2.val : ImagQuadField 1) * gaussianI
  ![0, h₂, gaussianI * r₀ - h₁, gaussianI * h₁ - gaussianI * h₂]

private lemma quarticRowRep_mem_int (r : ZMod 4 × ZMod 4) (s₁ s₂ : ZMod 2 × ZMod 2) (k : Fin 4) :
    IsIntegral ℤ (quarticRowRep r s₁ s₂ k) := by
  have hh₁ : IsIntegral ℤ
      ((s₁.1.val : ImagQuadField 1) + (s₁.2.val : ImagQuadField 1) * gaussianI) :=
    (intCast_isIntegral 1 _).add ((intCast_isIntegral 1 _).mul isIntegral_gaussianI)
  have hh₂ : IsIntegral ℤ
      ((s₂.1.val : ImagQuadField 1) + (s₂.2.val : ImagQuadField 1) * gaussianI) :=
    (intCast_isIntegral 1 _).add ((intCast_isIntegral 1 _).mul isIntegral_gaussianI)
  fin_cases k <;> simp only [quarticRowRep]
  · exact isIntegral_zero
  · exact hh₂
  · exact (isIntegral_gaussianI.mul (RingOfIntegers.isIntegral_coe _)).sub hh₁
  · exact (isIntegral_gaussianI.mul hh₁).sub (isIntegral_gaussianI.mul hh₂)

private lemma quarticThetaT_inv_mem_intMat :
    (quarticThetaT)⁻¹.val ∈ intMatAddSubgroup 1 4 4 := by
  rw [mem_intMatAddSubgroup_iff]; intro i j
  change IsIntegral ℤ (quarticThetaTInvMat i j)
  fin_cases i <;> fin_cases j <;> simp only [quarticThetaTInvMat]
  all_goals
    first | exact isIntegral_one | exact isIntegral_one.neg |
      exact isIntegral_gaussianI | exact isIntegral_gaussianI.neg

private lemma quarticRowRep_mul_invMat (r : ZMod 4 × ZMod 4) (s₁ s₂ : ZMod 2 × ZMod 2) :
    let r₀ : ImagQuadField 1 := (gaussianMod4Rep r : ImagQuadField 1)
    let u₁ : ImagQuadField 1 := (gaussianTwoMod4Rep s₁ : ImagQuadField 1)
    let u₂ : ImagQuadField 1 := (gaussianTwoMod4Rep s₂ : ImagQuadField 1)
    (fun k ↦ ∑ l : Fin 4, quarticRowRep r s₁ s₂ l * quarticThetaTInvMat l k) =
      ![r₀, -gaussianI * r₀ + u₁, -gaussianI * r₀ + u₂,
        -r₀ - gaussianI * u₁ + gaussianI * u₂] := by
  dsimp only; apply _root_.funext; intro k; fin_cases k <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [quarticRowRep, quarticThetaTInvMat,
      gaussianI_def, coe_gaussianMod4Rep, coe_gaussianTwoMod4Rep, Fin.sum_univ_four] <;> ring)

private lemma quartic_row_decomp_exists (n : Fin 4 → 𝓞 (ImagQuadField 1)) :
    ∃ (r : ZMod 4 × ZMod 4) (s₁ s₂ : ZMod 2 × ZMod 2),
      ∀ k : Fin 4, IsIntegral ℤ
        (∑ l : Fin 4,
          ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) * (quarticThetaT.val)ᴴ l k) := by
  let w₀ : ImagQuadField 1 := (n 0 : ImagQuadField 1) -
    gaussianI * (n 1 : ImagQuadField 1) - gaussianI * (n 2 : ImagQuadField 1) -
    (n 3 : ImagQuadField 1)
  let w₁ : ImagQuadField 1 := -gaussianI * (n 0 : ImagQuadField 1) +
    (n 1 : ImagQuadField 1) - (n 2 : ImagQuadField 1) - gaussianI * (n 3 : ImagQuadField 1)
  let w₂ : ImagQuadField 1 := gaussianI * (n 0 : ImagQuadField 1) +
    (n 1 : ImagQuadField 1) - (n 2 : ImagQuadField 1) + gaussianI * (n 3 : ImagQuadField 1)
  let w₃ : ImagQuadField 1 := (n 0 : ImagQuadField 1) +
    gaussianI * (n 1 : ImagQuadField 1) + gaussianI * (n 2 : ImagQuadField 1) -
    (n 3 : ImagQuadField 1)
  obtain ⟨a₀, b₀, ha₀b₀⟩ := (gaussian_isIntegral_iff_coords w₀).mp
    ((((RingOfIntegers.isIntegral_coe _).sub
      (isIntegral_gaussianI.mul (RingOfIntegers.isIntegral_coe _))).sub
      (isIntegral_gaussianI.mul (RingOfIntegers.isIntegral_coe _))).sub
      (RingOfIntegers.isIntegral_coe _))
  let r : ZMod 4 × ZMod 4 := (((a₀ : ℤ) : ZMod 4), ((b₀ : ℤ) : ZMod 4))
  obtain ⟨qa, hqa⟩ := exists_int_lift_zmod_val (n := 4) a₀
  obtain ⟨qb, hqb⟩ := exists_int_lift_zmod_val (n := 4) b₀
  have h13_int : IsIntegral ℤ ((n 1 : ImagQuadField 1) - gaussianI * (n 3 : ImagQuadField 1)) :=
    (RingOfIntegers.isIntegral_coe _).sub
      (isIntegral_gaussianI.mul (RingOfIntegers.isIntegral_coe _))
  obtain ⟨c₁, d₁, hc₁d₁⟩ := (gaussian_isIntegral_iff_coords _).mp h13_int
  have h01_int : IsIntegral ℤ (gaussianI * (n 0 : ImagQuadField 1) + (n 1 : ImagQuadField 1)) :=
    (isIntegral_gaussianI.mul (RingOfIntegers.isIntegral_coe _)).add
      (RingOfIntegers.isIntegral_coe _)
  obtain ⟨c₂, d₂, hc₂d₂⟩ := (gaussian_isIntegral_iff_coords _).mp h01_int
  let s₁ : ZMod 2 × ZMod 2 := (((c₁ : ℤ) : ZMod 2), ((d₁ : ℤ) : ZMod 2))
  let s₂ : ZMod 2 × ZMod 2 := (((c₂ : ℤ) : ZMod 2), ((d₂ : ℤ) : ZMod 2))
  obtain ⟨qc₁, hqc₁⟩ := exists_int_lift_zmod_val (n := 2) c₁
  obtain ⟨qd₁, hqd₁⟩ := exists_int_lift_zmod_val (n := 2) d₁
  obtain ⟨qc₂, hqc₂⟩ := exists_int_lift_zmod_val (n := 2) c₂
  obtain ⟨qd₂, hqd₂⟩ := exists_int_lift_zmod_val (n := 2) d₂
  let r₀ : ImagQuadField 1 := (gaussianMod4Rep r : ImagQuadField 1)
  let u₁ : ImagQuadField 1 := (gaussianTwoMod4Rep s₁ : ImagQuadField 1)
  let u₂ : ImagQuadField 1 := (gaussianTwoMod4Rep s₂ : ImagQuadField 1)
  have hw₀_sub : IsIntegral ℤ ((w₀ - r₀) / 4) := by
    rw [gaussian_div_four_isIntegral_iff]; refine ⟨-qa, -qb, ?_⟩
    have hqaQ : ((r.1.val : ℤ) : ImagQuadField 1) = (a₀ : ℤ) + 4 * (qa : ℤ) := by
      exact_mod_cast hqa
    have hqbQ : ((r.2.val : ℤ) : ImagQuadField 1) = (b₀ : ℤ) + 4 * (qb : ℤ) := by
      exact_mod_cast hqb
    dsimp only [r₀]; rw [coe_gaussianMod4Rep]; push_cast at hqaQ hqbQ ⊢
    rw [ha₀b₀, hqaQ, hqbQ]; ring
  have hw₁_sub : IsIntegral ℤ ((w₁ - (-gaussianI * r₀ + u₁)) / 4) := by
    rw [show (w₁ - (-gaussianI * r₀ + u₁)) / 4 = -gaussianI * ((w₀ - r₀) / 4) +
        (2 * ((n 1 : ImagQuadField 1) - gaussianI * (n 3 : ImagQuadField 1)) - u₁) / 4 by
      dsimp only [w₁, w₀]
      linear_combination -(1 / 4 : ImagQuadField 1) *
        ((n 1 : ImagQuadField 1) + (n 2 : ImagQuadField 1)) * gaussianI_sq]
    refine (isIntegral_gaussianI.neg.mul hw₀_sub).add ?_
    rw [gaussian_div_four_isIntegral_iff]; refine ⟨-qc₁, -qd₁, ?_⟩
    have hqc₁Q : ((s₁.1.val : ℤ) : ImagQuadField 1) = (c₁ : ℤ) + 2 * (qc₁ : ℤ) := by
      exact_mod_cast hqc₁
    have hqd₁Q : ((s₁.2.val : ℤ) : ImagQuadField 1) = (d₁ : ℤ) + 2 * (qd₁ : ℤ) := by
      exact_mod_cast hqd₁
    dsimp only [u₁]; rw [coe_gaussianTwoMod4Rep]; push_cast at hqc₁Q hqd₁Q ⊢
    rw [hc₁d₁, hqc₁Q, hqd₁Q]; ring
  have hw₂_sub : IsIntegral ℤ ((w₂ - (-gaussianI * r₀ + u₂)) / 4) := by
    rw [show (w₂ - (-gaussianI * r₀ + u₂)) / 4 = -gaussianI * ((w₀ - r₀) / 4) +
        (2 * (gaussianI * (n 0 : ImagQuadField 1) + (n 1 : ImagQuadField 1)) - u₂) / 4 by
      dsimp only [w₂, w₀]
      linear_combination -(1 / 4 : ImagQuadField 1) *
        ((n 1 : ImagQuadField 1) + (n 2 : ImagQuadField 1)) * gaussianI_sq]
    refine (isIntegral_gaussianI.neg.mul hw₀_sub).add ?_
    rw [gaussian_div_four_isIntegral_iff]; refine ⟨-qc₂, -qd₂, ?_⟩
    have hqc₂Q : ((s₂.1.val : ℤ) : ImagQuadField 1) = (c₂ : ℤ) + 2 * (qc₂ : ℤ) := by
      exact_mod_cast hqc₂
    have hqd₂Q : ((s₂.2.val : ℤ) : ImagQuadField 1) = (d₂ : ℤ) + 2 * (qd₂ : ℤ) := by
      exact_mod_cast hqd₂
    dsimp only [u₂]; rw [coe_gaussianTwoMod4Rep]; push_cast at hqc₂Q hqd₂Q ⊢
    rw [hc₂d₂, hqc₂Q, hqd₂Q]; ring
  have hh₁_int : IsIntegral ℤ
      ((s₁.1.val : ImagQuadField 1) + (s₁.2.val : ImagQuadField 1) * gaussianI) :=
    (intCast_isIntegral 1 _).add ((intCast_isIntegral 1 _).mul isIntegral_gaussianI)
  have hh₂_int : IsIntegral ℤ
      ((s₂.1.val : ImagQuadField 1) + (s₂.2.val : ImagQuadField 1) * gaussianI) :=
    (intCast_isIntegral 1 _).add ((intCast_isIntegral 1 _).mul isIntegral_gaussianI)
  have hw₃_sub : IsIntegral ℤ ((w₃ - (-r₀ - gaussianI * u₁ + gaussianI * u₂)) / 4) := by
    rw [show (w₃ - (-r₀ - gaussianI * u₁ + gaussianI * u₂)) / 4 =
        -((w₀ - r₀) / 4) + gaussianI * ((w₁ - (-gaussianI * r₀ + u₁)) / 4) -
          gaussianI * ((w₂ - (-gaussianI * r₀ + u₂)) / 4) - (n 3 : ImagQuadField 1) +
          gaussianI *
            ((s₁.1.val : ImagQuadField 1) + (s₁.2.val : ImagQuadField 1) * gaussianI) -
          gaussianI *
            ((s₂.1.val : ImagQuadField 1) + (s₂.2.val : ImagQuadField 1) * gaussianI) by
      dsimp only [w₃, w₀, w₁, w₂, u₁, u₂]
      simp only [coe_gaussianTwoMod4Rep]
      linear_combination (1 / 2 : ImagQuadField 1) *
        ((n 0 : ImagQuadField 1) + (n 3 : ImagQuadField 1)) * gaussianI_sq]
    exact (((((hw₀_sub.neg.add (isIntegral_gaussianI.mul hw₁_sub)).sub
      (isIntegral_gaussianI.mul hw₂_sub)).sub (RingOfIntegers.isIntegral_coe _)).add
      (isIntegral_gaussianI.mul hh₁_int)).sub (isIntegral_gaussianI.mul hh₂_int))
  refine ⟨r, s₁, s₂, fun k ↦ ?_⟩
  rw [quarticThetaT_conjTranspose_eq]
  fin_cases k
  · have heq : (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 0) = (w₀ - r₀) / 4 := by
      dsimp only [w₀, r₀, quarticRowRep]; simp only [coe_gaussianMod4Rep]
      simp only [quarticThetaTInvMat, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, div_eq_mul_inv]
      linear_combination ((1 / 4 : ImagQuadField 1) * (r.1.val : ImagQuadField 1) +
        (1 / 4 : ImagQuadField 1) * (r.2.val : ImagQuadField 1) * gaussianI) * gaussianI_sq
    simpa only [Fin.zero_eta] using (by rwa [heq] : IsIntegral ℤ
      (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 0))
  · have heq : (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 1) =
        (w₁ - (-gaussianI * r₀ + u₁)) / 4 := by
      dsimp only [w₁, r₀, u₁, quarticRowRep]
      simp only [coe_gaussianMod4Rep, coe_gaussianTwoMod4Rep]
      simp only [quarticThetaTInvMat, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, div_eq_mul_inv]
      linear_combination ((1 / 4 : ImagQuadField 1) *
          ((s₁.1.val : ImagQuadField 1) + (s₁.2.val : ImagQuadField 1) * gaussianI) -
        (1 / 4 : ImagQuadField 1) *
          ((s₂.1.val : ImagQuadField 1) + (s₂.2.val : ImagQuadField 1) * gaussianI)) *
        gaussianI_sq
    simpa only [Fin.mk_one] using (by rwa [heq] : IsIntegral ℤ
      (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 1))
  · have heq : (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 2) =
        (w₂ - (-gaussianI * r₀ + u₂)) / 4 := by
      dsimp only [w₂, r₀, u₂, quarticRowRep]
      simp only [coe_gaussianMod4Rep, coe_gaussianTwoMod4Rep]
      simp only [quarticThetaTInvMat, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, div_eq_mul_inv]
      linear_combination (-(1 / 4 : ImagQuadField 1) *
          ((s₁.1.val : ImagQuadField 1) + (s₁.2.val : ImagQuadField 1) * gaussianI) +
        (1 / 4 : ImagQuadField 1) *
          ((s₂.1.val : ImagQuadField 1) + (s₂.2.val : ImagQuadField 1) * gaussianI)) *
        gaussianI_sq
    simpa only [Fin.reduceFinMk] using (by rwa [heq] : IsIntegral ℤ
      (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 2))
  · have heq : (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 3) =
        (w₃ - (-r₀ - gaussianI * u₁ + gaussianI * u₂)) / 4 := by
      dsimp only [w₃, r₀, u₁, u₂, quarticRowRep]
      simp only [coe_gaussianMod4Rep, coe_gaussianTwoMod4Rep]
      simp only [quarticThetaTInvMat, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, div_eq_mul_inv]
      linear_combination (-(1 / 4 : ImagQuadField 1) * (r.1.val : ImagQuadField 1) -
        (1 / 4 : ImagQuadField 1) * (r.2.val : ImagQuadField 1) * gaussianI) * gaussianI_sq
    simpa only [Fin.reduceFinMk] using (by rwa [heq] : IsIntegral ℤ
      (∑ l : Fin 4, ((n l : ImagQuadField 1) - quarticRowRep r s₁ s₂ l) *
        ((4 : ImagQuadField 1)⁻¹ • quarticThetaTInvMat) l 3))

private lemma quartic_row_decomp_unique {r₁ r₂ : ZMod 4 × ZMod 4}
    {s₁ s₂ s₁' s₂' : ZMod 2 × ZMod 2}
    (h : ∀ k : Fin 4, IsIntegral ℤ
      (∑ l : Fin 4,
        (quarticRowRep r₁ s₁ s₂ l - quarticRowRep r₂ s₁' s₂' l) * (quarticThetaT.val)ᴴ l k)) :
    r₁ = r₂ ∧ s₁ = s₁' ∧ s₂ = s₂' := by
  have hrow1 := quarticRowRep_mul_invMat r₁ s₁ s₂; dsimp only at hrow1
  have hrow2 := quarticRowRep_mul_invMat r₂ s₁' s₂'; dsimp only at hrow2
  have hcol : ∀ k : Fin 4,
      (∑ l : Fin 4,
        (quarticRowRep r₁ s₁ s₂ l - quarticRowRep r₂ s₁' s₂' l) * (quarticThetaT.val)ᴴ l k) =
        ((![(gaussianMod4Rep r₁ : ImagQuadField 1),
            -gaussianI * (gaussianMod4Rep r₁ : ImagQuadField 1) +
              (gaussianTwoMod4Rep s₁ : ImagQuadField 1),
            -gaussianI * (gaussianMod4Rep r₁ : ImagQuadField 1) +
              (gaussianTwoMod4Rep s₂ : ImagQuadField 1),
            -(gaussianMod4Rep r₁ : ImagQuadField 1) -
              gaussianI * (gaussianTwoMod4Rep s₁ : ImagQuadField 1) +
              gaussianI * (gaussianTwoMod4Rep s₂ : ImagQuadField 1)] k) -
         (![(gaussianMod4Rep r₂ : ImagQuadField 1),
            -gaussianI * (gaussianMod4Rep r₂ : ImagQuadField 1) +
              (gaussianTwoMod4Rep s₁' : ImagQuadField 1),
            -gaussianI * (gaussianMod4Rep r₂ : ImagQuadField 1) +
              (gaussianTwoMod4Rep s₂' : ImagQuadField 1),
            -(gaussianMod4Rep r₂ : ImagQuadField 1) -
              gaussianI * (gaussianTwoMod4Rep s₁' : ImagQuadField 1) +
              gaussianI * (gaussianTwoMod4Rep s₂' : ImagQuadField 1)] k)) / 4 := by
    intro k
    rw [quarticThetaT_conjTranspose_eq]
    simp only [sub_mul, Finset.sum_sub_distrib, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm _ (4 : ImagQuadField 1)⁻¹, ← Finset.mul_sum,
      congrFun hrow1 k, congrFun hrow2 k, div_eq_mul_inv]
    ring
  have hk0 := h 0; rw [hcol 0] at hk0
  simp only [Matrix.cons_val_zero] at hk0
  obtain ⟨ar, br, harbr⟩ := (gaussian_div_four_isIntegral_iff _).mp hk0
  simp only [coe_gaussianMod4Rep] at harbr
  obtain ⟨ha_eq, hb_eq⟩ := gaussian_coords_unique
    (a₁ := (r₁.1.val : ℤ)) (b₁ := (r₁.2.val : ℤ))
    (a₂ := (r₂.1.val : ℤ) + 4 * ar) (b₂ := (r₂.2.val : ℤ) + 4 * br)
    (by push_cast at harbr ⊢; linear_combination harbr)
  have hr_eq : r₁ = r₂ := Prod.ext
    (zmod_eq_of_nat_dvd_val_sub ⟨ar, by omega⟩) (zmod_eq_of_nat_dvd_val_sub ⟨br, by omega⟩)
  subst hr_eq
  have hk1 := h 1; rw [hcol 1] at hk1
  simp only [Matrix.cons_val_one] at hk1
  obtain ⟨as₁, bs₁, has₁bs₁⟩ := (gaussian_div_four_isIntegral_iff _).mp hk1
  simp only [coe_gaussianTwoMod4Rep] at has₁bs₁
  obtain ⟨has₁_eq, hbs₁_eq⟩ := gaussian_coords_unique
    (a₁ := 2 * (s₁.1.val : ℤ)) (b₁ := 2 * (s₁.2.val : ℤ))
    (a₂ := 2 * (s₁'.1.val : ℤ) + 4 * as₁) (b₂ := 2 * (s₁'.2.val : ℤ) + 4 * bs₁)
    (by push_cast at has₁bs₁ ⊢; linear_combination has₁bs₁)
  have hs₁_eq : s₁ = s₁' := Prod.ext
    (zmod_eq_of_nat_dvd_val_sub ⟨as₁, by omega⟩) (zmod_eq_of_nat_dvd_val_sub ⟨bs₁, by omega⟩)
  subst hs₁_eq
  have hk2 := h 2; rw [hcol 2] at hk2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hk2
  obtain ⟨as₂, bs₂, has₂bs₂⟩ := (gaussian_div_four_isIntegral_iff _).mp hk2
  simp only [coe_gaussianTwoMod4Rep] at has₂bs₂
  obtain ⟨has₂_eq, hbs₂_eq⟩ := gaussian_coords_unique
    (a₁ := 2 * (s₂.1.val : ℤ)) (b₁ := 2 * (s₂.2.val : ℤ))
    (a₂ := 2 * (s₂'.1.val : ℤ) + 4 * as₂) (b₂ := 2 * (s₂'.2.val : ℤ) + 4 * bs₂)
    (by push_cast at has₂bs₂ ⊢; linear_combination has₂bs₂)
  exact ⟨rfl, rfl, Prod.ext (zmod_eq_of_nat_dvd_val_sub ⟨as₂, by omega⟩)
    (zmod_eq_of_nat_dvd_val_sub ⟨bs₂, by omega⟩)⟩

private noncomputable def quarticRepMat {g : ℕ}
    (p : (Fin g → ZMod 4 × ZMod 4) × ((Fin g → ZMod 2 × ZMod 2) × (Fin g → ZMod 2 × ZMod 2))) :
    Matrix (Fin g) (Fin 4) (ImagQuadField 1) :=
  Matrix.of fun j k ↦ quarticRowRep (p.1 j) (p.2.1 j) (p.2.2 j) k

private noncomputable def quarticRep {g : ℕ}
    (r : Fin g → ZMod 4 × ZMod 4) (s₁ s₂ : Fin g → ZMod 2 × ZMod 2) :
    Matrix (Fin g) (Fin 4) (ImagQuadField 1) :=
  quarticRepMat (r, s₁, s₂) * (quarticThetaT.val)ᴴ

private lemma quarticRep_mem {g : ℕ}
    (r : Fin g → ZMod 4 × ZMod 4) (s₁ s₂ : Fin g → ZMod 2 × ZMod 2) :
    quarticRep r s₁ s₂ ∈ rightMulIntMatAddSubgroup 1 g 4 (quarticThetaT.val)ᴴ :=
  mem_rightMulIntMatAddSubgroup_iff.mpr
    ⟨quarticRepMat (r, s₁, s₂),
      mem_intMatAddSubgroup_iff.mpr fun j k ↦ quarticRowRep_mem_int (r j) (s₁ j) (s₂ j) k, rfl⟩

private lemma quarticRep_bijective (g : ℕ) :
    Function.Bijective fun p :
        (Fin g → ZMod 4 × ZMod 4) × ((Fin g → ZMod 2 × ZMod 2) × (Fin g → ZMod 2 × ZMod 2)) ↦
      thetaGroupG1Mk 1 g 4 quarticThetaT
        ⟨quarticRep p.1 p.2.1 p.2.2, quarticRep_mem p.1 p.2.1 p.2.2⟩ := by
  constructor
  · rintro ⟨r₁, s₁, s₂⟩ ⟨r₂, s₁', s₂'⟩ h
    rw [thetaGroupG1Mk_eq_iff, mem_intMatAddSubgroup_iff] at h
    have hrs : ∀ j : Fin g, r₁ j = r₂ j ∧ s₁ j = s₁' j ∧ s₂ j = s₂' j := fun j ↦
      quartic_row_decomp_unique fun k ↦ by
        simpa [quarticRep, Matrix.sub_apply, Matrix.mul_apply, quarticRepMat, sub_mul] using h j k
    exact Prod.ext (funext fun j ↦ (hrs j).1)
      (Prod.ext (funext fun j ↦ (hrs j).2.1) (funext fun j ↦ (hrs j).2.2))
  · intro γ
    obtain ⟨x, rfl⟩ := thetaGroupG1Mk_surjective 1 g 4 quarticThetaT γ
    obtain ⟨M, hM, hMT⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x.2
    rw [mem_intMatAddSubgroup_iff] at hM
    choose r s₁ s₂ hrs using fun j : Fin g ↦
      quartic_row_decomp_exists fun k ↦ ⟨M j k, hM j k⟩
    refine ⟨(r, s₁, s₂), ?_⟩
    rw [thetaGroupG1Mk_eq_iff, ← hMT, mem_intMatAddSubgroup_iff]
    intro j k
    have hjk : IsIntegral ℤ
        (∑ l : Fin 4,
          (quarticRowRep (r j) (s₁ j) (s₂ j) l - M j l) * (quarticThetaT.val)ᴴ l k) := by
      convert (hrs j k).neg using 1
      simp only [← Finset.sum_neg_distrib, ← neg_mul, neg_sub]
      rfl
    simpa [quarticRep, Matrix.sub_apply, Matrix.mul_apply, quarticRepMat, sub_mul] using hjk

private lemma hermitianThetaVec_neg_zero {g : ℕ}
    (a : Fin g → ImagQuadField 1) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec 1 (-a) 0 W = hermitianThetaVec 1 a 0 W := by
  rw [hermitianThetaVec_def, hermitianThetaVec_def,
    ← (Equiv.neg (Fin g → 𝓞 (ImagQuadField 1))).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [hermitianThetaVecTerm_def, hermitianThetaVecTerm_def]
  simp only [Equiv.neg_apply, Pi.neg_apply, Pi.zero_apply]
  congr 1
  have hx : (fun i : Fin g ↦ imagQuadToComplex 1 (((-n i : 𝓞 (ImagQuadField 1)) :
      ImagQuadField 1) + -a i)) =
      -(fun i : Fin g ↦ imagQuadToComplex 1 ((n i : ImagQuadField 1) + a i)) := by
    ext i
    simp only [Pi.neg_apply, ← neg_add, map_neg]
  rw [hx]
  simp [Matrix.mulVec_neg]

/-- **Proposition 2.5**: for $K = \mathbb{Q}(\sqrt{-1})$,
$\alpha_1, \alpha_2, \alpha_3, \alpha_4 \in K^g$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$$\prod_{k=1}^4 \Theta\begin{bmatrix} \alpha_k \\ 0 \end{bmatrix}(W) =
\sum_{\substack{r \in (\mathfrak{O}_K/4\mathfrak{O}_K)^g \\ s_1, s_2 \in
(2\mathfrak{O}_K/4\mathfrak{O}_K)^g}}
\Theta\begin{bmatrix} \frac{\alpha_1 - i\alpha_2 - i\alpha_3 - \alpha_4 + r}{4} \\ 0
\end{bmatrix}(4W) \cdots
\Theta\begin{bmatrix} \frac{\alpha_1 + i\alpha_2 + i\alpha_3 - \alpha_4 - r - i s_1 + i s_2}{4}
\\ 0 \end{bmatrix}(4W).$$ -/
theorem hermitianThetaVec_quartic_rel_negOne {g : ℕ}
    (α₁ α₂ α₃ α₄ : Fin g → ImagQuadField 1)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaVec 1 α₁ 0 W * hermitianThetaVec 1 α₂ 0 W *
      hermitianThetaVec 1 α₃ 0 W * hermitianThetaVec 1 α₄ 0 W =
      ∑ r : Fin g → ZMod 4 × ZMod 4,
        ∑ s₁ : Fin g → ZMod 2 × ZMod 2, ∑ s₂ : Fin g → ZMod 2 × ZMod 2,
        hermitianThetaVec 1
          (fun j ↦ (α₁ j - gaussianI * α₂ j - gaussianI * α₃ j - α₄ j +
            (gaussianMod4Rep (r j) : ImagQuadField 1)) / 4)
          0 ((4 : ℂ) • W) *
        hermitianThetaVec 1
          (fun j ↦ (-gaussianI * α₁ j + α₂ j - α₃ j - gaussianI * α₄ j -
            gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
            (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1)) / 4)
          0 ((4 : ℂ) • W) *
        hermitianThetaVec 1
          (fun j ↦ (gaussianI * α₁ j + α₂ j - α₃ j + gaussianI * α₄ j -
            gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
            (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4)
          0 ((4 : ℂ) • W) *
        hermitianThetaVec 1
          (fun j ↦ (α₁ j + gaussianI * α₂ j + gaussianI * α₃ j - α₄ j -
            (gaussianMod4Rep (r j) : ImagQuadField 1) -
            gaussianI * (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1) +
            gaussianI * (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4)
          0 ((4 : ℂ) • W) := by
  let A₀ : Matrix (Fin g) (Fin 4) (ImagQuadField 1) :=
    Matrix.of fun j k ↦
      ![(α₁ j - gaussianI * α₂ j - gaussianI * α₃ j - α₄ j) / 4,
        (-gaussianI * α₁ j + α₂ j - α₃ j - gaussianI * α₄ j) / 4,
        (gaussianI * α₁ j + α₂ j - α₃ j + gaussianI * α₄ j) / 4,
        (α₁ j + gaussianI * α₂ j + gaussianI * α₃ j - α₄ j) / 4] k
  let P : Matrix (Fin 4) (Fin 4) ℂ := (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hPdiag : P = Matrix.diagonal fun _ : Fin 4 ↦ ((4 : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [P, hij]
  have hP : P.PosDef := by
    rw [hPdiag]; exact Matrix.PosDef.diagonal fun _ ↦ RCLike.ofReal_pos.mpr (by norm_num)
  have hA₀_mul : A₀ * (quarticThetaT⁻¹.val)ᴴ =
      Matrix.of fun j k ↦ ![α₁ j, α₂ j, α₃ j, α₄ j] k := by
    apply Matrix.ext; intro j k; rw [quarticThetaTInv_conjTranspose_eq]
    fin_cases k <;>
      simp only [A₀, quarticThetaT, quarticThetaTMat, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    · linear_combination -(1 / 2 : ImagQuadField 1) * (α₁ j + α₄ j) * gaussianI_sq
    · linear_combination -(1 / 2 : ImagQuadField 1) * (α₂ j + α₃ j) * gaussianI_sq
    · linear_combination -(1 / 2 : ImagQuadField 1) * (α₂ j + α₃ j) * gaussianI_sq
    · linear_combination -(1 / 2 : ImagQuadField 1) * (α₁ j + α₄ j) * gaussianI_sq
  have hrel := hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1 1 quarticThetaT
    quarticThetaT_inv_mem_intMat hP quarticThetaT_conjTranspose_mul_four_mul_self A₀ hW
    (fun p : (Fin g → ZMod 4 × ZMod 4) ×
        ((Fin g → ZMod 2 × ZMod 2) × (Fin g → ZMod 2 × ZMod 2)) ↦
      quarticRep p.1 p.2.1 p.2.2)
    (fun p ↦ quarticRep_mem p.1 p.2.1 p.2.2) (quarticRep_bijective g)
  rw [hA₀_mul, hermitianThetaChar_one 1 _ 0 hW, Fin.prod_univ_four] at hrel
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.zero_apply] at hrel
  change hermitianThetaVec 1 α₁ 0 W * hermitianThetaVec 1 α₂ 0 W *
      hermitianThetaVec 1 α₃ 0 W * hermitianThetaVec 1 α₄ 0 W = _ at hrel
  rw [hrel, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [hPdiag, hermitianThetaChar_diagonal 1 (fun _ ↦ by norm_num) _ 0 hW, Fin.prod_univ_four]
  simp only [Complex.ofReal_ofNat, Matrix.zero_apply]
  have hcols : ∀ (j : Fin g) (k : Fin 4),
      (A₀ + quarticRep r s₁ s₂) j k =
      ![(α₁ j - gaussianI * α₂ j - gaussianI * α₃ j - α₄ j +
          (gaussianMod4Rep (r j) : ImagQuadField 1)) / 4,
        (-gaussianI * α₁ j + α₂ j - α₃ j - gaussianI * α₄ j -
          gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
          (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1)) / 4,
        (gaussianI * α₁ j + α₂ j - α₃ j + gaussianI * α₄ j -
          gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
          (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4,
        (α₁ j + gaussianI * α₂ j + gaussianI * α₃ j - α₄ j -
          (gaussianMod4Rep (r j) : ImagQuadField 1) -
          gaussianI * (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1) +
          gaussianI * (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4] k := by
    intro j k
    have hrow := congrFun (quarticRowRep_mul_invMat (r j) (s₁ j) (s₂ j)) k
    simp only [Matrix.add_apply, quarticRep, Matrix.mul_apply, quarticRepMat, Matrix.of_apply,
      quarticThetaT_conjTranspose_eq, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm _ (4 : ImagQuadField 1)⁻¹, ← Finset.mul_sum, div_eq_mul_inv] at hrow ⊢
    rw [hrow]
    fin_cases k <;>
      simp [A₀, div_eq_mul_inv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      ring
  rw [show (fun j ↦ (A₀ + quarticRep r s₁ s₂) j 0) = _ from funext fun j ↦ hcols j 0,
    show (fun j ↦ (A₀ + quarticRep r s₁ s₂) j 1) = _ from funext fun j ↦ hcols j 1,
    show (fun j ↦ (A₀ + quarticRep r s₁ s₂) j 2) = _ from funext fun j ↦ hcols j 2,
    show (fun j ↦ (A₀ + quarticRep r s₁ s₂) j 3) = _ from funext fun j ↦ hcols j 3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hzero : (fun _ : Fin g ↦ (0 : ImagQuadField 1)) = 0 := rfl
  rw [hzero]

/-- **Brace theta function (`\label{ThetaBmat1}`, eq. (2.18)) for $K = \mathbb{Q}(\sqrt{-1})$**:
$$\Theta\begin{Bmatrix} \rho_{11}, & \rho_{12} \\ \vdots & \vdots \\ \rho_{g1}, & \rho_{g2}
\end{Bmatrix}(W) = \Theta\begin{bmatrix} \frac{1}{4}\rho_{j,1} + \frac{i}{4}\rho_{j,2}
\\ 0 \end{bmatrix}(W)$$
for $\rho : \mathrm{Fin}\,g \to \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def hermitianThetaBraceNegOne {g : ℕ}
    (ρ : Fin g → ZMod 4 × ZMod 4) (W : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  hermitianThetaVec 1
    (fun j ↦ (4 : ImagQuadField 1)⁻¹ * ((ρ j).1.val : ImagQuadField 1) +
      ((4 : ImagQuadField 1)⁻¹ * gaussianI) * ((ρ j).2.val : ImagQuadField 1))
    0 W

/-- Definitional unfolding of `hermitianThetaBraceNegOne`. -/
theorem hermitianThetaBraceNegOne_def {g : ℕ}
    (ρ : Fin g → ZMod 4 × ZMod 4) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaBraceNegOne ρ W =
      hermitianThetaVec 1
        (fun j ↦ (4 : ImagQuadField 1)⁻¹ * ((ρ j).1.val : ImagQuadField 1) +
          ((4 : ImagQuadField 1)⁻¹ * gaussianI) * ((ρ j).2.val : ImagQuadField 1))
        0 W := by unfold hermitianThetaBraceNegOne; rfl

/-- Representative-shift invariance of `hermitianThetaBraceNegOne` under integer lifts. -/
theorem hermitianThetaBraceNegOne_eq_of_int_lift {g : ℕ}
    (ρ : Fin g → ZMod 4 × ZMod 4) (a b : Fin g → ℤ)
    (ha : ∀ j, (a j : ZMod 4) = (ρ j).1) (hb : ∀ j, (b j : ZMod 4) = (ρ j).2)
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec 1
        (fun j ↦ (4 : ImagQuadField 1)⁻¹ * (a j : ImagQuadField 1) +
          ((4 : ImagQuadField 1)⁻¹ * gaussianI) * (b j : ImagQuadField 1))
        0 W =
      hermitianThetaBraceNegOne ρ W := by
  rw [hermitianThetaBraceNegOne_def]
  refine hermitianThetaVec_congr_int 1 0 (fun j ↦ ?_) W
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a j - ((ρ j).1.val : ℤ)) 4).mp
    (by push_cast; simp [ha j])
  obtain ⟨k₂, hk₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (b j - ((ρ j).2.val : ℤ)) 4).mp
    (by push_cast; simp [hb j])
  have hk₁Q : (a j : ImagQuadField 1) - ((ρ j).1.val : ImagQuadField 1) = 4 * (k₁ : ℤ) := by
    exact_mod_cast hk₁
  have hk₂Q : (b j : ImagQuadField 1) - ((ρ j).2.val : ImagQuadField 1) = 4 * (k₂ : ℤ) := by
    exact_mod_cast hk₂
  have hdiff :
      ((4 : ImagQuadField 1)⁻¹ * (a j : ImagQuadField 1) +
        ((4 : ImagQuadField 1)⁻¹ * gaussianI) * (b j : ImagQuadField 1)) -
      ((4 : ImagQuadField 1)⁻¹ * ((ρ j).1.val : ImagQuadField 1) +
        ((4 : ImagQuadField 1)⁻¹ * gaussianI) * ((ρ j).2.val : ImagQuadField 1)) =
      (k₁ : ImagQuadField 1) + (k₂ : ImagQuadField 1) * gaussianI := by
    have h1 : (4 : ImagQuadField 1)⁻¹ *
        ((a j : ImagQuadField 1) - ((ρ j).1.val : ImagQuadField 1)) =
        (k₁ : ImagQuadField 1) := by rw [hk₁Q]; ring
    have h2 : ((4 : ImagQuadField 1)⁻¹ * gaussianI) *
        ((b j : ImagQuadField 1) - ((ρ j).2.val : ImagQuadField 1)) =
        (k₂ : ImagQuadField 1) * gaussianI := by rw [hk₂Q]; ring
    linear_combination h1 + h2
  rw [hdiff]
  exact (intCast_isIntegral 1 k₁).add ((intCast_isIntegral 1 k₂).mul isIntegral_gaussianI)

/-- **Zero-characteristic quartic brace identity (eq. (2.19))**:
$$\left(\Theta\begin{Bmatrix} 0, & 0 \\ \vdots & \vdots \\ 0, & 0 \end{Bmatrix}(W)\right)^4 =
\sum_{\rho} \sum_{\sigma, \sigma'}
\Theta\begin{Bmatrix} \rho_{j,1}, & \rho_{j,2} \end{Bmatrix}(4W) \cdot
\Theta\begin{Bmatrix} \rho_{j,2} + \sigma_{j,1}, & -\rho_{j,1} + \sigma_{j,2} \end{Bmatrix}(4W)
\cdots$$
where $\sigma_{j,k} = 2 c_{j,k} \in \{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$. -/
theorem hermitianThetaBraceNegOne_fourth_zero {g : ℕ}
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    (hermitianThetaBraceNegOne (fun _ : Fin g ↦ ((0 : ZMod 4), (0 : ZMod 4))) W) ^ 4 =
      ∑ ρ : Fin g → ZMod 4 × ZMod 4,
        ∑ σ : Fin g → ZMod 2 × ZMod 2, ∑ σ' : Fin g → ZMod 2 × ZMod 2,
        hermitianThetaBraceNegOne ρ ((4 : ℂ) • W) *
        hermitianThetaBraceNegOne
          (fun j ↦ ((ρ j).2 + (2 * (σ j).1.val : ZMod 4),
            -(ρ j).1 + (2 * (σ j).2.val : ZMod 4))) ((4 : ℂ) • W) *
        hermitianThetaBraceNegOne
          (fun j ↦ ((ρ j).2 + (2 * (σ' j).1.val : ZMod 4),
            -(ρ j).1 + (2 * (σ' j).2.val : ZMod 4))) ((4 : ℂ) • W) *
        hermitianThetaBraceNegOne
          (fun j ↦ (-(ρ j).1 + (2 * (σ j).2.val : ZMod 4) - (2 * (σ' j).2.val : ZMod 4),
            -(ρ j).2 - (2 * (σ j).1.val : ZMod 4) + (2 * (σ' j).1.val : ZMod 4)))
          ((4 : ℂ) • W) := by
  have hlhs : (hermitianThetaBraceNegOne (fun _ : Fin g ↦ ((0 : ZMod 4), (0 : ZMod 4))) W) ^ 4 =
      hermitianThetaVec 1 (0 : Fin g → ImagQuadField 1) 0 W *
        hermitianThetaVec 1 0 0 W * hermitianThetaVec 1 0 0 W * hermitianThetaVec 1 0 0 W := by
    have h0 : hermitianThetaBraceNegOne (fun _ : Fin g ↦ ((0 : ZMod 4), (0 : ZMod 4))) W =
        hermitianThetaVec 1 (0 : Fin g → ImagQuadField 1) 0 W := by
      rw [hermitianThetaBraceNegOne_def]; congr 1; apply _root_.funext; intro j; simp
    rw [h0]; ring
  rw [hlhs, hermitianThetaVec_quartic_rel_negOne (0 : Fin g → ImagQuadField 1) 0 0 0 hW]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun σ' _ ↦ ?_
  have hf1 : hermitianThetaVec 1
      (fun j ↦ ((0 : Fin g → ImagQuadField 1) j - gaussianI * (0 : Fin g → ImagQuadField 1) j -
        gaussianI * (0 : Fin g → ImagQuadField 1) j - (0 : Fin g → ImagQuadField 1) j +
        (gaussianMod4Rep (ρ j) : ImagQuadField 1)) / 4) 0 ((4 : ℂ) • W) =
      hermitianThetaBraceNegOne ρ ((4 : ℂ) • W) := by
    rw [show (fun j ↦ ((0 : Fin g → ImagQuadField 1) j -
        gaussianI * (0 : Fin g → ImagQuadField 1) j -
        gaussianI * (0 : Fin g → ImagQuadField 1) j - (0 : Fin g → ImagQuadField 1) j +
        (gaussianMod4Rep (ρ j) : ImagQuadField 1)) / 4) =
        fun j ↦ (4 : ImagQuadField 1)⁻¹ * ((ρ j).1.val : ImagQuadField 1) +
          ((4 : ImagQuadField 1)⁻¹ * gaussianI) * ((ρ j).2.val : ImagQuadField 1) from
      _root_.funext fun j ↦ by simp only [Pi.zero_apply, coe_gaussianMod4Rep]; ring,
      hermitianThetaBraceNegOne_def]
  have hf2 : hermitianThetaVec 1
      (fun j ↦ (-gaussianI * (0 : Fin g → ImagQuadField 1) j + (0 : Fin g → ImagQuadField 1) j -
        (0 : Fin g → ImagQuadField 1) j - gaussianI * (0 : Fin g → ImagQuadField 1) j -
        gaussianI * (gaussianMod4Rep (ρ j) : ImagQuadField 1) +
        (gaussianTwoMod4Rep (σ j) : ImagQuadField 1)) / 4) 0 ((4 : ℂ) • W) =
      hermitianThetaBraceNegOne
        (fun j ↦ ((ρ j).2 + (2 * (σ j).1.val : ZMod 4),
          -(ρ j).1 + (2 * (σ j).2.val : ZMod 4))) ((4 : ℂ) • W) := by
    rw [show (fun j ↦ (-gaussianI * (0 : Fin g → ImagQuadField 1) j +
        (0 : Fin g → ImagQuadField 1) j - (0 : Fin g → ImagQuadField 1) j -
        gaussianI * (0 : Fin g → ImagQuadField 1) j -
        gaussianI * (gaussianMod4Rep (ρ j) : ImagQuadField 1) +
        (gaussianTwoMod4Rep (σ j) : ImagQuadField 1)) / 4) =
        fun j ↦ (4 : ImagQuadField 1)⁻¹ *
            (((ρ j).2.val : ℤ) + 2 * ((σ j).1.val : ℤ) : ImagQuadField 1) +
          ((4 : ImagQuadField 1)⁻¹ * gaussianI) *
            (-((ρ j).1.val : ℤ) + 2 * ((σ j).2.val : ℤ) : ImagQuadField 1) from
      _root_.funext fun j ↦ by
        simp only [Pi.zero_apply, coe_gaussianMod4Rep, coe_gaussianTwoMod4Rep]; push_cast
        linear_combination -(1 / 4 : ImagQuadField 1) * (((ρ j).2.val : ℤ) : ImagQuadField 1) *
          gaussianI_sq]
    have hlift := hermitianThetaBraceNegOne_eq_of_int_lift
      (fun j ↦ ((ρ j).2 + (2 * (σ j).1.val : ZMod 4), -(ρ j).1 + (2 * (σ j).2.val : ZMod 4)))
      (fun j ↦ ((ρ j).2.val : ℤ) + 2 * ((σ j).1.val : ℤ))
      (fun j ↦ -((ρ j).1.val : ℤ) + 2 * ((σ j).2.val : ℤ))
      (fun _ ↦ by simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val])
      (fun _ ↦ by simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, ZMod.natCast_zmod_val]) ((4 : ℂ) • W)
    push_cast at hlift
    exact hlift
  have hf3 : hermitianThetaVec 1
      (fun j ↦ (gaussianI * (0 : Fin g → ImagQuadField 1) j + (0 : Fin g → ImagQuadField 1) j -
        (0 : Fin g → ImagQuadField 1) j + gaussianI * (0 : Fin g → ImagQuadField 1) j -
        gaussianI * (gaussianMod4Rep (ρ j) : ImagQuadField 1) +
        (gaussianTwoMod4Rep (σ' j) : ImagQuadField 1)) / 4) 0 ((4 : ℂ) • W) =
      hermitianThetaBraceNegOne
        (fun j ↦ ((ρ j).2 + (2 * (σ' j).1.val : ZMod 4),
          -(ρ j).1 + (2 * (σ' j).2.val : ZMod 4))) ((4 : ℂ) • W) := by
    rw [show (fun j ↦ (gaussianI * (0 : Fin g → ImagQuadField 1) j +
        (0 : Fin g → ImagQuadField 1) j - (0 : Fin g → ImagQuadField 1) j +
        gaussianI * (0 : Fin g → ImagQuadField 1) j -
        gaussianI * (gaussianMod4Rep (ρ j) : ImagQuadField 1) +
        (gaussianTwoMod4Rep (σ' j) : ImagQuadField 1)) / 4) =
        fun j ↦ (4 : ImagQuadField 1)⁻¹ *
            (((ρ j).2.val : ℤ) + 2 * ((σ' j).1.val : ℤ) : ImagQuadField 1) +
          ((4 : ImagQuadField 1)⁻¹ * gaussianI) *
            (-((ρ j).1.val : ℤ) + 2 * ((σ' j).2.val : ℤ) : ImagQuadField 1) from
      _root_.funext fun j ↦ by
        simp only [Pi.zero_apply, coe_gaussianMod4Rep, coe_gaussianTwoMod4Rep]; push_cast
        linear_combination -(1 / 4 : ImagQuadField 1) * (((ρ j).2.val : ℤ) : ImagQuadField 1) *
          gaussianI_sq]
    have hlift := hermitianThetaBraceNegOne_eq_of_int_lift
      (fun j ↦ ((ρ j).2 + (2 * (σ' j).1.val : ZMod 4), -(ρ j).1 + (2 * (σ' j).2.val : ZMod 4)))
      (fun j ↦ ((ρ j).2.val : ℤ) + 2 * ((σ' j).1.val : ℤ))
      (fun j ↦ -((ρ j).1.val : ℤ) + 2 * ((σ' j).2.val : ℤ))
      (fun _ ↦ by simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val])
      (fun _ ↦ by simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, ZMod.natCast_zmod_val]) ((4 : ℂ) • W)
    push_cast at hlift
    exact hlift
  have hf4 : hermitianThetaVec 1
      (fun j ↦ ((0 : Fin g → ImagQuadField 1) j + gaussianI * (0 : Fin g → ImagQuadField 1) j +
        gaussianI * (0 : Fin g → ImagQuadField 1) j - (0 : Fin g → ImagQuadField 1) j -
        (gaussianMod4Rep (ρ j) : ImagQuadField 1) -
        gaussianI * (gaussianTwoMod4Rep (σ j) : ImagQuadField 1) +
        gaussianI * (gaussianTwoMod4Rep (σ' j) : ImagQuadField 1)) / 4) 0 ((4 : ℂ) • W) =
      hermitianThetaBraceNegOne
        (fun j ↦ (-(ρ j).1 + (2 * (σ j).2.val : ZMod 4) - (2 * (σ' j).2.val : ZMod 4),
          -(ρ j).2 - (2 * (σ j).1.val : ZMod 4) + (2 * (σ' j).1.val : ZMod 4))) ((4 : ℂ) • W) := by
    rw [show (fun j ↦ ((0 : Fin g → ImagQuadField 1) j +
        gaussianI * (0 : Fin g → ImagQuadField 1) j +
        gaussianI * (0 : Fin g → ImagQuadField 1) j - (0 : Fin g → ImagQuadField 1) j -
        (gaussianMod4Rep (ρ j) : ImagQuadField 1) -
        gaussianI * (gaussianTwoMod4Rep (σ j) : ImagQuadField 1) +
        gaussianI * (gaussianTwoMod4Rep (σ' j) : ImagQuadField 1)) / 4) =
        fun j ↦ (4 : ImagQuadField 1)⁻¹ *
            (-((ρ j).1.val : ℤ) + 2 * ((σ j).2.val : ℤ) - 2 * ((σ' j).2.val : ℤ) :
              ImagQuadField 1) +
          ((4 : ImagQuadField 1)⁻¹ * gaussianI) *
            (-((ρ j).2.val : ℤ) - 2 * ((σ j).1.val : ℤ) + 2 * ((σ' j).1.val : ℤ) :
              ImagQuadField 1) from
      _root_.funext fun j ↦ by
        simp only [Pi.zero_apply, coe_gaussianMod4Rep, coe_gaussianTwoMod4Rep]; push_cast
        linear_combination -(1 / 2 : ImagQuadField 1) * (((σ j).2.val : ℤ) : ImagQuadField 1) *
          gaussianI_sq + (1 / 2 : ImagQuadField 1) * (((σ' j).2.val : ℤ) : ImagQuadField 1) *
          gaussianI_sq]
    have hlift := hermitianThetaBraceNegOne_eq_of_int_lift
      (fun j ↦ (-(ρ j).1 + (2 * (σ j).2.val : ZMod 4) - (2 * (σ' j).2.val : ZMod 4),
        -(ρ j).2 - (2 * (σ j).1.val : ZMod 4) + (2 * (σ' j).1.val : ZMod 4)))
      (fun j ↦ -((ρ j).1.val : ℤ) + 2 * ((σ j).2.val : ℤ) - 2 * ((σ' j).2.val : ℤ))
      (fun j ↦ -((ρ j).2.val : ℤ) - 2 * ((σ j).1.val : ℤ) + 2 * ((σ' j).1.val : ℤ))
      (fun _ ↦ by simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, ZMod.natCast_zmod_val])
      (fun _ ↦ by simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, ZMod.natCast_zmod_val]) ((4 : ℂ) • W)
    push_cast at hlift
    exact hlift
  rw [hf1, hf2, hf3, hf4]

end QuarticGaussian

/-! ### 3. Intended-Domain Non-Vacuity Witness on $\mathbb{H}_{\mathrm{I}}^{(1)}$ -/

section NonVacuity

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

/-- **Intended-domain non-vacuity for the quartic relation (Proposition 2.5 / eq. (2.19))**:
at $g = 1$ and $W = i I_1 \in \mathbb{H}_{\mathrm{I}}^{(1)}$, both sides of
`hermitianThetaVec_quartic_rel_negOne` at $\alpha_k = 0$ agree and have strictly positive real part
and zero imaginary part. -/
theorem nonvacuity_quartic_rel_negOne :
    let W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let lhs := (hermitianThetaVec 1 (0 : Fin 1 → ImagQuadField 1) 0 W) ^ 4
    let rhs := ∑ r : Fin 1 → ZMod 4 × ZMod 4,
      ∑ s₁ : Fin 1 → ZMod 2 × ZMod 2, ∑ s₂ : Fin 1 → ZMod 2 × ZMod 2,
      hermitianThetaVec 1 (fun j ↦ (gaussianMod4Rep (r j) : ImagQuadField 1) / 4)
        0 ((4 : ℂ) • W) *
      hermitianThetaVec 1 (fun j ↦ (-gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
        (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1)) / 4)
        0 ((4 : ℂ) • W) *
      hermitianThetaVec 1 (fun j ↦ (-gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
        (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4)
        0 ((4 : ℂ) • W) *
      hermitianThetaVec 1 (fun j ↦ (-(gaussianMod4Rep (r j) : ImagQuadField 1) -
        gaussianI * (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1) +
        gaussianI * (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4)
        0 ((4 : ℂ) • W)
    W.IsHermitianUpperHalf ∧ lhs = rhs ∧ 0 < rhs.re ∧ rhs.im = 0 := by
  dsimp only
  have hW : (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)).IsHermitianUpperHalf :=
    Matrix.IsHermitianUpperHalf.I_smul_one
  have heq : (hermitianThetaVec 1 (0 : Fin 1 → ImagQuadField 1) 0
      (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) ^ 4 =
      ∑ r : Fin 1 → ZMod 4 × ZMod 4,
        ∑ s₁ : Fin 1 → ZMod 2 × ZMod 2, ∑ s₂ : Fin 1 → ZMod 2 × ZMod 2,
        hermitianThetaVec 1 (fun j ↦ (gaussianMod4Rep (r j) : ImagQuadField 1) / 4)
          0 ((4 : ℂ) • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) *
        hermitianThetaVec 1 (fun j ↦ (-gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
          (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1)) / 4)
          0 ((4 : ℂ) • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) *
        hermitianThetaVec 1 (fun j ↦ (-gaussianI * (gaussianMod4Rep (r j) : ImagQuadField 1) +
          (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4)
          0 ((4 : ℂ) • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) *
        hermitianThetaVec 1 (fun j ↦ (-(gaussianMod4Rep (r j) : ImagQuadField 1) -
          gaussianI * (gaussianTwoMod4Rep (s₁ j) : ImagQuadField 1) +
          gaussianI * (gaussianTwoMod4Rep (s₂ j) : ImagQuadField 1)) / 4)
          0 ((4 : ℂ) • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
    have h0 := hermitianThetaVec_quartic_rel_negOne (0 : Fin 1 → ImagQuadField 1) 0 0 0 hW
    rw [show (hermitianThetaVec 1 (0 : Fin 1 → ImagQuadField 1) 0
        (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) ^ 4 =
        hermitianThetaVec 1 (0 : Fin 1 → ImagQuadField 1) 0
          (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        hermitianThetaVec 1 0 0 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        hermitianThetaVec 1 0 0 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        hermitianThetaVec 1 0 0 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) by ring, h0]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s₁ _ ↦
      Finset.sum_congr rfl fun s₂ _ ↦ ?_
    simp [sub_eq_add_neg]
  obtain ⟨hpos, him⟩ := pos_re_and_zero_im_pow_hermitianThetaVec_zero_I_smul_one 1 4
  exact ⟨hW, heq, heq ▸ hpos, heq ▸ him⟩

end NonVacuity

end Papers.arxiv_2301_09243

end
