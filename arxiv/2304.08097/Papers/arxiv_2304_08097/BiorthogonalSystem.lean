module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Analysis.BanachLocalTheory.Auerbach
public import Papers.arxiv_2304_08097.CliffordBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Auerbach Bi-orthogonal Systems and $\gamma$-Deformed Pauli Construction

This module formalizes the bi-orthogonal spinor system results in Section 2 of Arindam
Chakraborty, *Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba
Hamiltonian : Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`).

## Main declarations

- `applyMat`, `inner_euclidean2`, `IsBiorthogonalPair`: matrix action, explicit inner product,
  and bi-orthogonality $\langle \phi_j \mid \chi_k \rangle = \delta_{jk}$ in
  `EuclideanSpace ℂ (Fin 2)`.
- `biorthogonal_of_hermitian_isUnit`: general bi-orthogonal pair theorem for invertible
  Hermitian transformations acting on an orthonormal pair.
- `paperTransform`, `biorthogonal_of_paperTransform`, `counterexample_non_unit_norm`,
  `counterexample_paperTransform_singular`, `counterexample_paperTransform_eq1_eq2`:
  analysis of the transformation matrix written in Section 2, with counterexamples for the
  omitted unit-norm requirement, singularity at $\cos \theta = 3/5$, and the factor-of-2
  discrepancy with the displayed $\gamma$-deformed Pauli matrices.
- `unitTransform`, `biorthogonal_of_unitTransform`, `sigmaFromTransform`,
  `sigmaFromTransform_unitTransform`: the repaired unit-coefficient Hermitian transformation
  reproducing `eGamma (sin θ)` identically from the outer-product formula.
- `exists_auerbach_biorthogonal_finDim`: Auerbach's theorem on finite-dimensional normed spaces.

## Source correspondence

- `main.tex` (`arXiv:2304.08097v1`), Section 2
  (lines 112–150 and 163–176): Definition 1, Theorem 1,
  Remark 1 (Auerbach), and Eq. (1).
- In Section 2, Theorem 1 omits unit normalization $\langle v_j \mid v_j \rangle = 1$ (and
  invertibility of $T$, which fails at $\cos \theta = 3/5$), and substituting the stated matrix
  $T$ into Eq. (1) does not match the displayed matrices `eGamma` in Eq. (3); see
  `counterexample_non_unit_norm`, `counterexample_paperTransform_singular`,
  `counterexample_paperTransform_eq1_eq2`, and `README.md#formalization-notes`.
-/

public section

open Matrix Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2304_08097

/-! ### Action of `M₂(ℂ)` on `EuclideanSpace ℂ (Fin 2)` -/

/-- Action of a `2 × 2` complex matrix on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def applyMat (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

@[simp]
lemma applyMat_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    applyMat M v i = (M *ᵥ v.ofLp) i := by
  rw [applyMat]

@[simp]
lemma applyMat_one (v : EuclideanSpace ℂ (Fin 2)) : applyMat 1 v = v := by
  ext i; simp

@[simp]
lemma applyMat_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    applyMat (A * B) v = applyMat A (applyMat B v) := by
  ext i; simp only [applyMat_apply, ← Matrix.mulVec_mulVec]; rfl

lemma inner_euclidean2 (u v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ u v = conj (u 0) * v 0 + conj (u 1) * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma inner_applyMat_left (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (applyMat M u) v = inner ℂ u (applyMat Mᴴ v) := by
  simp only [inner_euclidean2, applyMat_apply, mulVec, dotProduct, Fin.sum_univ_two,
    conjTranspose_apply, star_def, map_add, map_mul]
  ring

lemma inner_applyMat_right (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ u (applyMat M v) = inner ℂ (applyMat Mᴴ u) v := by
  rw [inner_applyMat_left, conjTranspose_conjTranspose]

/-! ### Bi-orthogonal pairs and transformations -/

/-- Two pairs of vectors `φ, χ : Fin 2 → EuclideanSpace ℂ (Fin 2)` form a bi-orthogonal system
if `⟨φ j, χ k⟩ = δ_{jk}` for all `j, k : Fin 2`. -/
def IsBiorthogonalPair (φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ j k : Fin 2, inner ℂ (φ j) (χ k) = if j = k then 1 else 0

lemma isBiorthogonalPair_def (φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    IsBiorthogonalPair φ χ = ∀ j k : Fin 2, inner ℂ (φ j) (χ k) = if j = k then 1 else 0 := by
  rw [IsBiorthogonalPair]

@[simp]
lemma isBiorthogonalPair_iff {φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)} :
    IsBiorthogonalPair φ χ ↔ ∀ j k : Fin 2, inner ℂ (φ j) (χ k) = if j = k then 1 else 0 := by
  rw [IsBiorthogonalPair]

/-- General bi-orthogonal pair theorem: for any invertible Hermitian matrix `T` and any
orthonormal pair `v : Fin 2 → EuclideanSpace ℂ (Fin 2)`, the transformed pairs
`φ j = T v j` and `χ j = (T⁻¹)ᴴ v j` form a bi-orthogonal system. -/
theorem biorthogonal_of_hermitian_isUnit {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : T.IsHermitian) (hUnit : IsUnit T.det)
    {v : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hv : ∀ j k : Fin 2, inner ℂ (v j) (v k) = if j = k then 1 else 0) :
    IsBiorthogonalPair (fun j ↦ applyMat T (v j)) (fun j ↦ applyMat (T⁻¹)ᴴ (v j)) := by
  rw [isBiorthogonalPair_iff]
  intro j k
  rw [inner_applyMat_left, ← applyMat_mul]
  have hinvH : (T⁻¹)ᴴ = T⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hHerm.eq]
  have hmul : Tᴴ * (T⁻¹)ᴴ = 1 := by
    rw [hHerm.eq, hinvH, Matrix.mul_nonsing_inv T hUnit]
  rw [hmul, applyMat_one, hv j k]

/-- The Hermitian transformation matrix `T(θ, φ)` written in Section 2:
`cos(θ/2) I + 2 cos(φ/2) sin(θ/2) σ₁ - 2 sin(φ/2) sin(θ/2) σ₂`. -/
noncomputable def paperTransform (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((2 * Real.cos (φ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) • pauliMat 0 -
    ((2 * Real.sin (φ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) • pauliMat 1

/-- `paperTransform θ φ` is Hermitian for all real `θ, φ`. -/
theorem isHermitian_paperTransform (θ φ : ℝ) : (paperTransform θ φ).IsHermitian := by
  unfold paperTransform
  set c : ℝ := Real.cos (θ / 2)
  set a : ℝ := 2 * Real.cos (φ / 2) * Real.sin (θ / 2)
  set b : ℝ := 2 * Real.sin (φ / 2) * Real.sin (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMat_zero, pauliMat_one, sub_eq_add_neg]

/-- Determinant of `paperTransform θ φ`: `(5 cos θ - 3) / 2`. -/
theorem det_paperTransform (θ φ : ℝ) :
    (paperTransform θ φ).det = (((5 * Real.cos θ - 3) / 2 : ℝ) : ℂ) := by
  have h00 : paperTransform θ φ 0 0 = (Real.cos (θ / 2) : ℂ) := by
    simp [paperTransform, pauliMat_zero, pauliMat_one]
  have h11 : paperTransform θ φ 1 1 = (Real.cos (θ / 2) : ℂ) := by
    simp [paperTransform, pauliMat_zero, pauliMat_one]
  have h01 : paperTransform θ φ 0 1 =
      (2 * Real.cos (φ / 2) * Real.sin (θ / 2) : ℂ) +
      I * (2 * Real.sin (φ / 2) * Real.sin (θ / 2) : ℂ) := by
    simp [paperTransform, pauliMat_zero, pauliMat_one]; ring
  have h10 : paperTransform θ φ 1 0 =
      (2 * Real.cos (φ / 2) * Real.sin (θ / 2) : ℂ) -
      I * (2 * Real.sin (φ / 2) * Real.sin (θ / 2) : ℂ) := by
    simp [paperTransform, pauliMat_zero, pauliMat_one]; ring
  rw [Matrix.det_fin_two, h00, h11, h01, h10]
  have hcs : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ / 2)
  have hcos_half : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h1; linarith
  have hsin_half : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    have h1 := Real.cos_sq_add_sin_sq (θ / 2); linarith
  have hc1 : ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast hcs
  have hc2 : (Real.cos (θ / 2) : ℂ) ^ 2 = ((1 + Real.cos θ) / 2 : ℂ) := by
    exact_mod_cast hcos_half
  have hc3 : (Real.sin (θ / 2) : ℂ) ^ 2 = ((1 - Real.cos θ) / 2 : ℂ) := by
    exact_mod_cast hsin_half
  have hstep : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
      ((2 * (Real.cos (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
        I * (2 * (Real.sin (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ))) *
       (2 * (Real.cos (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) -
        I * (2 * (Real.sin (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)))) =
      (Real.cos (θ / 2) : ℂ) ^ 2 -
      4 * (Real.sin (θ / 2) : ℂ) ^ 2 *
        ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2) := by
    linear_combination 4 * (Real.sin (φ / 2) : ℂ) ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq
  rw [hstep, hc1, hc2, hc3]
  push_cast
  ring

/-- Repaired form of the bi-orthogonal pair theorem for `paperTransform θ φ`: requires
orthonormality of `v` and invertibility `cos θ ≠ 3 / 5`. -/
theorem biorthogonal_of_paperTransform {θ φ : ℝ} (hθ : Real.cos θ ≠ 3 / 5)
    {v : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hv : ∀ j k : Fin 2, inner ℂ (v j) (v k) = if j = k then 1 else 0) :
    IsBiorthogonalPair
      (fun j ↦ applyMat (paperTransform θ φ) (v j))
      (fun j ↦ applyMat ((paperTransform θ φ)⁻¹)ᴴ (v j)) := by
  apply biorthogonal_of_hermitian_isUnit (isHermitian_paperTransform θ φ) _ hv
  rw [det_paperTransform, isUnit_iff_ne_zero, ne_eq, Complex.ofReal_eq_zero]
  intro h; apply hθ; linarith

/-- Counterexample showing that orthogonality `⟨v_j, v_k⟩ = 0` (`j ≠ k`) alone, without unit
normalization, does not yield a bi-orthogonal pair even for `T = I` (`θ = 0`). -/
theorem counterexample_non_unit_norm :
    ∃ v : Fin 2 → EuclideanSpace ℂ (Fin 2),
      (∀ j : Fin 2, v j ≠ 0) ∧
      (∀ j k : Fin 2, j ≠ k → inner ℂ (v j) (v k) = 0) ∧
      ¬ IsBiorthogonalPair
          (fun j ↦ applyMat (paperTransform 0 0) (v j))
          (fun j ↦ applyMat ((paperTransform 0 0)⁻¹)ᴴ (v j)) := by
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦
    if j = 0 then WithLp.toLp 2 ![2, 0] else WithLp.toLp 2 ![0, 1]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j h
    fin_cases j
    · have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h
      simp [v] at h0
    · have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) h
      simp [v] at h1
  · intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simp [v, inner_euclidean2]
    · simp [v, inner_euclidean2]
    · exact absurd rfl hjk
  · intro hbi
    rw [isBiorthogonalPair_iff] at hbi
    have hT : paperTransform 0 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [paperTransform, pauliMat_zero, pauliMat_one]
    have h00 := hbi 0 0
    simp only [hT, inv_one, conjTranspose_one, applyMat_one, ↓reduceIte] at h00
    have hval : inner ℂ (v 0) (v 0) = 4 := by
      rw [inner_euclidean2]; simp [v, map_ofNat]; norm_num
    rw [hval] at h00
    norm_num at h00

/-- Counterexample showing `paperTransform θ φ` is singular at `θ = arccos(3/5)`. -/
theorem counterexample_paperTransform_singular (φ : ℝ) :
    (paperTransform (Real.arccos (3 / 5)) φ).det = 0 := by
  rw [det_paperTransform, Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

/-- The unit-coefficient Hermitian transformation
`T_unit(θ, φ) = cos(θ/2) I + cos(φ/2) sin(θ/2) σ₁ + sin(φ/2) sin(θ/2) σ₂`, whose determinant is
`cos θ` and which reproduces `eGamma (sin θ)` from the outer-product formula at `φ = π`. -/
noncomputable def unitTransform (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((Real.cos (φ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) • pauliMat 0 +
    ((Real.sin (φ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) • pauliMat 1

/-- `unitTransform θ φ` is Hermitian for all real `θ, φ`. -/
theorem isHermitian_unitTransform (θ φ : ℝ) : (unitTransform θ φ).IsHermitian := by
  unfold unitTransform
  set c : ℝ := Real.cos (θ / 2)
  set a : ℝ := Real.cos (φ / 2) * Real.sin (θ / 2)
  set b : ℝ := Real.sin (φ / 2) * Real.sin (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMat_zero, pauliMat_one]

/-- Determinant of `unitTransform θ φ` equals `cos θ`. -/
theorem det_unitTransform (θ φ : ℝ) : (unitTransform θ φ).det = (Real.cos θ : ℂ) := by
  have h00 : unitTransform θ φ 0 0 = (Real.cos (θ / 2) : ℂ) := by
    simp [unitTransform, pauliMat_zero, pauliMat_one]
  have h11 : unitTransform θ φ 1 1 = (Real.cos (θ / 2) : ℂ) := by
    simp [unitTransform, pauliMat_zero, pauliMat_one]
  have h01 : unitTransform θ φ 0 1 =
      (Real.cos (φ / 2) * Real.sin (θ / 2) : ℂ) -
      I * (Real.sin (φ / 2) * Real.sin (θ / 2) : ℂ) := by
    simp [unitTransform, pauliMat_zero, pauliMat_one]; ring
  have h10 : unitTransform θ φ 1 0 =
      (Real.cos (φ / 2) * Real.sin (θ / 2) : ℂ) +
      I * (Real.sin (φ / 2) * Real.sin (θ / 2) : ℂ) := by
    simp [unitTransform, pauliMat_zero, pauliMat_one]; ring
  rw [Matrix.det_fin_two, h00, h11, h01, h10]
  have hcs : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ / 2)
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1; linarith
  have hc1 : ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast hcs
  have hc2 : (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = (Real.cos θ : ℂ) := by
    exact_mod_cast hcos
  have hstep : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
      (((Real.cos (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) -
        I * ((Real.sin (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ))) *
       ((Real.cos (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
        I * ((Real.sin (φ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)))) =
      (Real.cos (θ / 2) : ℂ) ^ 2 -
      (Real.sin (θ / 2) : ℂ) ^ 2 *
        ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2) := by
    linear_combination (Real.sin (φ / 2) : ℂ) ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq
  rw [hstep, hc1]
  linear_combination hc2

/-- Bi-orthogonal pair generated by `unitTransform θ φ` when `cos θ ≠ 0`. -/
theorem biorthogonal_of_unitTransform {θ φ : ℝ} (hθ : Real.cos θ ≠ 0)
    {v : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hv : ∀ j k : Fin 2, inner ℂ (v j) (v k) = if j = k then 1 else 0) :
    IsBiorthogonalPair
      (fun j ↦ applyMat (unitTransform θ φ) (v j))
      (fun j ↦ applyMat ((unitTransform θ φ)⁻¹)ᴴ (v j)) := by
  apply biorthogonal_of_hermitian_isUnit (isHermitian_unitTransform θ φ) _ hv
  rw [det_unitTransform, isUnit_iff_ne_zero, ne_eq, Complex.ofReal_eq_zero]
  exact hθ

/-- Outer-product matrix construction (Eq. (1) of Section 2, `main.tex`, line 145) evaluated on the
orthonormal basis `|v_j⟩ = (1/√2)(1, (-1)^(j-1))ᵀ` with Hermitian transformation `T`. -/
noncomputable def sigmaFromTransform (T : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦
    WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), (if j = 0 then 1 else -1) / (Real.sqrt 2 : ℂ)]
  let φ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦ applyMat T (v j)
  let χ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦ applyMat (T⁻¹)ᴴ (v j)
  let c : Fin 3 → Fin 2 → Fin 2 → ℂ := fun m j k ↦
    let sgn : ℂ := if j = 0 then -1 else 1
    let c1 : ℂ := if j = k then sgn else 0
    let c3 : ℂ := 1 - sgn * c1
    match m with
    | 0 => c1
    | 1 => sgn * c3
    | 2 => c3
  (I ^ (m.val + 2)) •
    ∑ j : Fin 2, ∑ k : Fin 2,
      c m j k • Matrix.of fun a b ↦ φ j a * conj (χ k b)

private lemma sigmaFromTransform_eq_conj {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : T.IsHermitian) (m : Fin 3) :
    sigmaFromTransform T m = T * pauliMat m * T⁻¹ := by
  have hinvH : (T⁻¹)ᴴ = T⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hHerm.eq]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hconj2 : conj (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hconjT : ∀ a b, conj (T⁻¹ a b) = T⁻¹ b a := fun a b ↦ by
    have := congrFun₂ hinvH b a
    simpa [conjTranspose_apply, star_def] using this
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, I_sq]; ring
  unfold sigmaFromTransform
  rw [hinvH]
  match m with
  | 0 =>
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp only [pauliMat_zero, Fin.val_zero, zero_add, I_sq, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, applyMat_apply, mulVec, dotProduct,
        Matrix.mul_apply, ↓reduceIte, zero_ne_one, one_ne_zero, map_add, map_mul,
        map_div₀, map_neg, map_one, hconj2, hconjT, neg_smul, one_smul, zero_smul,
        add_zero, Matrix.cons_val_zero, Matrix.cons_val_one];
       field_simp [hrt2]; rw [hsq2]; ring)
  | 1 =>
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp only [pauliMat_one, Fin.val_one, show (1 : ℕ) + 2 = 3 by rfl, hI3, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, applyMat_apply,
        mulVec, dotProduct, Matrix.mul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero,
        map_add, map_mul, map_div₀, map_neg, map_one, hconj2, hconjT, neg_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one];
       field_simp [hrt2]; rw [hsq2]; ring)
  | 2 =>
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp only [pauliMat_two, Fin.val_two, show (2 : ℕ) + 2 = 4 by rfl, hI4, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, applyMat_apply,
        mulVec, dotProduct, Matrix.mul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero,
        map_add, map_mul, map_div₀, map_neg, map_one, hconj2, hconjT, one_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one];
       field_simp [hrt2]; rw [hsq2]; ring)

/-- With `unitTransform θ π` (`|θ| < π/2`), the outer-product formula reproduces
`eGamma (sin θ) m` identically for all `m = 1, 2, 3`. -/
theorem sigmaFromTransform_unitTransform {θ : ℝ} (hθ : |θ| < Real.pi / 2) (m : Fin 3) :
    sigmaFromTransform (unitTransform θ Real.pi) m = eGamma (Real.sin θ) m := by
  rw [sigmaFromTransform_eq_conj (isHermitian_unitTransform θ Real.pi)]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hsin_lt : |Real.sin θ| < 1 := by
    rw [abs_lt]
    have hsq : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    constructor <;> nlinarith
  have harcsin : Real.arcsin (Real.sin θ) = θ :=
    Real.arcsin_sin (by linarith [(abs_lt.mp hθ).1]) (by linarith [(abs_lt.mp hθ).2])
  have hS : unitTransform θ Real.pi = gammaSimilarity (Real.sin θ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [unitTransform, gammaSimilarity_eq, harcsin, pauliMat_zero, pauliMat_one,
        Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
  rw [hS]
  exact gammaSimilarity_conj_pauli hsin_lt m

/-- Counterexample showing that substituting `paperTransform (π/6) π` (with the factor of `2`)
into the outer-product formula does not produce `eGamma (sin(π/6)) 0`. -/
theorem counterexample_paperTransform_eq1_eq2 :
    sigmaFromTransform (paperTransform (Real.pi / 6) Real.pi) 0 ≠
      eGamma (Real.sin (Real.pi / 6)) 0 := by
  rw [sigmaFromTransform_eq_conj (isHermitian_paperTransform _ _)]
  intro h
  set θ : ℝ := Real.pi / 6
  set d : ℝ := (5 * Real.cos θ - 3) / 2
  have hcos : Real.cos θ = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin : Real.sin θ = 1 / 2 := Real.sin_pi_div_six
  have hd_pos : 0 < d := by
    have h3 : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [d]; rw [hcos]; linarith
  have hunit : IsUnit (paperTransform θ Real.pi).det := by
    rw [det_paperTransform, isUnit_iff_ne_zero, ne_eq, Complex.ofReal_eq_zero]
    exact ne_of_gt hd_pos
  have hmul : paperTransform θ Real.pi * pauliMat 0 =
      eGamma (Real.sin θ) 0 * paperTransform θ Real.pi := by
    calc paperTransform θ Real.pi * pauliMat 0
        = paperTransform θ Real.pi * pauliMat 0 *
            ((paperTransform θ Real.pi)⁻¹ * paperTransform θ Real.pi) := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
      _ = (paperTransform θ Real.pi * pauliMat 0 * (paperTransform θ Real.pi)⁻¹) *
            paperTransform θ Real.pi := by simp only [Matrix.mul_assoc]
      _ = eGamma (Real.sin θ) 0 * paperTransform θ Real.pi := by rw [h]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) hmul
  have hω : omega (Real.sin θ) = Real.sqrt 3 / 2 := by
    rw [omega_def, hsin]
    have h1 : (1 : ℝ) - (1 / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h1, Real.sqrt_sq (by positivity)]
  have hT : paperTransform θ Real.pi = Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => (Real.cos (θ / 2) : ℂ)
      | 0, 1 => 2 * I * (Real.sin (θ / 2) : ℂ)
      | 1, 0 => -2 * I * (Real.sin (θ / 2) : ℂ)
      | 1, 1 => (Real.cos (θ / 2) : ℂ)) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [paperTransform, pauliMat_zero, pauliMat_one, Real.cos_pi_div_two,
        Real.sin_pi_div_two] <;> ring
  rw [hT, eGamma_zero_eq, hω, hsin] at h00
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by dsimp only [θ]; linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp only [θ]; linarith [Real.pi_pos], by dsimp only [θ]; linarith [Real.pi_pos]⟩
  set c : ℝ := Real.cos (θ / 2)
  set s : ℝ := Real.sin (θ / 2)
  have hLHS : ((Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => (c : ℂ) | 0, 1 => 2 * I * (s : ℂ)
      | 1, 0 => -2 * I * (s : ℂ) | 1, 1 => (c : ℂ)) * pauliMat 0) 0 0).im = 2 * s := by
    simp [pauliMat_zero, Matrix.mul_apply, Fin.sum_univ_two]
  have hRHS : (((((Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ • Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => -I * ((1 / 2 : ℝ) : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => I * ((1 / 2 : ℝ) : ℂ))) *
      Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => (c : ℂ) | 0, 1 => 2 * I * (s : ℂ)
      | 1, 0 => -2 * I * (s : ℂ) | 1, 1 => (c : ℂ))) 0 0).im =
      -((Real.sqrt 3 / 2)⁻¹ * (c / 2 + 2 * s)) := by
    rw [← Complex.ofReal_inv]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h00' : (2 * s : ℝ) = -((Real.sqrt 3 / 2)⁻¹ * (c / 2 + 2 * s)) :=
    hLHS.symm.trans (h00.trans hRHS)
  have hpos1 : 0 < 2 * s := by positivity
  have hpos2 : 0 < (Real.sqrt 3 / 2)⁻¹ * (c / 2 + 2 * s) := by positivity
  linarith

/-- Auerbach's theorem (Remark 1 in Section 2): every finite-dimensional normed space over `𝕜`
(`ℝ` or `ℂ`) admits an Auerbach bi-orthogonal basis. -/
theorem exists_auerbach_biorthogonal_finDim {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ∃ b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E, b.IsAuerbach :=
  TauCeti.exists_isAuerbach_basis

/-- Non-vacuity witness for `IsBiorthogonalPair`: for every `|θ| < π / 2` and `φ : ℝ`, the
unit-coefficient transform `unitTransform θ φ` acts on the standard basis to produce a genuine
non-orthogonal (when `θ ≠ 0`) bi-orthogonal pair. -/
theorem biorthogonal_nonvacuous (θ φ : ℝ) (hθ : Real.cos θ ≠ 0) :
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦
      WithLp.toLp 2 (fun i ↦ if i = j then (1 : ℂ) else 0)
    IsBiorthogonalPair
      (fun j ↦ applyMat (unitTransform θ φ) (v j))
      (fun j ↦ applyMat ((unitTransform θ φ)⁻¹)ᴴ (v j)) := by
  intro v
  refine biorthogonal_of_unitTransform hθ fun j k ↦ ?_
  fin_cases j <;> fin_cases k <;> (rw [inner_euclidean2]; simp [v])

end Papers.arxiv_2304_08097
