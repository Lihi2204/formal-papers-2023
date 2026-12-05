module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Vannucci, "Elastic bounds for
   anisotropic layers", arXiv:2309.04512 (v1), https://arxiv.org/abs/2309.04512, DOI:
   https://doi.org/10.1098/rspa.2023.0662. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.PlaneVoigt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelvin Notation and Verchery's Polar Parametrization

Formalizes Section 1 and the kinematic/tensor-representation part of Section 2 of Paolo Vannucci,
*Elastic bounds for anisotropic layers* (`arXiv:2309.04512v1`):

- Three-dimensional Kelvin $6 \times 6$ stiffness matrix of a fourth-order elastic tensor,
  3D isotropic Lamé/technical modulus bounds, and necessary bounds for 3D triclinic and
  orthotropic compliance matrices (`OrthotropicModuli`).
- Two-dimensional Kelvin vector and $3 \times 3$ matrix representations of symmetric planar
  second- and fourth-order tensors, and equivalence of Kelvin and Voigt positive definiteness.
- Verchery's polar representation of planar elastic matrices and symmetric second-rank tensors,
  frame-rotation covariance, converse polar invariants $(T_0, T_1, R_0, R_1)$ and angles
  $(\Phi_0, \Phi_1)$, completeness of the polar parametrization, and polar symmetry predicates.

## Main declarations

- `kelvinStiffness3D`, `kelvinVec3`, `kelvinStiffness3D_quad_eq_tensor`,
  `isotropic3D_lame_iff_technical`, `triclinic3D_necessary_bounds`,
  `lekhnitskii_weighted_poisson_sum_bound`, `lekhnitskii_poisson_sum_bound_of_equal_moduli`,
  `orthotropic3D_necessary_bounds`.
- `kelvinVec2`, `ofKelvinVec2`, `frobenius_inner_eq_kelvin2_dotProduct`,
  `kelvinToVoigtDiag2D`, `posDef_kelvin_iff_voigt`.
- `polarTensorVec`, `exists_polarTensorVec`, `polarElasticMatrix`, `polarElasticMatrix_isSymm`,
  `polarT0`, `polarT1`, `polarR0`, `polarR1`, `polar_converse_formulas`, `polar_tan_angles`,
  `exists_polarElasticMatrix`.
- `IsOrdinaryOrthotropicPolar`, `IsR0OrthotropicPolar`, `IsSquareSymmetricPolar`,
  `IsIsotropicPolar`.

## Source correspondence

- `article.tex`, Section 1 (Eqs. (1)–(8))
  and Section 2 (Eqs. (9)–(11)).
-/

public section

namespace Papers.arxiv_2309_04512

open Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: 3D Kelvin Notation and Classical Elastic Bounds -/

section ThreeDimKelvinAndBounds

/-- Equivalence between 3D isotropic Lamé parameter positivity (`3λ + 2μ > 0`, `μ > 0`) and
technical parameter bounds (`E > 0`, `-1 < ν < 1/2`) under `E = μ(3λ + 2μ)/(λ + μ)` and
`ν = λ/(2(λ + μ))`. -/
theorem isotropic3D_lame_iff_technical {lam mu E nu : ℝ}
    (hE : E = mu * (3 * lam + 2 * mu) / (lam + mu))
    (hnu : nu = lam / (2 * (lam + mu)))
    (hdenom : lam + mu ≠ 0) :
    (0 < 3 * lam + 2 * mu ∧ 0 < mu) ↔ (0 < E ∧ -1 < nu ∧ nu < 1 / 2) := by
  have h2denom : 2 * (lam + mu) ≠ 0 := mul_ne_zero two_ne_zero hdenom
  constructor
  · rintro ⟨hbulk, hmu⟩
    have hsum : 0 < lam + mu := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hE]; exact div_pos (mul_pos hmu hbulk) hsum
    · rw [hnu, lt_div_iff₀ (by positivity)]
      linarith
    · rw [hnu, div_lt_div_iff₀ (by positivity) zero_lt_two]
      linarith
  · rintro ⟨hEpos, hnu_lo, hnu_hi⟩
    have h1m2nu : 0 < 1 - 2 * nu := by linarith
    have h1pnu : 0 < 1 + nu := by linarith
    have hnu_id : 1 - 2 * nu = mu / (lam + mu) := by
      rw [hnu]; field_simp [hdenom]; ring
    have hnu_id2 : 1 + nu = (3 * lam + 2 * mu) / (2 * (lam + mu)) := by
      rw [hnu]; field_simp [hdenom]; ring
    have hE_eq : E = 2 * mu * (1 + nu) := by
      rw [hE, hnu_id2]; field_simp [hdenom]
    have hmu : 0 < mu := by
      have : 0 < 2 * mu * (1 + nu) := hE_eq ▸ hEpos
      nlinarith
    have hsum : 0 < lam + mu := by
      have : 0 < mu / (lam + mu) := hnu_id ▸ h1m2nu
      exact (div_pos_iff_of_pos_left hmu).mp this
    have hbulk : 0 < 3 * lam + 2 * mu := by
      have : 0 < (3 * lam + 2 * mu) / (2 * (lam + mu)) := hnu_id2 ▸ h1pnu
      exact (div_pos_iff_of_pos_right (by positivity : 0 < 2 * (lam + mu))).mp this
    exact ⟨hbulk, hmu⟩

/-- Six-dimensional Kelvin vector `(ε₁₁, ε₂₂, ε₃₃, √2 ε₂₃, √2 ε₃₁, √2 ε₁₂)` of a symmetric
`3 × 3` tensor. -/
noncomputable def kelvinVec3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![A 0 0, A 1 1, A 2 2, Real.sqrt 2 * A 1 2, Real.sqrt 2 * A 0 2, Real.sqrt 2 * A 0 1]

theorem kelvinVec3_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    kelvinVec3 A =
      ![A 0 0, A 1 1, A 2 2, Real.sqrt 2 * A 1 2, Real.sqrt 2 * A 0 2, Real.sqrt 2 * A 0 1] := by
  rfl

/-- Kelvin multiplicity weight `(1, 1, 1, √2, √2, √2)` pairing Voigt indices with Kelvin entries. -/
noncomputable def kelvinWeight3 : Fin 6 → ℝ :=
  ![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2]

theorem kelvinWeight3_def :
    kelvinWeight3 = ![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] := by rfl

/-- Three-dimensional `6 × 6` Kelvin stiffness matrix `[C]` associated with a fourth-order
elastic tensor `W : FourthOrderTensor (Fin 3)`. -/
noncomputable def kelvinStiffness3D (W : FourthOrderTensor (Fin 3)) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun a b ↦
    kelvinWeight3 a * kelvinWeight3 b *
      W (voigtIdx a).1 (voigtIdx a).2 (voigtIdx b).1 (voigtIdx b).2

theorem kelvinStiffness3D_def (W : FourthOrderTensor (Fin 3)) :
    kelvinStiffness3D W = Matrix.of fun a b ↦
      kelvinWeight3 a * kelvinWeight3 b *
        W (voigtIdx a).1 (voigtIdx a).2 (voigtIdx b).1 (voigtIdx b).2 := by rfl

/-- The Kelvin stiffness matrix `[C]` is symmetric whenever `W` has major symmetry. -/
theorem kelvinStiffness3D_isSymm {W : FourthOrderTensor (Fin 3)} (hW : HasMajorSymm W) :
    (kelvinStiffness3D W).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, kelvinStiffness3D_def, Matrix.of_apply]
  rw [hasMajorSymm_iff.mp hW (voigtIdx a).1 (voigtIdx a).2 (voigtIdx b).1 (voigtIdx b).2]
  ring

/-- Exact equivalence between the Kelvin quadratic form `{ε}ᵀ [C] {ε}` and the fourth-order
tensor contraction `∑ i j k l, ε i j * W i j k l * ε k l` under minor symmetries. -/
theorem kelvinStiffness3D_quad_eq_tensor {W : FourthOrderTensor (Fin 3)} (hW : HasMinorSymm W)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    kelvinVec3 ε ⬝ᵥ (kelvinStiffness3D W *ᵥ kelvinVec3 ε) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ε i j * W i j k l * ε k l := by
  have h10 : ε 1 0 = ε 0 1 := hε.apply 0 1
  have h20 : ε 2 0 = ε 0 2 := hε.apply 0 2
  have h21 : ε 2 1 = ε 1 2 := hε.apply 1 2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinner : ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B.IsSymm →
      ∑ i : Fin 3, ∑ j : Fin 3, ε i j * B i j =
        ∑ a : Fin 6, kelvinVec3 ε a * (kelvinWeight3 a * B (voigtIdx a).1 (voigtIdx a).2) := by
    intro B hB
    have hB10 : B 1 0 = B 0 1 := hB.apply 0 1
    have hB20 : B 2 0 = B 0 2 := hB.apply 0 2
    have hB21 : B 2 1 = B 1 2 := hB.apply 1 2
    simp only [Fin.sum_univ_three, Fin.sum_univ_six, kelvinVec3_def, kelvinWeight3_def,
      voigtIdx_zero, voigtIdx_one, voigtIdx_two, voigtIdx_three, voigtIdx_four, voigtIdx_five,
      h10, h20, h21, hB10, hB20, hB21]
    have he0 : ![ε 0 0, ε 1 1, ε 2 2, Real.sqrt 2 * ε 1 2, Real.sqrt 2 * ε 0 2,
        Real.sqrt 2 * ε 0 1] 0 = ε 0 0 := rfl
    have he1 : ![ε 0 0, ε 1 1, ε 2 2, Real.sqrt 2 * ε 1 2, Real.sqrt 2 * ε 0 2,
        Real.sqrt 2 * ε 0 1] 1 = ε 1 1 := rfl
    have he2 : ![ε 0 0, ε 1 1, ε 2 2, Real.sqrt 2 * ε 1 2, Real.sqrt 2 * ε 0 2,
        Real.sqrt 2 * ε 0 1] 2 = ε 2 2 := rfl
    have he3 : ![ε 0 0, ε 1 1, ε 2 2, Real.sqrt 2 * ε 1 2, Real.sqrt 2 * ε 0 2,
        Real.sqrt 2 * ε 0 1] 3 = Real.sqrt 2 * ε 1 2 := rfl
    have he4 : ![ε 0 0, ε 1 1, ε 2 2, Real.sqrt 2 * ε 1 2, Real.sqrt 2 * ε 0 2,
        Real.sqrt 2 * ε 0 1] 4 = Real.sqrt 2 * ε 0 2 := rfl
    have he5 : ![ε 0 0, ε 1 1, ε 2 2, Real.sqrt 2 * ε 1 2, Real.sqrt 2 * ε 0 2,
        Real.sqrt 2 * ε 0 1] 5 = Real.sqrt 2 * ε 0 1 := rfl
    have hw0 : (![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] : Fin 6 → ℝ) 0 = 1 := rfl
    have hw1 : (![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] : Fin 6 → ℝ) 1 = 1 := rfl
    have hw2 : (![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] : Fin 6 → ℝ) 2 = 1 := rfl
    have hw3 : (![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] : Fin 6 → ℝ) 3 =
        Real.sqrt 2 := rfl
    have hw4 : (![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] : Fin 6 → ℝ) 4 =
        Real.sqrt 2 := rfl
    have hw5 : (![1, 1, 1, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] : Fin 6 → ℝ) 5 =
        Real.sqrt 2 := rfl
    rw [he0, he1, he2, he3, he4, he5, hw0, hw1, hw2, hw3, hw4, hw5]
    calc
      ε 0 0 * B 0 0 + ε 0 1 * B 0 1 + ε 0 2 * B 0 2 +
          (ε 0 1 * B 0 1 + ε 1 1 * B 1 1 + ε 1 2 * B 1 2) +
          (ε 0 2 * B 0 2 + ε 1 2 * B 1 2 + ε 2 2 * B 2 2)
        = ε 0 0 * (1 * B 0 0) + ε 1 1 * (1 * B 1 1) + ε 2 2 * (1 * B 2 2) +
            (Real.sqrt 2 * Real.sqrt 2) * ε 1 2 * B 1 2 +
            (Real.sqrt 2 * Real.sqrt 2) * ε 0 2 * B 0 2 +
            (Real.sqrt 2 * Real.sqrt 2) * ε 0 1 * B 0 1 := by rw [hsq]; ring
      _ = _ := by ring
  have hrow : ∀ a : Fin 6,
      ∑ b : Fin 6, kelvinStiffness3D W a b * kelvinVec3 ε b =
        kelvinWeight3 a * ∑ k : Fin 3, ∑ l : Fin 3,
          W (voigtIdx a).1 (voigtIdx a).2 k l * ε k l := by
    intro a
    have hWsym : (Matrix.of fun k l : Fin 3 ↦ W (voigtIdx a).1 (voigtIdx a).2 k l).IsSymm := by
      ext k l
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact (hasMinorSymm_iff.mp hW (voigtIdx a).1 (voigtIdx a).2 k l).2
    have h := hinner (Matrix.of fun k l : Fin 3 ↦ W (voigtIdx a).1 (voigtIdx a).2 k l) hWsym
    simp only [Matrix.of_apply] at h
    calc
      ∑ b : Fin 6, kelvinStiffness3D W a b * kelvinVec3 ε b
        = kelvinWeight3 a * ∑ b : Fin 6,
            kelvinVec3 ε b * (kelvinWeight3 b * W (voigtIdx a).1 (voigtIdx a).2
              (voigtIdx b).1 (voigtIdx b).2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [kelvinStiffness3D_def, Matrix.of_apply]; ring
      _ = kelvinWeight3 a * ∑ k : Fin 3, ∑ l : Fin 3,
            ε k l * W (voigtIdx a).1 (voigtIdx a).2 k l := by rw [← h]
      _ = kelvinWeight3 a * ∑ k : Fin 3, ∑ l : Fin 3,
            W (voigtIdx a).1 (voigtIdx a).2 k l * ε k l := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have happly : (applyMatrix W ε).IsSymm := applyMatrix_isSymm hW ε
  have hmain := hinner (applyMatrix W ε) happly
  simp only [applyMatrix_apply] at hmain
  calc
    kelvinVec3 ε ⬝ᵥ (kelvinStiffness3D W *ᵥ kelvinVec3 ε)
      = ∑ a : Fin 6, kelvinVec3 ε a * ∑ b : Fin 6, kelvinStiffness3D W a b * kelvinVec3 ε b := by
          simp [dotProduct, mulVec]
    _ = ∑ a : Fin 6, kelvinVec3 ε a * (kelvinWeight3 a * ∑ k : Fin 3, ∑ l : Fin 3,
          W (voigtIdx a).1 (voigtIdx a).2 k l * ε k l) := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [hrow a]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ε i j * ∑ k : Fin 3, ∑ l : Fin 3, W i j k l * ε k l := hmain.symm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ε i j * W i j k l * ε k l := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Necessary bounds for any 3D anisotropic compliance matrix `[S]`: positive Young's and shear
moduli `E_i > 0`, `G_{ij} > 0`, and positive hydrostatic trace `(1 - 2ν₁₂)/E₁ + (1 - 2ν₂₃)/E₂ +
(1 - 2ν₃₁)/E₃ > 0`. -/
theorem triclinic3D_necessary_bounds {S : Matrix (Fin 6) (Fin 6) ℝ} (hS : S.PosDef)
    {e1 e2 e3 g23 g31 g12 nu12 nu23 nu31 : ℝ}
    (h00 : S 0 0 = 1 / e1) (h11 : S 1 1 = 1 / e2) (h22 : S 2 2 = 1 / e3)
    (h33 : S 3 3 = 1 / (2 * g23)) (h44 : S 4 4 = 1 / (2 * g31)) (h55 : S 5 5 = 1 / (2 * g12))
    (h01 : S 0 1 = -nu12 / e1) (h10 : S 1 0 = -nu12 / e1)
    (h12 : S 1 2 = -nu23 / e2) (h21 : S 2 1 = -nu23 / e2)
    (h02 : S 0 2 = -nu31 / e3) (h20 : S 2 0 = -nu31 / e3) :
    0 < e1 ∧ 0 < e2 ∧ 0 < e3 ∧ 0 < g23 ∧ 0 < g31 ∧ 0 < g12 ∧
      0 < (1 - 2 * nu12) / e1 + (1 - 2 * nu23) / e2 + (1 - 2 * nu31) / e3 := by
  have he1 : 0 < e1 := one_div_pos.mp (h00 ▸ hS.diag_pos (i := 0))
  have he2 : 0 < e2 := one_div_pos.mp (h11 ▸ hS.diag_pos (i := 1))
  have he3 : 0 < e3 := one_div_pos.mp (h22 ▸ hS.diag_pos (i := 2))
  have hg23 : 0 < g23 := by
    have : 0 < 2 * g23 := one_div_pos.mp (h33 ▸ hS.diag_pos (i := 3))
    linarith
  have hg31 : 0 < g31 := by
    have : 0 < 2 * g31 := one_div_pos.mp (h44 ▸ hS.diag_pos (i := 4))
    linarith
  have hg12 : 0 < g12 := by
    have : 0 < 2 * g12 := one_div_pos.mp (h55 ▸ hS.diag_pos (i := 5))
    linarith
  let v : Fin 6 → ℝ := ![1, 1, 1, 0, 0, 0]
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
  have hquad := hS.dotProduct_mulVec_pos hv
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = 1 := rfl
  have hv2 : v 2 = 1 := rfl
  have hv3 : v 3 = 0 := rfl
  have hv4 : v 4 = 0 := rfl
  have hv5 : v 5 = 0 := rfl
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_six, hv0, hv1, hv2, hv3, hv4, hv5,
    h00, h11, h22, h01, h10, h12, h21, h02, h20] at hquad
  refine ⟨he1, he2, he3, hg23, hg31, hg12, ?_⟩
  have hlin : (1 - 2 * nu12) / e1 + (1 - 2 * nu23) / e2 + (1 - 2 * nu31) / e3 =
      1 * (1 / e1 * 1 + -nu12 / e1 * 1 + -nu31 / e3 * 1) +
      1 * (-nu12 / e1 * 1 + 1 / e2 * 1 + -nu23 / e2 * 1) +
      1 * (-nu31 / e3 * 1 + -nu23 / e2 * 1 + 1 / e3 * 1) := by ring
  linarith

/-- Weighted Lekhnitskii Poisson-sum bound `ν₁₂ √(E₂/E₁) + ν₂₃ √(E₃/E₂) + ν₃₁ √(E₁/E₃) < 3/2`,
valid for any positive-definite 3D compliance matrix `[S]`, tested on `(√E₁, √E₂, √E₃, 0, 0, 0)`. -/
theorem lekhnitskii_weighted_poisson_sum_bound {S : Matrix (Fin 6) (Fin 6) ℝ} (hS : S.PosDef)
    {e1 e2 e3 nu12 nu23 nu31 : ℝ}
    (h00 : S 0 0 = 1 / e1) (h11 : S 1 1 = 1 / e2) (h22 : S 2 2 = 1 / e3)
    (h01 : S 0 1 = -nu12 / e1) (h10 : S 1 0 = -nu12 / e1)
    (h12 : S 1 2 = -nu23 / e2) (h21 : S 2 1 = -nu23 / e2)
    (h02 : S 0 2 = -nu31 / e3) (h20 : S 2 0 = -nu31 / e3) :
    nu12 * Real.sqrt (e2 / e1) + nu23 * Real.sqrt (e3 / e2) + nu31 * Real.sqrt (e1 / e3) <
      3 / 2 := by
  have he1 : 0 < e1 := one_div_pos.mp (h00 ▸ hS.diag_pos (i := 0))
  have he2 : 0 < e2 := one_div_pos.mp (h11 ▸ hS.diag_pos (i := 1))
  have he3 : 0 < e3 := one_div_pos.mp (h22 ▸ hS.diag_pos (i := 2))
  let s1 := Real.sqrt e1
  let s2 := Real.sqrt e2
  let s3 := Real.sqrt e3
  let v : Fin 6 → ℝ := ![s1, s2, s3, 0, 0, 0]
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr he1
  have hv : v ≠ 0 := fun h ↦ hs1.ne' (by simpa [v] using congrFun h 0)
  have hquad := hS.dotProduct_mulVec_pos hv
  have hv0 : v 0 = s1 := rfl
  have hv1 : v 1 = s2 := rfl
  have hv2 : v 2 = s3 := rfl
  have hv3 : v 3 = 0 := rfl
  have hv4 : v 4 = 0 := rfl
  have hv5 : v 5 = 0 := rfl
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_six, hv0, hv1, hv2, hv3, hv4, hv5,
    h00, h11, h22, h01, h10, h12, h21, h02, h20] at hquad
  have hsq1 : s1 * (1 / e1 * s1) = 1 := by
    calc
      s1 * (1 / e1 * s1) = (s1 * s1) / e1 := by ring
      _ = 1 := by rw [Real.mul_self_sqrt he1.le, div_self he1.ne']
  have hsq2 : s2 * (1 / e2 * s2) = 1 := by
    calc
      s2 * (1 / e2 * s2) = (s2 * s2) / e2 := by ring
      _ = 1 := by rw [Real.mul_self_sqrt he2.le, div_self he2.ne']
  have hsq3 : s3 * (1 / e3 * s3) = 1 := by
    calc
      s3 * (1 / e3 * s3) = (s3 * s3) / e3 := by ring
      _ = 1 := by rw [Real.mul_self_sqrt he3.le, div_self he3.ne']
  have h12' : s1 * (-nu12 / e1 * s2) = -(nu12 * Real.sqrt (e2 / e1)) := by
    have hrat : s1 * s2 / e1 = Real.sqrt (e2 / e1) := by
      rw [Real.sqrt_div he2.le, div_eq_div_iff he1.ne' hs1.ne']
      calc
        s1 * s2 * s1 = (s1 * s1) * s2 := by ring
        _ = s2 * e1 := by rw [Real.mul_self_sqrt he1.le]; ring
    rw [← hrat]; ring
  have h21' : s2 * (-nu12 / e1 * s1) = -(nu12 * Real.sqrt (e2 / e1)) := by
    have hcomm : s2 * (-nu12 / e1 * s1) = s1 * (-nu12 / e1 * s2) := by ring
    rw [hcomm, h12']
  have h23' : s2 * (-nu23 / e2 * s3) = -(nu23 * Real.sqrt (e3 / e2)) := by
    have hs2 : 0 < s2 := Real.sqrt_pos.mpr he2
    have hrat : s2 * s3 / e2 = Real.sqrt (e3 / e2) := by
      rw [Real.sqrt_div he3.le, div_eq_div_iff he2.ne' hs2.ne']
      calc
        s2 * s3 * s2 = (s2 * s2) * s3 := by ring
        _ = s3 * e2 := by rw [Real.mul_self_sqrt he2.le]; ring
    rw [← hrat]; ring
  have h32' : s3 * (-nu23 / e2 * s2) = -(nu23 * Real.sqrt (e3 / e2)) := by
    have hcomm : s3 * (-nu23 / e2 * s2) = s2 * (-nu23 / e2 * s3) := by ring
    rw [hcomm, h23']
  have h13' : s1 * (-nu31 / e3 * s3) = -(nu31 * Real.sqrt (e1 / e3)) := by
    have hs3 : 0 < s3 := Real.sqrt_pos.mpr he3
    have hrat : s1 * s3 / e3 = Real.sqrt (e1 / e3) := by
      rw [Real.sqrt_div he1.le, div_eq_div_iff he3.ne' hs3.ne']
      calc
        s1 * s3 * s3 = s1 * (s3 * s3) := by ring
        _ = s1 * e3 := by rw [Real.mul_self_sqrt he3.le]
    rw [← hrat]; ring
  have h31' : s3 * (-nu31 / e3 * s1) = -(nu31 * Real.sqrt (e1 / e3)) := by
    have hcomm : s3 * (-nu31 / e3 * s1) = s1 * (-nu31 / e3 * s3) := by ring
    rw [hcomm, h13']
  have hsimp :
      s1 * (1 / e1 * s1 + -nu12 / e1 * s2 + -nu31 / e3 * s3 + S 0 3 * 0 + S 0 4 * 0 +
          S 0 5 * 0) +
        s2 * (-nu12 / e1 * s1 + 1 / e2 * s2 + -nu23 / e2 * s3 + S 1 3 * 0 + S 1 4 * 0 +
          S 1 5 * 0) +
        s3 * (-nu31 / e3 * s1 + -nu23 / e2 * s2 + 1 / e3 * s3 + S 2 3 * 0 + S 2 4 * 0 +
          S 2 5 * 0) +
        0 * (S 3 0 * s1 + S 3 1 * s2 + S 3 2 * s3 + S 3 3 * 0 + S 3 4 * 0 + S 3 5 * 0) +
        0 * (S 4 0 * s1 + S 4 1 * s2 + S 4 2 * s3 + S 4 3 * 0 + S 4 4 * 0 + S 4 5 * 0) +
        0 * (S 5 0 * s1 + S 5 1 * s2 + S 5 2 * s3 + S 5 3 * 0 + S 5 4 * 0 + S 5 5 * 0) =
      3 - 2 * (nu12 * Real.sqrt (e2 / e1) + nu23 * Real.sqrt (e3 / e2) +
        nu31 * Real.sqrt (e1 / e3)) := by
    calc
      _ = (s1 * (1 / e1 * s1) + s2 * (1 / e2 * s2) + s3 * (1 / e3 * s3)) +
            (s1 * (-nu12 / e1 * s2) + s2 * (-nu12 / e1 * s1)) +
            (s2 * (-nu23 / e2 * s3) + s3 * (-nu23 / e2 * s2)) +
            (s1 * (-nu31 / e3 * s3) + s3 * (-nu31 / e3 * s1)) := by ring
      _ = 3 - 2 * (nu12 * Real.sqrt (e2 / e1) + nu23 * Real.sqrt (e3 / e2) +
            nu31 * Real.sqrt (e1 / e3)) := by
          rw [hsq1, hsq2, hsq3, h12', h21', h23', h32', h13', h31']; ring
  linarith

/-- Lekhnitskii's unweighted bound `ν₁₂ + ν₂₃ + ν₃₁ < 3/2` (Eq. (6)), which holds when
`E₁ = E₂ = E₃` (in general it can fail when `E₁, E₂, E₃` are distinct; see
`README.md#formalization-notes`). -/
theorem lekhnitskii_poisson_sum_bound_of_equal_moduli {S : Matrix (Fin 6) (Fin 6) ℝ} (hS : S.PosDef)
    {e nu12 nu23 nu31 : ℝ}
    (h00 : S 0 0 = 1 / e) (h11 : S 1 1 = 1 / e) (h22 : S 2 2 = 1 / e)
    (h01 : S 0 1 = -nu12 / e) (h10 : S 1 0 = -nu12 / e)
    (h12 : S 1 2 = -nu23 / e) (h21 : S 2 1 = -nu23 / e)
    (h02 : S 0 2 = -nu31 / e) (h20 : S 2 0 = -nu31 / e) :
    nu12 + nu23 + nu31 < 3 / 2 := by
  have he : 0 < e := one_div_pos.mp (h00 ▸ hS.diag_pos (i := 0))
  have h := lekhnitskii_weighted_poisson_sum_bound hS h00 h11 h22 h01 h10 h12 h21 h02 h20
  simpa [div_self he.ne'] using h

/-- Orthotropic principal-axis bounds (Eqs. (7)–(8)) derived from
`OrthotropicModuli.complianceMatrix` positive definiteness: `1 - ν_{ij} ν_{ji} > 0`,
`|ν_{ij}| < √(E_i/E_j)` for all pairs, and the $3 \times 3$ normal minor bound
`1 - ν₁₂ν₂₁ - ν₂₃ν₃₂ - ν₃₁ν₁₃ - 2ν₃₂ν₂₁ν₁₃ > 0`. -/
theorem orthotropic3D_necessary_bounds (m : OrthotropicModuli)
    (hcomp : m.SatisfiesCompatibility) (hpos : m.complianceMatrix.PosDef) :
    0 < m.eR ∧ 0 < m.eTheta ∧ 0 < m.eZ ∧
      0 < 1 - m.muRTheta * m.muThetaR ∧
      0 < 1 - m.muThetaZ * m.muZTheta ∧
      0 < 1 - m.muZR * m.muRZ ∧
      |m.muRTheta| < Real.sqrt (m.eR / m.eTheta) ∧
      |m.muThetaZ| < Real.sqrt (m.eTheta / m.eZ) ∧
      |m.muZR| < Real.sqrt (m.eZ / m.eR) ∧
      0 < 1 - m.muRTheta * m.muThetaR - m.muThetaZ * m.muZTheta -
        m.muZR * m.muRZ - 2 * m.muZTheta * m.muThetaR * m.muRZ ∧
      m.muZTheta * m.muThetaR * m.muRZ <
        (1 / 2) * (1 - m.muZTheta ^ 2 * (m.eTheta / m.eZ) -
          m.muThetaR ^ 2 * (m.eR / m.eTheta) - m.muRZ ^ 2 * (m.eZ / m.eR)) ∧
      m.muZTheta * m.muThetaR * m.muRZ < 1 / 2 := by
  have hpos' : (orthotropicBlockMatrix m.normalComplianceBlock
      (1 / m.gThetaZ) (1 / m.gRZ) (1 / m.gRTheta)).PosDef := by
    simpa only [OrthotropicModuli.complianceMatrix_def] using hpos
  have hnorm : m.normalComplianceBlock.PosDef :=
    (posDef_orthotropicBlockMatrix_iff.mp hpos').1
  have heR : 0 < m.eR := by
    have h0 := hnorm.diag_pos (i := 0)
    rw [OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply] at h0
    exact one_div_pos.mp h0
  have heTheta : 0 < m.eTheta := by
    have h1 := hnorm.diag_pos (i := 1)
    rw [OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply] at h1
    exact one_div_pos.mp h1
  have heZ : 0 < m.eZ := by
    have h2 := hnorm.diag_pos (i := 2)
    rw [OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply] at h2
    exact one_div_pos.mp h2
  have hsub12 := (hnorm.submatrix (Fin.castSucc_injective 2)).det_pos
  rw [Matrix.det_fin_two] at hsub12
  simp only [Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one,
    OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply] at hsub12
  have hminor12 : 0 < 1 - m.muRTheta * m.muThetaR := by
    have hrewrite :
        1 / m.eR * (1 / m.eTheta) - (-m.muThetaR / m.eTheta) * (-m.muRTheta / m.eR) =
          (1 - m.muRTheta * m.muThetaR) / (m.eR * m.eTheta) := by
      field_simp [heR.ne', heTheta.ne']
    rw [hrewrite] at hsub12
    exact (div_pos_iff_of_pos_right (mul_pos heR heTheta)).mp hsub12
  have hsub23 := (hnorm.submatrix (Fin.succ_injective 2)).det_pos
  rw [Matrix.det_fin_two] at hsub23
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply] at hsub23
  have hminor23 : 0 < 1 - m.muThetaZ * m.muZTheta := by
    have hrewrite :
        1 / m.eTheta * (1 / m.eZ) - (-m.muZTheta / m.eZ) * (-m.muThetaZ / m.eTheta) =
          (1 - m.muThetaZ * m.muZTheta) / (m.eTheta * m.eZ) := by
      field_simp [heTheta.ne', heZ.ne']
    rw [hrewrite] at hsub23
    exact (div_pos_iff_of_pos_right (mul_pos heTheta heZ)).mp hsub23
  let emb13 : Fin 2 → Fin 3 := ![0, 2]
  have hemb13 : Function.Injective emb13 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [emb13]
  have hsub13 := (hnorm.submatrix hemb13).det_pos
  rw [Matrix.det_fin_two] at hsub13
  simp only [Matrix.submatrix_apply, emb13, Matrix.cons_val_zero, Matrix.cons_val_one,
    OrthotropicModuli.normalComplianceBlock_def, Matrix.of_apply] at hsub13
  have hminor31 : 0 < 1 - m.muZR * m.muRZ := by
    have hrewrite :
        1 / m.eR * (1 / m.eZ) - (-m.muZR / m.eZ) * (-m.muRZ / m.eR) =
          (1 - m.muZR * m.muRZ) / (m.eZ * m.eR) := by
      field_simp [heZ.ne', heR.ne']
    rw [hrewrite] at hsub13
    exact (div_pos_iff_of_pos_right (mul_pos heZ heR)).mp hsub13
  have hcomp' : m.muRTheta / m.eR = m.muThetaR / m.eTheta ∧
      m.muRZ / m.eR = m.muZR / m.eZ ∧ m.muThetaZ / m.eTheta = m.muZTheta / m.eZ := by
    simpa only [OrthotropicModuli.satisfiesCompatibility_def] using hcomp
  have hcompat12 : m.muThetaR = m.muRTheta * (m.eTheta / m.eR) := by
    have h := hcomp'.1
    rw [div_eq_div_iff heR.ne' heTheta.ne'] at h
    rw [mul_div_assoc', eq_div_iff heR.ne']
    linarith
  have hcompat23 : m.muZTheta = m.muThetaZ * (m.eZ / m.eTheta) := by
    have h := hcomp'.2.2
    rw [div_eq_div_iff heTheta.ne' heZ.ne'] at h
    rw [mul_div_assoc', eq_div_iff heTheta.ne']
    linarith
  have hcompat31 : m.muRZ = m.muZR * (m.eR / m.eZ) := by
    have h := hcomp'.2.1
    rw [div_eq_div_iff heR.ne' heZ.ne'] at h
    rw [mul_div_assoc', eq_div_iff heZ.ne']
    linarith
  have habs12 : |m.muRTheta| < Real.sqrt (m.eR / m.eTheta) := by
    have hsq : m.muRTheta ^ 2 < m.eR / m.eTheta := by
      rw [hcompat12] at hminor12
      rw [lt_div_iff₀ heTheta]
      have hid : m.muRTheta * (m.muRTheta * (m.eTheta / m.eR)) =
          m.muRTheta ^ 2 * m.eTheta / m.eR := by ring
      rw [hid] at hminor12
      exact (div_lt_one heR).mp (by linarith)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have habs23 : |m.muThetaZ| < Real.sqrt (m.eTheta / m.eZ) := by
    have hsq : m.muThetaZ ^ 2 < m.eTheta / m.eZ := by
      rw [hcompat23] at hminor23
      rw [lt_div_iff₀ heZ]
      have hid : m.muThetaZ * (m.muThetaZ * (m.eZ / m.eTheta)) =
          m.muThetaZ ^ 2 * m.eZ / m.eTheta := by ring
      rw [hid] at hminor23
      exact (div_lt_one heTheta).mp (by linarith)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have habs31 : |m.muZR| < Real.sqrt (m.eZ / m.eR) := by
    have hsq : m.muZR ^ 2 < m.eZ / m.eR := by
      rw [hcompat31] at hminor31
      rw [lt_div_iff₀ heR]
      have hid : m.muZR * (m.muZR * (m.eR / m.eZ)) =
          m.muZR ^ 2 * m.eR / m.eZ := by ring
      rw [hid] at hminor31
      exact (div_lt_one heZ).mp (by linarith)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hdet := hnorm.det_pos
  rw [← OrthotropicModuli.normalComplianceDet_def,
    m.normalComplianceDet_eq heR.ne' heTheta.ne' heZ.ne'] at hdet
  have htriple_eq : m.muRTheta * m.muThetaZ * m.muZR = m.muZTheta * m.muThetaR * m.muRZ := by
    rw [hcompat12, hcompat23, hcompat31]
    field_simp [heR.ne', heTheta.ne', heZ.ne']
  have hdet_num : 0 < 1 - m.muRTheta * m.muThetaR - m.muThetaZ * m.muZTheta -
      m.muZR * m.muRZ - 2 * m.muZTheta * m.muThetaR * m.muRZ := by
    have hdiv := (div_pos_iff_of_pos_right (mul_pos (mul_pos heR heTheta) heZ)).mp hdet
    linarith
  have hcomp12' : m.muRTheta = m.muThetaR * (m.eR / m.eTheta) := by
    have h := hcomp'.1
    rw [div_eq_div_iff heR.ne' heTheta.ne'] at h
    rw [mul_div_assoc', eq_div_iff heTheta.ne']
    linarith
  have hcomp23' : m.muThetaZ = m.muZTheta * (m.eTheta / m.eZ) := by
    have h := hcomp'.2.2
    rw [div_eq_div_iff heTheta.ne' heZ.ne'] at h
    rw [mul_div_assoc', eq_div_iff heZ.ne']
    linarith
  have hcomp31' : m.muZR = m.muRZ * (m.eZ / m.eR) := by
    have h := hcomp'.2.1
    rw [div_eq_div_iff heR.ne' heZ.ne'] at h
    rw [mul_div_assoc', eq_div_iff heR.ne']
    linarith
  have hsq_sum :
      m.muRTheta * m.muThetaR + m.muThetaZ * m.muZTheta + m.muZR * m.muRZ =
        m.muZTheta ^ 2 * (m.eTheta / m.eZ) + m.muThetaR ^ 2 * (m.eR / m.eTheta) +
          m.muRZ ^ 2 * (m.eZ / m.eR) := by
    rw [hcomp12', hcomp23', hcomp31']; ring
  have htriple_mid : m.muZTheta * m.muThetaR * m.muRZ <
      (1 / 2) * (1 - m.muZTheta ^ 2 * (m.eTheta / m.eZ) -
        m.muThetaR ^ 2 * (m.eR / m.eTheta) - m.muRZ ^ 2 * (m.eZ / m.eR)) := by
    linarith
  have hnonneg : 0 ≤ m.muZTheta ^ 2 * (m.eTheta / m.eZ) +
      m.muThetaR ^ 2 * (m.eR / m.eTheta) + m.muRZ ^ 2 * (m.eZ / m.eR) := by
    positivity
  have htriple : m.muZTheta * m.muThetaR * m.muRZ < 1 / 2 := by linarith
  exact ⟨heR, heTheta, heZ, hminor12, hminor23, hminor31, habs12, habs23, habs31,
    hdet_num, htriple_mid, htriple⟩

end ThreeDimKelvinAndBounds

/-! ### Section 2a: Planar Kelvin Notation and Verchery's Polar Parametrization -/

section PlanarKelvinAndPolarDefs

/-- Two-dimensional Kelvin vector `(L₁₁, L₂₂, √2 L₁₂)` of a `2 × 2` matrix. -/
noncomputable def kelvinVec2 (L : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![L 0 0, L 1 1, Real.sqrt 2 * L 0 1]

theorem kelvinVec2_def (L : Matrix (Fin 2) (Fin 2) ℝ) :
    kelvinVec2 L = ![L 0 0, L 1 1, Real.sqrt 2 * L 0 1] := by rfl

@[simp, grind =] theorem kelvinVec2_zero_apply (L : Matrix (Fin 2) (Fin 2) ℝ) :
    kelvinVec2 L 0 = L 0 0 := by rfl

@[simp, grind =] theorem kelvinVec2_one_apply (L : Matrix (Fin 2) (Fin 2) ℝ) :
    kelvinVec2 L 1 = L 1 1 := by rfl

@[simp, grind =] theorem kelvinVec2_two_apply (L : Matrix (Fin 2) (Fin 2) ℝ) :
    kelvinVec2 L 2 = Real.sqrt 2 * L 0 1 := by rfl

/-- Reconstructs a symmetric `2 × 2` matrix from its 3-component Kelvin vector `(L₁, L₂, L₆)`. -/
noncomputable def ofKelvinVec2 (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![v 0, v 2 / Real.sqrt 2], ![v 2 / Real.sqrt 2, v 1]]

theorem ofKelvinVec2_def (v : Fin 3 → ℝ) :
    ofKelvinVec2 v = Matrix.of ![![v 0, v 2 / Real.sqrt 2], ![v 2 / Real.sqrt 2, v 1]] := by rfl

theorem isSymm_ofKelvinVec2 (v : Fin 3 → ℝ) : (ofKelvinVec2 v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem kelvinVec2_ofKelvinVec2 (v : Fin 3 → ℝ) :
    kelvinVec2 (ofKelvinVec2 v) = v := by
  ext k
  fin_cases k
  · rfl
  · rfl
  · change Real.sqrt 2 * (v 2 / Real.sqrt 2) = v 2
    exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))

@[simp, grind =] theorem ofKelvinVec2_kelvinVec2 {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.IsSymm) :
    ofKelvinVec2 (kelvinVec2 L) = L := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofKelvinVec2_def, hL.apply 0 1]

/-- Isometric Frobenius inner product identity `⟪A, B⟫ = kelvinVec2 A ⬝ᵥ kelvinVec2 B` for
symmetric `2 × 2` matrices. -/
theorem frobenius_inner_eq_kelvin2_dotProduct {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j = dotProduct (kelvinVec2 A) (kelvinVec2 B) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, dotProduct, kelvinVec2_zero_apply,
    kelvinVec2_one_apply, kelvinVec2_two_apply, hA.apply 0 1, hB.apply 0 1]
  calc
    A 0 0 * B 0 0 + A 0 1 * B 0 1 + (A 0 1 * B 0 1 + A 1 1 * B 1 1)
      = A 0 0 * B 0 0 + A 1 1 * B 1 1 + (Real.sqrt 2 * Real.sqrt 2) * A 0 1 * B 0 1 := by
        rw [hsq]; ring
    _ = _ := by ring

/-- Diagonal congruence matrix `diag(1, 1, √2)` converting Voigt stress vectors into Kelvin
vectors and relating Kelvin and Voigt elastic matrices. -/
noncomputable def kelvinToVoigtDiag2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, Real.sqrt 2]

theorem kelvinToVoigtDiag2D_def :
    kelvinToVoigtDiag2D = Matrix.diagonal ![1, 1, Real.sqrt 2] := by rfl

theorem kelvinToVoigtDiag2D_mulVec_voigtStress2 (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    kelvinToVoigtDiag2D *ᵥ voigtStress2 σ = kelvinVec2 σ := by
  ext i
  fin_cases i <;> simp [kelvinToVoigtDiag2D_def, Matrix.mulVec]

/-- A symmetric `3 × 3` Kelvin matrix `K` is positive definite iff its Voigt counterpart
`D * K * D` (`D = diag(1, 1, √2)`) is positive definite. -/
theorem posDef_kelvin_iff_voigt (K : Matrix (Fin 3) (Fin 3) ℝ) :
    K.PosDef ↔ (kelvinToVoigtDiag2D * K * kelvinToVoigtDiag2D).PosDef := by
  have hunit : IsUnit kelvinToVoigtDiag2D := by
    rw [Matrix.isUnit_iff_isUnit_det, kelvinToVoigtDiag2D_def, Matrix.det_diagonal,
      Fin.prod_univ_three]
    simp [isUnit_iff_ne_zero]
  have hconj : (kelvinToVoigtDiag2D * K * kelvinToVoigtDiag2D).PosDef ↔ K.PosDef := by
    simpa [kelvinToVoigtDiag2D_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hunit.posDef_star_left_conjugate_iff (x := K)
  exact hconj.symm

/-- Verchery's polar representation of a symmetric second-rank planar tensor `{L}` at angle `θ`:
`(T + R cos 2(Φ - θ), T - R cos 2(Φ - θ), √2 R sin 2(Φ - θ))`. -/
noncomputable def polarTensorVec (T R Φ θ : ℝ) : Fin 3 → ℝ :=
  ![T + R * Real.cos (2 * (Φ - θ)), T - R * Real.cos (2 * (Φ - θ)),
    Real.sqrt 2 * R * Real.sin (2 * (Φ - θ))]

theorem polarTensorVec_def (T R Φ θ : ℝ) :
    polarTensorVec T R Φ θ =
      ![T + R * Real.cos (2 * (Φ - θ)), T - R * Real.cos (2 * (Φ - θ)),
        Real.sqrt 2 * R * Real.sin (2 * (Φ - θ))] := by rfl

@[simp, grind =] theorem polarTensorVec_zero_apply (T R Φ θ : ℝ) :
    polarTensorVec T R Φ θ 0 = T + R * Real.cos (2 * (Φ - θ)) := by rfl

@[simp, grind =] theorem polarTensorVec_one_apply (T R Φ θ : ℝ) :
    polarTensorVec T R Φ θ 1 = T - R * Real.cos (2 * (Φ - θ)) := by rfl

@[simp, grind =] theorem polarTensorVec_two_apply (T R Φ θ : ℝ) :
    polarTensorVec T R Φ θ 2 = Real.sqrt 2 * R * Real.sin (2 * (Φ - θ)) := by rfl

/-- Every 3-component Kelvin vector `v` admits a polar representation `polarTensorVec T R Φ 0`
with `R ≥ 0`. -/
theorem exists_polarTensorVec (v : Fin 3 → ℝ) :
    ∃ T R Φ : ℝ, 0 ≤ R ∧ polarTensorVec T R Φ 0 = v := by
  let z : ℂ := ⟨(v 0 - v 1) / 2, v 2 / Real.sqrt 2⟩
  refine ⟨(v 0 + v 1) / 2, ‖z‖, z.arg / 2, norm_nonneg z, ?_⟩
  have hcos : ‖z‖ * Real.cos (2 * (z.arg / 2 - 0)) = (v 0 - v 1) / 2 := by
    have : 2 * (z.arg / 2 - 0) = z.arg := by ring
    rw [this, Complex.norm_mul_cos_arg]
  have hsin : ‖z‖ * Real.sin (2 * (z.arg / 2 - 0)) = v 2 / Real.sqrt 2 := by
    have : 2 * (z.arg / 2 - 0) = z.arg := by ring
    rw [this, Complex.norm_mul_sin_arg]
  ext i
  fin_cases i
  · change (v 0 + v 1) / 2 + ‖z‖ * Real.cos (2 * (z.arg / 2 - 0)) = v 0
    rw [hcos]; ring
  · change (v 0 + v 1) / 2 - ‖z‖ * Real.cos (2 * (z.arg / 2 - 0)) = v 1
    rw [hcos]; ring
  · change Real.sqrt 2 * ‖z‖ * Real.sin (2 * (z.arg / 2 - 0)) = v 2
    rw [mul_assoc, hsin]
    exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Verchery's polar representation of a planar Kelvin elastic matrix `[C(θ)]` at direction `θ`
in terms of isotropy invariants `T₀, T₁`, anisotropy moduli `R₀, R₁`, and polar angles `Φ₀, Φ₁`. -/
noncomputable def polarElasticMatrix (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c11 := T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) + 4 * R1 * Real.cos (2 * (Φ1 - θ))
  let c12 := -T0 + 2 * T1 - R0 * Real.cos (4 * (Φ0 - θ))
  let c16 := Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))
  let c22 := T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) - 4 * R1 * Real.cos (2 * (Φ1 - θ))
  let c26 := Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))
  let c66 := 2 * (T0 - R0 * Real.cos (4 * (Φ0 - θ)))
  Matrix.of ![![c11, c12, c16], ![c12, c22, c26], ![c16, c26, c66]]

theorem polarElasticMatrix_def (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ =
      Matrix.of
        ![![T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) + 4 * R1 * Real.cos (2 * (Φ1 - θ)),
            -T0 + 2 * T1 - R0 * Real.cos (4 * (Φ0 - θ)),
            Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))],
          ![-T0 + 2 * T1 - R0 * Real.cos (4 * (Φ0 - θ)),
            T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) - 4 * R1 * Real.cos (2 * (Φ1 - θ)),
            Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))],
          ![Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))),
            Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))),
            2 * (T0 - R0 * Real.cos (4 * (Φ0 - θ)))]] := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_00 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 0 0 =
      T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) + 4 * R1 * Real.cos (2 * (Φ1 - θ)) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_01 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 0 1 =
      -T0 + 2 * T1 - R0 * Real.cos (4 * (Φ0 - θ)) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_02 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 0 2 =
      Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_10 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 1 0 =
      -T0 + 2 * T1 - R0 * Real.cos (4 * (Φ0 - θ)) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_11 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 1 1 =
      T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) - 4 * R1 * Real.cos (2 * (Φ1 - θ)) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_12 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 1 2 =
      Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_20 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 2 0 =
      Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_21 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 2 1 =
      Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) := by rfl

@[simp, grind =] theorem polarElasticMatrix_apply_22 (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ 2 2 =
      2 * (T0 - R0 * Real.cos (4 * (Φ0 - θ))) := by rfl

/-- Frame rotation shifts both polar angles `Φ₀, Φ₁` by `-θ`, leaving `T₀, T₁, R₀, R₁, Φ₀ - Φ₁`
invariant. -/
theorem polarElasticMatrix_eq_zero_angle (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ =
      polarElasticMatrix T0 T1 R0 R1 (Φ0 - θ) (Φ1 - θ) 0 := by
  simp [polarElasticMatrix_def]

/-- Every polar elastic matrix is symmetric. -/
theorem polarElasticMatrix_isSymm (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- First isotropy polar invariant `T₀ = (1/8)(C₁₁ - 2C₁₂ + 2C₆₆ + C₂₂)`. -/
noncomputable def polarT0 (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (C 0 0 - 2 * C 0 1 + 2 * C 2 2 + C 1 1) / 8

theorem polarT0_def (C : Matrix (Fin 3) (Fin 3) ℝ) :
    polarT0 C = (C 0 0 - 2 * C 0 1 + 2 * C 2 2 + C 1 1) / 8 := by rfl

/-- Second isotropy polar invariant `T₁ = (1/8)(C₁₁ + 2C₁₂ + C₂₂)`. -/
noncomputable def polarT1 (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (C 0 0 + 2 * C 0 1 + C 1 1) / 8

theorem polarT1_def (C : Matrix (Fin 3) (Fin 3) ℝ) :
    polarT1 C = (C 0 0 + 2 * C 0 1 + C 1 1) / 8 := by rfl

/-- First anisotropy polar modulus `R₀ = (1/8)√((C₁₁ - 2C₁₂ - 2C₆₆ + C₂₂)² + 8(C₁₆ - C₂₆)²)`. -/
noncomputable def polarR0 (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt ((C 0 0 - 2 * C 0 1 - 2 * C 2 2 + C 1 1) ^ 2 + 8 * (C 0 2 - C 1 2) ^ 2) / 8

theorem polarR0_def (C : Matrix (Fin 3) (Fin 3) ℝ) :
    polarR0 C =
      Real.sqrt ((C 0 0 - 2 * C 0 1 - 2 * C 2 2 + C 1 1) ^ 2 + 8 * (C 0 2 - C 1 2) ^ 2) / 8 := by
  rfl

/-- Second anisotropy polar modulus `R₁ = (1/8)√((C₁₁ - C₂₂)² + 2(C₁₆ + C₂₆)²)`. -/
noncomputable def polarR1 (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt ((C 0 0 - C 1 1) ^ 2 + 2 * (C 0 2 + C 1 2) ^ 2) / 8

theorem polarR1_def (C : Matrix (Fin 3) (Fin 3) ℝ) :
    polarR1 C = Real.sqrt ((C 0 0 - C 1 1) ^ 2 + 2 * (C 0 2 + C 1 2) ^ 2) / 8 := by rfl

theorem polarR0_nonneg (C : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ polarR0 C := by
  rw [polarR0_def]; positivity

theorem polarR1_nonneg (C : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ polarR1 C := by
  rw [polarR1_def]; positivity

/-- Converse polar formulas recover `T₀, T₁, R₀, R₁` from `polarElasticMatrix` when `R₀ ≥ 0` and
`R₁ ≥ 0` (Eq. (10), lines 1–4). -/
theorem polar_converse_formulas {T0 T1 R0 R1 Φ0 Φ1 θ : ℝ} (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) :
    polarT0 (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ) = T0 ∧
      polarT1 (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ) = T1 ∧
      polarR0 (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ) = R0 ∧
      polarR1 (polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ) = R1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htrig0 : Real.cos (4 * (Φ0 - θ)) ^ 2 + Real.sin (4 * (Φ0 - θ)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have htrig1 : Real.cos (2 * (Φ1 - θ)) ^ 2 + Real.sin (2 * (Φ1 - θ)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [polarT0_def, polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
      polarElasticMatrix_apply_22, polarElasticMatrix_apply_11]; ring
  · simp only [polarT1_def, polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
      polarElasticMatrix_apply_11]; ring
  · simp only [polarR0_def, polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
      polarElasticMatrix_apply_22, polarElasticMatrix_apply_11, polarElasticMatrix_apply_02,
      polarElasticMatrix_apply_12]
    have hpoly :
        (T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) + 4 * R1 * Real.cos (2 * (Φ1 - θ)) -
          2 * (-T0 + 2 * T1 - R0 * Real.cos (4 * (Φ0 - θ))) -
          2 * (2 * (T0 - R0 * Real.cos (4 * (Φ0 - θ)))) +
          (T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) - 4 * R1 * Real.cos (2 * (Φ1 - θ)))) ^ 2 +
        8 * (Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) -
          Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))) ^ 2 =
        (8 * R0) ^ 2 * (Real.cos (4 * (Φ0 - θ)) ^ 2 + Real.sin (4 * (Φ0 - θ)) ^ 2) := by
      calc
        _ = (8 * R0 * Real.cos (4 * (Φ0 - θ))) ^ 2 +
              8 * Real.sqrt 2 ^ 2 * (2 * R0 * Real.sin (4 * (Φ0 - θ))) ^ 2 := by ring
        _ = (8 * R0) ^ 2 * (Real.cos (4 * (Φ0 - θ)) ^ 2 + Real.sin (4 * (Φ0 - θ)) ^ 2) := by
              rw [hsq]; ring
    rw [hpoly, htrig0, mul_one, Real.sqrt_sq (by positivity)]; ring
  · simp only [polarR1_def, polarElasticMatrix_apply_00, polarElasticMatrix_apply_11,
      polarElasticMatrix_apply_02, polarElasticMatrix_apply_12]
    have hpoly :
        (T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) + 4 * R1 * Real.cos (2 * (Φ1 - θ)) -
          (T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) - 4 * R1 * Real.cos (2 * (Φ1 - θ)))) ^ 2 +
        2 * (Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) +
          Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))) ^ 2 =
        (8 * R1) ^ 2 * (Real.cos (2 * (Φ1 - θ)) ^ 2 + Real.sin (2 * (Φ1 - θ)) ^ 2) := by
      calc
        _ = (8 * R1 * Real.cos (2 * (Φ1 - θ))) ^ 2 +
              2 * Real.sqrt 2 ^ 2 * (4 * R1 * Real.sin (2 * (Φ1 - θ))) ^ 2 := by ring
        _ = (8 * R1) ^ 2 * (Real.cos (2 * (Φ1 - θ)) ^ 2 + Real.sin (2 * (Φ1 - θ)) ^ 2) := by
              rw [hsq]; ring
    rw [hpoly, htrig1, mul_one, Real.sqrt_sq (by positivity)]; ring

/-- Polar angle tangent identities `tan 4(Φ₀ - θ)` and `tan 2(Φ₁ - θ)` (Eq. (10), lines 5–6;
note the exact coefficient `√2` in `tan 2(Φ₁ - θ)`). -/
theorem polar_tan_angles (T0 T1 R0 R1 Φ0 Φ1 θ : ℝ) :
    let C := polarElasticMatrix T0 T1 R0 R1 Φ0 Φ1 θ
    (R0 * Real.cos (4 * (Φ0 - θ)) ≠ 0 →
      2 * Real.sqrt 2 * (C 0 2 - C 1 2) / (C 0 0 - 2 * C 0 1 - 2 * C 2 2 + C 1 1) =
        Real.tan (4 * (Φ0 - θ))) ∧
    (R1 * Real.cos (2 * (Φ1 - θ)) ≠ 0 →
      Real.sqrt 2 * (C 0 2 + C 1 2) / (C 0 0 - C 1 1) = Real.tan (2 * (Φ1 - θ))) := by
  dsimp only
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · simp only [polarElasticMatrix_apply_02, polarElasticMatrix_apply_12,
      polarElasticMatrix_apply_00, polarElasticMatrix_apply_01, polarElasticMatrix_apply_22,
      polarElasticMatrix_apply_11, Real.tan_eq_sin_div_cos]
    have hnum :
        2 * Real.sqrt 2 *
          (Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) -
           Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))) =
        8 * R0 * Real.sin (4 * (Φ0 - θ)) := by
      calc
        _ = 4 * (Real.sqrt 2 * Real.sqrt 2) * R0 * Real.sin (4 * (Φ0 - θ)) := by ring
        _ = 8 * R0 * Real.sin (4 * (Φ0 - θ)) := by rw [hsq]; ring
    have hden :
        T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) + 4 * R1 * Real.cos (2 * (Φ1 - θ)) -
          2 * (-T0 + 2 * T1 - R0 * Real.cos (4 * (Φ0 - θ))) -
          2 * (2 * (T0 - R0 * Real.cos (4 * (Φ0 - θ)))) +
          (T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) - 4 * R1 * Real.cos (2 * (Φ1 - θ))) =
        8 * R0 * Real.cos (4 * (Φ0 - θ)) := by ring
    rw [hnum, hden]
    have hcos : Real.cos (4 * (Φ0 - θ)) ≠ 0 := right_ne_zero_of_mul hne
    have hR0 : R0 ≠ 0 := left_ne_zero_of_mul hne
    field_simp [hR0, hcos]
  · simp only [polarElasticMatrix_apply_02, polarElasticMatrix_apply_12,
      polarElasticMatrix_apply_00, polarElasticMatrix_apply_11, Real.tan_eq_sin_div_cos]
    have hnum :
        Real.sqrt 2 *
          (Real.sqrt 2 * (R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ))) +
           Real.sqrt 2 * (-R0 * Real.sin (4 * (Φ0 - θ)) + 2 * R1 * Real.sin (2 * (Φ1 - θ)))) =
        8 * R1 * Real.sin (2 * (Φ1 - θ)) := by
      calc
        _ = 4 * (Real.sqrt 2 * Real.sqrt 2) * R1 * Real.sin (2 * (Φ1 - θ)) := by ring
        _ = 8 * R1 * Real.sin (2 * (Φ1 - θ)) := by rw [hsq]; ring
    have hden :
        T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) + 4 * R1 * Real.cos (2 * (Φ1 - θ)) -
          (T0 + 2 * T1 + R0 * Real.cos (4 * (Φ0 - θ)) - 4 * R1 * Real.cos (2 * (Φ1 - θ))) =
        8 * R1 * Real.cos (2 * (Φ1 - θ)) := by ring
    rw [hnum, hden]
    have hcos : Real.cos (2 * (Φ1 - θ)) ≠ 0 := right_ne_zero_of_mul hne
    have hR1 : R1 ≠ 0 := left_ne_zero_of_mul hne
    field_simp [hR1, hcos]

/-- Every symmetric `3 × 3` Kelvin matrix `C` admits a polar representation with invariants
`polarT0 C, polarT1 C, polarR0 C, polarR1 C` and angles `Φ₀, Φ₁`. -/
theorem exists_polarElasticMatrix {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) :
    ∃ Φ0 Φ1 : ℝ,
      polarElasticMatrix (polarT0 C) (polarT1 C) (polarR0 C) (polarR1 C) Φ0 Φ1 0 = C := by
  let z0 : ℂ := ⟨C 0 0 - 2 * C 0 1 - 2 * C 2 2 + C 1 1, 2 * Real.sqrt 2 * (C 0 2 - C 1 2)⟩
  let z1 : ℂ := ⟨C 0 0 - C 1 1, Real.sqrt 2 * (C 0 2 + C 1 2)⟩
  refine ⟨z0.arg / 4, z1.arg / 2, ?_⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm0 : polarR0 C = ‖z0‖ / 8 := by
    rw [polarR0_def, Complex.norm_def, Complex.normSq_apply]
    congr 2; simp only [z0]
    calc
      (C 0 0 - 2 * C 0 1 - 2 * C 2 2 + C 1 1) ^ 2 + 8 * (C 0 2 - C 1 2) ^ 2
        = (C 0 0 - 2 * C 0 1 - 2 * C 2 2 + C 1 1) ^ 2 +
            4 * Real.sqrt 2 ^ 2 * (C 0 2 - C 1 2) ^ 2 := by rw [hsq]; ring
      _ = _ := by ring
  have hnorm1 : polarR1 C = ‖z1‖ / 8 := by
    rw [polarR1_def, Complex.norm_def, Complex.normSq_apply]
    congr 2; simp only [z1]
    calc
      (C 0 0 - C 1 1) ^ 2 + 2 * (C 0 2 + C 1 2) ^ 2
        = (C 0 0 - C 1 1) ^ 2 + Real.sqrt 2 ^ 2 * (C 0 2 + C 1 2) ^ 2 := by rw [hsq]
      _ = _ := by ring
  have hc0 : polarR0 C * Real.cos (4 * (z0.arg / 4 - 0)) =
      (C 0 0 - 2 * C 0 1 - 2 * C 2 2 + C 1 1) / 8 := by
    have ha : 4 * (z0.arg / 4 - 0) = z0.arg := by ring
    rw [hnorm0, ha, div_mul_eq_mul_div, Complex.norm_mul_cos_arg]
  have hs0 : polarR0 C * Real.sin (4 * (z0.arg / 4 - 0)) =
      Real.sqrt 2 * (C 0 2 - C 1 2) / 4 := by
    have ha : 4 * (z0.arg / 4 - 0) = z0.arg := by ring
    rw [hnorm0, ha, div_mul_eq_mul_div, Complex.norm_mul_sin_arg]
    simp only [z0]; ring
  have hc1 : polarR1 C * Real.cos (2 * (z1.arg / 2 - 0)) = (C 0 0 - C 1 1) / 8 := by
    have ha : 2 * (z1.arg / 2 - 0) = z1.arg := by ring
    rw [hnorm1, ha, div_mul_eq_mul_div, Complex.norm_mul_cos_arg]
  have hs1 : polarR1 C * Real.sin (2 * (z1.arg / 2 - 0)) =
      Real.sqrt 2 * (C 0 2 + C 1 2) / 8 := by
    have ha : 2 * (z1.arg / 2 - 0) = z1.arg := by ring
    rw [hnorm1, ha, div_mul_eq_mul_div, Complex.norm_mul_sin_arg]
  have h10 : C 1 0 = C 0 1 := hC.apply 0 1
  have h20 : C 2 0 = C 0 2 := hC.apply 0 2
  have h21 : C 2 1 = C 1 2 := hC.apply 1 2
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, polarElasticMatrix_apply_00, polarT0_def, polarT1_def,
      mul_assoc, hc0, hc1]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, polarElasticMatrix_apply_01, polarT0_def, polarT1_def,
      hc0]; ring
  · simp only [Fin.zero_eta, Fin.reduceFinMk, polarElasticMatrix_apply_02, mul_assoc, hs0, hs1]
    calc
      Real.sqrt 2 * (Real.sqrt 2 * (C 0 2 - C 1 2) / 4 + 2 * (Real.sqrt 2 * (C 0 2 + C 1 2) / 8))
        = (Real.sqrt 2 * Real.sqrt 2) * (C 0 2 / 2) := by ring
      _ = C 0 2 := by rw [hsq2]; ring
  · simp only [Fin.mk_one, Fin.zero_eta, polarElasticMatrix_apply_10, polarT0_def, polarT1_def,
      hc0, h10]; ring
  · simp only [Fin.mk_one, polarElasticMatrix_apply_11, polarT0_def, polarT1_def,
      mul_assoc, hc0, hc1]; ring
  · simp only [Fin.mk_one, Fin.reduceFinMk, polarElasticMatrix_apply_12, neg_mul, mul_assoc,
      hs0, hs1]
    calc
      Real.sqrt 2 * (-(Real.sqrt 2 * (C 0 2 - C 1 2) / 4) +
          2 * (Real.sqrt 2 * (C 0 2 + C 1 2) / 8))
        = (Real.sqrt 2 * Real.sqrt 2) * (C 1 2 / 2) := by ring
      _ = C 1 2 := by rw [hsq2]; ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, polarElasticMatrix_apply_20, mul_assoc,
      hs0, hs1, h20]
    calc
      Real.sqrt 2 * (Real.sqrt 2 * (C 0 2 - C 1 2) / 4 + 2 * (Real.sqrt 2 * (C 0 2 + C 1 2) / 8))
        = (Real.sqrt 2 * Real.sqrt 2) * (C 0 2 / 2) := by ring
      _ = C 0 2 := by rw [hsq2]; ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, polarElasticMatrix_apply_21, neg_mul, mul_assoc,
      hs0, hs1, h21]
    calc
      Real.sqrt 2 * (-(Real.sqrt 2 * (C 0 2 - C 1 2) / 4) +
          2 * (Real.sqrt 2 * (C 0 2 + C 1 2) / 8))
        = (Real.sqrt 2 * Real.sqrt 2) * (C 1 2 / 2) := by ring
      _ = C 1 2 := by rw [hsq2]; ring
  · simp only [Fin.reduceFinMk, polarElasticMatrix_apply_22, polarT0_def, hc0]; ring

/-- Ordinary orthotropy in polar coordinates: `Φ₀ - Φ₁ = K * (π / 4)` for `K ∈ {0, 1}`. -/
def IsOrdinaryOrthotropicPolar (Φ0 Φ1 : ℝ) : Prop :=
  ∃ k : Fin 2, Φ0 - Φ1 = (k : ℝ) * (Real.pi / 4)

theorem isOrdinaryOrthotropicPolar_def (Φ0 Φ1 : ℝ) :
    IsOrdinaryOrthotropicPolar Φ0 Φ1 = ∃ k : Fin 2, Φ0 - Φ1 = (k : ℝ) * (Real.pi / 4) := by rfl

/-- `R₀`-orthotropy: vanishing of the first anisotropy modulus `R₀ = 0`. -/
def IsR0OrthotropicPolar (R0 : ℝ) : Prop := R0 = 0

theorem isR0OrthotropicPolar_def (R0 : ℝ) : IsR0OrthotropicPolar R0 = (R0 = 0) := by rfl

/-- Square symmetry: vanishing of the second anisotropy modulus `R₁ = 0`. -/
def IsSquareSymmetricPolar (R1 : ℝ) : Prop := R1 = 0

theorem isSquareSymmetricPolar_def (R1 : ℝ) : IsSquareSymmetricPolar R1 = (R1 = 0) := by rfl

/-- Planar isotropy: vanishing of both anisotropy moduli `R₀ = 0 ∧ R₁ = 0`. -/
def IsIsotropicPolar (R0 R1 : ℝ) : Prop := R0 = 0 ∧ R1 = 0

theorem isIsotropicPolar_def (R0 R1 : ℝ) :
    IsIsotropicPolar R0 R1 = (R0 = 0 ∧ R1 = 0) := by rfl

end PlanarKelvinAndPolarDefs

end Papers.arxiv_2309_04512
