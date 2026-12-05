module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Toric.PlanarCone
public import PaperLib.Geometry.Toric.SmoothFanTwelve
public import Papers.arxiv_2309_02339.Defs
public import Papers.arxiv_2309_02339.DedekindLHS

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Cone Sail, Dual Functionals, and Dual Triangle Positivity

This module formalizes the rational cone dual functional `m_σ`, the minimal Hirzebruch--Jung sail
boundary `ConeSail u₁ u₂`, and the dual triangle orientation identities used in Sections 3 and 4 of
Bücking--Haase--Schaller--de Wiljes (`arXiv:2309.02339`):

1. **Cone dual vector and rational dual basis**:
   - `coneDual u₁ u₂` (`m_σ ∈ ℚ²`): the unique rational functional satisfying `⟨m_σ, u₁⟩ = -1` and
     `⟨m_σ, u₂⟩ = -1`, together with the dual basis `(dualBasisFst u₁ u₂, dualBasisSnd u₁ u₂)`.
2. **Minimal Hirzebruch--Jung sail `ConeSail u₁ u₂`**:
   - Ordered boundary lattice points `pts 0 = u₂, pts 1, ..., pts k = u₁` of `sail_σ`
     (`det(pts (i + 1), pts i) = 1` and convexity `det(pts (i + 2), pts i) ≥ 2`).
   - Integral sail dual vectors `S.dualVec i = smoothPairDual (pts (i + 1)) (pts i)` (`m_{σ, i}`),
     complement normalized volume `S.complementNvol = V - k_σ`, and dual triangles volume sum
     `S.dualTrianglesNvol = ∑_{i=1}^{k_σ - 1} v(conv(m_σ, m_{σ, i}, m_{σ, i+1}))`.
3. **Sail monotonicity, triangle containment, and dual triangle positivity**:
   - Strict monotonicity of `j ↦ det(pts j, pts i)` and `S.k ≤ V`.
   - Containment `pts i ∈ ∇_σ` (`ConeSail.pts_in_triangle`).
   - Exact formula `det(m_{σ, i} - m_σ, m_{σ, i+1} - m_σ) = (λ_i - 2)(1 + κ(pts (i + 1))) ≥ 0`
     (`ConeSail.dualTriangle_det_eq`, `ConeSail.dualTrianglesNvol_eq_signed`).

## Main declarations

- `Papers.arxiv_2309_02339.coneDual`, `Papers.arxiv_2309_02339.dualBasisFst`,
  `Papers.arxiv_2309_02339.dualBasisSnd`.
- `Papers.arxiv_2309_02339.ConeSail.dualVec`,
  `Papers.arxiv_2309_02339.ConeSail.complementNvol`,
  `Papers.arxiv_2309_02339.ConeSail.dualTrianglesNvol`,
  `Papers.arxiv_2309_02339.ConeSail.signedDualTrianglesNvol`.
- `Papers.arxiv_2309_02339.ConeSail.pts_in_triangle`,
  `Papers.arxiv_2309_02339.ConeSail.penultimate_gen_eq`,
  `Papers.arxiv_2309_02339.ConeSail.dualVec_last_eq`,
  `Papers.arxiv_2309_02339.ConeSail.dualTriangle_det_eq`,
  `Papers.arxiv_2309_02339.ConeSail.dualTrianglesNvol_eq_signed`.

## Source correspondence

`main.tex`:
- : `Papers.arxiv_2309_02339.coneDual`, `Papers.arxiv_2309_02339.ConeSail`,
  `Papers.arxiv_2309_02339.ConeSail.dualVec`,
  `Papers.arxiv_2309_02339.ConeSail.dualTrianglesNvol`.
- : `Papers.arxiv_2309_02339.ConeSail.dualVec_last_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti.Toric PaperLib.Toric

namespace Papers.arxiv_2309_02339

/-! ### 1. Cone dual functional `m_σ` and rational dual basis -/

section ConeDualAndDet

/-- The rational functional `m_σ ∈ ℚ²` dual to the edge `u₁ - u₂` of a 2D cone with
`finTwoDet u₁ u₂ ≠ 0`, satisfying `⟨m_σ, u₁⟩ = -1 = ⟨m_σ, u₂⟩`. -/
def coneDual (u₁ u₂ : Fin 2 → ℤ) : Fin 2 → ℚ :=
  ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ • intToRatVec (smoothPairDual u₁ u₂)

theorem coneDual_def (u₁ u₂ : Fin 2 → ℤ) :
    coneDual u₁ u₂ = ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ • intToRatVec (smoothPairDual u₁ u₂) := rfl

/-- `⟨coneDual u₁ u₂, u₁⟩ = -1` when `finTwoDet u₁ u₂ ≠ 0`. -/
theorem ratDot_coneDual_left {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ ≠ 0) :
    ratDot (coneDual u₁ u₂) (intToRatVec u₁) = -1 := by
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have h1 := dot_smoothPairDual_left u₁ u₂
  have h1Q : (smoothPairDual u₁ u₂ 0 : ℚ) * (u₁ 0 : ℚ) +
      (smoothPairDual u₁ u₂ 1 : ℚ) * (u₁ 1 : ℚ) = -((finTwoDet u₁ u₂ : ℤ) : ℚ) := by
    exact_mod_cast h1
  rw [coneDual_def, ratDot_apply]
  simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply]
  calc ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ * (smoothPairDual u₁ u₂ 0 : ℚ) * (u₁ 0 : ℚ) +
        ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ * (smoothPairDual u₁ u₂ 1 : ℚ) * (u₁ 1 : ℚ)
      = ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ *
          ((smoothPairDual u₁ u₂ 0 : ℚ) * (u₁ 0 : ℚ) +
            (smoothPairDual u₁ u₂ 1 : ℚ) * (u₁ 1 : ℚ)) := by ring
    _ = ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ * -((finTwoDet u₁ u₂ : ℤ) : ℚ) := by rw [h1Q]
    _ = -1 := by field_simp

/-- `⟨coneDual u₁ u₂, u₂⟩ = -1` when `finTwoDet u₁ u₂ ≠ 0`. -/
theorem ratDot_coneDual_right {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ ≠ 0) :
    ratDot (coneDual u₁ u₂) (intToRatVec u₂) = -1 := by
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have h1 := dot_smoothPairDual_right u₁ u₂
  have h1Q : (smoothPairDual u₁ u₂ 0 : ℚ) * (u₂ 0 : ℚ) +
      (smoothPairDual u₁ u₂ 1 : ℚ) * (u₂ 1 : ℚ) = -((finTwoDet u₁ u₂ : ℤ) : ℚ) := by
    exact_mod_cast h1
  rw [coneDual_def, ratDot_apply]
  simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply]
  calc ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ * (smoothPairDual u₁ u₂ 0 : ℚ) * (u₂ 0 : ℚ) +
        ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ * (smoothPairDual u₁ u₂ 1 : ℚ) * (u₂ 1 : ℚ)
      = ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ *
          ((smoothPairDual u₁ u₂ 0 : ℚ) * (u₂ 0 : ℚ) +
            (smoothPairDual u₁ u₂ 1 : ℚ) * (u₂ 1 : ℚ)) := by ring
    _ = ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ * -((finTwoDet u₁ u₂ : ℤ) : ℚ) := by rw [h1Q]
    _ = -1 := by field_simp

/-- Uniqueness of `coneDual u₁ u₂`: any rational covector pairing to `-1` with both `u₁` and `u₂`
when `finTwoDet u₁ u₂ ≠ 0` equals `coneDual u₁ u₂`. -/
theorem coneDual_eq_of_ratDot_neg_one {u₁ u₂ : Fin 2 → ℤ} {m : Fin 2 → ℚ}
    (hdet : finTwoDet u₁ u₂ ≠ 0)
    (h1 : ratDot m (intToRatVec u₁) = -1) (h2 : ratDot m (intToRatVec u₂) = -1) :
    m = coneDual u₁ u₂ := by
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hdetQ : (u₁ 0 : ℚ) * (u₂ 1 : ℚ) - (u₁ 1 : ℚ) * (u₂ 0 : ℚ) = ((finTwoDet u₁ u₂ : ℤ) : ℚ) := by
    rw [finTwoDet_apply]; push_cast; rfl
  rw [ratDot_apply] at h1 h2
  simp only [intToRatVec_apply] at h1 h2
  ext k; fin_cases k
  · change m 0 = coneDual u₁ u₂ 0
    rw [coneDual_def]
    simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply, smoothPairDual_zero]
    push_cast; field_simp
    linear_combination (u₂ 1 : ℚ) * h1 - (u₁ 1 : ℚ) * h2 - m 0 * hdetQ
  · change m 1 = coneDual u₁ u₂ 1
    rw [coneDual_def]
    simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply, smoothPairDual_one]
    push_cast; field_simp
    linear_combination -(u₂ 0 : ℚ) * h1 + (u₁ 0 : ℚ) * h2 - m 1 * hdetQ

/-- When `finTwoDet u₁ u₂ = 1`, `coneDual u₁ u₂ = intToRatVec (smoothPairDual u₁ u₂)`. -/
theorem coneDual_eq_smoothPairDual {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ = 1) :
    coneDual u₁ u₂ = intToRatVec (smoothPairDual u₁ u₂) := by
  rw [coneDual_def, hdet]; simp

/-- First dual basis vector `u₁^*` in `ℚ²` satisfying `⟨u₁^*, u₁⟩ = 1` and `⟨u₁^*, u₂⟩ = 0`. -/
def dualBasisFst (u₁ u₂ : Fin 2 → ℤ) : Fin 2 → ℚ :=
  ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ • ![(u₂ 1 : ℚ), -(u₂ 0 : ℚ)]

/-- Second dual basis vector `u₂^*` in `ℚ²` satisfying `⟨u₂^*, u₁⟩ = 0` and `⟨u₂^*, u₂⟩ = 1`. -/
def dualBasisSnd (u₁ u₂ : Fin 2 → ℤ) : Fin 2 → ℚ :=
  ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ • ![-(u₁ 1 : ℚ), (u₁ 0 : ℚ)]

/-- Decomposition `coneDual u₁ u₂ = -u₁^* - u₂^*` in the dual basis. -/
theorem coneDual_eq_neg_dualBasis_sum (u₁ u₂ : Fin 2 → ℤ) :
    coneDual u₁ u₂ = -dualBasisFst u₁ u₂ - dualBasisSnd u₁ u₂ := by
  ext k; fin_cases k
  · change coneDual u₁ u₂ 0 = (-dualBasisFst u₁ u₂ - dualBasisSnd u₁ u₂) 0
    simp only [coneDual_def, dualBasisFst, dualBasisSnd, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, intToRatVec_apply, smoothPairDual_zero, Matrix.cons_val_zero]
    push_cast; ring
  · change coneDual u₁ u₂ 1 = (-dualBasisFst u₁ u₂ - dualBasisSnd u₁ u₂) 1
    simp only [coneDual_def, dualBasisFst, dualBasisSnd, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, intToRatVec_apply, smoothPairDual_one, Matrix.cons_val_one]
    push_cast; ring

/-- Determinant of the dual basis equals `V⁻¹`. -/
theorem finTwoDet_dualBasis {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ ≠ 0) :
    finTwoDet (dualBasisFst u₁ u₂) (dualBasisSnd u₁ u₂) = ((finTwoDet u₁ u₂ : ℤ) : ℚ)⁻¹ := by
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hdetQ : (u₁ 0 : ℚ) * (u₂ 1 : ℚ) - (u₁ 1 : ℚ) * (u₂ 0 : ℚ) = ((finTwoDet u₁ u₂ : ℤ) : ℚ) := by
    rw [finTwoDet_apply]; push_cast; rfl
  rw [finTwoDet_apply]
  simp only [dualBasisFst, dualBasisSnd, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  linear_combination hdetQ

/-- Pairing `⟨u₁^*, u₁⟩ = 1` when `finTwoDet u₁ u₂ ≠ 0`. -/
theorem ratDot_dualBasisFst_left {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ ≠ 0) :
    ratDot (dualBasisFst u₁ u₂) (intToRatVec u₁) = 1 := by
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hdetQ : (u₁ 0 : ℚ) * (u₂ 1 : ℚ) - (u₁ 1 : ℚ) * (u₂ 0 : ℚ) = ((finTwoDet u₁ u₂ : ℤ) : ℚ) := by
    rw [finTwoDet_apply]; push_cast; rfl
  rw [ratDot_apply, dualBasisFst]; simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; linarith

/-- Pairing `⟨u₁^*, u₂⟩ = 0`. -/
theorem ratDot_dualBasisFst_right (u₁ u₂ : Fin 2 → ℤ) :
    ratDot (dualBasisFst u₁ u₂) (intToRatVec u₂) = 0 := by
  rw [ratDot_apply, dualBasisFst]; simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Pairing `⟨u₂^*, u₁⟩ = 0`. -/
theorem ratDot_dualBasisSnd_left (u₁ u₂ : Fin 2 → ℤ) :
    ratDot (dualBasisSnd u₁ u₂) (intToRatVec u₁) = 0 := by
  rw [ratDot_apply, dualBasisSnd]; simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Pairing `⟨u₂^*, u₂⟩ = 1` when `finTwoDet u₁ u₂ ≠ 0`. -/
theorem ratDot_dualBasisSnd_right {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ ≠ 0) :
    ratDot (dualBasisSnd u₁ u₂) (intToRatVec u₂) = 1 := by
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hdetQ : (u₁ 0 : ℚ) * (u₂ 1 : ℚ) - (u₁ 1 : ℚ) * (u₂ 0 : ℚ) = ((finTwoDet u₁ u₂ : ℤ) : ℚ) := by
    rw [finTwoDet_apply]; push_cast; rfl
  rw [ratDot_apply, dualBasisSnd]; simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; linarith

/-- Pairing `⟨coneDual u₁ u₂, n⟩` agrees with `coneKappa u₁ u₂ n`. -/
theorem ratDot_coneDual_eq_coneKappa {u₁ u₂ : Fin 2 → ℤ} (n : Fin 2 → ℤ) :
    ratDot (coneDual u₁ u₂) (intToRatVec n) = coneKappa u₁ u₂ n := by
  rw [coneDual_def, coneKappa_def, ratDot_apply]
  simp only [Pi.smul_apply, smul_eq_mul, intToRatVec_apply, smoothPairDual_zero,
    smoothPairDual_one, finTwoDet_apply]
  push_cast; ring

end ConeDualAndDet

/-! ### 2. Minimal sail of a positively oriented 2D lattice cone -/

section ConeSailDef

namespace ConeSail

variable {u₁ u₂ : Fin 2 → ℤ}

/-- At every interior vertex `pts (i + 1)` of a `ConeSail`, `pts i + pts (i + 2) = λ • pts (i + 1)`
where `λ = finTwoDet (pts (i + 2)) (pts i) ≥ 2`. -/
theorem interior_relation (S : ConeSail u₁ u₂) {i : ℕ} (hi : i + 2 ≤ S.k) :
    S.pts ⟨i, by omega⟩ + S.pts ⟨i + 2, by omega⟩ =
      finTwoDet (S.pts ⟨i + 2, by omega⟩) (S.pts ⟨i, by omega⟩) • S.pts ⟨i + 1, by omega⟩ := by
  have h1 : finTwoDet (S.pts ⟨i + 1, by omega⟩) (S.pts ⟨i, by omega⟩) = 1 :=
    S.unimodular ⟨i, by omega⟩
  have h2 : finTwoDet (S.pts ⟨i + 2, by omega⟩) (S.pts ⟨i + 1, by omega⟩) = 1 :=
    S.unimodular ⟨i + 1, by omega⟩
  have hexp := finTwoDet_basis_eq h1 (w := S.pts ⟨i + 2, by omega⟩)
  rw [finTwoDet_swap (S.pts ⟨i + 2, by omega⟩) (S.pts ⟨i + 1, by omega⟩), h2] at hexp
  ext t
  have ht := congrFun hexp t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
  linarith

/-- The integral dual functional `m_{σ, i} ∈ ℤ²` of the `i`-th unimodular cone
`cone(pts (i + 1), pts i)` (enumerated `0 ≤ i < k_σ` from `u₂` to `u₁`). -/
def dualVec (S : ConeSail u₁ u₂) (i : Fin S.k) : Fin 2 → ℤ :=
  smoothPairDual (S.pts i.succ) (S.pts i.castSucc)

theorem dualVec_def (S : ConeSail u₁ u₂) (i : Fin S.k) :
    S.dualVec i = smoothPairDual (S.pts i.succ) (S.pts i.castSucc) := rfl

/-- `⟨m_{σ, i}, pts (i + 1)⟩ = -1`. -/
theorem ratDot_dualVec_succ (S : ConeSail u₁ u₂) (i : Fin S.k) :
    ratDot (intToRatVec (S.dualVec i)) (intToRatVec (S.pts i.succ)) = -1 := by
  have h := dot_smoothPairDual_left (S.pts i.succ) (S.pts i.castSucc)
  rw [S.unimodular i] at h
  rw [dualVec_def, ratDot_apply]
  simp only [intToRatVec_apply]
  exact_mod_cast h

/-- `⟨m_{σ, i}, pts i⟩ = -1`. -/
theorem ratDot_dualVec_castSucc (S : ConeSail u₁ u₂) (i : Fin S.k) :
    ratDot (intToRatVec (S.dualVec i)) (intToRatVec (S.pts i.castSucc)) = -1 := by
  have h := dot_smoothPairDual_right (S.pts i.succ) (S.pts i.castSucc)
  rw [S.unimodular i] at h
  rw [dualVec_def, ratDot_apply]
  simp only [intToRatVec_apply]
  exact_mod_cast h

/-- The normalized volume `v(∇_σ \ sail_σ) = V - k_σ` (since `∇_σ` has normalized volume `V` and
`sail_σ` is the disjoint union of `k_σ` unimodular triangles of normalized volume `1`). -/
def complementNvol (S : ConeSail u₁ u₂) : ℚ :=
  ((finTwoDet u₁ u₂ : ℤ) : ℚ) - (S.k : ℚ)

theorem complementNvol_def (S : ConeSail u₁ u₂) :
    S.complementNvol = ((finTwoDet u₁ u₂ : ℤ) : ℚ) - (S.k : ℚ) := rfl

/-- The sum `∑_{i=1}^{k_σ - 1} v(conv(m_σ, m_{σ, i}, m_{σ, i+1}))` of normalized volumes of the
dual triangles from Definition `convmsigma`. -/
def dualTrianglesNvol (S : ConeSail u₁ u₂) : ℚ :=
  ∑ i ∈ Finset.range (S.k - 1),
    if hi : i + 1 < S.k then
      ratTriangleNvol (coneDual u₁ u₂)
        (intToRatVec (S.dualVec ⟨i, by omega⟩))
        (intToRatVec (S.dualVec ⟨i + 1, hi⟩))
    else 0

theorem dualTrianglesNvol_def (S : ConeSail u₁ u₂) :
    S.dualTrianglesNvol =
      ∑ i ∈ Finset.range (S.k - 1),
        if hi : i + 1 < S.k then
          ratTriangleNvol (coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨i, by omega⟩))
            (intToRatVec (S.dualVec ⟨i + 1, hi⟩))
        else 0 := rfl

/-- The signed dual triangle determinant sum
`∑_{i=0}^{k_σ - 2} det(m_{σ, i} - m_σ, m_{σ, i+1} - m_σ)`, which equals `dualTrianglesNvol`
since every triangle `(m_σ, m_{σ, i}, m_{σ, i+1})` is positively oriented. -/
def signedDualTrianglesNvol (S : ConeSail u₁ u₂) : ℚ :=
  ∑ i ∈ Finset.range (S.k - 1),
    if hi : i + 1 < S.k then
      finTwoDet
        (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
        (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
    else 0

theorem signedDualTrianglesNvol_def (S : ConeSail u₁ u₂) :
    S.signedDualTrianglesNvol =
      ∑ i ∈ Finset.range (S.k - 1),
        if hi : i + 1 < S.k then
          finTwoDet
            (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂)
        else 0 := rfl

/-- For any sail, the first dual vector `m_{σ, 0}` and `m_σ` both pair to `-1` with `u₂`, so
`m_{σ, 0} - m_σ` is collinear with `m - m_σ` for any `m` pairing to `-1` with `u₂`. -/
theorem dualVec_zero_sub_coneDual_collinear (S : ConeSail u₁ u₂) {m : Fin 2 → ℚ}
    (hdet : finTwoDet u₁ u₂ ≠ 0) (hm : ratDot m (intToRatVec u₂) = -1) :
    finTwoDet (intToRatVec (S.dualVec ⟨0, by have := S.hk; omega⟩) - coneDual u₁ u₂)
      (m - coneDual u₁ u₂) = 0 := by
  have h1 : ratDot (intToRatVec (S.dualVec ⟨0, by have := S.hk; omega⟩) - coneDual u₁ u₂)
      (intToRatVec u₂) = 0 := by
    have ha := S.ratDot_dualVec_castSucc ⟨0, by have := S.hk; omega⟩
    have hb := ratDot_coneDual_right hdet
    rw [show (⟨0, by have := S.hk; omega⟩ : Fin S.k).castSucc = ⟨0, by have := S.hk; omega⟩ from
      rfl, S.pts_zero] at ha
    rw [ratDot_apply] at ha hb ⊢
    simp only [Pi.sub_apply]
    linarith
  have h2 : ratDot (m - coneDual u₁ u₂) (intToRatVec u₂) = 0 := by
    have hb := ratDot_coneDual_right hdet
    rw [ratDot_apply] at hm hb ⊢
    simp only [Pi.sub_apply]
    linarith
  have hu2_ne : u₂ 0 ≠ 0 ∨ u₂ 1 ≠ 0 := by
    by_contra h0; push Not at h0
    apply hdet; rw [finTwoDet_apply, h0.1, h0.2]; ring
  rw [ratDot_apply] at h1 h2
  simp only [intToRatVec_apply] at h1 h2
  rw [finTwoDet_apply]
  rcases hu2_ne with h0 | h0
  · have h0Q : (u₂ 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
    apply mul_left_cancel₀ h0Q
    linear_combination (m - coneDual u₁ u₂) 1 * h1 -
      (intToRatVec (S.dualVec ⟨0, by have := S.hk; omega⟩) - coneDual u₁ u₂) 1 * h2
  · have h0Q : (u₂ 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0
    apply mul_left_cancel₀ h0Q
    linear_combination -(m - coneDual u₁ u₂) 0 * h1 +
      (intToRatVec (S.dualVec ⟨0, by have := S.hk; omega⟩) - coneDual u₁ u₂) 0 * h2

/-- Fundamental telescoping formula for the signed dual triangle sum when shifting the basepoint
from `m` to `m'`:
`∑_{i=0}^{k-2} det(v_i - m', v_{i+1} - m') - ∑_{i=0}^{k-2} det(v_i - m, v_{i+1} - m) =
det(v_{k-1} - m, m' - m) - det(v_0 - m, m' - m)`. -/
theorem signedDualTriangles_shift_basepoint {k : ℕ} (hk : 1 ≤ k) (v : Fin k → (Fin 2 → ℚ))
    (m m' : Fin 2 → ℚ) :
    (∑ i ∈ Finset.range (k - 1),
      if hi : i + 1 < k then finTwoDet (v ⟨i, by omega⟩ - m') (v ⟨i + 1, hi⟩ - m') else 0) -
    (∑ i ∈ Finset.range (k - 1),
      if hi : i + 1 < k then finTwoDet (v ⟨i, by omega⟩ - m) (v ⟨i + 1, hi⟩ - m) else 0) =
    finTwoDet (v ⟨k - 1, by omega⟩ - m) (m' - m) -
      finTwoDet (v ⟨0, by omega⟩ - m) (m' - m) := by
  have hterm : ∀ i ∈ Finset.range (k - 1),
      (if hi : i + 1 < k then finTwoDet (v ⟨i, by omega⟩ - m') (v ⟨i + 1, hi⟩ - m') else 0) -
      (if hi : i + 1 < k then finTwoDet (v ⟨i, by omega⟩ - m) (v ⟨i + 1, hi⟩ - m) else 0) =
      (if hi : i + 1 < k then finTwoDet (v ⟨i + 1, hi⟩ - m) (m' - m) else 0) -
      (if hi : i < k then finTwoDet (v ⟨i, hi⟩ - m) (m' - m) else 0) := by
    intro i hi
    have hi_lt : i + 1 < k := by rw [Finset.mem_range] at hi; omega
    have hi0_lt : i < k := by omega
    rw [dite_eq_left hi_lt, dite_eq_left hi_lt, dite_eq_left hi_lt, dite_eq_left hi0_lt]
    simp only [finTwoDet_apply, Pi.sub_apply]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm]
  let f : ℕ → ℚ := fun i ↦ if hi : i < k then finTwoDet (v ⟨i, hi⟩ - m) (m' - m) else 0
  change ∑ i ∈ Finset.range (k - 1), (f (i + 1) - f i) =
    finTwoDet (v ⟨k - 1, by omega⟩ - m) (m' - m) - finTwoDet (v ⟨0, by omega⟩ - m) (m' - m)
  rw [Finset.sum_range_sub]
  simp only [f, dite_eq_left (show k - 1 < k by omega), dite_eq_left (show 0 < k by omega)]

/-- Unimodular cones satisfy `complementNvol = 0` and `dualTrianglesNvol = 0`. -/
theorem ofUnimodular_complementNvol {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ = 1) :
    (ofUnimodular hdet).complementNvol = 0 := by
  rw [complementNvol_def, hdet]; simp

theorem ofUnimodular_dualTrianglesNvol {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ = 1) :
    (ofUnimodular hdet).dualTrianglesNvol = 0 := by
  rw [dualTrianglesNvol_def]; simp

theorem ofUnimodular_signedDualTrianglesNvol {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ = 1) :
    (ofUnimodular hdet).signedDualTrianglesNvol = 0 := by
  rw [signedDualTrianglesNvol_def]; simp

/-- Exact characterization of the sail points' determinants: at `k - 1` (when `2 ≤ k`) we have
`finTwoDet u₁ (pts (k - 1)) = 1`. -/
theorem det_last_pred (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k) :
    finTwoDet u₁ (S.pts ⟨S.k - 1, by omega⟩) = 1 := by
  have h := S.unimodular ⟨S.k - 1, by omega⟩
  have h1 : (⟨S.k - 1, by omega⟩ : Fin S.k).succ = ⟨S.k, by omega⟩ := by ext; simp; omega
  have h2 : (⟨S.k - 1, by omega⟩ : Fin S.k).castSucc = ⟨S.k - 1, by omega⟩ := rfl
  rw [h1, h2, S.pts_last] at h
  exact h

/-- Along any `ConeSail u₁ u₂`, for every `j < i` we have `finTwoDet (pts i) (pts j) ≥ 1`, and for
every `j < i < k` we have `finTwoDet (pts i) (pts j) < finTwoDet (pts (i + 1)) (pts j)`. -/
theorem det_pts_pos_and_strictMono (S : ConeSail u₁ u₂) :
    ∀ d : ℕ, ∀ j : ℕ, (hjd : j + d + 1 ≤ S.k) →
      1 ≤ finTwoDet (S.pts ⟨j + d + 1, by omega⟩) (S.pts ⟨j, by omega⟩) ∧
      (∀ (h2 : j + d + 2 ≤ S.k),
        finTwoDet (S.pts ⟨j + d + 1, by omega⟩) (S.pts ⟨j, by omega⟩) <
          finTwoDet (S.pts ⟨j + d + 2, by omega⟩) (S.pts ⟨j, by omega⟩)) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have h1 : finTwoDet (S.pts ⟨j + 1, by omega⟩) (S.pts ⟨j, by omega⟩) = 1 :=
      S.unimodular ⟨j, by omega⟩
    have hi1 : (⟨j + 0 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨j + 1, by omega⟩ := rfl
    refine ⟨by rw [hi1, h1], fun h2 ↦ ?_⟩
    have hi2 : (⟨j + 0 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨j + 2, by omega⟩ := rfl
    have hconv := S.convex j (by omega)
    rw [hi1, hi2, h1]; omega
  | succ d ih =>
    intro j hj
    have hprev := ih j (by omega)
    have hgt : finTwoDet (S.pts ⟨j + d + 1, by omega⟩) (S.pts ⟨j, by omega⟩) <
        finTwoDet (S.pts ⟨j + d + 2, by omega⟩) (S.pts ⟨j, by omega⟩) :=
      hprev.2 (by omega)
    have ha1 : (⟨j + (d + 1) + 1, by omega⟩ : Fin (S.k + 1)) = ⟨j + d + 2, by omega⟩ := by
      ext; simp; omega
    have hpos : 1 ≤ finTwoDet (S.pts ⟨j + d + 2, by omega⟩) (S.pts ⟨j, by omega⟩) := by
      have := hprev.1; omega
    refine ⟨by rw [ha1]; exact hpos, fun h2 ↦ ?_⟩
    have ha2 : (⟨j + (d + 1) + 2, by omega⟩ : Fin (S.k + 1)) = ⟨j + d + 3, by omega⟩ := by
      ext; simp; omega
    have hrel := S.interior_relation (i := j + d + 1) (by omega)
    have hdet := congrArg (fun z ↦ finTwoDet z (S.pts ⟨j, by omega⟩)) hrel
    rw [finTwoDet_add_left, finTwoDet_smul_left] at hdet
    have hb1 : (⟨j + d + 1 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨j + d + 2, by omega⟩ := by
      ext; simp
    have hb2 : (⟨j + d + 1 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨j + d + 3, by omega⟩ := by
      ext; simp
    rw [hb1, hb2] at hdet
    have hlam : 2 ≤ finTwoDet (S.pts ⟨j + d + 3, by omega⟩) (S.pts ⟨j + d + 1, by omega⟩) := by
      have hc := S.convex (j + d + 1) (by omega)
      rwa [hb2] at hc
    rw [ha1, ha2]
    nlinarith

/-- For any `ConeSail u₁ u₂` and `i < j ≤ k`, `1 ≤ finTwoDet (pts j) (pts i)`. -/
theorem det_pts_pos (S : ConeSail u₁ u₂) {i j : ℕ} (hij : i < j) (hj : j ≤ S.k) :
    1 ≤ finTwoDet (S.pts ⟨j, by omega⟩) (S.pts ⟨i, by omega⟩) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  exact (S.det_pts_pos_and_strictMono d i hj).1

/-- For any `ConeSail u₁ u₂`, `finTwoDet u₁ u₂ ≥ S.k ≥ 1`. -/
theorem k_le_det (S : ConeSail u₁ u₂) : (S.k : ℤ) ≤ finTwoDet u₁ u₂ := by
  have hmono : ∀ t : ℕ, (ht : t ≤ S.k) →
      (t : ℤ) ≤ finTwoDet (S.pts ⟨t, by omega⟩) (S.pts ⟨0, by have := S.hk; omega⟩) := by
    intro t
    induction t with
    | zero => intro _; rw [finTwoDet_self]; norm_num
    | succ t ih =>
      intro ht
      cases t with
      | zero =>
        have h1 : finTwoDet (S.pts ⟨1, by omega⟩) (S.pts ⟨0, by have := S.hk; omega⟩) = 1 :=
          S.unimodular ⟨0, by have := S.hk; omega⟩
        simpa using h1.ge
      | succ m =>
        have hprev := ih (by omega)
        have hlt := (S.det_pts_pos_and_strictMono m 0 (by omega)).2 (by omega)
        have hi1 : (⟨0 + m + 1, by omega⟩ : Fin (S.k + 1)) = ⟨m + 1, by omega⟩ := by ext; simp
        have hi2 : (⟨0 + m + 2, by omega⟩ : Fin (S.k + 1)) = ⟨m + 2, by omega⟩ := by ext; simp
        have hi3 : (⟨m + 1 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨m + 2, by omega⟩ := by ext; simp
        rw [hi1, hi2] at hlt
        rw [hi3]
        omega
  have hlast := hmono S.k le_rfl
  rw [S.pts_zero, S.pts_last] at hlast
  exact hlast

theorem det_pos (S : ConeSail u₁ u₂) : 0 < finTwoDet u₁ u₂ := by
  have := S.k_le_det; have := S.hk; omega

/-- Every sail point `pts i` lies in the triangle `∇_σ = conv(0, u₁, u₂)`:
`finTwoDet (pts i) u₂ + finTwoDet u₁ (pts i) ≤ finTwoDet u₁ u₂`. -/
theorem pts_in_triangle (S : ConeSail u₁ u₂) (i : Fin (S.k + 1)) :
    finTwoDet (S.pts i) u₂ + finTwoDet u₁ (S.pts i) ≤ finTwoDet u₁ u₂ := by
  let g : Fin (S.k + 1) → ℤ := fun t ↦ finTwoDet (S.pts t) u₂ + finTwoDet u₁ (S.pts t)
  have hg_pos : ∀ t : Fin (S.k + 1), 0 < g t := by
    intro t
    dsimp only [g]
    by_cases ht0 : t.1 = 0
    · have ht : t = ⟨0, by omega⟩ := Fin.ext ht0
      rw [ht, S.pts_zero, finTwoDet_self, zero_add]; exact S.det_pos
    · by_cases htk : t.1 = S.k
      · have ht : t = ⟨S.k, by omega⟩ := Fin.ext htk
        rw [ht, S.pts_last, finTwoDet_self, add_zero]; exact S.det_pos
      · have h1 := S.det_pts_pos (i := 0) (j := t.1) (by omega) (by omega)
        have h2 := S.det_pts_pos (i := t.1) (j := S.k) (by omega) le_rfl
        have ht_eq : (⟨t.1, by omega⟩ : Fin (S.k + 1)) = t := Fin.ext rfl
        rw [S.pts_zero, ht_eq] at h1
        rw [S.pts_last, ht_eq] at h2
        omega
  have hg_conv : ∀ t : ℕ, (ht : t + 2 ≤ S.k) →
      2 * g ⟨t + 1, by omega⟩ ≤ g ⟨t, by omega⟩ + g ⟨t + 2, by omega⟩ := by
    intro t ht
    have hrel := S.interior_relation ht
    have hd1 := congrArg (fun z ↦ finTwoDet z u₂) hrel
    have hd2 := congrArg (finTwoDet u₁) hrel
    rw [finTwoDet_add_left, finTwoDet_smul_left] at hd1
    rw [finTwoDet_add_right, finTwoDet_smul_right] at hd2
    have hlam := S.convex t ht
    have hpos := hg_pos ⟨t + 1, by omega⟩
    dsimp only [g] at hpos ⊢
    nlinarith
  have hg0 : g ⟨0, by omega⟩ = finTwoDet u₁ u₂ := by
    dsimp only [g]; rw [S.pts_zero, finTwoDet_self, zero_add]
  have hgk : g ⟨S.k, by omega⟩ = finTwoDet u₁ u₂ := by
    dsimp only [g]; rw [S.pts_last, finTwoDet_self, add_zero]
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ g ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hle_m : g i ≤ g m := hm_max i (Finset.mem_univ _)
  have hmax_le : g m ≤ finTwoDet u₁ u₂ := by
    have hex : ∃ t : ℕ, ∃ ht : t ≤ S.k, g ⟨t, by omega⟩ = g m ∧
        (t = 0 ∨ g ⟨t - 1, by omega⟩ < g m) := by
      suffices ∀ n : ℕ, (hn : n ≤ S.k) → g ⟨n, by omega⟩ = g m →
          ∃ t : ℕ, ∃ ht : t ≤ S.k, g ⟨t, by omega⟩ = g m ∧
            (t = 0 ∨ g ⟨t - 1, by omega⟩ < g m) from this m.1 (by omega) (by simp)
      intro n
      induction n with
      | zero => intro hn h0; exact ⟨0, hn, h0, Or.inl rfl⟩
      | succ n ih =>
        intro hn hsn
        have hle : g ⟨n, by omega⟩ ≤ g m := hm_max ⟨n, by omega⟩ (Finset.mem_univ _)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact ⟨n + 1, hn, hsn, Or.inr (by simpa using hlt)⟩
        · exact ih (by omega) heq
    obtain ⟨t, ht, hgt, hcase⟩ := hex
    rcases hcase with rfl | hprev_lt
    · rw [hg0] at hgt; omega
    · by_cases ht0 : t = 0
      · subst ht0; rw [hg0] at hgt; omega
      · by_cases htk : t = S.k
        · subst htk; rw [hgk] at hgt; omega
        · have hconv := hg_conv (t - 1) (by omega)
          have ht1 : (⟨t - 1 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨t, by omega⟩ := by ext; simp; omega
          rw [ht1, hgt] at hconv
          have hnext_le : g ⟨t - 1 + 2, by omega⟩ ≤ g m :=
            hm_max ⟨t - 1 + 2, by omega⟩ (Finset.mem_univ _)
          omega
  exact le_trans hle_m hmax_le

/-- Every non-unimodular `ConeSail u₁ u₂` (`1 < finTwoDet u₁ u₂`) has `2 ≤ S.k`. -/
theorem two_le_k_of_one_lt_det (S : ConeSail u₁ u₂) (hgt : 1 < finTwoDet u₁ u₂) : 2 ≤ S.k := by
  by_contra hlt
  have hk1 : S.k = 1 := by have := S.hk; omega
  have h1 := S.unimodular ⟨0, by omega⟩
  have hsucc : (⟨0, by omega⟩ : Fin S.k).succ = ⟨S.k, by omega⟩ := by ext; simp [hk1]
  have hcast : (⟨0, by omega⟩ : Fin S.k).castSucc = ⟨0, by omega⟩ := rfl
  rw [hsucc, hcast, S.pts_last, S.pts_zero] at h1
  omega

/-- For any `ConeSail u₁ u₂` with `2 ≤ S.k`, the penultimate sail point `w = pts (k - 1)` is the
generating vector of `cone(u₁, u₂)`: `V • w = a • u₁ + u₂` with `a = finTwoDet w u₂` satisfying
`1 ≤ a < V`. -/
theorem penultimate_gen_eq (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k) :
    let w := S.pts ⟨S.k - 1, by omega⟩
    0 < finTwoDet w u₂ ∧ finTwoDet w u₂ < finTwoDet u₁ u₂ ∧
      finTwoDet u₁ u₂ • w = finTwoDet w u₂ • u₁ + u₂ := by
  intro w
  have h1 : finTwoDet u₁ w = 1 := S.det_last_pred hk2
  have hpos : 0 < finTwoDet w u₂ := by
    have hp := S.det_pts_pos (i := 0) (j := S.k - 1) (by omega) (by omega)
    rw [S.pts_zero] at hp; dsimp only [w]; omega
  have hlt : finTwoDet w u₂ < finTwoDet u₁ u₂ := by
    have hm := (S.det_pts_pos_and_strictMono (S.k - 2) 0 (by omega)).2 (by omega)
    have hi1 : (⟨0 + (S.k - 2) + 1, by omega⟩ : Fin (S.k + 1)) = ⟨S.k - 1, by omega⟩ := by
      ext; simp; omega
    have hi2 : (⟨0 + (S.k - 2) + 2, by omega⟩ : Fin (S.k + 1)) = ⟨S.k, by omega⟩ := by
      ext; simp; omega
    rw [hi1, hi2, S.pts_zero, S.pts_last] at hm
    exact hm
  have hcr := finTwoDet_smul_eq u₁ u₂ w
  rw [h1, one_smul] at hcr
  exact ⟨hpos, hlt, hcr⟩

/-- Exact formula for the first sail dual vector `m_{σ, 0}`:
if `2 ≤ S.k`, `w₁ = pts 1`, and `b = finTwoDet u₁ w₁`, then `m_{σ, 0} = (b - V) u₁^* - u₂^*`
(with `finTwoDet w₁ u₂ = 1` and `V • w₁ = u₁ + b u₂`, i.e., `a b ≡ 1 [MOD V]`). -/
theorem dualVec_zero_eq (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k) :
    let w₁ := S.pts ⟨1, by omega⟩
    intToRatVec (S.dualVec ⟨0, S.hk⟩) =
      (((finTwoDet u₁ w₁ - finTwoDet u₁ u₂ : ℤ) : ℚ)) • dualBasisFst u₁ u₂ -
        dualBasisSnd u₁ u₂ := by
  intro w₁
  have hdet : finTwoDet u₁ u₂ ≠ 0 := S.det_pos.ne'
  have hV_Q : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hdet_w1u2 : finTwoDet w₁ u₂ = 1 := by
    have h1 := S.unimodular ⟨0, S.hk⟩
    have hs : (⟨0, S.hk⟩ : Fin S.k).succ = ⟨1, by omega⟩ := by ext; simp
    have hc : (⟨0, S.hk⟩ : Fin S.k).castSucc = ⟨0, by omega⟩ := rfl
    rwa [hs, hc, S.pts_zero] at h1
  have hw1_gen : finTwoDet u₁ u₂ • w₁ = u₁ + finTwoDet u₁ w₁ • u₂ := by
    have hcr := finTwoDet_smul_eq u₁ u₂ w₁
    rwa [hdet_w1u2, one_smul] at hcr
  set m := (((finTwoDet u₁ w₁ - finTwoDet u₁ u₂ : ℤ) : ℚ)) • dualBasisFst u₁ u₂ -
    dualBasisSnd u₁ u₂
  have hm_u2 : ratDot m (intToRatVec u₂) = -1 := by
    dsimp only [m]
    have h1 := ratDot_dualBasisFst_right u₁ u₂
    have h2 := ratDot_dualBasisSnd_right hdet
    rw [ratDot_apply] at h1 h2 ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((finTwoDet u₁ w₁ - finTwoDet u₁ u₂ : ℤ) : ℚ) * h1 - h2
  have hm_u1 : ratDot m (intToRatVec u₁) = ((finTwoDet u₁ w₁ - finTwoDet u₁ u₂ : ℤ) : ℚ) := by
    dsimp only [m]
    have h1 := ratDot_dualBasisFst_left hdet
    have h2 := ratDot_dualBasisSnd_left u₁ u₂
    rw [ratDot_apply] at h1 h2 ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((finTwoDet u₁ w₁ - finTwoDet u₁ u₂ : ℤ) : ℚ) * h1 - h2
  have hm_w1 : ratDot m (intToRatVec w₁) = -1 := by
    have hw1Q : ((finTwoDet u₁ u₂ : ℤ) : ℚ) • intToRatVec w₁ =
        intToRatVec u₁ + ((finTwoDet u₁ w₁ : ℤ) : ℚ) • intToRatVec u₂ := by
      have := congrArg intToRatVec hw1_gen
      rwa [intToRatVec_zsmul, intToRatVec_add, intToRatVec_zsmul] at this
    have hmul : ((finTwoDet u₁ u₂ : ℤ) : ℚ) * ratDot m (intToRatVec w₁) =
        ratDot m (intToRatVec u₁) + ((finTwoDet u₁ w₁ : ℤ) : ℚ) * ratDot m (intToRatVec u₂) := by
      rw [ratDot_apply, ratDot_apply, ratDot_apply]
      have h0 := congrFun hw1Q 0
      have h1 := congrFun hw1Q 1
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1
      linear_combination m 0 * h0 + m 1 * h1
    rw [hm_u1, hm_u2] at hmul
    push_cast at hmul
    apply mul_left_cancel₀ hV_Q
    linarith
  have hdm := coneDual_eq_of_ratDot_neg_one (by rw [hdet_w1u2]; decide) hm_w1 hm_u2
  rw [coneDual_eq_smoothPairDual hdet_w1u2] at hdm
  rw [dualVec_def]
  have hs : (⟨0, S.hk⟩ : Fin S.k).succ = ⟨1, by omega⟩ := by ext; simp
  have hc : (⟨0, S.hk⟩ : Fin S.k).castSucc = ⟨0, by omega⟩ := rfl
  rw [hs, hc, S.pts_zero]
  exact hdm.symm

/-- Exact formula for the last sail dual vector `m_{σ, k-1}`:
when `2 ≤ S.k` and `a = finTwoDet w u₂` (`w = pts (k - 1)`),
`m_{σ, k-1} = -u₁^* + (a - V) • u₂^*`. -/
theorem dualVec_last_eq (S : ConeSail u₁ u₂) (hk2 : 2 ≤ S.k) :
    let w := S.pts ⟨S.k - 1, by omega⟩
    intToRatVec (S.dualVec ⟨S.k - 1, by omega⟩) =
      -dualBasisFst u₁ u₂ +
        (((finTwoDet w u₂ - finTwoDet u₁ u₂ : ℤ) : ℚ)) • dualBasisSnd u₁ u₂ := by
  intro w
  have hdet : finTwoDet u₁ u₂ ≠ 0 := S.det_pos.ne'
  have hV_Q : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hgen := S.penultimate_gen_eq hk2
  set m := -dualBasisFst u₁ u₂ +
    (((finTwoDet w u₂ - finTwoDet u₁ u₂ : ℤ) : ℚ)) • dualBasisSnd u₁ u₂
  have hm_u1 : ratDot m (intToRatVec u₁) = -1 := by
    dsimp only [m]
    have h1 := ratDot_dualBasisFst_left hdet
    have h2 := ratDot_dualBasisSnd_left u₁ u₂
    rw [ratDot_apply] at h1 h2 ⊢
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -h1 + ((finTwoDet w u₂ - finTwoDet u₁ u₂ : ℤ) : ℚ) * h2
  have hm_w : ratDot m (intToRatVec w) = -1 := by
    have hgenQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) • intToRatVec w =
        ((finTwoDet w u₂ : ℤ) : ℚ) • intToRatVec u₁ + intToRatVec u₂ := by
      have := congrArg intToRatVec hgen.2.2
      rwa [intToRatVec_zsmul, intToRatVec_add, intToRatVec_zsmul] at this
    have hm_u2 : ratDot m (intToRatVec u₂) = ((finTwoDet w u₂ - finTwoDet u₁ u₂ : ℤ) : ℚ) := by
      dsimp only [m]
      have h1 := ratDot_dualBasisFst_right u₁ u₂
      have h2 := ratDot_dualBasisSnd_right hdet
      rw [ratDot_apply] at h1 h2 ⊢
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -h1 + ((finTwoDet w u₂ - finTwoDet u₁ u₂ : ℤ) : ℚ) * h2
    have hmul : ((finTwoDet u₁ u₂ : ℤ) : ℚ) * ratDot m (intToRatVec w) =
        ((finTwoDet w u₂ : ℤ) : ℚ) * ratDot m (intToRatVec u₁) + ratDot m (intToRatVec u₂) := by
      rw [ratDot_apply, ratDot_apply, ratDot_apply]
      have h0 := congrFun hgenQ 0
      have h1 := congrFun hgenQ 1
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1
      linear_combination m 0 * h0 + m 1 * h1
    rw [hm_u1, hm_u2] at hmul
    push_cast at hmul
    apply mul_left_cancel₀ hV_Q
    linarith
  have h1 : finTwoDet u₁ w = 1 := S.det_last_pred hk2
  have hdm := coneDual_eq_of_ratDot_neg_one (by rw [h1]; decide) hm_u1 hm_w
  rw [coneDual_eq_smoothPairDual h1] at hdm
  rw [dualVec_def]
  have hs : (⟨S.k - 1, by omega⟩ : Fin S.k).succ = ⟨S.k, by omega⟩ := by ext; simp; omega
  have hc : (⟨S.k - 1, by omega⟩ : Fin S.k).castSucc = ⟨S.k - 1, by omega⟩ := rfl
  rw [hs, hc, S.pts_last]
  exact hdm.symm

/-- Exact algebraic formula for each dual triangle determinant along a `ConeSail u₁ u₂`:
`det(m_{σ, i} - m_σ, m_{σ, i+1} - m_σ) = (λ_i - 2) * (1 + κ(pts (i + 1))) ≥ 0`. -/
theorem dualTriangle_det_eq (S : ConeSail u₁ u₂) {i : ℕ} (hi : i + 1 < S.k) :
    finTwoDet
      (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
      (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂) =
    (((finTwoDet (S.pts ⟨i + 2, by omega⟩) (S.pts ⟨i, by omega⟩) - 2 : ℤ) : ℚ)) *
      (1 + coneKappa u₁ u₂ (S.pts ⟨i + 1, by omega⟩)) := by
  set v := S.pts ⟨i + 1, by omega⟩
  set vl := S.pts ⟨i, by omega⟩
  set vr := S.pts ⟨i + 2, by omega⟩
  set lam : ℤ := finTwoDet vr vl
  have hrel : vl + vr = lam • v := S.interior_relation (by omega)
  have hdiff0 : S.dualVec ⟨i + 1, hi⟩ 0 - S.dualVec ⟨i, by omega⟩ 0 = (lam - 2) * v 1 := by
    have h1 := congrFun hrel 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [dualVec_def, smoothPairDual_zero]
    change (vr 1 - v 1) - (v 1 - vl 1) = (lam - 2) * v 1
    linarith
  have hdiff1 : S.dualVec ⟨i + 1, hi⟩ 1 - S.dualVec ⟨i, by omega⟩ 1 = -(lam - 2) * v 0 := by
    have h0 := congrFun hrel 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    simp only [dualVec_def, smoothPairDual_one]
    change (v 0 - vr 0) - (vl 0 - v 0) = -(lam - 2) * v 0
    linarith
  have hdiff0Q : (S.dualVec ⟨i + 1, hi⟩ 0 : ℚ) - (S.dualVec ⟨i, by omega⟩ 0 : ℚ) =
      (((lam - 2 : ℤ) : ℚ)) * (v 1 : ℚ) := by
    exact_mod_cast hdiff0
  have hdiff1Q : (S.dualVec ⟨i + 1, hi⟩ 1 : ℚ) - (S.dualVec ⟨i, by omega⟩ 1 : ℚ) =
      -(((lam - 2 : ℤ) : ℚ)) * (v 0 : ℚ) := by
    exact_mod_cast hdiff1
  have hdot_mi : ratDot (intToRatVec (S.dualVec ⟨i, by omega⟩)) (intToRatVec v) = -1 :=
    S.ratDot_dualVec_succ ⟨i, by omega⟩
  have hdot_ms : ratDot (coneDual u₁ u₂) (intToRatVec v) = coneKappa u₁ u₂ v :=
    ratDot_coneDual_eq_coneKappa v
  rw [ratDot_apply] at hdot_mi hdot_ms
  simp only [intToRatVec_apply] at hdot_mi hdot_ms
  rw [finTwoDet_apply]
  simp only [Pi.sub_apply, intToRatVec_apply]
  linear_combination
    ((S.dualVec ⟨i, by omega⟩ 0 : ℚ) - coneDual u₁ u₂ 0) * hdiff1Q -
    ((S.dualVec ⟨i, by omega⟩ 1 : ℚ) - coneDual u₁ u₂ 1) * hdiff0Q -
    (((lam - 2 : ℤ) : ℚ)) * (hdot_mi - hdot_ms)

/-- Every dual triangle `(m_σ, m_{σ, i}, m_{σ, i+1})` along a `ConeSail u₁ u₂` has nonnegative
oriented determinant `0 ≤ det(m_{σ, i} - m_σ, m_{σ, i+1} - m_σ)`. -/
theorem dualTriangle_det_nonneg (S : ConeSail u₁ u₂) {i : ℕ} (hi : i + 1 < S.k) :
    0 ≤ finTwoDet
      (intToRatVec (S.dualVec ⟨i, by omega⟩) - coneDual u₁ u₂)
      (intToRatVec (S.dualVec ⟨i + 1, hi⟩) - coneDual u₁ u₂) := by
  rw [S.dualTriangle_det_eq hi]
  have hlam :
      (0 : ℚ) ≤ ((finTwoDet (S.pts ⟨i + 2, by omega⟩) (S.pts ⟨i, by omega⟩) - 2 : ℤ) : ℚ) := by
    have := S.convex i (by omega)
    exact_mod_cast (by omega : 0 ≤ finTwoDet (S.pts ⟨i + 2, by omega⟩) (S.pts ⟨i, by omega⟩) - 2)
  have hkap : (0 : ℚ) ≤ 1 + coneKappa u₁ u₂ (S.pts ⟨i + 1, by omega⟩) := by
    rw [coneKappa_def]
    have hV : (0 : ℚ) < ((finTwoDet u₁ u₂ : ℤ) : ℚ) := Int.cast_pos.mpr S.det_pos
    have hle : ((finTwoDet (S.pts ⟨i + 1, by omega⟩) u₂ +
        finTwoDet u₁ (S.pts ⟨i + 1, by omega⟩) : ℤ) : ℚ) ≤ ((finTwoDet u₁ u₂ : ℤ) : ℚ) :=
      Int.cast_le.mpr (S.pts_in_triangle ⟨i + 1, by omega⟩)
    rw [show 1 + -((finTwoDet (S.pts ⟨i + 1, by omega⟩) u₂ +
        finTwoDet u₁ (S.pts ⟨i + 1, by omega⟩) : ℤ) : ℚ) / ((finTwoDet u₁ u₂ : ℤ) : ℚ) =
      (((finTwoDet u₁ u₂ : ℤ) : ℚ) - ((finTwoDet (S.pts ⟨i + 1, by omega⟩) u₂ +
        finTwoDet u₁ (S.pts ⟨i + 1, by omega⟩) : ℤ) : ℚ)) / ((finTwoDet u₁ u₂ : ℤ) : ℚ) by
      field_simp; ring]
    exact div_nonneg (by linarith) hV.le
  exact mul_nonneg hlam hkap

/-- Exact equality `S.dualTrianglesNvol = S.signedDualTrianglesNvol` for every `ConeSail`. -/
theorem dualTrianglesNvol_eq_signed (S : ConeSail u₁ u₂) :
    S.dualTrianglesNvol = S.signedDualTrianglesNvol := by
  rw [dualTrianglesNvol_def, signedDualTrianglesNvol_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [ratTriangleNvol_def, abs_of_nonneg (S.dualTriangle_det_nonneg hi)]
  · rfl

end ConeSail

end ConeSailDef

end Papers.arxiv_2309_02339
