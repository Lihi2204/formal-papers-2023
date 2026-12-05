module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Reichle, Jeremias Arf, Bernd
   Simeon, Sven Klinkel, "Smooth multi-patch scaled boundary isogeometric analysis for
   Kirchhoff-Love shells", arXiv:2304.05857 (v1), https://arxiv.org/abs/2304.05857. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.AnalysisSuitableG1
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_05857.ScaledBoundary

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scaling-Center $C^1$ Construction and Multi-Patch Derivative-Jump Coupling

Formalization of Section 4 (Assumption 2) and Section 4.1 (Steps 1–3 and Remark 2) of
Reichle, Arf, Simeon, and Klinkel, *Smooth multi-patch scaled boundary isogeometric analysis for
Kirchhoff-Love shells* (`arXiv:2304.05857v1`), built on
`PaperLib.NumericalAnalysis.Approximation.AnalysisSuitableG1` and
`Papers.«arxiv-2304.05857».ScaledBoundary` under standard Lean axioms.

## Main declarations

* Step 1: `removedIdx`, `removedIdx_subset_clampedIdx`, `sbRemovedRefSpace`,
  `sbRemovedRefSpace_le_sbRefSpace`, `sbBoundaryDet`, `hasDerivAt_comp_sbParam_fst`,
  `hasDerivAt_comp_sbParam_snd`, `physicalGrad_of_sbParam_derivs`,
  `tendsto_physicalGrad_of_O_sq`, `tendsto_physicalGrad_quad_model`,
  `hasFDerivAt_zero_at_scalingCenter`, `abs_sbRemovedComb_le_const_mul_sq`,
  `hasFDerivAt_zero_of_multiPatch_removed_basis`, `hasFDerivAt_zero_of_removed_basis`.
* Step 2: `scBasisParam1`–`scBasisParam3`, `scBasisParam2Shifted`, `scBasisParam3Shifted`,
  `span_scBasisParam_eq_shifted`, `scBasisParam1_mem_sbRefSpace`–`scBasisParam3_mem_sbRefSpace`,
  `scBasisParam1_eq_one_on_first_span`, `scBasisParam2_eq_coord0_on_first_span`,
  `scBasisParam3_eq_coord1_on_first_span`, `scBasisParam2Shifted_eq_sub_on_first_span`,
  `scBasisParam3Shifted_eq_sub_on_first_span`, `scBasis_hermite_conditions`,
  `hermite_jet_of_scBasis_comb`, `erratum_scBasis_nonzero_at_center`.
* Step 3 & Assumption 2: `fderiv_eq_of_tangential_and_normal_eq`, `jumpMatrix`,
  `jumpMatrix_isSymm`, `jumpMatrix_quadForm`, `jumpMatrix_quadForm_nonneg`,
  `mem_ker_jumpMatrix_iff_jump_eq_zero`, `multiInterfaceJumpMatrix`,
  `mem_ker_multiInterfaceJumpMatrix_iff`, `transformedBasis`, `transformedBasis_mem_span`,
  `span_transformedBasis_le`, `transformedBasis_comp`,
  `contDiffOn_vector_of_coords_mem_multiPatchC1IGASpace`.

## Source correspondence

`Manuscript.tex` (`arXiv:2304.05857v1`):
* Section 4 intro (Assumption 2, L523–527):
  `contDiffOn_vector_of_coords_mem_multiPatchC1IGASpace`.
* Section 4.1, Step 1 (L589–633, `\label{eq:derivative_limit_1}`,
  `\label{eq:derivativ limit_2}`): `removedIdx`, `sbRemovedRefSpace`, `sbBoundaryDet`,
  `hasDerivAt_comp_sbParam_fst`, `hasDerivAt_comp_sbParam_snd`, `physicalGrad_of_sbParam_derivs`,
  `tendsto_physicalGrad_quad_model`, `tendsto_physicalGrad_of_O_sq`,
  `hasFDerivAt_zero_at_scalingCenter`, `abs_sbRemovedComb_le_const_mul_sq`,
  `hasFDerivAt_zero_of_removed_basis`, `hasFDerivAt_zero_of_multiPatch_removed_basis`.
* Section 4.1, Step 2 (L634–654, `\label{eq_sc_test_fun_param_1}`–
  `\label{eq_sc_test_fun_param_3}`): `scBasisParam1`–`scBasisParam3`,
  `scBasisParam2Shifted`, `scBasisParam3Shifted`, `span_scBasisParam_eq_shifted`,
  `scBasisParam*_eq_*_on_first_span`, `scBasis_hermite_conditions`,
  `hermite_jet_of_scBasis_comb`, `erratum_scBasis_nonzero_at_center`.
* Section 4.1, Step 3 & Remark 2 (L676–688): `fderiv_eq_of_tangential_and_normal_eq`,
  `jumpMatrix`, `mem_ker_jumpMatrix_iff_jump_eq_zero`, `multiInterfaceJumpMatrix`,
  `mem_ker_multiInterfaceJumpMatrix_iff`, `transformedBasis`, `transformedBasis_comp`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05857

/-! ### 1. Step 1: Removed Radial Basis and Scaling-Center $C^1$ Smoothness -/

/-- Active radial `ℤ`-index set `[3 - p, N - p]` remaining after removing the two innermost
layers `j = 1 - p` and `j = 2 - p` near the scaling center. -/
def removedIdx (p N : ℕ) : Finset ℤ := Finset.Icc (3 - (p : ℤ)) ((N : ℤ) - (p : ℤ))

theorem removedIdx_def (p N : ℕ) :
    removedIdx p N = Finset.Icc (3 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) := rfl

@[simp, grind =] theorem mem_removedIdx {p N : ℕ} {j : ℤ} :
    j ∈ removedIdx p N ↔ 3 - (p : ℤ) ≤ j ∧ j ≤ (N : ℤ) - (p : ℤ) := by
  simp [removedIdx_def]

/-- The removed radial index set is a subset of the clamped index set. -/
theorem removedIdx_subset_clampedIdx (p N : ℕ) : removedIdx p N ⊆ clampedIdx p N := by
  intro j hj; rw [mem_removedIdx] at hj; rw [mem_clampedIdx]; omega

/-- Parametric reference subspace spanned by tensor basis functions with radial index in
`removedIdx p Nξ`. -/
noncomputable def sbRemovedRefSpace (tζ wζ tξ : ℤ → ℝ) (p Nζ Nξ : ℕ) :
    Submodule ℝ (ℝ × ℝ → ℝ) :=
  Isoparametric.refSpace fun idx : clampedIdx p Nζ × removedIdx p Nξ ↦
    sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1

theorem sbRemovedRefSpace_def (tζ wζ tξ : ℤ → ℝ) (p Nζ Nξ : ℕ) :
    sbRemovedRefSpace tζ wζ tξ p Nζ Nξ =
      Isoparametric.refSpace fun idx : clampedIdx p Nζ × removedIdx p Nξ ↦
        sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1 := rfl

/-- The removed parametric reference space is a submodule of `sbRefSpace`. -/
theorem sbRemovedRefSpace_le_sbRefSpace (tζ wζ tξ : ℤ → ℝ) (p Nζ Nξ : ℕ) :
    sbRemovedRefSpace tζ wζ tξ p Nζ Nξ ≤ sbRefSpace tζ wζ tξ p Nζ Nξ := by
  rw [sbRemovedRefSpace_def, sbRefSpace_def, Isoparametric.refSpace_def,
    Isoparametric.refSpace_def]
  exact Submodule.span_mono fun _ ⟨⟨i, j⟩, h⟩ ↦
    ⟨(i, ⟨j.1, removedIdx_subset_clampedIdx p Nξ j.2⟩), h⟩

/-- Boundary Jacobian determinant `det2 (γ'(ζ)) (γ(ζ) - z₀)` of a planar scaled boundary
parametrization. -/
noncomputable def sbBoundaryDet (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) : ℝ :=
  Isoparametric.det2 (γ' ζ) (γ ζ - z₀)

theorem sbBoundaryDet_def (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)) :
    sbBoundaryDet z₀ γ γ' = fun ζ ↦ Isoparametric.det2 (γ' ζ) (γ ζ - z₀) := rfl

@[simp, grind =] theorem sbBoundaryDet_apply (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    sbBoundaryDet z₀ γ γ' ζ = Isoparametric.det2 (γ' ζ) (γ ζ - z₀) := rfl

/-- At scaling center `z₀ = 0`, `sbBoundaryDet` simplifies to `γ'_0 γ_1 - γ'_1 γ_0`. -/
theorem sbBoundaryDet_zero_center (γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    sbBoundaryDet 0 γ γ' ζ = γ' ζ 0 * γ ζ 1 - γ' ζ 1 * γ ζ 0 := by
  simp [sbBoundaryDet_apply, Isoparametric.det2_apply]

private lemma clm_euclideanSpace_fin2_apply (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    L w = w 0 * L (EuclideanSpace.single 0 1) + w 1 * L (EuclideanSpace.single 1 1) := by
  have hdec : w = w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hdec]
  simp [map_add, map_smul, smul_eq_mul]

/-- Chain rule for the boundary-parameter `ζ`-derivative of a physical function composed with
`sbParam z₀ γ`. -/
theorem hasDerivAt_comp_sbParam_fst {z₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {v : EuclideanSpace ℝ (Fin 2)} {ζ ξ : ℝ}
    (hγ : HasDerivAt γ v ζ) (hφ : HasFDerivAt φ L (sbParam z₀ γ (ζ, ξ))) :
    HasDerivAt (fun s ↦ φ (sbParam z₀ γ (s, ξ)))
      (ξ * (v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1))) ζ := by
  have hF : HasDerivAt (fun s ↦ sbParam z₀ γ (s, ξ)) (ξ • v) ζ := by
    simpa [sbParam_def] using ((hγ.sub_const z₀).const_smul ξ).const_add z₀
  have hcomp : HasDerivAt (fun s ↦ φ (sbParam z₀ γ (s, ξ))) (L (ξ • v)) ζ :=
    hφ.comp_hasDerivAt ζ hF
  rwa [map_smul, smul_eq_mul, clm_euclideanSpace_fin2_apply L v] at hcomp

/-- Chain rule for the radial `ξ`-derivative of a physical function composed with
`sbParam z₀ γ`. -/
theorem hasDerivAt_comp_sbParam_snd {z₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {ζ ξ : ℝ}
    (hφ : HasFDerivAt φ L (sbParam z₀ γ (ζ, ξ))) :
    HasDerivAt (fun t ↦ φ (sbParam z₀ γ (ζ, t)))
      ((γ ζ 0 - z₀ 0) * L (EuclideanSpace.single 0 1) +
        (γ ζ 1 - z₀ 1) * L (EuclideanSpace.single 1 1)) ξ := by
  have hF : HasDerivAt (fun t ↦ sbParam z₀ γ (ζ, t)) (γ ζ - z₀) ξ := by
    simpa [sbParam_def, one_smul] using ((hasDerivAt_id ξ).smul_const (γ ζ - z₀)).const_add z₀
  have hcomp : HasDerivAt (fun t ↦ φ (sbParam z₀ γ (ζ, t))) (L (γ ζ - z₀)) ξ :=
    hφ.comp_hasDerivAt ξ hF
  rwa [clm_euclideanSpace_fin2_apply L (γ ζ - z₀), PiLp.sub_apply, PiLp.sub_apply] at hcomp

/-- Explicit inverse-Jacobian formula expressing physical partial derivatives `(g₀, g₁)` in terms
of parametric derivatives `(dζ, dξ)` away from `ξ = 0` when `det2 v (γ ζ - z₀) ≠ 0`. -/
theorem physicalGrad_of_sbParam_derivs {z₀ v : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ ξ dζ dξ g₀ g₁ : ℝ}
    (hξ : ξ ≠ 0) (hd : Isoparametric.det2 v (γ ζ - z₀) ≠ 0)
    (hdζ : dζ = ξ * (v 0 * g₀ + v 1 * g₁))
    (hdξ : dξ = (γ ζ 0 - z₀ 0) * g₀ + (γ ζ 1 - z₀ 1) * g₁) :
    g₀ = ((γ ζ 1 - z₀ 1) * dζ - ξ * v 1 * dξ) /
        (ξ * Isoparametric.det2 v (γ ζ - z₀)) ∧
      g₁ = (-(γ ζ 0 - z₀ 0) * dζ + ξ * v 0 * dξ) /
        (ξ * Isoparametric.det2 v (γ ζ - z₀)) := by
  have hden : ξ * Isoparametric.det2 v (γ ζ - z₀) ≠ 0 := mul_ne_zero hξ hd
  rw [Isoparametric.det2_apply] at hden ⊢
  simp only [PiLp.sub_apply] at hden ⊢
  constructor <;> · rw [eq_div_iff hden, hdζ, hdξ]; ring

/-- If parametric derivatives satisfy `|dζ ξ| ≤ C₁ ξ²` and `|dξ ξ| ≤ C₂ ξ` on `(0, δ)` and
`det2 v (γ ζ - z₀) ≠ 0`, then both physical partial derivatives tend to `0` as `ξ → 0⁺`. -/
theorem tendsto_physicalGrad_of_O_sq {z₀ v : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ δ C₁ C₂ : ℝ}
    (hδ : 0 < δ) (hd : Isoparametric.det2 v (γ ζ - z₀) ≠ 0)
    {dζ dξ g₀ g₁ : ℝ → ℝ}
    (hchain : ∀ ξ ∈ Set.Ioo (0 : ℝ) δ,
      dζ ξ = ξ * (v 0 * g₀ ξ + v 1 * g₁ ξ) ∧
        dξ ξ = (γ ζ 0 - z₀ 0) * g₀ ξ + (γ ζ 1 - z₀ 1) * g₁ ξ)
    (hdζ : ∀ ξ ∈ Set.Ioo (0 : ℝ) δ, |dζ ξ| ≤ C₁ * ξ ^ 2)
    (hdξ : ∀ ξ ∈ Set.Ioo (0 : ℝ) δ, |dξ ξ| ≤ C₂ * ξ) :
    Filter.Tendsto g₀ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto g₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set d : ℝ := Isoparametric.det2 v (γ ζ - z₀)
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have hbound (a b : ℝ) (f : ℝ → ℝ)
      (hf : ∀ ξ ∈ Set.Ioo (0 : ℝ) δ, f ξ = (a * dζ ξ + b * ξ * dξ ξ) / (ξ * d)) :
      Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    let M : ℝ := (|a| * max C₁ 0 + |b| * max C₂ 0) / |d|
    have hid : Filter.Tendsto (fun ξ : ℝ ↦ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto (fun ξ : ℝ ↦ M * ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hid.const_mul M
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT hδ] with ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    have hC1 : |dζ ξ| ≤ max C₁ 0 * ξ ^ 2 :=
      (hdζ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ξ))
    have hC2 : |dξ ξ| ≤ max C₂ 0 * ξ :=
      (hdξ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hξ0.le)
    rw [Real.norm_eq_abs, hf ξ hξ, abs_div, abs_mul, abs_of_pos hξ0]
    have hnum : |a * dζ ξ + b * ξ * dξ ξ| ≤ (|a| * max C₁ 0 + |b| * max C₂ 0) * ξ ^ 2 := by
      calc
        |a * dζ ξ + b * ξ * dξ ξ| ≤ |a| * |dζ ξ| + |b| * ξ * |dξ ξ| := by
          simpa [abs_mul, abs_of_pos hξ0] using abs_add_le (a * dζ ξ) (b * ξ * dξ ξ)
        _ ≤ |a| * (max C₁ 0 * ξ ^ 2) + |b| * ξ * (max C₂ 0 * ξ) := by gcongr
        _ = (|a| * max C₁ 0 + |b| * max C₂ 0) * ξ ^ 2 := by ring
    exact (div_le_div_of_nonneg_right hnum (mul_pos hξ0 hd_pos).le).trans_eq
      (by dsimp only [M]; field_simp [hξ0.ne', hd_pos.ne'])
  exact ⟨hbound (γ ζ 1 - z₀ 1) (-v 1) g₀ fun ξ hξ ↦ by
      rw [(physicalGrad_of_sbParam_derivs hξ.1.ne' hd (hchain ξ hξ).1 (hchain ξ hξ).2).1]; ring,
    hbound (-(γ ζ 0 - z₀ 0)) (v 0) g₁ fun ξ hξ ↦ by
      rw [(physicalGrad_of_sbParam_derivs hξ.1.ne' hd (hchain ξ hξ).1 (hchain ξ hξ).2).2]; ring⟩

/-- Gradient convergence to `0` at the scaling center for the quadratic radial model
`φ(F(ζ, ξ)) = N(ζ) ξ²`. -/
theorem tendsto_physicalGrad_quad_model {z₀ v : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {N : ℝ → ℝ} {N' ζ δ : ℝ}
    (hδ : 0 < δ) (hγ : HasDerivAt γ v ζ) (hd : Isoparametric.det2 v (γ ζ - z₀) ≠ 0)
    (hN : HasDerivAt N N' ζ)
    (hφ : ∀ ξ ∈ Set.Ioo (0 : ℝ) δ, HasFDerivAt φ (L ξ) (sbParam z₀ γ (ζ, ξ)))
    (hmodel : ∀ᶠ s in nhds ζ, ∀ t ∈ Set.Ioo (0 : ℝ) δ, φ (sbParam z₀ γ (s, t)) = N s * t ^ 2) :
    Filter.Tendsto (fun ξ ↦ L ξ (EuclideanSpace.single 0 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ξ ↦ L ξ (EuclideanSpace.single 1 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_physicalGrad_of_O_sq hδ hd (dζ := fun ξ ↦ N' * ξ ^ 2)
    (dξ := fun ξ ↦ 2 * N ζ * ξ) (C₁ := |N'|) (C₂ := 2 * |N ζ|) ?_ ?_ ?_
  · intro ξ hξ
    refine ⟨?_, ?_⟩
    · have h2 : HasDerivAt (fun s ↦ φ (sbParam z₀ γ (s, ξ))) (N' * ξ ^ 2) ζ :=
        (hN.mul_const (ξ ^ 2)).congr_of_eventuallyEq
          (by filter_upwards [hmodel] with s hs using hs ξ hξ)
      exact h2.unique (hasDerivAt_comp_sbParam_fst hγ (hφ ξ hξ))
    · have hpow : HasDerivAt (fun t : ℝ ↦ N ζ * t ^ 2) (2 * N ζ * ξ) ξ := by
        convert (hasDerivAt_pow 2 ξ).const_mul (N ζ) using 1; ring
      have hζ := hmodel.self_of_nhds
      exact (hpow.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht using hζ t ht)).unique
        (hasDerivAt_comp_sbParam_snd (hφ ξ hξ))
  · intro ξ hξ; simp [abs_mul, abs_pow, abs_of_pos hξ.1]
  · intro ξ hξ; simp [abs_mul, abs_of_pos hξ.1]

/-- Quadratic vanishing `|φ θ| ≤ C ‖θ - z₀‖²` near `z₀` together with `φ z₀ = 0` implies true 2D
Fréchet differentiability `HasFDerivAt φ 0 z₀`. -/
theorem hasFDerivAt_zero_at_scalingCenter {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2)} {C : ℝ}
    (h0 : φ z₀ = 0) (hbound : ∀ᶠ θ in nhds z₀, |φ θ| ≤ C * ‖θ - z₀‖ ^ 2) :
    HasFDerivAt φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z₀ := by
  rw [hasFDerivAt_iff_tendsto]
  let M : ℝ := max C 0
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ M * ‖θ - z₀‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have hlim : Filter.Tendsto (fun θ : EuclideanSpace ℝ (Fin 2) ↦ M * ‖θ - z₀‖)
      (nhds z₀) (nhds 0) := by
    simpa using hcont.tendsto z₀
  refine squeeze_zero' (Filter.Eventually.of_forall fun θ ↦
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ hlim
  filter_upwards [hbound] with θ hθ
  simp only [h0, sub_zero, zero_apply, Real.norm_eq_abs]
  by_cases hne : ‖θ - z₀‖ = 0
  · simp [hne]
  · have hθ' : |φ θ| ≤ M * ‖θ - z₀‖ ^ 2 :=
      hθ.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hθ' (inv_nonneg.mpr (norm_nonneg _))).trans_eq
      (by field_simp [hne])

/-- Uniform quadratic bound `O(ξ²)` on `[0, 1) × [0, tξ 1)` for any linear combination of the
removed tensor basis functions (`j ∈ removedIdx p Nξ`). -/
theorem abs_sbRemovedComb_le_const_mul_sq {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ k ∈ clampedIdx p Nζ, 0 ≤ wζ k)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (c : ℤ → ℤ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ Set.Ico (0 : ℝ) 1, ∀ ξ ∈ Set.Ico (0 : ℝ) (tξ 1),
      |∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
        c i j * sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ)| ≤ C * ξ ^ 2 := by
  classical
  have hex : ∀ j : ℤ, ∃ K : ℝ, 0 ≤ K ∧
      (3 - (p : ℤ) ≤ j → ∀ ξ ∈ Set.Ico (0 : ℝ) (tξ 1), BSpline.zBasis tξ p j ξ ≤ K * ξ ^ 2) :=
    fun j ↦ if hj : 3 - (p : ℤ) ≤ j then
      let ⟨K, hK, hb⟩ := zBasis_O_sq_of_ge_three htξ hj; ⟨K, hK, fun _ ↦ hb⟩
    else ⟨0, le_rfl, fun h ↦ (hj h).elim⟩
  choose K hK_nonneg hK_bound using hex
  let C : ℝ := ∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ, |c i j| * K j
  refine ⟨C, Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) (hK_nonneg j), fun ζ hζ ξ hξ ↦ ?_⟩
  have hterm : ∀ j ∈ removedIdx p Nξ, ∀ i ∈ clampedIdx p Nζ,
      |c i j * sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ)| ≤ (|c i j| * K j) * ξ ^ 2 := by
    intro j hj i _
    rw [abs_mul, abs_of_nonneg (sbTensorBasis_nonneg htζ hwζ htξ.monotone i j hζ),
      sbTensorBasis_apply, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hN := NURBS.clampedBasis_le_one htζ (by simpa [clampedIdx_def] using hwζ) i hζ
    exact ((mul_le_mul_of_nonneg_right hN (BSpline.zBasis_nonneg htξ.monotone p j ξ)).trans_eq
      (one_mul _)).trans (hK_bound j (mem_removedIdx.mp hj).1 ξ hξ)
  calc
    |∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
        c i j * sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ)|
        ≤ ∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
            |c i j * sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ, (|c i j| * K j) * ξ ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ hterm j hj i hi
    _ = C * ξ ^ 2 := by dsimp only [C]; simp only [Finset.sum_mul]

/-- Multi-patch Fréchet differentiability at a shared scaling center: if a finite family of SB
patches covers a neighborhood of `z₀` and on each patch `φ` is a linear combination of removed
basis functions (`j ∈ removedIdx p Nξ`), then `φ z₀ = 0` and `HasFDerivAt φ 0 z₀`. -/
theorem hasFDerivAt_zero_of_multiPatch_removed_basis {ι : Type*} [Finite ι]
    {tζ wζ : ι → ℤ → ℝ} {tξ : ℤ → ℝ} {p Nξ : ℕ} {Nζ : ι → ℕ}
    (htζ : ∀ m, BSpline.IsClampedKnotVector (tζ m) p (Nζ m) 0 1)
    (hwζ : ∀ m, ∀ k ∈ clampedIdx p (Nζ m), 0 ≤ wζ m k)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {γ : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    {r_min : ι → ℝ} (hr : ∀ m, 0 < r_min m)
    (hγ : ∀ m, ∀ ζ ∈ Set.Ico (0 : ℝ) 1, r_min m ≤ ‖γ m ζ - z₀‖)
    {c : ι → ℤ → ℤ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrep : ∀ᶠ θ in nhds z₀, ∃ m : ι, ∃ ζ ∈ Set.Ico (0 : ℝ) 1, ∃ ξ ∈ Set.Ico (0 : ℝ) (tξ 1),
      θ = sbParam z₀ (γ m) (ζ, ξ) ∧
        φ θ = ∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p (Nζ m),
          c m i j * sbTensorBasis (tζ m) (wζ m) tξ p (Nζ m) i j (ζ, ξ)) :
    φ z₀ = 0 ∧ HasFDerivAt φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z₀ := by
  classical
  have := Fintype.ofFinite ι
  choose C hC hcomb using fun m ↦ abs_sbRemovedComb_le_const_mul_sq (htζ m) (hwζ m) htξ (c m)
  let Ctot : ℝ := ∑ m : ι, C m / (r_min m) ^ 2
  have hquad : ∀ᶠ θ in nhds z₀, |φ θ| ≤ Ctot * ‖θ - z₀‖ ^ 2 := by
    filter_upwards [hrep] with θ hθ
    rcases hθ with ⟨m, ζ, hζ, ξ, hξ, rfl, hφ⟩
    rw [hφ]
    have hxi_le : ξ ≤ ‖sbParam z₀ (γ m) (ζ, ξ) - z₀‖ / r_min m := by
      rw [sbParam_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hξ.1,
        le_div_iff₀ (hr m)]
      exact mul_le_mul_of_nonneg_left (hγ m ζ hζ) hξ.1
    have hsingle : C m / (r_min m) ^ 2 ≤ Ctot :=
      Finset.single_le_sum (f := fun k : ι ↦ C k / (r_min k) ^ 2)
        (fun k _ ↦ div_nonneg (hC k) (sq_nonneg _)) (Finset.mem_univ m)
    calc
      |∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p (Nζ m),
          c m i j * sbTensorBasis (tζ m) (wζ m) tξ p (Nζ m) i j (ζ, ξ)|
          ≤ C m * ξ ^ 2 := hcomb m ζ hζ ξ hξ
      _ ≤ C m * (‖sbParam z₀ (γ m) (ζ, ξ) - z₀‖ / r_min m) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ.1 hxi_le 2) (hC m)
      _ = (C m / (r_min m) ^ 2) * ‖sbParam z₀ (γ m) (ζ, ξ) - z₀‖ ^ 2 := by ring
      _ ≤ Ctot * ‖sbParam z₀ (γ m) (ζ, ξ) - z₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsingle (sq_nonneg _)
  have h0 : φ z₀ = 0 := abs_nonpos_iff.mp (by simpa using hquad.self_of_nhds)
  exact ⟨h0, hasFDerivAt_zero_at_scalingCenter h0 hquad⟩

/-- Single-patch Fréchet differentiability at the scaling center for any linear combination of
removed basis functions (`j ∈ removedIdx p Nξ`). -/
theorem hasFDerivAt_zero_of_removed_basis {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ}
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ k ∈ clampedIdx p Nζ, 0 ≤ wζ k)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {r_min : ℝ} (hr : 0 < r_min) (hγ : ∀ ζ ∈ Set.Ico (0 : ℝ) 1, r_min ≤ ‖γ ζ - z₀‖)
    {c : ℤ → ℤ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrep : ∀ᶠ θ in nhds z₀, ∃ ζ ∈ Set.Ico (0 : ℝ) 1, ∃ ξ ∈ Set.Ico (0 : ℝ) (tξ 1),
      θ = sbParam z₀ γ (ζ, ξ) ∧
        φ θ = ∑ j ∈ removedIdx p Nξ, ∑ i ∈ clampedIdx p Nζ,
          c i j * sbTensorBasis tζ wζ tξ p Nζ i j (ζ, ξ)) :
    φ z₀ = 0 ∧ HasFDerivAt φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z₀ :=
  hasFDerivAt_zero_of_multiPatch_removed_basis (ι := Unit) (fun _ ↦ htζ) (fun _ ↦ hwζ) htξ
    (fun _ ↦ hr) (fun _ ↦ hγ) (c := fun _ ↦ c) (hrep.mono fun _ h ↦ ⟨(), h⟩)

/-! ### 2. Step 2: Scaling-Center Basis Functions, Hermite 1-Jet Determination, and Erratum 3 -/

section ScalingCenterBasis

variable (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ)

/-- First parametric scaling-center basis function `∑_{j=1-p}^{1} ∑_i N_{i,p}(ζ) B_{j,p}(ξ)`,
reproducing `1` on the first radial knot span. -/
noncomputable def scBasisParam1 (q : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ, sbTensorBasis tζ wζ tξ p Nζ i j q

theorem scBasisParam1_def : scBasisParam1 tζ wζ tξ p Nζ = fun q ↦
    ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
      sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

@[simp, grind =] theorem scBasisParam1_apply (q : ℝ × ℝ) : scBasisParam1 tζ wζ tξ p Nζ q =
    ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
      sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

/-- Second parametric scaling-center basis function weighted by first coordinates `C_{i,j,0}`. -/
noncomputable def scBasisParam2 (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
    C i j 0 * sbTensorBasis tζ wζ tξ p Nζ i j q

theorem scBasisParam2_def (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam2 tζ wζ tξ p Nζ C = fun q ↦ ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, C i j 0 * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

@[simp, grind =] theorem scBasisParam2_apply (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    scBasisParam2 tζ wζ tξ p Nζ C q = ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, C i j 0 * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

/-- Third parametric scaling-center basis function weighted by second coordinates `C_{i,j,1}`. -/
noncomputable def scBasisParam3 (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
    C i j 1 * sbTensorBasis tζ wζ tξ p Nζ i j q

theorem scBasisParam3_def (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam3 tζ wζ tξ p Nζ C = fun q ↦ ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, C i j 1 * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

@[simp, grind =] theorem scBasisParam3_apply (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    scBasisParam3 tζ wζ tξ p Nζ C q = ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, C i j 1 * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

end ScalingCenterBasis

/-- Shifted (Hermite-normalized) second scaling-center basis function weighted by
`C_{i,j,0} - z_{0,0}`, vanishing at `z₀` for arbitrary `z₀`. -/
noncomputable def scBasisParam2Shifted (z₀ : EuclideanSpace ℝ (Fin 2))
    (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
    (C i j 0 - z₀ 0) * sbTensorBasis tζ wζ tξ p Nζ i j q

theorem scBasisParam2Shifted_def (z₀ : EuclideanSpace ℝ (Fin 2))
    (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam2Shifted z₀ tζ wζ tξ p Nζ C = fun q ↦ ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, (C i j 0 - z₀ 0) * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

@[simp, grind =] theorem scBasisParam2Shifted_apply (z₀ : EuclideanSpace ℝ (Fin 2))
    (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    scBasisParam2Shifted z₀ tζ wζ tξ p Nζ C q = ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, (C i j 0 - z₀ 0) * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

/-- Shifted (Hermite-normalized) third scaling-center basis function weighted by
`C_{i,j,1} - z_{0,1}`, vanishing at `z₀` for arbitrary `z₀`. -/
noncomputable def scBasisParam3Shifted (z₀ : EuclideanSpace ℝ (Fin 2))
    (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
    (C i j 1 - z₀ 1) * sbTensorBasis tζ wζ tξ p Nζ i j q

theorem scBasisParam3Shifted_def (z₀ : EuclideanSpace ℝ (Fin 2))
    (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam3Shifted z₀ tζ wζ tξ p Nζ C = fun q ↦ ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, (C i j 1 - z₀ 1) * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

@[simp, grind =] theorem scBasisParam3Shifted_apply (z₀ : EuclideanSpace ℝ (Fin 2))
    (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    scBasisParam3Shifted z₀ tζ wζ tξ p Nζ C q = ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1,
      ∑ i ∈ clampedIdx p Nζ, (C i j 1 - z₀ 1) * sbTensorBasis tζ wζ tξ p Nζ i j q := rfl

section ScalingCenterSpan

variable (tζ wζ tξ : ℤ → ℝ) (p Nζ : ℕ)

/-- Exact algebraic relation between `scBasisParam2Shifted` and `scBasisParam2`. -/
theorem scBasisParam2Shifted_eq_sub (z₀ : EuclideanSpace ℝ (Fin 2))
    (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    scBasisParam2Shifted z₀ tζ wζ tξ p Nζ C q =
      scBasisParam2 tζ wζ tξ p Nζ C q - z₀ 0 * scBasisParam1 tζ wζ tξ p Nζ q := by
  simp only [scBasisParam2Shifted_apply, scBasisParam2_apply, scBasisParam1_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]

/-- Exact algebraic relation between `scBasisParam3Shifted` and `scBasisParam3`. -/
theorem scBasisParam3Shifted_eq_sub (z₀ : EuclideanSpace ℝ (Fin 2))
    (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    scBasisParam3Shifted z₀ tζ wζ tξ p Nζ C q =
      scBasisParam3 tζ wζ tξ p Nζ C q - z₀ 1 * scBasisParam1 tζ wζ tξ p Nζ q := by
  simp only [scBasisParam3Shifted_apply, scBasisParam3_apply, scBasisParam1_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]

/-- The unshifted and Hermite-shifted scaling-center triples span the exact same subspace. -/
theorem span_scBasisParam_eq_shifted (z₀ : EuclideanSpace ℝ (Fin 2))
    (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    Submodule.span ℝ {scBasisParam1 tζ wζ tξ p Nζ, scBasisParam2 tζ wζ tξ p Nζ C,
        scBasisParam3 tζ wζ tξ p Nζ C} =
      Submodule.span ℝ {scBasisParam1 tζ wζ tξ p Nζ, scBasisParam2Shifted z₀ tζ wζ tξ p Nζ C,
        scBasisParam3Shifted z₀ tζ wζ tξ p Nζ C} := by
  set φ₁ := scBasisParam1 tζ wζ tξ p Nζ; set φ₂ := scBasisParam2 tζ wζ tξ p Nζ C
  set φ₃ := scBasisParam3 tζ wζ tξ p Nζ C
  set ψ₂ := scBasisParam2Shifted z₀ tζ wζ tξ p Nζ C
  set ψ₃ := scBasisParam3Shifted z₀ tζ wζ tξ p Nζ C
  have h2 : ψ₂ = φ₂ - z₀ 0 • φ₁ := funext fun q ↦ scBasisParam2Shifted_eq_sub _ _ _ _ _ z₀ C q
  have h3 : ψ₃ = φ₃ - z₀ 1 • φ₁ := funext fun q ↦ scBasisParam3Shifted_eq_sub _ _ _ _ _ z₀ C q
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) <;>
    rintro f (rfl | rfl | rfl)
  · exact Submodule.subset_span (by simp)
  · exact (show φ₂ = ψ₂ + z₀ 0 • φ₁ by rw [h2, sub_add_cancel]) ▸
      Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact (show φ₃ = ψ₃ + z₀ 1 • φ₁ by rw [h3, sub_add_cancel]) ▸
      Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact Submodule.subset_span (by simp)
  · exact h2 ▸ Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact h3 ▸ Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma innerLayerComb_mem_sbRefSpace {Nξ : ℕ} (hpN : p + 1 ≤ Nξ) (a : ℤ → ℤ → ℝ) :
    (fun q ↦ ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
      a i j * sbTensorBasis tζ wζ tξ p Nζ i j q) ∈ sbRefSpace tζ wζ tξ p Nζ Nξ := by
  have heq : (fun q ↦ ∑ j ∈ Finset.Icc (1 - (p : ℤ)) 1, ∑ i ∈ clampedIdx p Nζ,
        a i j * sbTensorBasis tζ wζ tξ p Nζ i j q) =
      ∑ j ∈ (Finset.Icc (1 - (p : ℤ)) 1).attach, ∑ i ∈ (clampedIdx p Nζ).attach,
        a i.1 j.1 • sbTensorBasis tζ wζ tξ p Nζ i.1 j.1 := by
    ext q; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_attach (Finset.Icc (1 - (p : ℤ)) 1)]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_attach (clampedIdx p Nζ) _).symm
  rw [heq, sbRefSpace_def]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hj : j.1 ∈ clampedIdx p Nξ := by have := Finset.mem_Icc.mp j.2; rw [mem_clampedIdx]; omega
  exact Isoparametric.mem_refSpace
    (fun idx : clampedIdx p Nζ × clampedIdx p Nξ ↦
      sbTensorBasis tζ wζ tξ p Nζ idx.1.1 idx.2.1) (i, ⟨j.1, hj⟩)

/-- `scBasisParam1` lies in `sbRefSpace`. -/
theorem scBasisParam1_mem_sbRefSpace {Nξ : ℕ} (hpN : p + 1 ≤ Nξ) :
    scBasisParam1 tζ wζ tξ p Nζ ∈ sbRefSpace tζ wζ tξ p Nζ Nξ := by
  simpa [scBasisParam1_def] using innerLayerComb_mem_sbRefSpace tζ wζ tξ p Nζ hpN (fun _ _ ↦ 1)

/-- `scBasisParam2` lies in `sbRefSpace`. -/
theorem scBasisParam2_mem_sbRefSpace {Nξ : ℕ} (hpN : p + 1 ≤ Nξ)
    (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam2 tζ wζ tξ p Nζ C ∈ sbRefSpace tζ wζ tξ p Nζ Nξ :=
  innerLayerComb_mem_sbRefSpace tζ wζ tξ p Nζ hpN (fun i j ↦ C i j 0)

/-- `scBasisParam3` lies in `sbRefSpace`. -/
theorem scBasisParam3_mem_sbRefSpace {Nξ : ℕ} (hpN : p + 1 ≤ Nξ)
    (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam3 tζ wζ tξ p Nζ C ∈ sbRefSpace tζ wζ tξ p Nζ Nξ :=
  innerLayerComb_mem_sbRefSpace tζ wζ tξ p Nζ hpN (fun i j ↦ C i j 1)

/-- `scBasisParam2Shifted` lies in `sbRefSpace`. -/
theorem scBasisParam2Shifted_mem_sbRefSpace {Nξ : ℕ} (hpN : p + 1 ≤ Nξ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam2Shifted z₀ tζ wζ tξ p Nζ C ∈ sbRefSpace tζ wζ tξ p Nζ Nξ :=
  innerLayerComb_mem_sbRefSpace tζ wζ tξ p Nζ hpN (fun i j ↦ C i j 0 - z₀ 0)

/-- `scBasisParam3Shifted` lies in `sbRefSpace`. -/
theorem scBasisParam3Shifted_mem_sbRefSpace {Nξ : ℕ} (hpN : p + 1 ≤ Nξ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (C : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) :
    scBasisParam3Shifted z₀ tζ wζ tξ p Nζ C ∈ sbRefSpace tζ wζ tξ p Nζ Nξ :=
  innerLayerComb_mem_sbRefSpace tζ wζ tξ p Nζ hpN (fun i j ↦ C i j 1 - z₀ 1)

end ScalingCenterSpan

section FirstSpanReproduction

variable {tζ wζ tξ : ℤ → ℝ} {p Nζ Nξ : ℕ}

/-- Exact constant reproduction: `scBasisParam1 = 1` on `[0, 1) × [0, tξ 1)`. -/
theorem scBasisParam1_eq_one_on_first_span (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1)
    (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i) (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) (tξ 1)) :
    scBasisParam1 tζ wζ tξ p Nζ (ζ, ξ) = 1 := by
  have ht1_le : tξ 1 ≤ 1 :=
    htξ.eval_N_sub_p ▸ htξ.monotone (by have := htξ.add_one_le; omega)
  have hsum := sum_sbTensorBasis_eq_one htζ hwζ htξ (q := (ζ, ξ)) hζ
    ⟨hξ.1, lt_of_lt_of_le hξ.2 ht1_le⟩
  rw [scBasisParam1_apply, ← hsum, clampedIdx_def]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by have := htξ.add_one_le; omega))
    fun j hj hj_not ↦ ?_
  rw [mem_clampedIdx] at hj; rw [Finset.mem_Icc] at hj_not
  have hzero : BSpline.zBasis tξ p j ξ = 0 := BSpline.zBasis_eq_zero_of_lt_left htξ.monotone p j
    (lt_of_lt_of_le hξ.2 (htξ.monotone (by omega)))
  simp [sbTensorBasis_apply, hzero]

/-- Exact reproduction of `(sbParam z₀ γ (ζ, ξ)) 0` by `scBasisParam2` on `[0, 1) × [0, tξ 1)`. -/
theorem scBasisParam2_eq_coord0_on_first_span (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (Cbdy : ℤ → EuclideanSpace ℝ (Fin 2))
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1) (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) (tξ 1))
    (hγ : γ ζ = ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • Cbdy i) :
    scBasisParam2 tζ wζ tξ p Nζ (sbControlPoint z₀ Cbdy tξ p) (ζ, ξ) =
      (sbParam z₀ γ (ζ, ξ)) 0 := by
  rw [sbParam_eq_sum_inner_layers_on_first_span z₀ γ Cbdy htζ hwζ htξ hp hζ hξ hγ,
    scBasisParam2_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact reproduction of `(sbParam z₀ γ (ζ, ξ)) 1` by `scBasisParam3` on `[0, 1) × [0, tξ 1)`. -/
theorem scBasisParam3_eq_coord1_on_first_span (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (Cbdy : ℤ → EuclideanSpace ℝ (Fin 2))
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1) (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) (tξ 1))
    (hγ : γ ζ = ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • Cbdy i) :
    scBasisParam3 tζ wζ tξ p Nζ (sbControlPoint z₀ Cbdy tξ p) (ζ, ξ) =
      (sbParam z₀ γ (ζ, ξ)) 1 := by
  rw [sbParam_eq_sum_inner_layers_on_first_span z₀ γ Cbdy htζ hwζ htξ hp hζ hξ hγ,
    scBasisParam3_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact reproduction of `(sbParam z₀ γ (ζ, ξ)) 0 - z₀ 0` by `scBasisParam2Shifted`. -/
theorem scBasisParam2Shifted_eq_sub_on_first_span (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (Cbdy : ℤ → EuclideanSpace ℝ (Fin 2))
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1) (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) (tξ 1))
    (hγ : γ ζ = ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • Cbdy i) :
    scBasisParam2Shifted z₀ tζ wζ tξ p Nζ (sbControlPoint z₀ Cbdy tξ p) (ζ, ξ) =
      (sbParam z₀ γ (ζ, ξ)) 0 - z₀ 0 := by
  rw [scBasisParam2Shifted_eq_sub,
    scBasisParam2_eq_coord0_on_first_span z₀ γ Cbdy htζ hwζ htξ hp hζ hξ hγ,
    scBasisParam1_eq_one_on_first_span htζ hwζ htξ hζ hξ, mul_one]

/-- Exact reproduction of `(sbParam z₀ γ (ζ, ξ)) 1 - z₀ 1` by `scBasisParam3Shifted`. -/
theorem scBasisParam3Shifted_eq_sub_on_first_span (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (Cbdy : ℤ → EuclideanSpace ℝ (Fin 2))
    (htζ : BSpline.IsClampedKnotVector tζ p Nζ 0 1) (hwζ : ∀ i ∈ clampedIdx p Nζ, 0 < wζ i)
    (htξ : BSpline.IsClampedKnotVector tξ p Nξ 0 1) (hp : 1 ≤ p)
    {ζ ξ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) (hξ : ξ ∈ Set.Ico (0 : ℝ) (tξ 1))
    (hγ : γ ζ = ∑ i ∈ clampedIdx p Nζ, NURBS.clampedBasis tζ wζ p Nζ i ζ • Cbdy i) :
    scBasisParam3Shifted z₀ tζ wζ tξ p Nζ (sbControlPoint z₀ Cbdy tξ p) (ζ, ξ) =
      (sbParam z₀ γ (ζ, ξ)) 1 - z₀ 1 := by
  rw [scBasisParam3Shifted_eq_sub,
    scBasisParam3_eq_coord1_on_first_span z₀ γ Cbdy htζ hwζ htξ hp hζ hξ hγ,
    scBasisParam1_eq_one_on_first_span htζ hwζ htξ hζ hξ, mul_one]

end FirstSpanReproduction

/-- Hermite 1-jet conditions at the scaling center: functions locally agreeing with `1`,
`θ ↦ θ 0 - z₀ 0`, and `θ ↦ θ 1 - z₀ 1` near `z₀` satisfy all nine Kronecker-delta value and
partial-derivative conditions at `z₀`. -/
theorem scBasis_hermite_conditions {z₀ : EuclideanSpace ℝ (Fin 2)}
    {φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ∀ᶠ θ in nhds z₀, φ₁ θ = 1)
    (h₂ : ∀ᶠ θ in nhds z₀, φ₂ θ = θ 0 - z₀ 0)
    (h₃ : ∀ᶠ θ in nhds z₀, φ₃ θ = θ 1 - z₀ 1) :
    (φ₁ z₀ = 1 ∧ HasFDerivAt φ₁ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z₀) ∧
      (φ₂ z₀ = 0 ∧ HasFDerivAt φ₂ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z₀) ∧
      (φ₃ z₀ = 0 ∧ HasFDerivAt φ₃ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z₀) :=
  ⟨⟨h₁.self_of_nhds, (hasFDerivAt_const (1 : ℝ) z₀).congr_of_eventuallyEq h₁⟩,
    ⟨by simpa using h₂.self_of_nhds,
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const
        (z₀ 0)).congr_of_eventuallyEq h₂⟩,
    ⟨by simpa using h₃.self_of_nhds,
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const
        (z₀ 1)).congr_of_eventuallyEq h₃⟩⟩

/-- Exact 1-jet determination at `z₀`: adding a remainder `φ_rem` with `φ_rem z₀ = 0` and
`HasFDerivAt φ_rem 0 z₀` to `a₁ • φ₁ + a₂ • φ₂ + a₃ • φ₃` yields value `a₁` and physical partial
derivatives `(a₂, a₃)` at `z₀`. -/
theorem hermite_jet_of_scBasis_comb {z₀ : EuclideanSpace ℝ (Fin 2)}
    {φ₁ φ₂ φ₃ φ_rem : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : ∀ᶠ θ in nhds z₀, φ₁ θ = 1)
    (h₂ : ∀ᶠ θ in nhds z₀, φ₂ θ = θ 0 - z₀ 0)
    (h₃ : ∀ᶠ θ in nhds z₀, φ₃ θ = θ 1 - z₀ 1)
    (hrem0 : φ_rem z₀ = 0)
    (hrem_d : HasFDerivAt φ_rem (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z₀)
    (a₁ a₂ a₃ : ℝ) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun θ ↦ a₁ * φ₁ θ + a₂ * φ₂ θ + a₃ * φ₃ θ + φ_rem θ
    φ z₀ = a₁ ∧
      HasFDerivAt φ (a₂ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        a₃ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z₀ ∧
      fderiv ℝ φ z₀ (EuclideanSpace.single 0 1) = a₂ ∧
      fderiv ℝ φ z₀ (EuclideanSpace.single 1 1) = a₃ := by
  obtain ⟨⟨hv₁, hd₁⟩, ⟨hv₂, hd₂⟩, ⟨hv₃, hd₃⟩⟩ := scBasis_hermite_conditions h₁ h₂ h₃
  intro φ
  have hsum : HasFDerivAt φ
      (a₁ • (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        a₂ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        a₃ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + 0) z₀ :=
    (((hd₁.const_mul a₁).add (hd₂.const_mul a₂)).add (hd₃.const_mul a₃)).add hrem_d
  have hfd : HasFDerivAt φ (a₂ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      a₃ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z₀ := by
    rwa [smul_zero, zero_add, add_zero] at hsum
  exact ⟨by simp [φ, hv₁, hv₂, hv₃, hrem0], hfd, by rw [hfd.fderiv]; simp,
    by rw [hfd.fderiv]; simp⟩

/-- Non-degenerate counterexample showing that for a scaling center `z₀ = (1, 1) ≠ 0`, the
unshifted scaling-center basis functions `scBasisParam2` and `scBasisParam3` evaluate to `1 ≠ 0`
at `ξ = 0`, whereas `scBasisParam2Shifted` and `scBasisParam3Shifted` vanish at `ξ = 0`. -/
theorem erratum_scBasis_nonzero_at_center :
    ∃ (z₀ : EuclideanSpace ℝ (Fin 2)) (tζ wζ tξ : ℤ → ℝ)
      (Cbdy : ℤ → EuclideanSpace ℝ (Fin 2)),
      BSpline.IsClampedKnotVector tζ 2 3 0 1 ∧ BSpline.IsClampedKnotVector tξ 2 3 0 1 ∧
      (∀ i ∈ clampedIdx 2 3, 0 < wζ i) ∧ z₀ 0 = 1 ∧ z₀ 1 = 1 ∧
      Isoparametric.det2 (Cbdy (-1) - z₀) (Cbdy 1 - z₀) ≠ 0 ∧
      ∀ ζ ∈ Set.Ico (0 : ℝ) 1,
        let C := sbControlPoint z₀ Cbdy tξ 2
        scBasisParam1 tζ wζ tξ 2 3 (ζ, 0) = 1 ∧
        scBasisParam2 tζ wζ tξ 2 3 C (ζ, 0) = 1 ∧ scBasisParam2 tζ wζ tξ 2 3 C (ζ, 0) ≠ 0 ∧
        scBasisParam3 tζ wζ tξ 2 3 C (ζ, 0) = 1 ∧ scBasisParam3 tζ wζ tξ 2 3 C (ζ, 0) ≠ 0 ∧
        scBasisParam2Shifted z₀ tζ wζ tξ 2 3 C (ζ, 0) = 0 ∧
        scBasisParam3Shifted z₀ tζ wζ tξ 2 3 C (ζ, 0) = 0 := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let z₀ : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
  let t : ℤ → ℝ := BSpline.bezierKnotVector 0 1
  let w : ℤ → ℝ := fun _ ↦ 1
  let Cbdy : ℤ → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = -1 then e ![2, 1] else if i = 0 then e ![2, 2] else e ![1, 2]
  have ht : BSpline.IsClampedKnotVector t 2 3 0 1 :=
    BSpline.isClampedKnotVector_bezierKnotVector 2 zero_lt_one
  have hw : ∀ i ∈ clampedIdx 2 3, 0 < w i := fun _ _ ↦ zero_lt_one
  have hdet : Isoparametric.det2 (Cbdy (-1) - z₀) (Cbdy 1 - z₀) ≠ 0 := by
    rw [Isoparametric.det2_apply]; simp only [PiLp.sub_apply, Cbdy, z₀, e]; norm_num
  refine ⟨z₀, t, w, t, Cbdy, ht, ht, hw, rfl, rfl, hdet, fun ζ hζ ↦ ?_⟩
  let γ := clampedNurbsCurve t w 2 3 Cbdy
  have hξ0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (t 1) := ⟨le_rfl, ht.lt_one⟩
  have hγ := clampedNurbsCurve_apply t w 2 3 Cbdy ζ
  have h1 := scBasisParam1_eq_one_on_first_span ht hw ht hζ hξ0
  have h2 := scBasisParam2_eq_coord0_on_first_span z₀ γ Cbdy ht hw ht (by omega) hζ hξ0 hγ
  have h3 := scBasisParam3_eq_coord1_on_first_span z₀ γ Cbdy ht hw ht (by omega) hζ hξ0 hγ
  have h2s := scBasisParam2Shifted_eq_sub_on_first_span z₀ γ Cbdy ht hw ht (by omega) hζ hξ0 hγ
  have h3s := scBasisParam3Shifted_eq_sub_on_first_span z₀ γ Cbdy ht hw ht (by omega) hζ hξ0 hγ
  rw [sbParam_zero_xi] at h2 h3 h2s h3s
  exact ⟨h1, h2, by rw [h2]; norm_num [z₀, e], h3, by rw [h3]; norm_num [z₀, e],
    by simpa using h2s, by simpa using h3s⟩

/-! ### 3. Step 3: Derivative Jump Matrix, Null-Space Coupling, and Vector Shell Lifting -/

/-- Equality of tangential and transverse directional derivatives along linearly independent
planar directions (`det2 tΓ nΓ ≠ 0`) implies full Fréchet-derivative equality. -/
theorem fderiv_eq_of_tangential_and_normal_eq
    {L_L L_R : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {tΓ nΓ : EuclideanSpace ℝ (Fin 2)}
    (hdet : Isoparametric.det2 tΓ nΓ ≠ 0) (ht : L_L tΓ = L_R tΓ) (hn : L_L nΓ = L_R nΓ) :
    L_L = L_R := by
  ext w
  have hvec : Isoparametric.det2 tΓ nΓ • w =
      Isoparametric.det2 tΓ w • nΓ - Isoparametric.det2 nΓ w • tΓ := by
    simpa [sub_eq_add_neg, add_comm] using
      eq_neg_of_add_eq_zero_right (Isoparametric.det2_cramer_identity tΓ nΓ w)
  have hL : Isoparametric.det2 tΓ nΓ * L_L w =
      Isoparametric.det2 tΓ w * L_L nΓ - Isoparametric.det2 nΓ w * L_L tΓ := by
    simpa [map_sub, map_smul, smul_eq_mul] using congrArg L_L hvec
  have hR : Isoparametric.det2 tΓ nΓ * L_R w =
      Isoparametric.det2 tΓ w * L_R nΓ - Isoparametric.det2 nΓ w * L_R tΓ := by
    simpa [map_sub, map_smul, smul_eq_mul] using congrArg L_R hvec
  exact mul_left_cancel₀ hdet (by rw [hL, hR, ht, hn])

/-- Interface derivative jump Gram matrix `(M_Γ)_{kl} = ∫_0^1 J_k(s) J_l(s) w(s) ds`. -/
noncomputable def jumpMatrix {ι : Type*} (J : ι → ℝ → ℝ) (w : ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ ∫ s in (0 : ℝ)..1, J k s * J l s * w s

theorem jumpMatrix_def {ι : Type*} (J : ι → ℝ → ℝ) (w : ℝ → ℝ) :
    jumpMatrix J w = Matrix.of fun k l ↦ ∫ s in (0 : ℝ)..1, J k s * J l s * w s := rfl

@[simp, grind =] theorem jumpMatrix_apply {ι : Type*} (J : ι → ℝ → ℝ) (w : ℝ → ℝ) (k l : ι) :
    jumpMatrix J w k l = ∫ s in (0 : ℝ)..1, J k s * J l s * w s := rfl

/-- The interface derivative jump matrix is symmetric. -/
theorem jumpMatrix_isSymm {ι : Type*} (J : ι → ℝ → ℝ) (w : ℝ → ℝ) : (jumpMatrix J w).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, jumpMatrix_apply]; congr 1; ext s; ring

private lemma jumpMatrix_mulVec_apply {ι : Type*} [Fintype ι] {J : ι → ℝ → ℝ} {w : ℝ → ℝ}
    (hJ : ∀ k, ContinuousOn (J k) (Set.Icc 0 1)) (hw : ContinuousOn w (Set.Icc 0 1))
    (c : ι → ℝ) (k : ι) :
    (jumpMatrix J w).mulVec c k = ∫ s in (0 : ℝ)..1, J k s * (∑ l, c l * J l s) * w s := by
  have hint : ∀ l : ι,
      IntervalIntegrable (fun s ↦ (J k s * J l s * w s) * c l) MeasureTheory.volume 0 1 :=
    fun l ↦ ((((hJ k).mul (hJ l)).mul hw).mul continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ l : ι, jumpMatrix J w k l * c l
        = ∑ l : ι, ∫ s in (0 : ℝ)..1, (J k s * J l s * w s) * c l :=
          Finset.sum_congr rfl fun l _ ↦ by
            rw [jumpMatrix_apply, ← intervalIntegral.integral_mul_const]
    _ = ∫ s in (0 : ℝ)..1, ∑ l : ι, (J k s * J l s * w s) * c l :=
        (intervalIntegral.integral_finsetSum fun l _ ↦ hint l).symm
    _ = ∫ s in (0 : ℝ)..1, J k s * (∑ l : ι, c l * J l s) * w s := by
        congr 1; ext s; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-form identity `cᵀ M_Γ c = ∫_0^1 (∑_k c_k J_k(s))² w(s) ds`. -/
theorem jumpMatrix_quadForm {ι : Type*} [Fintype ι] {J : ι → ℝ → ℝ} {w : ℝ → ℝ}
    (hJ : ∀ k, ContinuousOn (J k) (Set.Icc 0 1)) (hw : ContinuousOn w (Set.Icc 0 1))
    (c : ι → ℝ) :
    dotProduct c ((jumpMatrix J w).mulVec c) =
      ∫ s in (0 : ℝ)..1, (∑ k, c k * J k s) ^ 2 * w s := by
  have hsum : ContinuousOn (fun s ↦ ∑ l : ι, c l * J l s) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun l _ ↦ continuousOn_const.mul (hJ l)
  have hint : ∀ k : ι,
      IntervalIntegrable (fun s ↦ c k * (J k s * (∑ l : ι, c l * J l s) * w s))
        MeasureTheory.volume 0 1 :=
    fun k ↦ (continuousOn_const.mul (((hJ k).mul hsum).mul hw)).intervalIntegrable_of_Icc
      zero_le_one
  rw [dotProduct]
  calc
    ∑ k : ι, c k * (jumpMatrix J w).mulVec c k
        = ∑ k : ι, ∫ s in (0 : ℝ)..1, c k * (J k s * (∑ l : ι, c l * J l s) * w s) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [jumpMatrix_mulVec_apply hJ hw c k, ← intervalIntegral.integral_const_mul]
    _ = ∫ s in (0 : ℝ)..1, ∑ k : ι, c k * (J k s * (∑ l : ι, c l * J l s) * w s) :=
        (intervalIntegral.integral_finsetSum fun k _ ↦ hint k).symm
    _ = ∫ s in (0 : ℝ)..1, (∑ k : ι, c k * J k s) ^ 2 * w s := by
        congr 1; ext s; rw [sq, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `jumpMatrix J w` for any nonnegative continuous weight `w`. -/
theorem jumpMatrix_quadForm_nonneg {ι : Type*} [Fintype ι] {J : ι → ℝ → ℝ} {w : ℝ → ℝ}
    (hJ : ∀ k, ContinuousOn (J k) (Set.Icc 0 1)) (hw : ContinuousOn w (Set.Icc 0 1))
    (hw_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w s) (c : ι → ℝ) :
    0 ≤ dotProduct c ((jumpMatrix J w).mulVec c) := by
  rw [jumpMatrix_quadForm hJ hw c]
  exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
    mul_nonneg (sq_nonneg _) (hw_nonneg s hs)

private lemma nonneg_on_Icc_of_pos_on_Ioo {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1)) (hw_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < w s) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w s := fun s hs ↦ by
  have : (nhdsWithin s (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  exact ge_of_tendsto ((hw s hs).mono Set.Ioo_subset_Icc_self)
    (eventually_nhdsWithin_of_forall fun t ht ↦ (hw_pos t ht).le)

private lemma eq_zero_on_Icc_of_eq_zero_on_Ioo {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, g s = 0 := fun s hs ↦ by
  have : (nhdsWithin s (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  exact tendsto_nhds_unique ((hg s hs).mono Set.Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (h0 t ht).symm))

private lemma jumpMatrix_quadForm_eq_zero_iff {ι : Type*} [Fintype ι] {J : ι → ℝ → ℝ} {w : ℝ → ℝ}
    (hJ : ∀ k, ContinuousOn (J k) (Set.Icc 0 1)) (hw : ContinuousOn w (Set.Icc 0 1))
    (hw_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < w s) (c : ι → ℝ) :
    dotProduct c ((jumpMatrix J w).mulVec c) = 0 ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ k, c k * J k s = 0 := by
  rw [jumpMatrix_quadForm hJ hw c]
  refine ⟨fun hint ↦ ?_, fun hzero ↦
    (intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs; simp [hzero s hs]).trans
      intervalIntegral.integral_zero⟩
  let g : ℝ → ℝ := fun s ↦ ∑ k, c k * J k s
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hJ k)
  have hw_nn := nonneg_on_Icc_of_pos_on_Ioo hw hw_pos
  refine eq_zero_on_Icc_of_eq_zero_on_Ioo hg fun s hs ↦ ?_
  by_contra hne
  have hpos : 0 < ∫ t in (0 : ℝ)..1, g t ^ 2 * w t :=
    intervalIntegral.integral_pos zero_lt_one ((hg.pow 2).mul hw)
      (fun t ht ↦ mul_nonneg (sq_nonneg _) (hw_nn t (Set.Ioc_subset_Icc_self ht)))
      ⟨s, Set.Ioo_subset_Icc_self hs, mul_pos (sq_pos_of_ne_zero hne) (hw_pos s hs)⟩
  linarith

/-- Fundamental $C^1$-coupling null-space characterization: a coefficient vector `c` lies in the
null space of `jumpMatrix J w` iff the combined normal-derivative jump vanishes identically along
the interface `[0, 1]`. -/
theorem mem_ker_jumpMatrix_iff_jump_eq_zero {ι : Type*} [Fintype ι] {J : ι → ℝ → ℝ} {w : ℝ → ℝ}
    (hJ : ∀ k, ContinuousOn (J k) (Set.Icc 0 1)) (hw : ContinuousOn w (Set.Icc 0 1))
    (hw_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < w s) (c : ι → ℝ) :
    (jumpMatrix J w).mulVec c = 0 ↔ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ k, c k * J k s = 0 := by
  refine ⟨fun hker ↦ (jumpMatrix_quadForm_eq_zero_iff hJ hw hw_pos c).mp (by simp [hker]),
    fun hzero ↦ ?_⟩
  ext k; rw [Pi.zero_apply, jumpMatrix_mulVec_apply hJ hw c k]
  refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs; simp [hzero s hs]

/-- Multi-interface derivative jump matrix obtained by summing `jumpMatrix` over a finite set of
patch interfaces `E`. -/
noncomputable def multiInterfaceJumpMatrix {E ι : Type*} [Fintype E]
    (J : E → ι → ℝ → ℝ) (w : E → ℝ → ℝ) : Matrix ι ι ℝ :=
  ∑ e : E, jumpMatrix (J e) (w e)

theorem multiInterfaceJumpMatrix_def {E ι : Type*} [Fintype E]
    (J : E → ι → ℝ → ℝ) (w : E → ℝ → ℝ) :
    multiInterfaceJumpMatrix J w = ∑ e : E, jumpMatrix (J e) (w e) := rfl

@[simp, grind =] theorem multiInterfaceJumpMatrix_apply {E ι : Type*} [Fintype E]
    (J : E → ι → ℝ → ℝ) (w : E → ℝ → ℝ) (k l : ι) :
    multiInterfaceJumpMatrix J w k l = ∑ e : E, jumpMatrix (J e) (w e) k l := by
  rw [multiInterfaceJumpMatrix_def, Matrix.sum_apply]

/-- The multi-interface jump matrix is symmetric. -/
theorem multiInterfaceJumpMatrix_isSymm {E ι : Type*} [Fintype E]
    (J : E → ι → ℝ → ℝ) (w : E → ℝ → ℝ) : (multiInterfaceJumpMatrix J w).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, multiInterfaceJumpMatrix_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (jumpMatrix_isSymm (J e) (w e)) k) l

/-- Multi-interface $C^1$-coupling null-space theorem: a coefficient vector lies in the null space
of `multiInterfaceJumpMatrix J w` iff its normal-derivative jump vanishes on every interface
`e : E`. -/
theorem mem_ker_multiInterfaceJumpMatrix_iff {E ι : Type*} [Fintype E] [Fintype ι]
    {J : E → ι → ℝ → ℝ} {w : E → ℝ → ℝ}
    (hJ : ∀ e k, ContinuousOn (J e k) (Set.Icc 0 1))
    (hw : ∀ e, ContinuousOn (w e) (Set.Icc 0 1))
    (hw_pos : ∀ e, ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < w e s) (c : ι → ℝ) :
    (multiInterfaceJumpMatrix J w).mulVec c = 0 ↔
      ∀ e, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ k, c k * J e k s = 0 := by
  have hmul : (multiInterfaceJumpMatrix J w).mulVec c =
      ∑ e : E, (jumpMatrix (J e) (w e)).mulVec c := by
    ext k; simp only [Matrix.mulVec, dotProduct, multiInterfaceJumpMatrix_apply,
      Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
  refine ⟨fun hker e ↦ ?_, fun hzero ↦ ?_⟩
  · have hq : ∑ e' : E, dotProduct c ((jumpMatrix (J e') (w e')).mulVec c) = 0 := by
      rw [← dotProduct_sum, ← hmul, hker, dotProduct_zero]
    have hnn : ∀ e' ∈ Finset.univ, 0 ≤ dotProduct c ((jumpMatrix (J e') (w e')).mulVec c) :=
      fun e' _ ↦ jumpMatrix_quadForm_nonneg (hJ e') (hw e')
        (nonneg_on_Icc_of_pos_on_Ioo (hw e') (hw_pos e')) c
    exact (jumpMatrix_quadForm_eq_zero_iff (hJ e) (hw e) (hw_pos e) c).mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hq e (Finset.mem_univ e))
  · rw [hmul]
    exact Finset.sum_eq_zero fun e _ ↦
      (mem_ker_jumpMatrix_iff_jump_eq_zero (hJ e) (hw e) (hw_pos e) c).mpr (hzero e)

/-- Linear basis transformation `B'_j(θ) = ∑_i T_{i,j} B_i(θ)` expressing coupled basis functions
as column combinations of an uncoupled basis `B`. -/
def transformedBasis {N N₁ : Type*} [Fintype N]
    (B : N → EuclideanSpace ℝ (Fin 2) → ℝ) (T : Matrix N N₁ ℝ)
    (j : N₁) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : N, T i j * B i θ

theorem transformedBasis_def {N N₁ : Type*} [Fintype N]
    (B : N → EuclideanSpace ℝ (Fin 2) → ℝ) (T : Matrix N N₁ ℝ) (j : N₁) :
    transformedBasis B T j = fun θ ↦ ∑ i : N, T i j * B i θ := rfl

@[simp, grind =] theorem transformedBasis_apply {N N₁ : Type*} [Fintype N]
    (B : N → EuclideanSpace ℝ (Fin 2) → ℝ) (T : Matrix N N₁ ℝ)
    (j : N₁) (θ : EuclideanSpace ℝ (Fin 2)) :
    transformedBasis B T j θ = ∑ i : N, T i j * B i θ := rfl

/-- Every transformed basis function lies in the span of the original basis `B`. -/
theorem transformedBasis_mem_span {N N₁ : Type*} [Fintype N]
    (B : N → EuclideanSpace ℝ (Fin 2) → ℝ) (T : Matrix N N₁ ℝ) (j : N₁) :
    transformedBasis B T j ∈ Submodule.span ℝ (Set.range B) := by
  rw [show transformedBasis B T j = ∑ i : N, T i j • B i by ext θ; simp [transformedBasis_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The span of a transformed basis is a submodule of the span of the original basis. -/
theorem span_transformedBasis_le {N N₁ : Type*} [Fintype N]
    (B : N → EuclideanSpace ℝ (Fin 2) → ℝ) (T : Matrix N N₁ ℝ) :
    Submodule.span ℝ (Set.range (transformedBasis B T)) ≤ Submodule.span ℝ (Set.range B) :=
  Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ transformedBasis_mem_span B T j

/-- Sequential basis transformations compose via matrix multiplication `T₁ * T₂`. -/
theorem transformedBasis_comp {N N₁ N₂ : Type*} [Fintype N] [Fintype N₁]
    (B : N → EuclideanSpace ℝ (Fin 2) → ℝ) (T₁ : Matrix N N₁ ℝ) (T₂ : Matrix N₁ N₂ ℝ) :
    transformedBasis (transformedBasis B T₁) T₂ = transformedBasis B (T₁ * T₂) := by
  ext k θ
  simp only [transformedBasis_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- If the columns of `T` annihilate `jumpMatrix J w` (`jumpMatrix J w * T = 0`), then every
transformed basis function has identically vanishing jump on `[0, 1]`. -/
theorem jump_transformedBasis_eq_zero_of_mul_eq_zero {N N₁ : Type*} [Fintype N]
    {J : N → ℝ → ℝ} {w : ℝ → ℝ}
    (hJ : ∀ k, ContinuousOn (J k) (Set.Icc 0 1)) (hw : ContinuousOn w (Set.Icc 0 1))
    (hw_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < w s)
    {T : Matrix N N₁ ℝ} (hT : jumpMatrix J w * T = 0) (j : N₁) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ i : N, T i j * J i s = 0 := by
  refine (mem_ker_jumpMatrix_iff_jump_eq_zero hJ hw hw_pos (fun i ↦ T i j)).mp ?_
  ext k; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hT k) j

/-- Component-wise lifting of the scalar `C¹`-coupled multi-patch space to vector-valued shell
displacements and middle-surface parametrizations `u : ℝ² → ℝ³`. -/
theorem contDiffOn_vector_of_coords_mem_multiPatchC1IGASpace {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {Ω_patch : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {V_patch : ι → Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ)}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ k : Fin 3, (fun θ ↦ u θ k) ∈ multiPatchC1IGASpace Ω Ω_patch V_patch) :
    ContDiffOn ℝ 1 u Ω :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun k ↦ (mem_multiPatchC1IGASpace_iff.mp (hu k)).2)

end Papers.arxiv_2304_05857
