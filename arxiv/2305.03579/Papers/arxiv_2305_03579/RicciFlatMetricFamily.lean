module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2305_03579.HessianKoszul
public import Papers.arxiv_2305_03579.LychaginRubtsovRicci
public import Papers.arxiv_2305_03579.PullbackMetric
public import Papers.arxiv_2305_03579.ShimaKahler

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Order.Field

/-!
# Ricci-Flat Lychagin-Rubtsov Metric Family and Deformed Hessian Kähler Bridge

Formalizes the metric-level statements of Proposition 2.3 and Corollary 2.3.1 (Section 2.1 and
Section 2.1.1), the metric-level Koszul and Shima Kähler consequences of Hessian deformations in
Section 3.2.2 (`"Notably, all the results of the previous paragraphs holds."`), and the
non-constant Ricci-flat metric construction from Section 4 of
`main.tex` (`arXiv:2305.03579`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_03579.ricciFlat_lychaginRubtsovOpenMetric_iff`,
  `Papers.arxiv_2305_03579.ricciFlat_lychaginRubtsovOpenMetric_of_pos`,
  `Papers.arxiv_2305_03579.ricciFlat_lychaginRubtsovMetric_iff`,
  `Papers.arxiv_2305_03579.ricciFlat_lychaginRubtsovMetric_of_pos`,
  `Papers.arxiv_2305_03579.erratum2_negative_branch_ricciFlat_counterexample`,
  `Papers.arxiv_2305_03579.posOrthantCotangentE2`,
  `Papers.arxiv_2305_03579.exists_nonconst_ricciFlat_lychaginRubtsovOpenMetric`:
  metric-level Proposition 2.3 classification on connected open subsets of $T^* \mathbb{R}^2$,
  global negative-branch counterexample `D = -1`, and non-constant Ricci-flat $(2, 2)$ metric
  witness on the positive orthant.
- `Papers.arxiv_2305_03579.ricciFlatMetricCoeff`,
  `Papers.arxiv_2305_03579.ricciFlatLRMetric`,
  `Papers.arxiv_2305_03579.scalarCurvature_ricciFlatLRMetric`,
  `Papers.arxiv_2305_03579.scalarCurvature_ricciFlatLRMetric_one`,
  `Papers.arxiv_2305_03579.scalarCurvature_ricciFlatLRMetric_eq_zero_iff`,
  `Papers.arxiv_2305_03579.ricciFlatCommonOpen`,
  `Papers.arxiv_2305_03579.ricciFlatLRMetric_homothety_iff_projEq`,
  `Papers.arxiv_2305_03579.ricciFlatLRMetric_eq_iff_eq_or_eq_neg`,
  `Papers.arxiv_2305_03579.RicciFlatLRParam`,
  `Papers.arxiv_2305_03579.ricciFlatHomothetySetoid`,
  `Papers.arxiv_2305_03579.ricciFlatLRFamilyEquivQuadric`,
  `Papers.arxiv_2305_03579.ricciFlatLRFamilyEquivGrassmannian`:
  metric-level Corollary 2.3.1 scalar curvature identity, scalar-flatness equivalence, metric
  homothety classification, and bijections onto `ricciFlatParamQuadric` and
  `Grassmannian ℝ 2 (Fin 4 → ℝ)`.
- `Papers.arxiv_2305_03579.pullbackLRMatrix_hessianDeform_det_eq`,
  `Papers.arxiv_2305_03579.pullbackLRMetric_hessianDeform_eq_hessianPullbackMetric`,
  `Papers.arxiv_2305_03579.firstKoszulForm_hessianDeform_eq_half_fderiv_log_abs_pfaffian`,
  `Papers.arxiv_2305_03579.secondKoszulForm_hessianDeform_eq_half_fderiv_log_abs_pfaffian`,
  `Papers.arxiv_2305_03579.shimaHolomorphicRicci_hessianDeform_eq_pfaffian`,
  `Papers.arxiv_2305_03579.deformedHessian_shimaKahler_witness`:
  Section 3.2.2 metric equality, Pfaffian-logarithm Koszul forms, Shima Kähler holomorphic Ricci
  identity for deformed Hessian structures, and joint non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - Section 2.1 and Section 4:
    `ricciFlat_lychaginRubtsovOpenMetric_iff`, `ricciFlat_lychaginRubtsovOpenMetric_of_pos`,
    `ricciFlat_lychaginRubtsovMetric_iff`, `exists_nonconst_ricciFlat_lychaginRubtsovOpenMetric`.
  - Section 2.1.1: `ricciFlatLRMetric`,
    `scalarCurvature_ricciFlatLRMetric`, `scalarCurvature_ricciFlatLRMetric_one`,
    `scalarCurvature_ricciFlatLRMetric_eq_zero_iff`, `ricciFlatLRMetric_homothety_iff_projEq`,
    `ricciFlatLRFamilyEquivQuadric`, `ricciFlatLRFamilyEquivGrassmannian`.
  - Section 3.2.2 (`\subsubsection{Deformations of the Hessian structure}`, line 399):
    `pullbackLRMetric_hessianDeform_eq_hessianPullbackMetric`,
    `firstKoszulForm_hessianDeform_eq_half_fderiv_log_abs_pfaffian`,
    `secondKoszulForm_hessianDeform_eq_half_fderiv_log_abs_pfaffian`,
    `shimaHolomorphicRicci_hessianDeform_eq_pfaffian`.

## Formalization Notes

Proposition 2.3 omits the negative branch `D < 0` (`D = -ε (L)^{-2}` with `ε = 1` or `D = -1`
globally; see `erratum2_negative_branch_ricciFlat_counterexample`), and Lemma 2.2 has the opposite
sign to the Levi-Civita scalar curvature, while Corollary 2.3.1 correctly prints `-24 (c₂ c₄ +
c₃ c₅ - c₁ c₆)` (`scalarCurvature_ricciFlatLRMetric_one`). In Section 3.2.2, for a general
Hessian deformation satisfying `(df)^* α = 0`, `det Hess(f + ε g) = 4 Pf(α)(df(x))` holds with the
constant factor `4` annihilated upon taking `∂_i log |·|`.
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace Papers.arxiv_2305_03579

noncomputable section

/-! ### 1. Metric-Level Proposition 2.3, Negative-Branch Witness, and Non-Constant Metric -/

private theorem lychaginRubtsovMetric_zeroABC_eq_open_local (U : Opens CotangentE2)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) (hD : ∀ z : U, D z.1 ≠ 0) :
    lychaginRubtsovMetric U 0 0 0 D E hD =
      lychaginRubtsovOpenMetric U 0 0 0 (restrictCotangentMap U D) (restrictCotangentMap U E)
        (fun z ↦ by simpa only [restrictCotangentMap_apply] using hD z) := by
  have h0 : (0 : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) = restrictCotangentMap U 0 := by
    ext z; simp [restrictCotangentMap_apply]
  rw [h0, ← lychaginRubtsovOpenMetric_restrict_eq U 0 0 0 D E hD]

/-- **Proposition 2.3 on open metrics**: on a connected nonempty open subset
`U : Opens CotangentE2`, `lychaginRubtsovOpenMetric U 0 0 0 D E hD` is Ricci-flat everywhere on `U`
if and only if there exist `ε ∈ {1, -1}` and `c : Fin 6 → ℝ` satisfying `ricciFlatParamCond c`
such that `ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0` and
`D z = ε * ricciFlatD c (cotangentToFin4 z.1)` for every `z : U`. -/
theorem ricciFlat_lychaginRubtsovOpenMetric_iff (U : Opens CotangentE2)
    (hU_conn : IsPreconnected (U : Set CotangentE2))
    (hU_ne : (U : Set CotangentE2).Nonempty)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯)
    (hD : ∀ z : U, D z ≠ 0) :
    (∀ z : U,
      (lychaginRubtsovOpenMetric U 0 0 0 D E hD).leviCivitaConnection.ricciTensor z = 0) ↔
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ c : Fin 6 → ℝ, ricciFlatParamCond c ∧
        ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0 ∧
          D z = ε * ricciFlatD c (cotangentToFin4 z.1) := by
  have hV_open : IsOpen (cotangentToFin4 '' (U : Set CotangentE2)) :=
    isOpen_image_cotangentToFin4 U
  have hV_conn : IsPreconnected (cotangentToFin4 '' (U : Set CotangentE2)) :=
    hU_conn.image cotangentToFin4 contMDiff_cotangentToFin4.continuous.continuousOn
  have hV_ne : (cotangentToFin4 '' (U : Set CotangentE2)).Nonempty :=
    hU_ne.image cotangentToFin4
  have hdF_cd : ContDiffOn ℝ 3 (openCoordExt U D) (cotangentToFin4 '' (U : Set CotangentE2)) :=
    (contDiffOn_openCoordExt U D).of_le (by simp)
  have hdF_ne : ∀ w ∈ cotangentToFin4 '' (U : Set CotangentE2), openCoordExt U D w ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [openCoordExt_cotangentToFin4 U D ⟨z, hz⟩] using hD ⟨z, hz⟩
  rw [ricciTensor_lychaginRubtsovOpenMetric_zero_iff_ricciFlatPDESystem,
    ricciFlatPDESystem_iff_eps_ricciFlatD hV_open hV_conn hV_ne hdF_cd hdF_ne]
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, hε, c, hc, hdesc⟩
    refine ⟨ε, hε, c, hc, fun z ↦ ?_⟩
    simpa only [openCoordExt_cotangentToFin4] using hdesc (cotangentToFin4 z.1) ⟨z.1, z.2, rfl⟩
  · rintro ⟨ε, hε, c, hc, hdesc⟩
    refine ⟨ε, hε, c, hc, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [openCoordExt_cotangentToFin4 U D ⟨z, hz⟩] using hdesc ⟨z, hz⟩

/-- **Positive-branch Proposition 2.3 on open metrics**: when `0 < D z` on a connected nonempty open
subset `U : Opens CotangentE2`, Ricci-flatness is equivalent to
`D z = ricciFlatD c (cotangentToFin4 z.1)` with `ricciFlatParamCond c`. -/
theorem ricciFlat_lychaginRubtsovOpenMetric_of_pos (U : Opens CotangentE2)
    (hU_conn : IsPreconnected (U : Set CotangentE2))
    (hU_ne : (U : Set CotangentE2).Nonempty)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯)
    (hD_pos : ∀ z : U, 0 < D z) :
    (∀ z : U,
      (lychaginRubtsovOpenMetric U 0 0 0 D E
        (fun z ↦ (hD_pos z).ne')).leviCivitaConnection.ricciTensor z = 0) ↔
      ∃ c : Fin 6 → ℝ, ricciFlatParamCond c ∧
        ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0 ∧
          D z = ricciFlatD c (cotangentToFin4 z.1) := by
  rw [ricciFlat_lychaginRubtsovOpenMetric_iff U hU_conn hU_ne D E (fun z ↦ (hD_pos z).ne')]
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, rfl | rfl, c, hc, hdesc⟩
    · refine ⟨c, hc, fun z ↦ ?_⟩
      simpa only [one_mul] using hdesc z
    · obtain ⟨z₀, hz₀⟩ := hU_ne
      have hpos := hD_pos ⟨z₀, hz₀⟩
      have heq := (hdesc ⟨z₀, hz₀⟩).2
      have hnn : 0 ≤ ricciFlatD c (cotangentToFin4 z₀) := by
        rw [ricciFlatD_def]
        positivity
      linarith
  · rintro ⟨c, hc, hdesc⟩
    refine ⟨1, Or.inl rfl, c, hc, fun z ↦ ?_⟩
    simpa only [one_mul] using hdesc z

/-- **Proposition 2.3 for global smooth coefficients**: characterization of Ricci-flatness of
`lychaginRubtsovMetric U 0 0 0 D E hD` on a connected nonempty open subset
`U : Opens CotangentE2`. -/
theorem ricciFlat_lychaginRubtsovMetric_iff (U : Opens CotangentE2)
    (hU_conn : IsPreconnected (U : Set CotangentE2))
    (hU_ne : (U : Set CotangentE2).Nonempty)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD : ∀ z : U, D z.1 ≠ 0) :
    (∀ z : U,
      (lychaginRubtsovMetric U 0 0 0 D E hD).leviCivitaConnection.ricciTensor z = 0) ↔
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ c : Fin 6 → ℝ, ricciFlatParamCond c ∧
        ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0 ∧
          D z.1 = ε * ricciFlatD c (cotangentToFin4 z.1) := by
  rw [lychaginRubtsovMetric_zeroABC_eq_open_local]
  simpa only [restrictCotangentMap_apply] using
    ricciFlat_lychaginRubtsovOpenMetric_iff U hU_conn hU_ne (restrictCotangentMap U D)
      (restrictCotangentMap U E) (fun z ↦ by simpa only [restrictCotangentMap_apply] using hD z)

/-- **Positive-branch Proposition 2.3 for global smooth coefficients**. -/
theorem ricciFlat_lychaginRubtsovMetric_of_pos (U : Opens CotangentE2)
    (hU_conn : IsPreconnected (U : Set CotangentE2))
    (hU_ne : (U : Set CotangentE2).Nonempty)
    (D E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (hD_pos : ∀ z : U, 0 < D z.1) :
    (∀ z : U,
      (lychaginRubtsovMetric U 0 0 0 D E
        (fun z ↦ (hD_pos z).ne')).leviCivitaConnection.ricciTensor z = 0) ↔
      ∃ c : Fin 6 → ℝ, ricciFlatParamCond c ∧
        ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0 ∧
          D z.1 = ricciFlatD c (cotangentToFin4 z.1) := by
  rw [lychaginRubtsovMetric_zeroABC_eq_open_local]
  simpa only [restrictCotangentMap_apply] using
    ricciFlat_lychaginRubtsovOpenMetric_of_pos U hU_conn hU_ne (restrictCotangentMap U D)
      (restrictCotangentMap U E) (fun z ↦ by simpa only [restrictCotangentMap_apply] using hD_pos z)

private theorem isPreconnected_cotangent_univ :
    IsPreconnected (((⊤ : Opens CotangentE2) : Set CotangentE2)) := by
  have himg : ((⊤ : Opens CotangentE2) : Set CotangentE2) =
      cotangentFromFin4 '' Set.univ := by
    ext z
    simp only [Opens.coe_top, Set.mem_univ, Set.mem_image, true_and, true_iff]
    exact ⟨cotangentToFin4 z, cotangentFromFin4_toFin4 z⟩
  rw [himg]
  exact isPreconnected_univ.image cotangentFromFin4
    contMDiff_cotangentFromFin4.continuous.continuousOn

/-- **Erratum 2 genuine-metric counterexample**: the globally smooth nowhere-zero metric
`lychaginRubtsovMetric ⊤ 0 0 0 (ContMDiffMap.const (-1)) E _` on `CotangentE2` has signature
`(2, 2)`, vanishing Levi-Civita Ricci tensor, and vanishing scalar curvature everywhere, yet
`D = -1` cannot equal the positive branch `ricciFlatD c` for any `c : Fin 6 → ℝ`. -/
theorem erratum2_negative_branch_ricciFlat_counterexample
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯) :
    let D : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ := ContMDiffMap.const (-1)
    let hD : ∀ z : (⊤ : Opens CotangentE2), D z.1 ≠ 0 := fun _ ↦ by
      change (-1 : ℝ) ≠ 0; norm_num
    let g := lychaginRubtsovMetric ⊤ 0 0 0 D E hD
    (∀ z : (⊤ : Opens CotangentE2),
      let Q := (g z).toBilinForm.toQuadraticMap
      Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2) ∧
    (∀ z : (⊤ : Opens CotangentE2), g.leviCivitaConnection.ricciTensor z = 0) ∧
    (∀ z : (⊤ : Opens CotangentE2), g.scalarCurvature g.leviCivitaConnection z = 0) ∧
    ¬ ∃ c : Fin 6 → ℝ,
      ∀ z : (⊤ : Opens CotangentE2), D z.1 = ricciFlatD c (cotangentToFin4 z.1) := by
  intro D hD g
  have hsig : ∀ z : (⊤ : Opens CotangentE2),
      let Q := (g z).toBilinForm.toQuadraticMap
      Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2 := by
    intro z
    have hmeq : g = lychaginRubtsovOpenMetric ⊤ 0 0 0 (restrictCotangentMap ⊤ D)
        (restrictCotangentMap ⊤ E)
        (fun w ↦ by simpa only [restrictCotangentMap_apply] using hD w) :=
      lychaginRubtsovMetric_zeroABC_eq_open_local ⊤ D E hD
    rw [hmeq]
    exact signature_lychaginRubtsovOpenMetric ⊤ 0 0 0 (restrictCotangentMap ⊤ D)
      (restrictCotangentMap ⊤ E) _ z
  have hricci : ∀ z : (⊤ : Opens CotangentE2), g.leviCivitaConnection.ricciTensor z = 0 := by
    change ∀ z : (⊤ : Opens CotangentE2),
      (lychaginRubtsovMetric ⊤ 0 0 0 D E hD).leviCivitaConnection.ricciTensor z = 0
    rw [ricciFlat_lychaginRubtsovMetric_iff ⊤ isPreconnected_cotangent_univ
      ⟨cotangentFromFin4 0, trivial⟩ D E hD]
    refine ⟨-1, Or.inr rfl, ![1, 0, 0, 0, 0, 0], by simp [ricciFlatParamCond_iff], fun z ↦ ?_⟩
    simp [D, ricciFlatDenom_def, ricciFlatD_def]; rfl
  have hscal : ∀ z : (⊤ : Opens CotangentE2),
      g.scalarCurvature g.leviCivitaConnection z = 0 := by
    intro z
    change (lychaginRubtsovMetric ⊤ 0 0 0 D E hD).scalarCurvature
      (lychaginRubtsovMetric ⊤ 0 0 0 D E hD).leviCivitaConnection z = 0
    rw [(scalarCurvature_lychaginRubtsovMetric_zeroABC ⊤ D E hD z).1]
    have hdF : openCoordExt ⊤ (restrictCotangentMap ⊤ D) = fun _ ↦ (-1 : ℝ) := by
      funext w
      rw [openCoordExt_def, dite_eq_left (trivial : cotangentFromFin4 w ∈ _),
        restrictCotangentMap_apply]
      rfl
    rw [hdF]
    have hcd0 (i : Fin 4) : coordDeriv i (fun _ : Fin 4 → ℝ ↦ (-1 : ℝ)) = 0 := by
      funext w; rw [coordDeriv_def, deriv_const]; rfl
    simp only [hcd0, Pi.zero_apply, coordDeriv_def, deriv_const, mul_zero, sub_self, add_zero]
  have hno : ¬ ∃ c : Fin 6 → ℝ,
      ∀ z : (⊤ : Opens CotangentE2), D z.1 = ricciFlatD c (cotangentToFin4 z.1) := by
    rintro ⟨c, hc⟩
    have h0 := hc ⟨cotangentFromFin4 0, trivial⟩
    have hneg : (-1 : ℝ) = ((ricciFlatDenom c 0) ^ 2)⁻¹ := by
      change (-1 : ℝ) = ricciFlatD c (cotangentToFin4 (cotangentFromFin4 0)) at h0
      simpa [ricciFlatD_def, cotangentToFin4_fromFin4] using h0
    have hnn : (0 : ℝ) ≤ ((ricciFlatDenom c 0) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    linarith
  exact ⟨hsig, hricci, hscal, hno⟩

/-- Open positive orthant `{z : CotangentE2 | ∀ i : Fin 4, 0 < cotangentToFin4 z i}`. -/
def posOrthantCotangentE2 : Opens CotangentE2 :=
  ⟨{z : CotangentE2 | ∀ i : Fin 4, 0 < cotangentToFin4 z i}, by
    have heq : {z : CotangentE2 | ∀ i : Fin 4, 0 < cotangentToFin4 z i} =
        cotangentToFin4 ⁻¹' (Set.pi Set.univ fun _ : Fin 4 ↦ Set.Ioi (0 : ℝ)) := by
      ext z; simp
    rw [heq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).preimage
      contMDiff_cotangentToFin4.continuous⟩

private theorem isPreconnected_posOrthantCotangentE2 :
    IsPreconnected (posOrthantCotangentE2 : Set CotangentE2) := by
  have heq : (posOrthantCotangentE2 : Set CotangentE2) =
      cotangentFromFin4 '' (Set.pi Set.univ fun _ : Fin 4 ↦ Set.Ioi (0 : ℝ)) := by
    ext z
    simp only [posOrthantCotangentE2, Opens.coe_mk, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_pi, Set.mem_univ, Set.mem_Ioi, true_implies]
    refine ⟨fun h ↦ ⟨cotangentToFin4 z, h, cotangentFromFin4_toFin4 z⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    simpa only [cotangentToFin4_fromFin4] using hw
  rw [heq]
  exact (isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioi).image cotangentFromFin4
    contMDiff_cotangentFromFin4.continuous.continuousOn

private theorem contMDiff_ricciFlatDenom_comp (c : Fin 6 → ℝ) :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : CotangentE2 ↦ ricciFlatDenom c (cotangentToFin4 z)) := by
  have hfun : (fun z : CotangentE2 ↦ ricciFlatDenom c (cotangentToFin4 z)) =
      fun z ↦ c 0 + c 1 * coordX z + c 2 * coordY z + c 3 * coordP z + c 4 * coordQ z +
        c 5 * (coordX z * coordP z + coordY z * coordQ z) := by
    funext z
    simp [ricciFlatDenom_def, cotangentToFin4_apply]
  rw [hfun]
  exact (((((contMDiff_const.add (contMDiff_const.mul contMDiff_coordX)).add
    (contMDiff_const.mul contMDiff_coordY)).add (contMDiff_const.mul contMDiff_coordP)).add
      (contMDiff_const.mul contMDiff_coordQ)).add
        (contMDiff_const.mul ((contMDiff_coordX.mul contMDiff_coordP).add
          (contMDiff_coordY.mul contMDiff_coordQ))))

/-! ### 2. Smooth Metric Family and Metric-Level Corollary 2.3.1 (Plücker Correspondence) -/

/-- Smooth six-parameter metric coefficient `z ↦ ε * ricciFlatD c (cotangentToFin4 z.1)` on any
open subset `U : Opens CotangentE2` where `ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0`. -/
def ricciFlatMetricCoeff (U : Opens CotangentE2) (ε : ℝ) (c : Fin 6 → ℝ)
    (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0) :
    C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯ :=
  ⟨fun z : U ↦ ε * ricciFlatD c (cotangentToFin4 z.1), by
    have hsq : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞
        (fun z : U ↦ (ricciFlatDenom c (cotangentToFin4 z.1)) ^ 2) :=
      ((contMDiff_ricciFlatDenom_comp c).comp contMDiff_subtype_val).pow 2
    have hinv : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) 𝓘(ℝ) ∞
        (fun z : U ↦ ((ricciFlatDenom c (cotangentToFin4 z.1)) ^ 2)⁻¹) :=
      hsq.inv₀ fun z ↦ pow_ne_zero 2 (hdenom z)
    have hfun : (fun z : U ↦ ε * ricciFlatD c (cotangentToFin4 z.1)) =
        fun z : U ↦ ε * ((ricciFlatDenom c (cotangentToFin4 z.1)) ^ 2)⁻¹ :=
      funext fun z ↦ by rw [ricciFlatD_def]
    rw [hfun]
    exact contMDiff_const.mul hinv⟩

@[simp]
theorem ricciFlatMetricCoeff_apply (U : Opens CotangentE2) (ε : ℝ) (c : Fin 6 → ℝ)
    (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0) (z : U) :
    ricciFlatMetricCoeff U ε c hdenom z = ε * ricciFlatD c (cotangentToFin4 z.1) := by rfl

/-- The six-parameter Lychagin-Rubtsov pseudo-Riemannian metric on `U : Opens CotangentE2`
determined by `(ε, c)` (`A = B = C = 0`, `D = ε * ricciFlatD c`). -/
def ricciFlatLRMetric (U : Opens CotangentE2) (ε : ℝ) (hε : ε ≠ 0) (c : Fin 6 → ℝ)
    (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0)
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) (M := U) :=
  lychaginRubtsovOpenMetric U 0 0 0 (ricciFlatMetricCoeff U ε c hdenom) E fun z ↦ by
    rw [ricciFlatMetricCoeff_apply, ricciFlatD_def]
    exact mul_ne_zero hε (inv_ne_zero (pow_ne_zero 2 (hdenom z)))

@[simp]
theorem ricciFlatLRMetric_apply (U : Opens CotangentE2) (ε : ℝ) (hε : ε ≠ 0) (c : Fin 6 → ℝ)
    (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0)
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U)
    (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z) :
    ricciFlatLRMetric U ε hε c hdenom E z u v =
      (ε * ricciFlatD c (cotangentToFin4 z.1)) *
        (u.1.ofLp 0 * v.2 (e2Basis 0) + u.2 (e2Basis 0) * v.1.ofLp 0 +
          u.1.ofLp 1 * v.2 (e2Basis 1) + u.2 (e2Basis 1) * v.1.ofLp 1) := by
  rw [ricciFlatLRMetric, lychaginRubtsovOpenMetric_apply]
  simp [ricciFlatMetricCoeff_apply]

private theorem ricciFlatLRMetric_darboux02 (U : Opens CotangentE2) (ε : ℝ) (hε : ε ≠ 0)
    (c : Fin 6 → ℝ) (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0)
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) :
    ricciFlatLRMetric U ε hε c hdenom E z (darbouxOpenBasis U z 0) (darbouxOpenBasis U z 2) =
      ε * ricciFlatD c (cotangentToFin4 z.1) := by
  have h := lychaginRubtsovOpenMetric_darbouxOpenBasis U 0 0 0 (ricciFlatMetricCoeff U ε c hdenom) E
    (fun w ↦ by
      rw [ricciFlatMetricCoeff_apply, ricciFlatD_def]
      exact mul_ne_zero hε (inv_ne_zero (pow_ne_zero 2 (hdenom w)))) z 0 2
  exact h.trans (by simp [ricciFlatMetricCoeff_apply])

private theorem hasDerivAt_update_fin4' (w : Fin 4 → ℝ) (i : Fin 4) :
    HasDerivAt (Function.update w i) (Pi.single i 1) (w i) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hasDerivAt_id' (w j)
  · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (w i) (w j)

private theorem contDiffOn_ricciFlatD (c : Fin 6 → ℝ) {V : Set (Fin 4 → ℝ)}
    (hdenom : ∀ w ∈ V, ricciFlatDenom c w ≠ 0) :
    ContDiffOn ℝ 2 (ricciFlatD c) V := by
  have hp : ∀ i : Fin 4, ContDiff ℝ 2 (fun w : Fin 4 → ℝ ↦ w i) :=
    fun i ↦ contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i
  have hL : ContDiff ℝ 2 (ricciFlatDenom c) := by
    have hfun : ricciFlatDenom c = fun w : Fin 4 → ℝ ↦
        c 0 + c 1 * w 0 + c 2 * w 1 + c 3 * w 2 + c 4 * w 3 + c 5 * (w 0 * w 2 + w 1 * w 3) :=
      funext fun w ↦ ricciFlatDenom_def c w
    rw [hfun]
    exact (((((contDiff_const.add (contDiff_const.mul (hp 0))).add
      (contDiff_const.mul (hp 1))).add (contDiff_const.mul (hp 2))).add
        (contDiff_const.mul (hp 3))).add
          (contDiff_const.mul (((hp 0).mul (hp 2)).add ((hp 1).mul (hp 3)))))
  have hsq : ContDiffOn ℝ 2 (fun w ↦ (ricciFlatDenom c w) ^ 2) V :=
    (hL.pow 2).contDiffOn
  have hfun : ricciFlatD c = fun w : Fin 4 → ℝ ↦ ((ricciFlatDenom c w) ^ 2)⁻¹ :=
    funext fun w ↦ ricciFlatD_def c w
  rw [hfun]
  exact hsq.inv fun w hw ↦ pow_ne_zero 2 (hdenom w hw)

private theorem coordDeriv_const_mul_on {f : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hf : ∀ w ∈ V, DifferentiableAt ℝ f w) (ε : ℝ) {w : Fin 4 → ℝ} (hw : w ∈ V)
    (i : Fin 4) :
    coordDeriv i (fun u ↦ ε * f u) w = ε * coordDeriv i f w := by
  rw [coordDeriv_def, coordDeriv_def]
  have hd : HasDerivAt (fun t ↦ f (Function.update w i t))
      (fderiv ℝ f w (Pi.single i 1)) (w i) :=
    (hf w hw).hasFDerivAt.comp_hasDerivAt_of_eq (w i) (hasDerivAt_update_fin4' w i) (by simp)
  rw [hd.deriv, (hd.const_mul ε).deriv]

private theorem ricciScalarExpr_ricciFlatMetricCoeff (U : Opens CotangentE2) (ε : ℝ) (hε : ε ≠ 0)
    (c : Fin 6 → ℝ) (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0) (z : U) :
    ricciScalarExpr (openCoordExt U (ricciFlatMetricCoeff U ε c hdenom)) (cotangentToFin4 z.1) =
      ε⁻¹ * (24 * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5)) := by
  set V := cotangentToFin4 '' (U : Set CotangentE2)
  have hV_open : IsOpen V := isOpen_image_cotangentToFin4 U
  have hden_V : ∀ w ∈ V, ricciFlatDenom c w ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩; exact hdenom ⟨y, hy⟩
  have hcdD0 : ContDiffOn ℝ 2 (ricciFlatD c) V := contDiffOn_ricciFlatD c hden_V
  have hdiff0 : ∀ w ∈ V, DifferentiableAt ℝ (ricciFlatD c) w := fun w hw ↦
    ((hcdD0 w hw).contDiffAt (hV_open.mem_nhds hw)).differentiableAt two_ne_zero
  have hcd1 : ∀ i : Fin 4, ∀ w ∈ V, DifferentiableAt ℝ (coordDeriv i (ricciFlatD c)) w := by
    intro i w hw
    have hev : coordDeriv i (ricciFlatD c) =ᶠ[𝓝 w]
        fun u ↦ fderiv ℝ (ricciFlatD c) u (Pi.single i 1) := by
      filter_upwards [hV_open.mem_nhds hw] with u hu
      rw [coordDeriv_def]
      exact ((hdiff0 u hu).hasFDerivAt.comp_hasDerivAt_of_eq (u i)
        (hasDerivAt_update_fin4' u i) (by simp)).deriv
    have hcd_f : ContDiffOn ℝ 1 (fderiv ℝ (ricciFlatD c)) V := hcdD0.fderiv_of_isOpen hV_open le_rfl
    have hdiff_clm : DifferentiableAt ℝ (fun u ↦ fderiv ℝ (ricciFlatD c) u (Pi.single i 1)) w :=
      (((hcd_f w hw).contDiffAt (hV_open.mem_nhds hw)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (Pi.single i 1))
    exact hdiff_clm.congr_of_eventuallyEq hev
  set dF := openCoordExt U (ricciFlatMetricCoeff U ε c hdenom)
  have heq_on : ∀ w ∈ V, dF w = ε * ricciFlatD c w := by
    rintro _ ⟨y, hy, rfl⟩
    exact (openCoordExt_cotangentToFin4 U (ricciFlatMetricCoeff U ε c hdenom) ⟨y, hy⟩).trans rfl
  have h1 (i : Fin 4) {w : Fin 4 → ℝ} (hw : w ∈ V) :
      coordDeriv i dF w = ε * coordDeriv i (ricciFlatD c) w := by
    have hmem : ∀ᶠ t in 𝓝 (w i), Function.update w i t ∈ V :=
      (hasDerivAt_update_fin4' w i).continuousAt.preimage_mem_nhds
        (by simpa only [Function.update_eq_self] using hV_open.mem_nhds hw)
    have hcongr : coordDeriv i dF w = coordDeriv i (fun u ↦ ε * ricciFlatD c u) w := by
      rw [coordDeriv_def, coordDeriv_def]
      exact Filter.EventuallyEq.deriv_eq (hmem.mono fun t ht ↦ heq_on _ ht)
    rw [hcongr, coordDeriv_const_mul_on hdiff0 ε hw i]
  have h2 (i j : Fin 4) {w : Fin 4 → ℝ} (hw : w ∈ V) :
      coordDeriv j (coordDeriv i dF) w = ε * coordDeriv j (coordDeriv i (ricciFlatD c)) w := by
    have hmem : ∀ᶠ t in 𝓝 (w j), Function.update w j t ∈ V :=
      (hasDerivAt_update_fin4' w j).continuousAt.preimage_mem_nhds
        (by simpa only [Function.update_eq_self] using hV_open.mem_nhds hw)
    have hcongr : coordDeriv j (coordDeriv i dF) w =
        coordDeriv j (fun u ↦ ε * coordDeriv i (ricciFlatD c) u) w := by
      rw [coordDeriv_def, coordDeriv_def]
      exact Filter.EventuallyEq.deriv_eq (hmem.mono fun t ht ↦ h1 i ht)
    rw [hcongr, coordDeriv_const_mul_on (hcd1 i) ε hw j]
  have hwz : cotangentToFin4 z.1 ∈ V := ⟨z.1, z.2, rfl⟩
  have hdFw : dF (cotangentToFin4 z.1) = ε * ricciFlatD c (cotangentToFin4 z.1) := heq_on _ hwz
  have hD0_ne : ricciFlatD c (cotangentToFin4 z.1) ≠ 0 := by
    rw [ricciFlatD_def]; exact inv_ne_zero (pow_ne_zero 2 (hdenom z))
  have hsc := ricciScalarExpr_ricciFlatD_eq (hdenom z)
  rw [ricciScalarExpr_def] at hsc ⊢
  rw [hdFw, h1 0 hwz, h1 1 hwz, h1 2 hwz, h1 3 hwz, h2 0 2 hwz, h2 1 3 hwz, ← hsc]
  field_simp [hε, hD0_ne]

/-- **Scalar curvature of `ricciFlatLRMetric`**: at every `z : U`, the Levi-Civita scalar curvature
of `ricciFlatLRMetric U ε hε c hdenom E` equals
`-24 * ε⁻¹ * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5)`. -/
theorem scalarCurvature_ricciFlatLRMetric (U : Opens CotangentE2) (ε : ℝ) (hε : ε ≠ 0)
    (c : Fin 6 → ℝ) (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0)
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) :
    (ricciFlatLRMetric U ε hε c hdenom E).scalarCurvature
        (ricciFlatLRMetric U ε hε c hdenom E).leviCivitaConnection z =
      -24 * ε⁻¹ * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5) := by
  have hmeq : ricciFlatLRMetric U ε hε c hdenom E =
      lychaginRubtsovOpenMetric U 0 0 0 (ricciFlatMetricCoeff U ε c hdenom) E (fun w ↦ by
        rw [ricciFlatMetricCoeff_apply, ricciFlatD_def]
        exact mul_ne_zero hε (inv_ne_zero (pow_ne_zero 2 (hdenom w)))) := rfl
  rw [hmeq, (scalarCurvature_lychaginRubtsovOpenMetric_zeroABC U (ricciFlatMetricCoeff U ε c hdenom)
    E _ z).2, ricciScalarExpr_ricciFlatMetricCoeff U ε hε c hdenom z]
  ring

/-- **Corollary 2.3.1 scalar curvature identity (`ε = 1`)**: for `D = L⁻²`, the Levi-Civita scalar
curvature of `ricciFlatLRMetric U 1 one_ne_zero c hdenom E` equals
`-24 * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5)`. -/
theorem scalarCurvature_ricciFlatLRMetric_one (U : Opens CotangentE2) (c : Fin 6 → ℝ)
    (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0)
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) :
    (ricciFlatLRMetric U 1 one_ne_zero c hdenom E).scalarCurvature
        (ricciFlatLRMetric U 1 one_ne_zero c hdenom E).leviCivitaConnection z =
      -24 * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5) := by
  rw [scalarCurvature_ricciFlatLRMetric U 1 one_ne_zero c hdenom E z, inv_one, mul_one]

/-- **Corollary 2.3.1 scalar-flatness equivalence**: at every `z : U`, the Levi-Civita scalar
curvature of `ricciFlatLRMetric U ε hε c hdenom E` vanishes iff `ricciFlatParamCond c`. -/
theorem scalarCurvature_ricciFlatLRMetric_eq_zero_iff (U : Opens CotangentE2) (ε : ℝ) (hε : ε ≠ 0)
    (c : Fin 6 → ℝ) (hdenom : ∀ z : U, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0)
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), U; ℝ⟯) (z : U) :
    (ricciFlatLRMetric U ε hε c hdenom E).scalarCurvature
        (ricciFlatLRMetric U ε hε c hdenom E).leviCivitaConnection z = 0 ↔
      ricciFlatParamCond c := by
  rw [scalarCurvature_ricciFlatLRMetric U ε hε c hdenom E z, mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num) (inv_ne_zero hε)), ricciFlatParamCond_iff]

/-- **Non-constant Ricci-flat $(2, 2)$ metric witness**: on `posOrthantCotangentE2`, the parameter
`c = ![1, 1, 1, 0, 1, 1]` satisfies `ricciFlatParamCond c`, yields a smooth nondegenerate
signature `(2, 2)` metric `g` with `ricciTensor = 0` and `scalarCurvature = 0` everywhere, and takes
distinct metric values at two concrete points of `posOrthantCotangentE2`. -/
theorem exists_nonconst_ricciFlat_lychaginRubtsovOpenMetric :
    let c : Fin 6 → ℝ := ![1, 1, 1, 0, 1, 1]
    have hdenom : ∀ z : posOrthantCotangentE2, ricciFlatDenom c (cotangentToFin4 z.1) ≠ 0 := by
      intro z
      have hge : 1 ≤ ricciFlatDenom c (cotangentToFin4 z.1) := by
        rw [ricciFlatDenom_def]
        have hz0 : 0 < cotangentToFin4 z.1 0 := z.2 0
        have hz1 : 0 < cotangentToFin4 z.1 1 := z.2 1
        have hz2 : 0 < cotangentToFin4 z.1 2 := z.2 2
        have hz3 : 0 < cotangentToFin4 z.1 3 := z.2 3
        have h02 : 0 < cotangentToFin4 z.1 0 * cotangentToFin4 z.1 2 := mul_pos hz0 hz2
        have h13 : 0 < cotangentToFin4 z.1 1 * cotangentToFin4 z.1 3 := mul_pos hz1 hz3
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      linarith
    let g := ricciFlatLRMetric posOrthantCotangentE2 1 one_ne_zero c hdenom 0
    ricciFlatParamCond c ∧
      (∀ z : posOrthantCotangentE2,
        let Q := (g z).toBilinForm.toQuadraticMap
        Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2) ∧
      (∀ z : posOrthantCotangentE2, g.leviCivitaConnection.ricciTensor z = 0) ∧
      (∀ z : posOrthantCotangentE2, g.scalarCurvature g.leviCivitaConnection z = 0) ∧
      ∃ z₀ z₁ : posOrthantCotangentE2,
        g z₀ (darbouxOpenBasis posOrthantCotangentE2 z₀ 0)
            (darbouxOpenBasis posOrthantCotangentE2 z₀ 2) ≠
          g z₁ (darbouxOpenBasis posOrthantCotangentE2 z₁ 0)
            (darbouxOpenBasis posOrthantCotangentE2 z₁ 2) := by
  intro c hdenom g
  have hc : ricciFlatParamCond c := by simp [ricciFlatParamCond_iff, c]
  have hsig : ∀ z : posOrthantCotangentE2,
      let Q := (g z).toBilinForm.toQuadraticMap
      Q.Nondegenerate ∧ sigPos Q = 2 ∧ sigNeg Q = 2 := fun z ↦
    signature_lychaginRubtsovOpenMetric posOrthantCotangentE2 _ _ _ _ _ _ z
  have hricci : ∀ z : posOrthantCotangentE2, g.leviCivitaConnection.ricciTensor z = 0 := by
    have hg : g = lychaginRubtsovOpenMetric posOrthantCotangentE2 0 0 0
        (ricciFlatMetricCoeff posOrthantCotangentE2 1 c hdenom) 0 fun z ↦ by
          rw [ricciFlatMetricCoeff_apply, ricciFlatD_def]
          exact mul_ne_zero one_ne_zero (inv_ne_zero (pow_ne_zero 2 (hdenom z))) := rfl
    rw [hg, ricciFlat_lychaginRubtsovOpenMetric_iff posOrthantCotangentE2
      isPreconnected_posOrthantCotangentE2
      ⟨cotangentFromFin4 ![1, 1, 1, 1], by
        intro i; rw [cotangentToFin4_fromFin4]; fin_cases i <;> norm_num⟩
      (ricciFlatMetricCoeff posOrthantCotangentE2 1 c hdenom) 0 _]
    exact ⟨1, Or.inl rfl, c, hc, fun z ↦ ⟨hdenom z, rfl⟩⟩
  have hscal : ∀ z : posOrthantCotangentE2, g.scalarCurvature g.leviCivitaConnection z = 0 :=
    fun z ↦ (scalarCurvature_ricciFlatLRMetric_eq_zero_iff posOrthantCotangentE2 1 one_ne_zero c
      hdenom 0 z).mpr hc
  let z₀ : posOrthantCotangentE2 :=
    ⟨cotangentFromFin4 ![1, 1, 1, 1], fun i ↦ by
      rw [cotangentToFin4_fromFin4]; fin_cases i <;> norm_num⟩
  let z₁ : posOrthantCotangentE2 :=
    ⟨cotangentFromFin4 ![2, 1, 1, 1], fun i ↦ by
      rw [cotangentToFin4_fromFin4]; fin_cases i <;> norm_num⟩
  have hne : g z₀ (darbouxOpenBasis posOrthantCotangentE2 z₀ 0)
        (darbouxOpenBasis posOrthantCotangentE2 z₀ 2) ≠
      g z₁ (darbouxOpenBasis posOrthantCotangentE2 z₁ 0)
        (darbouxOpenBasis posOrthantCotangentE2 z₁ 2) := by
    dsimp only [g]
    rw [ricciFlatLRMetric_darboux02, ricciFlatLRMetric_darboux02]
    simp only [one_mul, ricciFlatD_def, z₀, z₁, cotangentToFin4_fromFin4, ricciFlatDenom_def,
      c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hc, hsig, hricci, hscal, z₀, z₁, hne⟩

/-- Common non-degeneracy open subset of `CotangentE2` where both `ricciFlatDenom c₁` and
`ricciFlatDenom c₂` do not vanish. -/
def ricciFlatCommonOpen (c₁ c₂ : Fin 6 → ℝ) : Opens CotangentE2 :=
  ⟨{z : CotangentE2 | ricciFlatDenom c₁ (cotangentToFin4 z) ≠ 0 ∧
      ricciFlatDenom c₂ (cotangentToFin4 z) ≠ 0},
    ((isOpen_ne.preimage (contMDiff_ricciFlatDenom_comp c₁).continuous).inter
      (isOpen_ne.preimage (contMDiff_ricciFlatDenom_comp c₂).continuous))⟩

@[simp]
theorem mem_ricciFlatCommonOpen_iff (c₁ c₂ : Fin 6 → ℝ) (z : CotangentE2) :
    z ∈ ricciFlatCommonOpen c₁ c₂ ↔
      ricciFlatDenom c₁ (cotangentToFin4 z) ≠ 0 ∧ ricciFlatDenom c₂ (cotangentToFin4 z) ≠ 0 :=
  Iff.rfl

private theorem ricciFlatDenom_add (c₁ c₂ : Fin 6 → ℝ) (w : Fin 4 → ℝ) :
    ricciFlatDenom (c₁ + c₂) w = ricciFlatDenom c₁ w + ricciFlatDenom c₂ w := by
  simp only [ricciFlatDenom_def, Pi.add_apply]; ring

private theorem ricciFlatDenom_sub (c₁ c₂ : Fin 6 → ℝ) (w : Fin 4 → ℝ) :
    ricciFlatDenom (c₁ - c₂) w = ricciFlatDenom c₁ w - ricciFlatDenom c₂ w := by
  simp only [ricciFlatDenom_def, Pi.sub_apply]; ring

private theorem ricciFlatDenom_smul (a : ℝ) (c : Fin 6 → ℝ) (w : Fin 4 → ℝ) :
    ricciFlatDenom (a • c) w = a * ricciFlatDenom c w := by
  simp only [ricciFlatDenom_def, Pi.smul_apply, smul_eq_mul]; ring

private theorem exists_ricciFlatDenom_ne_zero {c : Fin 6 → ℝ} (hc : c ≠ 0) :
    ∃ w : Fin 4 → ℝ, ricciFlatDenom c w ≠ 0 := by
  by_contra h
  push Not at h
  apply hc
  have h0 : c 0 = 0 := by simpa [ricciFlatDenom_def] using h 0
  have h1 : c 1 = 0 := by simpa [ricciFlatDenom_def, h0] using h ![1, 0, 0, 0]
  have h2 : c 2 = 0 := by simpa [ricciFlatDenom_def, h0] using h ![0, 1, 0, 0]
  have h3 : c 3 = 0 := by simpa [ricciFlatDenom_def, h0] using h ![0, 0, 1, 0]
  have h4 : c 4 = 0 := by simpa [ricciFlatDenom_def, h0] using h ![0, 0, 0, 1]
  have h5 : c 5 = 0 := by simpa [ricciFlatDenom_def, h0, h1, h3] using h ![1, 0, 1, 0]
  ext i; fin_cases i <;> assumption

private theorem quad_roots_card_le_two {a b d : ℝ} (hq : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0)
    (S : Finset ℝ) (hS : ∀ t ∈ S, a + b * t + d * t ^ 2 = 0) : S.card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < S.card := Nat.lt_of_not_ge hgt
  obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  set S₁ := S.erase t₁
  have hsub₁ : S₁ ⊆ S := Finset.erase_subset t₁ S
  have hnot₁ : t₁ ∉ S₁ := Finset.notMem_erase t₁ S
  have hcard₁ : S₁.card = S.card - 1 := Finset.card_erase_of_mem ht₁
  have hpos₁ : 0 < S₁.card := by omega
  obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp hpos₁
  have ht₂_S : t₂ ∈ S := hsub₁ ht₂
  have hne₁₂ : t₂ ≠ t₁ := fun heq ↦ hnot₁ (heq ▸ ht₂)
  set S₂ := S₁.erase t₂
  have hpos₂ : 0 < S₂.card := by rw [Finset.card_erase_of_mem ht₂]; omega
  obtain ⟨t₃, ht₃⟩ := Finset.card_pos.mp hpos₂
  have ht₃_S : t₃ ∈ S := hsub₁ (Finset.erase_subset t₂ S₁ ht₃)
  have hne₂₃ : t₃ ≠ t₂ := fun heq ↦ by subst heq; exact Finset.notMem_erase t₃ S₁ ht₃
  have hne₁₃ : t₃ ≠ t₁ := fun heq ↦ hnot₁ (heq ▸ Finset.erase_subset t₂ S₁ ht₃)
  have e₁ := hS t₁ ht₁
  have e₂ := hS t₂ ht₂_S
  have e₃ := hS t₃ ht₃_S
  have hd12 : (t₂ - t₁) * (b + d * (t₂ + t₁)) = 0 := by linear_combination e₂ - e₁
  have hd13 : (t₃ - t₁) * (b + d * (t₃ + t₁)) = 0 := by linear_combination e₃ - e₁
  have hb12 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr hne₁₂)
  have hb13 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hne₁₃)
  have hd_eq : d * (t₃ - t₂) = 0 := by linear_combination hb13 - hb12
  have hd0 : d = 0 := (mul_eq_zero.mp hd_eq).resolve_right (sub_ne_zero.mpr hne₂₃)
  have hb0 : b = 0 := by linear_combination hb12 - (t₂ + t₁) * hd0
  have ha0 : a = 0 := by linear_combination e₁ - t₁ * hb0 - t₁ ^ 2 * hd0
  rcases hq with h | h | h <;> exact h (by assumption)

private theorem exists_common_ricciFlatDenom_ne_zero {c₁ c₂ : Fin 6 → ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∃ w : Fin 4 → ℝ, ricciFlatDenom c₁ w ≠ 0 ∧ ricciFlatDenom c₂ w ≠ 0 := by
  obtain ⟨w₁, hw₁⟩ := exists_ricciFlatDenom_ne_zero hc₁
  obtain ⟨w₂, hw₂⟩ := exists_ricciFlatDenom_ne_zero hc₂
  let γ (t : ℝ) : Fin 4 → ℝ := (1 - t) • w₁ + t • w₂
  have hpoly (c : Fin 6 → ℝ) : ∃ a b d : ℝ,
      (∀ t : ℝ, ricciFlatDenom c (γ t) = a + b * t + d * t ^ 2) ∧
      (ricciFlatDenom c (γ 0) ≠ 0 ∨ ricciFlatDenom c (γ 1) ≠ 0 → a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) := by
    let p := ricciFlatDenom c w₁
    let q := ricciFlatDenom c w₂
    let d := c 5 * ((w₂ 0 - w₁ 0) * (w₂ 2 - w₁ 2) + (w₂ 1 - w₁ 1) * (w₂ 3 - w₁ 3))
    let b := q - p - d
    refine ⟨p, b, d, fun t ↦ ?_, fun hne ↦ ?_⟩
    · simp only [p, q, b, d, γ, ricciFlatDenom_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · by_contra hall
      push Not at hall
      rcases hne with h0 | h1
      · apply h0; simp only [p, q, b, d, γ, ricciFlatDenom_def, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hall ⊢; linear_combination hall.1
      · apply h1; simp only [p, q, b, d, γ, ricciFlatDenom_def, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hall ⊢; linear_combination hall.1 + hall.2.1 + hall.2.2
  obtain ⟨a₁, b₁, d₁, hp₁, hnz₁⟩ := hpoly c₁
  obtain ⟨a₂, b₂, d₂, hp₂, hnz₂⟩ := hpoly c₂
  have hγ0 : γ 0 = w₁ := by ext i; simp [γ]
  have hγ1 : γ 1 = w₂ := by ext i; simp [γ]
  have hq₁ := hnz₁ (Or.inl (hγ0 ▸ hw₁))
  have hq₂ := hnz₂ (Or.inr (hγ1 ▸ hw₂))
  let S : Finset ℝ := {0, 1, 2, 3, 4}
  have hScard : S.card = 5 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  by_contra hnone
  push Not at hnone
  let S₁ := S.filter fun t ↦ ricciFlatDenom c₁ (γ t) = 0
  let S₂ := S.filter fun t ↦ ricciFlatDenom c₂ (γ t) = 0
  have hcov : S ⊆ S₁ ∪ S₂ := by
    intro t ht
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : ricciFlatDenom c₁ (γ t) = 0
    · exact Or.inl ⟨ht, h1⟩
    · exact Or.inr ⟨ht, hnone (γ t) h1⟩
  have hle1 : S₁.card ≤ 2 := quad_roots_card_le_two hq₁ S₁ fun t ht ↦ by
    rw [← hp₁ t]; exact (Finset.mem_filter.mp ht).2
  have hle2 : S₂.card ≤ 2 := quad_roots_card_le_two hq₂ S₂ fun t ht ↦ by
    rw [← hp₂ t]; exact (Finset.mem_filter.mp ht).2
  have hle := Finset.card_le_card hcov |>.trans (Finset.card_union_le S₁ S₂)
  omega

/-- For any two nonzero `c₁ c₂ : Fin 6 → ℝ`, the common non-degeneracy domain
`ricciFlatCommonOpen c₁ c₂` is nonempty. -/
theorem nonempty_ricciFlatCommonOpen {c₁ c₂ : Fin 6 → ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (ricciFlatCommonOpen c₁ c₂ : Set CotangentE2).Nonempty := by
  obtain ⟨w, hw₁, hw₂⟩ := exists_common_ricciFlatDenom_ne_zero hc₁ hc₂
  refine ⟨cotangentFromFin4 w, ?_⟩
  rw [SetLike.mem_coe, mem_ricciFlatCommonOpen_iff, cotangentToFin4_fromFin4]
  exact ⟨hw₁, hw₂⟩

private theorem ricciFlatDenom_eq_zero_of_open_nonempty {c : Fin 6 → ℝ} {W : Set (Fin 4 → ℝ)}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hzero : ∀ w ∈ W, ricciFlatDenom c w = 0) :
    c = 0 := by
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have h1 (i : Fin 4) : ∀ w ∈ W, coordDeriv i (ricciFlatDenom c) w = 0 := by
    intro w hw
    have hmem : ∀ᶠ t in 𝓝 (w i), Function.update w i t ∈ W :=
      (hasDerivAt_update_fin4' w i).continuousAt.preimage_mem_nhds
        (by simpa only [Function.update_eq_self] using hW_open.mem_nhds hw)
    rw [coordDeriv_def]
    have hev : (fun t ↦ ricciFlatDenom c (Function.update w i t)) =ᶠ[𝓝 (w i)] fun _ ↦ 0 :=
      hmem.mono fun t ht ↦ hzero _ ht
    rw [hev.deriv_eq, deriv_const]
  have hc5 : c 5 = 0 := by
    have hmem : ∀ᶠ t in 𝓝 (w₀ 2), Function.update w₀ 2 t ∈ W :=
      (hasDerivAt_update_fin4' w₀ 2).continuousAt.preimage_mem_nhds
        (by simpa only [Function.update_eq_self] using hW_open.mem_nhds hw₀)
    have hcd0 : ∀ w ∈ W, coordDeriv 0 (ricciFlatDenom c) w = c 1 + c 5 * w 2 := by
      intro w _
      rw [coordDeriv_def]
      have heq : (fun t ↦ ricciFlatDenom c (Function.update w 0 t)) =
          fun t ↦ (c 0 + c 2 * w 1 + c 3 * w 2 + c 4 * w 3 + c 5 * (w 1 * w 3)) +
            (c 1 + c 5 * w 2) * t := by
        funext t; simp [ricciFlatDenom_def]; ring
      rw [heq]; simp
    have hev : (fun t ↦ coordDeriv 0 (ricciFlatDenom c) (Function.update w₀ 2 t)) =ᶠ[𝓝 (w₀ 2)]
        fun _ ↦ 0 := hmem.mono fun t ht ↦ h1 0 _ ht
    have h2 : deriv (fun t ↦ c 1 + c 5 * t) (w₀ 2) = 0 := by
      have hev' : (fun t ↦ c 1 + c 5 * t) =ᶠ[𝓝 (w₀ 2)] fun _ ↦ 0 := by
        filter_upwards [hmem, hev] with t ht h0
        simpa [hcd0 _ ht] using h0
      rw [hev'.deriv_eq, deriv_const]
    simpa using h2
  have hc_lin (i : Fin 4) : coordDeriv i (ricciFlatDenom c) w₀ = 0 := h1 i w₀ hw₀
  have hc1 : c 1 = 0 := by
    have h := hc_lin 0
    rw [coordDeriv_def] at h
    have heq : (fun t ↦ ricciFlatDenom c (Function.update w₀ 0 t)) =
        fun t ↦ (c 0 + c 2 * w₀ 1 + c 3 * w₀ 2 + c 4 * w₀ 3) + c 1 * t := by
      funext t; simp [ricciFlatDenom_def, hc5]; ring
    rw [heq] at h; simpa using h
  have hc2 : c 2 = 0 := by
    have h := hc_lin 1
    rw [coordDeriv_def] at h
    have heq : (fun t ↦ ricciFlatDenom c (Function.update w₀ 1 t)) =
        fun t ↦ (c 0 + c 1 * w₀ 0 + c 3 * w₀ 2 + c 4 * w₀ 3) + c 2 * t := by
      funext t; simp [ricciFlatDenom_def, hc5]; ring
    rw [heq] at h; simpa using h
  have hc3 : c 3 = 0 := by
    have h := hc_lin 2
    rw [coordDeriv_def] at h
    have heq : (fun t ↦ ricciFlatDenom c (Function.update w₀ 2 t)) =
        fun t ↦ (c 0 + c 1 * w₀ 0 + c 2 * w₀ 1 + c 4 * w₀ 3) + c 3 * t := by
      funext t; simp [ricciFlatDenom_def, hc5]; ring
    rw [heq] at h; simpa using h
  have hc4 : c 4 = 0 := by
    have h := hc_lin 3
    rw [coordDeriv_def] at h
    have heq : (fun t ↦ ricciFlatDenom c (Function.update w₀ 3 t)) =
        fun t ↦ (c 0 + c 1 * w₀ 0 + c 2 * w₀ 1 + c 3 * w₀ 2) + c 4 * t := by
      funext t; simp [ricciFlatDenom_def, hc5]
    rw [heq] at h; simpa using h
  have hc0 : c 0 = 0 := by
    have h := hzero w₀ hw₀
    simpa [ricciFlatDenom_def, hc1, hc2, hc3, hc4, hc5] using h
  ext i; fin_cases i <;> assumption

private theorem continuous_ricciFlatDenom (c : Fin 6 → ℝ) : Continuous (ricciFlatDenom c) := by
  have hfun : ricciFlatDenom c = fun w : Fin 4 → ℝ ↦
      c 0 + c 1 * w 0 + c 2 * w 1 + c 3 * w 2 + c 4 * w 3 + c 5 * (w 0 * w 2 + w 1 * w 3) :=
    funext fun w ↦ ricciFlatDenom_def c w
  rw [hfun]
  fun_prop

/-- **Corollary 2.3.1 metric homothety classification**: for nonzero `c₁, c₂ : Fin 6 → ℝ`, the
induced Ricci-flat Lychagin-Rubtsov metrics on `U = ricciFlatCommonOpen c₁ c₂` are positively
homothetic (`∃ r > 0, g(c₂) = r • g(c₁)`) if and only if
`Projectivization.mk ℝ c₁ hc₁ = Projectivization.mk ℝ c₂ hc₂`. -/
theorem ricciFlatLRMetric_homothety_iff_projEq {c₁ c₂ : Fin 6 → ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (E₁ E₂ : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), ricciFlatCommonOpen c₁ c₂; ℝ⟯) :
    let U := ricciFlatCommonOpen c₁ c₂
    let h₁ : ∀ z : U, ricciFlatDenom c₁ (cotangentToFin4 z.1) ≠ 0 :=
      fun z ↦ ((mem_ricciFlatCommonOpen_iff c₁ c₂ z.1).mp z.2).1
    let h₂ : ∀ z : U, ricciFlatDenom c₂ (cotangentToFin4 z.1) ≠ 0 :=
      fun z ↦ ((mem_ricciFlatCommonOpen_iff c₁ c₂ z.1).mp z.2).2
    (∃ r > 0, ∀ (z : U) (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z),
      ricciFlatLRMetric U 1 one_ne_zero c₂ h₂ E₂ z u v =
        r * ricciFlatLRMetric U 1 one_ne_zero c₁ h₁ E₁ z u v) ↔
      Projectivization.mk ℝ c₁ hc₁ = Projectivization.mk ℝ c₂ hc₂ := by
  intro U h₁ h₂
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr_pos, hhom⟩
    let V := cotangentToFin4 '' (U : Set CotangentE2)
    have hV_open : IsOpen V := isOpen_image_cotangentToFin4 U
    have hV_ne : V.Nonempty := (nonempty_ricciFlatCommonOpen hc₁ hc₂).image cotangentToFin4
    have hsq_eq : ∀ w ∈ V,
        (ricciFlatDenom c₁ w) ^ 2 = r * (ricciFlatDenom c₂ w) ^ 2 := by
      rintro _ ⟨z, hz, rfl⟩
      let zu : U := ⟨z, hz⟩
      have h02 := hhom zu (darbouxOpenBasis U zu 0) (darbouxOpenBasis U zu 2)
      have hL := ricciFlatLRMetric_darboux02 U 1 one_ne_zero c₂ h₂ E₂ zu
      have hR := ricciFlatLRMetric_darboux02 U 1 one_ne_zero c₁ h₁ E₁ zu
      have h02' : 1 * ricciFlatD c₂ (cotangentToFin4 zu.1) =
          r * (1 * ricciFlatD c₁ (cotangentToFin4 zu.1)) :=
        hL.symm.trans (h02.trans (congrArg (r * ·) hR))
      simp only [one_mul, ricciFlatD_def, zu] at h02'
      have hz' := (mem_ricciFlatCommonOpen_iff c₁ c₂ z).mp hz
      have hden₁ : (ricciFlatDenom c₁ (cotangentToFin4 z)) ^ 2 ≠ 0 := pow_ne_zero 2 hz'.1
      have hden₂ : (ricciFlatDenom c₂ (cotangentToFin4 z)) ^ 2 ≠ 0 := pow_ne_zero 2 hz'.2
      have hdiv : 1 / (ricciFlatDenom c₂ (cotangentToFin4 z)) ^ 2 =
          r / (ricciFlatDenom c₁ (cotangentToFin4 z)) ^ 2 := by
        simpa [div_eq_mul_inv] using h02'
      have hmul := (div_eq_div_iff hden₂ hden₁).mp hdiv
      linarith
    let s := Real.sqrt r
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
    have hprod : ∀ w ∈ V,
        ricciFlatDenom (c₁ - s • c₂) w * ricciFlatDenom (c₁ + s • c₂) w = 0 := by
      intro w hw
      rw [ricciFlatDenom_sub, ricciFlatDenom_add, ricciFlatDenom_smul]
      have hsq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
      linear_combination hsq_eq w hw - (ricciFlatDenom c₂ w) ^ 2 * hsq
    by_cases hneg_all : ∀ w ∈ V, ricciFlatDenom (c₁ - s • c₂) w = 0
    · have h0 := ricciFlatDenom_eq_zero_of_open_nonempty hV_open hV_ne hneg_all
      refine ⟨Units.mk0 s hs_pos.ne', ?_⟩
      ext i; exact sub_eq_zero.mp (congrFun h0 i) |>.symm
    · push Not at hneg_all
      obtain ⟨w₁, hw₁, hw₁_ne⟩ := hneg_all
      let W := V ∩ {w | ricciFlatDenom (c₁ - s • c₂) w ≠ 0}
      have hW_open : IsOpen W :=
        hV_open.inter (isOpen_ne.preimage (continuous_ricciFlatDenom (c₁ - s • c₂)))
      have hW_ne : W.Nonempty := ⟨w₁, hw₁, hw₁_ne⟩
      have hpos_all : ∀ w ∈ W, ricciFlatDenom (c₁ + s • c₂) w = 0 := fun w hw ↦
        (mul_eq_zero.mp (hprod w hw.1)).resolve_left hw.2
      have h0 := ricciFlatDenom_eq_zero_of_open_nonempty hW_open hW_ne hpos_all
      refine ⟨Units.mk0 (-s) (neg_ne_zero.mpr hs_pos.ne'), ?_⟩
      ext i
      have hi : c₁ i + s * c₂ i = 0 := congrFun h0 i
      simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
      linarith
  · rintro ⟨a, ha⟩
    refine ⟨(a : ℝ) ^ 2, sq_pos_of_ne_zero a.ne_zero, fun z u v ↦ ?_⟩
    have hL := ricciFlatLRMetric_apply U 1 one_ne_zero c₂ h₂ E₂ z u v
    have hR := ricciFlatLRMetric_apply U 1 one_ne_zero c₁ h₁ E₁ z u v
    refine hL.trans (Eq.trans ?_ (congrArg ((a : ℝ) ^ 2 * ·) hR.symm))
    have hden : ricciFlatDenom c₁ (cotangentToFin4 z.1) =
        (a : ℝ) * ricciFlatDenom c₂ (cotangentToFin4 z.1) := by
      rw [← ha, Units.smul_def, ricciFlatDenom_smul]
    have hz₂ : ricciFlatDenom c₂ (cotangentToFin4 z.1) ≠ 0 := h₂ z
    have hD : ricciFlatD c₂ (cotangentToFin4 z.1) =
        (a : ℝ) ^ 2 * ricciFlatD c₁ (cotangentToFin4 z.1) := by
      rw [ricciFlatD_def, ricciFlatD_def, hden, mul_pow, mul_inv]
      field_simp [a.ne_zero, hz₂]
    rw [hD]; ring

/-- **Exact metric equality criterion**: for nonzero `c₁, c₂ : Fin 6 → ℝ`, the metrics
`ricciFlatLRMetric (ricciFlatCommonOpen c₁ c₂) 1 ... c₁` and `... c₂` are equal everywhere on
`ricciFlatCommonOpen c₁ c₂` if and only if `c₁ = c₂ ∨ c₁ = -c₂`. -/
theorem ricciFlatLRMetric_eq_iff_eq_or_eq_neg {c₁ c₂ : Fin 6 → ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (E₁ E₂ : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), ricciFlatCommonOpen c₁ c₂; ℝ⟯) :
    let U := ricciFlatCommonOpen c₁ c₂
    let h₁ : ∀ z : U, ricciFlatDenom c₁ (cotangentToFin4 z.1) ≠ 0 :=
      fun z ↦ ((mem_ricciFlatCommonOpen_iff c₁ c₂ z.1).mp z.2).1
    let h₂ : ∀ z : U, ricciFlatDenom c₂ (cotangentToFin4 z.1) ≠ 0 :=
      fun z ↦ ((mem_ricciFlatCommonOpen_iff c₁ c₂ z.1).mp z.2).2
    (∀ (z : U) (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z),
      ricciFlatLRMetric U 1 one_ne_zero c₂ h₂ E₂ z u v =
        ricciFlatLRMetric U 1 one_ne_zero c₁ h₁ E₁ z u v) ↔
      c₁ = c₂ ∨ c₁ = -c₂ := by
  intro U h₁ h₂
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hproj : Projectivization.mk ℝ c₁ hc₁ = Projectivization.mk ℝ c₂ hc₂ :=
      (ricciFlatLRMetric_homothety_iff_projEq hc₁ hc₂ E₁ E₂).mp
        ⟨1, one_pos, fun z u v ↦ by simpa using heq z u v⟩
    rw [Projectivization.mk_eq_mk_iff] at hproj
    obtain ⟨a, ha⟩ := hproj
    obtain ⟨z₀, hz₀⟩ := nonempty_ricciFlatCommonOpen hc₁ hc₂
    let zu : U := ⟨z₀, hz₀⟩
    have h02 := heq zu (darbouxOpenBasis U zu 0) (darbouxOpenBasis U zu 2)
    have hL := ricciFlatLRMetric_darboux02 U 1 one_ne_zero c₂ h₂ E₂ zu
    have hR := ricciFlatLRMetric_darboux02 U 1 one_ne_zero c₁ h₁ E₁ zu
    have h02' : 1 * ricciFlatD c₂ (cotangentToFin4 zu.1) =
        1 * ricciFlatD c₁ (cotangentToFin4 zu.1) := hL.symm.trans (h02.trans hR)
    simp only [one_mul, ricciFlatD_def, zu] at h02'
    have hden₁ : ricciFlatDenom c₁ (cotangentToFin4 z₀) =
        (a : ℝ) * ricciFlatDenom c₂ (cotangentToFin4 z₀) := by
      rw [← ha, Units.smul_def, ricciFlatDenom_smul]
    have hz₀₂ : ricciFlatDenom c₂ (cotangentToFin4 z₀) ≠ 0 :=
      ((mem_ricciFlatCommonOpen_iff c₁ c₂ z₀).mp hz₀).2
    have hden₂ : (ricciFlatDenom c₂ (cotangentToFin4 z₀)) ^ 2 ≠ 0 := pow_ne_zero 2 hz₀₂
    rw [hden₁, mul_pow, inv_eq_iff_eq_inv, inv_inv] at h02'
    have ha2 : (a : ℝ) ^ 2 = 1 := by
      have hmul : ((a : ℝ) ^ 2 - 1) * (ricciFlatDenom c₂ (cotangentToFin4 z₀)) ^ 2 = 0 := by
        linear_combination -h02'
      have ha2' : (a : ℝ) ^ 2 - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hden₂
      linarith
    rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
    · left; rw [← ha, Units.smul_def, ha1, one_smul]
    · right; rw [← ha, Units.smul_def, ha1, neg_one_smul]
  · intro z u v
    have hL := ricciFlatLRMetric_apply U 1 one_ne_zero c₂ h₂ E₂ z u v
    have hR := ricciFlatLRMetric_apply U 1 one_ne_zero c₁ h₁ E₁ z u v
    refine hL.trans (Eq.trans ?_ hR.symm)
    have hD : ricciFlatD c₂ (cotangentToFin4 z.1) = ricciFlatD c₁ (cotangentToFin4 z.1) := by
      rcases h with rfl | rfl
      · rfl
      · rw [ricciFlatD_def, ricciFlatD_def]
        congr 1
        simp only [ricciFlatDenom_def, Pi.neg_apply]
        ring
    rw [hD]

/-- Nonzero parameter tuples in `ℝ⁶` satisfying the Plücker-type Ricci-flatness equation
`c₂ c₄ + c₃ c₅ - c₁ c₆ = 0`. -/
def RicciFlatLRParam : Type := {c : Fin 6 → ℝ // c ≠ 0 ∧ ricciFlatParamCond c}

/-- Positive-homothety equivalence relation on `RicciFlatLRParam`: two parameters are equivalent
when their induced Ricci-flat Lychagin-Rubtsov metrics on `ricciFlatCommonOpen c₁.1 c₂.1` agree up
to a positive constant scalar factor. -/
def ricciFlatHomothetySetoid : Setoid RicciFlatLRParam where
  r c₁ c₂ := ∃ r > 0,
    ∀ (z : ricciFlatCommonOpen c₁.1 c₂.1)
      (u v : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) z),
      ricciFlatLRMetric (ricciFlatCommonOpen c₁.1 c₂.1) 1 one_ne_zero c₂.1
          (fun z ↦ ((mem_ricciFlatCommonOpen_iff c₁.1 c₂.1 z.1).mp z.2).2) 0 z u v =
        r * ricciFlatLRMetric (ricciFlatCommonOpen c₁.1 c₂.1) 1 one_ne_zero c₁.1
          (fun z ↦ ((mem_ricciFlatCommonOpen_iff c₁.1 c₂.1 z.1).mp z.2).1) 0 z u v
  iseqv :=
    ⟨fun c ↦ ⟨1, one_pos, fun z u v ↦ by simp⟩,
     fun {c₁ c₂} h ↦ by
       have hp := (ricciFlatLRMetric_homothety_iff_projEq c₁.2.1 c₂.2.1 0 0).mp h
       exact (ricciFlatLRMetric_homothety_iff_projEq c₂.2.1 c₁.2.1 0 0).mpr hp.symm,
     fun {c₁ c₂ c₃} h₁₂ h₂₃ ↦ by
       have hp₁₂ := (ricciFlatLRMetric_homothety_iff_projEq c₁.2.1 c₂.2.1 0 0).mp h₁₂
       have hp₂₃ := (ricciFlatLRMetric_homothety_iff_projEq c₂.2.1 c₃.2.1 0 0).mp h₂₃
       exact (ricciFlatLRMetric_homothety_iff_projEq c₁.2.1 c₃.2.1 0 0).mpr (hp₁₂.trans hp₂₃)⟩

/-- **Corollary 2.3.1 metric-to-quadric bijection**: positive-homothety classes of the six-parameter
Ricci-flat Lychagin-Rubtsov metrics are in bijection with `ricciFlatParamQuadric ⊆ ℝP⁵`. -/
def ricciFlatLRFamilyEquivQuadric :
    Quotient ricciFlatHomothetySetoid ≃ ricciFlatParamQuadric where
  toFun := Quotient.lift
    (fun c ↦ ⟨Projectivization.mk ℝ c.1 c.2.1,
      (mem_ricciFlatParamQuadric_mk_iff c.2.1).mpr c.2.2⟩)
    (fun c₁ c₂ h ↦ Subtype.ext <|
      (ricciFlatLRMetric_homothety_iff_projEq c₁.2.1 c₂.2.1 0 0).mp h)
  invFun q := Quotient.mk ricciFlatHomothetySetoid
    ⟨q.1.rep, Projectivization.rep_ne_zero q.1, (mem_ricciFlatParamQuadric_iff.mp q.2)⟩
  left_inv q := by
    induction q using Quotient.ind with | _ c =>
    apply Quotient.sound
    exact (ricciFlatLRMetric_homothety_iff_projEq
      (Projectivization.rep_ne_zero (Projectivization.mk ℝ c.1 c.2.1)) c.2.1 0 0).mpr
      (Projectivization.mk_rep _)
  right_inv q := by
    ext1; dsimp only; exact Projectivization.mk_rep q.1

/-- **Corollary 2.3.1 metric-to-Grassmannian bijection**: positive-homothety classes of the
six-parameter Ricci-flat Lychagin-Rubtsov metrics are in bijection with `Gr(2, ℝ⁴)`. -/
def ricciFlatLRFamilyEquivGrassmannian :
    Quotient ricciFlatHomothetySetoid ≃ Grassmannian ℝ 2 (Fin 4 → ℝ) :=
  ricciFlatLRFamilyEquivQuadric.trans pluckerGrassmannianToRicciQuadricEquiv.symm

/-! ### 3. Section 3.2.2 Deformed Hessian Koszul Forms, Kähler Metric, and Witness -/

/-- Determinant preservation for Hessian deformations:
`det G^*_α = det Hess(f + ε g)`. -/
theorem pullbackLRMatrix_hessianDeform_det_eq (ε : ℝ) (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) (x : E2) :
    (pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap f
        x).det =
      (hessianMatrix2D (f + ε • g) x).det := by
  rw [(pullbackLRMatrix_hessianDeform_eq ε f g x).2]

/-- **Section 3.2.2 metric equality**: the smooth pullback pseudo-Riemannian metric
`pullbackLRMetric` for a Hessian deformation `(hessianDeformA ε g, hessianDeformB ε g,
hessianDeformC ε g, halfMap, E)` coincides as a `ContMDiffNondegenerateMetric` on `V` with
`hessianPullbackMetric V (f + ε • g)`. -/
theorem pullbackLRMetric_hessianDeform_eq_hessianPullbackMetric (V : Opens E2) (ε : ℝ)
    (E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D (f + ε • g) x.1).det ≠ 0)
    (hdet_def : ∀ x : V,
      (pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g)
        (hessianDeformC ε g) halfMap f x.1).det ≠ 0 := fun x ↦ by
      rw [pullbackLRMatrix_hessianDeform_det_eq]; exact hdet x) :
    pullbackLRMetric V (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E
        f hdet_def =
      hessianPullbackMetric V (f + ε • g) hdet := by
  have hhalf : halfMap = halfCoeff := by ext z; simp [halfMap_apply, halfCoeff_apply]
  ext x u w
  rw [pullbackLRMetric_apply, pullbackLRBilin_hessianDeform_eq ε E E f g x.1, hhalf,
    ← hessianPullbackMetric_apply_eq_pullbackLRBilin V E (f + ε • g) hdet x u w]

/-- Under `SatisfiesMongeAmpereEq` for a Hessian deformation
`α = maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E`,
the deformed Hessian determinant equals `4 * pfaffian finrank_e2 α (dfSection f x)`. -/
theorem det_hessianDeform_eq_four_mul_pfaffian (ε : ℝ)
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hMA : SatisfiesMongeAmpereEq
      (maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E) f)
    (x : E2) :
    (hessianMatrix2D (f + ε • g) x).det =
      4 * pfaffian finrank_e2
        (maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E)
        (dfSection f x) := by
  rw [← pullbackLRMatrix_hessianDeform_det_eq, det_pullbackLRMatrix_of_satisfiesMA hMA x]

private theorem fderiv_log_abs_det_hessianDeform_eq_pfaffian {V : Opens E2} (ε : ℝ)
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    {f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯}
    (hdet : ∀ x : V, (hessianMatrix2D (f + ε • g) x.1).det ≠ 0)
    (hMA : SatisfiesMongeAmpereEq
      (maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E) f)
    (i : Fin 2) {w : E2} (hw : w ∈ (V : Set E2)) :
    let α := maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E
    fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D (f + ε • g) y).det|) w (e2Basis i) =
      fderiv ℝ (fun y ↦ Real.log |pfaffian finrank_e2 α (dfSection f y)|) w (e2Basis i) := by
  intro α
  have hev : (fun y : E2 ↦ Real.log |(hessianMatrix2D (f + ε • g) y).det|) =ᶠ[𝓝 w]
      fun y ↦ Real.log 4 + Real.log |pfaffian finrank_e2 α (dfSection f y)| := by
    filter_upwards [V.isOpen.mem_nhds hw] with y hy
    have hdet_y := hdet ⟨y, hy⟩
    have hrel := det_hessianDeform_eq_four_mul_pfaffian ε hMA y
    have hpf_y : pfaffian finrank_e2 α (dfSection f y) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hrel; exact hdet_y hrel
    rw [hrel, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
      Real.log_mul (by norm_num) (abs_ne_zero.mpr hpf_y)]
  rw [hev.fderiv_eq]
  have hpf_cd : ContDiff ℝ ∞ (fun y : E2 ↦ pfaffian finrank_e2 α (dfSection f y)) := by
    have hfun : (fun y : E2 ↦ pfaffian finrank_e2 α (dfSection f y)) =
        fun y ↦ -((hessianDeformB ε g) (dfSection f y)) ^ 2 +
          (hessianDeformA ε g) (dfSection f y) * (hessianDeformC ε g) (dfSection f y) -
          halfMap (dfSection f y) * E (dfSection f y) := by
      funext y; simp [α, pfaffian_maTwoForm, pfaffianExpr_def]
    rw [hfun]
    have hA : ContDiff ℝ ∞ (fun y ↦ (hessianDeformA ε g) (dfSection f y)) :=
      contMDiff_iff_contDiff.mp ((hessianDeformA ε g).contMDiff.comp (contMDiff_dfSection f))
    have hB : ContDiff ℝ ∞ (fun y ↦ (hessianDeformB ε g) (dfSection f y)) :=
      contMDiff_iff_contDiff.mp ((hessianDeformB ε g).contMDiff.comp (contMDiff_dfSection f))
    have hC : ContDiff ℝ ∞ (fun y ↦ (hessianDeformC ε g) (dfSection f y)) :=
      contMDiff_iff_contDiff.mp ((hessianDeformC ε g).contMDiff.comp (contMDiff_dfSection f))
    have hD : ContDiff ℝ ∞ (fun y ↦ halfMap (dfSection f y)) :=
      contMDiff_iff_contDiff.mp (halfMap.contMDiff.comp (contMDiff_dfSection f))
    have hE : ContDiff ℝ ∞ (fun y ↦ E (dfSection f y)) :=
      contMDiff_iff_contDiff.mp (E.contMDiff.comp (contMDiff_dfSection f))
    exact ((hB.pow 2).neg.add (hA.mul hC)).sub (hD.mul hE)
  have hrelw := det_hessianDeform_eq_four_mul_pfaffian ε hMA w
  have hpf_w : pfaffian finrank_e2 α (dfSection f w) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrelw; exact hdet ⟨w, hw⟩ hrelw
  have hdiff : DifferentiableAt ℝ (fun y ↦ Real.log |pfaffian finrank_e2 α (dfSection f y)|) w := by
    rw [show (fun y ↦ Real.log |pfaffian finrank_e2 α (dfSection f y)|) =
      fun y ↦ Real.log (pfaffian finrank_e2 α (dfSection f y)) from funext fun y ↦ Real.log_abs _]
    exact ((hpf_cd.differentiable (by simp) w).hasFDerivAt.log hpf_w).differentiableAt
  rw [(hdiff.hasFDerivAt.const_add (Real.log 4)).fderiv]

/-- **Section 3.2.2 first Koszul form (general Pfaffian formula)**: for a deformed Hessian metric
`pullbackLRMetric V (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E f`
whose potential `f` solves `(df)^* α = 0`, the first Koszul form equals
`a_i(x) = (1 / 2) ∂_i (log |Pf(α) ∘ df|)(x)`. -/
theorem firstKoszulForm_hessianDeform_eq_half_fderiv_log_abs_pfaffian (V : Opens E2) (ε : ℝ)
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D (f + ε • g) x.1).det ≠ 0)
    (hdet_def : ∀ x : V,
      (pullbackLRMatrix (hessianDeformA ε g) (hessianDeformB ε g)
        (hessianDeformC ε g) halfMap f x.1).det ≠ 0 := fun x ↦ by
      rw [pullbackLRMatrix_hessianDeform_det_eq]; exact hdet x)
    (hMA : SatisfiesMongeAmpereEq
      (maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E) f)
    (i : Fin 2) (x : V) :
    let α := maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E
    (∑ k : Fin 2, TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E2) e2Basis.toBasis
        (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x)
        (pullbackLRMetric V (hessianDeformA ε g) (hessianDeformB ε g)
          (hessianDeformC ε g) halfMap E f hdet_def).leviCivitaConnection k i k x) =
      (1 / 2 : ℝ) *
        fderiv ℝ (fun y ↦ Real.log |pfaffian finrank_e2 α (dfSection f y)|) x.1 (e2Basis i) := by
  intro α
  rw [pullbackLRMetric_hessianDeform_eq_hessianPullbackMetric V ε E f g hdet hdet_def,
    ← firstKoszulForm_def, firstKoszulForm_eq_half_fderiv_log_abs_det,
    fderiv_log_abs_det_hessianDeform_eq_pfaffian ε hdet hMA i x.2]

/-- **Section 3.2.2 second Koszul form (general Pfaffian formula)**: for a deformed Hessian metric
whose potential `f` solves `(df)^* α = 0`,
`b_{ij}(x) = (1 / 2) ∂_j ∂_i (log |Pf(α) ∘ df|)(x)`. -/
theorem secondKoszulForm_hessianDeform_eq_half_fderiv_log_abs_pfaffian (V : Opens E2) (ε : ℝ)
    {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D (f + ε • g) x.1).det ≠ 0)
    (hMA : SatisfiesMongeAmpereEq
      (maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E) f)
    (i j : Fin 2) (x : V) :
    let α := maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E
    secondKoszulForm V (f + ε • g) hdet i j x =
      (1 / 2 : ℝ) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ Real.log |pfaffian finrank_e2 α (dfSection f y)|)
          z (e2Basis i)) x.1 (e2Basis j) := by
  intro α
  rw [secondKoszulForm_eq_half_fderiv_log_abs_det]
  congr 1
  have hev : (fun z ↦ fderiv ℝ (fun y ↦ Real.log |(hessianMatrix2D (f + ε • g) y).det|)
        z (e2Basis i)) =ᶠ[𝓝 x.1]
      fun z ↦ fderiv ℝ (fun y ↦ Real.log |pfaffian finrank_e2 α (dfSection f y)|) z (e2Basis i) :=
    Filter.eventually_of_mem (V.isOpen.mem_nhds x.2) fun z hz ↦
      fderiv_log_abs_det_hessianDeform_eq_pfaffian ε hdet hMA i hz
  exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (e2Basis j)) hev.fderiv_eq

/-- **Section 3.2.2 Shima Kähler holomorphic Ricci formula**: for a deformed Hessian metric
`hessianPullbackMetric V (f + ε • g) hdet = pullbackLRMetric ...` solving `(df)^* α = 0`, the
tangent-bundle Kähler metric `shimaTangentMetric V (f + ε • g) hdet` has closed fundamental form
`dω^T = 0`, integrable `J`, and holomorphic `(1, 1)` Ricci tensor
`R^T_{i\bar{j}}(p) = -(1/4) ∂_j ∂_i (log |Pf(α) ∘ df|)(π(p))`. -/
theorem shimaHolomorphicRicci_hessianDeform_eq_pfaffian (V : Opens E2)
    (ε : ℝ) {E : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯}
    (f g : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯)
    (hdet : ∀ x : V, (hessianMatrix2D (f + ε • g) x.1).det ≠ 0)
    (hMA : SatisfiesMongeAmpereEq
      (maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E) f)
    (i j : Fin 2) (p : shimaTangentOpen V) :
    let α := maTwoForm (hessianDeformA ε g) (hessianDeformB ε g) (hessianDeformC ε g) halfMap E
    (shimaFundamentalForm V (f + ε • g) hdet).IsClosed ∧
      (shimaComplexStructure V).nijenhuis = 0 ∧
      shimaHolomorphicRicci V (f + ε • g) hdet i j p =
        ((-(1 / 4 : ℝ) * fderiv ℝ (fun z ↦ fderiv ℝ
          (fun y ↦ Real.log |pfaffian finrank_e2 α (dfSection f y)|) z (e2Basis i))
          (shimaProj V p).1 (e2Basis j)) : ℂ) := by
  refine ⟨shimaFundamentalForm_isClosed V (f + ε • g) hdet,
    shimaComplexStructure_nijenhuis_eq_zero V, ?_⟩
  rw [shimaHolomorphicRicci_eq_neg_half_secondKoszulForm,
    secondKoszulForm_hessianDeform_eq_half_fderiv_log_abs_pfaffian V ε f g hdet hMA]
  push_cast; ring

/-- Smooth Monge-Ampère coefficient `E(x, y, p, q) = -((3/2) x² + (3/2) y² + (9/2) x² y²)` for the
deformed quartic Hessian witness `f(x, y) = (x⁴ + y⁴) / 4`, `g(x, y) = (x² + y²) / 2`, `ε = 1`. -/
def deformedQuarticCoeffE : C^∞⟮𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ), CotangentE2; ℝ⟯ :=
  ⟨fun z ↦ -((3 / 2 : ℝ) * (coordX z) ^ 2 + (3 / 2 : ℝ) * (coordY z) ^ 2 +
      (9 / 2 : ℝ) * (coordX z) ^ 2 * (coordY z) ^ 2),
    (((contMDiff_const.mul (contMDiff_coordX.pow 2)).add
      (contMDiff_const.mul (contMDiff_coordY.pow 2))).add
      ((contMDiff_const.mul (contMDiff_coordX.pow 2)).mul (contMDiff_coordY.pow 2))).neg⟩

@[simp]
theorem deformedQuarticCoeffE_apply (z : CotangentE2) :
    deformedQuarticCoeffE z =
      -((3 / 2 : ℝ) * (coordXBase z.proj) ^ 2 + (3 / 2 : ℝ) * (coordYBase z.proj) ^ 2 +
        (9 / 2 : ℝ) * (coordXBase z.proj) ^ 2 * (coordYBase z.proj) ^ 2) := by
  simp [deformedQuarticCoeffE, coordX_apply, coordY_apply, coordXBase_apply, coordYBase_apply]

private theorem quartic_plus_halfNormSq_hessian (z : E2) :
    hessianMatrix2D (quarticPotential + (1 : ℝ) • halfNormSqMap) z =
      Matrix.diagonal ![3 * coordXBase z ^ 2 + 1, 3 * coordYBase z ^ 2 + 1] := by
  have hqf : ∀ y : E2, fderiv ℝ (quarticPotential : E2 → ℝ) y =
      (coordXBase y ^ 3) • coordXBase + (coordYBase y ^ 3) • coordYBase := fun y ↦ by
    have hfun : (quarticPotential : E2 → ℝ) =
        fun w ↦ (coordXBase w ^ 4 + coordYBase w ^ 4) / 4 := funext quarticPotential_apply
    have hhas : HasFDerivAt (quarticPotential : E2 → ℝ)
        ((1 / 4 : ℝ) • ((4 * coordXBase y ^ 3) • coordXBase +
          (4 * coordYBase y ^ 3) • coordYBase)) y := by
      rw [hfun]
      have h4 : (fun w ↦ (coordXBase w ^ 4 + coordYBase w ^ 4) / 4) =
          fun w ↦ (1 / 4 : ℝ) * (coordXBase w ^ 4 + coordYBase w ^ 4) := funext fun w ↦ by ring
      rw [h4]
      simpa [show (4 : ℕ) - 1 = 3 by rfl] using
        ((coordXBase.hasFDerivAt.pow 4).add (coordYBase.hasFDerivAt.pow 4)).const_mul (1 / 4 : ℝ)
    rw [hhas.fderiv]
    ext v; simp [coordXBase_apply, coordYBase_apply]; ring
  have hhf : ∀ y : E2, fderiv ℝ (halfNormSqMap : E2 → ℝ) y =
      (coordXBase y) • coordXBase + (coordYBase y) • coordYBase := fun y ↦ by
    have hfun : (halfNormSqMap : E2 → ℝ) =
        fun w ↦ (1 / 2 : ℝ) * (coordXBase w ^ 2 + coordYBase w ^ 2) := funext fun w ↦ by
      rw [halfNormSqMap_apply, coordXBase_apply, coordYBase_apply]; ring
    have hhas : HasFDerivAt (halfNormSqMap : E2 → ℝ)
        ((1 / 2 : ℝ) • ((2 * coordXBase y) • coordXBase + (2 * coordYBase y) • coordYBase)) y := by
      rw [hfun]
      simpa [pow_one] using
        (((coordXBase.hasFDerivAt.pow 2).add (coordYBase.hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ))
    rw [hhas.fderiv]
    ext v; simp [coordXBase_apply, coordYBase_apply]; ring
  have hf : ∀ y : E2,
      fderiv ℝ ((quarticPotential + (1 : ℝ) • halfNormSqMap : C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) : E2 → ℝ) y =
        (coordXBase y ^ 3 + coordXBase y) • coordXBase +
          (coordYBase y ^ 3 + coordYBase y) • coordYBase := fun y ↦ by
    have h1 := ((contMDiff_iff_contDiff.mp quarticPotential.contMDiff).differentiable (by simp) y)
    have h2 := ((contMDiff_iff_contDiff.mp halfNormSqMap.contMDiff).differentiable (by simp) y)
    change fderiv ℝ ((quarticPotential : E2 → ℝ) + (1 : ℝ) • (halfNormSqMap : E2 → ℝ)) y = _
    rw [fderiv_add h1 (h2.const_smul 1), fderiv_const_smul h2, one_smul, hqf y, hhf y]
    ext v; simp [coordXBase_apply, coordYBase_apply]; ring
  have h0 : (fun y ↦ fderiv ℝ ((quarticPotential + (1 : ℝ) • halfNormSqMap :
      C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) : E2 → ℝ) y (e2Basis 0)) =
      fun y ↦ coordXBase y ^ 3 + coordXBase y := funext fun y ↦ by
    rw [hf y]; simp [coordXBase_apply, coordYBase_apply]
  have h1 : (fun y ↦ fderiv ℝ ((quarticPotential + (1 : ℝ) • halfNormSqMap :
      C^∞⟮𝓘(ℝ, E2), E2; ℝ⟯) : E2 → ℝ) y (e2Basis 1)) =
      fun y ↦ coordYBase y ^ 3 + coordYBase y := funext fun y ↦ by
    rw [hf y]; simp [coordXBase_apply, coordYBase_apply]
  have hd0 : HasFDerivAt (fun w ↦ coordXBase w ^ 3 + coordXBase w)
      ((3 * coordXBase z ^ 2 + 1) • coordXBase) z := by
    have hp := (coordXBase.hasFDerivAt (x := z)).pow 3
    convert hp.add (coordXBase.hasFDerivAt (x := z)) using 1
    ext v; simp; ring
  have hd1 : HasFDerivAt (fun w ↦ coordYBase w ^ 3 + coordYBase w)
      ((3 * coordYBase z ^ 2 + 1) • coordYBase) z := by
    have hp := (coordYBase.hasFDerivAt (x := z)).pow 3
    convert hp.add (coordYBase.hasFDerivAt (x := z)) using 1
    ext v; simp; ring
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [hessianMatrix2D_apply, h0, hd0.fderiv]; simp [coordXBase_apply]
  · rw [hessianMatrix2D_apply, h1, hd1.fderiv]; simp [coordYBase_apply]
  · rw [hessianMatrix2D_apply, h0, hd0.fderiv]; simp [coordXBase_apply]
  · rw [hessianMatrix2D_apply, h1, hd1.fderiv]; simp [coordYBase_apply]

/-- **Joint non-vacuity witness for Section 3.2.2 deformed Hessian Koszul & Kähler structures**:
with `f = quarticPotential`, `g = halfNormSqMap`, `ε = 1`, and `E = deformedQuarticCoeffE`,
`(df)^* α = 0` holds globally, `Hess(f + g)` is strictly positive definite everywhere on
`posQuadrantE2`, `pullbackLRMetric = hessianPullbackMetric`, `shimaTangentMetric` forms a closed
compatible Riemannian Kähler symplectic pair `(ω^T, J)`, and at `p₀ = ((1, 1), (0, 0))` the second
Koszul form is `b_{00}(1, 1) = -3 / 8` and the holomorphic Ricci tensor is
`R^T_{0\bar{0}}(p₀) = 3 / 16 ≠ 0`. -/
theorem deformedHessian_shimaKahler_witness :
    let f := quarticPotential
    let g := halfNormSqMap
    let A := hessianDeformA 1 g
    let B := hessianDeformB 1 g
    let C := hessianDeformC 1 g
    let α := maTwoForm A B C halfMap deformedQuarticCoeffE
    let hpos : ∀ x : posQuadrantE2, (hessianMatrix2D (f + (1 : ℝ) • g) x.1).PosDef := fun x ↦ by
      rw [quartic_plus_halfNormSq_hessian, Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity
    let hdet : ∀ x : posQuadrantE2, (hessianMatrix2D (f + (1 : ℝ) • g) x.1).det ≠ 0 :=
      fun x ↦ (hpos x).det_pos.ne'
    let hdet_def : ∀ x : posQuadrantE2,
        (pullbackLRMatrix A B C halfMap f x.1).det ≠ 0 := fun x ↦ by
      rw [pullbackLRMatrix_hessianDeform_det_eq]; exact hdet x
    let p₀ : shimaTangentOpen posQuadrantE2 :=
      ⟨(e2Basis 0 + e2Basis 1, 0), by
        simp [mem_shimaTangentOpen_iff, mem_posQuadrantE2_iff, coordXBase_apply, coordYBase_apply]⟩
    SatisfiesMongeAmpereEq α f ∧
      IsNonDegenerateMA α (pfaffian finrank_e2 α) ∧
      pullbackLRMetric posQuadrantE2 A B C halfMap deformedQuarticCoeffE f hdet_def =
        hessianPullbackMetric posQuadrantE2 (f + (1 : ℝ) • g) hdet ∧
      (shimaFundamentalForm posQuadrantE2 (f + (1 : ℝ) • g) hdet).IsClosed ∧
      (shimaFundamentalForm posQuadrantE2 (f + (1 : ℝ) • g) hdet).Compatible
        (shimaComplexStructure posQuadrantE2) ∧
      (shimaComplexStructure posQuadrantE2).nijenhuis = 0 ∧
      secondKoszulForm posQuadrantE2 (f + (1 : ℝ) • g) hdet 0 0
        (shimaProj posQuadrantE2 p₀) = -(3 / 8 : ℝ) ∧
      shimaHolomorphicRicci posQuadrantE2 (f + (1 : ℝ) • g) hdet 0 0 p₀ = (3 / 16 : ℂ) ∧
      shimaHolomorphicRicci posQuadrantE2 (f + (1 : ℝ) • g) hdet 0 0 p₀ ≠ 0 := by
  intro f g A B C α hpos hdet hdet_def p₀
  have hderiv_g (y : E2) :
      fderiv ℝ (g : E2 → ℝ) y = (coordXBase y) • coordXBase + (coordYBase y) • coordYBase := by
    have hfun : (g : E2 → ℝ) =
        fun w ↦ (1 / 2 : ℝ) * (coordXBase w ^ 2 + coordYBase w ^ 2) := funext fun w ↦ by
      rw [show g w = halfNormSqMap w from rfl, halfNormSqMap_apply, coordXBase_apply,
        coordYBase_apply]
      ring
    have hhas : HasFDerivAt (g : E2 → ℝ)
        ((1 / 2 : ℝ) • ((2 * coordXBase y) • coordXBase + (2 * coordYBase y) • coordYBase)) y := by
      rw [hfun]
      simpa [pow_one] using
        (((coordXBase.hasFDerivAt.pow 2).add (coordYBase.hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ))
    rw [hhas.fderiv]
    ext v; simp [coordXBase_apply, coordYBase_apply]; ring
  have hpg : ∀ y : E2, partialXX g y = 1 ∧ partialXY g y = 0 ∧ partialYY g y = 1 := fun y ↦ by
    have h0 : (fun w ↦ fderiv ℝ (g : E2 → ℝ) w (e2Basis 0)) = coordXBase := funext fun w ↦ by
      rw [hderiv_g w]; simp [coordXBase_apply, coordYBase_apply]
    have h1 : (fun w ↦ fderiv ℝ (g : E2 → ℝ) w (e2Basis 1)) = coordYBase := funext fun w ↦ by
      rw [hderiv_g w]; simp [coordXBase_apply, coordYBase_apply]
    simp [partialXX_def, partialXY_def, partialYY_def, h0, h1, coordXBase.fderiv, coordYBase.fderiv]
  have hderiv_f (y : E2) :
      fderiv ℝ (f : E2 → ℝ) y =
        (coordXBase y ^ 3) • coordXBase + (coordYBase y ^ 3) • coordYBase := by
    have hfun : (f : E2 → ℝ) =
        fun w ↦ (1 / 4 : ℝ) * (coordXBase w ^ 4 + coordYBase w ^ 4) := funext fun w ↦ by
      rw [show f w = quarticPotential w from rfl, quarticPotential_apply]; ring
    have hhas : HasFDerivAt (f : E2 → ℝ)
        ((1 / 4 : ℝ) • ((4 * coordXBase y ^ 3) • coordXBase +
          (4 * coordYBase y ^ 3) • coordYBase)) y := by
      rw [hfun]
      simpa [show (4 : ℕ) - 1 = 3 by rfl] using
        ((coordXBase.hasFDerivAt.pow 4).add (coordYBase.hasFDerivAt.pow 4)).const_mul (1 / 4 : ℝ)
    rw [hhas.fderiv]
    ext v; simp [coordXBase_apply, coordYBase_apply]; ring
  have hpf_deriv (y : E2) :
      partialXX f y = 3 * coordXBase y ^ 2 ∧ partialXY f y = 0 ∧
        partialYY f y = 3 * coordYBase y ^ 2 := by
    have h0 : (fun w ↦ fderiv ℝ (f : E2 → ℝ) w (e2Basis 0)) = fun w ↦ coordXBase w ^ 3 :=
      funext fun w ↦ by rw [hderiv_f w]; simp [coordXBase_apply, coordYBase_apply]
    have h1 : (fun w ↦ fderiv ℝ (f : E2 → ℝ) w (e2Basis 1)) = fun w ↦ coordYBase w ^ 3 :=
      funext fun w ↦ by rw [hderiv_f w]; simp [coordXBase_apply, coordYBase_apply]
    have hd0 : HasFDerivAt (fun w ↦ coordXBase w ^ 3) ((3 * coordXBase y ^ 2) • coordXBase) y := by
      simpa [show (3 : ℕ) - 1 = 2 by rfl] using coordXBase.hasFDerivAt.pow 3
    have hd1 : HasFDerivAt (fun w ↦ coordYBase w ^ 3) ((3 * coordYBase y ^ 2) • coordYBase) y := by
      simpa [show (3 : ℕ) - 1 = 2 by rfl] using coordYBase.hasFDerivAt.pow 3
    refine ⟨?_, ?_, ?_⟩
    · rw [partialXX_def, h0, hd0.fderiv]; simp [coordXBase_apply]
    · rw [partialXY_def, h0, hd0.fderiv]; simp [coordXBase_apply]
    · rw [partialYY_def, h1, hd1.fderiv]; simp [coordYBase_apply]
  have hA (z : CotangentE2) : A z = 1 / 2 := by
    simp only [A, hessianDeformA_apply, (hpg z.proj).2.2]; norm_num
  have hB (z : CotangentE2) : B z = 0 := by
    simp only [B, hessianDeformB_apply, (hpg z.proj).2.1]; norm_num
  have hC (z : CotangentE2) : C z = 1 / 2 := by
    simp only [C, hessianDeformC_apply, (hpg z.proj).1]; norm_num
  have hMA : SatisfiesMongeAmpereEq α f := by
    rw [satisfiesMongeAmpereEq_maTwoForm_iff]
    intro y
    obtain ⟨hxx, hxy, hyy⟩ := hpf_deriv y
    rw [hA, hB, hC, halfMap_apply, deformedQuarticCoeffE_apply, dfSection_proj, hxx, hxy, hyy]
    ring
  have hND : IsNonDegenerateMA α (pfaffian finrank_e2 α) := by
    rw [pfaffian_maTwoForm, isNonDegenerateMA_maTwoForm_iff]
    intro z
    rw [hA, hB, hC, halfMap_apply, deformedQuarticCoeffE_apply]
    have hge : 0 < (1 / 4 : ℝ) * (1 + 3 * coordXBase z.proj ^ 2) *
        (1 + 3 * coordYBase z.proj ^ 2) := by positivity
    linarith
  have hpb : pullbackLRMetric posQuadrantE2 A B C halfMap deformedQuarticCoeffE f hdet_def =
      hessianPullbackMetric posQuadrantE2 (f + (1 : ℝ) • g) hdet :=
    pullbackLRMetric_hessianDeform_eq_hessianPullbackMetric posQuadrantE2 1
      deformedQuarticCoeffE f g hdet hdet_def
  have hdet_eq (y : E2) : (hessianMatrix2D (f + (1 : ℝ) • g) y).det =
      (3 * coordXBase y ^ 2 + 1) * (3 * coordYBase y ^ 2 + 1) := by
    rw [quartic_plus_halfNormSq_hessian, Matrix.det_diagonal]; simp [Fin.prod_univ_two]
  have hb00 : secondKoszulForm posQuadrantE2 (f + (1 : ℝ) • g) hdet 0 0
      (shimaProj posQuadrantE2 p₀) = -(3 / 8 : ℝ) := by
    rw [secondKoszulForm_eq_half_fderiv_log_abs_det]
    let x₀ : E2 := (shimaProj posQuadrantE2 p₀).1
    have hx₀ : x₀.ofLp 0 = 1 := by simp [x₀, p₀]
    have hev1 : (fun z : E2 ↦ fderiv ℝ
        (fun y ↦ Real.log |(hessianMatrix2D (f + (1 : ℝ) • g) y).det|) z (e2Basis 0)) =
        fun z ↦ (6 * coordXBase z) * (3 * coordXBase z ^ 2 + 1)⁻¹ := by
      funext z
      have hx_pos : 0 < 3 * coordXBase z ^ 2 + 1 := by positivity
      have hy_pos : 0 < 3 * coordYBase z ^ 2 + 1 := by positivity
      have hlog : (fun y : E2 ↦ Real.log |(hessianMatrix2D (f + (1 : ℝ) • g) y).det|) =
          (fun y ↦ Real.log (3 * coordXBase y ^ 2 + 1)) +
            fun y ↦ Real.log (3 * coordYBase y ^ 2 + 1) := by
        funext y
        have hpx : 0 < 3 * coordXBase y ^ 2 + 1 := by positivity
        have hpy : 0 < 3 * coordYBase y ^ 2 + 1 := by positivity
        rw [hdet_eq y, abs_of_pos (mul_pos hpx hpy), Real.log_mul hpx.ne' hpy.ne']
        rfl
      have hdx : HasFDerivAt (fun w ↦ 3 * coordXBase w ^ 2 + 1)
          ((6 * coordXBase z) • coordXBase) z := by
        have hp := ((coordXBase.hasFDerivAt (x := z)).pow 2).const_mul (3 : ℝ)
        convert hp.add_const (1 : ℝ) using 1
        ext v; simp; ring
      have hdy : HasFDerivAt (fun w ↦ 3 * coordYBase w ^ 2 + 1)
          ((6 * coordYBase z) • coordYBase) z := by
        have hp := ((coordYBase.hasFDerivAt (x := z)).pow 2).const_mul (3 : ℝ)
        convert hp.add_const (1 : ℝ) using 1
        ext v; simp; ring
      rw [hlog, ((hdx.log hx_pos.ne').add (hdy.log hy_pos.ne')).fderiv]
      simp [coordXBase_apply, coordYBase_apply]; ring
    have hx₀_pos : 3 * coordXBase x₀ ^ 2 + 1 ≠ 0 := by positivity
    have hnum : HasFDerivAt (fun w ↦ 6 * coordXBase w) ((6 : ℝ) • coordXBase) x₀ := by
      simpa using (coordXBase.hasFDerivAt (x := x₀)).const_mul (6 : ℝ)
    have hden_f : HasFDerivAt (fun w ↦ 3 * coordXBase w ^ 2 + 1)
        ((6 * coordXBase x₀) • coordXBase) x₀ := by
      have hp := ((coordXBase.hasFDerivAt (x := x₀)).pow 2).const_mul (3 : ℝ)
      convert hp.add_const (1 : ℝ) using 1
      ext v; simp; ring
    have hinv := (hasFDerivAt_inv hx₀_pos).comp x₀ hden_f
    have hprod_eq : (fun z : E2 ↦ (6 * coordXBase z) * (3 * coordXBase z ^ 2 + 1)⁻¹) =
        (fun w ↦ 6 * coordXBase w) * ((fun t ↦ t⁻¹) ∘ fun w ↦ 3 * coordXBase w ^ 2 + 1) := rfl
    rw [hev1, hprod_eq, show (shimaProj posQuadrantE2 p₀).1 = x₀ from rfl, (hnum.mul hinv).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, coordXBase_apply, e2Basis_zero_ofLp,
      ↓reduceIte, hx₀]
    norm_num
  have hR00 : shimaHolomorphicRicci posQuadrantE2 (f + (1 : ℝ) • g) hdet 0 0 p₀ = (3 / 16 : ℂ) := by
    rw [shimaHolomorphicRicci_eq_neg_half_secondKoszulForm, hb00]
    norm_num
  refine ⟨hMA, hND, hpb,
    shimaFundamentalForm_isClosed posQuadrantE2 (f + (1 : ℝ) • g) hdet,
    shimaFundamentalForm_compatible_of_posDef posQuadrantE2 (f + (1 : ℝ) • g) hpos hdet,
    shimaComplexStructure_nijenhuis_eq_zero posQuadrantE2,
    hb00, hR00, ?_⟩
  rw [hR00]; norm_num

end

end Papers.arxiv_2305_03579
