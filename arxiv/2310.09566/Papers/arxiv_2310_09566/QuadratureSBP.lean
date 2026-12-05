module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing
public import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
public import Papers.arxiv_2310_09566.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Gauss–Lobatto Quadrature, Summation-By-Parts Matrices, and DG Equivalence (`arXiv:2310.09566v1`)

Formalizes the one-dimensional nodal discontinuous Galerkin (DG) spatial discretization
infrastructure of Bhoriya, Biswas, Kumar, and Chandrashekhar (`arXiv:2310.09566v1`,
`main.tex` lines 493–760, 915–918, 1231) under standard Lean
axioms:

- **1D Mesh, Reference Map, Broken Space, and Continuous Weak/Strong Equivalence**
  (lines 495–616):
  `Mesh1D`, `uniformMesh1D`, `cellRefMap`, `IsBrokenPoly1D`, `dgCellWeakForm1D`,
  `dgCellStrongForm1D`, `dgCellWeakForm1D_iff_strong`, `dgScalarCellWeakForm1D`,
  `dgScalarRefWeakForm1D`, `dgScalarCellWeakForm1D_iff_ref`, `dgCellWeakForm1D_single_iff_ref`.
- **Gauss–Lobatto Nodes, Weights, and Subcell Spacing** (, lines 574–592,
  1231): `gllNodes_table_k1`, `gllWeights_table_k1`, `gllNodes_table_k2`, `gllWeights_table_k2`,
  `gllNodes_table_k3`, `gllWeights_table_k3`, `gllSubcellStep`, `gllSubcellStep_pos`.
- **Lagrange Basis, Discrete Inner Product, Matrices `D, M, S, B`, SBP, and Compact Forms**
  (lines 618–760): `gllLagrangeBasis`, `gllNodalInterpPoly`, `gllDiscreteInner`, `dgMassMatrix`,
  `dgStiffnessMatrix`, `boundaryTau`, `dgBoundaryMatrix`, `dgMassMatrix_eq_diagonal`,
  `dgStiffnessMatrix_eq_mul`, `dgBoundaryMatrix_eq_sbpBoundaryOp`, `dg_sbp_identity`,
  `dg_row_sum`, `sum_dgStiffnessMatrix_col`, `boundaryFluxStar`, `dgCompactWeakForm1D`,
  `dgCompactStrongForm1D`, `dgCompactWeakForm1D_iff_strong`, `dgElementSystem1D`,
  `dgElementBlockStrong1D`, `dgElementSystem1D_iff_blocksRepaired`.
- **Physical-Cell FSBP Operator, `k`-th Order Volume Accuracy, and Consistent Entropy Flux**
  (lines 815–918): `gllCellNodes`, `gllCellWeights`, `gllCellDiffMatrix`,
  `isClosedGrid_gllCellNodes`, `isFSBPOperator_gllCell`, `fluxDiffRHS_gllCell_eq`,
  `gllVolumeFlux_accuracy_on_open`, `consistentEntropyFlux`, `consistentEntropyFlux_self`,
  `consistentEntropyFlux_symm`, `tadmor_left_eq_neg_consistentEntropyFlux`,
  `tadmor_right_eq_neg_consistentEntropyFlux`.

## Source correspondence & errata
- `main.tex` Section 3.1 (493–760), Theorem 1 proof (915–918), and
  Section 5 CFL subcell spacing (1231).
- In `\eqref{element_fluid}` (lines 751, 754), the blockwise strong-form summation uses the
  repaired nodal flux index `m` inside `\sum_m D_{jm} f^x_{\alpha, m}` and nodal source index `j`
  in `S_{\alpha, j}` so that `\eqref{element_fluid}` matches `\eqref{element_system}` blockwise.
-/

public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Polynomial Topology

/-! ### 1. 1D Mesh, Reference Map, Broken Space, and Continuous Weak/Strong Equivalence -/
section ContinuousDG

/-- Strictly increasing one-dimensional grid of `Nx` computational cells (`Nx + 1` vertices). -/
structure Mesh1D (Nx : ℕ) where
  /-- Ordered vertex coordinates `x_{1/2} < x_{3/2} < ... < x_{Nx + 1/2}`. -/
  grid : Fin (Nx + 1) → ℝ
  /-- Strict monotonicity of the mesh vertices. -/
  strictMono : StrictMono grid

/-- Left endpoint `x_{i - 1/2}` of cell `i` in `M`. -/
def Mesh1D.xLeft {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) : ℝ := M.grid i.castSucc
theorem Mesh1D.xLeft_def {Nx : ℕ} (M : Mesh1D Nx) : M.xLeft = fun i ↦ M.grid i.castSucc := by rfl
@[simp, grind =] theorem Mesh1D.xLeft_apply {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) :
    M.xLeft i = M.grid i.castSucc := by rfl

/-- Right endpoint `x_{i + 1/2}` of cell `i` in `M`. -/
def Mesh1D.xRight {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) : ℝ := M.grid i.succ
theorem Mesh1D.xRight_def {Nx : ℕ} (M : Mesh1D Nx) : M.xRight = fun i ↦ M.grid i.succ := by rfl
@[simp, grind =] theorem Mesh1D.xRight_apply {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) :
    M.xRight i = M.grid i.succ := by rfl

/-- Spatial step size `Δx_i = x_{i + 1/2} - x_{i - 1/2}` of cell `i` in `M`. -/
def Mesh1D.cellStep {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) : ℝ := M.xRight i - M.xLeft i
theorem Mesh1D.cellStep_def {Nx : ℕ} (M : Mesh1D Nx) :
    M.cellStep = fun i ↦ M.xRight i - M.xLeft i := by rfl
@[simp, grind =] theorem Mesh1D.cellStep_apply {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) :
    M.cellStep i = M.xRight i - M.xLeft i := by rfl

/-- In every cell `i`, the left endpoint strictly precedes the right endpoint. -/
theorem Mesh1D.xLeft_lt_xRight {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) :
    M.xLeft i < M.xRight i := by
  rw [Mesh1D.xLeft_apply, Mesh1D.xRight_apply]; exact M.strictMono Fin.castSucc_lt_succ

/-- Every cell width `M.cellStep i` is strictly positive. -/
theorem Mesh1D.cellStep_pos {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) : 0 < M.cellStep i := by
  rw [Mesh1D.cellStep_apply]; exact sub_pos.mpr (M.xLeft_lt_xRight i)

/-- Shared-interface identity between cell `i` and cell `i + 1`. -/
theorem Mesh1D.xRight_eq_xLeft_succ {Nx : ℕ} (M : Mesh1D Nx) (i : Fin Nx) (hi : i.1 + 1 < Nx) :
    M.xRight i = M.xLeft ⟨i.1 + 1, hi⟩ := by
  simp only [Mesh1D.xRight_apply, Mesh1D.xLeft_apply]; exact congrArg M.grid (Fin.ext rfl)

/-- Uniform 1D mesh with left boundary `xMin` and positive cell width `Δx`. -/
def uniformMesh1D (Nx : ℕ) (xMin Δx : ℝ) (hΔx : 0 < Δx) : Mesh1D Nx where
  grid j := xMin + (j.1 : ℝ) * Δx
  strictMono _ _ h := by
    dsimp; linarith [mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr h) hΔx]

theorem uniformMesh1D_def (Nx : ℕ) (xMin Δx : ℝ) (hΔx : 0 < Δx) :
    (uniformMesh1D Nx xMin Δx hΔx).grid = fun j ↦ xMin + (j.1 : ℝ) * Δx := by rfl
@[simp, grind =] theorem uniformMesh1D_grid_apply (Nx : ℕ) (xMin Δx : ℝ) (hΔx : 0 < Δx)
    (j : Fin (Nx + 1)) : (uniformMesh1D Nx xMin Δx hΔx).grid j = xMin + (j.1 : ℝ) * Δx := by rfl
theorem uniformMesh1D_cellStep (Nx : ℕ) (xMin Δx : ℝ) (hΔx : 0 < Δx) (i : Fin Nx) :
    (uniformMesh1D Nx xMin Δx hΔx).cellStep i = Δx := by
  simp only [Mesh1D.cellStep_apply, Mesh1D.xRight_apply, Mesh1D.xLeft_apply,
    uniformMesh1D_grid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- Affine reference-to-physical cell mapping `ξ ↦ (xL + xR) / 2 + ((xR - xL) / 2) * ξ`. -/
noncomputable def cellRefMap (xL xR ξ : ℝ) : ℝ := (xL + xR) / 2 + ((xR - xL) / 2) * ξ
theorem cellRefMap_def (xL xR : ℝ) :
    cellRefMap xL xR = fun ξ ↦ (xL + xR) / 2 + ((xR - xL) / 2) * ξ := by rfl
@[simp, grind =] theorem cellRefMap_apply (xL xR ξ : ℝ) :
    cellRefMap xL xR ξ = (xL + xR) / 2 + ((xR - xL) / 2) * ξ := by rfl

/-- `cellRefMap` coincides with `DiscontinuousGalerkin.affineFromRef`. -/
theorem cellRefMap_eq_affineFromRef (xL xR : ℝ) :
    cellRefMap xL xR = DiscontinuousGalerkin.affineFromRef xL xR := by
  ext ξ; rw [cellRefMap_apply, DiscontinuousGalerkin.affineFromRef_apply]; ring

/-- `cellRefMap xL xR` maps `-1` to `xL`. -/
theorem cellRefMap_neg_one (xL xR : ℝ) : cellRefMap xL xR (-1) = xL := by
  rw [cellRefMap_apply]; ring

/-- `cellRefMap xL xR` maps `1` to `xR`. -/
theorem cellRefMap_one (xL xR : ℝ) : cellRefMap xL xR 1 = xR := by
  rw [cellRefMap_apply]; ring

/-- For `xL < xR`, `cellRefMap xL xR` is strictly increasing. -/
theorem strictMono_cellRefMap {xL xR : ℝ} (h : xL < xR) : StrictMono (cellRefMap xL xR) := by
  rw [cellRefMap_eq_affineFromRef]; exact DiscontinuousGalerkin.strictMono_affineFromRef h

/-- For `xL ≤ xR` and `ξ ∈ [-1, 1]`, `cellRefMap xL xR ξ ∈ [xL, xR]`. -/
theorem cellRefMap_mem_Icc {xL xR ξ : ℝ} (h : xL ≤ xR) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    cellRefMap xL xR ξ ∈ Set.Icc xL xR := by
  rw [cellRefMap_eq_affineFromRef]; exact DiscontinuousGalerkin.affineFromRef_mem_Icc h hξ

/-- `cellRefMap xL xR` has constant derivative `(xR - xL) / 2` everywhere. -/
theorem hasDerivAt_cellRefMap (xL xR ξ : ℝ) :
    HasDerivAt (cellRefMap xL xR) ((xR - xL) / 2) ξ := by
  have hd : HasDerivAt (fun ζ : ℝ ↦ (xL + xR) / 2 + ((xR - xL) / 2) * ζ)
      (0 + ((xR - xL) / 2) * 1) ξ :=
    (hasDerivAt_const ξ ((xL + xR) / 2)).add ((hasDerivAt_id ξ).const_mul ((xR - xL) / 2))
  simpa [cellRefMap_def] using hd

/-- Exact derivative of `cellRefMap xL xR` at any `ξ : ℝ`. -/
@[simp] theorem deriv_cellRefMap (xL xR ξ : ℝ) :
    deriv (cellRefMap xL xR) ξ = (xR - xL) / 2 := (hasDerivAt_cellRefMap xL xR ξ).deriv

/-- Broken 18-component degree-`≤ k` polynomial finite-element space on `M`. -/
def IsBrokenPoly1D {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ) (Uh : ℝ → Fin 18 → ℝ) : Prop :=
  ∀ (i : Fin Nx) (c : Fin 18), ∃ p : Polynomial ℝ,
    p.natDegree ≤ k ∧ ∀ x ∈ Set.Icc (M.xLeft i) (M.xRight i), Uh x c = p.eval x
theorem isBrokenPoly1D_def {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ) :
    IsBrokenPoly1D M k = fun Uh ↦ ∀ (i : Fin Nx) (c : Fin 18), ∃ p : Polynomial ℝ,
      p.natDegree ≤ k ∧ ∀ x ∈ Set.Icc (M.xLeft i) (M.xRight i), Uh x c = p.eval x := by rfl
@[simp, grind =] theorem isBrokenPoly1D_iff {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (Uh : ℝ → Fin 18 → ℝ) : IsBrokenPoly1D M k Uh ↔ ∀ (i : Fin Nx) (c : Fin 18),
      ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
        ∀ x ∈ Set.Icc (M.xLeft i) (M.xRight i), Uh x c = p.eval x := by rfl

/-- Continuous 18-component weak DG variational equation on a single cell `[xL, xR]`. -/
def dgCellWeakForm1D (xL xR : ℝ) (Uh dUh_dt : ℝ → Fin 18 → ℝ)
    (fx S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) (Φh : ℝ → Fin 18 → ℝ) : Prop :=
  (∫ x in xL..xR, dUh_dt x ⬝ᵥ Φh x) - (∫ x in xL..xR, fx (Uh x) ⬝ᵥ deriv Φh x) =
    -(fHatR ⬝ᵥ Φh xR - fHatL ⬝ᵥ Φh xL) + ∫ x in xL..xR, S (Uh x) ⬝ᵥ Φh x
theorem dgCellWeakForm1D_def (xL xR : ℝ) (Uh dUh_dt : ℝ → Fin 18 → ℝ)
    (fx S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) :
    dgCellWeakForm1D xL xR Uh dUh_dt fx S fHatL fHatR = fun Φh ↦
      (∫ x in xL..xR, dUh_dt x ⬝ᵥ Φh x) - (∫ x in xL..xR, fx (Uh x) ⬝ᵥ deriv Φh x) =
        -(fHatR ⬝ᵥ Φh xR - fHatL ⬝ᵥ Φh xL) + ∫ x in xL..xR, S (Uh x) ⬝ᵥ Φh x := by rfl
@[simp, grind =] theorem dgCellWeakForm1D_iff (xL xR : ℝ) (Uh dUh_dt : ℝ → Fin 18 → ℝ)
    (fx S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) (Φh : ℝ → Fin 18 → ℝ) :
    dgCellWeakForm1D xL xR Uh dUh_dt fx S fHatL fHatR Φh ↔
      (∫ x in xL..xR, dUh_dt x ⬝ᵥ Φh x) - (∫ x in xL..xR, fx (Uh x) ⬝ᵥ deriv Φh x) =
        -(fHatR ⬝ᵥ Φh xR - fHatL ⬝ᵥ Φh xL) + ∫ x in xL..xR, S (Uh x) ⬝ᵥ Φh x := by rfl

/-- Continuous 18-component strong DG variational equation on a single cell `[xL, xR]`. -/
def dgCellStrongForm1D (xL xR : ℝ) (Uh dUh_dt : ℝ → Fin 18 → ℝ)
    (fx S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) (Φh : ℝ → Fin 18 → ℝ) : Prop :=
  (∫ x in xL..xR, (dUh_dt x + deriv (fx ∘ Uh) x) ⬝ᵥ Φh x) =
    -((fHatR - fx (Uh xR)) ⬝ᵥ Φh xR - (fHatL - fx (Uh xL)) ⬝ᵥ Φh xL) +
      ∫ x in xL..xR, S (Uh x) ⬝ᵥ Φh x
theorem dgCellStrongForm1D_def (xL xR : ℝ) (Uh dUh_dt : ℝ → Fin 18 → ℝ)
    (fx S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) :
    dgCellStrongForm1D xL xR Uh dUh_dt fx S fHatL fHatR = fun Φh ↦
      (∫ x in xL..xR, (dUh_dt x + deriv (fx ∘ Uh) x) ⬝ᵥ Φh x) =
        -((fHatR - fx (Uh xR)) ⬝ᵥ Φh xR - (fHatL - fx (Uh xL)) ⬝ᵥ Φh xL) +
          ∫ x in xL..xR, S (Uh x) ⬝ᵥ Φh x := by rfl
@[simp, grind =] theorem dgCellStrongForm1D_iff (xL xR : ℝ) (Uh dUh_dt : ℝ → Fin 18 → ℝ)
    (fx S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) (Φh : ℝ → Fin 18 → ℝ) :
    dgCellStrongForm1D xL xR Uh dUh_dt fx S fHatL fHatR Φh ↔
      (∫ x in xL..xR, (dUh_dt x + deriv (fx ∘ Uh) x) ⬝ᵥ Φh x) =
        -((fHatR - fx (Uh xR)) ⬝ᵥ Φh xR - (fHatL - fx (Uh xL)) ⬝ᵥ Φh xL) +
          ∫ x in xL..xR, S (Uh x) ⬝ᵥ Φh x := by rfl

private lemma deriv_eq_derivWithin_Icc_of_mem_Ioo {xL xR x : ℝ} {g : ℝ → Fin 18 → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc xL xR)) (hx : x ∈ Set.Ioo xL xR) :
    deriv g x = fun c ↦ derivWithin (fun y ↦ g y c) (Set.Icc xL xR) x := by
  have hnhds : Set.Icc xL xR ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd : DifferentiableAt ℝ g x := (hg.contDiffAt hnhds).differentiableAt one_ne_zero
  ext c; rw [derivWithin_of_mem_nhds hnhds]; exact ((hasDerivAt_pi.mp hd.hasDerivAt c).deriv).symm

/-- Integration-by-parts equivalence between the continuous cell weak and strong DG forms. -/
theorem dgCellWeakForm1D_iff_strong {xL xR : ℝ} (h : xL ≤ xR)
    {Uh dUh_dt : ℝ → Fin 18 → ℝ} {fx S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    (fHatL fHatR : Fin 18 → ℝ) {Φh : ℝ → Fin 18 → ℝ}
    (hdU : ContinuousOn dUh_dt (Set.Icc xL xR))
    (hf : ContDiffOn ℝ 1 (fx ∘ Uh) (Set.Icc xL xR))
    (hΦ : ContDiffOn ℝ 1 Φh (Set.Icc xL xR)) :
    dgCellWeakForm1D xL xR Uh dUh_dt fx S fHatL fHatR Φh ↔
      dgCellStrongForm1D xL xR Uh dUh_dt fx S fHatL fHatR Φh := by
  rw [dgCellWeakForm1D_iff, dgCellStrongForm1D_iff]
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp [sub_dotProduct]
  · have huIcc : Set.uIcc xL xR = Set.Icc xL xR := Set.uIcc_of_le h
    have huniq : UniqueDiffOn ℝ (Set.Icc xL xR) := uniqueDiffOn_Icc hlt
    have hfc (c : Fin 18) : ContDiffOn ℝ 1 (fun x ↦ fx (Uh x) c) (Set.Icc xL xR) :=
      contDiffOn_pi.mp hf c
    have hΦc (c : Fin 18) : ContDiffOn ℝ 1 (fun x ↦ Φh x c) (Set.Icc xL xR) :=
      contDiffOn_pi.mp hΦ c
    have hdfc_c (c : Fin 18) :
        ContinuousOn (derivWithin (fun x ↦ fx (Uh x) c) (Set.Icc xL xR)) (Set.Icc xL xR) :=
      (hfc c).continuousOn_derivWithin huniq le_rfl
    have hdΦc_c (c : Fin 18) :
        ContinuousOn (derivWithin (fun x ↦ Φh x c) (Set.Icc xL xR)) (Set.Icc xL xR) :=
      (hΦc c).continuousOn_derivWithin huniq le_rfl
    have hdU_int : IntervalIntegrable (fun x ↦ dUh_dt x ⬝ᵥ Φh x) MeasureTheory.volume xL xR :=
      (IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := xL) (b := xR) Finset.univ
        fun c _ ↦ by
          have hc : ContinuousOn (fun x ↦ dUh_dt x c * Φh x c) (Set.uIcc xL xR) := by
            rw [huIcc]; exact (continuousOn_pi.mp hdU c).mul (hΦc c).continuousOn
          exact hc.intervalIntegrable).congr fun x _ ↦ by simp [dotProduct]
    have hpart_int (c : Fin 18) : IntervalIntegrable
        (fun x ↦ derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c)
        MeasureTheory.volume xL xR := by
      have hc : ContinuousOn
          (fun x ↦ derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c)
          (Set.uIcc xL xR) := by rw [huIcc]; exact (hdfc_c c).mul (hΦc c).continuousOn
      exact hc.intervalIntegrable
    have hsum_part_int : IntervalIntegrable
        (fun x ↦ ∑ c : Fin 18, derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c)
        MeasureTheory.volume xL xR :=
      (IntervalIntegrable.sum Finset.univ fun c _ ↦ hpart_int c).congr fun x _ ↦ by simp
    have hstrong_int : (∫ x in xL..xR, (dUh_dt x + deriv (fx ∘ Uh) x) ⬝ᵥ Φh x) =
        (∫ x in xL..xR, dUh_dt x ⬝ᵥ Φh x) + ∑ c : Fin 18, ∫ x in xL..xR,
          derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c := by
      have hae : (∫ x in xL..xR, (dUh_dt x + deriv (fx ∘ Uh) x) ⬝ᵥ Φh x) =
          ∫ x in xL..xR, (dUh_dt x ⬝ᵥ Φh x + ∑ c : Fin 18,
            derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c) := by
        rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [add_dotProduct, deriv_eq_derivWithin_Icc_of_mem_Ioo hf hx]; rfl
      rw [hae, intervalIntegral.integral_add hdU_int hsum_part_int,
        intervalIntegral.integral_finsetSum fun c _ ↦ hpart_int c]
    have hweak_int : (∫ x in xL..xR, fx (Uh x) ⬝ᵥ deriv Φh x) =
        ∑ c : Fin 18, ∫ x in xL..xR,
          fx (Uh x) c * derivWithin (fun y ↦ Φh y c) (Set.Icc xL xR) x := by
      have hae : (∫ x in xL..xR, fx (Uh x) ⬝ᵥ deriv Φh x) =
          ∫ x in xL..xR, ∑ c : Fin 18,
            fx (Uh x) c * derivWithin (fun y ↦ Φh y c) (Set.Icc xL xR) x := by
        rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [deriv_eq_derivWithin_Icc_of_mem_Ioo hΦ hx]; rfl
      rw [hae, intervalIntegral.integral_finsetSum fun c _ ↦ by
        have hc : ContinuousOn (fun x ↦ fx (Uh x) c * derivWithin (fun y ↦ Φh y c)
            (Set.Icc xL xR) x) (Set.uIcc xL xR) := by
          rw [huIcc]; exact (hfc c).continuousOn.mul (hdΦc_c c)
        exact hc.intervalIntegrable]
    have hibp_c (c : Fin 18) :
        (∫ x in xL..xR, fx (Uh x) c * derivWithin (fun y ↦ Φh y c) (Set.Icc xL xR) x) =
          fx (Uh xR) c * Φh xR c - fx (Uh xL) c * Φh xL c -
            ∫ x in xL..xR, derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c := by
      have hfc_u : ContDiffOn ℝ 1 (fun y ↦ fx (Uh y) c) (Set.uIcc xL xR) := huIcc.symm ▸ hfc c
      have hΦc_u : ContDiffOn ℝ 1 (fun y ↦ Φh y c) (Set.uIcc xL xR) := huIcc.symm ▸ hΦc c
      have hu' : IntervalIntegrable (derivWithin (fun y ↦ fx (Uh y) c) (Set.uIcc xL xR))
          MeasureTheory.volume xL xR :=
        (by rw [huIcc]; exact hdfc_c c : ContinuousOn _ (Set.uIcc xL xR)).intervalIntegrable
      have hv' : IntervalIntegrable (derivWithin (fun y ↦ Φh y c) (Set.uIcc xL xR))
          MeasureTheory.volume xL xR :=
        (by rw [huIcc]; exact hdΦc_c c : ContinuousOn _ (Set.uIcc xL xR)).intervalIntegrable
      have hibp0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (fun x hx ↦ hasDerivWithinAt_derivWithin_iff.mpr
          (hfc_u.differentiableOn one_ne_zero x hx))
        (fun x hx ↦ hasDerivWithinAt_derivWithin_iff.mpr
          (hΦc_u.differentiableOn one_ne_zero x hx))
        hu' hv'
      simpa only [huIcc] using hibp0
    have hibp : (∫ x in xL..xR, fx (Uh x) ⬝ᵥ deriv Φh x) + ∑ c : Fin 18, ∫ x in xL..xR,
          derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c =
        fx (Uh xR) ⬝ᵥ Φh xR - fx (Uh xL) ⬝ᵥ Φh xL := by
      rw [hweak_int, ← Finset.sum_add_distrib]
      have hterm : ∀ c : Fin 18,
          (∫ x in xL..xR, fx (Uh x) c * derivWithin (fun y ↦ Φh y c) (Set.Icc xL xR) x) +
            (∫ x in xL..xR, derivWithin (fun y ↦ fx (Uh y) c) (Set.Icc xL xR) x * Φh x c) =
          fx (Uh xR) c * Φh xR c - fx (Uh xL) c * Φh xL c := fun c ↦ by linarith [hibp_c c]
      simp_rw [hterm, Finset.sum_sub_distrib]; rfl
    rw [hstrong_int, sub_dotProduct, sub_dotProduct]
    constructor <;> intro heq <;> linarith

/-- Scalar weak DG equation on a physical cell `[xL, xR]`. -/
def dgScalarCellWeakForm1D (xL xR : ℝ) (uh duh_dt fx S : ℝ → ℝ) (fHatL fHatR : ℝ)
    (φh : ℝ → ℝ) : Prop :=
  (∫ x in xL..xR, duh_dt x * φh x) - (∫ x in xL..xR, fx (uh x) * deriv φh x) =
    -(fHatR * φh xR - fHatL * φh xL) + ∫ x in xL..xR, S (uh x) * φh x
theorem dgScalarCellWeakForm1D_def (xL xR : ℝ) (uh duh_dt fx S : ℝ → ℝ) (fHatL fHatR : ℝ) :
    dgScalarCellWeakForm1D xL xR uh duh_dt fx S fHatL fHatR = fun φh ↦
      (∫ x in xL..xR, duh_dt x * φh x) - (∫ x in xL..xR, fx (uh x) * deriv φh x) =
        -(fHatR * φh xR - fHatL * φh xL) + ∫ x in xL..xR, S (uh x) * φh x := by rfl
@[simp, grind =] theorem dgScalarCellWeakForm1D_iff (xL xR : ℝ) (uh duh_dt fx S : ℝ → ℝ)
    (fHatL fHatR : ℝ) (φh : ℝ → ℝ) :
    dgScalarCellWeakForm1D xL xR uh duh_dt fx S fHatL fHatR φh ↔
      (∫ x in xL..xR, duh_dt x * φh x) - (∫ x in xL..xR, fx (uh x) * deriv φh x) =
        -(fHatR * φh xR - fHatL * φh xL) + ∫ x in xL..xR, S (uh x) * φh x := by rfl

/-- Scalar weak DG equation pulled back to the reference interval `[-1, 1]`. -/
def dgScalarRefWeakForm1D (xL xR : ℝ) (uh duh_dt fx S : ℝ → ℝ) (fHatL fHatR : ℝ)
    (φh : ℝ → ℝ) : Prop :=
  ((xR - xL) / 2) * (∫ ξ in (-1 : ℝ)..1, duh_dt (cellRefMap xL xR ξ) * φh (cellRefMap xL xR ξ)) -
      (∫ ξ in (-1 : ℝ)..1,
        fx (uh (cellRefMap xL xR ξ)) * deriv (fun ζ ↦ φh (cellRefMap xL xR ζ)) ξ) =
    -(fHatR * φh (cellRefMap xL xR 1) - fHatL * φh (cellRefMap xL xR (-1))) +
      ((xR - xL) / 2) *
        (∫ ξ in (-1 : ℝ)..1, S (uh (cellRefMap xL xR ξ)) * φh (cellRefMap xL xR ξ))
theorem dgScalarRefWeakForm1D_def (xL xR : ℝ) (uh duh_dt fx S : ℝ → ℝ) (fHatL fHatR : ℝ) :
    dgScalarRefWeakForm1D xL xR uh duh_dt fx S fHatL fHatR = fun φh ↦
      ((xR - xL) / 2) *
          (∫ ξ in (-1 : ℝ)..1, duh_dt (cellRefMap xL xR ξ) * φh (cellRefMap xL xR ξ)) -
        (∫ ξ in (-1 : ℝ)..1,
          fx (uh (cellRefMap xL xR ξ)) * deriv (fun ζ ↦ φh (cellRefMap xL xR ζ)) ξ) =
      -(fHatR * φh (cellRefMap xL xR 1) - fHatL * φh (cellRefMap xL xR (-1))) +
        ((xR - xL) / 2) *
          (∫ ξ in (-1 : ℝ)..1, S (uh (cellRefMap xL xR ξ)) * φh (cellRefMap xL xR ξ)) := by rfl
@[simp, grind =] theorem dgScalarRefWeakForm1D_iff (xL xR : ℝ) (uh duh_dt fx S : ℝ → ℝ)
    (fHatL fHatR : ℝ) (φh : ℝ → ℝ) :
    dgScalarRefWeakForm1D xL xR uh duh_dt fx S fHatL fHatR φh ↔
      ((xR - xL) / 2) *
          (∫ ξ in (-1 : ℝ)..1, duh_dt (cellRefMap xL xR ξ) * φh (cellRefMap xL xR ξ)) -
        (∫ ξ in (-1 : ℝ)..1,
          fx (uh (cellRefMap xL xR ξ)) * deriv (fun ζ ↦ φh (cellRefMap xL xR ζ)) ξ) =
      -(fHatR * φh (cellRefMap xL xR 1) - fHatL * φh (cellRefMap xL xR (-1))) +
        ((xR - xL) / 2) *
          (∫ ξ in (-1 : ℝ)..1, S (uh (cellRefMap xL xR ξ)) * φh (cellRefMap xL xR ξ)) := by rfl

private lemma deriv_comp_cellRefMap {xL xR : ℝ} (h : xL < xR) (φh : ℝ → ℝ) (ξ : ℝ) :
    deriv (fun ζ ↦ φh (cellRefMap xL xR ζ)) ξ =
      ((xR - xL) / 2) * deriv φh (cellRefMap xL xR ξ) := by
  have hc : (xR - xL) / 2 ≠ 0 := div_ne_zero (sub_pos.mpr h).ne' two_ne_zero
  by_cases hd : DifferentiableAt ℝ φh (cellRefMap xL xR ξ)
  · change deriv (φh ∘ cellRefMap xL xR) ξ = _
    rw [(hd.hasDerivAt.comp ξ (hasDerivAt_cellRefMap xL xR ξ)).deriv, mul_comm]
  · rw [deriv_zero_of_not_differentiableAt hd, mul_zero]
    refine deriv_zero_of_not_differentiableAt fun hcomp ↦ hd ?_
    let invMap : ℝ → ℝ := fun x ↦ ((xR - xL) / 2)⁻¹ * (x - (xL + xR) / 2)
    have hinv : DifferentiableAt ℝ invMap (cellRefMap xL xR ξ) :=
      (differentiableAt_id.sub (differentiableAt_const _)).const_mul _
    have heval : invMap (cellRefMap xL xR ξ) = ξ := by
      simp only [invMap, cellRefMap_apply]; field_simp [hc]; ring
    have hrec : (fun x ↦ φh (cellRefMap xL xR (invMap x))) = φh := by
      ext x; congr 1; simp only [invMap, cellRefMap_apply]; field_simp [hc]; ring
    rw [← hrec]; exact (heval ▸ hcomp).comp (cellRefMap xL xR ξ) hinv

private lemma mul_integral_comp_cellRefMap {xL xR : ℝ} (h : xL < xR) (g : ℝ → ℝ) :
    ((xR - xL) / 2) * (∫ ξ in (-1 : ℝ)..1, g (cellRefMap xL xR ξ)) = ∫ x in xL..xR, g x := by
  have hc : (xR - xL) / 2 ≠ 0 := div_ne_zero (sub_pos.mpr h).ne' two_ne_zero
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) (f := g)
    hc ((xL + xR) / 2)
  have hrew : (∫ ξ in (-1 : ℝ)..1, g (cellRefMap xL xR ξ)) =
      ∫ ξ in (-1 : ℝ)..1, g (((xR - xL) / 2) * ξ + (xL + xR) / 2) :=
    intervalIntegral.integral_congr fun ξ _ ↦ by rw [cellRefMap_apply, add_comm]
  rw [hrew, hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
    show ((xR - xL) / 2) * (-1) + (xL + xR) / 2 = xL by ring,
    show ((xR - xL) / 2) * 1 + (xL + xR) / 2 = xR by ring]

/-- Change-of-variables equivalence between physical-cell and reference scalar DG forms. -/
theorem dgScalarCellWeakForm1D_iff_ref {xL xR : ℝ} (h : xL < xR)
    (uh duh_dt fx S : ℝ → ℝ) (fHatL fHatR : ℝ) (φh : ℝ → ℝ) :
    dgScalarCellWeakForm1D xL xR uh duh_dt fx S fHatL fHatR φh ↔
      dgScalarRefWeakForm1D xL xR uh duh_dt fx S fHatL fHatR φh := by
  rw [dgScalarCellWeakForm1D_iff, dgScalarRefWeakForm1D_iff, cellRefMap_one, cellRefMap_neg_one,
    mul_integral_comp_cellRefMap h (fun x ↦ duh_dt x * φh x),
    mul_integral_comp_cellRefMap h (fun x ↦ S (uh x) * φh x)]
  have hflux : (∫ ξ in (-1 : ℝ)..1,
      fx (uh (cellRefMap xL xR ξ)) * deriv (fun ζ ↦ φh (cellRefMap xL xR ζ)) ξ) =
      ∫ x in xL..xR, fx (uh x) * deriv φh x := by
    simp_rw [deriv_comp_cellRefMap h φh,
      show ∀ ξ : ℝ, fx (uh (cellRefMap xL xR ξ)) *
          (((xR - xL) / 2) * deriv φh (cellRefMap xL xR ξ)) =
        ((xR - xL) / 2) * (fx (uh (cellRefMap xL xR ξ)) * deriv φh (cellRefMap xL xR ξ))
        from fun _ ↦ by ring,
      intervalIntegral.integral_const_mul,
      mul_integral_comp_cellRefMap h (fun x ↦ fx (uh x) * deriv φh x)]
  rw [hflux]

/-- Componentwise reference-interval change-of-variables equivalence for the 18-component weak DG
equation tested against `x ↦ Pi.single c (φh x)`. -/
theorem dgCellWeakForm1D_single_iff_ref {xL xR : ℝ} (h : xL < xR)
    (Uh dUh_dt : ℝ → Fin 18 → ℝ) (fx S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fHatL fHatR : Fin 18 → ℝ) (c : Fin 18) (φh : ℝ → ℝ) :
    dgCellWeakForm1D xL xR Uh dUh_dt fx S fHatL fHatR (fun x ↦ Pi.single c (φh x)) ↔
      ((xR - xL) / 2) *
          (∫ ξ in (-1 : ℝ)..1, dUh_dt (cellRefMap xL xR ξ) c * φh (cellRefMap xL xR ξ)) -
        (∫ ξ in (-1 : ℝ)..1,
          fx (Uh (cellRefMap xL xR ξ)) c * deriv (fun ζ ↦ φh (cellRefMap xL xR ζ)) ξ) =
      -(fHatR c * φh xR - fHatL c * φh xL) +
        ((xR - xL) / 2) *
          (∫ ξ in (-1 : ℝ)..1, S (Uh (cellRefMap xL xR ξ)) c * φh (cellRefMap xL xR ξ)) := by
  have hsingle_deriv (x : ℝ) : deriv (fun y ↦ (Pi.single c (φh y) : Fin 18 → ℝ)) x =
      Pi.single c (deriv φh x) := by
    by_cases hd : DifferentiableAt ℝ φh x
    · exact (hasDerivAt_pi.mpr fun m ↦ by
        by_cases hmc : m = c
        · subst hmc; simpa using hd.hasDerivAt
        · simpa [hmc] using hasDerivAt_const x (0 : ℝ)).deriv
    · rw [deriv_zero_of_not_differentiableAt hd, Pi.single_zero]
      exact deriv_zero_of_not_differentiableAt fun hcomp ↦
        hd (by simpa using differentiableAt_pi.mp hcomp c)
  have hred : dgCellWeakForm1D xL xR Uh dUh_dt fx S fHatL fHatR (fun x ↦ Pi.single c (φh x)) ↔
      dgScalarCellWeakForm1D xL xR (fun x ↦ x) (fun x ↦ dUh_dt x c) (fun x ↦ fx (Uh x) c)
        (fun x ↦ S (Uh x) c) (fHatL c) (fHatR c) φh := by
    rw [dgCellWeakForm1D_iff, dgScalarCellWeakForm1D_iff]
    simp_rw [hsingle_deriv, dotProduct_single]
  rw [hred, dgScalarCellWeakForm1D_iff_ref h, dgScalarRefWeakForm1D_iff, cellRefMap_one,
    cellRefMap_neg_one]

end ContinuousDG

/-! ### 2. Gauss–Lobatto Nodes, Weights, and Subcell Spacing -/
section GaussLobattoTable

/-- Exact `k = 1` Gauss–Lobatto nodes `![-1, 1]` on `[-1, 1]`. -/
theorem gllNodes_table_k1 : gllRefNodes 1 = ![-1, 1] := gllRefNodes_one_eq

/-- Exact `k = 1` Gauss–Lobatto weights `![1, 1]` on `[-1, 1]`. -/
theorem gllWeights_table_k1 : DiscontinuousGalerkin.gllRefWeights 1 = ![1, 1] :=
  gllRefWeights_one_eq

/-- Exact `k = 2` Gauss–Lobatto nodes `![-1, 0, 1]` on `[-1, 1]`. -/
theorem gllNodes_table_k2 : gllRefNodes 2 = ![-1, 0, 1] := by
  ext i; fin_cases i
  · exact gllRefNodes_zero 2
  · set ξ₁ := gllRefNodes 2 1
    have hmono := strictMono_gllRefNodes (P := 2) (by omega)
    have hgt : -1 < ξ₁ := gllRefNodes_zero 2 ▸ hmono (by decide : (0 : Fin 3) < 1)
    have hlt : ξ₁ < 1 := gllRefNodes_last (P := 2) (by omega) ▸
      hmono (by decide : (1 : Fin 3) < Fin.last 2)
    have hlob := eval_lobattoPoly_gllRefNodes (N := 2) (by omega) 1
    rw [Polynomial.legendre_two] at hlob
    have hderiv : (Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 -
        Polynomial.C (1 / 2 : ℝ)).derivative = Polynomial.C 3 * Polynomial.X := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_sq,
        Polynomial.derivative_C, sub_zero, ← mul_assoc, ← Polynomial.C_mul]; norm_num
    rw [hderiv] at hlob
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hlob
    have h0 : 3 * ξ₁ = 0 := (mul_eq_zero.mp hlob).resolve_left (by nlinarith)
    simpa [ξ₁] using (show ξ₁ = 0 by linarith)
  · simpa [Fin.last] using gllRefNodes_last (P := 2) (by omega)

/-- Exact `k = 2` Gauss–Lobatto weights `![1 / 3, 4 / 3, 1 / 3]` on `[-1, 1]`. -/
theorem gllWeights_table_k2 :
    DiscontinuousGalerkin.gllRefWeights 2 = ![1 / 3, 4 / 3, 1 / 3] := by
  ext i; rw [gllRefWeights_eq_legendre_sq (N := 2) (by omega) i, gllNodes_table_k2,
    Polynomial.legendre_two]
  fin_cases i <;> simp <;> norm_num

private lemma shiftedLegendre_three :
    Polynomial.shiftedLegendre 3 = 1 - 12 * Polynomial.X + 30 * Polynomial.X ^ 2 -
      20 * Polynomial.X ^ 3 := by
  ext m
  by_cases hm : m ≤ 3
  · interval_cases m <;>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        Polynomial.coeff_shiftedLegendre] <;> decide
  · have hdeg : (Polynomial.shiftedLegendre 3).natDegree < m := by
      rw [Polynomial.natDegree_shiftedLegendre]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> omega

private lemma legendre_three :
    Polynomial.legendre 3 =
      Polynomial.C (5 / 2 : ℝ) * Polynomial.X ^ 3 - Polynomial.C (3 / 2 : ℝ) * Polynomial.X := by
  apply Polynomial.funext; intro t
  rw [Polynomial.legendre_eval, shiftedLegendre_three]
  simp only [map_sub, map_add, map_one, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]; ring

private lemma deriv_legendre_three :
    (Polynomial.legendre 3).derivative =
      Polynomial.C (15 / 2 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℝ) := by
  rw [legendre_three, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C_mul,
    Polynomial.derivative_X]
  ext m; simp; ring

/-- Exact `k = 3` Gauss–Lobatto nodes `![-1, -(1 / √5), 1 / √5, 1]` on `[-1, 1]`. -/
theorem gllNodes_table_k3 :
    gllRefNodes 3 = ![-1, -(1 / Real.sqrt 5), 1 / Real.sqrt 5, 1] := by
  have hmono := strictMono_gllRefNodes (P := 3) (by omega)
  have hsq5 : (1 / Real.sqrt 5) ^ 2 = (1 / 5 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hpos5 : 0 < 1 / Real.sqrt 5 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hroot (j : Fin 4) (hj0 : (0 : Fin 4) < j) (hj3 : j < Fin.last 3) :
      gllRefNodes 3 j = 1 / Real.sqrt 5 ∨ gllRefNodes 3 j = -(1 / Real.sqrt 5) := by
    set ξ := gllRefNodes 3 j
    have hgt : -1 < ξ := gllRefNodes_zero 3 ▸ hmono hj0
    have hlt : ξ < 1 := gllRefNodes_last (P := 3) (by omega) ▸ hmono hj3
    have hlob := eval_lobattoPoly_gllRefNodes (N := 3) (by omega) j
    rw [deriv_legendre_three] at hlob
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hlob
    have hd : (15 / 2 : ℝ) * ξ ^ 2 - 3 / 2 = 0 :=
      (mul_eq_zero.mp hlob).resolve_left (by nlinarith)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq5]; linarith)
  have h1_or := hroot 1 (by decide) (by decide)
  have h2_or := hroot 2 (by decide) (by decide)
  have h12 : gllRefNodes 3 1 < gllRefNodes 3 2 := hmono (by decide)
  have hnode1 : gllRefNodes 3 1 = -(1 / Real.sqrt 5) := by
    rcases h1_or with h1p | h1n
    · rcases h2_or with h2p | h2n <;> linarith
    · exact h1n
  have hnode2 : gllRefNodes 3 2 = 1 / Real.sqrt 5 := by
    rcases h2_or with h2p | h2n
    · exact h2p
    · linarith
  ext i; fin_cases i
  · exact gllRefNodes_zero 3
  · simpa using hnode1
  · simpa using hnode2
  · simpa [Fin.last] using gllRefNodes_last (P := 3) (by omega)

/-- Exact `k = 3` Gauss–Lobatto weights `![1 / 6, 5 / 6, 5 / 6, 1 / 6]` on `[-1, 1]`. -/
theorem gllWeights_table_k3 :
    DiscontinuousGalerkin.gllRefWeights 3 = ![1 / 6, 5 / 6, 5 / 6, 1 / 6] := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hval (s : ℝ) (hs : s ^ 2 = 1 / 5) :
      2 / ((3 : ℝ) * (3 + 1) * ((5 / 2) * s ^ 3 - (3 / 2) * s) ^ 2) = 5 / 6 := by
    have hp : ((5 / 2 : ℝ) * s ^ 3 - (3 / 2) * s) ^ 2 = 1 / 5 := by
      calc ((5 / 2 : ℝ) * s ^ 3 - (3 / 2) * s) ^ 2 = s ^ 2 * ((5 / 2) * s ^ 2 - 3 / 2) ^ 2 := by
            ring
        _ = 1 / 5 := by rw [hs]; norm_num
    rw [hp]; norm_num
  have hs_pos : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by rw [div_pow, one_pow, hsq5]
  have hs_neg : (-(1 / Real.sqrt 5)) ^ 2 = 1 / 5 := by rw [neg_sq, hs_pos]
  ext i
  rw [gllRefWeights_eq_legendre_sq (N := 3) (by omega) i, gllNodes_table_k3, legendre_three]
  fin_cases i
  · simp; norm_num
  · dsimp; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; exact hval _ hs_neg
  · dsimp; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; exact hval _ hs_pos
  · simp; norm_num

/-- Local GLL subcell spacing `Δ^i x = (ξ_1 - ξ_0) * Δx` for degree `k ≥ 1` (defaulting to `Δx`
when `k = 0`). -/
noncomputable def gllSubcellStep (k : ℕ) (Δx : ℝ) : ℝ :=
  if hk : 1 ≤ k then (gllRefNodes k ⟨1, by omega⟩ - gllRefNodes k 0) * Δx else Δx
theorem gllSubcellStep_def (k : ℕ) (Δx : ℝ) : gllSubcellStep k Δx =
    if hk : 1 ≤ k then (gllRefNodes k ⟨1, by omega⟩ - gllRefNodes k 0) * Δx else Δx := by rfl
@[simp, grind =] theorem gllSubcellStep_apply (k : ℕ) (Δx : ℝ) : gllSubcellStep k Δx =
    if hk : 1 ≤ k then (gllRefNodes k ⟨1, by omega⟩ - gllRefNodes k 0) * Δx else Δx := by rfl

/-- Explicit formula for `gllSubcellStep k Δx` when `1 ≤ k`. -/
theorem gllSubcellStep_of_one_le {k : ℕ} (hk : 1 ≤ k) (Δx : ℝ) :
    gllSubcellStep k Δx = (gllRefNodes k ⟨1, by omega⟩ - gllRefNodes k 0) * Δx := by
  simp [gllSubcellStep_apply, hk]

/-- Strict positivity of `gllSubcellStep k Δx` for `1 ≤ k` and `0 < Δx`. -/
theorem gllSubcellStep_pos {k : ℕ} {Δx : ℝ} (hk : 1 ≤ k) (hΔx : 0 < Δx) :
    0 < gllSubcellStep k Δx := by
  rw [gllSubcellStep_of_one_le hk]
  exact mul_pos (sub_pos.mpr (strictMono_gllRefNodes hk (Fin.mk_lt_mk.mpr zero_lt_one))) hΔx

end GaussLobattoTable

/-! ### 3. Lagrange Basis, Discrete Inner Product, Matrices `D, M, S, B`, SBP & Compact Forms -/
section MatricesAndCompactForms

/-- Reference Lagrange nodal basis polynomial `L_m(ξ)` associated with GLL node `ξ_m`. -/
noncomputable def gllLagrangeBasis (k : ℕ) (m : Fin (k + 1)) : Polynomial ℝ :=
  Lagrange.basis Finset.univ (gllRefNodes k) m
theorem gllLagrangeBasis_def (k : ℕ) :
    gllLagrangeBasis k = fun m ↦ Lagrange.basis Finset.univ (gllRefNodes k) m := by rfl
@[simp, grind =] theorem gllLagrangeBasis_apply (k : ℕ) (m : Fin (k + 1)) :
    gllLagrangeBasis k m = Lagrange.basis Finset.univ (gllRefNodes k) m := by rfl

/-- Kronecker-delta cardinal property `L_m(ξ_j) = δ_{jm}` at reference GLL nodes. -/
theorem eval_gllLagrangeBasis_node (k : ℕ) (j m : Fin (k + 1)) :
    (gllLagrangeBasis k m).eval (gllRefNodes k j) = if j = m then 1 else 0 := by
  rw [gllLagrangeBasis_apply]
  by_cases hjm : j = m
  · subst hjm; simp [Lagrange.eval_basis_self (injective_gllRefNodes k).injOn (Finset.mem_univ j)]
  · simp [hjm, Lagrange.eval_basis_of_ne (Ne.symm hjm) (Finset.mem_univ j)]

/-- Each reference GLL Lagrange basis polynomial has degree at most `k`. -/
theorem natDegree_gllLagrangeBasis_le (k : ℕ) (m : Fin (k + 1)) :
    (gllLagrangeBasis k m).natDegree ≤ k := by
  rw [gllLagrangeBasis_apply]
  have hdeg := Lagrange.natDegree_basis (injective_gllRefNodes k).injOn (Finset.mem_univ m)
  rw [Finset.card_univ, Fintype.card_fin] at hdeg; omega

/-- Nodal Lagrange interpolant `∑_{j=0}^k v_j L_j(ξ)` on the reference element `[-1, 1]`. -/
noncomputable def gllNodalInterpPoly (k : ℕ) (v : Fin (k + 1) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin (k + 1), Polynomial.C (v j) * gllLagrangeBasis k j
theorem gllNodalInterpPoly_def (k : ℕ) (v : Fin (k + 1) → ℝ) : gllNodalInterpPoly k v =
    ∑ j : Fin (k + 1), Polynomial.C (v j) * gllLagrangeBasis k j := by rfl
@[simp, grind =] theorem gllNodalInterpPoly_apply (k : ℕ) (v : Fin (k + 1) → ℝ) :
    gllNodalInterpPoly k v =
      ∑ j : Fin (k + 1), Polynomial.C (v j) * gllLagrangeBasis k j := by rfl

/-- Evaluating `gllNodalInterpPoly k v` at GLL node `ξ_m` recovers `v_m`. -/
theorem eval_gllNodalInterpPoly_node (k : ℕ) (v : Fin (k + 1) → ℝ) (m : Fin (k + 1)) :
    (gllNodalInterpPoly k v).eval (gllRefNodes k m) = v m := by
  rw [gllNodalInterpPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    eval_gllLagrangeBasis_node]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hjm; simp [hjm.symm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Every polynomial `p` of degree at most `k` equals its nodal GLL Lagrange expansion. -/
theorem eq_gllNodalInterpPoly_of_natDegree_le {k : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ k) :
    p = gllNodalInterpPoly k (fun j ↦ p.eval (gllRefNodes k j)) := by
  have heq : gllNodalInterpPoly k (fun j ↦ p.eval (gllRefNodes k j)) =
      Lagrange.interpolate Finset.univ (gllRefNodes k) (fun j ↦ p.eval (gllRefNodes k j)) := by
    rw [gllNodalInterpPoly_def, Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gllLagrangeBasis_apply, ← Polynomial.smul_eq_C_mul]
  rw [heq]
  refine Lagrange.eq_interpolate_of_eval_eq _ (injective_gllRefNodes k).injOn ?_ fun _ _ ↦ rfl
  rw [Finset.card_univ, Fintype.card_fin]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))

/-- Discrete GLL quadrature inner product `⟨f, g⟩_ω = ∑_{j=0}^k ω_j f(ξ_j) g(ξ_j)` on `[-1, 1]`.
-/
noncomputable def gllDiscreteInner (k : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j * f (gllRefNodes k j) *
    g (gllRefNodes k j)
theorem gllDiscreteInner_def (k : ℕ) : gllDiscreteInner k = fun f g ↦ ∑ j : Fin (k + 1),
    DiscontinuousGalerkin.gllRefWeights k j * f (gllRefNodes k j) * g (gllRefNodes k j) := by rfl
@[simp, grind =] theorem gllDiscreteInner_apply (k : ℕ) (f g : ℝ → ℝ) :
    gllDiscreteInner k f g = ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j *
      f (gllRefNodes k j) * g (gllRefNodes k j) := by rfl

/-- Exactness of `gllDiscreteInner` on polynomial pairs with `deg p + deg q ≤ 2 * k - 1`. -/
theorem gllDiscreteInner_exact {k : ℕ} (hk : 1 ≤ k) {p q : Polynomial ℝ}
    (hpq : p.natDegree + q.natDegree ≤ 2 * k - 1) :
    gllDiscreteInner k (fun ξ ↦ p.eval ξ) (fun ξ ↦ q.eval ξ) =
      ∫ ξ in (-1 : ℝ)..1, p.eval ξ * q.eval ξ := by
  simpa [gllDiscreteInner_apply, Polynomial.eval_mul, mul_assoc] using
    gllRefWeights_exact hk (Polynomial.natDegree_mul_le.trans hpq)

/-- Entries of `gllDiffMatrix k` match `D_{jm} = L'_m(ξ_j)`. -/
theorem gllDiffMatrix_eq_deriv_gllLagrangeBasis (k : ℕ) (j m : Fin (k + 1)) :
    gllDiffMatrix k j m = (gllLagrangeBasis k m).derivative.eval (gllRefNodes k j) := by
  rw [gllDiffMatrix_apply, gllLagrangeBasis_apply]

/-- Reference DG mass matrix `M_{jm} = ⟨L_j, L_m⟩_ω`. -/
noncomputable def dgMassMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j m ↦ gllDiscreteInner k (fun ξ ↦ (gllLagrangeBasis k j).eval ξ)
    (fun ξ ↦ (gllLagrangeBasis k m).eval ξ)
theorem dgMassMatrix_def (k : ℕ) : dgMassMatrix k = Matrix.of fun j m ↦
    gllDiscreteInner k (fun ξ ↦ (gllLagrangeBasis k j).eval ξ)
      (fun ξ ↦ (gllLagrangeBasis k m).eval ξ) := by rfl
@[simp, grind =] theorem dgMassMatrix_apply (k : ℕ) (j m : Fin (k + 1)) :
    dgMassMatrix k j m = gllDiscreteInner k (fun ξ ↦ (gllLagrangeBasis k j).eval ξ)
      (fun ξ ↦ (gllLagrangeBasis k m).eval ξ) := by rfl

/-- Reference DG stiffness matrix `S_{jm} = ⟨L_j, L'_m⟩_ω`. -/
noncomputable def dgStiffnessMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j m ↦ gllDiscreteInner k (fun ξ ↦ (gllLagrangeBasis k j).eval ξ)
    (fun ξ ↦ (gllLagrangeBasis k m).derivative.eval ξ)
theorem dgStiffnessMatrix_def (k : ℕ) : dgStiffnessMatrix k = Matrix.of fun j m ↦
    gllDiscreteInner k (fun ξ ↦ (gllLagrangeBasis k j).eval ξ)
      (fun ξ ↦ (gllLagrangeBasis k m).derivative.eval ξ) := by rfl
@[simp, grind =] theorem dgStiffnessMatrix_apply (k : ℕ) (j m : Fin (k + 1)) :
    dgStiffnessMatrix k j m = gllDiscreteInner k (fun ξ ↦ (gllLagrangeBasis k j).eval ξ)
      (fun ξ ↦ (gllLagrangeBasis k m).derivative.eval ξ) := by rfl

/-- Boundary sign vector `τ_j` equal to `-1` at `j = 0`, `1` at `j = k` (for `k ≥ 1`), and `0` at
interior nodes. -/
def boundaryTau (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  if j.1 = 0 then -1 else if j.1 = k then 1 else 0
theorem boundaryTau_def (k : ℕ) :
    boundaryTau k = fun j ↦ if j.1 = 0 then -1 else if j.1 = k then 1 else 0 := by rfl
@[simp, grind =] theorem boundaryTau_apply (k : ℕ) (j : Fin (k + 1)) :
    boundaryTau k j = if j.1 = 0 then -1 else if j.1 = k then 1 else 0 := by rfl

/-- Diagonal DG boundary matrix `B = diag(τ_0, ..., τ_k)`. -/
def dgBoundaryMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.diagonal (boundaryTau k)
theorem dgBoundaryMatrix_def (k : ℕ) :
    dgBoundaryMatrix k = Matrix.diagonal (boundaryTau k) := by rfl
@[simp, grind =] theorem dgBoundaryMatrix_apply (k : ℕ) (i j : Fin (k + 1)) :
    dgBoundaryMatrix k i j = Matrix.diagonal (boundaryTau k) i j := by rfl

/-- Mass-lumping diagonality `M = diag(ω_0, ..., ω_k)` (`M_{jm} = ω_j δ_{jm}`). -/
theorem dgMassMatrix_eq_diagonal (k : ℕ) :
    dgMassMatrix k = Matrix.diagonal (DiscontinuousGalerkin.gllRefWeights k) := by
  ext j m; rw [dgMassMatrix_apply, gllDiscreteInner_apply, Matrix.diagonal_apply]
  simp_rw [eval_gllLagrangeBasis_node]
  by_cases hjm : j = m
  · subst hjm; rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp [hjm]
    · simp [hrj]

/-- Explicit inverse of `dgMassMatrix k` as `diag(ω_0⁻¹, ..., ω_k⁻¹)` for `1 ≤ k`. -/
theorem inv_dgMassMatrix_eq_diagonal {k : ℕ} (hk : 1 ≤ k) :
    (dgMassMatrix k)⁻¹ =
      Matrix.diagonal (fun j ↦ (DiscontinuousGalerkin.gllRefWeights k j)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [dgMassMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact inv_mul_cancel₀ (DiscontinuousGalerkin.gllRefWeights_pos hk i).ne'
  · simp [hij]

/-- Factorization `S = M * D` and agreement with `stiffnessMatrix` on `gllRefWeights`. -/
theorem dgStiffnessMatrix_eq_mul (k : ℕ) :
    dgStiffnessMatrix k = dgMassMatrix k * gllDiffMatrix k ∧
      dgStiffnessMatrix k =
        stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights k) (gllDiffMatrix k) := by
  have hstiff : dgStiffnessMatrix k =
      stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights k) (gllDiffMatrix k) := by
    ext j m; rw [dgStiffnessMatrix_apply, gllDiscreteInner_apply, stiffnessMatrix_apply,
      gllDiffMatrix_eq_deriv_gllLagrangeBasis]
    simp_rw [eval_gllLagrangeBasis_node]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact ⟨by rw [hstiff, dgMassMatrix_eq_diagonal, stiffnessMatrix_def], hstiff⟩

/-- For `1 ≤ k`, `dgBoundaryMatrix k` agrees with `sbpBoundaryOp (k + 1)`. -/
theorem dgBoundaryMatrix_eq_sbpBoundaryOp {k : ℕ} (hk : 1 ≤ k) :
    dgBoundaryMatrix k = sbpBoundaryOp (k + 1) := by
  rw [dgBoundaryMatrix_def, sbpBoundaryOp_eq_diagonal (by omega : 2 ≤ k + 1)]; rfl

/-- Summation-By-Parts (SBP) identities `M D + Dᵀ M = B` and `S + Sᵀ = B` for `1 ≤ k`. -/
theorem dg_sbp_identity {k : ℕ} (hk : 1 ≤ k) :
    dgMassMatrix k * gllDiffMatrix k + (gllDiffMatrix k)ᵀ * dgMassMatrix k = dgBoundaryMatrix k ∧
      dgStiffnessMatrix k + (dgStiffnessMatrix k)ᵀ = dgBoundaryMatrix k := by
  have hS := (dgStiffnessMatrix_eq_mul k).2
  have hS_mul := (dgStiffnessMatrix_eq_mul k).1
  have hsbp : dgStiffnessMatrix k + (dgStiffnessMatrix k)ᵀ = dgBoundaryMatrix k := by
    rw [hS, dgBoundaryMatrix_eq_sbpBoundaryOp hk]; exact gll_sbp_identity hk
  have htr : (dgStiffnessMatrix k)ᵀ = (gllDiffMatrix k)ᵀ * dgMassMatrix k := by
    rw [hS_mul, Matrix.transpose_mul, dgMassMatrix_eq_diagonal, Matrix.diagonal_transpose]
  exact ⟨by rw [← hS_mul, ← htr, hsbp], hsbp⟩

/-- Zero row-sum property of `gllDiffMatrix k` and `dgStiffnessMatrix k`. -/
theorem dg_row_sum (k : ℕ) (j : Fin (k + 1)) :
    (∑ m : Fin (k + 1), gllDiffMatrix k j m = 0) ∧
      (∑ m : Fin (k + 1), dgStiffnessMatrix k j m = 0) := by
  refine ⟨sum_gllDiffMatrix_row k j, ?_⟩
  rw [(dgStiffnessMatrix_eq_mul k).2]
  simp_rw [stiffnessMatrix_apply, ← Finset.mul_sum, sum_gllDiffMatrix_row, mul_zero]

/-- Column-sum identity `∑_{j=0}^k S_{jm} = τ_m` for `1 ≤ k`. -/
theorem sum_dgStiffnessMatrix_col {k : ℕ} (hk : 1 ≤ k) (m : Fin (k + 1)) :
    ∑ j : Fin (k + 1), dgStiffnessMatrix k j m = boundaryTau k m := by
  have hsbp := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦
    ∑ j : Fin (k + 1), A m j) (dg_sbp_identity hk).2
  simp only [Matrix.add_apply, Matrix.transpose_apply, Finset.sum_add_distrib,
    (dg_row_sum k m).2, zero_add, dgBoundaryMatrix_apply, Matrix.diagonal_apply] at hsbp
  rw [hsbp, Finset.sum_ite_eq]; simp

/-- Interface boundary flux vector `f_* = [fHatL, 0, ..., 0, fHatR]ᵀ` (for `1 ≤ k`). -/
def boundaryFluxStar {α : Type*} [Zero α] (k : ℕ) (fHatL fHatR : α) (j : Fin (k + 1)) : α :=
  if j.1 = 0 then fHatL else if j.1 = k then fHatR else 0
theorem boundaryFluxStar_def {α : Type*} [Zero α] (k : ℕ) (fHatL fHatR : α) :
    boundaryFluxStar k fHatL fHatR =
      fun j ↦ if j.1 = 0 then fHatL else if j.1 = k then fHatR else 0 := by rfl
@[simp, grind =] theorem boundaryFluxStar_apply {α : Type*} [Zero α] (k : ℕ) (fHatL fHatR : α)
    (j : Fin (k + 1)) : boundaryFluxStar k fHatL fHatR j =
      if j.1 = 0 then fHatL else if j.1 = k then fHatR else 0 := by rfl

/-- Scalar compact weak DG matrix form `(Δx / 2) M dU/dt - Sᵀ f = -B f_* + (Δx / 2) M S`. -/
noncomputable def dgCompactWeakForm1D (k : ℕ) (Δx : ℝ) (dU_dt fVec sVec : Fin (k + 1) → ℝ)
    (fHatL fHatR : ℝ) : Prop :=
  (Δx / 2) • (dgMassMatrix k *ᵥ dU_dt) - (dgStiffnessMatrix k)ᵀ *ᵥ fVec =
    -(dgBoundaryMatrix k *ᵥ boundaryFluxStar k fHatL fHatR) +
      (Δx / 2) • (dgMassMatrix k *ᵥ sVec)
theorem dgCompactWeakForm1D_def (k : ℕ) (Δx : ℝ) (dU_dt fVec sVec : Fin (k + 1) → ℝ)
    (fHatL fHatR : ℝ) : dgCompactWeakForm1D k Δx dU_dt fVec sVec fHatL fHatR =
      ((Δx / 2) • (dgMassMatrix k *ᵥ dU_dt) - (dgStiffnessMatrix k)ᵀ *ᵥ fVec =
        -(dgBoundaryMatrix k *ᵥ boundaryFluxStar k fHatL fHatR) +
          (Δx / 2) • (dgMassMatrix k *ᵥ sVec)) := by rfl
@[simp, grind =] theorem dgCompactWeakForm1D_iff (k : ℕ) (Δx : ℝ)
    (dU_dt fVec sVec : Fin (k + 1) → ℝ) (fHatL fHatR : ℝ) :
    dgCompactWeakForm1D k Δx dU_dt fVec sVec fHatL fHatR ↔
      (Δx / 2) • (dgMassMatrix k *ᵥ dU_dt) - (dgStiffnessMatrix k)ᵀ *ᵥ fVec =
        -(dgBoundaryMatrix k *ᵥ boundaryFluxStar k fHatL fHatR) +
          (Δx / 2) • (dgMassMatrix k *ᵥ sVec) := by rfl

/-- Scalar compact strong DG matrix form `(Δx / 2) dU/dt + D f = M⁻¹ B (f - f_*) + (Δx / 2) S`. -/
noncomputable def dgCompactStrongForm1D (k : ℕ) (Δx : ℝ) (dU_dt fVec sVec : Fin (k + 1) → ℝ)
    (fHatL fHatR : ℝ) : Prop :=
  (Δx / 2) • dU_dt + gllDiffMatrix k *ᵥ fVec =
    ((dgMassMatrix k)⁻¹ * dgBoundaryMatrix k) *ᵥ (fVec - boundaryFluxStar k fHatL fHatR) +
      (Δx / 2) • sVec
theorem dgCompactStrongForm1D_def (k : ℕ) (Δx : ℝ) (dU_dt fVec sVec : Fin (k + 1) → ℝ)
    (fHatL fHatR : ℝ) : dgCompactStrongForm1D k Δx dU_dt fVec sVec fHatL fHatR =
      ((Δx / 2) • dU_dt + gllDiffMatrix k *ᵥ fVec =
        ((dgMassMatrix k)⁻¹ * dgBoundaryMatrix k) *ᵥ (fVec - boundaryFluxStar k fHatL fHatR) +
          (Δx / 2) • sVec) := by rfl
@[simp, grind =] theorem dgCompactStrongForm1D_iff (k : ℕ) (Δx : ℝ)
    (dU_dt fVec sVec : Fin (k + 1) → ℝ) (fHatL fHatR : ℝ) :
    dgCompactStrongForm1D k Δx dU_dt fVec sVec fHatL fHatR ↔
      (Δx / 2) • dU_dt + gllDiffMatrix k *ᵥ fVec =
        ((dgMassMatrix k)⁻¹ * dgBoundaryMatrix k) *ᵥ (fVec - boundaryFluxStar k fHatL fHatR) +
          (Δx / 2) • sVec := by rfl

/-- Equivalence between the scalar compact weak and compact strong DG forms for `1 ≤ k`. -/
theorem dgCompactWeakForm1D_iff_strong {k : ℕ} (hk : 1 ≤ k) (Δx : ℝ)
    (dU_dt fVec sVec : Fin (k + 1) → ℝ) (fHatL fHatR : ℝ) :
    dgCompactWeakForm1D k Δx dU_dt fVec sVec fHatL fHatR ↔
      dgCompactStrongForm1D k Δx dU_dt fVec sVec fHatL fHatR := by
  rw [dgCompactWeakForm1D_iff, dgCompactStrongForm1D_iff]
  have hS_tr : (dgStiffnessMatrix k)ᵀ =
      dgBoundaryMatrix k - dgMassMatrix k * gllDiffMatrix k := by
    have hsbp := (dg_sbp_identity hk).2
    nth_rw 1 [(dgStiffnessMatrix_eq_mul k).1] at hsbp; exact eq_sub_of_add_eq' hsbp
  have hM_mul_inv : dgMassMatrix k * (dgMassMatrix k)⁻¹ = 1 := by
    rw [inv_dgMassMatrix_eq_diagonal hk, dgMassMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (DiscontinuousGalerkin.gllRefWeights_pos hk i).ne'
    · simp [hij]
  have hinv_mul_M : (dgMassMatrix k)⁻¹ * dgMassMatrix k = 1 := by
    rw [inv_dgMassMatrix_eq_diagonal hk, dgMassMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (DiscontinuousGalerkin.gllRefWeights_pos hk i).ne'
    · simp [hij]
  constructor
  · intro hweak
    have hweak' : (Δx / 2) • (dgMassMatrix k *ᵥ dU_dt) +
        (dgMassMatrix k * gllDiffMatrix k) *ᵥ fVec =
        dgBoundaryMatrix k *ᵥ (fVec - boundaryFluxStar k fHatL fHatR) +
          (Δx / 2) • (dgMassMatrix k *ᵥ sVec) := by
      rw [hS_tr, Matrix.sub_mulVec] at hweak
      ext j; have hj := congrFun hweak j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_sub] at hj ⊢; linarith
    have hmul := congrArg ((dgMassMatrix k)⁻¹ *ᵥ ·) hweak'
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hinv_mul_M, Matrix.one_mul, Matrix.one_mulVec] using hmul
  · intro hstrong
    have hmul := congrArg (dgMassMatrix k *ᵥ ·) hstrong
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hM_mul_inv, Matrix.one_mul, Matrix.mulVec_sub] at hmul
    rw [hS_tr, Matrix.sub_mulVec]
    ext j; have hj := congrFun hmul j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hj ⊢; linarith

/-- 18-component nodal strong-form DG system on a single element. -/
noncomputable def dgElementSystem1D (k : ℕ) (Δx : ℝ)
    (dU_dt fxNode sNode : Fin (k + 1) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) : Prop :=
  ∀ j : Fin (k + 1), (Δx / 2) • dU_dt j + ∑ m : Fin (k + 1), gllDiffMatrix k j m • fxNode m =
    (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
      (fxNode j - boundaryFluxStar k fHatL fHatR j) + (Δx / 2) • sNode j
theorem dgElementSystem1D_def (k : ℕ) (Δx : ℝ)
    (dU_dt fxNode sNode : Fin (k + 1) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) :
    dgElementSystem1D k Δx dU_dt fxNode sNode fHatL fHatR = ∀ j : Fin (k + 1),
      (Δx / 2) • dU_dt j + ∑ m : Fin (k + 1), gllDiffMatrix k j m • fxNode m =
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (fxNode j - boundaryFluxStar k fHatL fHatR j) + (Δx / 2) • sNode j := by rfl
@[simp, grind =] theorem dgElementSystem1D_iff (k : ℕ) (Δx : ℝ)
    (dU_dt fxNode sNode : Fin (k + 1) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) :
    dgElementSystem1D k Δx dU_dt fxNode sNode fHatL fHatR ↔ ∀ j : Fin (k + 1),
      (Δx / 2) • dU_dt j + ∑ m : Fin (k + 1), gllDiffMatrix k j m • fxNode m =
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (fxNode j - boundaryFluxStar k fHatL fHatR j) + (Δx / 2) • sNode j := by rfl

/-- Componentwise equivalence between `dgElementSystem1D` and 18 scalar `dgCompactStrongForm1D`
equations for `1 ≤ k`. -/
theorem dgElementSystem1D_iff_forall_compactStrong {k : ℕ} (hk : 1 ≤ k) (Δx : ℝ)
    (dU_dt fxNode sNode : Fin (k + 1) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) :
    dgElementSystem1D k Δx dU_dt fxNode sNode fHatL fHatR ↔
      ∀ c : Fin 18, dgCompactStrongForm1D k Δx (fun j ↦ dU_dt j c) (fun j ↦ fxNode j c)
        (fun j ↦ sNode j c) (fHatL c) (fHatR c) := by
  rw [dgElementSystem1D_iff]
  simp_rw [dgCompactStrongForm1D_iff, inv_dgMassMatrix_eq_diagonal hk, dgBoundaryMatrix_def,
    Matrix.diagonal_mul_diagonal, funext_iff]
  rw [forall_comm]
  refine forall_congr' fun c ↦ forall_congr' fun j ↦ ?_
  have hbst : boundaryFluxStar k fHatL fHatR j c = boundaryFluxStar k (fHatL c) (fHatR c) j := by
    simp only [boundaryFluxStar_apply]; split_ifs <;> rfl
  have hmv : (gllDiffMatrix k *ᵥ fun m ↦ fxNode m c) j =
      ∑ m : Fin (k + 1), gllDiffMatrix k j m * fxNode m c := rfl
  have hdiag : (Matrix.diagonal (fun i ↦ (DiscontinuousGalerkin.gllRefWeights k i)⁻¹ *
        boundaryTau k i) *ᵥ
      ((fun m ↦ fxNode m c) - boundaryFluxStar k (fHatL c) (fHatR c))) j =
      (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) *
        (fxNode j c - boundaryFluxStar k (fHatL c) (fHatR c) j) := by
    rw [Matrix.mulVec_diagonal]; simp [div_eq_inv_mul, mul_comm]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply, hbst, hmv,
    hdiag]

/-- Generic `n`-component nodal block strong-form DG equation (repaired with `fxαNode m` in the
`D_{jm}` sum and `sαNode j` at node `j`). -/
noncomputable def dgElementBlockStrong1D {n : ℕ} (k : ℕ) (Δx : ℝ)
    (dUα_dt fxαNode sαNode : Fin (k + 1) → Fin n → ℝ) (fHatαL fHatαR : Fin n → ℝ) : Prop :=
  ∀ j : Fin (k + 1), (Δx / 2) • dUα_dt j + ∑ m : Fin (k + 1), gllDiffMatrix k j m • fxαNode m =
    (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
      (fxαNode j - boundaryFluxStar k fHatαL fHatαR j) + (Δx / 2) • sαNode j
theorem dgElementBlockStrong1D_def {n : ℕ} (k : ℕ) (Δx : ℝ)
    (dUα_dt fxαNode sαNode : Fin (k + 1) → Fin n → ℝ) (fHatαL fHatαR : Fin n → ℝ) :
    dgElementBlockStrong1D k Δx dUα_dt fxαNode sαNode fHatαL fHatαR = ∀ j : Fin (k + 1),
      (Δx / 2) • dUα_dt j + ∑ m : Fin (k + 1), gllDiffMatrix k j m • fxαNode m =
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (fxαNode j - boundaryFluxStar k fHatαL fHatαR j) + (Δx / 2) • sαNode j := by rfl
@[simp, grind =] theorem dgElementBlockStrong1D_iff {n : ℕ} (k : ℕ) (Δx : ℝ)
    (dUα_dt fxαNode sαNode : Fin (k + 1) → Fin n → ℝ) (fHatαL fHatαR : Fin n → ℝ) :
    dgElementBlockStrong1D k Δx dUα_dt fxαNode sαNode fHatαL fHatαR ↔ ∀ j : Fin (k + 1),
      (Δx / 2) • dUα_dt j + ∑ m : Fin (k + 1), gllDiffMatrix k j m • fxαNode m =
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (fxαNode j - boundaryFluxStar k fHatαL fHatαR j) + (Δx / 2) • sαNode j := by rfl

private lemma blockProj_nodal_eq {n : ℕ} (proj : Fin n → Fin 18) (k : ℕ) (Δx : ℝ)
    (dU_dt fxNode sNode : Fin (k + 1) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ)
    (j : Fin (k + 1)) :
    let L : (Fin 18 → ℝ) → (Fin n → ℝ) := fun U r ↦ U (proj r)
    (L ((Δx / 2) • dU_dt j + ∑ m, gllDiffMatrix k j m • fxNode m) =
      L ((boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
        (fxNode j - boundaryFluxStar k fHatL fHatR j) + (Δx / 2) • sNode j)) ↔
      (Δx / 2) • L (dU_dt j) + ∑ m, gllDiffMatrix k j m • L (fxNode m) =
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (L (fxNode j) - boundaryFluxStar k (L fHatL) (L fHatR) j) + (Δx / 2) • L (sNode j) := by
  intro L
  have hbst : L (boundaryFluxStar k fHatL fHatR j) =
      boundaryFluxStar k (L fHatL) (L fHatR) j := by
    ext r; simp only [L, boundaryFluxStar_apply]; split_ifs <;> rfl
  have hlhs : L ((Δx / 2) • dU_dt j + ∑ m, gllDiffMatrix k j m • fxNode m) =
      (Δx / 2) • L (dU_dt j) + ∑ m, gllDiffMatrix k j m • L (fxNode m) := by
    ext r; simp [L, Finset.sum_apply]
  have hrhs : L ((boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
      (fxNode j - boundaryFluxStar k fHatL fHatR j) + (Δx / 2) • sNode j) =
      (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
        (L (fxNode j) - boundaryFluxStar k (L fHatL) (L fHatR) j) + (Δx / 2) • L (sNode j) := by
    rw [← hbst]; ext r; simp [L]
  rw [hlhs, hrhs]

/-- Equivalence between the 18-component nodal strong-form system and the repaired ion, electron,
and Maxwell blockwise strong-form systems. -/
theorem dgElementSystem1D_iff_blocksRepaired (k : ℕ) (Δx : ℝ)
    (dU_dt fxNode sNode : Fin (k + 1) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ) :
    dgElementSystem1D k Δx dU_dt fxNode sNode fHatL fHatR ↔
      dgElementBlockStrong1D k Δx (fluidIonBlock ∘ dU_dt) (fluidIonBlock ∘ fxNode)
          (fluidIonBlock ∘ sNode) (fluidIonBlock fHatL) (fluidIonBlock fHatR) ∧
        dgElementBlockStrong1D k Δx (fluidElectronBlock ∘ dU_dt) (fluidElectronBlock ∘ fxNode)
          (fluidElectronBlock ∘ sNode) (fluidElectronBlock fHatL) (fluidElectronBlock fHatR) ∧
        dgElementBlockStrong1D k Δx (maxwellBlock ∘ dU_dt) (maxwellBlock ∘ fxNode)
          (maxwellBlock ∘ sNode) (maxwellBlock fHatL) (maxwellBlock fHatR) := by
  rw [dgElementSystem1D_iff, dgElementBlockStrong1D_iff, dgElementBlockStrong1D_iff,
    dgElementBlockStrong1D_iff, ← forall_and, ← forall_and]
  refine forall_congr' fun j ↦ ?_
  rw [← fin18OfBlocks_blocks ((Δx / 2) • dU_dt j + ∑ m, gllDiffMatrix k j m • fxNode m),
    ← fin18OfBlocks_blocks ((boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
      (fxNode j - boundaryFluxStar k fHatL fHatR j) + (Δx / 2) • sNode j),
    fin18OfBlocks_inj, fluidIonBlock_def, fluidElectronBlock_def, maxwellBlock_def]
  exact and_congr (blockProj_nodal_eq _ k Δx dU_dt fxNode sNode fHatL fHatR j)
    (and_congr (blockProj_nodal_eq _ k Δx dU_dt fxNode sNode fHatL fHatR j)
      (blockProj_nodal_eq _ k Δx dU_dt fxNode sNode fHatL fHatR j))

end MatricesAndCompactForms

/-! ### 4. Physical-Cell FSBP Operator, `k`-th Order Volume Accuracy & Consistent Entropy Flux -/
section PhysicalFSBPAndAccuracy

/-- Physical-cell GLL quadrature nodes `x_i(ξ_j)` on `[xL, xR]`. -/
noncomputable def gllCellNodes (xL xR : ℝ) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  cellRefMap xL xR (gllRefNodes k j)
theorem gllCellNodes_def (xL xR : ℝ) (k : ℕ) :
    gllCellNodes xL xR k = fun j ↦ cellRefMap xL xR (gllRefNodes k j) := by rfl
@[simp, grind =] theorem gllCellNodes_apply (xL xR : ℝ) (k : ℕ) (j : Fin (k + 1)) :
    gllCellNodes xL xR k j = cellRefMap xL xR (gllRefNodes k j) := by rfl

/-- Physical-cell GLL quadrature weights `(Δx / 2) * ω_j`. -/
noncomputable def gllCellWeights (Δx : ℝ) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (Δx / 2) * DiscontinuousGalerkin.gllRefWeights k j
theorem gllCellWeights_def (Δx : ℝ) (k : ℕ) :
    gllCellWeights Δx k = fun j ↦ (Δx / 2) * DiscontinuousGalerkin.gllRefWeights k j := by rfl
@[simp, grind =] theorem gllCellWeights_apply (Δx : ℝ) (k : ℕ) (j : Fin (k + 1)) :
    gllCellWeights Δx k j = (Δx / 2) * DiscontinuousGalerkin.gllRefWeights k j := by rfl

/-- Physical-cell GLL differentiation matrix `(2 / Δx) • D`. -/
noncomputable def gllCellDiffMatrix (Δx : ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (2 / Δx) • gllDiffMatrix k
theorem gllCellDiffMatrix_def (Δx : ℝ) (k : ℕ) :
    gllCellDiffMatrix Δx k = (2 / Δx) • gllDiffMatrix k := by rfl
@[simp, grind =] theorem gllCellDiffMatrix_apply (Δx : ℝ) (k : ℕ) (i j : Fin (k + 1)) :
    gllCellDiffMatrix Δx k i j = (2 / Δx) * gllDiffMatrix k i j := by rfl

/-- Sum of `gllCellWeights Δx k` equals `Δx` for `1 ≤ k`. -/
theorem sum_gllCellWeights {k : ℕ} (hk : 1 ≤ k) (Δx : ℝ) :
    ∑ j : Fin (k + 1), gllCellWeights Δx k j = Δx := by
  simp_rw [gllCellWeights_apply, ← Finset.mul_sum, DiscontinuousGalerkin.sum_gllRefWeights hk]
  ring

/-- For `1 ≤ k` and `xL < xR`, `gllCellNodes xL xR k` forms a closed strictly increasing grid on
`[xL, xR]`. -/
theorem isClosedGrid_gllCellNodes {xL xR : ℝ} {k : ℕ} (hk : 1 ≤ k) (h : xL < xR) :
    IsClosedGrid xL xR (gllCellNodes xL xR k) := by
  rw [isClosedGrid_iff]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [gllCellNodes_def]; exact (strictMono_cellRefMap h).comp (strictMono_gllRefNodes hk)
  · rw [gllCellNodes_apply]; change cellRefMap xL xR (gllRefNodes k 0) = xL
    rw [gllRefNodes_zero, cellRefMap_neg_one]
  · rw [gllCellNodes_apply]; change cellRefMap xL xR (gllRefNodes k (Fin.last k)) = xR
    rw [gllRefNodes_last hk, cellRefMap_one]

/-- Scale-invariance of the stiffness matrix `(gllCellWeights Δx k, gllCellDiffMatrix Δx k)`. -/
theorem stiffnessMatrix_gllCell {Δx : ℝ} (hΔx : Δx ≠ 0) (k : ℕ) :
    stiffnessMatrix (gllCellWeights Δx k) (gllCellDiffMatrix Δx k) =
      stiffnessMatrix (DiscontinuousGalerkin.gllRefWeights k) (gllDiffMatrix k) := by
  ext i j; rw [stiffnessMatrix_apply, stiffnessMatrix_apply, gllCellWeights_apply,
    gllCellDiffMatrix_apply]; field_simp [hΔx]

/-- For `1 ≤ k` and `xL < xR`, `(gllCellWeights (xR - xL) k, gllCellDiffMatrix (xR - xL) k)` is a
`(polySubmodule k)`-exact FSBP operator on `gllCellNodes xL xR k`. -/
theorem isFSBPOperator_gllCell {xL xR : ℝ} {k : ℕ} (hk : 1 ≤ k) (h : xL < xR) :
    IsFSBPOperator (polySubmodule k) (gllCellNodes xL xR k) (gllCellWeights (xR - xL) k)
      (gllCellDiffMatrix (xR - xL) k) := by
  have hΔx : 0 < xR - xL := sub_pos.mpr h
  rw [isFSBPOperator_iff]
  refine ⟨?_, fun i ↦ by
    rw [gllCellWeights_apply]
    exact mul_pos (div_pos hΔx two_pos) (DiscontinuousGalerkin.gllRefWeights_pos hk i), ?_⟩
  · intro u hu
    rcases (mem_polySubmodule_iff k u).mp hu with ⟨p, hp, rfl⟩
    let aff : Polynomial ℝ :=
      Polynomial.C ((xL + xR) / 2) + Polynomial.C ((xR - xL) / 2) * Polynomial.X
    let q : Polynomial ℝ := p.comp aff
    have haff_deg : aff.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    have hq_deg : q.natDegree ≤ k :=
      Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ haff_deg).trans (by simpa))
    have heval : (fun r ↦ q.eval (gllRefNodes k r)) =
        nodalEval (gllCellNodes xL xR k) (fun t ↦ p.eval t) := by
      ext r; simp [q, aff, Polynomial.eval_comp, nodalEval_apply, gllCellNodes_apply,
        cellRefMap_apply]
    have hmul := gllDiffMatrix_mulVec_eval_poly (P := k) hq_deg
    have hq_deriv : q.derivative = p.derivative.comp aff * Polynomial.C ((xR - xL) / 2) := by
      simp only [q, aff, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_C, Polynomial.derivative_C_mul, Polynomial.derivative_X,
        zero_add, mul_one]; ring
    ext j; rw [gllCellDiffMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← heval,
      congrFun hmul j, hq_deriv, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
      nodalDeriv_apply, (p.hasDerivAt (gllCellNodes xL xR k j)).deriv]
    have haff_ev : aff.eval (gllRefNodes k j) = gllCellNodes xL xR k j := by
      simp [aff, gllCellNodes_apply, cellRefMap_apply]
    rw [haff_ev]; field_simp [hΔx.ne']
  · rw [stiffnessMatrix_gllCell hΔx.ne' k]; exact gll_sbp_identity hk

/-- Explicit identity matching `fluxDiffRHS` on `(gllCellWeights Δx k, gllCellDiffMatrix Δx k)`
with the paper's nodal flux-differencing and `τ_j / ω_j` SAT penalty expression. -/
theorem fluxDiffRHS_gllCell_eq {m k : ℕ} (hk : 1 ≤ k) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (f : (Fin m → ℝ) → Fin m → ℝ) (fVol : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (fHatL fHatR : Fin m → ℝ) (u : Fin (k + 1) → Fin m → ℝ) (j : Fin (k + 1)) :
    fluxDiffRHS (gllCellWeights Δx k) (gllCellDiffMatrix Δx k) f fVol fHatL fHatR u j =
      -(2 / Δx) • ((2 : ℝ) • ∑ r : Fin (k + 1), gllDiffMatrix k j r • fVol (u j) (u r) -
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (f (u j) - boundaryFluxStar k fHatL fHatR j)) := by
  have hN : 2 ≤ k + 1 := by omega
  have hpen : boundaryPenalty (gllCellWeights Δx k) f fHatL fHatR u j =
      (2 / Δx) • ((boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
        (f (u j) - boundaryFluxStar k fHatL fHatR j)) := by
    by_cases hj0 : j.1 = 0
    · rw [(Fin.ext hj0 : j = ⟨0, by omega⟩), boundaryPenalty_zero hN]; ext c
      have hω := (DiscontinuousGalerkin.gllRefWeights_pos hk ⟨0, by omega⟩).ne'
      simp only [gllCellWeights_apply, boundaryTau_apply, boundaryFluxStar_apply, ↓reduceIte,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hΔx, hω]; ring
    · by_cases hjk : j.1 = k
      · rw [(Fin.ext (by simp [hjk]) : j = ⟨k + 1 - 1, by omega⟩), boundaryPenalty_last hN]; ext c
        have hω := (DiscontinuousGalerkin.gllRefWeights_pos hk ⟨k + 1 - 1, by omega⟩).ne'
        simp only [gllCellWeights_apply, boundaryTau_apply, boundaryFluxStar_apply,
          show k + 1 - 1 = k by omega, show k ≠ 0 by omega, ↓reduceIte,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hΔx, hω]
      · rw [boundaryPenalty_interior _ _ _ _ _ (Nat.pos_of_ne_zero hj0) (by omega)]
        simp [boundaryTau_apply, hj0, hjk]
  rw [fluxDiffRHS_apply, hpen]; ext c
  simp only [fluxDiffVolume_apply_coord, gllCellDiffMatrix_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  have hsum : (∑ r : Fin (k + 1), 2 * ((2 / Δx) * gllDiffMatrix k j r) * fVol (u j) (u r) c) =
      (2 / Δx) * (2 * ∑ r : Fin (k + 1), gllDiffMatrix k j r * fVol (u j) (u r) c) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma gllCell_scalar_diff_accuracy {k : ℕ} (hk : 1 ≤ k) {xL xR M : ℝ}
    (h : xL < xR) (hM0 : 0 ≤ M) {g : ℝ → ℝ}
    (hg : ∀ y ∈ Set.Icc xL xR, ContDiffAt ℝ (k + 1) g y)
    (hM : ∀ y ∈ Set.Icc xL xR, |iteratedDeriv (k + 1) g y| ≤ M) (j : Fin (k + 1)) :
    |(2 / (xR - xL)) * (∑ r : Fin (k + 1), gllDiffMatrix k j r * g (gllCellNodes xL xR k r)) -
        deriv g (gllCellNodes xL xR k j)| ≤
      (2 * matrixLinftyNorm (gllDiffMatrix k) / ((k + 1).factorial : ℝ)) * M *
        (xR - xL) ^ k := by
  have hΔx : 0 < xR - xL := sub_pos.mpr h
  have hgrid := isClosedGrid_gllCellNodes hk h
  set x₀ := gllCellNodes xL xR k j
  let P : Polynomial ℝ := ∑ n ∈ Finset.range (k + 1),
    Polynomial.C ((n.factorial : ℝ)⁻¹ * iteratedDeriv n g x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ n
  have hP_deg : P.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun n hn ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have hP_eval (x : ℝ) : P.eval x = taylorWithinEval g k Set.univ x₀ x := by
    rw [taylor_within_apply]; simp only [P, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, iteratedDerivWithin_univ,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP_deriv : deriv (fun x ↦ P.eval x) x₀ = deriv g x₀ := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hd := hasDerivAt_taylorWithinEval_succ g (k - 1) (s := Set.univ) (x₀ := x₀) (x := x₀)
    rw [← hk_eq, taylorWithinEval_self, derivWithin_univ] at hd
    simp_rw [hP_eval]; exact hd.deriv
  have hexact := congrFun
    ((isFSBPOperator_gllCell hk h).exact ((mem_polySubmodule_iff k _).mpr ⟨P, hP_deg, rfl⟩)) j
  rw [nodalDeriv_apply, hP_deriv, gllCellDiffMatrix_def, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at hexact
  have hdiff_eq : (2 / (xR - xL)) *
        (∑ r : Fin (k + 1), gllDiffMatrix k j r * g (gllCellNodes xL xR k r)) - deriv g x₀ =
      (2 / (xR - xL)) * ((gllDiffMatrix k *ᵥ fun r ↦ g (gllCellNodes xL xR k r) -
        P.eval (gllCellNodes xL xR k r)) j) := by
    rw [← hexact, ← mul_sub]; congr 1
    simp only [Matrix.mulVec, dotProduct, nodalEval_apply, ← Finset.sum_sub_distrib, mul_sub]
  have herr_bound : ∀ r : Fin (k + 1),
      |g (gllCellNodes xL xR k r) - P.eval (gllCellNodes xL xR k r)| ≤
        M * (xR - xL) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun r ↦ by
    have hsub_Icc := Set.uIcc_subset_Icc (hgrid.mem_Icc j) (hgrid.mem_Icc r)
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := k) (M := M)
      (x₀ := x₀) (x := gllCellNodes xL xR k r) (fun t ht ↦ hg t (hsub_Icc ht))
      (fun t ht ↦ hM t (hsub_Icc (Set.Ioo_subset_Icc_self ht)))
    rw [hP_eval]
    exact hrem.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hgrid.abs_sub_le r j) (k + 1)) hM0) (Nat.cast_nonneg _))
  have hmv := abs_mulVec_le_matrixLinftyNorm (gllDiffMatrix k) (by positivity) herr_bound j
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos two_pos hΔx)]
  calc (2 / (xR - xL)) * |(gllDiffMatrix k *ᵥ fun r ↦ g (gllCellNodes xL xR k r) -
          P.eval (gllCellNodes xL xR k r)) j|
      ≤ (2 / (xR - xL)) * (matrixLinftyNorm (gllDiffMatrix k) *
          (M * (xR - xL) ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hmv (div_pos two_pos hΔx).le
    _ = (2 * matrixLinftyNorm (gllDiffMatrix k) / ((k + 1).factorial : ℝ)) * M *
          (xR - xL) ^ k := by
        have hfac : ((k + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        rw [pow_succ]; field_simp [hΔx.ne', hfac]

private noncomputable def partialY (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun ξ ↦ G (q.1, ξ)) q.2

private lemma partialY_iterate_eq_iteratedDeriv (n : ℕ) (G : ℝ × ℝ → ℝ) (x y : ℝ) :
    (partialY^[n] G) (x, y) = iteratedDeriv n (fun ξ ↦ G (x, ξ)) y := by
  induction n generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', partialY, iteratedDeriv_succ]
    exact congrArg (fun h ↦ deriv h y) (funext fun ξ ↦ ih ξ)

private lemma contDiffOn_partialY_of_isOpen {W : Set (ℝ × ℝ)} (hW : IsOpen W) {m : ℕ}
    {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) G W) :
    ContDiffOn ℝ (m : ℕ∞ω) (partialY G) W := by
  have hev : ContDiffOn ℝ (m : ℕ∞ω) (fun q ↦ fderiv ℝ G q (0, 1)) W :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hG.fderiv_of_isOpen hW (by norm_cast))
  refine hev.congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ G q :=
    (hG.contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_cast)
  have hcurve : HasDerivAt (fun ξ : ℝ ↦ (q.1, ξ)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  change deriv (G ∘ fun ξ ↦ (q.1, ξ)) q.2 = _
  exact (hd.hasFDerivAt.comp_hasDerivAt q.2 hcurve).deriv

private lemma continuousOn_partialY_iterate_of_isOpen {W : Set (ℝ × ℝ)} (hW : IsOpen W) :
    ∀ (n : ℕ) {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n : ℕ∞ω) G W → ContinuousOn (partialY^[n] G) W
  | 0, _, hG => hG.continuousOn
  | n + 1, G, hG => by
    rw [Function.iterate_succ]
    exact continuousOn_partialY_iterate_of_isOpen hW n (contDiffOn_partialY_of_isOpen hW hG)

/-- Explicit `ContDiffOn` `k`-th order volume flux-differencing accuracy bound on `[a, b]` for any
consistent, symmetric, `C^{k+1}` two-point volume flux `fVol` and `C^{k+1}` profile `u`. -/
theorem gllVolumeFlux_accuracy_on_open {m k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (Fin m → ℝ)} (hΩ : IsOpen Ω)
    {f : (Fin m → ℝ) → Fin m → ℝ}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    (hcons : IsConsistentFlux Ω f fVol) (hsym : IsSymmetricFlux Ω fVol)
    (hfVol : ContDiffOn ℝ (k + 1) (Function.uncurry fVol) (Ω ×ˢ Ω))
    {a b : ℝ} {U_dom : Set ℝ} (hU : IsOpen U_dom)
    (habU : Set.Icc a b ⊆ U_dom) {u : ℝ → Fin m → ℝ}
    (hu : ContDiffOn ℝ (k + 1) u U_dom) (huΩ : ∀ x ∈ Set.Icc a b, u x ∈ Ω) :
    ∃ C ≥ 0, ∀ xL xR : ℝ, a ≤ xL → xL < xR → xR ≤ b →
      ∀ j : Fin (k + 1), ∀ c : Fin m,
        |(2 / (xR - xL)) *
            (2 * ∑ r : Fin (k + 1),
              gllDiffMatrix k j r *
                fVol (u (gllCellNodes xL xR k j)) (u (gllCellNodes xL xR k r)) c) -
          deriv (fun ξ ↦ f (u ξ) c) (gllCellNodes xL xR k j)| ≤
          C * (xR - xL) ^ k := by
  let V : Set ℝ := U_dom ∩ u ⁻¹' Ω
  have hV_open : IsOpen V := hu.continuousOn.isOpen_inter_preimage hU hΩ
  have habV : Set.Icc a b ⊆ V := fun x hx ↦ ⟨habU hx, huΩ x hx⟩
  have huV : ContDiffOn ℝ (k + 1) u V := hu.mono Set.inter_subset_left
  let Fc (c : Fin m) (q : ℝ × ℝ) : ℝ := 2 * fVol (u q.1) (u q.2) c
  have hFc (c : Fin m) : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (Fc c) (V ×ˢ V) := by
    have hprod : ContDiffOn ℝ (k + 1) (fun q : ℝ × ℝ ↦ (u q.1, u q.2)) (V ×ˢ V) :=
      (huV.comp contDiff_fst.contDiffOn fun _ (hq : _ ∈ V ×ˢ V) ↦ hq.1).prodMk
        (huV.comp contDiff_snd.contDiffOn fun _ (hq : _ ∈ V ×ˢ V) ↦ hq.2)
    have hfcomp : ContDiffOn ℝ (k + 1) (fun q : ℝ × ℝ ↦ fVol (u q.1) (u q.2)) (V ×ˢ V) :=
      hfVol.comp hprod fun _ (hq : _ ∈ V ×ˢ V) ↦ ⟨hq.1.2, hq.2.2⟩
    have hmul : ContDiffOn ℝ (k + 1) (Fc c) (V ×ˢ V) :=
      (contDiffOn_const (c := (2 : ℝ))).mul (contDiffOn_pi.mp hfcomp c)
    simpa using hmul
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hex_c (c : Fin m) : ∃ Mc : ℝ, ∀ q ∈ K, |(partialY^[k + 1] (Fc c)) q| ≤ Mc := by
    have hcont : ContinuousOn (partialY^[k + 1] (Fc c)) K :=
      (continuousOn_partialY_iterate_of_isOpen (hV_open.prod hV_open) (k + 1) (hFc c)).mono
        (Set.prod_mono habV habV)
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (E := ℝ) hcont
    exact ⟨Mc, fun q hq ↦ Real.norm_eq_abs _ ▸ hMc q hq⟩
  let M : ℝ := ∑ c : Fin m, max (Classical.choose (hex_c c)) 0
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hMc_le (c : Fin m) {q : ℝ × ℝ} (hq : q ∈ K) : |(partialY^[k + 1] (Fc c)) q| ≤ M :=
    ((Classical.choose_spec (hex_c c) q hq).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun d _ ↦ le_max_right (Classical.choose (hex_c d)) 0)
        (Finset.mem_univ c))
  let C : ℝ := (2 * matrixLinftyNorm (gllDiffMatrix k) / ((k + 1).factorial : ℝ)) * M
  have hC0 : 0 ≤ C := mul_nonneg
    (div_nonneg (mul_nonneg zero_le_two (matrixLinftyNorm_nonneg _)) (Nat.cast_nonneg _)) hM0
  refine ⟨C, hC0, fun xL xR haxL hxLR hxRb j c ↦ ?_⟩
  have hcell_sub : Set.Icc xL xR ⊆ Set.Icc a b := Set.Icc_subset_Icc haxL hxRb
  set x₀ := gllCellNodes xL xR k j
  have hx₀_ab : x₀ ∈ Set.Icc a b := hcell_sub ((isClosedGrid_gllCellNodes hk hxLR).mem_Icc j)
  let gx : ℝ → ℝ := fun ξ ↦ Fc c (x₀, ξ)
  have hgx_smooth : ∀ y ∈ Set.Icc xL xR, ContDiffAt ℝ (k + 1) gx y := fun y hy ↦ by
    have hAt : ContDiffAt ℝ (k + 1) (Fc c) (x₀, y) := by
      simpa using (hFc c).contDiffAt
        ((hV_open.prod hV_open).mem_nhds ⟨habV hx₀_ab, habV (hcell_sub hy)⟩)
    exact hAt.comp y ((contDiff_const.prodMk contDiff_id).contDiffAt)
  have hgx_bound : ∀ y ∈ Set.Icc xL xR, |iteratedDeriv (k + 1) gx y| ≤ M := fun y hy ↦ by
    rw [← partialY_iterate_eq_iteratedDeriv (k + 1) (Fc c) x₀ y]
    exact hMc_le c ⟨hx₀_ab, hcell_sub hy⟩
  have hpos_exp : ((k : ℕ∞ω) + 1) ≠ 0 := by simp
  have hu_diff : DifferentiableAt ℝ u x₀ :=
    (hu.contDiffAt (hU.mem_nhds (habU hx₀_ab))).differentiableAt hpos_exp
  have hfVol_diff : DifferentiableAt ℝ (Function.uncurry fVol) (u x₀, u x₀) :=
    (hfVol.contDiffAt ((hΩ.prod hΩ).mem_nhds ⟨huΩ x₀ hx₀_ab, huΩ x₀ hx₀_ab⟩)).differentiableAt
      hpos_exp
  have hderiv_eq : deriv gx x₀ = deriv (fun ξ ↦ f (u ξ) c) x₀ :=
    deriv_two_mul_flux_right_apply_eq_deriv hu_diff (hΩ.mem_nhds (huΩ x₀ hx₀_ab))
      hcons hsym hfVol_diff c
  have hsum_eq :
      2 * ∑ r : Fin (k + 1), gllDiffMatrix k j r * fVol (u x₀) (u (gllCellNodes xL xR k r)) c =
        ∑ r : Fin (k + 1), gllDiffMatrix k j r * gx (gllCellNodes xL xR k r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp only [gx, Fc]; ring
  rw [hsum_eq, ← hderiv_eq]
  exact gllCell_scalar_diff_accuracy hk hxLR hM0 hgx_smooth hgx_bound j

/-- Consistent two-point numerical entropy flux
`F_{EC}^{ent}(uL, uR) = (1 / 2) * ((w uL + w uR) ⬝ᵥ fEC uL uR) - (1 / 2) * (ψ uL + ψ uR)`. -/
noncomputable def consistentEntropyFlux {m : ℕ} (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (ψ : (Fin m → ℝ) → ℝ)
    (uL uR : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((w uL + w uR) ⬝ᵥ fEC uL uR) - (1 / 2 : ℝ) * (ψ uL + ψ uR)
theorem consistentEntropyFlux_def {m : ℕ} (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (ψ : (Fin m → ℝ) → ℝ) :
    consistentEntropyFlux w fEC ψ = fun uL uR ↦
      (1 / 2 : ℝ) * ((w uL + w uR) ⬝ᵥ fEC uL uR) - (1 / 2 : ℝ) * (ψ uL + ψ uR) := by rfl
@[simp, grind =] theorem consistentEntropyFlux_apply {m : ℕ} (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (ψ : (Fin m → ℝ) → ℝ)
    (uL uR : Fin m → ℝ) : consistentEntropyFlux w fEC ψ uL uR =
      (1 / 2 : ℝ) * ((w uL + w uR) ⬝ᵥ fEC uL uR) - (1 / 2 : ℝ) * (ψ uL + ψ uR) := by rfl

/-- Consistency of `consistentEntropyFlux` with the physical entropy flux `F` along the diagonal
whenever `ψ = fluxPotential f F w` and `fEC u u = f u`. -/
theorem consistentEntropyFlux_self {m : ℕ} (f : (Fin m → ℝ) → Fin m → ℝ)
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) {u : Fin m → ℝ} (hf : fEC u u = f u) :
    consistentEntropyFlux w fEC (fluxPotential f F w) u u = F u := by
  rw [consistentEntropyFlux_apply, hf, add_dotProduct, fluxPotential_apply]; ring

/-- Symmetry of `consistentEntropyFlux` whenever `fEC uL uR = fEC uR uL`. -/
theorem consistentEntropyFlux_symm {m : ℕ} (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (ψ : (Fin m → ℝ) → ℝ)
    {uL uR : Fin m → ℝ} (hsym : fEC uL uR = fEC uR uL) :
    consistentEntropyFlux w fEC ψ uL uR = consistentEntropyFlux w fEC ψ uR uL := by
  rw [consistentEntropyFlux_apply, consistentEntropyFlux_apply, hsym, add_comm (w uL) (w uR),
    add_comm (ψ uL) (ψ uR)]

/-- Left Tadmor boundary identity: under `(w uR - w uL) ⬝ᵥ fEC uL uR = ψ uR - ψ uL`,
`ψ uL - w uL ⬝ᵥ fEC uL uR = -consistentEntropyFlux w fEC ψ uL uR`. -/
theorem tadmor_left_eq_neg_consistentEntropyFlux {m : ℕ} (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (ψ : (Fin m → ℝ) → ℝ)
    {uL uR : Fin m → ℝ} (htad : (w uR - w uL) ⬝ᵥ fEC uL uR = ψ uR - ψ uL) :
    ψ uL - w uL ⬝ᵥ fEC uL uR = -consistentEntropyFlux w fEC ψ uL uR := by
  rw [sub_dotProduct] at htad; rw [consistentEntropyFlux_apply, add_dotProduct]; linarith

/-- Right Tadmor boundary identity: under `(w uR - w uL) ⬝ᵥ fEC uL uR = ψ uR - ψ uL`,
`ψ uR - w uR ⬝ᵥ fEC uL uR = -consistentEntropyFlux w fEC ψ uL uR`. -/
theorem tadmor_right_eq_neg_consistentEntropyFlux {m : ℕ} (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (ψ : (Fin m → ℝ) → ℝ)
    {uL uR : Fin m → ℝ} (htad : (w uR - w uL) ⬝ᵥ fEC uL uR = ψ uR - ψ uL) :
    ψ uR - w uR ⬝ᵥ fEC uL uR = -consistentEntropyFlux w fEC ψ uL uR := by
  rw [sub_dotProduct] at htad; rw [consistentEntropyFlux_apply, add_dotProduct]; linarith

end PhysicalFSBPAndAccuracy

/-! ### 5. Non-Vacuity Witnesses -/
section Witnesses

/-- Concrete broken polynomial plasma state combining `samplePlasmaCons` with a quadratic
perturbation on the cleaning scalar `ψ` (component `17`). -/
noncomputable def sampleBrokenPolyPlasma (x : ℝ) : Fin 18 → ℝ :=
  Function.update samplePlasmaCons 17 (x ^ 2)
theorem sampleBrokenPolyPlasma_def (x : ℝ) :
    sampleBrokenPolyPlasma x = Function.update samplePlasmaCons 17 (x ^ 2) := by rfl
@[simp, grind =] theorem sampleBrokenPolyPlasma_apply (x : ℝ) (c : Fin 18) :
    sampleBrokenPolyPlasma x c = Function.update samplePlasmaCons 17 (x ^ 2) c := by rfl

/-- Non-vacuity witness: `sampleBrokenPolyPlasma` belongs to `IsBrokenPoly1D` for `k = 2` and maps
every point `x : ℝ` into the admissible two-fluid plasma domain `admissiblePlasmaConsSet`. -/
theorem sampleBrokenPolyPlasma_witness :
    IsBrokenPoly1D (uniformMesh1D 2 0 1 one_pos) 2 sampleBrokenPolyPlasma ∧
      ∀ x : ℝ, sampleBrokenPolyPlasma x ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
  refine ⟨fun _ c ↦ ?_, fun x ↦ ?_⟩
  · by_cases hc : c = 17
    · subst hc; refine ⟨Polynomial.X ^ 2, by simp, fun x _ ↦ ?_⟩
      rw [sampleBrokenPolyPlasma_apply, Function.update_self]; simp
    · refine ⟨Polynomial.C (samplePlasmaCons c), by simp, fun x _ ↦ ?_⟩
      rw [sampleBrokenPolyPlasma_apply, Function.update_of_ne hc, Polynomial.eval_C]
  · have hion : fluidIonBlock (sampleBrokenPolyPlasma x) = fluidIonBlock samplePlasmaCons := by
      ext r
      have hne : (⟨r.1, by omega⟩ : Fin 18) ≠ 17 := Fin.ext_iff.not.mpr (by simp; omega)
      rw [fluidIonBlock_apply, fluidIonBlock_apply, sampleBrokenPolyPlasma_apply,
        Function.update_of_ne hne]
    have hele : fluidElectronBlock (sampleBrokenPolyPlasma x) =
        fluidElectronBlock samplePlasmaCons := by
      ext r
      have hne : (⟨r.1 + 5, by omega⟩ : Fin 18) ≠ 17 := Fin.ext_iff.not.mpr (by simp; omega)
      rw [fluidElectronBlock_apply, fluidElectronBlock_apply, sampleBrokenPolyPlasma_apply,
        Function.update_of_ne hne]
    rw [mem_admissiblePlasmaConsSet, hion, hele, ← mem_admissiblePlasmaConsSet]
    exact samplePlasmaCons_mem_admissiblePlasmaConsSet

/-- Concrete `k = 2` physical-cell FSBP and steady-state compact strong/weak witness at
`samplePlasmaCons` on `[0, 2]`. -/
theorem gllCell_k2_samplePlasmaCons_witness :
    let f0 := plasmaFluxX (4 / 3) (4 / 3) 1 1 samplePlasmaCons
    IsFSBPOperator (polySubmodule 2) (gllCellNodes 0 2 2) (gllCellWeights 2 2)
        (gllCellDiffMatrix 2 2) ∧
      gllSubcellStep 2 2 = 2 ∧
      dgElementSystem1D 2 2 (fun _ ↦ 0) (fun _ ↦ f0) (fun _ ↦ 0) f0 f0 := by
  have hfsbp : IsFSBPOperator (polySubmodule 2) (gllCellNodes 0 2 2) (gllCellWeights 2 2)
      (gllCellDiffMatrix 2 2) := by
    simpa using isFSBPOperator_gllCell (xL := 0) (xR := 2) (k := 2) (by omega) (by norm_num)
  have hstep : gllSubcellStep 2 2 = 2 := by
    rw [gllSubcellStep_of_one_le (by omega), gllNodes_table_k2]; norm_num
  intro f0
  refine ⟨hfsbp, hstep, ?_⟩
  rw [dgElementSystem1D_iff]
  intro j
  have hpen : (boundaryTau 2 j / DiscontinuousGalerkin.gllRefWeights 2 j) •
      (f0 - boundaryFluxStar 2 f0 f0 j) = 0 := by
    fin_cases j <;> simp [boundaryTau_apply, boundaryFluxStar_apply]
  have hdiff : (∑ m : Fin 3, gllDiffMatrix 2 j m • f0) = 0 := by
    rw [← Finset.sum_smul, (dg_row_sum 2 j).1, zero_smul]
  rw [smul_zero, zero_add, hdiff, hpen, add_zero]

end Witnesses

end Papers.arxiv_2310_09566
