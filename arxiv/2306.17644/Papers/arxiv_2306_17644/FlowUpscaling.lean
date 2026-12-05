module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.PoreScaleModels

/-!
# Momentum Cell Equation and Auxiliary Velocity Cell Problems

Formalizes Section 3.2.2 (the leading-order momentum cell PDE, its expanded dilatation
equivalence, the pressure-driven and surface-tension-driven auxiliary velocity cell problems, and
linear velocity–pressure superposition) of Kelm, Bringedal, and Flemisch (`arXiv:2306.17644`,
2023-06-30 preprint), together with sign- and scaling-discrepancy witnesses.

## Main declarations

- **Momentum cell PDE & dilatation form**: `newtonViscousStress_vecMul_eq_toEuclideanLin`,
  `IsMomentumCellPDE`, `isMomentumCellPDE_def`, `isMomentumCellPDE_iff`,
  `isMomentumCellPDE_iff_dilatation`, `eq37_dilatation_sign_counterexample`.
- **Fluid-flow cell problems & decomposition**: `IsPressureCellSol`, `isPressureCellSol_def`,
  `isPressureCellSol_iff`, `IsSurfaceTensionCellSol`, `isSurfaceTensionCellSol_def`,
  `isSurfaceTensionCellSol_iff`, `velocity_decomposition_solves_cell_pde`,
  `literalPressureCellMomResidual`, `velocity_decomposition_sign_discrepancy`,
  `literalSurfaceCellMomResidual`, `surfaceTension_sign_discrepancy`,
  `surfaceCell_missing_re_discrepancy`, `cellProblem_missing_parens_discrepancy`.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  - `\label{sec:momentum_dilatation}`, `\label{eq:cell_mom_dilatation}`: `IsMomentumCellPDE`,
    `isMomentumCellPDE_iff_dilatation`, `eq37_dilatation_sign_counterexample`.
  - `\label{eq:velocity_decomposition}`,
    `\label{eq:two_scale_cell_interface}`: `IsPressureCellSol`, `IsSurfaceTensionCellSol`,
    `velocity_decomposition_solves_cell_pde`.

## Formalization Notes

1. `\label{eq:cell_mom_dilatation}` (line 956) prints
   `-\frac{\mu(u_0)}{\mathrm{Re}}(\nabla_y^2 v_0 - \frac{1}{3}\nabla_y(\nabla_y \cdot v_0))`
   with `-1/3` instead of `+1/3` (`eq37_dilatation_sign_counterexample`, repaired in
   `isMomentumCellPDE_iff_dilatation`).
2. `\label{eq:velocity_pressure}`, and `\label{eq:two_scale_cell_interface}`
   (lines 984–1020, 1106–1145) print a positive sign `+\frac{1}{\mathrm{Re}} \nabla_y \cdot (...)`
   for the viscous divergence on the RHS relative to `\label{eq:velocity_decomposition}`
   (`v_0 = -\sum_j w_j \partial_{x_j} p_0 - w_0`) and `\label{eq:twoscale_vel}`
   (`\bar{v}^{(k)} = -\mathcal{K}^{(k)}\nabla p_0 - \mathcal{M}^{(k)}`), inverting permeability
   signs and breaking superposition (`velocity_decomposition_sign_discrepancy`,
   `surfaceTension_sign_discrepancy`; repaired with `-re⁻¹ • divMatrix (...)`). They also omit
   parentheses around `2\varepsilon_y(w_j) - \frac{2}{3}(\nabla_y \cdot w_j)\mathbf{I}` inside
   `\mu(u_0)(...)` (`cellProblem_missing_parens_discrepancy`).
3. The omitted `1 / \mathrm{Re}` factor in the capillary force of `\label{eq:non-dim_momentum}`
   propagates into the unnumbered leading-order momentum equation (lines 938–946),
   `\label{eq:cell_mom_dilatation}` (line 960), `\label{eq:velocity_surface}` (line 1009), and
   `\label{eq:two_scale_cell_interface}` (line 1134), which print `\mathrm{Ca}^{-1}` instead of
   `(\mathrm{Re}\,\mathrm{Ca})^{-1}` (repaired with `(re * ca)⁻¹` in `IsMomentumCellPDE` and
   `IsSurfaceTensionCellSol`; `surfaceCell_missing_re_discrepancy`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter Function InnerProductSpace Laplacian MeasureTheory Set
open PaperLib.Analysis.PDE
open scoped ContDiff Matrix RealInnerProductSpace Topology

local notation3 "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Section 3.2.2 Momentum Cell PDE and Dilatation Form -/

section MomentumCellEquation

variable {d : ℕ}

/-- By symmetry of `newtonViscousStress`, left vector multiplication `w ᵥ* S`
agrees with right matrix-vector action `S.toEuclideanLin w`. -/
theorem newtonViscousStress_vecMul_eq_toEuclideanLin (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (w : ℝ^d) :
    (WithLp.equiv 2 (Fin d → ℝ)).symm
        (WithLp.ofLp w ᵥ* newtonViscousStress μ η A) =
      (newtonViscousStress μ η A).toEuclideanLin w := by
  ext i
  change (WithLp.ofLp w ᵥ* newtonViscousStress μ η A) i =
    (newtonViscousStress μ η A *ᵥ WithLp.ofLp w) i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, ← Matrix.transpose_apply (newtonViscousStress μ η A) j i,
    newtonViscousStress_transpose]

/-- Conservative stress-divergence form of the leading-order momentum cell equation on `Ω`,
with repaired `(re * ca)⁻¹` capillary prefactor. -/
def IsMomentumCellPDE (M euBar re ca xi : ℝ) (gradP₀ : ℝ^d) (Ω : Set (ℝ^d))
    (u₀ : ℝ^d → ℝ) (v₀ : ℝ^d → ℝ^d) (p₁ : ℝ^d → ℝ) : Prop :=
  ContDiffOn ℝ 2 u₀ Ω ∧ ContDiffOn ℝ 2 v₀ Ω ∧ DifferentiableOn ℝ p₁ Ω ∧
  ∀ y ∈ Ω, -(euBar • (gradP₀ + spatialGrad p₁ y)) +
    re⁻¹ • divMatrix
      (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
        (gradMatrix v₀ z)) y -
    ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y = 0

theorem isMomentumCellPDE_def (M euBar re ca xi : ℝ) (gradP₀ : ℝ^d) (Ω : Set (ℝ^d))
    (u₀ : ℝ^d → ℝ) (v₀ : ℝ^d → ℝ^d) (p₁ : ℝ^d → ℝ) :
    IsMomentumCellPDE M euBar re ca xi gradP₀ Ω u₀ v₀ p₁ =
      (ContDiffOn ℝ 2 u₀ Ω ∧ ContDiffOn ℝ 2 v₀ Ω ∧ DifferentiableOn ℝ p₁ Ω ∧
        ∀ y ∈ Ω, -(euBar • (gradP₀ + spatialGrad p₁ y)) +
          re⁻¹ • divMatrix
            (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
              (gradMatrix v₀ z)) y -
          ((re * ca)⁻¹ * ((3 * xi) / 2)) •
            divMatrix (capillaryTensor u₀) y = 0) := rfl

@[simp, grind =]
theorem isMomentumCellPDE_iff {M euBar re ca xi : ℝ} {gradP₀ : ℝ^d} {Ω : Set (ℝ^d)}
    {u₀ : ℝ^d → ℝ} {v₀ : ℝ^d → ℝ^d} {p₁ : ℝ^d → ℝ} :
    IsMomentumCellPDE M euBar re ca xi gradP₀ Ω u₀ v₀ p₁ ↔
      ContDiffOn ℝ 2 u₀ Ω ∧ ContDiffOn ℝ 2 v₀ Ω ∧ DifferentiableOn ℝ p₁ Ω ∧
      ∀ y ∈ Ω, -(euBar • (gradP₀ + spatialGrad p₁ y)) +
        re⁻¹ • divMatrix
          (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
            (gradMatrix v₀ z)) y -
        ((re * ca)⁻¹ * ((3 * xi) / 2)) •
          divMatrix (capillaryTensor u₀) y = 0 := Iff.rfl

private lemma spatialGrad_dimlessLinearProp_comp {M : ℝ} {u₀ : ℝ^d → ℝ} {y : ℝ^d}
    (hu : DifferentiableAt ℝ u₀ y) :
    spatialGrad (fun z ↦ dimlessLinearProp M (u₀ z)) y =
      (M - 1) • spatialGrad u₀ y := by
  ext i
  rw [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul,
    spatialGrad_apply, partialDeriv_apply, partialDeriv_apply]
  have hcomp := (hasDerivAt_dimlessLinearProp M (u₀ y)).comp_hasFDerivAt y hu.hasFDerivAt
  rw [show (fun z ↦ dimlessLinearProp M (u₀ z)) = dimlessLinearProp M ∘ u₀ from rfl, hcomp.fderiv,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- On an open domain `Ω`, `IsMomentumCellPDE` is equivalent to the expanded dilatation form
`\label{eq:cell_mom_dilatation}` with repaired `+(1 / 3) ∇_y (∇_y · v₀)` and `(re * ca)⁻¹`. -/
theorem isMomentumCellPDE_iff_dilatation {M euBar re ca xi : ℝ} {gradP₀ : ℝ^d}
    {Ω : Set (ℝ^d)} (hΩ : IsOpen Ω) {u₀ : ℝ^d → ℝ} {v₀ : ℝ^d → ℝ^d} {p₁ : ℝ^d → ℝ} :
    IsMomentumCellPDE M euBar re ca xi gradP₀ Ω u₀ v₀ p₁ ↔
      ContDiffOn ℝ 2 u₀ Ω ∧ ContDiffOn ℝ 2 v₀ Ω ∧ DifferentiableOn ℝ p₁ Ω ∧
      ∀ y ∈ Ω,
        euBar • spatialGrad p₁ y -
          ((M - 1) / re) •
            (newtonViscousStress 1 0
              (gradMatrix v₀ y)).toEuclideanLin (spatialGrad u₀ y) -
          (dimlessLinearProp M (u₀ y) / re) •
            (Δ v₀ y + (1 / 3 : ℝ) • spatialGrad (spatialDiv v₀) y) =
          -(euBar • gradP₀) -
            ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y := by
  have hrew : ∀ (hu : ContDiffOn ℝ 2 u₀ Ω) (hv : ContDiffOn ℝ 2 v₀ Ω) {y : ℝ^d}, y ∈ Ω →
      re⁻¹ • divMatrix
        (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
          (gradMatrix v₀ z)) y =
        ((M - 1) / re) •
          (newtonViscousStress 1 0
            (gradMatrix v₀ y)).toEuclideanLin (spatialGrad u₀ y) +
        (dimlessLinearProp M (u₀ y) / re) •
          (Δ v₀ y + (1 / 3 : ℝ) • spatialGrad (spatialDiv v₀) y) := by
    intro hu hv y hy
    have huy := hu.contDiffAt (hΩ.mem_nhds hy)
    have hvy := hv.contDiffAt (hΩ.mem_nhds hy)
    have hu_diff : DifferentiableAt ℝ u₀ y := huy.differentiableAt (by norm_num)
    have hμ_diff : DifferentiableAt ℝ (fun z ↦ dimlessLinearProp M (u₀ z)) y :=
      ((contDiff_dimlessLinearProp M).differentiable (by simp) _).comp y hu_diff
    rw [divMatrix_newtonViscousStress hμ_diff hvy, spatialGrad_dimlessLinearProp_comp hu_diff,
      map_smul, smul_add, smul_smul, smul_smul,
      show re⁻¹ * (M - 1) = (M - 1) / re by rw [div_eq_mul_inv, mul_comm],
      show re⁻¹ * dimlessLinearProp M (u₀ y) = dimlessLinearProp M (u₀ y) / re by
        rw [div_eq_mul_inv, mul_comm]]
  rw [isMomentumCellPDE_iff]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun y hy ↦ ?_
  rw [hrew hu hv hy, smul_add]
  set A := euBar • gradP₀
  set B := euBar • spatialGrad p₁ y
  set C := ((M - 1) / re) •
    (newtonViscousStress 1 0
      (gradMatrix v₀ y)).toEuclideanLin (spatialGrad u₀ y)
  set D := (dimlessLinearProp M (u₀ y) / re) •
    (Δ v₀ y + (1 / 3 : ℝ) • spatialGrad (spatialDiv v₀) y)
  set E := ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y
  constructor <;> intro heq
  · rw [show B - C - D = -(A) - E - (-(A + B) + (C + D) - E) by abel, heq, sub_zero]
  · rw [show -(A + B) + (C + D) - E = -(A) - E - (B - C - D) by abel, heq, sub_self]

/-- **Counterexample to the `-1 / 3` dilatation sign in Eq. (37)**: on the open obstacle pore
domain of `centerSquarePoreCell` (`d = 2`), `(u₀ ≡ 0, v₀(y) = y₀² e₀, p₁(y) = (8 / 3) y₀)` solves
`IsMomentumCellPDE` (and the repaired `+1 / 3` dilatation equation) everywhere, whereas the
`-1 / 3` dilatation residual at `y = (1 / 8, 1 / 8)` equals `(4 / 3) e₀ ≠ 0`. -/
theorem eq37_dilatation_sign_counterexample :
    let Ω := centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2)
    let u₀ : ℝ^2 → ℝ := fun _ ↦ 0
    let v₀ : ℝ^2 → ℝ^2 := fun y ↦ ((y 0) ^ 2) • EuclideanSpace.single 0 1
    let p₁ : ℝ^2 → ℝ := fun y ↦ (8 / 3 : ℝ) * y 0
    let y₀ : ℝ^2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 8, 1 / 8]
    IsMomentumCellPDE 2 1 1 1 1 0 Ω u₀ v₀ p₁ ∧ y₀ ∈ Ω ∧
      ((1 : ℝ) • spatialGrad p₁ y₀ -
        ((2 - 1 : ℝ) / 1) •
          (newtonViscousStress 1 0
            (gradMatrix v₀ y₀)).toEuclideanLin (spatialGrad u₀ y₀) -
        (dimlessLinearProp 2 (u₀ y₀) / 1) •
          (Δ v₀ y₀ - (1 / 3 : ℝ) • spatialGrad (spatialDiv v₀) y₀) -
        (-((1 : ℝ) • (0 : ℝ^2)) -
          (((1 * 1 : ℝ)⁻¹ * ((3 * 1) / 2)) •
            divMatrix (capillaryTensor u₀) y₀))) 0 =
        4 / 3 := by
  intro Ω u₀ v₀ p₁ y₀
  have hΩ : IsOpen Ω := isAdmissiblePoreCell_centerSquarePoreCell.isOpen_pore_inter_interior
  have hu_cd : ContDiff ℝ ∞ u₀ := contDiff_const
  have hv_cd : ContDiff ℝ ∞ v₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).smul contDiff_const
  have hp_cd : ContDiff ℝ ∞ p₁ :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hgrad_u : ∀ y, spatialGrad u₀ y = 0 := TauCeti.PDE.spatialGrad_const 0
  have hcap : ∀ y, divMatrix (capillaryTensor u₀) y = 0 := fun y ↦ by
    rw [divMatrix_capillaryTensor (hu_cd.contDiffAt.of_le (by simp)), hgrad_u y, smul_zero,
      zero_add, show (fun z ↦ ‖spatialGrad u₀ z‖ ^ 2) = fun _ ↦ (0 : ℝ) from by
        funext z; simp [hgrad_u z], TauCeti.PDE.spatialGrad_const, smul_zero]
  have hgrad_p : ∀ y, spatialGrad p₁ y = (8 / 3 : ℝ) • EuclideanSpace.single 0 1 := by
    intro y
    have hfd : HasFDerivAt p₁ ((8 / 3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (8 / 3 : ℝ)
    ext i; rw [spatialGrad_apply, partialDeriv_apply, hfd.fderiv]
    fin_cases i <;> simp
  have hfd_sq : ∀ z : ℝ^2, HasFDerivAt (fun w : ℝ^2 ↦ (w 0) ^ 2)
      ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := fun z ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).pow 2 |>.congr_fderiv
      (by ext w; simp)
  have hdiv_v : ∀ y, spatialDiv v₀ y = 2 * y 0 := fun y ↦ by
    have h0 : (fun z : ℝ^2 ↦ v₀ z 0) = fun z ↦ (z 0) ^ 2 := funext fun z ↦ by simp [v₀]
    have h1 : (fun z : ℝ^2 ↦ v₀ z 1) = fun _ ↦ 0 := funext fun z ↦ by simp [v₀]
    rw [spatialDiv_apply, Fin.sum_univ_two, h0, h1, partialDeriv_const,
      add_zero, partialDeriv_apply, (hfd_sq y).fderiv]
    simp
  have hgrad_div : ∀ y, spatialGrad (spatialDiv v₀) y =
      2 • EuclideanSpace.single 0 1 := fun y ↦ by
    have hfd : HasFDerivAt (spatialDiv v₀)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
      rw [show spatialDiv v₀ = fun z ↦ 2 * z 0 from funext hdiv_v]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (2 : ℝ)
    ext i; rw [spatialGrad_apply, partialDeriv_apply, hfd.fderiv]
    fin_cases i <;> simp
  have hΔv : ∀ y, Δ v₀ y = 2 • EuclideanSpace.single 0 1 := fun y ↦ by
    have hv_c2 : ContDiffAt ℝ 2 v₀ y := hv_cd.contDiffAt.of_le (by simp)
    have hpd0 : partialDeriv 0 (fun z : ℝ^2 ↦ (z 0) ^ 2) = fun z ↦ 2 * z 0 :=
      funext fun z ↦ by rw [partialDeriv_apply, (hfd_sq z).fderiv]; simp
    have hpd1 : partialDeriv 1 (fun z : ℝ^2 ↦ (z 0) ^ 2) = fun _ ↦ 0 :=
      funext fun z ↦ by rw [partialDeriv_apply, (hfd_sq z).fderiv]; simp
    have hΔ0 : Δ (fun z : ℝ^2 ↦ (z 0) ^ 2) y = 2 := by
      have hc0 : ContDiffAt ℝ 2 (fun z : ℝ^2 ↦ (z 0) ^ 2) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).contDiffAt.of_le le_top
      rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hc0, Fin.sum_univ_two,
        hpd0, hpd1, partialDeriv_const, add_zero]
      have hfd : HasFDerivAt (fun z : ℝ^2 ↦ 2 * z 0)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (2 : ℝ)
      rw [partialDeriv_apply, hfd.fderiv]; simp
    ext i; rw [laplacian_vec_apply hv_c2 i]; fin_cases i
    · change Δ (fun z : ℝ^2 ↦ v₀ z 0) y = _
      rw [show (fun z : ℝ^2 ↦ v₀ z 0) = fun z ↦ (z 0) ^ 2 from funext fun z ↦ by simp [v₀],
        hΔ0]; simp
    · change Δ (fun z : ℝ^2 ↦ v₀ z 1) y = _
      rw [show (fun z : ℝ^2 ↦ v₀ z 1) = fun _ ↦ 0 from funext fun z ↦ by simp [v₀],
        congrFun (laplacian_const (c := (0 : ℝ))) y]; simp
  have hpde : IsMomentumCellPDE 2 1 1 1 1 0 Ω u₀ v₀ p₁ := by
    rw [isMomentumCellPDE_iff_dilatation hΩ]
    refine ⟨hu_cd.contDiffOn.of_le (by simp), hv_cd.contDiffOn.of_le (by simp),
      (hp_cd.differentiable (by simp)).differentiableOn, fun y _ ↦ ?_⟩
    rw [hgrad_p y, hgrad_u y, map_zero, hΔv y, hgrad_div y, hcap y]
    simp only [u₀, dimlessLinearProp_zero, one_smul, sub_zero, div_one, smul_zero, neg_zero]
    ext i; fin_cases i <;> simp; norm_num
  have hy₀_mem : y₀ ∈ Ω := by
    let U : Set (ℝ^2) := {z | ∀ i : Fin 2, z i ∈ Set.Ioo (0 : ℝ) 1}
    have hU_open : IsOpen U := by
      rw [show U = ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (0 : ℝ) 1 from by
        ext z; simp [U]]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hU_sub : U ⊆ MeasureTheory.unitCubeIcc 2 := fun z hz ↦
      MeasureTheory.mem_unitCubeIcc_iff.mpr fun i ↦ Set.Ioo_subset_Icc_self (hz i)
    have hy₀_U : y₀ ∈ U := fun i ↦ by fin_cases i <;> norm_num [y₀]
    have hy₀_int : y₀ ∈ interior (MeasureTheory.unitCubeIcc 2) :=
      interior_maximal hU_sub hU_open hy₀_U
    have hy₀_ns : y₀ ∉ centerSquareSolid := fun hs ↦ by
      have h0 := (hs 0).1; norm_num [y₀] at h0
    exact ⟨⟨interior_subset hy₀_int, hy₀_ns⟩, hy₀_int⟩
  refine ⟨hpde, hy₀_mem, ?_⟩
  rw [hgrad_p y₀, hgrad_u y₀, map_zero, hΔv y₀, hgrad_div y₀, hcap y₀]
  simp only [u₀, dimlessLinearProp_zero, one_smul, sub_zero, div_one, smul_zero, neg_zero]
  simp; norm_num

end MomentumCellEquation

/-! ### 2. Section 3.2.2 Velocity Cell Problems and Linear Superposition -/

section VelocityCellProblems

variable {d : ℕ}

/-- Solution predicate for the pressure-driven auxiliary cell problem `\label{eq:velocity_pressure}`
/ `\label{eq:two_scale_cell_permeability}` (`j : Fin d`), with repaired viscous sign matching
`v₀ = -∑ w_j ∂_{x_j} p₀ - w₀`, `ContDiffOn ℝ 2 u₀` regularity, and explicit
`IntegrableOn Pi C.pore` guard. -/
def IsPressureCellSol (C : PoreCell d) (R M euBar re slip : ℝ) (u₀ : ℝ^d → ℝ) (j : Fin d)
    (w : ℝ^d → ℝ^d) (Pi : ℝ^d → ℝ) : Prop :=
  MeasureTheory.IsZPeriodic w ∧ MeasureTheory.IsZPeriodic Pi ∧
  ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
  ContDiffOn ℝ 2 w (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
  DifferentiableOn ℝ Pi (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
  IntegrableOn Pi C.pore ∧ ∫ y in C.pore, Pi y = 0 ∧
  (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
    euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y) =
      -(re⁻¹ • divMatrix
        (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
          (gradMatrix w z)) y) ∧
    spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w z) y = 0) ∧
  IsNavierSlipBC slip C.wall C.normal w

theorem isPressureCellSol_def (C : PoreCell d) (R M euBar re slip : ℝ) (u₀ : ℝ^d → ℝ)
    (j : Fin d) (w : ℝ^d → ℝ^d) (Pi : ℝ^d → ℝ) :
    IsPressureCellSol C R M euBar re slip u₀ j w Pi =
      (MeasureTheory.IsZPeriodic w ∧ MeasureTheory.IsZPeriodic Pi ∧
        ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
        ContDiffOn ℝ 2 w (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
        DifferentiableOn ℝ Pi (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
        IntegrableOn Pi C.pore ∧ ∫ y in C.pore, Pi y = 0 ∧
        (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
          euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y) =
            -(re⁻¹ • divMatrix
              (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
                (gradMatrix w z)) y) ∧
          spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w z) y = 0) ∧
        IsNavierSlipBC slip C.wall C.normal w) := rfl

@[simp, grind =]
theorem isPressureCellSol_iff {C : PoreCell d} {R M euBar re slip : ℝ} {u₀ : ℝ^d → ℝ}
    {j : Fin d} {w : ℝ^d → ℝ^d} {Pi : ℝ^d → ℝ} :
    IsPressureCellSol C R M euBar re slip u₀ j w Pi ↔
      MeasureTheory.IsZPeriodic w ∧ MeasureTheory.IsZPeriodic Pi ∧
      ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      ContDiffOn ℝ 2 w (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      DifferentiableOn ℝ Pi (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      IntegrableOn Pi C.pore ∧ ∫ y in C.pore, Pi y = 0 ∧
      (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
        euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y) =
          -(re⁻¹ • divMatrix
            (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
              (gradMatrix w z)) y) ∧
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w z) y = 0) ∧
      IsNavierSlipBC slip C.wall C.normal w := Iff.rfl

/-- Solution predicate for the surface-tension auxiliary cell problem `\label{eq:velocity_surface}`
and `\label{eq:two_scale_cell_interface}`, with repaired viscous sign matching
`v₀ = -∑ w_j ∂_{x_j} p₀ - w₀`, repaired `(re * ca)⁻¹` capillary prefactor, `ContDiffOn ℝ 2 u₀`
regularity, and explicit `IntegrableOn Pi₀ C.pore` guard. -/
def IsSurfaceTensionCellSol (C : PoreCell d) (R M euBar re ca xi slip : ℝ) (u₀ : ℝ^d → ℝ)
    (w₀ : ℝ^d → ℝ^d) (Pi₀ : ℝ^d → ℝ) : Prop :=
  MeasureTheory.IsZPeriodic w₀ ∧ MeasureTheory.IsZPeriodic Pi₀ ∧
  ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
  ContDiffOn ℝ 2 w₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
  DifferentiableOn ℝ Pi₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
  IntegrableOn Pi₀ C.pore ∧ ∫ y in C.pore, Pi₀ y = 0 ∧
  (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
    euBar • spatialGrad Pi₀ y =
      -(re⁻¹ • divMatrix
          (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
            (gradMatrix w₀ z)) y) -
        ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y ∧
    spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w₀ z) y = 0) ∧
  IsNavierSlipBC slip C.wall C.normal w₀

theorem isSurfaceTensionCellSol_def (C : PoreCell d) (R M euBar re ca xi slip : ℝ)
    (u₀ : ℝ^d → ℝ) (w₀ : ℝ^d → ℝ^d) (Pi₀ : ℝ^d → ℝ) :
    IsSurfaceTensionCellSol C R M euBar re ca xi slip u₀ w₀ Pi₀ =
      (MeasureTheory.IsZPeriodic w₀ ∧ MeasureTheory.IsZPeriodic Pi₀ ∧
        ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
        ContDiffOn ℝ 2 w₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
        DifferentiableOn ℝ Pi₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
        IntegrableOn Pi₀ C.pore ∧ ∫ y in C.pore, Pi₀ y = 0 ∧
        (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
          euBar • spatialGrad Pi₀ y =
            -(re⁻¹ • divMatrix
                (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
                  (gradMatrix w₀ z)) y) -
              ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y ∧
          spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w₀ z) y = 0) ∧
        IsNavierSlipBC slip C.wall C.normal w₀) := rfl

@[simp, grind =]
theorem isSurfaceTensionCellSol_iff {C : PoreCell d} {R M euBar re ca xi slip : ℝ}
    {u₀ : ℝ^d → ℝ} {w₀ : ℝ^d → ℝ^d} {Pi₀ : ℝ^d → ℝ} :
    IsSurfaceTensionCellSol C R M euBar re ca xi slip u₀ w₀ Pi₀ ↔
      MeasureTheory.IsZPeriodic w₀ ∧ MeasureTheory.IsZPeriodic Pi₀ ∧
      ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      ContDiffOn ℝ 2 w₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      DifferentiableOn ℝ Pi₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      IntegrableOn Pi₀ C.pore ∧ ∫ y in C.pore, Pi₀ y = 0 ∧
      (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
        euBar • spatialGrad Pi₀ y =
          -(re⁻¹ • divMatrix
              (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
                (gradMatrix w₀ z)) y) -
            ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y ∧
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w₀ z) y = 0) ∧
      IsNavierSlipBC slip C.wall C.normal w₀ := Iff.rfl

private lemma isZPeriodic_sum {E : Type*} [AddCommMonoid E] {ι : Type*} (s : Finset ι)
    {f : ι → ℝ^d → E} (hf : ∀ i ∈ s, MeasureTheory.IsZPeriodic (f i)) :
    MeasureTheory.IsZPeriodic (fun y ↦ ∑ i ∈ s, f i y) := fun x k ↦
  Finset.sum_congr rfl fun i hi ↦ hf i hi x k

private lemma vec_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ^d) (i : Fin d) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) f s

private lemma spatialGrad_linear_comb (gradP₀ : ℝ^d) {Pi : Fin d → ℝ^d → ℝ} {Pi₀ : ℝ^d → ℝ}
    (p₁tilde : ℝ) {y : ℝ^d} (hPi : ∀ j, DifferentiableAt ℝ (Pi j) y)
    (hPi₀ : DifferentiableAt ℝ Pi₀ y) :
    spatialGrad
        (fun z ↦ (∑ j : Fin d, gradP₀ j * Pi j z) + Pi₀ z + p₁tilde) y =
      (∑ j : Fin d, gradP₀ j • spatialGrad (Pi j) y) +
        spatialGrad Pi₀ y := by
  have hfd : HasFDerivAt (fun z ↦ (∑ j : Fin d, gradP₀ j * Pi j z) + Pi₀ z + p₁tilde)
      ((∑ j : Fin d, gradP₀ j • fderiv ℝ (Pi j) y) + fderiv ℝ Pi₀ y) y :=
    ((HasFDerivAt.fun_sum fun j _ ↦ (hPi j).hasFDerivAt.const_mul (gradP₀ j)).fun_add
      hPi₀.hasFDerivAt).add_const p₁tilde
  ext i
  rw [spatialGrad_apply, partialDeriv_apply, hfd.fderiv]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
    spatialGrad_apply, partialDeriv_apply, vec_sum_apply]

private lemma newtonViscousStress_entry_diffAt {μ : ℝ^d → ℝ} {v : ℝ^d → ℝ^d} {y : ℝ^d}
    (hμ : DifferentiableAt ℝ μ y) (hv : ContDiffAt ℝ 2 v y) (i k : Fin d) :
    DifferentiableAt ℝ
      (fun z ↦ newtonViscousStress (μ z) 0 (gradMatrix v z) i k) y := by
  have h1 : (fun z ↦ newtonViscousStress 1 0 (gradMatrix v z) i k) =
      fun z ↦ (partialDeriv k (fun a ↦ v a i) z +
        partialDeriv i (fun a ↦ v a k) z) -
        (2 / 3 : ℝ) * (spatialDiv v z * (1 : Matrix (Fin d) (Fin d) ℝ) i k) := by
    funext z
    rw [newtonViscousStress_gradMatrix_apply, symmGrad_apply]
    ring
  have hd_pd : ∀ a b : Fin d, DifferentiableAt ℝ (partialDeriv b (fun z ↦ v z a)) y :=
    fun a b ↦ (ContDiffAt.partialDeriv
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y hv)
      (m := 1) (by norm_num) b).differentiableAt (by norm_num)
  have hd_div : DifferentiableAt ℝ (spatialDiv v) y := by
    rw [show spatialDiv v = fun z ↦ ∑ m : Fin d,
      partialDeriv m (fun w ↦ v w m) z from rfl]
    exact DifferentiableAt.fun_sum fun m _ ↦ hd_pd m m
  have hd_S1 : DifferentiableAt ℝ
      (fun z ↦ newtonViscousStress 1 0 (gradMatrix v z) i k) y := by
    rw [h1]
    exact ((hd_pd i k).fun_add (hd_pd k i)).sub ((hd_div.mul_const _).const_mul (2 / 3 : ℝ))
  have hfun : (fun z ↦ newtonViscousStress (μ z) 0 (gradMatrix v z) i k) =
      fun z ↦ μ z * newtonViscousStress 1 0 (gradMatrix v z) i k := by
    funext z; simp
  rw [hfun]
  exact hμ.fun_mul hd_S1

private lemma divMatrix_newtonViscousStress_linear_comb {μ : ℝ^d → ℝ} (gradP₀ : ℝ^d)
    {w : Fin d → ℝ^d → ℝ^d} {w₀ : ℝ^d → ℝ^d} {Ω : Set (ℝ^d)} (hΩ : IsOpen Ω)
    (hμ : DifferentiableOn ℝ μ Ω) (hw : ∀ j, ContDiffOn ℝ 2 (w j) Ω) (hw₀ : ContDiffOn ℝ 2 w₀ Ω)
    {y : ℝ^d} (hy : y ∈ Ω) :
    divMatrix
        (fun z ↦ newtonViscousStress (μ z) 0
          (gradMatrix (fun z' ↦ -(∑ j : Fin d, gradP₀ j • w j z') - w₀ z') z)) y =
      -(∑ j : Fin d, gradP₀ j • divMatrix
          (fun z ↦ newtonViscousStress (μ z) 0 (gradMatrix (w j) z)) y) -
        divMatrix
          (fun z ↦ newtonViscousStress (μ z) 0 (gradMatrix w₀ z)) y := by
  let v₀ : ℝ^d → ℝ^d := fun z ↦ -(∑ j : Fin d, gradP₀ j • w j z) - w₀ z
  let S := fun (u : ℝ^d → ℝ^d) z ↦
    newtonViscousStress (μ z) 0 (gradMatrix u z)
  have hev_eq : S v₀ =ᶠ[𝓝 y]
      fun z ↦ -(∑ j : Fin d, gradP₀ j • S (w j) z) - S w₀ z := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    have hwd : ∀ j, DifferentiableAt ℝ (w j) z :=
      fun j ↦ ((hw j).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hw₀d : DifferentiableAt ℝ w₀ z :=
      (hw₀.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hfd_v₀ : HasFDerivAt v₀
        (-(∑ j : Fin d, gradP₀ j • fderiv ℝ (w j) z) - fderiv ℝ w₀ z) z :=
      ((HasFDerivAt.fun_sum fun j _ ↦ (hwd j).hasFDerivAt.const_smul (gradP₀ j)).fun_neg).fun_sub
        hw₀d.hasFDerivAt
    have hpd_v₀ : ∀ a b : Fin d, partialDeriv b (fun a' ↦ v₀ a' a) z =
        -(∑ j : Fin d, gradP₀ j * partialDeriv b (fun a' ↦ w j a' a) z) -
          partialDeriv b (fun a' ↦ w₀ a' a) z := fun a b ↦ by
      have hp := congrArg (fun L : ℝ^d →L[ℝ] ℝ^d ↦ L (EuclideanSpace.single b 1) a) hfd_v₀.fderiv
      simp only [sub_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.smul_apply, vec_sum_apply] at hp
      rw [partialDeriv_proj b a hfd_v₀.differentiableAt, partialDeriv_apply,
        hp, partialDeriv_proj b a hw₀d, partialDeriv_apply]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv_proj b a (hwd j), partialDeriv_apply]
    ext a b
    simp only [S, newtonViscousStress_gradMatrix_apply, symmGrad_apply,
      spatialDiv_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hpd_v₀]
    have hswap : (∑ m : Fin d, ∑ j : Fin d,
          gradP₀ j * partialDeriv m (fun a' ↦ w j a' m) z) =
        ∑ j : Fin d, gradP₀ j * ∑ m : Fin d,
          partialDeriv m (fun a' ↦ w j a' m) z := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hswap]
    have hsplit : (∑ j : Fin d, gradP₀ j * (μ z * (2 * (1 / 2 *
        (partialDeriv b (fun a' ↦ w j a' a) z +
          partialDeriv a (fun a' ↦ w j a' b) z)) -
          2 / 3 * ((∑ m : Fin d, partialDeriv m (fun y ↦ w j y m) z) *
            (1 : Matrix (Fin d) (Fin d) ℝ) a b)))) =
        μ z * (∑ j : Fin d, gradP₀ j * partialDeriv b (fun a' ↦ w j a' a) z) +
        μ z * (∑ j : Fin d, gradP₀ j * partialDeriv a (fun a' ↦ w j a' b) z) -
        (μ z * (∑ j : Fin d, gradP₀ j * ∑ m : Fin d,
          partialDeriv m (fun a' ↦ w j a' m) z)) *
          (1 : Matrix (Fin d) (Fin d) ℝ) a b * (2 / 3) := by
      have hr : ∀ j : Fin d, gradP₀ j * (μ z * (2 * (1 / 2 *
          (partialDeriv b (fun a' ↦ w j a' a) z +
            partialDeriv a (fun a' ↦ w j a' b) z)) -
            2 / 3 * ((∑ m : Fin d, partialDeriv m (fun y ↦ w j y m) z) *
              (1 : Matrix (Fin d) (Fin d) ℝ) a b))) =
          gradP₀ j * (μ z * partialDeriv b (fun a' ↦ w j a' a) z) +
          gradP₀ j * (μ z * partialDeriv a (fun a' ↦ w j a' b) z) -
          gradP₀ j * (μ z * (2 / 3 *
            ((∑ m : Fin d, partialDeriv m (fun y ↦ w j y m) z) *
              (1 : Matrix (Fin d) (Fin d) ℝ) a b))) := fun j ↦ by ring
      simp_rw [hr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : (∑ j : Fin d, gradP₀ j *
            (μ z * partialDeriv b (fun a' ↦ w j a' a) z)) =
          μ z * ∑ j : Fin d, gradP₀ j * partialDeriv b (fun a' ↦ w j a' a) z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hs2 : (∑ j : Fin d, gradP₀ j *
            (μ z * partialDeriv a (fun a' ↦ w j a' b) z)) =
          μ z * ∑ j : Fin d, gradP₀ j * partialDeriv a (fun a' ↦ w j a' b) z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hs3 : (∑ j : Fin d, gradP₀ j * (μ z * (2 / 3 *
            ((∑ m : Fin d, partialDeriv m (fun y ↦ w j y m) z) *
              (1 : Matrix (Fin d) (Fin d) ℝ) a b)))) =
          (μ z * ∑ j : Fin d, gradP₀ j * ∑ m : Fin d,
            partialDeriv m (fun a' ↦ w j a' m) z) *
            (1 : Matrix (Fin d) (Fin d) ℝ) a b * (2 / 3) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs1, hs2, hs3]
    rw [hsplit]
    ring
  have hμy : DifferentiableAt ℝ μ y := hμ.differentiableAt (hΩ.mem_nhds hy)
  have hdw : ∀ j i k, DifferentiableAt ℝ (fun z ↦ S (w j) z i k) y := fun j i k ↦
    newtonViscousStress_entry_diffAt hμy ((hw j).contDiffAt (hΩ.mem_nhds hy)) i k
  have hdw₀ : ∀ i k, DifferentiableAt ℝ (fun z ↦ S w₀ z i k) y := fun i k ↦
    newtonViscousStress_entry_diffAt hμy (hw₀.contDiffAt (hΩ.mem_nhds hy)) i k
  ext i
  have hpd_eq : ∀ k : Fin d, partialDeriv k (fun z ↦ S v₀ z i k) y =
      partialDeriv k (fun z ↦
        -(∑ j : Fin d, gradP₀ j * S (w j) z i k) - S w₀ z i k) y :=
    fun k ↦ partialDeriv_congr_nhds k (hev_eq.mono fun z hz ↦ by
      simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i k) hz)
  have hterm : ∀ k : Fin d,
      partialDeriv k
          (fun z ↦ -(∑ j : Fin d, gradP₀ j * S (w j) z i k) - S w₀ z i k) y =
        -(∑ j : Fin d, gradP₀ j * partialDeriv k (fun z ↦ S (w j) z i k) y) -
          partialDeriv k (fun z ↦ S w₀ z i k) y := fun k ↦ by
    have hfd_k : HasFDerivAt
        (fun z ↦ -(∑ j : Fin d, gradP₀ j * S (w j) z i k) - S w₀ z i k)
        (-(∑ j : Fin d, gradP₀ j • fderiv ℝ (fun z ↦ S (w j) z i k) y) -
          fderiv ℝ (fun z ↦ S w₀ z i k) y) y :=
      ((HasFDerivAt.fun_sum fun j _ ↦
        (hdw j i k).hasFDerivAt.const_mul (gradP₀ j)).fun_neg).fun_sub (hdw₀ i k).hasFDerivAt
    rw [partialDeriv_apply, hfd_k.fderiv]
    simp only [sub_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul,
      partialDeriv_apply]
  rw [PiLp.sub_apply, PiLp.neg_apply, vec_sum_apply, divMatrix_apply]
  change (∑ k : Fin d, partialDeriv k (fun z ↦ S v₀ z i k) y) = _
  simp_rw [hpd_eq, hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, divMatrix_apply, Finset.mul_sum]

private lemma linear_comb_mom_scalar (euBar reInv capCoeff : ℝ)
    (g P₀ D₀ Cap : ℝ) (gVec Pj Dj : Fin d → ℝ)
    (hg : g = ∑ j : Fin d, gVec j * Pj j)
    (hpj : ∀ j : Fin d, euBar * Pj j = -(reInv * Dj j))
    (hp0 : euBar * P₀ = -(reInv * D₀) - capCoeff * Cap) :
    -(euBar * (g + P₀)) + reInv * (-(∑ j : Fin d, gVec j * Dj j) - D₀) - capCoeff * Cap = 0 := by
  have hsum : -(euBar * g) + -(reInv * ∑ j : Fin d, gVec j * Dj j) = 0 := by
    rw [hg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have h1 := congrArg (fun x ↦ gVec j * x) (hpj j)
      linarith
  have hrem : -(euBar * P₀) + -(reInv * D₀) - capCoeff * Cap = 0 := by linarith
  linarith

private lemma velocity_decomposition_mom {C : PoreCell d}
    (hΩ : IsOpen (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    {M euBar re ca xi : ℝ} {u₀ : ℝ^d → ℝ}
    (hu₀ : ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    {w : Fin d → ℝ^d → ℝ^d} {Pi : Fin d → ℝ^d → ℝ} {w₀ : ℝ^d → ℝ^d} {Pi₀ : ℝ^d → ℝ}
    (hw_cd : ∀ j, ContDiffOn ℝ 2 (w j) (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hPi_diff : ∀ j, DifferentiableOn ℝ (Pi j) (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hw₀_cd : ContDiffOn ℝ 2 w₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hPi₀_diff : DifferentiableOn ℝ Pi₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hpj : ∀ j, ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
      euBar • (EuclideanSpace.single j 1 + spatialGrad (Pi j) y) =
        -(re⁻¹ • divMatrix
          (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
            (gradMatrix (w j) z)) y))
    (hp0 : ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
      euBar • spatialGrad Pi₀ y =
        -(re⁻¹ • divMatrix
            (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
              (gradMatrix w₀ z)) y) -
          ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y)
    (gradP₀ : ℝ^d) (p₁tilde : ℝ) :
    let Ω := C.pore ∩ interior (MeasureTheory.unitCubeIcc d)
    IsMomentumCellPDE M euBar re ca xi gradP₀ Ω u₀
      (fun y ↦ -(∑ j : Fin d, gradP₀ j • w j y) - w₀ y)
      (fun y ↦ (∑ j : Fin d, gradP₀ j * Pi j y) + Pi₀ y + p₁tilde) := by
  intro Ω
  let v₀ : ℝ^d → ℝ^d := fun y ↦ -(∑ j : Fin d, gradP₀ j • w j y) - w₀ y
  let p₁ : ℝ^d → ℝ := fun y ↦ (∑ j : Fin d, gradP₀ j * Pi j y) + Pi₀ y + p₁tilde
  have hv₀_cd : ContDiffOn ℝ 2 v₀ Ω :=
    ((ContDiffOn.sum fun j _ ↦ (hw_cd j).const_smul (gradP₀ j)).neg).sub hw₀_cd
  have hp₁_diff : DifferentiableOn ℝ p₁ Ω :=
    ((DifferentiableOn.fun_sum fun j _ ↦ (hPi_diff j).const_mul (gradP₀ j)).add hPi₀_diff).add_const
      p₁tilde
  rw [isMomentumCellPDE_iff]
  refine ⟨hu₀, hv₀_cd, hp₁_diff, fun y hy ↦ ?_⟩
  have hμ_diff : DifferentiableOn ℝ (fun z ↦ dimlessLinearProp M (u₀ z)) Ω :=
    ((contDiff_dimlessLinearProp M).differentiable (by simp)).comp_differentiableOn
      (hu₀.differentiableOn (by norm_num))
  have hdiv_visc := divMatrix_newtonViscousStress_linear_comb gradP₀ hΩ hμ_diff hw_cd hw₀_cd hy
  have hgrad_p₁ := spatialGrad_linear_comb gradP₀ p₁tilde
    (fun j ↦ (hPi_diff j).differentiableAt (hΩ.mem_nhds hy))
    (hPi₀_diff.differentiableAt (hΩ.mem_nhds hy))
  have hgradP₀_eq : gradP₀ = ∑ j : Fin d, gradP₀ j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [_root_.Pi.single_apply]
  ext i
  rw [PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.add_apply, hgrad_p₁, hdiv_visc, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, vec_sum_apply, vec_sum_apply]
  simp_rw [PiLp.smul_apply, smul_eq_mul]
  set P₀ := spatialGrad Pi₀ y i
  set D₀ := divMatrix (fun z ↦ newtonViscousStress
    (dimlessLinearProp M (u₀ z)) 0 (gradMatrix w₀ z)) y i
  set Cap := divMatrix (capillaryTensor u₀) y i
  set Pj : Fin d → ℝ := fun j ↦ (EuclideanSpace.single j (1 : ℝ)) i +
    spatialGrad (Pi j) y i
  set Dj : Fin d → ℝ := fun j ↦ divMatrix (fun z ↦ newtonViscousStress
    (dimlessLinearProp M (u₀ z)) 0 (gradMatrix (w j) z)) y i
  have hg : gradP₀ i + ∑ j : Fin d, gradP₀ j * spatialGrad (Pi j) y i =
      ∑ j : Fin d, gradP₀ j * Pj j := by
    have h0 : gradP₀ i = ∑ j : Fin d, gradP₀ j * (EuclideanSpace.single j (1 : ℝ)) i := by
      have hc := congrArg (fun z : ℝ^d ↦ z i) hgradP₀_eq
      rw [vec_sum_apply] at hc
      simp_rw [PiLp.smul_apply, smul_eq_mul] at hc
      exact hc
    rw [h0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pj]; ring
  have hpj_i : ∀ j : Fin d, euBar * Pj j = -(re⁻¹ * Dj j) := fun j ↦ by
    have hj := congrArg (fun x : ℝ^d ↦ x i) (hpj j y hy)
    simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.add_apply, smul_eq_mul] at hj
    exact hj
  have hp0_i : euBar * P₀ = -(re⁻¹ * D₀) - ((re * ca)⁻¹ * ((3 * xi) / 2)) * Cap := by
    have h0 := congrArg (fun x : ℝ^d ↦ x i) (hp0 y hy)
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul] at h0
    exact h0
  rw [← add_assoc]
  exact linear_comb_mom_scalar euBar re⁻¹ ((re * ca)⁻¹ * ((3 * xi) / 2))
    (gradP₀ i + ∑ j : Fin d, gradP₀ j * spatialGrad (Pi j) y i)
    P₀ D₀ Cap (fun j ↦ gradP₀ j) Pj Dj hg hpj_i hp0_i

private lemma velocity_decomposition_mass {C : PoreCell d}
    (hΩ : IsOpen (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    {R : ℝ} {u₀ : ℝ^d → ℝ}
    (hu₀ : ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    {w : Fin d → ℝ^d → ℝ^d} {w₀ : ℝ^d → ℝ^d}
    (hw_cd : ∀ j, ContDiffOn ℝ 2 (w j) (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hw₀_cd : ContDiffOn ℝ 2 w₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hmj : ∀ j, ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w j z) y = 0)
    (hm0 : ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w₀ z) y = 0)
    (gradP₀ : ℝ^d) :
    ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) •
        (-(∑ j : Fin d, gradP₀ j • w j z) - w₀ z)) y = 0 := by
  intro y hy
  have hρy : DifferentiableAt ℝ (fun z ↦ dimlessLinearProp R (u₀ z)) y :=
    (((contDiff_dimlessLinearProp R).differentiable (by simp)).comp_differentiableOn
      (hu₀.differentiableOn (by norm_num))).differentiableAt (hΩ.mem_nhds hy)
  have hwd : ∀ j, DifferentiableAt ℝ (w j) y :=
    fun j ↦ ((hw_cd j).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have hw₀d : DifferentiableAt ℝ w₀ y :=
    (hw₀_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  have hρw : ∀ j, DifferentiableAt ℝ (fun z ↦ dimlessLinearProp R (u₀ z) • w j z) y :=
    fun j ↦ hρy.smul (hwd j)
  have hρw₀ : DifferentiableAt ℝ (fun z ↦ dimlessLinearProp R (u₀ z) • w₀ z) y :=
    hρy.smul hw₀d
  have hcoord : ∀ i : Fin d,
      partialDeriv i (fun z ↦ (dimlessLinearProp R (u₀ z) •
          (-(∑ j : Fin d, gradP₀ j • w j z) - w₀ z)) i) y =
        -(∑ j : Fin d, gradP₀ j * partialDeriv i
          (fun z ↦ (dimlessLinearProp R (u₀ z) • w j z) i) y) -
          partialDeriv i (fun z ↦ (dimlessLinearProp R (u₀ z) • w₀ z) i) y := by
    intro i
    have hcomp_j : ∀ j : Fin d, HasFDerivAt
        (fun z ↦ (dimlessLinearProp R (u₀ z) • w j z) i)
        (fderiv ℝ (fun z ↦ (dimlessLinearProp R (u₀ z) • w j z) i) y) y := fun j ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hρw j)).hasFDerivAt)
    have hcomp_0 : HasFDerivAt (fun z ↦ (dimlessLinearProp R (u₀ z) • w₀ z) i)
        (fderiv ℝ (fun z ↦ (dimlessLinearProp R (u₀ z) • w₀ z) i) y) y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y hρw₀).hasFDerivAt)
    have hfd_i : HasFDerivAt
        (fun z ↦ -(∑ j : Fin d, gradP₀ j * (dimlessLinearProp R (u₀ z) • w j z) i) -
          (dimlessLinearProp R (u₀ z) • w₀ z) i)
        (-(∑ j : Fin d, gradP₀ j •
          fderiv ℝ (fun z ↦ (dimlessLinearProp R (u₀ z) • w j z) i) y) -
          fderiv ℝ (fun z ↦ (dimlessLinearProp R (u₀ z) • w₀ z) i) y) y :=
      ((HasFDerivAt.fun_sum fun j _ ↦ (hcomp_j j).const_mul (gradP₀ j)).fun_neg).fun_sub hcomp_0
    have hfn_i : (fun z ↦ (dimlessLinearProp R (u₀ z) •
          (-(∑ j : Fin d, gradP₀ j • w j z) - w₀ z)) i) =
        fun z ↦ -(∑ j : Fin d, gradP₀ j * (dimlessLinearProp R (u₀ z) • w j z) i) -
          (dimlessLinearProp R (u₀ z) • w₀ z) i := by
      funext z
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul, vec_sum_apply]
      rw [mul_sub, mul_neg, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn_i, partialDeriv_apply, hfd_i.fderiv]
    simp only [sub_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul,
      partialDeriv_apply]
  rw [spatialDiv_apply]
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hwj_sum : (∑ i : Fin d, ∑ j : Fin d,
      gradP₀ j * partialDeriv i (fun z ↦ (dimlessLinearProp R (u₀ z) • w j z) i) y) =
      0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, ← spatialDiv_apply, hmj j y hy, mul_zero]
  have hw₀_sum : (∑ i : Fin d,
      partialDeriv i (fun z ↦ (dimlessLinearProp R (u₀ z) • w₀ z) i) y) = 0 := by
    rw [← spatialDiv_apply, hm0 y hy]
  rw [hwj_sum, hw₀_sum, neg_zero, sub_zero]

private lemma velocity_decomposition_slip {C : PoreCell d} {slip : ℝ}
    {w : Fin d → ℝ^d → ℝ^d} {w₀ : ℝ^d → ℝ^d}
    (hsj : ∀ j, IsNavierSlipBC slip C.wall C.normal (w j))
    (hs0 : IsNavierSlipBC slip C.wall C.normal w₀) (gradP₀ : ℝ^d) :
    IsNavierSlipBC slip C.wall C.normal (fun y ↦ -(∑ j : Fin d, gradP₀ j • w j y) - w₀ y) := by
  let v₀ : ℝ^d → ℝ^d := fun y ↦ -(∑ j : Fin d, gradP₀ j • w j y) - w₀ y
  rw [isNavierSlipBC_iff]
  intro x hx
  have hwd : ∀ j, DifferentiableAt ℝ (w j) x := fun j ↦ ((isNavierSlipBC_iff.mp (hsj j)) x hx).1
  have hweq : ∀ j, w j x = -(slip • tangentialNormalDeriv (w j) (C.normal x) x) :=
    fun j ↦ ((isNavierSlipBC_iff.mp (hsj j)) x hx).2
  have hw₀d : DifferentiableAt ℝ w₀ x := ((isNavierSlipBC_iff.mp hs0) x hx).1
  have hw₀eq : w₀ x = -(slip • tangentialNormalDeriv w₀ (C.normal x) x) :=
    ((isNavierSlipBC_iff.mp hs0) x hx).2
  have hfd_v₀ : HasFDerivAt v₀
      (-(∑ j : Fin d, gradP₀ j • fderiv ℝ (w j) x) - fderiv ℝ w₀ x) x :=
    ((HasFDerivAt.fun_sum fun j _ ↦ (hwd j).hasFDerivAt.const_smul (gradP₀ j)).fun_neg).fun_sub
      hw₀d.hasFDerivAt
  have hv₀d : DifferentiableAt ℝ v₀ x := hfd_v₀.differentiableAt
  have htnd : tangentialNormalDeriv v₀ (C.normal x) x =
      -(∑ j : Fin d, gradP₀ j • tangentialNormalDeriv (w j) (C.normal x) x) -
        tangentialNormalDeriv w₀ (C.normal x) x := by
    rw [tangentialNormalDeriv_eq_tangentialVel_normalDerivVec hv₀d, normalDerivVec_def,
      hfd_v₀.fderiv]
    simp only [sub_apply, neg_apply, sum_apply, smul_apply, tangentialVel_sub]
    congr 1
    · change tangentialVelCLM (C.normal x)
          (-(∑ j : Fin d, gradP₀ j • (fderiv ℝ (w j) x) (C.normal x))) =
        -(∑ j : Fin d, gradP₀ j • tangentialNormalDeriv (w j) (C.normal x) x)
      rw [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, tangentialVelCLM_apply,
        tangentialNormalDeriv_eq_tangentialVel_normalDerivVec (hwd j), normalDerivVec_def]
    · rw [tangentialNormalDeriv_eq_tangentialVel_normalDerivVec hw₀d, normalDerivVec_def]
  refine ⟨hv₀d, ?_⟩
  ext i
  have hweq_i : ∀ j, w j x i = -(slip * tangentialNormalDeriv (w j) (C.normal x) x i) := fun j ↦ by
    simpa [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun z : ℝ^d ↦ z i) (hweq j)
  have hw₀eq_i : w₀ x i = -(slip * tangentialNormalDeriv w₀ (C.normal x) x i) := by
    simpa [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun z : ℝ^d ↦ z i) hw₀eq
  change -(∑ j : Fin d, gradP₀ j • w j x) i - w₀ x i = _
  rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, htnd, PiLp.sub_apply, PiLp.neg_apply,
    vec_sum_apply, vec_sum_apply]
  simp_rw [PiLp.smul_apply, smul_eq_mul, hweq_i, hw₀eq_i]
  rw [show -(∑ j : Fin d, gradP₀ j * -(slip * tangentialNormalDeriv (w j) (C.normal x) x i)) -
      -(slip * tangentialNormalDeriv w₀ (C.normal x) x i) =
      slip * (∑ j : Fin d, gradP₀ j * tangentialNormalDeriv (w j) (C.normal x) x i +
        tangentialNormalDeriv w₀ (C.normal x) x i) by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
    have hs : (∑ j : Fin d, gradP₀ j * (slip * tangentialNormalDeriv (w j) (C.normal x) x i)) =
        slip * ∑ j : Fin d, gradP₀ j * tangentialNormalDeriv (w j) (C.normal x) x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring]
  ring

/-- **Linear velocity & pressure decomposition**: if
`(w j, Pi j)` solve `IsPressureCellSol` for `j : Fin d` and `(w₀, Pi₀)` solves
`IsSurfaceTensionCellSol` on an admissible pore cell `C` (which bundles `ContDiffOn ℝ 2 u₀`),
then for any macroscopic pressure gradient `gradP₀` and `y`-independent scalar `p₁tilde`,
`v₀ y = -(∑ j, gradP₀ j • w j y) - w₀ y` and `p₁ y = (∑ j, gradP₀ j * Pi j y) + Pi₀ y + p₁tilde`
are `ℤ^d`-periodic and solve `IsMomentumCellPDE`, the leading-order mass equation
`div_y (ρ(u₀) v₀) = 0`, and `IsNavierSlipBC`. -/
theorem velocity_decomposition_solves_cell_pde {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {R M euBar re ca xi slip : ℝ} {u₀ : ℝ^d → ℝ}
    {w : Fin d → ℝ^d → ℝ^d} {Pi : Fin d → ℝ^d → ℝ} {w₀ : ℝ^d → ℝ^d} {Pi₀ : ℝ^d → ℝ}
    (hpress : ∀ j : Fin d, IsPressureCellSol C R M euBar re slip u₀ j (w j) (Pi j))
    (hsurf : IsSurfaceTensionCellSol C R M euBar re ca xi slip u₀ w₀ Pi₀)
    (gradP₀ : ℝ^d) (p₁tilde : ℝ) :
    let Ω := C.pore ∩ interior (MeasureTheory.unitCubeIcc d)
    let v₀ : ℝ^d → ℝ^d := fun y ↦ -(∑ j : Fin d, gradP₀ j • w j y) - w₀ y
    let p₁ : ℝ^d → ℝ := fun y ↦ (∑ j : Fin d, gradP₀ j * Pi j y) + Pi₀ y + p₁tilde
    MeasureTheory.IsZPeriodic v₀ ∧ MeasureTheory.IsZPeriodic p₁ ∧
      IsMomentumCellPDE M euBar re ca xi gradP₀ Ω u₀ v₀ p₁ ∧
      (∀ y ∈ Ω, spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • v₀ z) y = 0) ∧
      IsNavierSlipBC slip C.wall C.normal v₀ := by
  intro Ω v₀ p₁
  have hΩ : IsOpen Ω := hC.isOpen_pore_inter_interior
  have hw_per : ∀ j, MeasureTheory.IsZPeriodic (w j) := fun j ↦ (hpress j).1
  have hPi_per : ∀ j, MeasureTheory.IsZPeriodic (Pi j) := fun j ↦ (hpress j).2.1
  have hw_cd : ∀ j, ContDiffOn ℝ 2 (w j) Ω := fun j ↦ (hpress j).2.2.2.1
  have hPi_diff : ∀ j, DifferentiableOn ℝ (Pi j) Ω := fun j ↦ (hpress j).2.2.2.2.1
  have hpde_j : ∀ j, ∀ y ∈ Ω,
      euBar • (EuclideanSpace.single j 1 + spatialGrad (Pi j) y) =
        -(re⁻¹ • divMatrix
          (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
            (gradMatrix (w j) z)) y) :=
    fun j y hy ↦ ((hpress j).2.2.2.2.2.2.2.1 y hy).1
  have hmass_j : ∀ j, ∀ y ∈ Ω,
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ z) • w j z) y = 0 :=
    fun j y hy ↦ ((hpress j).2.2.2.2.2.2.2.1 y hy).2
  have hslip_j : ∀ j, IsNavierSlipBC slip C.wall C.normal (w j) :=
    fun j ↦ (hpress j).2.2.2.2.2.2.2.2
  obtain ⟨hw₀_per, hPi₀_per, hu₀, hw₀_cd, hPi₀_diff, _, _, hsurf_pde, hslip₀⟩ :=
    isSurfaceTensionCellSol_iff.mp hsurf
  have hv₀_per : MeasureTheory.IsZPeriodic v₀ :=
    (isZPeriodic_sum Finset.univ fun j _ ↦ (isZPeriodic_const (gradP₀ j)).smul (hw_per j)).neg.sub
      hw₀_per
  have hp₁_per : MeasureTheory.IsZPeriodic p₁ :=
    ((isZPeriodic_sum Finset.univ fun j _ ↦
      (isZPeriodic_const (gradP₀ j)).mul (hPi_per j)).add hPi₀_per).add (isZPeriodic_const p₁tilde)
  exact ⟨hv₀_per, hp₁_per,
    velocity_decomposition_mom hΩ hu₀ hw_cd hPi_diff hw₀_cd hPi₀_diff hpde_j
      (fun y hy ↦ (hsurf_pde y hy).1) gradP₀ p₁tilde,
    velocity_decomposition_mass hΩ hu₀ hw_cd hw₀_cd hmass_j (fun y hy ↦ (hsurf_pde y hy).2) gradP₀,
    velocity_decomposition_slip hslip_j hslip₀ gradP₀⟩

/-- Residual of the literal printed pressure cell equation `\label{eq:velocity_pressure}` /
`\label{eq:two_scale_cell_permeability}` (`euBar • (e_j + ∇_y Pi) - re⁻¹ • div(μ S(w))`). -/
def literalPressureCellMomResidual (M euBar re : ℝ) (u₀ : ℝ^d → ℝ) (j : Fin d)
    (w : ℝ^d → ℝ^d) (Pi : ℝ^d → ℝ) (y : ℝ^d) : ℝ^d :=
  euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y) -
    re⁻¹ • divMatrix
      (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
        (gradMatrix w z)) y

theorem literalPressureCellMomResidual_def (M euBar re : ℝ) (u₀ : ℝ^d → ℝ) (j : Fin d)
    (w : ℝ^d → ℝ^d) (Pi : ℝ^d → ℝ) (y : ℝ^d) :
    literalPressureCellMomResidual M euBar re u₀ j w Pi y =
      euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y) -
        re⁻¹ • divMatrix
          (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
            (gradMatrix w z)) y := rfl

/-- Any solution of `IsPressureCellSol` has literal printed Eq. (40) residual equal to
`2 • euBar • (e_j + ∇_y Pi)`, which is nonzero whenever `euBar • (e_j + ∇_y Pi) ≠ 0`. -/
theorem velocity_decomposition_sign_discrepancy {C : PoreCell d} {R M euBar re slip : ℝ}
    {u₀ : ℝ^d → ℝ} {j : Fin d} {w : ℝ^d → ℝ^d} {Pi : ℝ^d → ℝ}
    (hsol : IsPressureCellSol C R M euBar re slip u₀ j w Pi)
    {y : ℝ^d} (hy : y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d))
    (hne : euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y) ≠ 0) :
    literalPressureCellMomResidual M euBar re u₀ j w Pi y =
      (2 : ℝ) • (euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y)) ∧
    literalPressureCellMomResidual M euBar re u₀ j w Pi y ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, hpde, _⟩ := isPressureCellSol_iff.mp hsol
  have heq := (hpde y hy).1.symm
  have hres : literalPressureCellMomResidual M euBar re u₀ j w Pi y =
      (2 : ℝ) • (euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y)) := by
    rw [literalPressureCellMomResidual_def,
      show re⁻¹ • divMatrix
        (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
          (gradMatrix w z)) y =
        -(euBar • (EuclideanSpace.single j 1 + spatialGrad Pi y)) from by
          rw [← neg_neg (re⁻¹ • _), ← heq],
      sub_neg_eq_add, two_smul]
  exact ⟨hres, hres ▸ smul_ne_zero (by norm_num) hne⟩

/-- Residual of the surface-tension cell equation `\label{eq:velocity_surface}` /
`\label{eq:two_scale_cell_interface}` using the printed positive viscous sign
(`euBar • ∇_y Pi₀ - re⁻¹ • div(μ S(w₀)) + ((re * ca)⁻¹ * (3 * xi / 2)) • div(∇_y u₀ ⊗ ∇_y u₀)`).
-/
def literalSurfaceCellMomResidual (M euBar re ca xi : ℝ) (u₀ : ℝ^d → ℝ)
    (w₀ : ℝ^d → ℝ^d) (Pi₀ : ℝ^d → ℝ) (y : ℝ^d) : ℝ^d :=
  euBar • spatialGrad Pi₀ y -
    re⁻¹ • divMatrix
      (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
        (gradMatrix w₀ z)) y +
    ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y

theorem literalSurfaceCellMomResidual_def (M euBar re ca xi : ℝ) (u₀ : ℝ^d → ℝ)
    (w₀ : ℝ^d → ℝ^d) (Pi₀ : ℝ^d → ℝ) (y : ℝ^d) :
    literalSurfaceCellMomResidual M euBar re ca xi u₀ w₀ Pi₀ y =
      euBar • spatialGrad Pi₀ y -
        re⁻¹ • divMatrix
          (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
            (gradMatrix w₀ z)) y +
        ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y := rfl

/-- Any solution of `IsSurfaceTensionCellSol` has positive-viscous-sign Eq. (41) / (50) residual
equal to `-2 • (re⁻¹ • div(μ S(w₀)))`, which is nonzero whenever `re⁻¹ • div(μ S(w₀)) ≠ 0`. -/
theorem surfaceTension_sign_discrepancy {C : PoreCell d} {R M euBar re ca xi slip : ℝ}
    {u₀ : ℝ^d → ℝ} {w₀ : ℝ^d → ℝ^d} {Pi₀ : ℝ^d → ℝ}
    (hsol : IsSurfaceTensionCellSol C R M euBar re ca xi slip u₀ w₀ Pi₀)
    {y : ℝ^d} (hy : y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d))
    (hne : re⁻¹ • divMatrix
      (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
        (gradMatrix w₀ z)) y ≠ 0) :
    literalSurfaceCellMomResidual M euBar re ca xi u₀ w₀ Pi₀ y =
      (-2 : ℝ) • (re⁻¹ • divMatrix
        (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
          (gradMatrix w₀ z)) y) ∧
    literalSurfaceCellMomResidual M euBar re ca xi u₀ w₀ Pi₀ y ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, hpde, _⟩ := isSurfaceTensionCellSol_iff.mp hsol
  have heq := (hpde y hy).1
  have hres : literalSurfaceCellMomResidual M euBar re ca xi u₀ w₀ Pi₀ y =
      (-2 : ℝ) • (re⁻¹ • divMatrix
        (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
          (gradMatrix w₀ z)) y) := by
    rw [literalSurfaceCellMomResidual_def, heq, neg_smul, two_smul]
    abel
  exact ⟨hres, hres ▸ smul_ne_zero (by norm_num) hne⟩

/-- The literal printed Eq. (37) / (41) / (50) capillary prefactor `ca⁻¹ * (3 * xi / 2)` differs
from the dimensionally consistent `(re * ca)⁻¹ * (3 * xi / 2)` prefactor whenever `re ≠ 0`,
`re ≠ 1`, `ca ≠ 0`, `xi ≠ 0`, and `div_y (∇_y u₀ ⊗ ∇_y u₀) ≠ 0`. -/
theorem surfaceCell_missing_re_discrepancy {re ca xi : ℝ} (hre0 : re ≠ 0) (hre1 : re ≠ 1)
    (hca : ca ≠ 0) (hxi : xi ≠ 0) {u₀ : ℝ^d → ℝ} {y : ℝ^d}
    (hcap : divMatrix (capillaryTensor u₀) y ≠ 0) :
    ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y ≠
      (ca⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor u₀) y := by
  intro heq
  apply hcap
  have hdiff : (((re * ca)⁻¹ * ((3 * xi) / 2)) - (ca⁻¹ * ((3 * xi) / 2))) •
      divMatrix (capillaryTensor u₀) y = 0 := by
    rw [sub_smul, heq, sub_self]
  refine (smul_eq_zero.mp hdiff).resolve_left ?_
  have hfac : (re * ca)⁻¹ * ((3 * xi) / 2) - ca⁻¹ * ((3 * xi) / 2) =
      ((1 - re) * (re * ca)⁻¹) * ((3 * xi) / 2) := by
    field_simp
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hre1.symm)
      (inv_ne_zero (mul_ne_zero hre0 hca)))
    (div_ne_zero (mul_ne_zero (by norm_num) hxi) (by norm_num))

/-- **Missing-parentheses discrepancy in cell viscous stress** (lines 986–987, 1005–1006,
1110–1111, 1130–1131): omitting parentheses around `2 ε_y(w) - (2 / 3)(∇_y · w) I` inside
`μ(u₀)(...)` yields `μ • (2 • symmGrad w y) - (2 / 3) • (spatialDiv w y • 1)`, which differs from
`newtonViscousStress μ 0 (gradMatrix w y)` whenever `μ ≠ 1` and
`spatialDiv w y ≠ 0`. -/
theorem cellProblem_missing_parens_discrepancy {μ : ℝ} (hμ : μ ≠ 1) {w : ℝ^d → ℝ^d} {y : ℝ^d}
    (hdiv : spatialDiv w y ≠ 0) :
    μ • ((2 : ℝ) • symmGrad w y) -
        (2 / 3 : ℝ) • (spatialDiv w y • (1 : Matrix (Fin d) (Fin d) ℝ)) ≠
      newtonViscousStress μ 0 (gradMatrix w y) := by
  have hd : d ≠ 0 := by rintro rfl; simp [spatialDiv_apply] at hdiv
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  intro heq
  have hent := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i0 i0) heq
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    newtonViscousStress_gradMatrix_apply, Matrix.one_apply_eq] at hent
  have hprod : (μ - 1) * ((2 / 3 : ℝ) * spatialDiv w y) = 0 := by linarith
  exact absurd (mul_eq_zero.mp hprod)
    (not_or.mpr ⟨sub_ne_zero.mpr hμ, mul_ne_zero (by norm_num) hdiv⟩)

end VelocityCellProblems

end Papers.arxiv_2306_17644
