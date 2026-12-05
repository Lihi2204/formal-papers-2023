module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00045.Basic

/-!
# Control Training Losses, Regularity Classes, and Tangent Projection Assumptions

Population and empirical Monte Carlo / trajectory training losses, regularity and spectral-decay
function classes, ROM regularity and tangent projection error assumptions, and non-vacuity
witnesses (`arXiv:2302.00045`, Algorithms 3.1–3.2 and Sections 3.2, 3.3.1, and 4.1).

## Main declarations

- **Training and control losses**: `populationTangentLoss`, `populationNormalEqLoss`,
  `populationNormalEqLoss_eq_zero_iff`, `exists_populationNormalEqLoss_eq_zero`,
  `ae_isMinOn_tangentLoss_iff_populationNormalEqLoss_eq_zero`,
  `populationTangentLoss_le_of_populationNormalEqLoss_eq_zero`,
  `isMinOn_populationTangentLoss_iff_isMinOn_populationNormalEqLoss`, `empiricalGramMatrix`,
  `empiricalLoadVector`, `empiricalNormalEqLoss`, `empiricalNormalEqLoss_eq_zero_iff`,
  `eulerControlTrajectory`, `empiricalTrajectoryLoss`, `empiricalTrajectoryLoss_eq_zero_iff`,
  `combinedControlLoss`, `combinedControlLoss_eq_zero_iff`, `empiricalTangentLoss`,
  `empiricalTangentLoss_eq_zero_iff`, `empiricalInitFitLoss`, `empiricalInitFitLoss_eq_zero_iff`.
- **Function classes, ROM regularity, and projection assumptions**: `MemBoundedC1Class`,
  `MemBoundedC1Class.abs_partialDeriv_le`, `MemSpectralDecayClass`,
  `continuousOn_gramMatrix_of_continuous_toLp`, `continuousOn_loadVector_of_continuous_toLp`,
  `continuousOn_rhsEnergy_of_continuous_toLp`, `SatisfiesROMRegularity`,
  `HasTangentProjectionBound`, `HasArbitraryTangentProjection`.
- **Non-vacuity witnesses**: `exists_isEvolutionIVPSolution_and_not`,
  `exists_populationNormalEqLoss_zero_and_populationTangentLoss_pos`,
  `exists_hasTangentProjectionBound_and_not`, `exists_memBoundedC1Class_and_not`,
  `exists_memSpectralDecayClass_and_not`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 3.2 (`\eqref{eq:total_loss}`, Algorithms `\label{alg:neural-control}` &
  `\label{alg:solving-ivp}`) and Section 4.1 (`\label{subsec:training}`,
  `\eqref{eq:proj_loss}`, `\eqref{eq:empirical_loss}`, `\eqref{eq:data-driven}`,
  `\eqref{eq:final-loss}`): `populationTangentLoss`, `populationNormalEqLoss`,
  `populationNormalEqLoss_eq_zero_iff`, `exists_populationNormalEqLoss_eq_zero`,
  `ae_isMinOn_tangentLoss_iff_populationNormalEqLoss_eq_zero`,
  `populationTangentLoss_le_of_populationNormalEqLoss_eq_zero`,
  `isMinOn_populationTangentLoss_iff_isMinOn_populationNormalEqLoss`,
  `exists_populationNormalEqLoss_zero_and_populationTangentLoss_pos`,
  `empiricalGramMatrix`, `empiricalLoadVector`, `empiricalNormalEqLoss`, `eulerControlTrajectory`,
  `empiricalTrajectoryLoss`, `combinedControlLoss`, `empiricalTangentLoss`, `empiricalInitFitLoss`.
- Section 3.3.1 (`\label{assump:regularity}`, `\eqref{eq:def_F}`, `\eqref{eq:ex-funclass-G}`):
  `MemBoundedC1Class`,
  `MemBoundedC1Class.abs_partialDeriv_le`, `MemSpectralDecayClass`, `SatisfiesROMRegularity`,
  `HasTangentProjectionBound`, `HasArbitraryTangentProjection`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

/-! #### Population, Empirical Collocation, and Trajectory Control Losses -/

section TrainingLosses
variable {m : ℕ} {X : Type*}

section PopulationLosses
variable [MeasurableSpace X] (u : EuclideanSpace ℝ (Fin m) → X → ℝ)
  (F : (X → ℝ) → X → ℝ) (μ : Measure X) (ν : Measure (EuclideanSpace ℝ (Fin m)))
  (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

/-- Population tangent projection loss `ℓ(V) = ∫ ψ_θ(V(θ)) dν(θ)`. -/
def populationTangentLoss : ℝ := ∫ θ, tangentLoss u F μ θ (V θ) ∂ν

theorem populationTangentLoss_def :
    populationTangentLoss u F μ ν V = ∫ θ, tangentLoss u F μ θ (V θ) ∂ν := rfl

theorem populationTangentLoss_nonneg : 0 ≤ populationTangentLoss u F μ ν V :=
  integral_nonneg fun θ ↦ tangentLoss_nonneg u F μ θ (V θ)

/-- Population normal-equation residual loss `ℓ̄(V) = ∫ ‖G(θ) V(θ) - p(θ)‖^2 dν(θ)`. -/
def populationNormalEqLoss : ℝ :=
  ∫ θ, ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2 ∂ν

theorem populationNormalEqLoss_def : populationNormalEqLoss u F μ ν V =
    ∫ θ, ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2 ∂ν := rfl

theorem populationNormalEqLoss_nonneg : 0 ≤ populationNormalEqLoss u F μ ν V :=
  integral_nonneg fun _ ↦ sq_nonneg _
end PopulationLosses

/-- Under integrability, `populationNormalEqLoss = 0` iff `G(θ) V(θ) = p(θ)` holds `ν`-a.e. -/
theorem populationNormalEqLoss_eq_zero_iff [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {ν : Measure (EuclideanSpace ℝ (Fin m))}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hint : Integrable
      (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2) ν) :
    populationNormalEqLoss u F μ ν V = 0 ↔
      ∀ᵐ θ ∂ν, (gramMatrix u μ θ).toEuclideanLin (V θ) = loadVector u F μ θ := by
  rw [populationNormalEqLoss_def,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun h ↦ h.mono fun θ ↦
    (gramMatrix_toEuclideanLin_eq_loadVector_iff_norm_sq_eq_zero u F μ θ (V θ)).mpr,
    fun h ↦ h.mono fun θ ↦
      (gramMatrix_toEuclideanLin_eq_loadVector_iff_norm_sq_eq_zero u F μ θ (V θ)).mp⟩

/-- **Section 4.1 zero-minimum attainment for `\eqref{eq:proj_loss}`**: whenever `∂_{θ_i} u_θ`
and `F(u_θ)` belong to `L^2(μ)` `ν`-almost everywhere, `populationNormalEqLoss` attains its
global minimum value `0` over unconstrained vector fields `V : ℝ^m → ℝ^m`. -/
theorem exists_populationNormalEqLoss_eq_zero [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {ν : Measure (EuclideanSpace ℝ (Fin m))}
    (hae : ∀ᵐ θ ∂ν,
      (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ) :
    ∃ V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      Integrable (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2) ν ∧
      populationNormalEqLoss u F μ ν V = 0 ∧
      IsMinOn (populationNormalEqLoss u F μ ν) Set.univ V := by
  classical
  let V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun θ ↦
    if h : (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ then
      (exists_gramMatrix_mulVec_eq_loadVector h.1 h.2).choose
    else 0
  have hae_zero : (fun _ : EuclideanSpace ℝ (Fin m) ↦ (0 : ℝ)) =ᵐ[ν]
      fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2 := by
    filter_upwards [hae] with θ hθ
    have hV : (gramMatrix u μ θ).toEuclideanLin (V θ) = loadVector u F μ θ := by
      dsimp only [V]; rw [dite_eq_left hθ]
      exact (exists_gramMatrix_mulVec_eq_loadVector hθ.1 hθ.2).choose_spec
    simp [hV]
  have hint : Integrable
      (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2) ν :=
    (integrable_zero _ _ ν).congr hae_zero
  have hval : populationNormalEqLoss u F μ ν V = 0 := by
    rw [populationNormalEqLoss_def, ← integral_congr_ae hae_zero, integral_zero]
  refine ⟨V, hint, hval, fun W _ ↦ ?_⟩
  change populationNormalEqLoss u F μ ν V ≤ populationNormalEqLoss u F μ ν W
  rw [hval]; exact populationNormalEqLoss_nonneg u F μ ν W

/-- **Section 4.1 pointwise-to-population optimality equivalence**: under `ν`-a.e. `L^2(μ)`
regularity and `ν`-integrability of the squared normal-equation residual, `V(θ)` globally
minimizes `tangentLoss u F μ θ` for `ν`-a.e. `θ` if and only if
`populationNormalEqLoss u F μ ν V = 0`. -/
theorem ae_isMinOn_tangentLoss_iff_populationNormalEqLoss_eq_zero [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {ν : Measure (EuclideanSpace ℝ (Fin m))}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hae : ∀ᵐ θ ∂ν,
      (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ)
    (hint : Integrable
      (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2) ν) :
    (∀ᵐ θ ∂ν, IsMinOn (tangentLoss u F μ θ) Set.univ (V θ)) ↔
      populationNormalEqLoss u F μ ν V = 0 := by
  rw [populationNormalEqLoss_eq_zero_iff hint]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hae, h] with θ hθ hmin
    exact (isMinOn_tangentLoss_univ_iff hθ.1 hθ.2 (V θ)).mp hmin
  · filter_upwards [hae, h] with θ hθ heq
    exact (isMinOn_tangentLoss_univ_iff hθ.1 hθ.2 (V θ)).mpr heq

/-- **Section 4.1 minimizer implication (`\bar{ℓ}(V) = 0 ⟹ V` minimizes `ℓ`)**: any integrable
control field `V` with `populationNormalEqLoss u F μ ν V = 0` achieves `populationTangentLoss`
no larger than any integrable competitor `W`. -/
theorem populationTangentLoss_le_of_populationNormalEqLoss_eq_zero [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {ν : Measure (EuclideanSpace ℝ (Fin m))}
    {V W : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hae : ∀ᵐ θ ∂ν,
      (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ)
    (hint_norm : Integrable
      (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2) ν)
    (hint_V : Integrable (fun θ ↦ tangentLoss u F μ θ (V θ)) ν)
    (hint_W : Integrable (fun θ ↦ tangentLoss u F μ θ (W θ)) ν)
    (hzero : populationNormalEqLoss u F μ ν V = 0) :
    populationTangentLoss u F μ ν V ≤ populationTangentLoss u F μ ν W := by
  have hae_min :=
    (ae_isMinOn_tangentLoss_iff_populationNormalEqLoss_eq_zero hae hint_norm).mpr hzero
  exact integral_mono_ae hint_V hint_W (hae_min.mono fun θ hmin ↦ hmin (mem_univ (W θ)))

/-- **Section 4.1 functional-level minimizer equivalence (`ℓ` and `\bar{ℓ}` share minimizers)**:
whenever an integrable normal-equation solution `V_star` exists, a field `V` in the integrable
admissible class `𝒮 = {W | Integrable (θ ↦ tangentLoss u F μ θ (W θ)) ν}` minimizes
`populationTangentLoss` on `𝒮` if and only if it minimizes `populationNormalEqLoss` on `𝒮`
(equivalently, `populationNormalEqLoss u F μ ν V = 0`). -/
theorem isMinOn_populationTangentLoss_iff_isMinOn_populationNormalEqLoss [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {ν : Measure (EuclideanSpace ℝ (Fin m))}
    {V V_star : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hae : ∀ᵐ θ ∂ν,
      (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ)
    (hstar_int : Integrable (fun θ ↦ tangentLoss u F μ θ (V_star θ)) ν)
    (hstar_eq : ∀ᵐ θ ∂ν, (gramMatrix u μ θ).toEuclideanLin (V_star θ) = loadVector u F μ θ)
    (hint_V : Integrable (fun θ ↦ tangentLoss u F μ θ (V θ)) ν)
    (hint_norm : Integrable
      (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V θ) - loadVector u F μ θ‖ ^ 2) ν) :
    let 𝒮 := {W : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) |
      Integrable (fun θ ↦ tangentLoss u F μ θ (W θ)) ν}
    (IsMinOn (populationTangentLoss u F μ ν) 𝒮 V ↔
      IsMinOn (populationNormalEqLoss u F μ ν) 𝒮 V) ∧
    (IsMinOn (populationTangentLoss u F μ ν) 𝒮 V ↔
      populationNormalEqLoss u F μ ν V = 0) := by
  intro 𝒮
  have hstar_zero_ae : (fun _ : EuclideanSpace ℝ (Fin m) ↦ (0 : ℝ)) =ᵐ[ν]
      fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (V_star θ) - loadVector u F μ θ‖ ^ 2 := by
    filter_upwards [hstar_eq] with θ hθ; simp [hθ]
  have hstar_norm_zero : populationNormalEqLoss u F μ ν V_star = 0 := by
    rw [populationNormalEqLoss_def, ← integral_congr_ae hstar_zero_ae, integral_zero]
  have hiff_zero : IsMinOn (populationTangentLoss u F μ ν) 𝒮 V ↔
      populationNormalEqLoss u F μ ν V = 0 := by
    refine ⟨fun hmin ↦ ?_, fun hzero W hW ↦
      populationTangentLoss_le_of_populationNormalEqLoss_eq_zero hae hint_norm hint_V hW hzero⟩
    have hle : populationTangentLoss u F μ ν V ≤ populationTangentLoss u F μ ν V_star :=
      hmin hstar_int
    have hae_le : ∀ᵐ θ ∂ν,
        0 ≤ tangentLoss u F μ θ (V θ) - tangentLoss u F μ θ (V_star θ) := by
      filter_upwards [hae, hstar_eq] with θ hθ heq
      have hmin_star := (isMinOn_tangentLoss_univ_iff hθ.1 hθ.2 (V_star θ)).mpr heq
      exact sub_nonneg.mpr (hmin_star (mem_univ (V θ)))
    have hint_diff : Integrable
        (fun θ ↦ tangentLoss u F μ θ (V θ) - tangentLoss u F μ θ (V_star θ)) ν :=
      hint_V.sub hstar_int
    have hint_eq_zero :
        ∫ θ, (tangentLoss u F μ θ (V θ) - tangentLoss u F μ θ (V_star θ)) ∂ν = 0 := by
      apply le_antisymm
      · rw [integral_sub hint_V hstar_int]; linarith [populationTangentLoss_def u F μ ν V,
          populationTangentLoss_def u F μ ν V_star]
      · exact integral_nonneg_of_ae hae_le
    have hae_diff_zero :
        (fun θ ↦ tangentLoss u F μ θ (V θ) - tangentLoss u F μ θ (V_star θ)) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_le hint_diff).mp hint_eq_zero
    refine (ae_isMinOn_tangentLoss_iff_populationNormalEqLoss_eq_zero hae hint_norm).mp ?_
    filter_upwards [hae, hstar_eq, hae_diff_zero] with θ hθ heq hdz
    have hmin_star := (isMinOn_tangentLoss_univ_iff hθ.1 hθ.2 (V_star θ)).mpr heq
    have heq_val : tangentLoss u F μ θ (V θ) = tangentLoss u F μ θ (V_star θ) :=
      sub_eq_zero.mp hdz
    intro w hw; change tangentLoss u F μ θ (V θ) ≤ tangentLoss u F μ θ w
    rw [heq_val]; exact hmin_star hw
  refine ⟨hiff_zero.trans ⟨fun hzero W _ ↦ ?_, fun hmin ↦ ?_⟩, hiff_zero⟩
  · change populationNormalEqLoss u F μ ν V ≤ populationNormalEqLoss u F μ ν W
    rw [hzero]; exact populationNormalEqLoss_nonneg u F μ ν W
  · exact le_antisymm ((hmin hstar_int).trans_eq hstar_norm_zero)
      (populationNormalEqLoss_nonneg u F μ ν V)

section EmpiricalCollocation
variable {ι_x : Type*} [Fintype ι_x] (u : EuclideanSpace ℝ (Fin m) → X → ℝ)

/-- Empirical spatial Monte Carlo Gram matrix on sample nodes `pts_x : ι_x → X`. -/
def empiricalGramMatrix (pts_x : ι_x → X) (θ : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (∑ k : ι_x, partialDeriv i (fun θ' ↦ u θ' (pts_x k)) θ *
    partialDeriv j (fun θ' ↦ u θ' (pts_x k)) θ) / (Fintype.card ι_x : ℝ)

theorem empiricalGramMatrix_def (pts_x : ι_x → X) (θ : EuclideanSpace ℝ (Fin m)) :
    empiricalGramMatrix u pts_x θ = Matrix.of fun i j ↦
      (∑ k : ι_x, partialDeriv i (fun θ' ↦ u θ' (pts_x k)) θ *
        partialDeriv j (fun θ' ↦ u θ' (pts_x k)) θ) / (Fintype.card ι_x : ℝ) := rfl

@[simp, grind =] theorem empiricalGramMatrix_apply (pts_x : ι_x → X)
    (θ : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    empiricalGramMatrix u pts_x θ i j = (∑ k : ι_x, partialDeriv i (fun θ' ↦ u θ' (pts_x k)) θ *
      partialDeriv j (fun θ' ↦ u θ' (pts_x k)) θ) / (Fintype.card ι_x : ℝ) := rfl

theorem isSymm_empiricalGramMatrix (pts_x : ι_x → X) (θ : EuclideanSpace ℝ (Fin m)) :
    (empiricalGramMatrix u pts_x θ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, empiricalGramMatrix_apply]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Empirical spatial Monte Carlo load vector on sample nodes `pts_x : ι_x → X`. -/
def empiricalLoadVector (F : (X → ℝ) → X → ℝ) (pts_x : ι_x → X)
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦
    (∑ k : ι_x, partialDeriv i (fun θ' ↦ u θ' (pts_x k)) θ * F (u θ) (pts_x k)) /
      (Fintype.card ι_x : ℝ)

theorem empiricalLoadVector_def (F : (X → ℝ) → X → ℝ) (pts_x : ι_x → X)
    (θ : EuclideanSpace ℝ (Fin m)) : empiricalLoadVector u F pts_x θ =
      (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦
        (∑ k : ι_x, partialDeriv i (fun θ' ↦ u θ' (pts_x k)) θ * F (u θ) (pts_x k)) /
          (Fintype.card ι_x : ℝ) := rfl

@[simp, grind =] theorem empiricalLoadVector_apply (F : (X → ℝ) → X → ℝ) (pts_x : ι_x → X)
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin m) : empiricalLoadVector u F pts_x θ i =
      (∑ k : ι_x, partialDeriv i (fun θ' ↦ u θ' (pts_x k)) θ * F (u θ) (pts_x k)) /
        (Fintype.card ι_x : ℝ) := rfl

/-- Empirical normal-equation collocation loss `ℓ_1(V)` (totalizing to `0` on empty `ι_θ`). -/
def empiricalNormalEqLoss {ι_θ : Type*} [Fintype ι_θ] (F : (X → ℝ) → X → ℝ) (pts_x : ι_x → X)
    (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ j : ι_θ, ‖(empiricalGramMatrix u pts_x (pts_θ j)).toEuclideanLin (V (pts_θ j)) -
    empiricalLoadVector u F pts_x (pts_θ j)‖ ^ 2) / (Fintype.card ι_θ : ℝ)

theorem empiricalNormalEqLoss_def {ι_θ : Type*} [Fintype ι_θ] (F : (X → ℝ) → X → ℝ)
    (pts_x : ι_x → X) (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    empiricalNormalEqLoss u F pts_x pts_θ V =
      (∑ j : ι_θ, ‖(empiricalGramMatrix u pts_x (pts_θ j)).toEuclideanLin (V (pts_θ j)) -
        empiricalLoadVector u F pts_x (pts_θ j)‖ ^ 2) / (Fintype.card ι_θ : ℝ) := rfl

theorem empiricalNormalEqLoss_nonneg {ι_θ : Type*} [Fintype ι_θ] (F : (X → ℝ) → X → ℝ)
    (pts_x : ι_x → X) (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ empiricalNormalEqLoss u F pts_x pts_θ V :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty finite parameter sample, `empiricalNormalEqLoss = 0` iff every sampled empirical
normal equation holds. -/
theorem empiricalNormalEqLoss_eq_zero_iff {ι_θ : Type*} [Fintype ι_θ] [Nonempty ι_θ]
    (F : (X → ℝ) → X → ℝ) (pts_x : ι_x → X) (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    empiricalNormalEqLoss u F pts_x pts_θ V = 0 ↔
      ∀ j : ι_θ, (empiricalGramMatrix u pts_x (pts_θ j)).toEuclideanLin (V (pts_θ j)) =
        empiricalLoadVector u F pts_x (pts_θ j) := by
  have hcard : (Fintype.card ι_θ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [empiricalNormalEqLoss_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
end EmpiricalCollocation

/-- Discrete parameter trajectory `θ_{k+1} = θ_k + h • V(θ_k)` via `forwardEulerStep`. -/
def eulerControlTrajectory (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (h : ℝ) (θ₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => θ₀
  | k + 1 => forwardEulerStep V h (eulerControlTrajectory V h θ₀ k)

@[simp, grind =]
theorem eulerControlTrajectory_zero (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (h : ℝ) (θ₀ : EuclideanSpace ℝ (Fin m)) : eulerControlTrajectory V h θ₀ 0 = θ₀ := rfl

@[simp, grind =]
theorem eulerControlTrajectory_succ (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (h : ℝ) (θ₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    eulerControlTrajectory V h θ₀ (k + 1) =
      eulerControlTrajectory V h θ₀ k + h • V (eulerControlTrajectory V h θ₀ k) := by
  rw [eulerControlTrajectory, forwardEulerStep_apply]

theorem eulerControlTrajectory_eq_iterate (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (h : ℝ) (θ₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    eulerControlTrajectory V h θ₀ k = (forwardEulerStep V h)^[k] θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eulerControlTrajectory, Function.iterate_succ_apply', ih]

section EmpiricalTraj
variable {ι_traj ι_t : Type*} [Fintype ι_traj] [Fintype ι_t]
  (θ_traj v_traj : ι_traj → ι_t → EuclideanSpace ℝ (Fin m))
  (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

/-- Data-driven trajectory velocity-matching loss `ℓ_2(V)` (totalizing to `0` on empty indices). -/
def empiricalTrajectoryLoss : ℝ :=
  (∑ i : ι_traj, ∑ k : ι_t, ‖V (θ_traj i k) - v_traj i k‖ ^ 2) /
    ((Fintype.card ι_traj : ℝ) * (Fintype.card ι_t : ℝ))

theorem empiricalTrajectoryLoss_def : empiricalTrajectoryLoss θ_traj v_traj V =
    (∑ i : ι_traj, ∑ k : ι_t, ‖V (θ_traj i k) - v_traj i k‖ ^ 2) /
      ((Fintype.card ι_traj : ℝ) * (Fintype.card ι_t : ℝ)) := rfl

theorem empiricalTrajectoryLoss_nonneg : 0 ≤ empiricalTrajectoryLoss θ_traj v_traj V :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- On nonempty trajectory/time index sets, `empiricalTrajectoryLoss = 0` iff `V` matches every
target velocity. -/
theorem empiricalTrajectoryLoss_eq_zero_iff [Nonempty ι_traj] [Nonempty ι_t] :
    empiricalTrajectoryLoss θ_traj v_traj V = 0 ↔
      ∀ (i : ι_traj) (k : ι_t), V (θ_traj i k) = v_traj i k := by
  have hdenom : ((Fintype.card ι_traj : ℝ) * (Fintype.card ι_t : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne' (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [empiricalTrajectoryLoss_def, div_eq_zero_iff, or_iff_left hdenom,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]
end EmpiricalTraj

section CombinedLoss
variable {ι_x ι_θ ι_traj ι_t : Type*} [Fintype ι_x] [Fintype ι_θ] [Fintype ι_traj] [Fintype ι_t]
  (w₁ w₂ : ℝ) (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (pts_x : ι_x → X)
  (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
  (θ_traj v_traj : ι_traj → ι_t → EuclideanSpace ℝ (Fin m))
  (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))

/-- Combined neural-control training objective `ℓ_total(V) = w₁ * ℓ_1(V) + w₂ * ℓ_2(V)`. -/
def combinedControlLoss : ℝ :=
  w₁ * empiricalNormalEqLoss u F pts_x pts_θ V + w₂ * empiricalTrajectoryLoss θ_traj v_traj V

theorem combinedControlLoss_def : combinedControlLoss w₁ w₂ u F pts_x pts_θ θ_traj v_traj V =
    w₁ * empiricalNormalEqLoss u F pts_x pts_θ V +
      w₂ * empiricalTrajectoryLoss θ_traj v_traj V := rfl

@[simp, grind =]
theorem combinedControlLoss_zero_right :
    combinedControlLoss w₁ 0 u F pts_x pts_θ θ_traj v_traj V =
      w₁ * empiricalNormalEqLoss u F pts_x pts_θ V := by simp [combinedControlLoss_def]

theorem combinedControlLoss_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    0 ≤ combinedControlLoss w₁ w₂ u F pts_x pts_θ θ_traj v_traj V :=
  add_nonneg (mul_nonneg hw₁ (empiricalNormalEqLoss_nonneg u F pts_x pts_θ V))
    (mul_nonneg hw₂ (empiricalTrajectoryLoss_nonneg θ_traj v_traj V))

/-- With strictly positive weights on nonempty grids, `combinedControlLoss = 0` iff both empirical
normal equations and trajectory velocity targets are matched exactly. -/
theorem combinedControlLoss_eq_zero_iff [Nonempty ι_θ] [Nonempty ι_traj] [Nonempty ι_t]
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    combinedControlLoss w₁ w₂ u F pts_x pts_θ θ_traj v_traj V = 0 ↔
      (∀ j : ι_θ, (empiricalGramMatrix u pts_x (pts_θ j)).toEuclideanLin (V (pts_θ j)) =
        empiricalLoadVector u F pts_x (pts_θ j)) ∧
      ∀ (i : ι_traj) (k : ι_t), V (θ_traj i k) = v_traj i k := by
  rw [combinedControlLoss_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hw₁.le (empiricalNormalEqLoss_nonneg u F pts_x pts_θ V))
      (mul_nonneg hw₂.le (empiricalTrajectoryLoss_nonneg θ_traj v_traj V)),
    mul_eq_zero, mul_eq_zero, or_iff_right hw₁.ne', or_iff_right hw₂.ne',
    empiricalNormalEqLoss_eq_zero_iff, empiricalTrajectoryLoss_eq_zero_iff]
end CombinedLoss

section AlgorithmLosses
variable {ι_x ι_θ : Type*} [Fintype ι_x] [Fintype ι_θ]
  (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (pts_x : ι_x → X)

/-- Empirical Monte Carlo tangent residual loss `ℓ̂(V)` on parameter-space samples `pts_θ` and
spatial samples `pts_x` (`main.tex` lines 499–501, Algorithm 3.1; totalizing to `0` on empty
sample index sets). -/
def empiricalTangentLoss (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ k : ι_θ, (∑ n : ι_x,
      (paramDirectionalDeriv u (pts_θ k) (V (pts_θ k)) (pts_x n) -
        F (u (pts_θ k)) (pts_x n)) ^ 2) / (Fintype.card ι_x : ℝ)) /
    (Fintype.card ι_θ : ℝ)

theorem empiricalTangentLoss_def (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    empiricalTangentLoss u F pts_x pts_θ V =
      (∑ k : ι_θ, (∑ n : ι_x,
          (paramDirectionalDeriv u (pts_θ k) (V (pts_θ k)) (pts_x n) -
            F (u (pts_θ k)) (pts_x n)) ^ 2) / (Fintype.card ι_x : ℝ)) /
        (Fintype.card ι_θ : ℝ) := rfl

theorem empiricalTangentLoss_nonneg (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ empiricalTangentLoss u F pts_x pts_θ V :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- On nonempty parameter and spatial sample grids, `empiricalTangentLoss = 0` iff the tangent PDE
identity `∇_θ u_{θ_k}(x_n) · V(θ_k) = F(u_{θ_k})(x_n)` holds at every sample pair. -/
theorem empiricalTangentLoss_eq_zero_iff [Nonempty ι_x] [Nonempty ι_θ]
    (pts_θ : ι_θ → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    empiricalTangentLoss u F pts_x pts_θ V = 0 ↔
      ∀ (k : ι_θ) (n : ι_x),
        paramDirectionalDeriv u (pts_θ k) (V (pts_θ k)) (pts_x n) =
          F (u (pts_θ k)) (pts_x n) := by
  have hx : (Fintype.card ι_x : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hθ : (Fintype.card ι_θ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [empiricalTangentLoss_def, div_eq_zero_iff, or_iff_left hθ,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)]
  simp only [Finset.mem_univ, forall_const, div_eq_zero_iff, or_iff_left hx,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, sub_eq_zero]

/-- Empirical Monte Carlo initial-value fitting loss `(1 / N) ∑_n (u_θ(x_n) - g(x_n))^2`
(`main.tex` line 536, Algorithm 3.2; totalizing to `0` on empty `ι_x`). -/
def empiricalInitFitLoss (g : X → ℝ) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ n : ι_x, (u θ (pts_x n) - g (pts_x n)) ^ 2) / (Fintype.card ι_x : ℝ)

theorem empiricalInitFitLoss_def (g : X → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    empiricalInitFitLoss u pts_x g θ =
      (∑ n : ι_x, (u θ (pts_x n) - g (pts_x n)) ^ 2) / (Fintype.card ι_x : ℝ) := rfl

theorem empiricalInitFitLoss_nonneg (g : X → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ empiricalInitFitLoss u pts_x g θ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty spatial sample grid, `empiricalInitFitLoss = 0` iff `u θ` matches `g` at every
sample node. -/
theorem empiricalInitFitLoss_eq_zero_iff [Nonempty ι_x] (g : X → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    empiricalInitFitLoss u pts_x g θ = 0 ↔ ∀ n : ι_x, u θ (pts_x n) = g (pts_x n) := by
  have hx : (Fintype.card ι_x : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [empiricalInitFitLoss_def, div_eq_zero_iff, or_iff_left hx,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero]
end AlgorithmLosses
end TrainingLosses

/-! ### 4. Function Classes `𝓕^L`, `𝓖^{C, γ}`, ROM Regularity, and Tangent Projection Bounds -/

section AssumptionsAndFunctionClasses
section BoundedC1
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Bounded `C^1` function class `𝓕^L(Ω) = {f ∈ C^1(Ω) ∩ C(closure Ω) : ‖f‖_∞ ≤ L, ‖∇f‖_∞ ≤ L}`
from `\eqref{eq:def_F}` (`main.tex` line 610). -/
def MemBoundedC1Class : Prop :=
  ContDiffOn ℝ 1 f Ω ∧ ContinuousOn f (closure Ω) ∧
    (∀ x ∈ closure Ω, |f x| ≤ L) ∧ ∀ x ∈ Ω, ‖spatialGrad f x‖ ≤ L

theorem memBoundedC1Class_def : MemBoundedC1Class Ω L f =
    (ContDiffOn ℝ 1 f Ω ∧ ContinuousOn f (closure Ω) ∧
      (∀ x ∈ closure Ω, |f x| ≤ L) ∧ ∀ x ∈ Ω, ‖spatialGrad f x‖ ≤ L) := rfl

@[simp, grind =] theorem memBoundedC1Class_iff : MemBoundedC1Class Ω L f ↔
    ContDiffOn ℝ 1 f Ω ∧ ContinuousOn f (closure Ω) ∧
      (∀ x ∈ closure Ω, |f x| ≤ L) ∧ ∀ x ∈ Ω, ‖spatialGrad f x‖ ≤ L :=
  Iff.rfl
end BoundedC1

/-- Every function in `MemBoundedC1Class Ω L` has coordinate partial derivatives bounded in
magnitude by `L` across `Ω`. -/
theorem MemBoundedC1Class.abs_partialDeriv_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemBoundedC1Class Ω L f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (i : Fin d) :
    |partialDeriv i f x| ≤ L := by
  have hi : |partialDeriv i f x| ≤ ‖spatialGrad f x‖ := by
    simpa only [spatialGrad_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (spatialGrad f x) i
  exact hi.trans (hf.2.2.2 x hx)

/-- Spectral coefficient decay class `𝓖^{C, γ}` relative to an orthonormal `HilbertBasis` `φ`. -/
def MemSpectralDecayClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : HilbertBasis ℕ ℝ H) (C γ : ℝ) (f : H) : Prop :=
  ∀ j : ℕ, |⟪f, φ j⟫_ℝ| ^ 2 ≤ C * ((j : ℝ) + 1) ^ (-γ)

theorem memSpectralDecayClass_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : HilbertBasis ℕ ℝ H) (C γ : ℝ) (f : H) :
    MemSpectralDecayClass φ C γ f = ∀ j : ℕ, |⟪f, φ j⟫_ℝ| ^ 2 ≤ C * ((j : ℝ) + 1) ^ (-γ) := rfl

@[simp, grind =] theorem memSpectralDecayClass_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : HilbertBasis ℕ ℝ H} {C γ : ℝ} {f : H} :
    MemSpectralDecayClass φ C γ f ↔ ∀ j : ℕ, |⟪f, φ j⟫_ℝ| ^ 2 ≤ C * ((j : ℝ) + 1) ^ (-γ) :=
  Iff.rfl

/-- Continuity of the `Lp ℝ 2 μ`-valued parameter derivative maps on `S` automatically implies
continuity of `θ ↦ gramMatrix u μ θ` on `S`. -/
theorem continuousOn_gramMatrix_of_continuous_toLp {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {μ : Measure X} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hgrad : ∀ θ ∈ S, ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hcont_grad : ∀ i : Fin m, Continuous fun θ : S ↦
      (hgrad θ.1 θ.2 i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ.1)) :
    ContinuousOn (gramMatrix u μ) S := by
  rw [continuousOn_iff_continuous_domRestrict]; refine continuous_matrix fun i j ↦ ?_
  have heq : (fun θ : S ↦ (S.domRestrict (gramMatrix u μ) θ) i j) =
      fun θ : S ↦ ⟪(hgrad θ.1 θ.2 i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ.1),
        (hgrad θ.1 θ.2 j).toLp (fun x ↦ partialDeriv j (fun θ' ↦ u θ' x) θ.1)⟫_ℝ := by
    ext θ; change gramMatrix u μ θ.1 i j = _; rw [gramMatrix_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hgrad θ.1 θ.2 i),
      MemLp.coeFn_toLp (hgrad θ.1 θ.2 j)] with x hxi hxj; simp [hxi, hxj, mul_comm]
  rw [heq]; exact (hcont_grad i).inner (hcont_grad j)

/-- Continuity of the `Lp ℝ 2 μ` maps `θ ↦ ∂_{θ_i} u_θ` and `θ ↦ F(u_θ)` on `S` implies
continuity of `θ ↦ loadVector u F μ θ` on `S`. -/
theorem continuousOn_loadVector_of_continuous_toLp {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    (hgrad : ∀ θ ∈ S, ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : ∀ θ ∈ S, MemLp (F (u θ)) 2 μ)
    (hcont_grad : ∀ i : Fin m, Continuous fun θ : S ↦
      (hgrad θ.1 θ.2 i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ.1))
    (hcont_F : Continuous fun θ : S ↦ (hF θ.1 θ.2).toLp (F (u θ.1))) :
    ContinuousOn (loadVector u F μ) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcoord : Continuous fun θ : S ↦ fun i : Fin m ↦ loadVector u F μ θ.1 i := by
    refine continuous_pi fun i ↦ ?_
    have heq : (fun θ : S ↦ loadVector u F μ θ.1 i) =
        fun θ : S ↦ ⟪(hgrad θ.1 θ.2 i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ.1),
          (hF θ.1 θ.2).toLp (F (u θ.1))⟫_ℝ := by
      ext θ; rw [loadVector_apply, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hgrad θ.1 θ.2 i),
        MemLp.coeFn_toLp (hF θ.1 θ.2)] with x hxi hxF; simp [hxi, hxF, mul_comm]
    rw [heq]; exact (hcont_grad i).inner hcont_F
  exact (PiLp.continuous_toLp 2 _).comp hcoord

/-- Continuity of `θ ↦ F(u_θ)` in `Lp ℝ 2 μ` on `S` implies continuity of `rhsEnergy` on `S`. -/
theorem continuousOn_rhsEnergy_of_continuous_toLp {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hF : ∀ θ ∈ S, MemLp (F (u θ)) 2 μ)
    (hcont_F : Continuous fun θ : S ↦ (hF θ.1 θ.2).toLp (F (u θ.1))) :
    ContinuousOn (rhsEnergy u F μ) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : S.domRestrict (rhsEnergy u F μ) =
      fun θ : S ↦ ⟪(hF θ.1 θ.2).toLp (F (u θ.1)), (hF θ.1 θ.2).toLp (F (u θ.1))⟫_ℝ := by
    ext θ; change rhsEnergy u F μ θ.1 = _; rw [rhsEnergy_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hF θ.1 θ.2)] with x hxF; simp [hxF, sq]
  rw [heq]; exact hcont_F.inner hcont_F

section ROMRegularitySec
variable {m d : ℕ} (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ)
  (F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
  (Θ : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ)

/-- Regularity assumption on a reduced-order model `u` and differential operator `F`. -/
def SatisfiesROMRegularity : Prop :=
  (∀ θ ∈ closure Θ, ContDiffOn ℝ 3 (u θ) Ω ∧ ContinuousOn (u θ) (closure Ω)) ∧
    (∀ x ∈ closure Ω,
      ContDiffOn ℝ 2 (fun θ ↦ u θ x) Θ ∧ ContinuousOn (fun θ ↦ u θ x) (closure Θ)) ∧
    (∃ (hgrad : ∀ θ ∈ closure Θ, ∀ i : Fin m,
        MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
      (hF : ∀ θ ∈ closure Θ, MemLp (F (u θ)) 2 μ),
      (∀ i : Fin m, Continuous fun θ : closure Θ ↦
        (hgrad θ.1 θ.2 i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ.1)) ∧
        Continuous fun θ : closure Θ ↦ (hF θ.1 θ.2).toLp (F (u θ.1))) ∧
    ∀ θ ∈ closure Θ, MemBoundedC1Class Ω L (F (u θ))

theorem satisfiesROMRegularity_def : SatisfiesROMRegularity u F Ω μ Θ L =
    ((∀ θ ∈ closure Θ, ContDiffOn ℝ 3 (u θ) Ω ∧ ContinuousOn (u θ) (closure Ω)) ∧
      (∀ x ∈ closure Ω,
        ContDiffOn ℝ 2 (fun θ ↦ u θ x) Θ ∧ ContinuousOn (fun θ ↦ u θ x) (closure Θ)) ∧
      (∃ (hgrad : ∀ θ ∈ closure Θ, ∀ i : Fin m,
          MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
        (hF : ∀ θ ∈ closure Θ, MemLp (F (u θ)) 2 μ),
        (∀ i : Fin m, Continuous fun θ : closure Θ ↦
          (hgrad θ.1 θ.2 i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ.1)) ∧
          Continuous fun θ : closure Θ ↦ (hF θ.1 θ.2).toLp (F (u θ.1))) ∧
      ∀ θ ∈ closure Θ, MemBoundedC1Class Ω L (F (u θ))) := rfl
end ROMRegularitySec

section ROMRegCorollaries
variable {m d : ℕ} {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
  {F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {Θ : Set (EuclideanSpace ℝ (Fin m))} {L : ℝ}

theorem SatisfiesROMRegularity.continuousOn_gramMatrix
    (hreg : SatisfiesROMRegularity u F Ω μ Θ L) : ContinuousOn (gramMatrix u μ) (closure Θ) :=
  let ⟨hgrad, _, hcont_grad, _⟩ := hreg.2.2.1
  continuousOn_gramMatrix_of_continuous_toLp hgrad hcont_grad

theorem SatisfiesROMRegularity.continuousOn_loadVector
    (hreg : SatisfiesROMRegularity u F Ω μ Θ L) :
    ContinuousOn (loadVector u F μ) (closure Θ) :=
  let ⟨hgrad, hF, hcont_grad, hcont_F⟩ := hreg.2.2.1
  continuousOn_loadVector_of_continuous_toLp hgrad hF hcont_grad hcont_F

theorem SatisfiesROMRegularity.continuousOn_rhsEnergy
    (hreg : SatisfiesROMRegularity u F Ω μ Θ L) : ContinuousOn (rhsEnergy u F μ) (closure Θ) :=
  let ⟨_, hF, _, hcont_F⟩ := hreg.2.2.1
  continuousOn_rhsEnergy_of_continuous_toLp hF hcont_F
end ROMRegCorollaries

section TangentProjectionBounds
variable {m : ℕ} {X : Type*} [MeasurableSpace X]
  (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (μ : Measure X)
  (Θ : Set (EuclideanSpace ℝ (Fin m)))

/-- Tangent projection error bound `√(ψ_θ(α)) ≤ ε_bar` across `closure Θ`. -/
def HasTangentProjectionBound (ε_bar : ℝ) : Prop :=
  ∀ θ ∈ closure Θ,
    (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧ MemLp (F (u θ)) 2 μ ∧
      ∃ α : EuclideanSpace ℝ (Fin m), Real.sqrt (tangentLoss u F μ θ α) ≤ ε_bar

theorem hasTangentProjectionBound_def (ε_bar : ℝ) :
    HasTangentProjectionBound u F μ Θ ε_bar = (∀ θ ∈ closure Θ,
      (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ ∧
        ∃ α : EuclideanSpace ℝ (Fin m), Real.sqrt (tangentLoss u F μ θ α) ≤ ε_bar) := rfl

@[simp, grind =] theorem hasTangentProjectionBound_iff {u : EuclideanSpace ℝ (Fin m) → X → ℝ}
    {F : (X → ℝ) → X → ℝ} {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin m))} {ε_bar : ℝ} :
    HasTangentProjectionBound u F μ Θ ε_bar ↔ ∀ θ ∈ closure Θ,
      (∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ ∧
        ∃ α : EuclideanSpace ℝ (Fin m), Real.sqrt (tangentLoss u F μ θ α) ≤ ε_bar := Iff.rfl

theorem HasTangentProjectionBound.mono {u : EuclideanSpace ℝ (Fin m) → X → ℝ}
    {F : (X → ℝ) → X → ℝ} {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin m))} {ε₁ ε₂ : ℝ}
    (h : HasTangentProjectionBound u F μ Θ ε₁) (hε : ε₁ ≤ ε₂) :
    HasTangentProjectionBound u F μ Θ ε₂ :=
  fun θ hθ ↦ let ⟨hg, hF, α, hα⟩ := h θ hθ; ⟨hg, hF, α, hα.trans hε⟩
end TangentProjectionBounds

section ArbTangentProj
variable {ι X : Type*} [MeasurableSpace X] {m_fam : ι → ℕ}
  (u_fam : ∀ k : ι, EuclideanSpace ℝ (Fin (m_fam k)) → X → ℝ)
  (F : (X → ℝ) → X → ℝ) (μ : Measure X)

/-- Family-level arbitrary-accuracy tangent projection assumption (`∀ ε_bar > 0`). -/
def HasArbitraryTangentProjection : Prop :=
  ∀ ε_bar > 0, ∃ (k : ι) (Θ : Set (EuclideanSpace ℝ (Fin (m_fam k)))),
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ Θ.Nonempty ∧ HasTangentProjectionBound (u_fam k) F μ Θ ε_bar

theorem hasArbitraryTangentProjection_def : HasArbitraryTangentProjection u_fam F μ =
    (∀ ε_bar > 0, ∃ (k : ι) (Θ : Set (EuclideanSpace ℝ (Fin (m_fam k)))),
      IsOpen Θ ∧ Bornology.IsBounded Θ ∧ Θ.Nonempty ∧
        HasTangentProjectionBound (u_fam k) F μ Θ ε_bar) := rfl

@[simp, grind =] theorem hasArbitraryTangentProjection_iff
    {u_fam : ∀ k : ι, EuclideanSpace ℝ (Fin (m_fam k)) → X → ℝ}
    {F : (X → ℝ) → X → ℝ} {μ : Measure X} : HasArbitraryTangentProjection u_fam F μ ↔
      ∀ ε_bar > 0, ∃ (k : ι) (Θ : Set (EuclideanSpace ℝ (Fin (m_fam k)))),
        IsOpen Θ ∧ Bornology.IsBounded Θ ∧ Θ.Nonempty ∧
          HasTangentProjectionBound (u_fam k) F μ Θ ε_bar := Iff.rfl
end ArbTangentProj
end AssumptionsAndFunctionClasses

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses
private lemma midpoint_mem_unitBox1D :
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (1 / 2 : ℝ)) ∈
      (openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [coe_openBox]; intro _; change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num

/-- Non-vacuity and non-tautology witness for `IsEvolutionIVPSolution` on `openBox 0 1`. -/
theorem exists_isEvolutionIVPSolution_and_not :
    let Ω := (openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1)))
    ∃ (F : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ) (u_pos u_neg : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      (∃ x ∈ Ω, g x ≠ 0) ∧
      IsEvolutionIVPSolution F Ω 1 g u_pos ∧ ¬ IsEvolutionIVPSolution F Ω 1 g u_neg := by
  intro Ω
  let g := boxSineMode (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
  let F : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ := fun u x ↦ -u x
  let u_pos : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ Real.exp (-t) * g x
  let x_mid : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
  refine ⟨F, g, u_pos, (fun _ _ ↦ 1), ⟨x_mid, midpoint_mem_unitBox1D, ?_⟩, ?_, ?_⟩
  · simp only [g, boxSineMode_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    have harg : (1 : ℕ) * Real.pi * (x_mid 0 - 0) / (1 - 0) = Real.pi / 2 := by
      change ((1 : ℕ) : ℝ) * Real.pi * ((1 / 2 : ℝ) - 0) / (1 - 0) = Real.pi / 2; ring
    rw [harg, Real.sin_pi_div_two]; exact one_ne_zero
  · refine ⟨fun t _ x _ ↦ ?_, fun x _ ↦ by simp [u_pos], fun t _ x hx ↦ ?_⟩
    · simpa [u_pos, F, neg_mul] using ((hasDerivAt_neg t).exp).mul_const (g x)
    · simp only [u_pos, g]
      rw [boxSineMode_eq_zero_on_frontier (fun _ ↦ zero_lt_one) (fun _ ↦ 1) hx, mul_zero]
  · intro hbad
    have hx_fr : (0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier Ω := by
      refine ⟨mem_closure_iff_nhds.mpr fun U hU ↦ ?_, ?_⟩
      · obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
        let ε : ℝ := min (r / 2) (1 / 2); have hε : 0 < ε := lt_min (by linarith) (by norm_num)
        let y : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ ε
        refine ⟨y, hrU ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
          simp only [Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
          change Real.sqrt (ε ^ 2) < r; rw [Real.sqrt_sq hε.le]
          exact (min_le_left _ _).trans_lt (by linarith)
        · dsimp only [Ω]; rw [coe_openBox]; intro _; change 0 < ε ∧ ε < 1
          exact ⟨hε, (min_le_right _ _).trans_lt (by norm_num)⟩
      · rw [(openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)).isOpen.interior_eq]
        intro h0; rw [coe_openBox] at h0; exact lt_irrefl (0 : ℝ) (h0 0).1
    exact one_ne_zero (hbad.2.2 0 ⟨le_rfl, zero_le_one⟩ 0 hx_fr)

/-- Section 4.1 contrast witness on `Ω = (0, 1)`: for the 1D sine-mode ROM `u θ x = θ 0 * φ₁ x`
and PDE operator `F w x = -w x + φ₂ x`, `V_opt θ = -θ` achieves `populationNormalEqLoss = 0` and
globally minimizes `populationNormalEqLoss` and `populationTangentLoss`, whereas
`populationTangentLoss` has strictly positive minimum both over integrable fields on the Lebesgue
ball `Θ = B(0, 1)` and unconditionally over all fields `W : ℝ^1 → ℝ^1` on `Measure.dirac 0`. -/
theorem exists_populationNormalEqLoss_zero_and_populationTangentLoss_pos :
    let Ω := (openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1)))
    let μ := volume.restrict Ω
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let ν_leb := volume.restrict Θ
    let ν_pt := Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))
    ∃ (u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (V_opt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ V_opt ∧
      populationNormalEqLoss u F μ ν_leb V_opt = 0 ∧
      IsMinOn (populationNormalEqLoss u F μ ν_leb) Set.univ V_opt ∧
      IsMinOn (populationTangentLoss u F μ ν_leb)
        {W | Integrable (fun θ ↦ tangentLoss u F μ θ (W θ)) ν_leb} V_opt ∧
      (∀ W : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        Integrable (fun θ ↦ tangentLoss u F μ θ (W θ)) ν_leb →
          0 < populationTangentLoss u F μ ν_leb W) ∧
      populationNormalEqLoss u F μ ν_pt V_opt = 0 ∧
      (∀ W : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        0 < populationTangentLoss u F μ ν_pt W) := by
  intro Ω μ Θ ν_leb ν_pt
  have hab : ∀ i : Fin 1, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  let φ₁ := normalizedBoxSineMode (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
  let φ₂ := normalizedBoxSineMode (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)
  have hφ₁_sq : ∫ x in Ω, (φ₁ x) ^ 2 = 1 :=
    setIntegral_sq_normalizedBoxSineMode hab (fun _ ↦ Nat.one_pos)
  have hφ₂_sq : ∫ x in Ω, (φ₂ x) ^ 2 = 1 :=
    setIntegral_sq_normalizedBoxSineMode hab (fun _ ↦ Nat.zero_lt_two)
  have hφ₁₂ : ∫ x in Ω, φ₁ x * φ₂ x = 0 :=
    setIntegral_normalizedBoxSineMode_mul_eq_zero hab (fun _ ↦ Nat.one_pos)
      (fun _ ↦ Nat.zero_lt_two) (fun h ↦ by have := congrFun h 0; norm_num at this)
  have hφ₁_lp : MemLp φ₁ 2 μ :=
    (memLp_two_iff_integrable_sq
      (contDiff_normalizedBoxSineMode _ _ _).continuous.aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero (by rw [hφ₁_sq]; exact one_ne_zero))
  have hφ₂_lp : MemLp φ₂ 2 μ :=
    (memLp_two_iff_integrable_sq
      (contDiff_normalizedBoxSineMode _ _ _).continuous.aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero (by rw [hφ₂_sq]; exact one_ne_zero))
  let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun θ x ↦ θ 0 * φ₁ x
  let F : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun w x ↦ -w x + φ₂ x
  have hpd : ∀ (θ : EuclideanSpace ℝ (Fin 1)) (i : Fin 1),
      (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) = φ₁ := fun θ i ↦ by
    fin_cases i; ext x
    have hclm : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ u θ' x) =
        fun θ' ↦ (φ₁ x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ' := by
      ext θ'; simp [u, mul_comm]
    rw [hclm, partialDeriv_clm]; simp [EuclideanSpace.single]
  have htan_eq : ∀ θ w : EuclideanSpace ℝ (Fin 1),
      tangentLoss u F μ θ w = (w 0 + θ 0) ^ 2 + 1 := fun θ w ↦ by
    rw [tangentLoss_def]
    have hexp : (fun x ↦ (paramDirectionalDeriv u θ w x - F (u θ) x) ^ 2) =
        fun x ↦ ((w 0 + θ 0) ^ 2 * (φ₁ x) ^ 2 - 2 * (w 0 + θ 0) * (φ₁ x * φ₂ x)) +
          (φ₂ x) ^ 2 := by
      ext x; rw [paramDirectionalDeriv_eq_sum]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        congrFun (hpd θ 0) x, F, u]
      ring
    have hi1 : Integrable (fun x ↦ (w 0 + θ 0) ^ 2 * (φ₁ x) ^ 2) μ :=
      hφ₁_lp.integrable_sq.const_mul _
    have hi12 : Integrable (fun x ↦ 2 * (w 0 + θ 0) * (φ₁ x * φ₂ x)) μ :=
      (hφ₁_lp.integrable_mul hφ₂_lp).const_mul _
    have hi2 : Integrable (fun x ↦ (φ₂ x) ^ 2) μ := hφ₂_lp.integrable_sq
    have hi_sub : Integrable
        (fun x ↦ (w 0 + θ 0) ^ 2 * (φ₁ x) ^ 2 - 2 * (w 0 + θ 0) * (φ₁ x * φ₂ x)) μ :=
      hi1.sub hi12
    rw [hexp, integral_add hi_sub hi2, integral_sub hi1 hi12,
      integral_const_mul, integral_const_mul]
    change (w 0 + θ 0) ^ 2 * (∫ x in Ω, (φ₁ x) ^ 2) -
      2 * (w 0 + θ 0) * (∫ x in Ω, φ₁ x * φ₂ x) + ∫ x in Ω, (φ₂ x) ^ 2 = (w 0 + θ 0) ^ 2 + 1
    rw [hφ₁_sq, hφ₁₂, hφ₂_sq]; ring
  have hreg_all : ∀ θ : EuclideanSpace ℝ (Fin 1),
      (∀ i : Fin 1, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) ∧
        MemLp (F (u θ)) 2 μ := fun θ ↦
    ⟨fun i ↦ by rw [hpd θ i]; exact hφ₁_lp, ((hφ₁_lp.const_mul (θ 0)).neg).add hφ₂_lp⟩
  have hnorm_opt : ∀ θ : EuclideanSpace ℝ (Fin 1),
      (gramMatrix u μ θ).toEuclideanLin (-θ) = loadVector u F μ θ := fun θ ↦ by
    refine (isMinOn_tangentLoss_univ_iff (hreg_all θ).1 (hreg_all θ).2 (-θ)).mp fun y _ ↦ ?_
    change tangentLoss u F μ θ (-θ) ≤ tangentLoss u F μ θ y
    rw [htan_eq θ (-θ), htan_eq θ y, PiLp.neg_apply, neg_add_cancel]
    nlinarith [sq_nonneg (y 0 + θ 0)]
  have hfin_leb : IsFiniteMeasure ν_leb :=
    isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have hopt_tan_one : (fun θ ↦ tangentLoss u F μ θ (-θ)) = fun _ ↦ (1 : ℝ) := by
    ext θ; rw [htan_eq θ (-θ), PiLp.neg_apply, neg_add_cancel]; ring
  have hopt_int : Integrable (fun θ ↦ tangentLoss u F μ θ (-θ)) ν_leb := by
    rw [hopt_tan_one]; exact integrable_const 1
  have hopt_norm_zero_fn :
      (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin (-θ) - loadVector u F μ θ‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
    ext θ; simp [hnorm_opt θ]
  have hleb_zero : populationNormalEqLoss u F μ ν_leb (fun θ ↦ -θ) = 0 := by
    rw [populationNormalEqLoss_def, hopt_norm_zero_fn, integral_zero]
  have hpt_zero : populationNormalEqLoss u F μ ν_pt (fun θ ↦ -θ) = 0 := by
    rw [populationNormalEqLoss_def, hopt_norm_zero_fn, integral_zero]
  have hleb_opt_pos : 0 < populationTangentLoss u F μ ν_leb (fun θ ↦ -θ) := by
    rw [populationTangentLoss_def, hopt_tan_one, integral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      isBounded_ball.measure_lt_top.ne
  refine ⟨u, F, (fun θ ↦ -θ), contDiff_neg, hleb_zero,
    fun W _ ↦ hleb_zero.symm ▸ populationNormalEqLoss_nonneg u F μ ν_leb W,
    fun W hW ↦ populationTangentLoss_le_of_populationNormalEqLoss_eq_zero
      (Eventually.of_forall hreg_all) (by rw [hopt_norm_zero_fn]; exact integrable_zero _ _ _)
      hopt_int hW hleb_zero,
    fun W hW ↦ hleb_opt_pos.trans_le (populationTangentLoss_le_of_populationNormalEqLoss_eq_zero
      (Eventually.of_forall hreg_all) (by rw [hopt_norm_zero_fn]; exact integrable_zero _ _ _)
      hopt_int hW hleb_zero),
    hpt_zero, fun W ↦ ?_⟩
  rw [populationTangentLoss_def, integral_dirac, htan_eq 0 (W 0)]
  positivity

/-- Non-vacuity and non-tautology witness for `HasTangentProjectionBound` on `openBox 0 1`. -/
theorem exists_hasTangentProjectionBound_and_not :
    let Ω := (openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1)))
    ∃ (u_pos u_neg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F_pos F_neg : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 1))),
      Θ.Nonempty ∧ HasTangentProjectionBound u_pos F_pos (volume.restrict Ω) Θ 0 ∧
      ¬ HasTangentProjectionBound u_neg F_neg (volume.restrict Ω) Θ (1 / 2) := by
  intro Ω
  let φ := normalizedBoxSineMode (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
  have hφ_int_sq : ∫ x in Ω, (φ x) ^ 2 = 1 :=
    setIntegral_sq_normalizedBoxSineMode (fun _ ↦ zero_lt_one) (fun _ ↦ Nat.one_pos)
  have hφ_memLp : MemLp φ 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq
      (contDiff_normalizedBoxSineMode _ _ _).continuous.aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero (by rw [hφ_int_sq]; exact one_ne_zero))
  let u_pos : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun θ x ↦ θ 0 * φ x
  let F_pos : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ := fun w x ↦ -w x
  refine ⟨u_pos, (fun _ _ ↦ 0), F_pos, (fun _ x ↦ φ x), Metric.ball 0 1,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_, ?_⟩
  · intro θ _
    have hpd : ∀ i : Fin 1, (fun x ↦ partialDeriv i (fun θ' ↦ u_pos θ' x) θ) = φ := fun i ↦ by
      fin_cases i; ext x
      have hclm : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ u_pos θ' x) =
          fun θ' ↦ (φ x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ' := by
        ext θ'; simp [u_pos, mul_comm]
      rw [hclm, partialDeriv_clm]; simp [EuclideanSpace.single]
    refine ⟨fun i ↦ by rw [hpd i]; exact hφ_memLp, (hφ_memLp.const_mul (θ 0)).neg, -θ, ?_⟩
    have hloss0 : tangentLoss u_pos F_pos (volume.restrict Ω) θ (-θ) = 0 := by
      rw [tangentLoss_def]
      have hzero : (fun x ↦
          (paramDirectionalDeriv u_pos θ (-θ) x - F_pos (u_pos θ) x) ^ 2) = fun _ ↦ 0 := by
        ext x; rw [paramDirectionalDeriv_eq_sum]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.neg_apply,
          congrFun (hpd 0) x, F_pos, u_pos]; ring
      rw [hzero]; exact integral_zero _ _
    rw [hloss0, Real.sqrt_zero]
  · intro hbad; obtain ⟨_, _, α, hα⟩ := hbad 0 (subset_closure (Metric.mem_ball_self zero_lt_one))
    have hloss1 : tangentLoss (fun _ _ ↦ 0) (fun _ x ↦ φ x) (volume.restrict Ω) 0 α = 1 := by
      rw [tangentLoss_def]
      have heq : (fun x ↦
          (paramDirectionalDeriv (fun _ _ ↦ 0) 0 α x - φ x) ^ 2) = fun x ↦ (φ x) ^ 2 := by
        ext x; rw [paramDirectionalDeriv_eq_sum]; simp
      rw [heq]; exact hφ_int_sq
    rw [hloss1, Real.sqrt_one] at hα; linarith

/-- Non-vacuity and non-tautology witness for `MemBoundedC1Class` on `openBox 0 1`. -/
theorem exists_memBoundedC1Class_and_not :
    let Ω := (openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 1)))
    ∃ f_pos f_neg : EuclideanSpace ℝ (Fin 1) → ℝ,
      MemBoundedC1Class Ω 1 f_pos ∧ ¬ MemBoundedC1Class Ω 1 f_neg := by
  intro Ω; let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hcl_sub : closure Ω ⊆ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
    refine closure_minimal (fun x hx ↦ ?_) ?_
    · dsimp only [Ω] at hx; rw [coe_openBox] at hx; exact ⟨(hx 0).1.le, (hx 0).2.le⟩
    · exact (isClosed_le continuous_const proj0.continuous).inter
        (isClosed_le proj0.continuous continuous_const)
  refine ⟨fun x ↦ proj0 x, fun x ↦ ((2 : ℝ) • proj0) x, ?_, ?_⟩
  · refine ⟨proj0.contDiff.contDiffOn, proj0.continuous.continuousOn, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · obtain ⟨hx0, hx1⟩ := hcl_sub hx
      change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, hx1⟩
    · rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        spatialGrad_apply, partialDeriv_clm proj0]
      simp [proj0, EuclideanSpace.single]
  · intro hbad
    have hderiv := hbad.abs_partialDeriv_le midpoint_mem_unitBox1D 0
    rw [partialDeriv_clm ((2 : ℝ) • proj0)] at hderiv
    simp [proj0, EuclideanSpace.single] at hderiv

/-- Non-vacuity and non-tautology witness for `MemSpectralDecayClass` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem exists_memSpectralDecayClass_and_not :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : HilbertBasis ℕ ℝ H) (f_pos f_neg : H),
      f_pos ≠ 0 ∧ MemSpectralDecayClass φ 1 2 f_pos ∧ ¬ MemSpectralDecayClass φ 1 2 f_neg := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2; let φ : HilbertBasis ℕ ℝ H := default
  refine ⟨H, inferInstance, inferInstance, inferInstance, φ, φ 0, (2 : ℝ) • φ 0,
    φ.orthonormal.ne_zero 0, ?_, ?_⟩
  · intro j; by_cases hj : j = 0
    · subst hj; rw [real_inner_self_eq_norm_sq, φ.orthonormal.1 0]; norm_num
    · rw [φ.orthonormal.2 (Ne.symm hj)]
      simpa using mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) (-2 : ℝ))
  · intro hbad; have h0 := hbad 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, φ.orthonormal.1 0] at h0; norm_num at h0
end Witnesses

end Papers.arxiv_2302_00045

end
