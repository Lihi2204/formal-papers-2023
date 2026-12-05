module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import Papers.arxiv_2310_07817.WeakCondMean

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Centered Weak Conditional Expectation and Constant-One Equivalence

This module formalizes Section 2.3 and Theorem 2 of Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*
(`draft3.tex`, lines 356–462): the centered regression operator
`centeredRegOp` ($R_{XU}^{(c)} = \Sigma_{XX}^\dagger \Sigma_{XU}$), the centered weak
conditional expectation `weakCondExpAt` / `weakCondExp`, recovery of $E[U \mid X]$ when
$L^2(P_X)$ is generated modulo constants by `M`, and pointwise/almost-sure equivalence between
uncentered and centered weak conditional expectations whenever $\mathbbm{1}_X \in M$.

## Main declarations

* `centeredRegOp`, `centeredRegOp_def`, `centeredRegOp_apply`, `centeredRegOp_mem_closure`,
  `centeredCovOp_apply_centeredRegOp`, `eq_centeredRegOp_of_mem_closure_of_apply_eq`,
  `isExtendedCarleman_centeredRegOp`.
* `weakCondExpAt`, `weakCondExpAt_def`, `weakCondExp`, `weakCondExp_def`, `weakCondExp_apply`,
  `weakCondExpAt_eq_add_inducingFun_sub`, `weakCondExpAt_eq_add_adjoint_sub_featureMean`,
  `inner_weakCondExpAt`, `centeredRegOp_ae_eq_condExp_inner`,
  `exists_mem_range_centeredRegOp_add_const_ae_eq_condExp_inner`,
  `weakCondExp_ae_eq_condExp`, `exists_mem_rkhs_ae_eq_one`.
* `uncenteredWeakCondExpAt_eq_weakCondExpAt_of_const_one_mem`,
  `uncenteredWeakCondExp_eq_weakCondExp_of_const_one_mem`.

## Source correspondence

In `draft3.tex` (Section 2, lines 356–462):
* `\label{assumption:ran ran centered}`,
  `\label{definition:regression operator centered}`: `centeredRegOp`,
  `isExtendedCarleman_centeredRegOp`, `weakCondExpAt`, `weakCondExp`.
* `\label{proposition:regression and conditional mean}`, `\label{corollary:one in M}`:
  `centeredRegOp_ae_eq_condExp_inner`,
  `exists_mem_range_centeredRegOp_add_const_ae_eq_condExp_inner`,
  `weakCondExp_ae_eq_condExp`, `exists_mem_rkhs_ae_eq_one`.
* `\label{theorem:relation centered uncentered}`:
  `uncenteredWeakCondExpAt_eq_weakCondExpAt_of_const_one_mem`,
  `uncenteredWeakCondExp_eq_weakCondExp_of_const_one_mem`.

## Formalization Notes

* Assumption 3 (`\label{assumption:finite moments}`, line 279) omits $E[\|U\|] < \infty$;
  `Integrable U P` is stated explicitly for Bochner expectations and cross-covariances (see
  `README.md#formalization-notes`, Item 1).
* Minor source notation typos corrected quietly: Proposition 2 (lines 376, 378) writes $Y$ for
  $U$ and $\mathrm{ran}(R_{XU})$ for $\mathrm{ran}(R_{XU}^{(c)})$.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory RKHS

namespace Papers.arxiv_2310_07817

/-! ### 3. Centered Regression Operator and Weak Conditional Expectation -/

section CenteredRegression

variable {Ω Ω_X H_U : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- The **centered regression operator** `R_XU^(c) = Σ_XX† Σ_XU : H_U →ₗ[ℝ] M`, defined via the
Moore–Penrose range inverse of `RKHS.centeredCovOp M X P`. -/
def centeredRegOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) : H_U →ₗ[ℝ] M where
  toFun h := ContinuousLinearMap.selfAdjointRangeInv (RKHS.centeredCovOp M X P) hself
    ⟨RKHS.centeredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩
  map_add' h₁ h₂ := by
    have hsub : (⟨RKHS.centeredCrossCovOp M X U P (h₁ + h₂), hran ⟨h₁ + h₂, rfl⟩⟩ :
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) =
        ⟨RKHS.centeredCrossCovOp M X U P h₁, hran ⟨h₁, rfl⟩⟩ +
        ⟨RKHS.centeredCrossCovOp M X U P h₂, hran ⟨h₂, rfl⟩⟩ := Subtype.ext (map_add _ h₁ h₂)
    rw [hsub, ContinuousLinearMap.selfAdjointRangeInv_add]
  map_smul' c h := by
    have hsub : (⟨RKHS.centeredCrossCovOp M X U P (c • h), hran ⟨c • h, rfl⟩⟩ :
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) =
        c • ⟨RKHS.centeredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ := Subtype.ext (map_smul _ c h)
    rw [hsub, ContinuousLinearMap.selfAdjointRangeInv_smul, RingHom.id_apply]

theorem centeredRegOp_def (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) (h : H_U) :
    centeredRegOp M X U P hself hran h =
      ContinuousLinearMap.selfAdjointRangeInv (RKHS.centeredCovOp M X P) hself
        ⟨RKHS.centeredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem centeredRegOp_apply (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) (h : H_U) :
    centeredRegOp M X U P hself hran h =
      ContinuousLinearMap.selfAdjointRangeInv (RKHS.centeredCovOp M X P) hself
        ⟨RKHS.centeredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ := by rfl

/-- Every value of `centeredRegOp` belongs to the closure of `LinearMap.range (centeredCovOp)`. -/
theorem centeredRegOp_mem_closure (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) (h : H_U) :
    centeredRegOp M X U P hself hran h ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure := by
  rw [centeredRegOp_def]; exact ContinuousLinearMap.selfAdjointRangeInv_mem_closure _ hself _

/-- Centered normal equation: `Σ_XX (R_XU^(c) h) = Σ_XU h`. -/
@[grind =]
theorem centeredCovOp_apply_centeredRegOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)) (h : H_U) :
    RKHS.centeredCovOp M X P (centeredRegOp M X U P hself hran h) =
      RKHS.centeredCrossCovOp M X U P h := by
  rw [centeredRegOp_def, ContinuousLinearMap.apply_selfAdjointRangeInv]

/-- Uniqueness of the centered regression operator in the closed range of `Σ_XX`. -/
theorem eq_centeredRegOp_of_mem_closure_of_apply_eq (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    {h : H_U} {g : M}
    (hg_cl : g ∈ (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (hg : RKHS.centeredCovOp M X P g = RKHS.centeredCrossCovOp M X U P h) :
    g = centeredRegOp M X U P hself hran h := by
  rw [centeredRegOp_def]
  exact ContinuousLinearMap.eq_selfAdjointRangeInv_of_mem_closure_of_apply_eq
    (RKHS.centeredCovOp M X P) hself ⟨RKHS.centeredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ hg_cl hg

/-- If `centeredRegOp` agrees with a bounded linear operator `R : H_U →L[ℝ] M`, then it is an
extended Carleman operator. -/
theorem isExtendedCarleman_centeredRegOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : LinearMap.range (RKHS.centeredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hR : ∃ R : H_U →L[ℝ] M, ∀ h : H_U, R h = centeredRegOp M X U P hself hran h) :
    RKHS.IsExtendedCarleman (centeredRegOp M X U P hself hran) := by
  obtain ⟨R, hReq⟩ := hR
  rw [show centeredRegOp M X U P hself hran = R.toLinearMap from
    LinearMap.ext fun h ↦ (hReq h).symm]
  exact RKHS.isExtendedCarleman_of_continuousLinearMap R

end CenteredRegression

section CenteredWeakCondExpDefs

variable {Ω Ω_X H_U M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U] [CompleteSpace H_U]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- Pointwise **centered weak conditional expectation** at `x : Ω_X`:
`E(U) + R_c† (k_X(x)) - E[R_c† (k_X(X))]`. -/
def weakCondExpAt (R_c : H_U →L[ℝ] M) (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (x : Ω_X) : H_U :=
  (∫ ω, U ω ∂P) + R_c.adjoint (RKHS.kerFun M x 1) -
    ∫ ω, R_c.adjoint (RKHS.kerFun M (X ω) 1) ∂P

theorem weakCondExpAt_def (R_c : H_U →L[ℝ] M) (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (x : Ω_X) :
    weakCondExpAt R_c X U P x =
      (∫ ω, U ω ∂P) + R_c.adjoint (RKHS.kerFun M x 1) -
        ∫ ω, R_c.adjoint (RKHS.kerFun M (X ω) 1) ∂P := by rfl

/-- The **centered weak conditional expectation** random element
`ω ↦ weakCondExpAt R_c X U P (X ω)`. -/
def weakCondExp (R_c : H_U →L[ℝ] M) (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω) (ω : Ω) : H_U :=
  weakCondExpAt R_c X U P (X ω)

theorem weakCondExp_def (R_c : H_U →L[ℝ] M) (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω) (ω : Ω) :
    weakCondExp R_c X U P ω = weakCondExpAt R_c X U P (X ω) := by rfl

@[simp, grind =]
theorem weakCondExp_apply (R_c : H_U →L[ℝ] M) (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (ω : Ω) : weakCondExp R_c X U P ω = weakCondExpAt R_c X U P (X ω) := by rfl

/-- Carleman inducing-function form of `weakCondExpAt`: `E(U) + λ_{R_c}(x) - E[λ_{R_c}(X)]`. -/
theorem weakCondExpAt_eq_add_inducingFun_sub (R_c : H_U →L[ℝ] M) (X : Ω → Ω_X) (U : Ω → H_U)
    (P : Measure Ω) (x : Ω_X) :
    weakCondExpAt R_c X U P x =
      (∫ ω, U ω ∂P) + (RKHS.isExtendedCarleman_of_continuousLinearMap R_c).inducingFun x -
        ∫ ω, (RKHS.isExtendedCarleman_of_continuousLinearMap R_c).inducingFun (X ω) ∂P := by
  simp only [weakCondExpAt_def, RKHS.inducingFun_clm_eq_adjoint_kerFun]

/-- Feature-mean centering identity for `weakCondExpAt`. -/
theorem weakCondExpAt_eq_add_adjoint_sub_featureMean (R_c : H_U →L[ℝ] M) {X : Ω → Ω_X}
    (U : Ω → H_U) {P : Measure Ω}
    (hker : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P) (x : Ω_X) :
    weakCondExpAt R_c X U P x =
      (∫ ω, U ω ∂P) + R_c.adjoint (RKHS.kerFun M x 1 - RKHS.featureMean M X P) := by
  rw [weakCondExpAt_def, map_sub, R_c.adjoint.integral_comp_comm hker, ← RKHS.featureMean_def]; abel

/-- Scalar projection formula for `weakCondExpAt`:
`⟪α, weakCondExpAt R_c X U P x⟫_ℝ = ⟪α, ∫ ω, U ω ∂P⟫_ℝ + R_c α x - ∫ ω, R_c α (X ω) ∂P`. -/
theorem inner_weakCondExpAt (R_c : H_U →L[ℝ] M) {X : Ω → Ω_X} (U : Ω → H_U) {P : Measure Ω}
    (hker : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P) (x : Ω_X) (α : H_U) :
    ⟪α, weakCondExpAt R_c X U P x⟫_ℝ =
      ⟪α, ∫ ω, U ω ∂P⟫_ℝ + R_c α x - ∫ ω, R_c α (X ω) ∂P := by
  rw [weakCondExpAt_eq_add_adjoint_sub_featureMean R_c U hker x, inner_add_right,
    adjoint_inner_right, inner_sub_right, RKHS.inner_kerFun_one_real, RKHS.inner_featureMean M hker]
  ring

end CenteredWeakCondExpDefs

section CenteredTheorems

variable {Ω Ω_X H_U : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_X]
  [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U] [CompleteSpace H_U]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- **Centered regression operator recovers conditional expectation** (scalar projections):
under the diagonal and cross-moment integrability conditions and `Integrable U P`, if `R_c`
solves `Σ_XX (R_c α) = Σ_XU α` and `P[⟪α, U⟫ | comap X]` belongs to
`(rkhsL2SubspaceModConst M X P).topologicalClosure`, then
`(fun ω ↦ ⟪α, ∫ ω', U ω' ∂P⟫_ℝ + R_c α (X ω) - ∫ ω', R_c α (X ω') ∂P) =ᵐ[P] P[⟪α, U⟫ | comap X]`. -/
theorem centeredRegOp_ae_eq_condExp_inner {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_c : H_U →ₗ[ℝ] M} (α : H_U)
    (hsol : RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α)
    (hL2 : MemLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hmem : hL2.toLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
      (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    (fun ω ↦ ⟪α, ∫ ω', U ω' ∂P⟫_ℝ + R_c α (X ω) - ∫ ω', R_c α (X ω') ∂P) =ᵐ[P]
      P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] := by
  have hmX : MeasurableSpace.comap X ‹MeasurableSpace Ω_X› ≤ ‹MeasurableSpace Ω› := hX.comap_le
  have hmeas_X := aestronglyMeasurable_kerFun_comp M P hX hmeas_ker
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas_X hdiag
  have hccov_int := RKHS.integrable_rankOne_kerFun_centered_self M hmeas_X hdiag
  have hccross_int := RKHS.integrable_rankOne_kerFun_centered_cross M hmeas_X hdiag hcross hU
  set c₀ : ℝ := ⟪α, ∫ ω', U ω' ∂P⟫_ℝ - ∫ ω', R_c α (X ω') ∂P
  have hR_memLp := memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag (R_c α)
  have hR_int : Integrable (fun ω ↦ R_c α (X ω)) P := hR_memLp.integrable one_le_two
  have hh_memLp : MemLp (fun ω ↦ R_c α (X ω) + c₀) 2 P := hR_memLp.add (memLp_const c₀)
  set hLp : Lp ℝ 2 P := hh_memLp.toLp (fun ω ↦ R_c α (X ω) + c₀)
  set eLp : Lp ℝ 2 P := hL2.toLp
    (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›])
  set K : Submodule ℝ (Lp ℝ 2 P) := (rkhsL2SubspaceModConst M X P).topologicalClosure
  have hdiff_K : hLp - eLp ∈ K :=
    K.sub_mem (Submodule.le_topologicalClosure _
      ((mem_rkhsL2SubspaceModConst_iff M X P hLp).mpr ⟨R_c α, c₀, hh_memLp.coeFn_toLp⟩)) hmem
  have hαU_int : Integrable (fun ω ↦ ⟪α, U ω⟫_ℝ) P := (innerSL ℝ α).integrable_comp hU
  have hmean_U : ⟪α, ∫ ω', U ω' ∂P⟫_ℝ = ∫ ω', ⟪α, U ω'⟫_ℝ ∂P :=
    ((innerSL ℝ α).integral_comp_comm hU).symm
  have hmean_eq : ∫ ω, (R_c α (X ω) + c₀) ∂P =
      ∫ ω, P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P := by
    rw [integral_add hR_int (integrable_const c₀), integral_const, probReal_univ, one_smul,
      integral_condExp hmX]
    simp only [c₀, hmean_U]; ring
  have hdiff_orth : hLp - eLp ∈ Kᗮ := by
    rw [show Kᗮ = (rkhsL2SubspaceModConst M X P)ᗮ from
      (rkhsL2SubspaceModConst M X P).orthogonal_closure, Submodule.mem_orthogonal]
    intro φ hφ
    obtain ⟨f, d, hfφ⟩ := (mem_rkhsL2SubspaceModConst_iff M X P φ).mp hφ
    have hf_memLp := memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag f
    have hf_int : Integrable (fun ω ↦ f (X ω)) P := hf_memLp.integrable one_le_two
    have hf_int_U := integrable_comp_mul_inner M hX hmeas_ker hU.aestronglyMeasurable hcross f α
    have hfR_int : Integrable (fun ω ↦ f (X ω) * R_c α (X ω)) P := hf_memLp.integrable_mul hR_memLp
    have hinner_h : ⟪φ, hLp⟫_ℝ =
        ⟪f, RKHS.centeredCovOp M X P (R_c α)⟫_ℝ +
          ((∫ ω', f (X ω') ∂P) + d) * ∫ ω, (R_c α (X ω) + c₀) ∂P := by
      rw [L2.inner_def, RKHS.inner_centeredCovOp M hker_int hccov_int f (R_c α),
        integral_sub_mean_mul_sub_mean hf_int hR_int hfR_int]
      have hcongr : ∫ ω, ⟪φ ω, hLp ω⟫_ℝ ∂P = ∫ ω, (f (X ω) + d) * (R_c α (X ω) + c₀) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hfφ, show (hLp : Ω → ℝ) =ᵐ[P] fun ω ↦ R_c α (X ω) + c₀ from
          hh_memLp.coeFn_toLp] with ω hφω hhω
        simp only [RCLike.inner_apply, conj_trivial, hφω, hhω, mul_comm]
      have hfc0_int : Integrable (fun ω ↦ f (X ω) * c₀) P := hf_int.mul_const c₀
      have hdc_int : Integrable (fun ω ↦ d * (R_c α (X ω) + c₀)) P :=
        (hR_int.add (integrable_const c₀)).const_mul d
      have hfc_sum_int : Integrable (fun ω ↦ f (X ω) * R_c α (X ω) + f (X ω) * c₀) P :=
        hfR_int.add hfc0_int
      have hsp : (fun ω ↦ (f (X ω) + d) * (R_c α (X ω) + c₀)) =
          fun ω ↦ (f (X ω) * R_c α (X ω) + f (X ω) * c₀) + d * (R_c α (X ω) + c₀) :=
        funext fun ω ↦ by ring
      rw [hcongr, hsp, integral_add hfc_sum_int hdc_int,
        integral_add hfR_int hfc0_int, integral_mul_const, integral_const_mul,
        integral_add hR_int (integrable_const c₀), integral_const, probReal_univ, one_smul]
      ring
    have hinner_e : ⟪φ, eLp⟫_ℝ =
        ⟪f, RKHS.centeredCrossCovOp M X U P α⟫_ℝ +
          ((∫ ω', f (X ω') ∂P) + d) *
            ∫ ω, P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P := by
      rw [L2.inner_def, RKHS.inner_centeredCrossCovOp M hker_int hU hccross_int f α]
      have hUα_int : Integrable (fun ω ↦ ⟪U ω, α⟫_ℝ) P :=
        hαU_int.congr (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
      have hfUα_int : Integrable (fun ω ↦ f (X ω) * ⟪U ω, α⟫_ℝ) P :=
        hf_int_U.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [real_inner_comm])
      rw [integral_sub_mean_mul_sub_mean hf_int hUα_int hfUα_int]
      have hcongr : ∫ ω, ⟪φ ω, eLp ω⟫_ℝ ∂P =
          ∫ ω, (f (X ω) + d) *
            P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hfφ, show (eLp : Ω → ℝ) =ᵐ[P] _ from hL2.coeFn_toLp] with ω hφω heω
        simp only [RCLike.inner_apply, conj_trivial, hφω, heω, mul_comm]
      have hUswap : ∫ ω, ⟪α, U ω⟫_ℝ ∂P = ∫ ω, ⟪U ω, α⟫_ℝ ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
      have hfe_int : Integrable
          (fun ω ↦ f (X ω) *
            P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω) P :=
        hf_memLp.integrable_mul hL2
      have hde_int : Integrable
          (fun ω ↦ d *
            P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω) P :=
        integrable_condExp.const_mul d
      have hsp : (fun ω ↦ (f (X ω) + d) *
            P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω) =
          fun ω ↦ f (X ω) *
            P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω +
            d * P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω :=
        funext fun ω ↦ by ring
      rw [hcongr, hsp, integral_add hfe_int hde_int,
        integral_mul_condExp_inner M hX hmeas_ker hcross hU f α,
        integral_const_mul, integral_condExp hmX, hUswap]
      ring
    rw [inner_sub_right, hinner_h, hinner_e, hsol, hmean_eq, sub_self]
  have heq : hLp = eLp :=
    sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (K.inf_orthogonal_eq_bot ▸ ⟨hdiff_K, hdiff_orth⟩))
  filter_upwards [show (hLp : Ω → ℝ) =ᵐ[P] fun ω ↦ R_c α (X ω) + c₀ from hh_memLp.coeFn_toLp,
    show (eLp : Ω → ℝ) =ᵐ[P] _ from hL2.coeFn_toLp] with ω hhω heω
  have hring : ⟪α, ∫ ω', U ω' ∂P⟫_ℝ + R_c α (X ω) - ∫ ω', R_c α (X ω') ∂P = R_c α (X ω) + c₀ := by
    simp only [c₀]; ring
  rw [hring, ← hhω, heq, heω]

/-- Under the hypotheses of `centeredRegOp_ae_eq_condExp_inner`, `P[⟪α, U⟫ | comap X]` agrees
almost everywhere with `g ∘ X + c` for some `g ∈ LinearMap.range R_c` and `c : ℝ`. -/
theorem exists_mem_range_centeredRegOp_add_const_ae_eq_condExp_inner {X : Ω → Ω_X} {U : Ω → H_U}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_c : H_U →ₗ[ℝ] M} (α : H_U)
    (hsol : RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α)
    (hL2 : MemLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hmem : hL2.toLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
      (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    ∃ g ∈ LinearMap.range R_c, ∃ c : ℝ,
      (fun ω ↦ g (X ω) + c) =ᵐ[P]
        P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] := by
  refine ⟨R_c α, ⟨α, rfl⟩, ⟪α, ∫ ω', U ω' ∂P⟫_ℝ - ∫ ω', R_c α (X ω') ∂P, ?_⟩
  filter_upwards [centeredRegOp_ae_eq_condExp_inner M hX hmeas_ker hdiag hcross hU α hsol hL2 hmem]
    with ω hω
  linarith

/-- **Centered weak conditional expectation equals the true conditional expectation**:
on a separable Hilbert space `H_U`, if a bounded centered regression operator `R_c : H_U →L[ℝ] M`
solves `Σ_XX (R_c α) = Σ_XU α` for all `α` and every `P[⟪α, U⟫ | comap X]` lies in
`(rkhsL2SubspaceModConst M X P).topologicalClosure`, then
`weakCondExp R_c X U P =ᵐ[P] P[U | comap X]`. -/
theorem weakCondExp_ae_eq_condExp [SeparableSpace H_U]
    {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_c : H_U →L[ℝ] M}
    (hsol : ∀ α : H_U,
      RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α)
    (hclose : ∀ α : H_U,
      ∃ hL2 : MemLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P,
        hL2.toLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
          (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    weakCondExp R_c X U P =ᵐ[P] P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] := by
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M
    (aestronglyMeasurable_kerFun_comp M P hX hmeas_ker) hdiag
  refine ae_eq_of_forall_inner_ae_eq fun α ↦ ?_
  obtain ⟨hL2, hmem⟩ := hclose α
  have h1 := centeredRegOp_ae_eq_condExp_inner M hX hmeas_ker hdiag hcross hU
    (R_c := R_c.toLinearMap) α (hsol α) hL2 hmem
  have h2 := (innerSL ℝ α).comp_condExp_comm hU
    (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›)
  filter_upwards [h1, h2] with ω h1ω h2ω
  have h2ω' : ⟪α, P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω⟫_ℝ =
      P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω := h2ω
  rw [weakCondExp_apply, inner_weakCondExpAt R_c U hker_int (X ω) α, h2ω']
  exact h1ω

/-- **Necessity of the constant function in `M` for uncentered recovery**:
if both `R_XU` and `R_c` are bounded regression operators, every `P[⟪α, U⟫ | comap X]` belongs to
`(rkhsL2Subspace M X P).topologicalClosure`, and `E(U) - E[R_c†(k_X(X))] ≠ 0`, then the
constant-one function agrees almost surely with an element of `M`. -/
theorem exists_mem_rkhs_ae_eq_one
    {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_XU R_c : H_U →L[ℝ] M}
    (hsol_u : ∀ α : H_U,
      RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α)
    (hsol_c : ∀ α : H_U,
      RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α)
    (hclose : ∀ α : H_U,
      ∃ hL2 : MemLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P,
        hL2.toLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
          (rkhsL2Subspace M X P).topologicalClosure)
    (hne : (∫ ω, U ω ∂P) - ∫ ω, R_c.adjoint (RKHS.kerFun M (X ω) 1) ∂P ≠ 0) :
    ∃ h : M, (fun ω ↦ h (X ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M
    (aestronglyMeasurable_kerFun_comp M P hX hmeas_ker) hdiag
  set v : H_U := (∫ ω, U ω ∂P) - ∫ ω, R_c.adjoint (RKHS.kerFun M (X ω) 1) ∂P
  have hv_norm_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  obtain ⟨hL2, hmem⟩ := hclose v
  have hu := uncenteredRegOp_ae_eq_condExp_inner M hX hmeas_ker hdiag hcross hU
    (R_XU := R_XU.toLinearMap) v (hsol_u v) hL2 hmem
  have hc := centeredRegOp_ae_eq_condExp_inner M hX hmeas_ker hdiag hcross hU
    (R_c := R_c.toLinearMap) v (hsol_c v) hL2
    (Submodule.topologicalClosure_mono (rkhsL2Subspace_le_rkhsL2SubspaceModConst M X P) hmem)
  have hconst_eq : ⟪v, ∫ ω', U ω' ∂P⟫_ℝ - ∫ ω', R_c v (X ω') ∂P = ‖v‖ ^ 2 := by
    rw [show ∫ ω', R_c v (X ω') ∂P = ⟪v, ∫ ω', R_c.adjoint (RKHS.kerFun M (X ω') 1) ∂P⟫_ℝ by
        rw [R_c.adjoint.integral_comp_comm hker_int, ← RKHS.featureMean_def, adjoint_inner_right,
          RKHS.inner_featureMean M hker_int],
      ← inner_sub_right, real_inner_self_eq_norm_sq]
  refine ⟨(‖v‖ ^ 2)⁻¹ • (R_XU v - R_c v), ?_⟩
  filter_upwards [hu, hc] with ω huω hcω
  have hdiff : R_XU v (X ω) = ⟪v, ∫ ω', U ω' ∂P⟫_ℝ + R_c v (X ω) - ∫ ω', R_c v (X ω') ∂P :=
    huω.trans hcω.symm
  have hsub : R_XU v (X ω) - R_c v (X ω) = ‖v‖ ^ 2 := by linarith [hconst_eq]
  simp only [RKHS.coe_smul, RKHS.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hsub,
    inv_mul_cancel₀ hv_norm_ne]

end CenteredTheorems

/-! ### 4. Equivalence When the Constant-One Function Belongs to `M` -/

section ConstOneEquivalence

variable {Ω Ω_X H_U : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U] [CompleteSpace H_U]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- **Equivalence of uncentered and centered weak conditional expectations (pointwise)**:
when `M_XX` is injective, both `R_XU` and `R_c` are bounded regression operators, and the
constant-one function `x ↦ 1` belongs to `M`, `uncenteredWeakCondExpAt` and `weakCondExpAt`
agree at *every* point `x : Ω_X`. -/
theorem uncenteredWeakCondExpAt_eq_weakCondExpAt_of_const_one_mem
    {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_XU R_c : H_U →L[ℝ] M}
    (hsol_u : ∀ α : H_U,
      RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α)
    (hsol_c : ∀ α : H_U,
      RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α)
    (hker_bot : LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) = ⊥)
    (hone : ∃ oneM : M, ∀ x : Ω_X, oneM x = 1) (x : Ω_X) :
    uncenteredWeakCondExpAt R_XU x = weakCondExpAt R_c X U P x := by
  obtain ⟨oneM, honeM⟩ := hone
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas hdiag
  have hcov_int := RKHS.integrable_rankOne_kerFun_self M hmeas hdiag
  have hcross_int := RKHS.integrable_rankOne_kerFun_cross M hmeas hU.aestronglyMeasurable hcross
  have hccross_int := RKHS.integrable_rankOne_kerFun_centered_cross M hmeas hdiag hcross hU
  refine ext_inner_left ℝ fun α ↦ ?_
  rw [inner_uncenteredWeakCondExpAt, inner_weakCondExpAt R_c U hker_int x α]
  set c : ℝ := ⟪α, ∫ ω, U ω ∂P⟫_ℝ - ∫ ω, R_c α (X ω) ∂P
  set g : M := R_c α + c • oneM
  have hM_eq : RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCovOp M X P g := by
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [hsol_u α, RKHS.inner_uncenteredCrossCovOp M hcross_int f α,
      RKHS.inner_uncenteredCovOp M hcov_int f g]
    have hf_int : Integrable (fun ω ↦ f (X ω)) P :=
      ((innerSL ℝ f).integrable_comp hker_int).congr
        (Filter.Eventually.of_forall fun ω ↦ RKHS.inner_kerFun_one_real M f (X ω))
    have hUα_int : Integrable (fun ω ↦ ⟪U ω, α⟫_ℝ) P :=
      ((innerSL ℝ α).integrable_comp hU).congr
        (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
    have hfUα_int : Integrable (fun ω ↦ f (X ω) * ⟪U ω, α⟫_ℝ) P := by
      refine (hcross.const_mul (‖f‖ * ‖α‖)).mono'
        (hf_int.aestronglyMeasurable.mul hUα_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, ← RKHS.inner_kerFun_one_real M f (X ω)]
      have h1 : ‖⟪f, RKHS.kerFun M (X ω) 1⟫_ℝ‖ ≤
          ‖f‖ * Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) := by
        rw [← RKHS.norm_kerFun_one M (X ω)]; exact norm_inner_le_norm (𝕜 := ℝ) _ _
      calc ‖⟪f, RKHS.kerFun M (X ω) 1⟫_ℝ‖ * ‖⟪U ω, α⟫_ℝ‖
          ≤ (‖f‖ * Real.sqrt (RKHS.kernel M (X ω) (X ω) 1)) * (‖U ω‖ * ‖α‖) :=
            mul_le_mul h1 (norm_inner_le_norm (𝕜 := ℝ) _ _) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        _ = ‖f‖ * ‖α‖ * (Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) := by ring
    have hμU_eq : ∫ ω', ⟪U ω', α⟫_ℝ ∂P = ⟪α, ∫ ω', U ω' ∂P⟫_ℝ := by
      have h : ∫ ω', ⟪α, U ω'⟫_ℝ ∂P = ⟪α, ∫ ω', U ω' ∂P⟫_ℝ := (innerSL ℝ α).integral_comp_comm hU
      rw [← h]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
    have hce := congrArg (fun v : M ↦ ⟪f, v⟫_ℝ) (hsol_c α)
    rw [RKHS.centeredCovOp_eq_uncenteredCovOp_sub_rankOne M hker_int hcov_int, sub_apply,
      inner_sub_right, RKHS.inner_uncenteredCovOp M hcov_int f (R_c α),
      InnerProductSpace.rankOne_apply, real_inner_smul_right, RKHS.inner_featureMean M hker_int f,
      real_inner_comm (R_c α) (RKHS.featureMean M X P), RKHS.inner_featureMean M hker_int (R_c α),
      RKHS.inner_centeredCrossCovOp M hker_int hU hccross_int f α,
      integral_sub_mean_mul_sub_mean hf_int hUα_int hfUα_int, hμU_eq] at hce
    have hone_cov : ⟪f, RKHS.uncenteredCovOp M X P oneM⟫_ℝ = ∫ ω, f (X ω) ∂P := by
      rw [RKHS.inner_uncenteredCovOp M hcov_int f oneM]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [honeM (X ω), mul_one])
    rw [← RKHS.inner_uncenteredCovOp M hcov_int f g, map_add, map_smul, inner_add_right,
      real_inner_smul_right, RKHS.inner_uncenteredCovOp M hcov_int f (R_c α), hone_cov]
    have hfc : c * ∫ ω, f (X ω) ∂P =
        (∫ ω, f (X ω) ∂P) * ⟪α, ∫ ω, U ω ∂P⟫_ℝ - (∫ ω, R_c α (X ω) ∂P) * ∫ ω, f (X ω) ∂P := by
      simp only [c]; ring
    linarith [hce, hfc]
  have hdiff_ker : R_XU α - g ∈ LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hM_eq, sub_self]
  rw [hker_bot, Submodule.mem_bot] at hdiff_ker
  rw [sub_eq_zero.mp hdiff_ker]
  simp only [g, c, RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    honeM x, mul_one]; ring

/-- **Equivalence of uncentered and centered weak conditional expectations**:
under the hypotheses of `uncenteredWeakCondExpAt_eq_weakCondExpAt_of_const_one_mem`, the
uncentered and centered weak conditional expectation random elements agree everywhere. -/
theorem uncenteredWeakCondExp_eq_weakCondExp_of_const_one_mem
    {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_XU R_c : H_U →L[ℝ] M}
    (hsol_u : ∀ α : H_U,
      RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α)
    (hsol_c : ∀ α : H_U,
      RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α)
    (hker_bot : LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) = ⊥)
    (hone : ∃ oneM : M, ∀ x : Ω_X, oneM x = 1) :
    uncenteredWeakCondExp R_XU X = weakCondExp R_c X U P := by
  funext ω
  rw [uncenteredWeakCondExp_apply, weakCondExp_apply]
  exact uncenteredWeakCondExpAt_eq_weakCondExpAt_of_const_one_mem M hmeas hdiag hcross hU
    hsol_u hsol_c hker_bot hone (X ω)

end ConstOneEquivalence

end Papers.arxiv_2310_07817
