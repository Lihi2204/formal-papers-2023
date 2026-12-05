module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Nonlinear Boundary
   Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
   Dynamics", arXiv:2306.01297, https://arxiv.org/abs/2306.01297, DOI:
   https://doi.org/10.1016/j.jcp.2023.112685. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01297.EnergyMethod
public import Papers.arxiv_2306_01297.IncompressibleFlows
public import Papers.arxiv_2306_01297.ShallowAndCompressibleFlows
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Source Discrepancy Counterexamples and v1-to-v2 Regression Checks

Constructs compiling counterexamples on genuine mathematical carriers (smooth bounded 2D unit
disk IBVPs and physical Euler/shallow-water/Navier–Stokes states) for the remaining discrepancies in
`arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`) documented in `README.md#formalization-notes`,
together with regression checks for three earlier v1 expressions already corrected in v2:

Active `arXiv:2306.01297v2` discrepancy counterexamples:
1. Definition 3.1 (Subsection 3.1): missing factor `2` in the time-integrated inhomogeneous
   boundary-data energy bound on `Ω = ball 0 1 ⊆ ℝ²`.
2. Subsection 6.2 (Eq. (6.15), `boundarmatrix_2D`): `(1, 1)` entry `(α + β) u_n / 2` vs. exact
   `α n₁ u + β n₂ v`.
3. Subsection 6.3 (Eq. (6.21), Eq. (6.26)): missing `1/2` factor in the rotated/contracted
   compressible Euler boundary forms, and inverted Mach threshold fraction / `0.95` approximation.

v1-to-v2 regression checks (already corrected in `arXiv:2306.01297v2`, `BC_CFD_NEW_VISC_V10.tex`):
* `iee_literal_inflow_R_counterexample` (Subsection 6.1, Example 6.2): confirms why v2's
  `R = (-1, 0)ᵀ` is required instead of v1's `R = (1, 0)ᵀ`.
* `cee_literal_dirichlet_R2_counterexample` (Subsection 6.3, Eq. (6.27)): confirms why v2's
  `φ₄ / φ₂` factor in `R₂` is required.
* `inse_literal_lower_block_sign_counterexample` (Subsection 6.4, Eq. (6.31)): confirms why v2's
  leading minus sign on `-(Tᵀ F̃)ᵀ Λ⁻¹ (Tᵀ F̃)` is required.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_01297

open Filter Matrix MeasureTheory Set TauCeti.PDE TauCeti.PDE.CompressibleEuler
open TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Interval

/-! ### 1. Definition 2.1 Strong Energy Bound Factor Counterexample on the Unit Disk -/

section Def21Counterexample

/-- Piecewise `C¹` quadratic ramp function used in the Definition 2.1 counterexample. -/
def errRamp (s : ℝ) : ℝ :=
  if s ≤ (-1 / 5 : ℝ) then (s + 1 / 5) ^ 2 else 0

private def errRampDeriv (s : ℝ) : ℝ :=
  if s ≤ (-1 / 5 : ℝ) then 2 * (s + 1 / 5) else 0

private lemma errRamp_zero_of_ge {s : ℝ} (hs : -1 / 5 ≤ s) : errRamp s = 0 := by
  rw [errRamp]; split_ifs with h
  · rw [le_antisymm h hs]; norm_num
  · rfl

private lemma errRamp_eq_sq {s : ℝ} (hs : s ≤ -1 / 5) : errRamp s = (s + 1 / 5) ^ 2 := by
  rw [errRamp]; split_ifs
  · rfl
  · contradiction

private lemma errRampDeriv_eq_mul {s : ℝ} (hs : s ≤ -1 / 5) :
    errRampDeriv s = 2 * (s + 1 / 5) := by
  rw [errRampDeriv]; split_ifs
  · rfl
  · contradiction

private lemma errRampDeriv_at : errRampDeriv (-1 / 5) = 0 := by
  rw [errRampDeriv]; split_ifs <;> norm_num

private lemma errRampDeriv_eq_zero {s : ℝ} (hs : -1 / 5 < s) : errRampDeriv s = 0 := by
  rw [errRampDeriv]; split_ifs with h
  · exact absurd h (not_le.mpr hs)
  · rfl

private lemma hasDerivAt_errRamp (s : ℝ) : HasDerivAt errRamp (errRampDeriv s) s := by
  rcases lt_trichotomy s (-1 / 5 : ℝ) with hlt | heq | hgt
  · have hev : errRamp =ᶠ[𝓝 s] fun y ↦ (y + 1 / 5) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact errRamp_eq_sq hy.le
    have h1 : HasDerivAt (fun y : ℝ ↦ y + 1 / 5) 1 s := (hasDerivAt_id s).add_const (1 / 5 : ℝ)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y + 1 / 5) ^ 2) (2 * (s + 1 / 5)) s :=
      (h1.pow 2).congr_deriv (by ring)
    rw [errRampDeriv_eq_mul hlt.le]
    exact hsq.congr_of_eventuallyEq hev
  · subst heq
    have h1 : HasDerivAt (fun y : ℝ ↦ y + 1 / 5) 1 (-1 / 5 : ℝ) :=
      (hasDerivAt_id (-1 / 5 : ℝ)).add_const (1 / 5 : ℝ)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y + 1 / 5) ^ 2) (0 : ℝ) (-1 / 5) :=
      (h1.pow 2).congr_deriv (by ring)
    have hL : HasDerivWithinAt errRamp (0 : ℝ) (Iic (-1 / 5 : ℝ)) (-1 / 5) :=
      hsq.hasDerivWithinAt.congr (fun y hy ↦ errRamp_eq_sq (mem_Iic.mp hy))
        (by rw [errRamp_zero_of_ge le_rfl]; norm_num)
    have hR : HasDerivWithinAt errRamp (0 : ℝ) (Ici (-1 / 5 : ℝ)) (-1 / 5) :=
      (hasDerivAt_const (-1 / 5 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy ↦ errRamp_zero_of_ge (mem_Ici.mp hy)) (errRamp_zero_of_ge le_rfl)
    have hU : HasDerivWithinAt errRamp (0 : ℝ) Set.univ (-1 / 5) := by
      simpa [Iic_union_Ici] using hL.union hR
    rw [errRampDeriv_at]
    exact hasDerivWithinAt_univ.mp hU
  · have hev : errRamp =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact errRamp_zero_of_ge hy.le
    rw [errRampDeriv_eq_zero hgt]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_errRampDeriv : Continuous errRampDeriv := by
  have hlin : Continuous (fun s : ℝ ↦ 2 * (s + 1 / 5)) :=
    continuous_const.mul (continuous_id.add continuous_const)
  have h1 : ContinuousOn errRampDeriv (Iic (-1 / 5 : ℝ)) :=
    hlin.continuousOn.congr fun s hs ↦ errRampDeriv_eq_mul (mem_Iic.mp hs)
  have h2 : ContinuousOn errRampDeriv (Ici (-1 / 5 : ℝ)) :=
    (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ))).continuousOn.congr fun s hs ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
      · exact errRampDeriv_at
      · exact errRampDeriv_eq_zero hgt
  have hU : ContinuousOn errRampDeriv Set.univ := by
    rw [← Iic_union_Ici (a := (-1 / 5 : ℝ))]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp hU

private lemma contDiff_errRamp : ContDiff ℝ 1 errRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_errRamp s).differentiableAt, ?_⟩
  have heq : deriv errRamp = errRampDeriv := funext fun s ↦ (hasDerivAt_errRamp s).deriv
  rw [heq]
  exact continuous_errRampDeriv

private lemma unitDisk_outward_normal_eq {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ_norm_all : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ‖gradient ρ x‖ = 1 ∧
        ∀ ν, HasInwardUnitNormalAt (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ν x ↔
          ν = gradient ρ x)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    -gradient ρ x = x := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ L0 y ^ 2 + L1 y ^ 2 - 1
  have hφ_eq : ∀ y : EuclideanSpace ℝ (Fin 2), φ y = ‖y‖ ^ 2 - 1 := fun y ↦ by
    simp only [φ, L0, L1, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hφ_cd : ContDiff ℝ ∞ φ :=
    ((L0.contDiff.pow 2).add (L1.contDiff.pow 2)).sub contDiff_const
  have hφ_fderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • y)) y :=
    fun y ↦ by
      have hderiv :=
        (((L0.hasFDerivAt (x := y)).pow 2).add
          ((L1.hasFDerivAt (x := y)).pow 2)).sub_const (1 : ℝ)
      refine hderiv.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, PiLp.smul_apply, L0, L1, EuclideanSpace.proj,
        PiLp.proj_apply]
      ring
  have hgrad_phi : ∀ y, gradient φ y = (2 : ℝ) • y := fun y ↦
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hφ_fderiv y))
  have hx_norm : ‖x‖ = 1 := by
    have hfr := frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
    rw [hfr, mem_sphere_zero_iff_norm] at hx
    exact hx
  have hgrad_ne : gradient φ x ≠ 0 := by
    rw [hgrad_phi x]; refine smul_ne_zero two_ne_zero ?_
    intro h0; rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
  have hchart : Set.univ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      Set.univ ∩ {y | φ y < 0} := by
    ext y
    simp only [Set.univ_inter, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, hφ_eq, sub_neg]
    constructor
    · intro hy; nlinarith [norm_nonneg y]
    · intro hy; nlinarith [norm_nonneg y]
  have hinw := hasInwardUnitNormalAt_iff_of_definingFunction (by omega) Metric.isOpen_ball
    isOpen_univ (Set.mem_univ x) hx hφ_cd hgrad_ne hchart (-x)
  have hnorm2x : ‖gradient φ x‖ = 2 := by
    rw [hgrad_phi x, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hx_norm, mul_one]
  have hneg : (-x : EuclideanSpace ℝ (Fin 2)) = -(‖gradient φ x‖⁻¹ • gradient φ x) := by
    rw [hnorm2x, hgrad_phi x, smul_smul]; norm_num
  have hgrad_rho : (-x : EuclideanSpace ℝ (Fin 2)) = gradient ρ x :=
    ((hρ_norm_all x hx).2 (-x)).mp (hinw.mpr hneg)
  rw [← hgrad_rho, neg_neg]

private lemma integrable_surfaceMeasure_continuous {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsSmoothBoundedDomain Ω) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    Integrable f (surfaceMeasure Ω) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure (by omega) hΩ
  have hfr : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := (hfr.image hf.norm).bddAbove
  refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
  exact hM (Set.mem_image_of_mem _ hx)

/-- Genuine 2D unit-disk advection counterexample showing that Definition 3.1 of
`arXiv:2306.01297v2` (with factor `1` rather than `2`) fails under all standing smoothness,
skew-symmetry, and boundary-flux assumptions, while the sharp factor-`2` bound holds. -/
theorem def21_strong_energy_bound_factor_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Fin 2 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ ↦ if i = 0 then !![(1 / 2 : ℝ)] else 0
    let B : Fin 2 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun i v ↦ (A i v)ᵀ
    let C : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let U : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun t x ↦ ![errRamp (x 0 - t)]
    let F : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun x ↦ ![errRamp (x 0)]
    let G : ℝ → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) :=
      fun t x ↦ ![Real.sqrt (max 0 (-x 0) * (1 / 2)) * errRamp (x 0 - t)]
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
      (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧ IsSmoothBoundedDomain Ω ∧
      IsSkewSymmetricSystem A B C ∧ ContDiff ℝ 1 U.uncurry ∧ Continuous G.uncurry ∧
      SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) U U F ∧
      (∀ τ ≥ (0 : ℝ), -boundaryDataNormSq Ω G τ ≤ boundaryEnergyFlux Ω ρ A U U τ) ∧
      IsEnergyConserving Ω ρ P A U U ∧ IsStronglyEnergyBounded Ω P U F G ∧
      energyNormSq Ω P U (1 / 10) =
        initialEnergyNormSq Ω P F + 2 * ∫ τ in (0 : ℝ)..(1 / 10), boundaryDataNormSq Ω G τ ∧
      0 < ∫ τ in (0 : ℝ)..(1 / 10), boundaryDataNormSq Ω G τ ∧
      ¬ IsStronglyEnergyBoundedLiteral Ω P U F G := by
  intro Ω P A B C U F G
  have hΩ : IsSmoothBoundedDomain Ω := isSmoothBoundedDomain_ball 0 one_pos
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, _, hρ_norm_all⟩ :=
    exists_globalSmoothDefiningFunction (by omega) hΩ
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_norm_all x hx).1
  have hP : P.IsSymm := Matrix.isSymm_one
  have hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b) := fun _ _ _ ↦ contDiff_const
  have hskew : IsSkewSymmetricSystem A B C :=
    isSkewSymmetricSystem_iff.mpr ⟨fun _ _ ↦ rfl, fun _ ↦ by simp [C]⟩
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have harg_cd : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 - p.1) :=
    (L0.contDiff.comp contDiff_snd).sub contDiff_fst
  have hU_cd : ContDiff ℝ 1 U.uncurry := contDiff_pi.mpr fun a ↦ by
    fin_cases a
    change ContDiff ℝ 1 (errRamp ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 - p.1)
    exact contDiff_errRamp.comp harg_cd
  have hG_cont : Continuous G.uncurry := continuous_pi_iff.mpr fun a ↦ by
    fin_cases a
    have hw : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt (max 0 (-p.2 0) * (1 / 2))) :=
      Real.continuous_sqrt.comp ((continuous_const.max (L0.continuous.comp continuous_snd).neg).mul
        continuous_const)
    exact hw.mul (contDiff_errRamp.continuous.comp harg_cd.continuous)
  have hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) U U F := by
    refine ⟨fun x _ ↦ by simp [U, F], fun t _ x _ ↦ ?_⟩
    have harg_t : HasDerivAt (fun s ↦ x 0 - s) (-1 : ℝ) t := (hasDerivAt_id t).const_sub (x 0)
    have hcomp_t : HasDerivAt (fun s ↦ errRamp (x 0 - s)) (-errRampDeriv (x 0 - t)) t := by
      have h0 : HasDerivAt (fun s ↦ errRamp (x 0 - s)) (errRampDeriv (x 0 - t) * (-1)) t :=
        (hasDerivAt_errRamp (x 0 - t)).comp t harg_t
      exact h0.congr_deriv (by ring)
    have ht_deriv : deriv (fun s ↦ U s x) t = ![-errRampDeriv (x 0 - t)] := by
      have hvec : HasDerivAt (fun s ↦ U s x) ![-errRampDeriv (x 0 - t)] t := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have heq : ContinuousLinearMap.toSpanSingleton ℝ ![-errRampDeriv (x 0 - t)] =
            ContinuousLinearMap.pi fun _ : Fin 1 ↦
              ContinuousLinearMap.toSpanSingleton ℝ (-errRampDeriv (x 0 - t)) := by ext; simp
        rw [heq, hasFDerivAt_pi]; intro i; fin_cases i
        exact hcomp_t.hasFDerivAt
      exact hvec.deriv
    have harg_x : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - t) L0 x :=
      L0.hasFDerivAt.sub_const t
    have hx_fderiv : HasFDerivAt (U t)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ errRampDeriv (x 0 - t) • L0) x := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      exact (hasDerivAt_errRamp (x 0 - t)).comp_hasFDerivAt x harg_x
    have hsp0 : spacePartial (0 : Fin 2) (U t) x = ![errRampDeriv (x 0 - t)] := by
      rw [spacePartial_apply, hx_fderiv.fderiv]; ext i; fin_cases i; simp [L0]
    have hspA0 : spacePartial (0 : Fin 2) (fun y ↦ A 0 (U t y) *ᵥ U t y) x =
        ![(1 / 2 : ℝ) * errRampDeriv (x 0 - t)] := by
      have heq : (fun y ↦ A 0 (U t y) *ᵥ U t y) = (1 / 2 : ℝ) • U t := by
        ext y i; fin_cases i; simp [A, Matrix.mulVec, dotProduct]
      rw [heq, spacePartial_apply, (hx_fderiv.const_smul (1 / 2 : ℝ)).fderiv]
      ext i; fin_cases i; simp [L0]
    have hspA1 : spacePartial (1 : Fin 2) (fun y ↦ A 1 (U t y) *ᵥ U t y) x = 0 := by
      have heq : (fun y ↦ A 1 (U t y) *ᵥ U t y) = fun _ ↦ (0 : Fin 1 → ℝ) := by ext y i; simp [A]
      rw [heq]; simp [spacePartial_apply]
    have hB0 : B 0 (U t x) *ᵥ spacePartial (0 : Fin 2) (U t) x =
        ![(1 / 2 : ℝ) * errRampDeriv (x 0 - t)] := by
      rw [hsp0]; ext i; fin_cases i; simp [B, A, Matrix.mulVec, dotProduct]
    have hB1 : B 1 (U t x) *ᵥ spacePartial (1 : Fin 2) (U t) x = 0 := by
      ext i; fin_cases i; simp [B, A]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hspA0, hspA1, hB0, hB1]
    ext i; fin_cases i; simp [P, timeDeriv_apply, ht_deriv, C]; ring
  have hflux_pt : ∀ τ x, U τ x ⬝ᵥ (normalCoeffMat A (U τ x) (-gradient ρ x) *ᵥ U τ x) =
      (-gradient ρ x 0) * ((1 / 2 : ℝ) * errRamp (x 0 - τ) ^ 2) := fun τ x ↦ by
    rw [normalCoeffMat_def, Fin.sum_univ_two]
    simp only [U, A, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, smul_zero, add_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, PiLp.neg_apply]; ring
  have hG_pt : ∀ τ x, G τ x ⬝ᵥ G τ x =
      max 0 (-x 0) * ((1 / 2 : ℝ) * errRamp (x 0 - τ) ^ 2) := fun τ x ↦ by
    have hnn : 0 ≤ max 0 (-x 0) * (1 / 2 : ℝ) := mul_nonneg (le_max_left _ _) (by norm_num)
    simp only [G, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [show Real.sqrt (max 0 (-x 0) * (1 / 2)) * errRamp (x 0 - τ) *
          (Real.sqrt (max 0 (-x 0) * (1 / 2)) * errRamp (x 0 - τ)) =
        (Real.sqrt (max 0 (-x 0) * (1 / 2)) * Real.sqrt (max 0 (-x 0) * (1 / 2))) *
          errRamp (x 0 - τ) ^ 2 by ring,
      Real.mul_self_sqrt hnn]; ring
  have hG_int : ∀ τ, Integrable (fun x ↦ -(G τ x ⬝ᵥ G τ x)) (surfaceMeasure Ω) := fun τ ↦
    integrable_surfaceMeasure_continuous hΩ
      (((hG_cont.comp ((continuous_const (y := τ)).prodMk continuous_id)).dotProduct
        (hG_cont.comp ((continuous_const (y := τ)).prodMk continuous_id))).neg)
  have hflux_int : ∀ τ, Integrable
      (fun x ↦ U τ x ⬝ᵥ (normalCoeffMat A (U τ x) (-gradient ρ x) *ᵥ U τ x))
      (surfaceMeasure Ω) := fun τ ↦ by
    have hgrad_c : Continuous (fun x ↦ -gradient ρ x) :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        (hρ_cd.continuous_fderiv (by simp))).neg
    rw [show (fun x ↦ U τ x ⬝ᵥ (normalCoeffMat A (U τ x) (-gradient ρ x) *ᵥ U τ x)) =
        fun x ↦ (-gradient ρ x 0) * ((1 / 2 : ℝ) * errRamp (x 0 - τ) ^ 2) from
      funext (hflux_pt τ)]
    exact integrable_surfaceMeasure_continuous hΩ ((L0.continuous.comp hgrad_c).mul
      (continuous_const.mul ((contDiff_errRamp.continuous.comp
        (L0.continuous.sub continuous_const)).pow 2)))
  have hbdy : ∀ τ ≥ (0 : ℝ), -boundaryDataNormSq Ω G τ ≤ boundaryEnergyFlux Ω ρ A U U τ := by
    intro τ _
    rw [boundaryDataNormSq_def, boundaryEnergyFlux_def, ← integral_neg]
    refine integral_mono_ae (hG_int τ) (hflux_int τ) ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    have hnorm := unitDisk_outward_normal_eq hρ_norm_all hx
    have hle : -max 0 (-x 0) ≤ x 0 := by linarith [le_max_right (0 : ℝ) (-x 0)]
    have hsq : 0 ≤ (1 / 2 : ℝ) * errRamp (x 0 - τ) ^ 2 := by positivity
    rw [hG_pt τ x, hflux_pt τ x]
    have hcoord : (-gradient ρ x 0) = x 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hnorm
    rw [hcoord]
    have hmul := mul_le_mul_of_nonneg_right hle hsq
    linarith
  have hcons : IsEnergyConserving Ω ρ P A U U :=
    inviscid_energyConserving (by omega) hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hU_cd hU_cd
      hsol
  have hsb : IsStronglyEnergyBounded Ω P U F G :=
    inviscid_stronglyEnergyBounded (by omega) hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew
      hU_cd hU_cd hsol hG_cont hbdy
  have hflux_eq : ∀ τ ∈ Icc (0 : ℝ) (1 / 10),
      boundaryEnergyFlux Ω ρ A U U τ = -boundaryDataNormSq Ω G τ := by
    intro τ hτ
    rw [boundaryEnergyFlux_def, boundaryDataNormSq_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    have hnorm := unitDisk_outward_normal_eq hρ_norm_all hx
    have hcoord : (-gradient ρ x 0) = x 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hnorm
    rw [hflux_pt τ x, hG_pt τ x, hcoord]
    by_cases hx0 : x 0 ≤ 0
    · have hneg0 : 0 ≤ -x 0 := neg_nonneg.mpr hx0
      rw [max_eq_right hneg0]; ring
    · have hgt : 0 < x 0 := lt_of_not_ge hx0
      have hramp : errRamp (x 0 - τ) = 0 := errRamp_zero_of_ge (by linarith [hτ.1, hτ.2])
      rw [hramp]; simp
  have hG_cont_norm : Continuous (boundaryDataNormSq Ω G) :=
    continuous_boundaryDataNormSq (by omega) hΩ hG_cont
  have hderiv_exact : ∀ τ ∈ uIcc (0 : ℝ) (1 / 10),
      HasDerivAt (energyNormSq Ω P U) (2 * boundaryDataNormSq Ω G τ) τ := by
    intro τ hτ
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hτ
    have hder := hcons τ hτ.1
    rw [hflux_eq τ hτ] at hder
    simpa [mul_neg, neg_neg] using hder
  have hint_exact := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_exact
    ((continuous_const.mul hG_cont_norm).intervalIntegrable 0 (1 / 10))
  rw [intervalIntegral.integral_const_mul, energyNormSq_eq_initial hΩ P hsol.1] at hint_exact
  have hgrowth : energyNormSq Ω P U (1 / 10) =
      initialEnergyNormSq Ω P F + 2 * ∫ τ in (0 : ℝ)..(1 / 10), boundaryDataNormSq Ω G τ := by
    linarith
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (0 : ℝ)]
  have hx₀_fr : x₀ ∈ frontier Ω := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm,
      EuclideanSpace.norm_eq]
    simp [x₀, Fin.sum_univ_two]
  have hmeas_pos : 0 < (surfaceMeasure Ω (Metric.ball x₀ (1 / 2))).toReal := by
    have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure (by omega) hΩ
    exact ENNReal.toReal_pos (surfaceMeasure_ball_pos (by omega) hΩ hx₀_fr (by norm_num)).ne'
      (measure_ne_top _ _)
  let c₀ : ℝ := (81 / 40000 : ℝ) * (surfaceMeasure Ω (Metric.ball x₀ (1 / 2))).toReal
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) hmeas_pos
  have hG_lower : ∀ τ ∈ Icc (0 : ℝ) (1 / 10), c₀ ≤ boundaryDataNormSq Ω G τ := by
    intro τ hτ
    have : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure (by omega) hΩ
    let ind : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.ball x₀ (1 / 2)).indicator (fun _ ↦ (81 / 40000 : ℝ))
    have hind_int : Integrable ind (surfaceMeasure Ω) :=
      (integrable_const (81 / 40000 : ℝ)).indicator Metric.isOpen_ball.measurableSet
    have hpos_int : Integrable (fun x ↦ G τ x ⬝ᵥ G τ x) (surfaceMeasure Ω) :=
      integrable_surfaceMeasure_continuous hΩ
        ((hG_cont.comp ((continuous_const (y := τ)).prodMk continuous_id)).dotProduct
          (hG_cont.comp ((continuous_const (y := τ)).prodMk continuous_id)))
    have hind_le : ∫ x, ind x ∂(surfaceMeasure Ω) ≤ boundaryDataNormSq Ω G τ := by
      rw [boundaryDataNormSq_def]
      refine integral_mono_ae hind_int hpos_int ?_
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      by_cases hxB : x ∈ Metric.ball x₀ (1 / 2)
      · have hdist : |x 0 - (-1)| < 1 / 2 := by
          have h0 : |x 0 - x₀ 0| = ‖(x - x₀) 0‖ := by simp [Real.norm_eq_abs]
          have h1 : x₀ 0 = -1 := rfl
          rw [← h1]
          exact h0.trans_lt ((PiLp.norm_apply_le (x - x₀) 0).trans_lt (mem_ball_iff_norm.mp hxB))
        have hx0_lt : x 0 < -1 / 2 := (abs_lt.mp hdist).2 |> fun h ↦ by linarith
        have hneg_ge : (1 / 2 : ℝ) ≤ max 0 (-x 0) :=
          le_max_of_le_right (by linarith)
        have hs_le : x 0 - τ + 1 / 5 ≤ -3 / 10 := by linarith [hτ.1, hτ.2]
        have hramp_eq : errRamp (x 0 - τ) = (x 0 - τ + 1 / 5) ^ 2 := by
          simp [errRamp, show x 0 - τ ≤ -1 / 5 by linarith]
        have hramp_sq : (9 / 100 : ℝ) ≤ -errRamp (x 0 - τ) ∨ (9 / 100 : ℝ) ≤ errRamp (x 0 - τ) := by
          right; rw [hramp_eq]; nlinarith [hs_le]
        have hramp_pos : (81 / 10000 : ℝ) ≤ errRamp (x 0 - τ) ^ 2 := by
          rw [hramp_eq]; nlinarith [hs_le, show (9 / 100 : ℝ) ≤ (x 0 - τ + 1 / 5) ^ 2 by nlinarith]
        dsimp only [ind]
        rw [Set.indicator_of_mem hxB, hG_pt]
        nlinarith [mul_le_mul hneg_ge
          (by linarith [hramp_pos] : (0 : ℝ) ≤ (1 / 2) * errRamp (x 0 - τ) ^ 2)
          (by norm_num) (le_max_left _ _)]
      · dsimp only [ind]
        rw [Set.indicator_of_notMem hxB, hG_pt]
        exact mul_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hind_eq : ∫ x, ind x ∂(surfaceMeasure Ω) = c₀ := by
      simp [ind, integral_indicator Metric.isOpen_ball.measurableSet, c₀, smul_eq_mul, mul_comm,
        Measure.real]
    linarith [hind_eq, hind_le]
  have hint_pos : 0 < ∫ τ in (0 : ℝ)..(1 / 10), boundaryDataNormSq Ω G τ := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (intervalIntegrable_const (μ := volume)) (hG_cont_norm.intervalIntegrable 0 (1 / 10))
      hG_lower
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    nlinarith [hc₀_pos]
  have hnot_lit : ¬ IsStronglyEnergyBoundedLiteral Ω P U F G := fun hlit ↦ by
    have h10 := hlit (1 / 10) (by norm_num)
    linarith [hgrowth, hint_pos]
  exact ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hΩ, hskew, hU_cd, hG_cont, hsol, hbdy, hcons, hsb,
    hgrowth, hint_pos, hnot_lit⟩

end Def21Counterexample

/-! ### 2. v1-to-v2 Regression Check: 2D Incompressible Euler Inflow Matrix Sign -/

section IncompressibleEulerErratum

/-- Earlier v1 inflow coupling matrix `R = (1, 0)ᵀ` (already corrected to `(-1, 0)ᵀ` in
`arXiv:2306.01297v2`, Subsection 6.1, Example 6.2). -/
def ieeInflowRLiteral : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0] ]

/-- v1-to-v2 regression check (`u_n = -1, u_τ = 0, p = 1`): confirms why v1's `R = (1, 0)ᵀ` failed
to cancel pressure `p` in `√|Λ⁻| W⁻ - R √Λ⁺ W⁺` (leaving `[-3, 0]ᵀ`), whereas v2's
`ieeInflowR = (-1, 0)ᵀ` cancels `p` identically (`iee_inflow_dirichlet_repaired`). -/
theorem iee_literal_inflow_R_counterexample :
    sqrtDiagMat (-ieeInflowLambdaMinus (-1)) *ᵥ ieeInflowWMinus (-1) 0 1 -
        ieeInflowRLiteral *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus (-1)) *ᵥ ieeInflowWPlus 1) =
      ![-3, 0] ∧
      sqrtDiagMat (-ieeInflowLambdaMinus (-1)) *ᵥ ieeInflowWMinus (-1) 0 1 -
          ieeInflowRLiteral *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus (-1)) *ᵥ ieeInflowWPlus 1) ≠
        ![Real.sqrt |-1| * (-1), Real.sqrt |-1| * 0] ∧
      sqrtDiagMat (-ieeInflowLambdaMinus (-1)) *ᵥ ieeInflowWMinus (-1) 0 1 -
          ieeInflowR *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus (-1)) *ᵥ ieeInflowWPlus 1) =
        ![Real.sqrt |-1| * (-1), Real.sqrt |-1| * 0] := by
  have hrep := (iee_inflow_dirichlet_repaired (u_n := -1) (by norm_num) 0 1).2.1
  have hrep' : sqrtDiagMat (-ieeInflowLambdaMinus (-1)) *ᵥ ieeInflowWMinus (-1) 0 1 -
      ieeInflowR *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus (-1)) *ᵥ ieeInflowWPlus 1) =
      ![Real.sqrt |-1| * (-1), Real.sqrt |-1| * 0] := by
    rw [show (|-1| : ℝ) = -(-1 : ℝ) by norm_num]
    exact hrep
  have hlit : sqrtDiagMat (-ieeInflowLambdaMinus (-1)) *ᵥ ieeInflowWMinus (-1) 0 1 -
      ieeInflowRLiteral *ᵥ (sqrtDiagMat (ieeInflowLambdaPlus (-1)) *ᵥ ieeInflowWPlus 1) =
      ![-3, 0] := by
    ext i; fin_cases i
    · simp [sqrtDiagMat_def, ieeInflowLambdaMinus_def, ieeInflowWMinus_def, ieeInflowRLiteral,
        ieeInflowLambdaPlus_def, ieeInflowWPlus_def, Matrix.mulVec, dotProduct]
      norm_num
    · simp [sqrtDiagMat_def, ieeInflowLambdaMinus_def, ieeInflowWMinus_def, ieeInflowRLiteral,
        ieeInflowLambdaPlus_def, ieeInflowWPlus_def, Matrix.mulVec, dotProduct]
  have hne : (![-3, (0 : ℝ)] : Fin 2 → ℝ) ≠ ![Real.sqrt |-1| * (-1), Real.sqrt |-1| * 0] := by
    intro h
    have h0 := congr_fun h 0
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0
  exact ⟨hlit, by rw [hlit]; exact hne, hrep'⟩

end IncompressibleEulerErratum

/-! ### 3. 2D Shallow Water Symmetric Boundary Matrix Counterexample -/

section ShallowWaterErratum

/-- Literal displayed symmetric boundary matrix with `(0, 0)` entry `((α + β) / 2) * u_n`. -/
def sweLitSymmBoundaryMat (α β n₁ n₂ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := U 1 / Real.sqrt (U 0); let v := U 2 / Real.sqrt (U 0); let u_n := n₁ * u + n₂ * v
  Matrix.of
    ![![((α + β) / 2) * u_n, ((1 - α) / 2) * n₁ * Real.sqrt (U 0),
        ((1 - β) / 2) * n₂ * Real.sqrt (U 0)],
      ![((1 - α) / 2) * n₁ * Real.sqrt (U 0), (1 / 2 : ℝ) * u_n, 0],
      ![((1 - β) / 2) * n₂ * Real.sqrt (U 0), 0, (1 / 2 : ℝ) * u_n] ]

/-- Physical state counterexample (`α = 1, β = 0, n₁ = 1, n₂ = 0, U = (1, 1, 0)ᵀ`): the literal
`(0, 0)` entry `((α + β) / 2) u_n` disagrees with `(1 / 2)(M + Mᵀ)` (`1/2 ≠ 1`) and yields
quadratic form `1 ≠ 3/2`, contrasting `swe_symmetric_boundary_matrix_eq`. -/
theorem swe_literal_symm_boundary_matrix_counterexample :
    let U := sweState 1 1 0
    let M := (1 : ℝ) • sweA 1 U + (0 : ℝ) • sweB 0 U
    (sweLitSymmBoundaryMat 1 0 1 0 U) 0 0 = 1 / 2 ∧
      ((1 / 2 : ℝ) • (M + Mᵀ)) 0 0 = 1 ∧
      sweLitSymmBoundaryMat 1 0 1 0 U ≠ (1 / 2 : ℝ) • (M + Mᵀ) ∧
      U ⬝ᵥ (sweLitSymmBoundaryMat 1 0 1 0 U *ᵥ U) = 1 ∧
      U ⬝ᵥ (M *ᵥ U) = 3 / 2 ∧
      (1 / 2 : ℝ) • (M + Mᵀ) = sweExactSymmBoundaryMat 1 0 1 0 U := by
  intro U M
  have hrep := swe_symmetric_boundary_matrix_eq 1 0 1 0 U
  have hUeq : U = ![1, 1, 0] := by
    dsimp [U]
    change ![1, Real.sqrt 1 * 1, Real.sqrt 1 * 0] = _
    simp
  have h00_lit : (sweLitSymmBoundaryMat 1 0 1 0 U) 0 0 = 1 / 2 := by
    simp [sweLitSymmBoundaryMat, hUeq]
  have h00_true : ((1 / 2 : ℝ) • (M + Mᵀ)) 0 0 = 1 := by
    rw [show M = (1 : ℝ) • sweA 1 U + (0 : ℝ) • sweB 0 U from rfl, hrep, hUeq]
    change (1 : ℝ) * 1 * ((1 : ℝ) / Real.sqrt 1) + 0 * 0 * ((0 : ℝ) / Real.sqrt 1) = 1
    norm_num
  have hne : sweLitSymmBoundaryMat 1 0 1 0 U ≠ (1 / 2 : ℝ) • (M + Mᵀ) := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    linarith [h00_lit, h00_true]
  have hq_lit : U ⬝ᵥ (sweLitSymmBoundaryMat 1 0 1 0 U *ᵥ U) = 1 := by
    simp [sweLitSymmBoundaryMat, hUeq, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    norm_num
  have hq_true : U ⬝ᵥ (M *ᵥ U) = 3 / 2 := by
    have hpar := swe_boundary_param_independent 1 0 1 0 (U := U) (by simp [hUeq])
    dsimp only at hpar
    rw [show M = (1 : ℝ) • sweA 1 U + (0 : ℝ) • sweB 0 U from rfl, hpar]
    simp [hUeq, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
    norm_num
  exact ⟨h00_lit, h00_true, hne, hq_lit, hq_true, hrep⟩

end ShallowWaterErratum

/-! ### 4. 2D Compressible Euler Discrepancies on Genuine Physical States -/

section CompressibleEulerErratum

/-- Concrete physical state counterexample (`γ = 7/5`, `Φ = ![1, 1, 0, 1]`, `n₁ = 1, n₂ = 0`): the
Euler boundary form `Φᵀ (n₁ A + n₂ B) Φ` equals `13 / 10` rather than `26 / 10`, documenting the
missing `1/2` factor relative to `cee_boundary_double_eq_rotated` and
`cee_boundary_double_eq_contracted`. -/
theorem cee_literal_rotated_contraction_factor_counterexample :
    let γ : ℝ := 7 / 5
    let Φ : Fin 4 → ℝ := ![1, 1, 0, 1]
    let u_n : ℝ := 1 * (Φ 1 / Φ 0) + 0 * (Φ 2 / Φ 0)
    let Φ_r : Fin 4 → ℝ := ![Φ 0, 1 * Φ 1 + 0 * Φ 2, -0 * Φ 1 + 1 * Φ 2, Φ 3]
    Φ ⬝ᵥ (((1 : ℝ) • ceeA γ Φ + (0 : ℝ) • ceeB γ Φ) *ᵥ Φ) = 13 / 10 ∧
      Φ_r ⬝ᵥ (ceeRotatedBoundaryMat γ (Φ 0) (Φ 3) u_n *ᵥ Φ_r) = 26 / 10 ∧
      u_n * (Φ 0 ^ 2 + ((γ - 1) / 2) * (Φ 1 ^ 2 + Φ 2 ^ 2) + γ * Φ 3 ^ 2) = 26 / 10 ∧
      2 * (Φ ⬝ᵥ (((1 : ℝ) • ceeA γ Φ + (0 : ℝ) • ceeB γ Φ) *ᵥ Φ)) =
        Φ_r ⬝ᵥ (ceeRotatedBoundaryMat γ (Φ 0) (Φ 3) u_n *ᵥ Φ_r) := by
  intro γ Φ u_n Φ_r
  have hrot := cee_boundary_double_eq_rotated γ 1 0 Φ (by norm_num)
  have hcon := cee_boundary_double_eq_contracted γ 1 0 (Φ := Φ) (by dsimp [Φ]; norm_num)
    (by norm_num)
  dsimp only at hrot hcon
  have hceeA_def : ∀ a v, ceeA a v = (1 / 2 : ℝ) • Matrix.of
      ![![v 1 / v 0, 0, 0, 0], ![0, ((a - 1) / 2) * (v 1 / v 0), 0, 0],
        ![0, 0, ((a - 1) / 2) * (v 1 / v 0), 0],
        ![0, 2 * (a - 1) * (v 3 / v 0), 0, (2 - a) * (v 1 / v 0)] ] := fun _ _ ↦ rfl
  have hlhs : Φ ⬝ᵥ (((1 : ℝ) • ceeA γ Φ + (0 : ℝ) • ceeB γ Φ) *ᵥ Φ) = 13 / 10 := by
    simp [Φ, γ, hceeA_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; norm_num
  have h1 : Φ_r ⬝ᵥ (ceeRotatedBoundaryMat γ (Φ 0) (Φ 3) u_n *ᵥ Φ_r) = 26 / 10 := by
    dsimp only [u_n, Φ_r]
    linarith [hrot, hlhs]
  have h2 : u_n * (Φ 0 ^ 2 + ((γ - 1) / 2) * (Φ 1 ^ 2 + Φ 2 ^ 2) + γ * Φ 3 ^ 2) = 26 / 10 := by
    dsimp only [u_n]
    linarith [hcon, hlhs]
  exact ⟨hlhs, h1, h2, hrot⟩

/-- Exact disproofs for the Mach sign-switch threshold at `γ = 7 / 5`: the inverted formula
`γ(2 - γ)/(2(γ - 1))` equals `21 / 20 ≠ 20 / 21` and gives `Ψ ≠ 0`, while `√(20 / 21)` differs
from `0.95` by more than `0.025`, contrasting `ceeMachPsi_zero_iff` and
`ceeMachPsi_critical_values`. -/
theorem cee_literal_mach_threshold_counterexample :
    ((7 / 5 : ℝ) * (2 - 7 / 5)) / (2 * (7 / 5 - 1)) = 21 / 20 ∧
      ceeMachPsi (7 / 5) (Real.sqrt (21 / 20)) = 41 / 441 ∧
      ceeMachPsi (7 / 5) (Real.sqrt (20 / 21)) = 0 ∧
      (0.025 : ℝ) < |(0.95 : ℝ) - Real.sqrt (20 / 21)| := by
  have hpsi_def : ∀ a b, ceeMachPsi a b = 1 - 2 * (a - 1) / (a * (2 - a) * b ^ 2) :=
    fun _ _ ↦ rfl
  have h2021 : (Real.sqrt (20 / 21)) ^ 2 = 20 / 21 := Real.sq_sqrt (by norm_num)
  have h2120 : (Real.sqrt (21 / 20)) ^ 2 = 21 / 20 := Real.sq_sqrt (by norm_num)
  have hpsi_lit : ceeMachPsi (7 / 5) (Real.sqrt (21 / 20)) = 41 / 441 := by
    rw [hpsi_def, h2120]; norm_num
  have hpsi_true : ceeMachPsi (7 / 5) (Real.sqrt (20 / 21)) = 0 := by
    rw [hpsi_def, h2021]; norm_num
  have hlt : (0.975 : ℝ) < Real.sqrt (20 / 21) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have habs : (0.025 : ℝ) < |(0.95 : ℝ) - Real.sqrt (20 / 21)| := by
    rw [abs_of_neg (by linarith)]; linarith
  exact ⟨by norm_num, hpsi_lit, hpsi_true, habs⟩

/-- v1-to-v2 regression check (`γ = 7/5`, `ρ = 1, u = -1/2, v = 0, p = 1`): confirms why v1's
omission of `φ₄ / φ₂` in `R₂_lit = √(2(γ - 1) / ((2 - γ) |Ψ|))` yielded
`1 - R_litᵀ R_lit = 9 / 13 > 0 ≠ -1 / |Ψ| = -3 / 13` and failed to eliminate `φ₄²` in component 1,
whereas `arXiv:2306.01297v2` (Subsection 6.3, Eq. (6.27)) includes `φ₄ / φ₂`
(`cee_inflow_dirichlet_repaired`). -/
theorem cee_literal_dirichlet_R2_counterexample :
    let γ : ℝ := 7 / 5
    let Q : Fin 5 → ℝ := primToCons γ ![1, -1 / 2, 0, 0, 1]
    let Φ : Fin 4 → ℝ := ceePhi 1 (-1 / 2) 0 1
    let u_n : ℝ := -1 / 2
    let c : ℝ := soundSpeed γ Q
    let Mn : ℝ := u_n / c
    let R₂_lit : ℝ := Real.sqrt (2 * (γ - 1) / ((2 - γ) * |ceeMachPsi γ Mn|))
    let R_lit : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![R₂_lit], ![0] ]
    IsPhysical γ Q ∧ u_n < 0 ∧ ceeMachPsi γ Mn = -13 / 3 ∧
      (1 - R_litᵀ * R_lit : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 9 / 13 ∧
      -1 / |ceeMachPsi γ Mn| = -3 / 13 ∧
      (1 - R_litᵀ * R_lit : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ -1 / |ceeMachPsi γ Mn| ∧
      (sqrtDiagMat (-ceeInflowLamNeg γ u_n) *ᵥ ceeInflowWNeg (Φ 0) (Φ 1) (Φ 2) (Φ 3) -
          R_lit *ᵥ (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3))) 1 ≠
        Real.sqrt (((γ - 1) / 2) * |u_n|) * Φ 1 := by
  intro γ Q Φ u_n c Mn R₂_lit R_lit
  have hpsi_def : ∀ a b, ceeMachPsi a b = 1 - 2 * (a - 1) / (a * (2 - a) * b ^ 2) :=
    fun _ _ ↦ rfl
  have hQ : IsPhysical γ Q := isPhysical_primToCons_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hsound := cee_soundSpeed_eq hQ
  have hΦ : Φ = ![1, -1 / 2, 0, 1] := by
    dsimp [Φ]
    change ![Real.sqrt 1, Real.sqrt 1 * (-1 / 2), Real.sqrt 1 * 0, Real.sqrt 1] = _
    simp
  have hc_sq : c ^ 2 = 7 / 5 := by dsimp [c, Q]; rw [hsound.2.2.2.2.2.2.1]; norm_num
  have hMn_sq : Mn ^ 2 = 5 / 28 := by dsimp [Mn, u_n]; rw [div_pow, hc_sq]; norm_num
  have hPsi : ceeMachPsi γ Mn = -13 / 3 := by rw [hpsi_def, hMn_sq]; dsimp [γ]; norm_num
  have hPsi_abs : |ceeMachPsi γ Mn| = 13 / 3 := by rw [hPsi]; norm_num
  have hR2_sq : R₂_lit ^ 2 = 4 / 13 := by
    dsimp [R₂_lit, γ]; rw [hPsi_abs, Real.sq_sqrt (by norm_num)]; norm_num
  have hgram_lit : (1 - R_litᵀ * R_lit : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 9 / 13 := by
    have h0 : (1 - R_litᵀ * R_lit : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 - R₂_lit ^ 2 := by
      simp [R_lit, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [h0, hR2_sq]; norm_num
  have hneg_inv : -1 / |ceeMachPsi γ Mn| = -3 / 13 := by rw [hPsi_abs]; norm_num
  have hcomp_ne :
      (sqrtDiagMat (-ceeInflowLamNeg γ u_n) *ᵥ ceeInflowWNeg (Φ 0) (Φ 1) (Φ 2) (Φ 3) -
          R_lit *ᵥ (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3))) 1 ≠
        Real.sqrt (((γ - 1) / 2) * |u_n|) * Φ 1 := by
    intro h
    have hc_eq : c = Real.sqrt (γ * (Φ 3) ^ 2 / (Φ 0) ^ 2) := by
      have hc_nn : 0 ≤ c := soundSpeed_nonneg _ _
      rw [← Real.sqrt_sq hc_nn]
      congr 1
      rw [hc_sq, hΦ]
      norm_num
    have hPsi_sqrt : ceeMachPsi γ (u_n / Real.sqrt (γ * Φ 3 ^ 2 / Φ 0 ^ 2)) < 0 := by
      rw [← hc_eq]
      change ceeMachPsi γ Mn < 0
      rw [hPsi]; norm_num
    have hrep := (cee_inflow_dirichlet_repaired (γ := γ) (φ₁ := Φ 0) (φ₂ := Φ 1) (φ₃ := Φ 2)
      (φ₄ := Φ 3) (u_n := u_n) (by norm_num) (by norm_num) (by simp [hΦ]) (by simp [hΦ])
      (by norm_num) (by simp [hΦ, u_n]) hPsi_sqrt).1
    have hrep1 := congr_fun hrep 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hrep1
    have hdiff : (R_lit *ᵥ (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3))) 1 =
        (ceeDirichletR γ (Φ 1) (Φ 3) Mn *ᵥ
          (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3))) 1 := by
      have hrep1' : (sqrtDiagMat (-ceeInflowLamNeg γ u_n) *ᵥ
            ceeInflowWNeg (Φ 0) (Φ 1) (Φ 2) (Φ 3) -
          ceeDirichletR γ (Φ 1) (Φ 3) Mn *ᵥ
            (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3))) 1 =
          Real.sqrt (((γ - 1) / 2) * |u_n|) * Φ 1 := by
        simpa only [← hc_eq] using hrep1
      have hh : (sqrtDiagMat (-ceeInflowLamNeg γ u_n) *ᵥ
            ceeInflowWNeg (Φ 0) (Φ 1) (Φ 2) (Φ 3)) 1 -
          (R_lit *ᵥ (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3))) 1 =
          (sqrtDiagMat (-ceeInflowLamNeg γ u_n) *ᵥ
            ceeInflowWNeg (Φ 0) (Φ 1) (Φ 2) (Φ 3)) 1 -
          (ceeDirichletR γ (Φ 1) (Φ 3) Mn *ᵥ
            (sqrtDiagMat (ceeInflowLamPos γ u_n Mn) *ᵥ ceeInflowWPos (Φ 3))) 1 :=
        h.trans hrep1'.symm
      linarith
    have hR_def : ∀ a b c d, ceeDirichletR a b c d =
        Matrix.of ![![0], ![ceeDirichletR2 a b c d], ![0] ] := fun _ _ _ _ ↦ rfl
    have hR2_def : ∀ a b c d, ceeDirichletR2 a b c d =
        (c / b) * Real.sqrt (2 * (a - 1) / ((2 - a) * |ceeMachPsi a d|)) := fun _ _ _ _ ↦ rfl
    have hLam_def : ∀ a b c, ceeInflowLamPos a b c = ![(2 - a) * b * ceeMachPsi a c] :=
      fun _ _ _ ↦ rfl
    have hW_def : ∀ a, ceeInflowWPos a = ![a] := fun _ ↦ rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, R_lit, hR_def, hR2_def,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sqrtDiagMat_def,
      hLam_def, hW_def, Matrix.cons_val_fin_one] at hdiff
    have hlam_pos : 0 < Real.sqrt ((2 - γ) * u_n * ceeMachPsi γ Mn) := by
      refine Real.sqrt_pos.mpr ?_
      rw [hPsi]; dsimp [γ, u_n]; norm_num
    have hR2_pos : 0 < R₂_lit := Real.sqrt_pos.mpr (by rw [hPsi_abs]; dsimp [γ]; norm_num)
    have hphi3_eq : Φ 3 = 1 := by simp [hΦ]
    have hphi1_eq : Φ 1 = -1 / 2 := by simp [hΦ]
    rw [hphi3_eq, hphi1_eq] at hdiff
    change R₂_lit * (Real.sqrt ((2 - γ) * u_n * ceeMachPsi γ Mn) * 1) =
      (1 / (-1 / 2) * R₂_lit) * (Real.sqrt ((2 - γ) * u_n * ceeMachPsi γ Mn) * 1) at hdiff
    have hpos : 0 < R₂_lit * Real.sqrt ((2 - γ) * u_n * ceeMachPsi γ Mn) :=
      mul_pos hR2_pos hlam_pos
    rw [show (1 : ℝ) / (-1 / 2) = -2 by norm_num] at hdiff
    linarith
  refine ⟨hQ, by norm_num, hPsi, hgram_lit, hneg_inv, ?_, hcomp_ne⟩
  rw [hgram_lit, hneg_inv]; norm_num

end CompressibleEulerErratum

/-! ### 5. v1-to-v2 Regression Check: 2D Incompressible Navier–Stokes Lower Block Sign -/

section NavierStokesErratum

/-- v1-to-v2 regression check (`u_n = 1, F_n = 0, F_τ = 1`): confirms why v1's omitted leading
minus sign in `(Tᵀ F̃)ᵀ Λ⁻¹ (Tᵀ F̃)` evaluated to `+1 ≠ -1 = -F_τ² / u_n`, whereas
`arXiv:2306.01297v2` (Subsection 6.4, Eq. (6.31)) includes the leading minus sign
(`inse_lower_block_rank_reduction`). -/
theorem inse_literal_lower_block_sign_counterexample :
    let v := (ieeT 1)ᵀ *ᵥ inseViscousFtilde 0 1
    v ⬝ᵥ ((Matrix.diagonal (ieeLambda 1))⁻¹ *ᵥ v) = 1 ∧
      v ⬝ᵥ ((Matrix.diagonal (ieeLambda 1))⁻¹ *ᵥ v) ≠ -(1 ^ 2 : ℝ) / 1 ∧
      -(v ⬝ᵥ ((Matrix.diagonal (ieeLambda 1))⁻¹ *ᵥ v)) = -(1 ^ 2 : ℝ) / 1 := by
  intro v
  have hrep := (inse_lower_block_rank_reduction (u_n := 1) one_ne_zero 0 1).2.2
  have hv_pos : v ⬝ᵥ ((Matrix.diagonal (ieeLambda 1))⁻¹ *ᵥ v) = 1 := by linarith [hrep]
  refine ⟨hv_pos, ?_, hrep⟩
  rw [hv_pos]; norm_num

end NavierStokesErratum

end Papers.arxiv_2306_01297
