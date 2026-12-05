module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08353.Green3DPoissonExt

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2306_08353.CharacteristicFunction
import TauCeti.Probability.Distributions.MultivariateT.PDF

/-!
# 3D Half-Space Elliptic Dirichlet BVP Solution and Instantiation (`arXiv:2306.08353v1`)

This module completes the Section III-B (`section3.tex`, lines 159–281) and Appendix D
(`Appendix0.tex`, lines 243–316) bridge of Lee, Lo, Wu, and Hsieh (`arXiv:2306.08353v1`) under
standard Lean axioms:

- **Rescaled 2D Cauchy domination bounds** and boundary-limit dominated convergence for
  `driftDiffusionGreen3DPoissonExt`,
- **Concrete 3D planar half-space Green BVP theorem**
  (`solvesEllipticDirichletBVP_driftDiffusionGreen3DPoissonExt`): proves that
  `driftDiffusionGreen3DPoissonExt (normalizedDrift v σ₀) g` is uniformly bounded on
  `closure (channelHalfSpace 2)`, continuous to the boundary data `g`, and solves
  `SolvesEllipticDirichletBVP (channelHalfSpace 2) v σ₀ g ϕ` for every `g ∈ C^∞_c(ℝ³)` when
  `verticalPart v < 0` and `σ₀ ≠ 0`,
- **End-to-end BVP instantiation** (`fapDensity_two_eq_abs_greenNormalDeriv_via_bvp`): recovers
  `fapDensity 2 (v / σ₀²) lam (yPar - xPar) = |∂(driftDiffusionGreen3D (v / σ₀²))/∂n_y|` on
  `channelHalfSpace 2` from `fapDensity_eq_abs_greenNormalDeriv`.

## Main declarations

- `Papers.arxiv_2306_08353.solvesEllipticDirichletBVP_driftDiffusionGreen3DPoissonExt`
- `Papers.arxiv_2306_08353.fapDensity_two_eq_abs_greenNormalDeriv_via_bvp`

## Source correspondence

- `section3.tex`, lines 231–281 (stopped boundary expectation, Green's representation formula, and
  FAP density / normal-derivative identity).
- `Appendix0.tex`, lines 246–315 (3D half-space Green's function, normal derivative, and 3D FAP
  density). See `README.md#formalization-notes` §1 for the inward-drift requirement
  `verticalPart v < 0` ensuring almost sure boundary hitting (`P^x(τ < ∞) = 1`) on
  `channelHalfSpace d`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### Boundedness, Boundary Continuity, and End-to-End 3D Half-Space BVP Instantiation -/

section ConcreteHalfSpace3DGreenBVP

private lemma centralCauchyPDF_two_one_eq (η : EuclideanSpace ℝ (Fin 2)) :
    centralCauchyPDF 2 1 η = 1 / (2 * π * (√(‖η‖ ^ 2 + 1)) ^ 3) := by
  rw [centralCauchyPDF_def]
  simp only [Nat.cast_ofNat]
  rw [show (2 + (1 : ℝ)) / 2 = 3 / 2 by norm_num, one_pow]
  have hgam : Real.Gamma (3 / 2) = (1 / 2) * √π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by positivity),
      Real.Gamma_one_half_eq]
  have hpi : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, ← sqrt_eq_rpow]
  have hq : (‖η‖ ^ 2 + 1) ^ (3 / 2 : ℝ) = (√(‖η‖ ^ 2 + 1)) ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast _ 3, ← rpow_mul (by positivity)]
    congr 1; norm_num
  rw [hgam, hpi, hq]
  have hsp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hqp : (√(‖η‖ ^ 2 + 1)) ^ 3 ≠ 0 := pow_ne_zero 3 (sqrt_pos.mpr (by positivity)).ne'
  field_simp [pi_ne_zero, hsp, hqp]

private lemma integrable_and_integral_centralCauchyPDF_two_one :
    Integrable (centralCauchyPDF 2 1) volume ∧
      ∫ η : EuclideanSpace ℝ (Fin 2), centralCauchyPDF 2 1 η = 1 := by
  have hposDef : (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    have heq : ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal fun _ : Fin 2 ↦ (1 : ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    exact heq ▸ Matrix.PosDef.diagonal fun _ ↦ one_pos
  have hint1 : ∫ η : EuclideanSpace ℝ (Fin 2), centralCauchyPDF 2 1 η = 1 := by
    simp_rw [centralCauchyPDF_eq_multivariateTPDFReal 2 one_pos]
    exact integral_multivariateTPDFReal_eq_one 0 one_pos hposDef
  exact ⟨integrable_of_integral_eq_one hint1, hint1⟩

private lemma green3D_rescaled_kernel_eq (u : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < verticalPart x)
    (η : EuclideanSpace ℝ (Fin 2)) :
    (verticalPart x) ^ 2 *
        |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
          x (joinAmbient (parallelPart x + verticalPart x • η) 0)| =
      centralCauchyPDF 2 1 η *
        Real.exp (verticalPart x *
          (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))) *
        (1 + verticalPart x * ‖u‖ * √(‖η‖ ^ 2 + 1)) := by
  set z := verticalPart x
  set xPar := parallelPart x
  set q := √(‖η‖ ^ 2 + 1)
  have hq_pos : 0 < q := sqrt_pos.mpr (by positivity)
  have hx_eq : x = joinAmbient xPar z := (joinAmbient_parallelPart_verticalPart x).symm
  have hdiff : joinAmbient (xPar + z • η) 0 - joinAmbient xPar z =
      joinAmbient (z • η) (-z) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [PiLp.sub_apply]
      simp_rw [← verticalPart_apply, verticalPart_joinAmbient]
      ring
    · rw [PiLp.sub_apply]
      simp_rw [← parallelPart_apply, parallelPart_joinAmbient, PiLp.add_apply]
      ring
  have hr_eq : ‖joinAmbient (xPar + z • η) 0 - joinAmbient xPar z‖ = z * q := by
    rw [← sqrt_sq (norm_nonneg _), hdiff, norm_sq_joinAmbient, norm_smul, Real.norm_eq_abs,
      abs_of_pos hx, neg_sq, mul_pow,
      show z ^ 2 * ‖η‖ ^ 2 + z ^ 2 = z ^ 2 * (‖η‖ ^ 2 + 1) by ring,
      sqrt_mul (sq_nonneg z), sqrt_sq hx.le]
  have hinner_eq : ⟪u, joinAmbient (xPar + z • η) 0 - joinAmbient xPar z⟫_ℝ =
      z * (⟪parallelPart u, η⟫_ℝ - verticalPart u) := by
    conv_lhs => rw [← joinAmbient_parallelPart_verticalPart u, hdiff, inner_joinAmbient]
    rw [inner_smul_right]; ring
  conv_lhs => rw [hx_eq]
  rw [abs_greenNormalDeriv_driftDiffusionGreen3D u hx xPar (xPar + z • η),
    hr_eq, hinner_eq, centralCauchyPDF_two_one_eq η,
    mul_assoc (z / (2 * π)) _ _, ← Real.exp_add]
  have hexp_arg : z * (⟪parallelPart u, η⟫_ℝ - verticalPart u) + -‖u‖ * (z * q) =
      z * (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * q) := by ring
  have hmul_arg : 1 + ‖u‖ * (z * q) = 1 + z * ‖u‖ * q := by ring
  rw [hexp_arg, hmul_arg]
  dsimp only [q] at hq_pos ⊢
  field_simp [pi_ne_zero, hx.ne', hq_pos.ne']

private lemma integral_green3D_eq_rescaled (u : EuclideanSpace ℝ (Fin 3))
    (g₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < verticalPart x) :
    (∫ yPar : EuclideanSpace ℝ (Fin 2),
        |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
          x (joinAmbient yPar 0)| * g₀ yPar) =
      ∫ η : EuclideanSpace ℝ (Fin 2),
        centralCauchyPDF 2 1 η *
          Real.exp (verticalPart x *
            (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))) *
          (1 + verticalPart x * ‖u‖ * √(‖η‖ ^ 2 + 1)) *
          g₀ (parallelPart x + verticalPart x • η) := by
  set z := verticalPart x
  set xPar := parallelPart x
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun yPar ↦
    |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
      x (joinAmbient yPar 0)| * g₀ yPar
  have htr : ∫ yPar, H yPar = ∫ w, H (xPar + w) := (integral_add_left_eq_self H xPar).symm
  have hsmul := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (fun w ↦ H (xPar + w)) z
  rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hx 2), smul_eq_mul] at hsmul
  have hmul : ∫ w, H (xPar + w) = ∫ η, z ^ 2 * H (xPar + z • η) := by
    rw [integral_const_mul, hsmul, mul_inv_cancel_left₀ (pow_ne_zero 2 hx.ne')]
  rw [htr, hmul]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only [H]
  rw [← mul_assoc, green3D_rescaled_kernel_eq u hx η]

private lemma norm_parallelPart_lt_norm_of_verticalPart_neg
    {u : EuclideanSpace ℝ (Fin 3)} (hu : verticalPart u < 0) :
    0 < ‖u‖ - ‖parallelPart u‖ := by
  have hsq : ‖parallelPart u‖ ^ 2 < ‖u‖ ^ 2 := by
    rw [norm_sq_eq_parallelPart_add_verticalPart u]
    linarith [sq_pos_of_ne_zero hu.ne]
  have hlt : ‖parallelPart u‖ < ‖u‖ := by
    nlinarith [norm_nonneg (parallelPart u), norm_nonneg u]
  exact sub_pos.mpr hlt

private lemma rescaled_kernel_le_cauchy_of_le_one
    {u : EuclideanSpace ℝ (Fin 3)} (hu : verticalPart u < 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx0 : 0 < verticalPart x) (hx1 : verticalPart x ≤ 1)
    (η : EuclideanSpace ℝ (Fin 2)) :
    centralCauchyPDF 2 1 η *
        Real.exp (verticalPart x *
          (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))) *
        (1 + verticalPart x * ‖u‖ * √(‖η‖ ^ 2 + 1)) ≤
      (Real.exp |verticalPart u| * (1 + ‖u‖ / (‖u‖ - ‖parallelPart u‖))) *
        centralCauchyPDF 2 1 η := by
  set z := verticalPart x
  set q := √(‖η‖ ^ 2 + 1)
  set α := ‖u‖ - ‖parallelPart u‖
  have hα : 0 < α := norm_parallelPart_lt_norm_of_verticalPart_neg hu
  have hη_le_q : ‖η‖ ≤ q := by
    rw [← sqrt_sq (norm_nonneg η)]; exact sqrt_le_sqrt (by linarith)
  have hcs : ⟪parallelPart u, η⟫_ℝ ≤ ‖parallelPart u‖ * q :=
    (real_inner_le_norm (parallelPart u) η).trans
      (mul_le_mul_of_nonneg_left hη_le_q (norm_nonneg _))
  have hexp_le : z * (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * q) ≤
      |verticalPart u| - α * (z * q) := by
    have hv_abs : -verticalPart u = |verticalPart u| := (abs_of_neg hu).symm
    have h1 : z * (-verticalPart u) ≤ |verticalPart u| := by
      rw [hv_abs]; nlinarith [abs_pos.mpr hu.ne]
    have h2 : α * q ≤ ‖u‖ * q - ⟪parallelPart u, η⟫_ℝ := by
      dsimp [α]; linarith
    have h3 : z * (α * q) ≤ z * (‖u‖ * q - ⟪parallelPart u, η⟫_ℝ) :=
      mul_le_mul_of_nonneg_left h2 hx0.le
    linarith
  have ht_nn : 0 ≤ z * q := mul_nonneg hx0.le (sqrt_nonneg _)
  have hprod_le : Real.exp (-α * (z * q)) * (1 + z * ‖u‖ * q) ≤ 1 + ‖u‖ / α := by
    have hexp_pos : 0 < Real.exp (α * (z * q)) := Real.exp_pos _
    have h1_exp : 1 + α * (z * q) ≤ Real.exp (α * (z * q)) := by
      linarith [Real.add_one_le_exp (α * (z * q))]
    rw [show -α * (z * q) = -(α * (z * q)) by ring, Real.exp_neg, inv_mul_eq_div,
      div_le_iff₀ hexp_pos]
    have hstep : 1 + z * ‖u‖ * q ≤ (1 + ‖u‖ / α) * (1 + α * (z * q)) := by
      have hmul : (‖u‖ / α) * (α * (z * q)) = z * ‖u‖ * q := by field_simp [hα.ne']
      have hnonneg : 0 ≤ ‖u‖ / α := div_nonneg (norm_nonneg u) hα.le
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_left h1_exp (by positivity))
  have hc_nn : 0 ≤ centralCauchyPDF 2 1 η := by rw [centralCauchyPDF_def]; positivity
  calc centralCauchyPDF 2 1 η *
        Real.exp (z * (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * q)) * (1 + z * ‖u‖ * q)
      ≤ centralCauchyPDF 2 1 η *
          Real.exp (|verticalPart u| - α * (z * q)) * (1 + z * ‖u‖ * q) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hc_nn) (by positivity)
    _ = centralCauchyPDF 2 1 η * Real.exp |verticalPart u| *
          (Real.exp (-α * (z * q)) * (1 + z * ‖u‖ * q)) := by
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    _ ≤ centralCauchyPDF 2 1 η * Real.exp |verticalPart u| * (1 + ‖u‖ / α) :=
          mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hc_nn (Real.exp_pos _).le)
    _ = (Real.exp |verticalPart u| * (1 + ‖u‖ / α)) * centralCauchyPDF 2 1 η := by ring

/-- **Concrete 3D Half-Space Elliptic Dirichlet BVP Theorem**: when `verticalPart v < 0` and
`σ₀ ≠ 0`, for every smooth compactly supported function `g ∈ C^∞_c(ℝ³)`, the Poisson-Green
extension `driftDiffusionGreen3DPoissonExt (normalizedDrift v σ₀) g` is `C²` on
`channelHalfSpace 2`, uniformly bounded on `closure (channelHalfSpace 2)`, and solves
`SolvesEllipticDirichletBVP (channelHalfSpace 2) v σ₀ g ϕ`. -/
theorem solvesEllipticDirichletBVP_driftDiffusionGreen3DPoissonExt
    {v : EuclideanSpace ℝ (Fin 3)} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_cs : HasCompactSupport g) :
    let u := normalizedDrift v σ₀
    let ϕ := driftDiffusionGreen3DPoissonExt u g
    ContDiffOn ℝ 2 ϕ (channelHalfSpace 2) ∧
      (∃ M : ℝ, ∀ z ∈ closure (channelHalfSpace 2), ‖ϕ z‖ ≤ M) ∧
      SolvesEllipticDirichletBVP (channelHalfSpace 2) v σ₀ g ϕ := by
  let u := normalizedDrift v σ₀
  let ϕ := driftDiffusionGreen3DPoissonExt u g
  have hv_cont : Continuous (verticalPart : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    rw [← coe_verticalPartCLM 2]
    exact (verticalPartCLM 2).continuous
  have hp_cont : Continuous
      (parallelPart : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) := by
    rw [← coe_parallelPartCLM 2]
    exact (parallelPartCLM 2).continuous
  have hj0_cont : Continuous (fun yPar : EuclideanSpace ℝ (Fin 2) ↦ joinAmbient yPar 0) := by
    rw [← coe_joinAmbientZeroCLM 2]
    exact (joinAmbientZeroCLM 2).continuous
  have hu : verticalPart u < 0 := by
    rw [verticalPart_apply, normalizedDrift_apply, ← verticalPart_apply]
    exact div_neg_of_neg_of_pos hv (sq_pos_of_ne_zero hσ₀)
  obtain ⟨hϕ_cd, hϕ_pde⟩ := contDiffOn_and_pde_green3DIntegral v hσ₀ hg_cd hg_cs
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun yPar ↦ g (joinAmbient yPar 0)
  have hg₀_cont : Continuous g₀ := hg_cd.continuous.comp hj0_cont
  have hg₀_cs : HasCompactSupport g₀ := by
    obtain ⟨R₀, hR₀⟩ := hg_cs.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R₀ 0))
      fun yPar (hy : g (joinAmbient yPar 0) ≠ 0) ↦ ?_
    have hmem := mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport g hy))
    rw [← sqrt_sq (norm_nonneg (joinAmbient yPar 0)), norm_sq_joinAmbient, zero_pow two_ne_zero,
      add_zero, sqrt_sq (norm_nonneg yPar)] at hmem
    exact mem_closedBall_zero_iff.mpr (hmem.trans (le_max_left R₀ 0))
  obtain ⟨Cg0, hCg0⟩ := hg_cd.continuous.bounded_above_of_compact_support hg_cs
  let Cg : ℝ := max Cg0 0
  have hCg_nn : 0 ≤ Cg := le_max_right Cg0 0
  have hCg (z : EuclideanSpace ℝ (Fin 3)) : ‖g z‖ ≤ Cg := (hCg0 z).trans (le_max_left Cg0 0)
  obtain ⟨hcau_int, hcau_one⟩ := integrable_and_integral_centralCauchyPDF_two_one
  let C_near : ℝ := Cg * (Real.exp |verticalPart u| * (1 + ‖u‖ / (‖u‖ - ‖parallelPart u‖)))
  have hg₀_abs_int : Integrable (fun yPar ↦ ‖g₀ yPar‖) volume :=
    hg₀_cont.norm.integrable_of_hasCompactSupport hg₀_cs.norm
  let C_far : ℝ := ((1 + ‖u‖) / (2 * π)) * ∫ yPar, ‖g₀ yPar‖
  have hϕ_bdd_all (x : EuclideanSpace ℝ (Fin 3)) : ‖ϕ x‖ ≤ max Cg (max C_near C_far) := by
    by_cases hx0 : 0 < verticalPart x
    · by_cases hx1 : verticalPart x ≤ 1
      · refine le_trans ?_ ((le_max_left C_near C_far).trans (le_max_right Cg _))
        dsimp only [ϕ]
        rw [driftDiffusionGreen3DPoissonExt_def]
        simp only [hx0, ↓reduceIte]
        rw [integral_green3D_eq_rescaled u g₀ hx0]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_int : Integrable (fun η ↦ C_near * centralCauchyPDF 2 1 η) volume :=
          hcau_int.const_mul C_near
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_int
          (ae_of_all _ fun η ↦ ?_)).trans ?_
        · dsimp only
          have hker_nn : 0 ≤ centralCauchyPDF 2 1 η *
              Real.exp (verticalPart x *
                (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))) *
              (1 + verticalPart x * ‖u‖ * √(‖η‖ ^ 2 + 1)) :=
            mul_nonneg (mul_nonneg (by rw [centralCauchyPDF_def]; positivity)
              (Real.exp_pos _).le) (by positivity)
          rw [norm_mul, Real.norm_of_nonneg hker_nn]
          calc _ ≤ ((Real.exp |verticalPart u| * (1 + ‖u‖ / (‖u‖ - ‖parallelPart u‖))) *
                centralCauchyPDF 2 1 η) * Cg :=
                mul_le_mul (rescaled_kernel_le_cauchy_of_le_one hu hx0 hx1 η)
                  (hCg (joinAmbient _ 0)) (norm_nonneg _) (by
                    have hα := norm_parallelPart_lt_norm_of_verticalPart_neg hu
                    have hc : 0 ≤ centralCauchyPDF 2 1 η := by
                      rw [centralCauchyPDF_def]; positivity
                    positivity)
            _ = C_near * centralCauchyPDF 2 1 η := by dsimp [C_near]; ring
        · rw [integral_const_mul, hcau_one, mul_one]
      · push Not at hx1
        refine le_trans ?_ ((le_max_right C_near C_far).trans (le_max_right Cg _))
        dsimp only [ϕ]
        rw [driftDiffusionGreen3DPoissonExt_def]
        simp only [hx0, ↓reduceIte]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hg₀_abs_int.const_mul ((1 + ‖u‖) / (2 * π))) (ae_of_all _ fun yPar ↦ ?_)).trans ?_
        · dsimp only
          rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _),
            abs_greenNormalDeriv_eq_green3DKernelFormula u hx0 yPar, green3DKernelFormula_apply]
          set r := ‖joinAmbient yPar 0 - x‖
          have hz_le_r : verticalPart x ≤ r := by
            have hsub : verticalPart (joinAmbient yPar 0 - x) = -verticalPart x := by
              rw [verticalPart_apply, PiLp.sub_apply, ← verticalPart_apply, ← verticalPart_apply,
                verticalPart_joinAmbient, zero_sub]
            have habs : |verticalPart (joinAmbient yPar 0 - x)| ≤ r := by
              simpa [verticalPart_apply, Real.norm_eq_abs] using
                PiLp.norm_apply_le (joinAmbient yPar 0 - x) (Fin.last 2)
            rw [hsub, abs_neg, abs_of_pos hx0] at habs; exact habs
          have hr1 : 1 ≤ r := hx1.le.trans hz_le_r
          have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
          have hexp_le1 : Real.exp ⟪u, joinAmbient yPar 0 - x⟫_ℝ * Real.exp (-‖u‖ * r) ≤ 1 := by
            rw [← Real.exp_add, ← Real.exp_zero]
            refine Real.exp_le_exp.mpr ?_
            linarith [real_inner_le_norm u (joinAmbient yPar 0 - x)]
          have hrat_le : (verticalPart x / (2 * π)) * ((1 + ‖u‖ * r) / r ^ 3) ≤
              (1 + ‖u‖) / (2 * π) := by
            have hnum : verticalPart x * (1 + ‖u‖ * r) ≤ (1 + ‖u‖) * r ^ 3 := by
              have h1r : 1 + ‖u‖ * r ≤ (1 + ‖u‖) * r := by nlinarith [norm_nonneg u]
              have hr2 : r ^ 2 ≤ r ^ 3 := by nlinarith
              calc verticalPart x * (1 + ‖u‖ * r) ≤ r * ((1 + ‖u‖) * r) :=
                    mul_le_mul hz_le_r h1r (by positivity) hr_pos.le
                _ = (1 + ‖u‖) * r ^ 2 := by ring
                _ ≤ (1 + ‖u‖) * r ^ 3 := mul_le_mul_of_nonneg_left hr2 (by positivity)
            rw [div_mul_div_comm, div_le_iff₀ (mul_pos two_pi_pos (pow_pos hr_pos 3))]
            calc verticalPart x * (1 + ‖u‖ * r) ≤ (1 + ‖u‖) * r ^ 3 := hnum
              _ = (1 + ‖u‖) / (2 * π) * (2 * π * r ^ 3) := by field_simp [pi_ne_zero]
          have hker_le : verticalPart x / (2 * π) * Real.exp ⟪u, joinAmbient yPar 0 - x⟫_ℝ *
              Real.exp (-‖u‖ * r) * ((1 + ‖u‖ * r) / r ^ 3) ≤ (1 + ‖u‖) / (2 * π) := by
            calc verticalPart x / (2 * π) * Real.exp ⟪u, joinAmbient yPar 0 - x⟫_ℝ *
                  Real.exp (-‖u‖ * r) * ((1 + ‖u‖ * r) / r ^ 3)
                = (Real.exp ⟪u, joinAmbient yPar 0 - x⟫_ℝ * Real.exp (-‖u‖ * r)) *
                    ((verticalPart x / (2 * π)) * ((1 + ‖u‖ * r) / r ^ 3)) := by ring
              _ ≤ 1 * ((1 + ‖u‖) / (2 * π)) :=
                    mul_le_mul hexp_le1 hrat_le (by positivity) zero_le_one
              _ = (1 + ‖u‖) / (2 * π) := one_mul _
          exact mul_le_mul_of_nonneg_right hker_le (norm_nonneg (g₀ yPar))
        · rw [integral_const_mul]
    · dsimp only [ϕ]
      rw [driftDiffusionGreen3DPoissonExt_def]
      simp only [hx0, ↓reduceIte]
      exact (hCg x).trans (le_max_left Cg _)
  have hϕ_cont : ContinuousOn ϕ (closure (channelHalfSpace 2)) := by
    set S := closure (channelHalfSpace 2)
    set U := channelHalfSpace 2
    intro y₀ hy₀
    by_cases hyU : y₀ ∈ U
    · exact ((hϕ_cd.continuousOn.continuousAt
        ((isOpen_channelHalfSpace 2).mem_nhds hyU)).continuousWithinAt)
    · have hSU : S = U ∪ (S \ U) := (union_sdiff_cancel subset_closure).symm
      have hϕ_y0 : ϕ y₀ = g y₀ := by
        dsimp only [ϕ]
        rw [driftDiffusionGreen3DPoissonExt_def]
        exact ite_eq_right_iff.mpr fun (h : 0 < verticalPart y₀) ↦ absurd (show y₀ ∈ U from h) hyU
      have hv_y0 : verticalPart y₀ = 0 := by
        have hge : 0 ≤ verticalPart y₀ :=
          closure_minimal (fun (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ U) ↦
              (hz : 0 < verticalPart z).le)
            (isClosed_le continuous_const hv_cont) hy₀
        have hle : verticalPart y₀ ≤ 0 := not_lt.mp hyU
        linarith
      have hy0_join : joinAmbient (parallelPart y₀) 0 = y₀ := by
        conv_rhs => rw [← joinAmbient_parallelPart_verticalPart y₀, hv_y0]
      rw [ContinuousWithinAt, hϕ_y0, hSU, nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · have hev_U : ∀ᶠ x in 𝓝[U] y₀,
            ϕ x = ∫ η : EuclideanSpace ℝ (Fin 2),
              centralCauchyPDF 2 1 η *
                Real.exp (verticalPart x *
                  (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))) *
                (1 + verticalPart x * ‖u‖ * √(‖η‖ ^ 2 + 1)) *
                g₀ (parallelPart x + verticalPart x • η) := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < verticalPart x)
          dsimp only [ϕ]
          rw [driftDiffusionGreen3DPoissonExt_def]
          simp only [hx, ↓reduceIte]
          exact integral_green3D_eq_rescaled u g₀ hx
        have hlim_g0 : g y₀ = ∫ η : EuclideanSpace ℝ (Fin 2), centralCauchyPDF 2 1 η * g y₀ := by
          rw [integral_mul_const, hcau_one, one_mul]
        rw [tendsto_congr' hev_U, hlim_g0]
        refine tendsto_integral_filter_of_dominated_convergence
          (fun η ↦ C_near * centralCauchyPDF 2 1 η) ?_ ?_
          (hcau_int.const_mul C_near) ?_
        · refine Eventually.of_forall fun x ↦ ?_
          refine Continuous.aestronglyMeasurable ?_
          have hq_cont : Continuous (fun η : EuclideanSpace ℝ (Fin 2) ↦ √(‖η‖ ^ 2 + 1)) :=
            continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)
          have hcau_cont : Continuous (centralCauchyPDF 2 1) := by
            have heq : centralCauchyPDF 2 1 =
                fun η ↦ (Real.Gamma ((2 + (1 : ℝ)) / 2) / π ^ ((2 + (1 : ℝ)) / 2)) *
                  (1 / (‖η‖ ^ 2 + 1 ^ 2) ^ ((2 + (1 : ℝ)) / 2)) :=
              funext fun η ↦ by rw [centralCauchyPDF_def]; push_cast; rfl
            rw [heq]
            exact continuous_const.mul (continuous_const.div
              (((continuous_norm.pow 2).add continuous_const).rpow_const
                fun _ ↦ Or.inl (by positivity : (0 : ℝ) < _ ^ 2 + 1 ^ 2).ne')
              fun _ ↦ (rpow_pos_of_pos (by positivity) _).ne')
          exact ((hcau_cont.mul (Real.continuous_exp.comp
            (continuous_const.mul (((innerSL ℝ (parallelPart u)).continuous.sub
              continuous_const).sub (continuous_const.mul hq_cont))))).mul
            (continuous_const.add (continuous_const.mul hq_cont))).mul
            (hg₀_cont.comp (continuous_const.add (continuous_id.const_smul (verticalPart x))))
        · have hv_lt1 : ∀ᶠ x in 𝓝[U] y₀, verticalPart x < 1 := by
            have ht : Tendsto verticalPart (𝓝[U] y₀) (𝓝 0) :=
              hv_y0 ▸ (hv_cont.tendsto y₀).mono_left nhdsWithin_le_nhds
            exact ht.eventually (gt_mem_nhds zero_lt_one)
          filter_upwards [self_mem_nhdsWithin, hv_lt1] with x (hx0 : 0 < verticalPart x) hx1
          refine ae_of_all _ fun η ↦ ?_
          have hker_nn : 0 ≤ centralCauchyPDF 2 1 η *
              Real.exp (verticalPart x *
                (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))) *
              (1 + verticalPart x * ‖u‖ * √(‖η‖ ^ 2 + 1)) :=
            mul_nonneg (mul_nonneg (by rw [centralCauchyPDF_def]; positivity)
              (Real.exp_pos _).le) (by positivity)
          rw [norm_mul, Real.norm_of_nonneg hker_nn]
          calc _ ≤ ((Real.exp |verticalPart u| * (1 + ‖u‖ / (‖u‖ - ‖parallelPart u‖))) *
                centralCauchyPDF 2 1 η) * Cg :=
                mul_le_mul (rescaled_kernel_le_cauchy_of_le_one hu hx0 hx1.le η)
                  (hCg (joinAmbient _ 0)) (norm_nonneg _) (by
                    have hα := norm_parallelPart_lt_norm_of_verticalPart_neg hu
                    have hc : 0 ≤ centralCauchyPDF 2 1 η := by
                      rw [centralCauchyPDF_def]; positivity
                    positivity)
            _ = C_near * centralCauchyPDF 2 1 η := by dsimp [C_near]; ring
        · refine ae_of_all _ fun η ↦ ?_
          have hv_tend : Tendsto verticalPart (𝓝[U] y₀) (𝓝 0) :=
            hv_y0 ▸ (hv_cont.tendsto y₀).mono_left nhdsWithin_le_nhds
          have hp_tend : Tendsto parallelPart (𝓝[U] y₀) (𝓝 (parallelPart y₀)) :=
            (hp_cont.tendsto y₀).mono_left nhdsWithin_le_nhds
          have hexp_tend : Tendsto (fun x ↦ Real.exp (verticalPart x *
              (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))))
              (𝓝[U] y₀) (𝓝 1) := by
            have hc := hv_tend.mul_const
              (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))
            rw [zero_mul] at hc
            have hcomp : Tendsto (fun x ↦ Real.exp (verticalPart x *
                (⟪parallelPart u, η⟫_ℝ - verticalPart u - ‖u‖ * √(‖η‖ ^ 2 + 1))))
                (𝓝[U] y₀) (𝓝 (Real.exp 0)) :=
              (Real.continuous_exp.tendsto 0).comp hc
            rw [Real.exp_zero] at hcomp
            exact hcomp
          have hlin_tend : Tendsto (fun x ↦ 1 + verticalPart x * ‖u‖ * √(‖η‖ ^ 2 + 1))
              (𝓝[U] y₀) (𝓝 1) := by
            simpa using tendsto_const_nhds.add ((hv_tend.mul_const ‖u‖).mul_const _)
          have hg0_tend : Tendsto (fun x ↦ g₀ (parallelPart x + verticalPart x • η))
              (𝓝[U] y₀) (𝓝 (g y₀)) := by
            have harg : Tendsto (fun x ↦ parallelPart x + verticalPart x • η)
                (𝓝[U] y₀) (𝓝 (parallelPart y₀)) := by
              simpa using hp_tend.add (hv_tend.smul_const η)
            have hg0_val : g₀ (parallelPart y₀) = g y₀ := by simp [g₀, hy0_join]
            exact hg0_val ▸ (hg₀_cont.tendsto (parallelPart y₀)).comp harg
          simpa using ((tendsto_const_nhds.mul hexp_tend).mul hlin_tend).mul hg0_tend
      · refine ((hg_cd.continuous.tendsto y₀).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        dsimp only [ϕ]
        rw [driftDiffusionGreen3DPoissonExt_def]
        exact (ite_eq_right_iff.mpr fun (h : 0 < verticalPart x) ↦
          absurd (show x ∈ U from h) hx.2).symm
  have hϕ_bdry : ∀ y ∈ frontier (channelHalfSpace 2), ϕ y = g y := fun y hy ↦ by
    have hnot : ¬ (0 < verticalPart y) := by
      rw [(isOpen_channelHalfSpace 2).frontier_eq] at hy
      exact hy.2
    dsimp only [ϕ]
    rw [driftDiffusionGreen3DPoissonExt_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  refine ⟨hϕ_cd, ⟨max Cg (max C_near C_far), fun z _ ↦ hϕ_bdd_all z⟩,
    ⟨hϕ_cont, hϕ_pde, hϕ_bdry⟩⟩

/-- **Concrete End-to-End Instantiation of `fapDensity_eq_abs_greenNormalDeriv` on
`driftDiffusionGreen3D`**: recovers `fapDensity 2 (v / σ₀²) lam (yPar - xPar) =
|∂(driftDiffusionGreen3D (v / σ₀²))/∂n_y|` on `channelHalfSpace 2` directly by feeding
`solvesEllipticDirichletBVP_driftDiffusionGreen3DPoissonExt` and
`isIndepBrownian_piGluedWienerProcess (Fin 3)` into `fapDensity_eq_abs_greenNormalDeriv`. -/
theorem fapDensity_two_eq_abs_greenNormalDeriv_via_bvp
    (xPar : EuclideanSpace ℝ (Fin 2)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    (yPar : EuclideanSpace ℝ (Fin 2)) :
    fapDensity 2 (normalizedDrift v σ₀) lam (yPar - xPar) =
      |greenNormalDeriv (driftDiffusionGreen3D (normalizedDrift v σ₀))
        (fun _ ↦ halfSpaceOutwardNormal 2) (joinAmbient xPar lam) (joinAmbient yPar 0)| := by
  let u := normalizedDrift v σ₀
  have hK_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
        (joinAmbient xPar lam) (joinAmbient z 0)|) := by
    have hx_mem : joinAmbient xPar lam ∈ channelHalfSpace 2 := by
      change 0 < verticalPart (joinAmbient xPar lam); simp [hlam]
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
          (joinAmbient xPar lam) (joinAmbient z 0)|) =
        fun z ↦ green3DKernelFormula u (joinAmbient xPar lam, z) :=
      funext fun z ↦ abs_greenNormalDeriv_eq_green3DKernelFormula u hx_mem z
    rw [heq]
    exact (contDiffOn_green3DKernelFormula u).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun z ↦ ⟨hx_mem, mem_univ z⟩
  refine fapDensity_eq_abs_greenNormalDeriv (isIndepBrownian_piGluedWienerProcess (Fin 3))
    xPar hlam hv hσ₀ hK_cont (fun g hg_cd hg_cs ↦ ?_) yPar
  obtain ⟨hcd, hbdd, hbvp⟩ :=
    solvesEllipticDirichletBVP_driftDiffusionGreen3DPoissonExt hv hσ₀ hg_cd hg_cs
  refine ⟨driftDiffusionGreen3DPoissonExt u g, hcd, hbdd, hbvp, ?_⟩
  rw [driftDiffusionGreen3DPoissonExt_def]
  have hx_mem : 0 < verticalPart (joinAmbient xPar lam) := by simp [hlam]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h

end ConcreteHalfSpace3DGreenBVP

end Papers.arxiv_2306_08353
end
