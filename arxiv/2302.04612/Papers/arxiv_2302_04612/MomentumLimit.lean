module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import PaperLib.Analysis.PDE.PhaseField.Concentration
public import Papers.arxiv_2302_04612.InnerExpansions
public import Papers.arxiv_2302_04612.Model

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Outer Bulk Navier–Stokes and Inner Momentum Balance Sharp-Interface Limits

Formalization under standard Lean axioms of Sections 4.2.1–4.2.2 of Nöldner–Burger–Garcke
(`arXiv:2302.04612v1`), covering reusable tubular compactness and interfacial kernel concentration
lemmas, the outer-region bulk incompressible Navier–Stokes limit, the inner-region velocity
no-jump bridge, the variational Cauchy stress-jump left-hand side limit, and the right-hand side
tubular localization and active-linker variational rewrites.

## Main declarations

- **Tubular compactness and interfacial kernel concentration**:
  `closedTube_subset_openTube_of_lt`, `isCompact_closedTube_of_lt`,
  `integrableOn_interfacial_kernel_tube`, `tendsto_interfacial_kernel_tube`.
- **Outer-region bulk Navier–Stokes**: `purePhase_vanishing_on_open`,
  `momentumForces_eq_zero_of_purePhase`, `isSharpBulkNavierStokes_of_purePhase`,
  `isSharpBulkNavierStokes_of_outerLimit`.
- **Inner-region velocity continuity, stress jump, and variational RHS**:
  `hasNoVelocityJump_of_inner_matching`, `sharpStressJump`, `sharpStressJump_def`,
  `tendsto_cauchyStress_normalRay_sub_eq_sharpStressJump`,
  `matVecMul_ambientJacobianMat_comp_interfacialCoord_normal`,
  `matVecMul_transpose_ambientJacobianMat_comp_interfacialCoord_normal`,
  `cauchyStress_normal_decomp`, `innerStressLHS_coarea_eq`, `innerStress_fiber_ftc`,
  `tendsto_inner_stress_lhs_tube`, `inner_momentumRHS_eq`, `integral_inner_momentumRHS_eq_tubes`,
  `integral_inner_momentumForceG_eq_deriv_couplingIntMembr`,
  `integral_inner_momentumForceH_eq_gradient_couplingIntMembr`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`), Section 4.2.1–4.2.2
(L5765–6316):
- Section 4.2.1 (`\subsubsection{Outer region}`, L5766–5795): `purePhase_vanishing_on_open`,
  `momentumForces_eq_zero_of_purePhase`, `isSharpBulkNavierStokes_of_purePhase`,
  `isSharpBulkNavierStokes_of_outerLimit`.
- Section 4.2.2 (`\subsubsection{Inner region}`, L5796–6316):
  - Velocity matching (L5797–5802): `hasNoVelocityJump_of_inner_matching`.
  - Inner stress-jump LHS (L5870–6198, labels `...:momentum balance:lhs integrated`,
    `...:matching normal deriv velocity`, `...:recov interfacial jump stress tensor`):
    `sharpStressJump`, `matVecMul_ambientJacobianMat_comp_interfacialCoord_normal`,
    `matVecMul_transpose_ambientJacobianMat_comp_interfacialCoord_normal`,
    `cauchyStress_normal_decomp`, `innerStressLHS_coarea_eq`, `innerStress_fiber_ftc`,
    `tendsto_inner_stress_lhs_tube`.
  - Variational RHS `\label{equ:formal asymptotics:singular limit:navier-stokes right hand side}`
    and coupling rewrites (L6202–6306): `inner_momentumRHS_eq`,
    `integral_inner_momentumRHS_eq_tubes`,
    `integral_inner_momentumForceG_eq_deriv_couplingIntMembr`,
    `integral_inner_momentumForceH_eq_gradient_couplingIntMembr`.

## Formalization notes

- In Section 4.2.2 (L5817–5833, L5890–5904, L5969–5982, and L6163–6177), the intermediate displays
  for $-\mathrm{div}\,\mathbb{T}(\eta, v, p)$ write $+$ instead of $-$ on the two transposed
  Jacobian normal terms and omit the scalar viscosity $\eta$ on the second term, before restoring
  the minus sign and $\eta$ in the limit display (L6186–6192); at L5960 the surface domain is
  written $\Gamma_{\varepsilon z} \cup \Sigma_{\varepsilon z}$ after integrating out $z$. Here
  `innerStressLHS_coarea_eq` and `tendsto_inner_stress_lhs_tube` pull back to $\{d = 0\}$ with the
  exact Weingarten shift determinant and retain the consistent
  $-\eta(\nabla v + (\nabla v)^\top) + p I$ sign convention throughout.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Analytical, geometric, and interfacial kernel concentration helpers -/

section TubularConcentrationHelpers

private lemma euclideanDiv_congr_nhds {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i :=
      Eventually.mono h fun y hy ↦ congrArg (fun v ↦ v i) hy
    rw [hi.fderiv_eq]

private lemma euclideanLaplacian_congr_nhds {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) :
    euclideanLaplacian f x = euclideanLaplacian g x := by
  rw [euclideanLaplacian_def, euclideanLaplacian_def]
  refine euclideanDiv_congr_nhds ?_
  obtain ⟨V, hVs, hVo, hxV⟩ := eventually_nhds_iff.mp h
  exact eventually_of_mem (hVo.mem_nhds hxV) fun y hy ↦
    Filter.EventuallyEq.gradient_eq (Filter.eventually_of_mem (hVo.mem_nhds hy) hVs)

/-- Inclusion of `closedTube d δ` into a strictly wider `openTube d δ₀` when $\delta < \delta_0$. -/
theorem closedTube_subset_openTube_of_lt {d : E3 → ℝ} {δ δ₀ : ℝ} (hlt : δ < δ₀) :
    closedTube d δ ⊆ openTube d δ₀ := fun _ hx ↦
  mem_openTube_iff.mpr (lt_of_le_of_lt (mem_closedTube_iff.mp hx) hlt)

/-- Compactness of `closedTube d δ` around a compact zero level set $\{d = 0\}$ inside a wider
$C^2$ eikonal tube `openTube d δ₀` ($\delta < \delta_0$). -/
theorem isCompact_closedTube_of_lt {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0)) :
    IsCompact (closedTube d δ) := by
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedTube hcont δ) ?_
  rw [isBounded_iff_forall_norm_le]; refine ⟨R₀ + |δ|, fun x hx ↦ ?_⟩
  have hx₀ := closedTube_subset_openTube_of_lt hδ₀ hx
  have hcp := closestPointMap_mem_levelSet_zero hcont hC2 heik hx₀
  have hnorm_gd : ‖gradient d x‖ = 1 := heik.2 x hx₀
  have hx_eq : x = closestPointMap d x + d x • gradient d x := by rw [closestPointMap_def]; abel
  calc ‖x‖ = ‖closestPointMap d x + d x • gradient d x‖ := congrArg norm hx_eq
    _ ≤ ‖closestPointMap d x‖ + ‖d x • gradient d x‖ := norm_add_le _ _
    _ = ‖closestPointMap d x‖ + |d x| * 1 := by rw [norm_smul, Real.norm_eq_abs, hnorm_gd]
    _ ≤ R₀ + |δ| := by linarith [hR₀ _ hcp, (mem_closedTube_iff.mp hx).trans (le_abs_self δ)]

/-- Tubular integrability of an interfacial profile pairing
$x \mapsto \langle K(P_d(x), d(x)/\varepsilon), f_\varepsilon(x)\rangle$ when $\|K(y, z)\| \le p(z)$
for an integrable profile $p$ and $f_\varepsilon$ is bounded and continuous on `openTube d δ`. -/
theorem integrableOn_interfacial_kernel_tube
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {K : E3 × ℝ → V} (hK_cont : ContinuousOn K (openTube d δ₀ ×ˢ univ))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    (hK_le : ∀ y ∈ levelSet d 0, ∀ z : ℝ, ‖K (y, z)‖ ≤ p z)
    {f_ε : ℝ → E3 → V} (hf_cont : ∀ ε > 0, ContinuousOn (f_ε ε) (openTube d δ))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ε > 0, ∀ x ∈ openTube d δ, ‖f_ε ε x‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x ↦ ⟪K (closestPointMap d x, d x / ε), f_ε ε x⟫) (openTube d δ) := by
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hC2δ := hC2.mono hsub₀; have heikδ := heik.mono hsub₀
  have hUδ := isOpen_openTube hcont δ; have hU₀ := isOpen_openTube hcont δ₀
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  have hg_cont : ContinuousOn (fun x ↦ ⟪K (closestPointMap d x, d x / ε), f_ε ε x⟫)
      (openTube d δ) :=
    (hK_cont.comp (((contDiffOn_closestPointMap (n := 1) hU₀ hC2).continuousOn.mono hsub₀).prodMk
      (hcont.continuousOn.div_const ε)) fun x hx ↦
      ⟨hsub₀ (hS_sub (closestPointMap_mem_levelSet_zero hcont hC2δ heikδ hx)), trivial⟩).inner
      (hf_cont ε hε)
  refine (integrableOn_concentration_tube hδ hcont hC2δ heikδ hcomp
    (continuous_abs.measurable.comp hp_meas) hp_int.norm (f := fun _ ↦ M) continuousOn_const
    (fun _ _ ↦ by rw [abs_of_nonneg hM0]) hε).mono' (hg_cont.aestronglyMeasurable hUδ.measurableSet)
    ((ae_restrict_mem hUδ.measurableSet).mono fun x hx ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul
        ((hK_le _ (closestPointMap_mem_levelSet_zero hcont hC2δ heikδ hx) _).trans
          (le_abs_self _)) (hM ε hε x hx) (norm_nonneg _) (abs_nonneg _)))

/-- Sharp-interface concentration limit for general vector-valued interfacial kernels
$K(P_d(x), d(x)/\varepsilon)$ paired against $f_\varepsilon(x)$ on `openTube d δ` as
$\varepsilon \to 0^+$. -/
theorem tendsto_interfacial_kernel_tube
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {K : E3 × ℝ → V} (hK_cont : ContinuousOn K (openTube d δ₀ ×ˢ univ))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    (hK_le : ∀ y ∈ levelSet d 0, ∀ z : ℝ, ‖K (y, z)‖ ≤ p z)
    {f_ε : ℝ → E3 → V} {f : E3 → V}
    (hf_cont : ∀ ε > 0, ContinuousOn (f_ε ε) (openTube d δ))
    (hf_bdd : ∃ M ≥ 0, ∀ ε > 0, ∀ x ∈ openTube d δ, ‖f_ε ε x‖ ≤ M)
    (hf_lim : ∀ y ∈ levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (f y))) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ x in openTube d δ, ⟪K (closestPointMap d x, d x / ε), f_ε ε x⟫)
      (𝓝[>] 0) (𝓝 (∫ y in levelSet d 0, ⟪∫ z : ℝ, K (y, z), f y⟫ ∂μHE[2])) := by
  obtain ⟨M, hM0, hM⟩ := hf_bdd
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hC2δ := hC2.mono hsub₀; have heikδ := heik.mono hsub₀
  have hUδ := isOpen_openTube hcont δ; have hU₀ := isOpen_openTube hcont δ₀
  have hS_closed := isClosed_levelSet hcont 0
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  have hfinS := levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2δ heikδ hcomp
  obtain ⟨C_J, hCJ0, hCJ⟩ := exists_bound_shiftDet hδ hcont hC2δ hcomp
  let g_ε : ℝ → E3 → ℝ := fun ε x ↦ ⟪K (closestPointMap d x, d x / ε), f_ε ε x⟫
  have hg_int (ε : ℝ) (hε : 0 < ε) : IntegrableOn (g_ε ε) (openTube d δ) :=
    integrableOn_interfacial_kernel_tube hδ hδ₀ hcont hC2 heik hcomp hK_cont hp_meas hp_int hK_le
      hf_cont hM0 hM hε
  let G : ℝ → ℝ → ℝ := fun ε z ↦ (Ioo (-(δ / ε)) (δ / ε)).indicator
    (fun z ↦ ∫ y in levelSet d 0,
      (1 - (ε * z) * extMeanCurv d y + (ε * z) ^ 2 * extGaussCurv d y) *
        ⟪K (y, z), f_ε ε (levelShiftMap d (ε * z) y)⟫ ∂μHE[2]) z
  have hiff {ε z : ℝ} (hε : 0 < ε) : ε * z ∈ Ioo (-δ) δ ↔ z ∈ Ioo (-(δ / ε)) (δ / ε) := by
    rw [mem_Ioo, mem_Ioo, ← neg_div, div_lt_iff₀' hε, lt_div_iff₀' hε]
  have hEq (ε : ℝ) (hε : 0 < ε) : G ε = fun z ↦ (Ioo (-δ) δ).indicator
      (fun r ↦ ∫ x in openTube d δ ∩ levelSet d r, g_ε ε x ∂μHE[2]) (ε * z) := funext fun z ↦ by
    dsimp only [G]
    by_cases hz : z ∈ Ioo (-(δ / ε)) (δ / ε)
    · rw [indicator_of_mem hz, indicator_of_mem ((hiff hε).mpr hz)]
      have hεz : |ε * z| < δ := abs_lt.mpr ((hiff hε).mpr hz)
      rw [inter_eq_right.mpr (levelSet_subset_openTube hεz),
        integral_levelSet_eq_integral_levelSet_zero_mul_shiftDet hcont hC2δ heikδ hcomp hεz]
      refine setIntegral_congr_fun hS_closed.measurableSet fun y hy ↦ ?_
      have hlev := levelShiftMap_mem_levelSet hcont hC2δ heikδ hεz hy
      have hcp : closestPointMap d (levelShiftMap d (ε * z) y) = y := by
        rw [closestPointMap_eq_levelRetractMap_of_mem_levelSet hlev]
        exact levelRetractMap_levelShiftMap hcont hC2δ heikδ hεz hy
      dsimp only [g_ε]; rw [hcp, mem_levelSet_iff.mp hlev, mul_div_cancel_left₀ z hε.ne']
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt (hiff hε).mp hz)]
  have hG_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G ε) volume :=
    eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      rw [hEq ε hε]
      exact ((integrable_comp_smul_iff volume _ hε.ne').mpr ((integrable_indicator_iff
        measurableSet_Ioo).mpr (integrableOn_levelSet_integral heikδ hUδ.measurableSet Subset.rfl
        (hg_int ε hε)))).aestronglyMeasurable
  have hpt_bd {ε z : ℝ} (hε : 0 < ε) (hεz : |ε * z| < δ) {y : E3} (hy : y ∈ levelSet d 0) :
      ‖(1 - ε * z * extMeanCurv d y + (ε * z) ^ 2 * extGaussCurv d y) *
          ⟪K (y, z), f_ε ε (levelShiftMap d (ε * z) y)⟫‖ ≤ |p z| * (C_J * M) := by
    have hsh := levelSet_subset_openTube hεz (levelShiftMap_mem_levelSet hcont hC2δ heikδ hεz hy)
    rw [norm_mul, Real.norm_eq_abs]
    calc |1 - ε * z * extMeanCurv d y + (ε * z) ^ 2 * extGaussCurv d y| *
          ‖⟪K (y, z), f_ε ε (levelShiftMap d (ε * z) y)⟫‖
        ≤ C_J * (|p z| * M) := mul_le_mul (hCJ (ε * z) (abs_le.mp hεz.le) y hy)
            ((norm_inner_le_norm _ _).trans (mul_le_mul ((hK_le y hy z).trans (le_abs_self _))
              (hM ε hε _ hsh) (norm_nonneg _) (abs_nonneg _))) (norm_nonneg _) hCJ0.le
      _ = |p z| * (C_J * M) := by ring
  let ν : Measure E3 := μHE[2].restrict (levelSet d 0)
  have _ : IsFiniteMeasure ν := ⟨by simpa [ν] using hfinS⟩
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ |p z| * (C_J * M) * (μHE[2] (levelSet d 0)).toReal) hG_meas
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ .of_forall fun z ↦ by
      dsimp only [G]
      by_cases hz : z ∈ Ioo (-(δ / ε)) (δ / ε)
      · rw [indicator_of_mem hz]
        exact norm_setIntegral_le_of_norm_le_const hfinS fun y hy ↦
          hpt_bd hε (abs_lt.mpr ((hiff hε).mpr hz)) hy
      · rw [indicator_of_notMem hz, norm_zero]; positivity)
    ((hp_int.norm.mul_const _).mul_const _) (.of_forall fun z ↦ by
      have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * z| < δ := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / (|z| + 1))] with ε ⟨hp, hlt⟩
        rw [abs_mul, abs_of_pos hp]
        exact (mul_le_mul_of_nonneg_left (by linarith) hp.le).trans_lt
          ((mul_lt_mul_of_pos_right hlt (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by positivity)))
      have hinner : Tendsto (fun ε ↦ ∫ y in levelSet d 0,
            (1 - (ε * z) * extMeanCurv d y + (ε * z) ^ 2 * extGaussCurv d y) *
              ⟪K (y, z), f_ε ε (levelShiftMap d (ε * z) y)⟫ ∂μHE[2])
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in levelSet d 0, ⟪K (y, z), f y⟫ ∂μHE[2])) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |p z| * (C_J * M)) ?_ ?_
          (integrable_const _) ?_
        · filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hεz
          have hgrad_c := ((contDiffOn_gradient_of_contDiffOn (n := 1) hUδ hC2δ).continuousOn).mono
            hS_sub
          have hsh_c : ContinuousOn (levelShiftMap d (ε * z)) (levelSet d 0) := by
            rw [show levelShiftMap d (ε * z) = fun y ↦ y + (ε * z) • gradient d y from
              funext (levelShiftMap_def d (ε * z))]
            exact continuousOn_id.add (hgrad_c.const_smul (ε * z))
          exact (((continuousOn_const.sub (continuousOn_const.mul
              ((continuousOn_extMeanCurv hcont hC2δ).mono hS_sub))).add
            (continuousOn_const.mul ((continuousOn_extGaussCurv hcont hC2δ).mono hS_sub))).mul
            ((hK_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
              ⟨hsub₀ (hS_sub hy), trivial⟩).inner ((hf_cont ε hε).comp hsh_c fun y hy ↦
              levelSet_subset_openTube hεz (levelShiftMap_mem_levelSet hcont hC2δ heikδ hεz hy)))
            ).aestronglyMeasurable hS_closed.measurableSet
        · filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hεz
          filter_upwards [ae_restrict_mem hS_closed.measurableSet] with y hy
          exact hpt_bd hε hεz hy
        · filter_upwards [ae_restrict_mem hS_closed.measurableSet] with y hy
          have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          have hJ_lim : Tendsto (fun ε : ℝ ↦
              1 - (ε * z) * extMeanCurv d y + (ε * z) ^ 2 * extGaussCurv d y)
              (𝓝[>] (0 : ℝ)) (𝓝 1) := by
            simpa using (tendsto_const_nhds.sub
              ((h0.mul_const z).mul_const (extMeanCurv d y))).add
              (((h0.mul_const z).pow 2).mul_const (extGaussCurv d y))
          have hsh_lim : Tendsto (fun ε : ℝ ↦ levelShiftMap d (ε * z) y) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
            rw [show (fun ε : ℝ ↦ levelShiftMap d (ε * z) y) = fun ε ↦ y + (ε * z) • gradient d y
              from funext fun ε ↦ levelShiftMap_def d (ε * z) y]
            simpa using tendsto_const_nhds.add ((h0.mul_const z).smul_const (gradient d y))
          have hprod := hJ_lim.mul ((tendsto_const_nhds (x := K (y, z))).inner
            ((hf_lim y hy).comp (tendsto_id.prodMk hsh_lim)))
          rw [one_mul] at hprod
          exact hprod.congr fun _ ↦ rfl
      refine hinner.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hεz
      dsimp only [G]; rw [indicator_of_mem ((hiff hε).mp (abs_lt.mp hεz))])
  have hf_contS : ContinuousOn f (levelSet d 0) := by
    intro y hy; rw [Metric.continuousWithinAt_iff]; intro η hη
    have hmet (z : E3) (hz : z ∈ levelSet d 0) :
        ∃ r > 0, ∀ t w, 0 < t → t < r → dist w z < r → dist (f_ε t w) (f z) < η / 2 := by
      have hz' : Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2)
          (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set E3)] (0, z)) (𝓝 (f z)) := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]; exact hf_lim z hz
      obtain ⟨r, hr, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz' (η / 2) (half_pos hη)
      refine ⟨r, hr, fun t w ht htr hwr ↦ @hb (t, w) ⟨ht, trivial⟩ ?_⟩
      rw [Prod.dist_eq, Real.dist_0_eq_abs, abs_of_pos ht]; exact max_lt htr hwr
    obtain ⟨r₁, hr₁, h₁⟩ := hmet y hy; refine ⟨r₁, hr₁, fun w hw hwy ↦ ?_⟩
    obtain ⟨r₂, hr₂, h₂⟩ := hmet w hw; set t := min r₁ r₂ / 2
    have ht : 0 < t := half_pos (lt_min hr₁ hr₂)
    calc dist (f w) (f y) ≤ dist (f w) (f_ε t w) + dist (f_ε t w) (f y) := dist_triangle _ _ _
      _ = dist (f_ε t w) (f w) + dist (f_ε t w) (f y) := by rw [dist_comm (f w)]
      _ < η / 2 + η / 2 := add_lt_add
          (h₂ t w ht ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _))
            (by simpa [dist_self] using hr₂))
          (h₁ t w ht ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)) hwy)
      _ = η := add_halves η
  have hf_leS (y : E3) (hy : y ∈ levelSet d 0) : ‖f y‖ ≤ M := le_of_tendsto
    ((continuous_norm.tendsto (f y)).comp
      ((hf_lim y hy).comp (tendsto_id.prodMk tendsto_const_nhds)))
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hM ε hε y (hS_sub hy))
  have hprod_int : Integrable (fun q : ℝ × E3 ↦ ⟪K (q.2, q.1), f q.2⟫) (volume.prod ν) := by
    have hcont_p : ContinuousOn (fun q : ℝ × E3 ↦ ⟪K (q.2, q.1), f q.2⟫) (univ ×ˢ levelSet d 0) :=
      (hK_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun _ (hq : _ ∈ univ ×ˢ levelSet d 0) ↦ ⟨hsub₀ (hS_sub hq.2), trivial⟩).inner
        (hf_contS.comp continuousOn_snd fun _ (hq : _ ∈ univ ×ˢ levelSet d 0) ↦ hq.2)
    have hae : ∀ᵐ q : ℝ × E3 ∂(volume.prod ν), q ∈ univ ×ˢ levelSet d 0 := mem_ae_iff.mpr (by
      change (volume.prod ν) (univ ×ˢ levelSet d 0)ᶜ = 0
      rw [show (univ ×ˢ levelSet d 0 : Set (ℝ × E3))ᶜ = univ ×ˢ (levelSet d 0)ᶜ by ext p; simp,
        @Measure.prod_prod ℝ E3 _ _ volume ν inferInstance univ (levelSet d 0)ᶜ,
        Measure.restrict_apply hS_closed.measurableSet.compl, compl_inter_self, measure_empty,
        mul_zero])
    refine (hp_int.norm.mul_prod (integrable_const M)).mono' (by
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact hcont_p.aestronglyMeasurable (MeasurableSet.univ.prod hS_closed.measurableSet))
      (hae.mono fun q hq ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul ((hK_le q.2 hq.2 q.1).trans (le_abs_self _)) (hf_leS q.2 hq.2)
          (norm_nonneg _) (abs_nonneg _)))
  have hswap : (∫ z : ℝ, ∫ y in levelSet d 0, ⟪K (y, z), f y⟫ ∂μHE[2]) =
      ∫ y in levelSet d 0, ⟪∫ z : ℝ, K (y, z), f y⟫ ∂μHE[2] := by
    change (∫ z : ℝ, ∫ y : E3, ⟪K (y, z), f y⟫ ∂ν) = _
    rw [integral_integral_swap hprod_int]
    refine setIntegral_congr_fun hS_closed.measurableSet fun y hy ↦ ?_
    have hKy_int : Integrable (fun z : ℝ ↦ K (y, z)) :=
      hp_int.norm.mono' (continuousOn_univ.mp (hK_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦
          ⟨hsub₀ (hS_sub hy), trivial⟩)).aestronglyMeasurable
        (.of_forall fun z ↦ (hK_le y hy z).trans (le_abs_self _))
    simpa only [innerSL_apply_apply, real_inner_comm (f y)] using
      (innerSL ℝ (f y)).integral_comp_comm hKy_int
  rw [← hswap]
  refine hmain.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  change ∫ z : ℝ, G ε z = ε⁻¹ * ∫ x in openTube d δ, g_ε ε x
  rw [tubular_coarea_rescaled hcont heikδ hε (hg_int ε hε), hEq ε hε,
    ← integral_indicator measurableSet_Ioo]
  refine (integral_congr_ae (.of_forall fun z ↦ ?_)).symm
  by_cases hz : z ∈ Ioo (-(δ / ε)) (δ / ε)
  · simp [indicator_of_mem hz, indicator_of_mem ((hiff hε).mpr hz),
      inter_eq_right.mpr (levelSet_subset_openTube (abs_lt.mpr ((hiff hε).mpr hz)))]
  · simp [indicator_of_notMem hz, indicator_of_notMem (mt (hiff hε).mp hz)]

end TubularConcentrationHelpers

/-! ### 1. Outer-region bulk incompressible Navier–Stokes -/

section OuterBulkNavierStokes

private lemma eventuallyEq_const_of_continuousOn_pm_one {U : Set E3} (hU : IsOpen U) {φ : E3 → ℝ}
    (hcont : ContinuousOn φ U) (hpm : ∀ x ∈ U, φ x = 1 ∨ φ x = -1) {x : E3} (hx : x ∈ U) :
    (φ x = 1 ∨ φ x = -1) ∧ (φ =ᶠ[𝓝 x] fun _ ↦ φ x) := by
  refine ⟨hpm x hx, ?_⟩
  have hcAt := hcont.continuousAt (hU.mem_nhds hx)
  filter_upwards [hU.mem_nhds hx, hcAt.eventually (Metric.ball_mem_nhds (φ x) one_pos)]
    with y hyU hdist
  have habs : |φ y - φ x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hdist
  rcases hpm x hx with hx1 | hxm1 <;> rcases hpm y hyU with hy1 | hym1 <;>
    first | (rw [hy1, hx1]) | (rw [hym1, hxm1]) |
      (exfalso; first | (rw [hym1, hx1] at habs; norm_num at habs) |
        (rw [hy1, hxm1] at habs; norm_num at habs))

/-- On an open set $U \subseteq \mathbb{R}^3$, any continuous phase field taking pure-phase values
$\pm 1$ has vanishing gradient, Laplacian, double-well potential and derivative, Ginzburg–Landau
energy density, chemical potential, diffuse mean curvature, and surface $L^2$-gradients. -/
theorem purePhase_vanishing_on_open {U : Set E3} (hU : IsOpen U) {φ : E3 → ℝ}
    (hcont : ContinuousOn φ U) (hpm : ∀ x ∈ U, φ x = 1 ∨ φ x = -1)
    (β γ ε : ℝ) {x : E3} (hx : x ∈ U) :
    gradient φ x = 0 ∧
      euclideanLaplacian φ x = 0 ∧
      doubleWell (φ x) = 0 ∧
      doubleWellDeriv (φ x) = 0 ∧
      glEnergyDensity ε φ x = 0 ∧
      glChemPot ε φ x = 0 ∧
      pfMeanCurv ε φ x = 0 ∧
      l2GradGL γ ε φ x = 0 ∧
      l2GradWillmore β ε φ x = 0 ∧
      l2GradSurf β γ ε φ x = 0 := by
  have hgerm : ∀ y ∈ U, φ =ᶠ[𝓝 y] fun _ ↦ φ y :=
    fun y hy ↦ (eventuallyEq_const_of_continuousOn_pm_one hU hcont hpm hy).2
  have hgrad : ∀ y ∈ U, gradient φ y = 0 := fun y hy ↦ by
    rw [(hgerm y hy).gradient_eq]; simp [gradient]
  have hlap : ∀ y ∈ U, euclideanLaplacian φ y = 0 := fun y hy ↦ by
    rw [euclideanLaplacian_congr_nhds (hgerm y hy), euclideanLaplacian_const]
  have hW : ∀ y ∈ U, doubleWell (φ y) = 0 := fun y hy ↦
    (doubleWell_eq_zero_iff (φ y)).mpr (hpm y hy)
  have hd1 : ∀ y ∈ U, doubleWellDeriv (φ y) = 0 := fun y hy ↦ by
    rw [doubleWellDeriv_def]
    rcases hpm y hy with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hdens : ∀ y ∈ U, glEnergyDensity ε φ y = 0 := fun y hy ↦ by
    rw [glEnergyDensity_def, hgrad y hy, hW y hy]; simp
  have hchem : ∀ y ∈ U, glChemPot ε φ y = 0 := fun y hy ↦ by
    rw [glChemPot_def, hlap y hy, hd1 y hy]; simp
  have hcurv : pfMeanCurv ε φ x = 0 := by rw [pfMeanCurv_def, hgrad x hx, norm_zero, zero_mul]
  have hl2GL : l2GradGL γ ε φ x = 0 := by rw [l2GradGL_def, hchem x hx, mul_zero]
  have hchem_nhds : glChemPot ε φ =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hchem y hy
  have hl2W : l2GradWillmore β ε φ x = 0 := by
    rw [l2GradWillmore_def, euclideanLaplacian_congr_nhds hchem_nhds, euclideanLaplacian_const,
      hchem x hx]; ring
  exact ⟨hgrad x hx, hlap x hx, hW x hx, hd1 x hx, hdens x hx, hchem x hx, hcurv, hl2GL, hl2W,
    by rw [l2GradSurf_def, hl2W, hl2GL, add_zero]⟩

/-- When both $\phi$ and $\psi$ are continuous and take pure-phase values $\pm 1$ on an open set
$U \subseteq \mathbb{R}^3$, all coupling $L^2$-gradients, active-linker forces, and the complete
phase-field momentum forcing `momentumRHS` vanish identically on $U$. -/
theorem momentumForces_eq_zero_of_purePhase {U : Set E3} (hU : IsOpen U) (Ω : Set E3)
    (βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ) {φ ψ : E3 → ℝ} (ρa : E3 → ℝ)
    (hφ_cont : ContinuousOn φ U) (hφ_pm : ∀ x ∈ U, φ x = 1 ∨ φ x = -1)
    (hψ_cont : ContinuousOn ψ U) (hψ_pm : ∀ x ∈ U, ψ x = 1 ∨ ψ x = -1)
    {x : E3} (hx : x ∈ U) :
    l2GradCouplingMembr Ω ε c φ ψ ρa x = 0 ∧
      l2GradCouplingCortex Ω ε c φ ψ ρa x = 0 ∧
      momentumForceG Ω ε c φ ψ ρa x = 0 ∧
      momentumForceH Ω ε c φ ψ ρa x = 0 ∧
      momentumRHS Ω βM γM βC γC ε c φ ψ ρa x = 0 := by
  have hφ := purePhase_vanishing_on_open hU hφ_cont hφ_pm βM γM ε hx
  have hψ := purePhase_vanishing_on_open hU hψ_cont hψ_pm βC γC ε hx
  have hCM : l2GradCouplingMembr Ω ε c φ ψ ρa x = 0 := by
    rw [l2GradCouplingMembr_def, hφ.2.2.2.2.2.1, hφ.1]; simp
  have hCC : l2GradCouplingCortex Ω ε c φ ψ ρa x = 0 := by
    have hdiv0 : ∀ y : E3, euclideanDiv (fun z ↦ (glEnergyDensity ε ψ z * ‖gradient ψ z‖⁻¹) •
        matVecMul (pfTangentProj ψ z)
          (gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z))) x = 0 := fun y ↦ by
      have hev : (fun z ↦ (glEnergyDensity ε ψ z * ‖gradient ψ z‖⁻¹) •
          matVecMul (pfTangentProj ψ z)
            (gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z))) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds hx] with z hz
        rw [(purePhase_vanishing_on_open hU hψ_cont hψ_pm βC γC ε hz).2.2.2.2.1,
          zero_mul, zero_smul]
      rw [euclideanDiv_congr_nhds hev, euclideanDiv_const]
    rw [l2GradCouplingCortex_def, hψ.2.2.2.2.2.1, hψ.1]; simp [hdiv0]
  have hG : momentumForceG Ω ε c φ ψ ρa x = 0 := by
    rw [momentumForceG_def, hψ.2.2.2.2.2.2.1]; simp
  have hH : momentumForceH Ω ε c φ ψ ρa x = 0 := by
    rw [momentumForceH_def, hψ.2.2.2.2.1]; simp
  refine ⟨hCM, hCC, hG, hH, ?_⟩
  rw [momentumRHS_def, hφ.1, hψ.1, hG, hH, smul_zero, smul_zero, add_zero, add_zero, add_zero]

/-- If the phase-field momentum balance and incompressibility hold on $\Omega$ and both phase
fields take continuous pure-phase values $\pm 1$ on an open bulk set $U \supseteq \Omega \setminus
(\Gamma \cup \Sigma)$, then the sharp-interface bulk Navier–Stokes equations hold. -/
theorem isSharpBulkNavierStokes_of_purePhase {Ω G S U : Set E3} (hU : IsOpen U)
    (hsub : Ω \ (G ∪ S) ⊆ U) (ρ η βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    {v : ℝ → E3 → E3} {p φ ψ ρa : ℝ → E3 → ℝ} {t : ℝ}
    (hmom : IsPhaseFieldMomentumBalance Ω ρ η βM γM βC γC ε c v p φ ψ ρa t)
    (hinc : IsIncompressibleOn Ω (v t))
    (hφ_cont : ContinuousOn (φ t) U) (hφ_pm : ∀ x ∈ U, φ t x = 1 ∨ φ t x = -1)
    (hψ_cont : ContinuousOn (ψ t) U) (hψ_pm : ∀ x ∈ U, ψ t x = 1 ∨ ψ t x = -1) :
    IsSharpBulkNavierStokes Ω G S ρ η v p t := by
  rw [isSharpBulkNavierStokes_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ hinc x hx.1⟩
  rw [hmom x hx.1]
  exact (momentumForces_eq_zero_of_purePhase hU Ω βM γM βC γC ε c (ρa t)
    hφ_cont hφ_pm hψ_cont hψ_pm (hsub hx)).2.2.2.2

/-- Leading-order $O(1)$ outer-region sharp-interface Navier–Stokes limit as
$\varepsilon \to 0^+$: if the phase-field momentum balance and incompressibility hold for small
$\varepsilon > 0$, the convective acceleration, Cauchy stress divergence, and velocity divergence
converge pointwise on $\Omega \setminus (\Gamma \cup \Sigma)$ to their leading outer
counterparts, and $\phi_\varepsilon, \psi_\varepsilon$ eventually take pure-phase values $\pm 1$
near each bulk point, then `(v₀, p₀)` solves `IsSharpBulkNavierStokes`. -/
theorem isSharpBulkNavierStokes_of_outerLimit {Ω G S : Set E3} (ρ η βM γM βC γC : ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) {v : ℝ → ℝ → E3 → E3} {p φ ψ ρa : ℝ → ℝ → E3 → ℝ}
    {v₀ : ℝ → E3 → E3} {p₀ : ℝ → E3 → ℝ} {t : ℝ}
    (hmom : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPhaseFieldMomentumBalance Ω ρ η βM γM βC γC ε c (v ε) (p ε) (φ ε) (ψ ε) (ρa ε) t)
    (hinc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsIncompressibleOn Ω (v ε t))
    (hacc : ∀ x ∈ Ω \ (G ∪ S),
      Tendsto (fun ε : ℝ ↦ convectiveAccel (v ε) t x) (𝓝[>] 0) (𝓝 (convectiveAccel v₀ t x)))
    (hstress : ∀ x ∈ Ω \ (G ∪ S),
      Tendsto (fun ε : ℝ ↦ matrixDiv (cauchyStress η (v ε t) (p ε t)) x) (𝓝[>] 0)
        (𝓝 (matrixDiv (cauchyStress η (v₀ t) (p₀ t)) x)))
    (hdiv : ∀ x ∈ Ω \ (G ∪ S),
      Tendsto (fun ε : ℝ ↦ euclideanDiv (v ε t) x) (𝓝[>] 0) (𝓝 (euclideanDiv (v₀ t) x)))
    (hpure : ∀ x ∈ Ω \ (G ∪ S), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
      ContinuousOn (φ ε t) U ∧ (∀ y ∈ U, φ ε t y = 1 ∨ φ ε t y = -1) ∧
      ContinuousOn (ψ ε t) U ∧ (∀ y ∈ U, ψ ε t y = 1 ∨ ψ ε t y = -1)) :
    IsSharpBulkNavierStokes Ω G S ρ η v₀ p₀ t := by
  rw [isSharpBulkNavierStokes_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlhs : Tendsto (fun ε : ℝ ↦
        ρ • convectiveAccel (v ε) t x - matrixDiv (cauchyStress η (v ε t) (p ε t)) x) (𝓝[>] 0)
        (𝓝 (ρ • convectiveAccel v₀ t x - matrixDiv (cauchyStress η (v₀ t) (p₀ t)) x)) :=
      ((hacc x hx).const_smul ρ).sub (hstress x hx)
    have hzero : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ρ • convectiveAccel (v ε) t x - matrixDiv (cauchyStress η (v ε t) (p ε t)) x = 0 := by
      filter_upwards [hmom, hpure x hx] with ε hmomε ⟨U, hU, hxU, hφc, hφp, hψc, hψp⟩
      rw [hmomε x hx.1]
      exact (momentumForces_eq_zero_of_purePhase hU Ω βM γM βC γC ε c (ρa ε t)
        hφc hφp hψc hψp hxU).2.2.2.2
    exact tendsto_nhds_unique (hlhs.congr' hzero) tendsto_const_nhds
  · exact tendsto_nhds_unique ((hdiv x hx).congr' (hinc.mono fun ε h ↦ h x hx.1))
      tendsto_const_nhds

end OuterBulkNavierStokes

/-! ### 2. Inner-region velocity continuity, stress-jump LHS, and variational RHS -/

section InnerMomentumAndRHS

/-- Bridge from leading-order inner velocity constancy and asymptotic matching
(`outerVelocity_no_jump`) to the sharp-interface velocity continuity condition `HasNoVelocityJump`
on $S = \{d = 0\}$. -/
theorem hasNoVelocityJump_of_inner_matching {d : E3 → ℝ} {v₀ v_plus v_minus : E3 → E3}
    {v_in : E3 → ℝ → E3}
    (hray_plus : ∀ y ∈ levelSet d 0,
      Tendsto (fun s : ℝ ↦ v₀ (normalRay d y s)) (𝓝[>] 0) (𝓝 (v_plus y)))
    (hray_minus : ∀ y ∈ levelSet d 0,
      Tendsto (fun s : ℝ ↦ v₀ (normalRay d y s)) (𝓝[<] 0) (𝓝 (v_minus y)))
    (hconst : ∀ y ∈ levelSet d 0, ∀ z₁ z₂ : ℝ, v_in y z₁ = v_in y z₂)
    (hmatch_top : ∀ y ∈ levelSet d 0, Tendsto (v_in y) atTop (𝓝 (v_plus y)))
    (hmatch_bot : ∀ y ∈ levelSet d 0, Tendsto (v_in y) atBot (𝓝 (v_minus y)))
    (htrace : ∀ y ∈ levelSet d 0, v₀ y = v_plus y) :
    (∀ y ∈ levelSet d 0, v_plus y = v_minus y) ∧
      HasNoVelocityJump (levelSet d 0) d v₀ := by
  have heq : ∀ y ∈ levelSet d 0, v_plus y = v_minus y := fun y hy ↦
    outerVelocity_no_jump (hconst y hy) (hmatch_top y hy) (hmatch_bot y hy)
  refine ⟨heq, hasNoVelocityJump_iff _ _ _ |>.mpr fun y hy ↦ ?_⟩
  rw [htrace y hy]
  exact ⟨hray_plus y hy, by rw [heq y hy]; exact hray_minus y hy⟩

/-- Sharp-interface normal Cauchy stress jump
$\llbracket \mathbb{T}(\eta, v_0, p_0)\nu_S \rrbracket(x) =
(\mathbb{T}(\eta, v^+, p^+)(x) - \mathbb{T}(\eta, v^-, p^-)(x))\nabla d(x)$ across $\{d = 0\}$. -/
noncomputable def sharpStressJump (η : ℝ) (d : E3 → ℝ)
    (v_plus v_minus : E3 → E3) (p_plus p_minus : E3 → ℝ) (x : E3) : E3 :=
  matVecMul (cauchyStress η v_plus p_plus x - cauchyStress η v_minus p_minus x) (gradient d x)

theorem sharpStressJump_def (η : ℝ) (d : E3 → ℝ)
    (v_plus v_minus : E3 → E3) (p_plus p_minus : E3 → ℝ) (x : E3) :
    sharpStressJump η d v_plus v_minus p_plus p_minus x =
      matVecMul (cauchyStress η v_plus p_plus x - cauchyStress η v_minus p_minus x)
        (gradient d x) := by rfl

/-- Characterization of `sharpStressJump` as the two-sided normal-ray limit of the Cauchy traction
across $y \in \{d = 0\}$ as $s \to 0^+$. -/
theorem tendsto_cauchyStress_normalRay_sub_eq_sharpStressJump {η : ℝ} {d : E3 → ℝ}
    {v₀ v_plus v_minus : E3 → E3} {p₀ p_plus p_minus : E3 → ℝ} {y : E3}
    (hplus : Tendsto
      (fun s : ℝ ↦ matVecMul (cauchyStress η v₀ p₀ (normalRay d y s)) (gradient d y))
      (𝓝[>] 0) (𝓝 (matVecMul (cauchyStress η v_plus p_plus y) (gradient d y))))
    (hminus : Tendsto
      (fun s : ℝ ↦ matVecMul (cauchyStress η v₀ p₀ (normalRay d y (-s))) (gradient d y))
      (𝓝[>] 0) (𝓝 (matVecMul (cauchyStress η v_minus p_minus y) (gradient d y)))) :
    Tendsto (fun s : ℝ ↦ matVecMul (cauchyStress η v₀ p₀ (normalRay d y s)) (gradient d y) -
        matVecMul (cauchyStress η v₀ p₀ (normalRay d y (-s))) (gradient d y))
      (𝓝[>] 0) (𝓝 (sharpStressJump η d v_plus v_minus p_plus p_minus y)) := by
  rw [sharpStressJump_def, sub_matVecMul]; exact hplus.sub hminus

private lemma matVecMul_tangentialJacobian_gradient_eq_zero {d : E3 → ℝ} {v : E3 → E3} {x : E3}
    (hnorm : ‖gradient d x‖ = 1) : matVecMul (tangentialJacobian d v x) (gradient d x) = 0 := by
  ext i; have horth := inner_tangentialGrad_gradient_eq_zero (u := fun y ↦ v y i) hnorm
  rw [PiLp.inner_apply] at horth; rw [matVecMul_apply, PiLp.zero_apply, ← horth]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [tangentialJacobian_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma tangentialJacobian_add_smul {d : E3 → ℝ} {u w : E3 → E3} {ε : ℝ} {x : E3}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    tangentialJacobian d (fun y ↦ u y + ε • w y) x =
      tangentialJacobian d u x + ε • tangentialJacobian d w x := by
  ext i j
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hu
  have hwi : DifferentiableAt ℝ (fun y ↦ w y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hw
  simp only [tangentialJacobian_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change tangentialGrad d (fun y ↦ u y i + ε * w y i) x j = _
  rw [tangentialGrad_add hui (hwi.const_mul ε), tangentialGrad_const_smul ε hwi,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Interfacial-coordinate normal action of the ambient velocity Jacobian when the leading-order
inner profile $v_0$ is independent of the fast normal coordinate $z$:
$(\nabla v_\varepsilon(x))\nabla d(x) = \partial_z \hat v_1(P_d(x), d(x)/\varepsilon)$. -/
theorem matVecMul_ambientJacobianMat_comp_interfacialCoord_normal {d : E3 → ℝ} {δ ε : ℝ}
    (hε : ε ≠ 0) (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {v₀ : E3 → E3} {v₁ : E3 × ℝ → E3}
    {x : E3} (hx : x ∈ openTube d δ) (hv₀ : DifferentiableAt ℝ v₀ (closestPointMap d x))
    (hv₁ : DifferentiableAt ℝ v₁ (interfacialCoord d ε x)) :
    matVecMul (ambientJacobianMat
      (fun w ↦ v₀ (closestPointMap d w) + ε • v₁ (interfacialCoord d ε w)) x) (gradient d x) =
      deriv (fun s ↦ v₁ (closestPointMap d x, s)) (d x / ε) := by
  have hnorm : ‖gradient d x‖ = 1 := heik.2 x hx
  let w : E3 × ℝ → E3 := fun p ↦ v₀ p.1 + ε • v₁ p
  have hw_diff : DifferentiableAt ℝ w (interfacialCoord d ε x) :=
    (hv₀.comp (interfacialCoord d ε x) differentiableAt_fst).add (hv₁.const_smul ε)
  have hdz : deriv (fun s ↦ w (closestPointMap d x, s)) (d x / ε) =
      ε • deriv (fun s ↦ v₁ (closestPointMap d x, s)) (d x / ε) :=
    (((hasDerivAt_const (d x / ε) (v₀ (closestPointMap d x))).add
      ((hv₁.comp (d x / ε) (differentiableAt_const _ |>.prodMk differentiableAt_id)).hasDerivAt
        |>.const_smul ε)).congr_deriv (zero_add _)).deriv
  change matVecMul (ambientJacobianMat (w ∘ interfacialCoord d ε) x) (gradient d x) = _
  rw [ambientJacobianMat_comp_interfacialCoord hcont hC2 heik hx hw_diff, add_matVecMul,
    smul_matVecMul, matVecMul_outerProd, real_inner_self_eq_norm_sq, hnorm, one_pow, one_smul,
    hdz, matVecMul_tangentialJacobian_gradient_eq_zero hnorm, add_zero, smul_smul,
    inv_mul_cancel₀ hε, one_smul]

/-- Interfacial-coordinate normal action of the transposed velocity Jacobian when the
leading-order inner profile $v_0$ is independent of the fast normal coordinate $z$:
$(\nabla v_\varepsilon(x))^\top \nabla d(x) = (\nabla_{S_d}(v_0 \circ P_d)(x))^\top \nabla d(x)
+ \langle \partial_z \hat v_1, \nabla d(x)\rangle \nabla d(x) +
\varepsilon (\nabla_{S_d}\hat v_1)^\top \nabla d(x)$. -/
theorem matVecMul_transpose_ambientJacobianMat_comp_interfacialCoord_normal {d : E3 → ℝ} {δ ε : ℝ}
    (hε : ε ≠ 0) (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {v₀ : E3 → E3} {v₁ : E3 × ℝ → E3}
    {x : E3} (hx : x ∈ openTube d δ) (hv₀ : DifferentiableAt ℝ v₀ (closestPointMap d x))
    (hv₁ : DifferentiableAt ℝ v₁ (interfacialCoord d ε x)) :
    matVecMul (ambientJacobianMat
      (fun w ↦ v₀ (closestPointMap d w) + ε • v₁ (interfacialCoord d ε w)) x)ᵀ (gradient d x) =
      matVecMul (tangentialJacobian d (fun y ↦ v₀ (closestPointMap d y)) x)ᵀ (gradient d x) +
        ⟪deriv (fun s ↦ v₁ (closestPointMap d x, s)) (d x / ε), gradient d x⟫ • gradient d x +
        ε • matVecMul (tangentialJacobian d
          (fun y ↦ v₁ (closestPointMap d y, d x / ε)) x)ᵀ (gradient d x) := by
  have hU := isOpen_openTube hcont δ
  have hP_diff := differentiableAt_closestPointMap ((hC2 x hx).contDiffAt (hU.mem_nhds hx))
  let w : E3 × ℝ → E3 := fun p ↦ v₀ p.1 + ε • v₁ p
  have hw_diff : DifferentiableAt ℝ w (interfacialCoord d ε x) :=
    (hv₀.comp (interfacialCoord d ε x) differentiableAt_fst).add (hv₁.const_smul ε)
  have hdz : deriv (fun s ↦ w (closestPointMap d x, s)) (d x / ε) =
      ε • deriv (fun s ↦ v₁ (closestPointMap d x, s)) (d x / ε) :=
    (((hasDerivAt_const (d x / ε) (v₀ (closestPointMap d x))).add
      ((hv₁.comp (d x / ε) (differentiableAt_const _ |>.prodMk differentiableAt_id)).hasDerivAt
        |>.const_smul ε)).congr_deriv (zero_add _)).deriv
  have hv₁_at : DifferentiableAt ℝ v₁ (closestPointMap d x, d x / ε) := by
    rwa [← interfacialCoord_def]
  change matVecMul (ambientJacobianMat (w ∘ interfacialCoord d ε) x)ᵀ (gradient d x) = _
  rw [ambientJacobianMat_comp_interfacialCoord hcont hC2 heik hx hw_diff, Matrix.transpose_add,
    Matrix.transpose_smul, outerProd_transpose, add_matVecMul, smul_matVecMul,
    matVecMul_outerProd, hdz, real_inner_smul_left, smul_smul, ← mul_assoc, inv_mul_cancel₀ hε,
    one_mul]
  have hfun : (fun y ↦ w (closestPointMap d y, d x / ε)) =
      fun y ↦ v₀ (closestPointMap d y) + ε • v₁ (closestPointMap d y, d x / ε) := rfl
  have hd_v0 : DifferentiableAt ℝ (fun y ↦ v₀ (closestPointMap d y)) x := hv₀.comp x hP_diff
  have hd_v1 : DifferentiableAt ℝ (fun y ↦ v₁ (closestPointMap d y, d x / ε)) x :=
    hv₁_at.comp x (hP_diff.prodMk (differentiableAt_const (d x / ε)))
  rw [hfun, tangentialJacobian_add_smul hd_v0 hd_v1,
    Matrix.transpose_add, Matrix.transpose_smul, add_matVecMul, smul_matVecMul]
  abel

/-- Exact decomposition of the Newtonian Cauchy traction $\mathbb{T}(\eta, w, q)(y)\nabla d(y)$
into normal velocity derivative, transposed tangential velocity Jacobian, normal projection, and
pressure traction. -/
theorem cauchyStress_normal_decomp (η : ℝ) (d : E3 → ℝ) (w : E3 → E3) (q : E3 → ℝ) (y : E3) :
    matVecMul (cauchyStress η w q y) (gradient d y) =
      η • (matVecMul (ambientJacobianMat w y) (gradient d y) +
          matVecMul (tangentialJacobian d w y)ᵀ (gradient d y) +
          ⟪matVecMul (ambientJacobianMat w y) (gradient d y), gradient d y⟫ • gradient d y) -
        q y • gradient d y := by
  have hJ : ambientJacobianMat w y = tangentialJacobian d w y +
      outerProd (matVecMul (ambientJacobianMat w y) (gradient d y)) (gradient d y) := by
    ext i j
    have hdot : matVecMul (ambientJacobianMat w y) (gradient d y) i =
        ⟪gradient d y, gradient (fun x ↦ w x i) y⟫ := by
      rw [matVecMul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ambientJacobianMat_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    simp only [ambientJacobianMat_apply, Matrix.add_apply, tangentialJacobian_apply,
      outerProd_apply, hdot, tangentialGrad_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hJT : matVecMul (ambientJacobianMat w y)ᵀ (gradient d y) =
      matVecMul (tangentialJacobian d w y)ᵀ (gradient d y) +
        ⟪matVecMul (ambientJacobianMat w y) (gradient d y), gradient d y⟫ • gradient d y := by
    nth_rw 1 [hJ]
    rw [Matrix.transpose_add, outerProd_transpose, add_matVecMul, matVecMul_outerProd]
  rw [cauchyStress_def, sub_matVecMul, smul_matVecMul, add_matVecMul, smul_matVecMul,
    matVecMul_one, hJT, add_assoc]

/-- Rescaled coarea and parallel-surface area-pullback identity on an open $C^2$ eikonal tube
`openTube d δ`. -/
theorem innerStressLHS_coarea_eq {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    (hcomp : IsCompact (levelSet d 0)) (hε : 0 < ε)
    {g : E3 → ℝ} (hint : IntegrableOn g (openTube d δ)) :
    ε⁻¹ * ∫ x in openTube d δ, g x =
      ∫ z in Ioo (-(δ / ε)) (δ / ε),
        ∫ y in levelSet d 0,
          (1 - (ε * z) * extMeanCurv d y + (ε * z) ^ 2 * extGaussCurv d y) *
            g (levelShiftMap d (ε * z) y) ∂μHE[2] := by
  rw [tubular_coarea_rescaled hcont heik hε hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hεz : |ε * z| < δ := by
    rw [abs_lt, ← lt_div_iff₀' hε, ← div_lt_iff₀' hε, neg_div]; exact hz
  exact integral_levelSet_eq_integral_levelSet_zero_mul_shiftDet hcont hC2 heik hcomp hεz g

/-- One-dimensional fundamental-theorem-of-calculus identity along a stretched normal fiber
$(-L, L)$ for the inner traction derivative $-\partial_z \tau(z)$ tested against $\xi_0$. -/
theorem innerStress_fiber_ftc {τ : ℝ → E3} (hτ : Differentiable ℝ τ)
    (hdτ : Continuous (deriv τ)) (ξ₀ : E3) {L : ℝ} (hL : 0 ≤ L) :
    ∫ z in Ioo (-L) L, ⟪-deriv τ z, ξ₀⟫ = -⟪τ L - τ (-L), ξ₀⟫ := by
  have hhd : ∀ z ∈ uIcc (-L) L, HasDerivAt (fun s ↦ -⟪τ s, ξ₀⟫) ⟪-deriv τ z, ξ₀⟫ z := fun z _ ↦
    (((hτ z).hasDerivAt.inner ℝ (hasDerivAt_const z ξ₀)).fun_neg).congr_deriv
      (by simp [inner_neg_left])
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
      ((hdτ.neg.inner continuous_const).intervalIntegrable (-L) L),
    inner_sub_left]
  ring

/-- Sharp-interface limit of the variational inner Cauchy stress divergence integral over
`openTube d δ` as $\varepsilon \to 0^+$: for any inner normal-traction profile $\tau(y, z)$ whose
fast derivative $\partial_z \tau$ is dominated by an integrable profile on $\mathbb{R}$ and whose
limits as $z \to \pm\infty$ match the one-sided outer Cauchy tractions on $\{d = 0\}$, the
rescaled tubular integral converges to $-\int_{\{d=0\}} \langle \llbracket \mathbb{T}\nu_S
\rrbracket, \xi \rangle\,d\mathcal{H}^2$. -/
theorem tendsto_inner_stress_lhs_tube {d : E3 → ℝ} {δ δ₀ η : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (heik : IsEikonalOn d (openTube d δ₀)) (hcomp : IsCompact (levelSet d 0))
    {v_plus v_minus : E3 → E3} {p_plus p_minus : E3 → ℝ}
    {τ dτ : E3 × ℝ → E3}
    (hdτ_cont : ContinuousOn dτ (openTube d δ₀ ×ˢ univ))
    (hτ_deriv : ∀ y ∈ levelSet d 0, ∀ z : ℝ, HasDerivAt (fun s ↦ τ (y, s)) (dτ (y, z)) z)
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    (hdτ_le : ∀ y ∈ levelSet d 0, ∀ z : ℝ, ‖dτ (y, z)‖ ≤ p z)
    (htop : ∀ y ∈ levelSet d 0,
      Tendsto (fun z ↦ τ (y, z)) atTop
        (𝓝 (matVecMul (cauchyStress η v_plus p_plus y) (gradient d y))))
    (hbot : ∀ y ∈ levelSet d 0,
      Tendsto (fun z ↦ τ (y, z)) atBot
        (𝓝 (matVecMul (cauchyStress η v_minus p_minus y) (gradient d y))))
    {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube d δ)) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ x in openTube d δ, ⟪-dτ (closestPointMap d x, d x / ε), ξ x⟫)
      (𝓝[>] 0)
      (𝓝 (-∫ y in levelSet d 0,
        ⟪sharpStressJump η d v_plus v_minus p_plus p_minus y, ξ y⟫ ∂μHE[2])) := by
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hUδ := isOpen_openTube hcont δ
  have hS_closed := isClosed_levelSet hcont 0
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (by simpa using hδ)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedTube_of_lt hδ₀ hcont hC2 heik hcomp)
    |>.exists_bound_of_continuousOn hξ
  have hlim := tendsto_interfacial_kernel_tube hδ hδ₀ hcont hC2 heik hcomp
    (K := fun q ↦ -dτ q) hdτ_cont.neg hp_meas hp_int
    (fun y hy z ↦ by rw [norm_neg]; exact hdτ_le y hy z)
    (fun _ _ ↦ hξ.mono (openTube_subset_closedTube d δ))
    ⟨max M₀ 0, le_max_right _ _, fun _ _ x hx ↦
      (hM₀ x (openTube_subset_closedTube d δ hx)).trans (le_max_left _ _)⟩
    fun y hy ↦ ((hξ.mono (openTube_subset_closedTube d δ)).continuousAt
      (hUδ.mem_nhds (hS_sub hy))).tendsto.comp tendsto_snd
  have hftc (y : E3) (hy : y ∈ levelSet d 0) :
      (∫ z : ℝ, -dτ (y, z)) = -sharpStressJump η d v_plus v_minus p_plus p_minus y := by
    ext i; let pr := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
    have hc : Continuous (fun z : ℝ ↦ -dτ (y, z)) := continuousOn_univ.mp
      (hdτ_cont.neg.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ _ ↦ ⟨hsub₀ (hS_sub hy), trivial⟩)
    have hint : Integrable (fun z : ℝ ↦ -dτ (y, z)) :=
      hp_int.norm.mono' hc.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [norm_neg, Real.norm_eq_abs]; exact (hdτ_le y hy z).trans (le_abs_self _))
    have hhd : ∀ z : ℝ, HasDerivAt (fun s ↦ -τ (y, s) i) (-dτ (y, z) i) z := fun z ↦
      (pr.hasFDerivAt.comp_hasDerivAt z (hτ_deriv y hy z)).fun_neg
    change (∫ z : ℝ, -dτ (y, z)) i = _
    rw [← show pr (∫ z : ℝ, -dτ (y, z)) = (∫ z : ℝ, -dτ (y, z)) i from rfl,
      ← pr.integral_comp_comm hint]
    change (∫ z : ℝ, -dτ (y, z) i) = _
    rw [integral_of_hasDerivAt_of_tendsto hhd (pr.integrable_comp hint)
      ((pr.continuous.tendsto _).comp (hbot y hy)).neg
      ((pr.continuous.tendsto _).comp (htop y hy)).neg,
      sharpStressJump_def, sub_matVecMul, PiLp.neg_apply, PiLp.sub_apply]
    simp only [pr, PiLp.proj_apply]; ring
  have hrhs : (∫ y in levelSet d 0, ⟪∫ z : ℝ, -dτ (y, z), ξ y⟫ ∂μHE[2]) =
      -∫ y in levelSet d 0,
        ⟪sharpStressJump η d v_plus v_minus p_plus p_minus y, ξ y⟫ ∂μHE[2] := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hS_closed.measurableSet fun y hy ↦ by
      rw [hftc y hy, inner_neg_left]
  rwa [hrhs] at hlim

/-- Pointwise variational decomposition of $\langle \mathrm{momentumRHS}, \xi \rangle$ into
membrane Willmore, membrane Ginzburg–Landau, membrane coupling, cortex Willmore, cortex
Ginzburg–Landau, cortex coupling, normal active-linker, and tangential active-linker pairings. -/
theorem inner_momentumRHS_eq (Ω : Set E3) (βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) (x : E3) :
    ⟪momentumRHS Ω βM γM βC γC ε c φ ψ ρa x, ξ x⟫ =
      l2GradWillmore βM ε φ x * ⟪gradient φ x, ξ x⟫ +
        l2GradGL γM ε φ x * ⟪gradient φ x, ξ x⟫ +
        l2GradCouplingMembr Ω ε c φ ψ ρa x * ⟪gradient φ x, ξ x⟫ +
        l2GradWillmore βC ε ψ x * ⟪gradient ψ x, ξ x⟫ +
        l2GradGL γC ε ψ x * ⟪gradient ψ x, ξ x⟫ +
        l2GradCouplingCortex Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫ +
        ⟪momentumForceG Ω ε c φ ψ ρa x, ξ x⟫ +
        ⟪momentumForceH Ω ε c φ ψ ρa x, ξ x⟫ := by
  rw [momentumRHS_def, l2GradSurf_def, l2GradSurf_def]
  simp only [inner_add_left, real_inner_smul_left]; ring

private lemma setIntegral_eq_of_vanish_diff {Ω T : Set E3} (hT_sub : T ⊆ Ω)
    (hΩ_meas : MeasurableSet Ω) (hT_meas : MeasurableSet T) {f : E3 → ℝ}
    (hint : IntegrableOn f Ω) (hvan : ∀ x ∈ Ω \ T, f x = 0) :
    ∫ x in Ω, f x = ∫ x in T, f x := by
  rw [← Set.union_sdiff_cancel hT_sub, setIntegral_union disjoint_sdiff_self_right
    (hΩ_meas.diff hT_meas) (hint.mono_set hT_sub) (hint.mono_set Set.sdiff_subset),
    setIntegral_eq_zero_of_forall_eq_zero hvan, add_zero]

/-- Variational right-hand-side localization to tubular neighborhoods: when $\phi$ takes
continuous pure-phase values $\pm 1$ on an open set covering $\Omega \setminus T_\delta(\Gamma)$
and $\psi$ takes continuous pure-phase values $\pm 1$ on an open set covering $\Omega \setminus
T_\delta(\Sigma)$, the $\Omega$-integral of $\langle \mathrm{momentumRHS}, \xi \rangle$ splits
into `openTube dM δ` and `openTube dC δ` contributions. -/
theorem integral_inner_momentumRHS_eq_tubes {Ω UM UC : Set E3} {dM dC : E3 → ℝ} {δ : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hdM_cont : Continuous dM) (hdC_cont : Continuous dC)
    (hM_sub : openTube dM δ ⊆ Ω) (hC_sub : openTube dC δ ⊆ Ω)
    (hUM_open : IsOpen UM) (hUM_cov : Ω \ openTube dM δ ⊆ UM)
    (hUC_open : IsOpen UC) (hUC_cov : Ω \ openTube dC δ ⊆ UC)
    (βM γM βC γC ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ) {φ ψ ρa : E3 → ℝ} {ξ : E3 → E3}
    (hφ_cont : ContinuousOn φ UM) (hφ_pm : ∀ x ∈ UM, φ x = 1 ∨ φ x = -1)
    (hψ_cont : ContinuousOn ψ UC) (hψ_pm : ∀ x ∈ UC, ψ x = 1 ∨ ψ x = -1)
    (hint_M : IntegrableOn (fun x ↦ (l2GradWillmore βM ε φ x + l2GradGL γM ε φ x +
      l2GradCouplingMembr Ω ε c φ ψ ρa x) * ⟪gradient φ x, ξ x⟫) Ω)
    (hint_C : IntegrableOn (fun x ↦ (l2GradWillmore βC ε ψ x + l2GradGL γC ε ψ x +
      l2GradCouplingCortex Ω ε c φ ψ ρa x) * ⟪gradient ψ x, ξ x⟫) Ω)
    (hint_H : IntegrableOn (fun x ↦ ⟪momentumForceH Ω ε c φ ψ ρa x, ξ x⟫) Ω)
    (hint_G : IntegrableOn (fun x ↦ ⟪momentumForceG Ω ε c φ ψ ρa x, ξ x⟫) Ω) :
    ∫ x in Ω, ⟪momentumRHS Ω βM γM βC γC ε c φ ψ ρa x, ξ x⟫ =
      (∫ x in openTube dM δ, (l2GradWillmore βM ε φ x + l2GradGL γM ε φ x +
          l2GradCouplingMembr Ω ε c φ ψ ρa x) * ⟪gradient φ x, ξ x⟫) +
        (∫ x in openTube dC δ, (l2GradWillmore βC ε ψ x + l2GradGL γC ε ψ x +
            l2GradCouplingCortex Ω ε c φ ψ ρa x) * ⟪gradient ψ x, ξ x⟫) +
        (∫ x in openTube dC δ, ⟪momentumForceH Ω ε c φ ψ ρa x, ξ x⟫) +
        ∫ x in openTube dC δ, ⟪momentumForceG Ω ε c φ ψ ρa x, ξ x⟫ := by
  let fM : E3 → ℝ := fun x ↦ (l2GradWillmore βM ε φ x + l2GradGL γM ε φ x +
    l2GradCouplingMembr Ω ε c φ ψ ρa x) * ⟪gradient φ x, ξ x⟫
  let fC : E3 → ℝ := fun x ↦ (l2GradWillmore βC ε ψ x + l2GradGL γC ε ψ x +
    l2GradCouplingCortex Ω ε c φ ψ ρa x) * ⟪gradient ψ x, ξ x⟫
  let fH : E3 → ℝ := fun x ↦ ⟪momentumForceH Ω ε c φ ψ ρa x, ξ x⟫
  let fG : E3 → ℝ := fun x ↦ ⟪momentumForceG Ω ε c φ ψ ρa x, ξ x⟫
  have hpoint : (fun x ↦ ⟪momentumRHS Ω βM γM βC γC ε c φ ψ ρa x, ξ x⟫) =
      fun x ↦ (fM x + fC x) + (fH x + fG x) :=
    funext fun x ↦ by dsimp only [fM, fC, fH, fG]; rw [inner_momentumRHS_eq]; ring
  rw [hpoint, integral_add (f := fun x ↦ fM x + fC x) (g := fun x ↦ fH x + fG x)
      (hint_M.add hint_C) (hint_H.add hint_G),
    integral_add (f := fM) (g := fC) hint_M hint_C,
    integral_add (f := fH) (g := fG) hint_H hint_G]
  have hTM := (isOpen_openTube hdM_cont δ).measurableSet
  have hTC := (isOpen_openTube hdC_cont δ).measurableSet
  rw [setIntegral_eq_of_vanish_diff hM_sub hΩ_meas hTM hint_M fun x hx ↦ by
      rw [(purePhase_vanishing_on_open hUM_open hφ_cont hφ_pm βM γM ε (hUM_cov hx)).1,
        inner_zero_left, mul_zero],
    setIntegral_eq_of_vanish_diff hC_sub hΩ_meas hTC hint_C fun x hx ↦ by
      rw [(purePhase_vanishing_on_open hUC_open hψ_cont hψ_pm βC γC ε (hUC_cov hx)).1,
        inner_zero_left, mul_zero],
    setIntegral_eq_of_vanish_diff hC_sub hΩ_meas hTC hint_H fun x hx ↦ by
      rw [momentumForceH_def, (purePhase_vanishing_on_open hUC_open hψ_cont hψ_pm βC γC ε
        (hUC_cov hx)).2.2.2.2.1]; simp,
    setIntegral_eq_of_vanish_diff hC_sub hΩ_meas hTC hint_G fun x hx ↦ by
      rw [momentumForceG_def, (purePhase_vanishing_on_open hUC_open hψ_cont hψ_pm βC γC ε
        (hUC_cov hx)).2.2.2.2.2.2.1]; simp]
  ring

private lemma deriv_couplingIntMembr_eq {Ω : Set E3} (hΩ_meas : MeasurableSet Ω) (ε : ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (φ ψ ρa : E3 → ℝ) (x : E3)
    (hint_φ : IntegrableOn (glEnergyDensity ε φ) Ω)
    (hc_cont : ∀ r : ℝ, ContinuousOn (fun y ↦ c x y r (pfUnitNormal ψ x)) Ω)
    (hcr_cont : ContinuousOn (fun y ↦ deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x)) Ω)
    {M₀ M₁ : ℝ}
    (hc_bdd : ∀ y ∈ Ω, |c x y (ρa x) (pfUnitNormal ψ x)| ≤ M₀)
    (hcr_hd : ∀ y ∈ Ω, ∀ r : ℝ, HasDerivAt (fun s ↦ c x y s (pfUnitNormal ψ x))
      (deriv (fun s ↦ c x y s (pfUnitNormal ψ x)) r) r)
    (hcr_bdd : ∀ y ∈ Ω, ∀ r : ℝ, |deriv (fun s ↦ c x y s (pfUnitNormal ψ x)) r| ≤ M₁) :
    deriv (fun r ↦ couplingIntMembr Ω ε c φ ψ (fun _ ↦ r) x) (ρa x) =
      ∫ y in Ω, glEnergyDensity ε φ y * deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x) := by
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (bound := fun y ↦ ‖glEnergyDensity ε φ y‖ * M₁) Filter.univ_mem
    (.of_forall fun r ↦
      hint_φ.aestronglyMeasurable.mul ((hc_cont r).aestronglyMeasurable hΩ_meas))
    ((hint_φ.norm.mul_const M₀).mono'
      (hint_φ.aestronglyMeasurable.mul ((hc_cont (ρa x)).aestronglyMeasurable hΩ_meas))
      ((ae_restrict_mem hΩ_meas).mono fun y hy ↦ by
        change ‖glEnergyDensity ε φ y * c x y (ρa x) (pfUnitNormal ψ x)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hc_bdd y hy) (abs_nonneg _)))
    (hint_φ.aestronglyMeasurable.mul (hcr_cont.aestronglyMeasurable hΩ_meas))
    ((ae_restrict_mem hΩ_meas).mono fun y hy r _ ↦ by
      change ‖glEnergyDensity ε φ y * deriv (fun s ↦ c x y s (pfUnitNormal ψ x)) r‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hcr_bdd y hy r) (abs_nonneg _))
    (hint_φ.norm.mul_const M₁)
    ((ae_restrict_mem hΩ_meas).mono fun y hy r _ ↦
      (hcr_hd y hy r).const_mul (glEnergyDensity ε φ y))).2
  rw [show (fun r ↦ couplingIntMembr Ω ε c φ ψ (fun _ ↦ r) x) =
      fun r ↦ ∫ y in Ω, glEnergyDensity ε φ y * c x y r (pfUnitNormal ψ x) from
    funext fun r ↦ couplingIntMembr_def Ω ε c φ ψ (fun _ ↦ r) x]
  exact hhd.deriv

/-- Variational rewrite of the normal active-linker force integral: differentiating
`couplingIntMembr` with respect to the active-linker density parameter under the integral
expresses $\int_U \langle G_\varepsilon, \xi \rangle$ via $\partial_{\rho_a} C_\varphi$. -/
theorem integral_inner_momentumForceG_eq_deriv_couplingIntMembr {U Ω : Set E3}
    (hU_meas : MeasurableSet U) (hΩ_meas : MeasurableSet Ω) (ε : ℝ)
    (c : E3 → E3 → ℝ → E3 → ℝ) (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3)
    (hint_φ : IntegrableOn (glEnergyDensity ε φ) Ω)
    (hc_cont : ∀ x ∈ U, ∀ r : ℝ, ContinuousOn (fun y ↦ c x y r (pfUnitNormal ψ x)) Ω)
    (hcr_cont : ∀ x ∈ U,
      ContinuousOn (fun y ↦ deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x)) Ω)
    {M₀ M₁ : ℝ}
    (hc_bdd : ∀ x ∈ U, ∀ y ∈ Ω, |c x y (ρa x) (pfUnitNormal ψ x)| ≤ M₀)
    (hcr_hd : ∀ x ∈ U, ∀ y ∈ Ω, ∀ r : ℝ, HasDerivAt (fun s ↦ c x y s (pfUnitNormal ψ x))
      (deriv (fun s ↦ c x y s (pfUnitNormal ψ x)) r) r)
    (hcr_bdd : ∀ x ∈ U, ∀ y ∈ Ω, ∀ r : ℝ, |deriv (fun s ↦ c x y s (pfUnitNormal ψ x)) r| ≤ M₁) :
    ∫ x in U, ⟪momentumForceG Ω ε c φ ψ ρa x, ξ x⟫ =
      -∫ x in U, deriv (fun r ↦ couplingIntMembr Ω ε c φ ψ (fun _ ↦ r) x) (ρa x) *
        pfMeanCurv ε ψ x * ρa x * ⟪ξ x, pfUnitNormal ψ x⟫ := by
  rw [← integral_neg]
  refine setIntegral_congr_fun hU_meas fun x hx ↦ ?_
  rw [momentumForceG_def,
    ← deriv_couplingIntMembr_eq hΩ_meas ε c φ ψ ρa x hint_φ (hc_cont x hx) (hcr_cont x hx)
      (hc_bdd x hx) (hcr_hd x hx) (hcr_bdd x hx),
    real_inner_smul_left, real_inner_comm (pfUnitNormal ψ x)]
  ring

/-- Variational rewrite of the tangential active-linker force integral: differentiating
$\partial_{\rho_a} C_\varphi$ in space under the $\Omega$-integral expresses
$\int_U \langle H_\varepsilon, \xi \rangle$ via the tangential projection of
$\nabla(\partial_{\rho_a} C_\varphi)$. -/
theorem integral_inner_momentumForceH_eq_gradient_couplingIntMembr {U V Ω : Set E3}
    (hU_meas : MeasurableSet U) (hV_open : IsOpen V) (hUV : U ⊆ V) (hΩ_meas : MeasurableSet Ω)
    (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ) (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3)
    (hint_φ : IntegrableOn (glEnergyDensity ε φ) Ω)
    (hc_cont : ∀ z ∈ V, ∀ r : ℝ, ContinuousOn (fun y ↦ c z y r (pfUnitNormal ψ z)) Ω)
    (hcr_cont : ∀ z ∈ V,
      ContinuousOn (fun y ↦ deriv (fun r ↦ c z y r (pfUnitNormal ψ z)) (ρa z)) Ω)
    (hgrad_cont : ∀ z ∈ V, ContinuousOn
      (fun y ↦ gradient (fun w ↦ deriv (fun r ↦ c w y r (pfUnitNormal ψ w)) (ρa w)) z) Ω)
    (hdiff : ∀ y ∈ Ω, ∀ z ∈ V,
      DifferentiableAt ℝ (fun w ↦ deriv (fun r ↦ c w y r (pfUnitNormal ψ w)) (ρa w)) z)
    {M₀ M₁ M₂ : ℝ}
    (hc_bdd : ∀ z ∈ V, ∀ y ∈ Ω, |c z y (ρa z) (pfUnitNormal ψ z)| ≤ M₀)
    (hcr_hd : ∀ z ∈ V, ∀ y ∈ Ω, ∀ r : ℝ, HasDerivAt (fun s ↦ c z y s (pfUnitNormal ψ z))
      (deriv (fun s ↦ c z y s (pfUnitNormal ψ z)) r) r)
    (hcr_bdd : ∀ z ∈ V, ∀ y ∈ Ω, ∀ r : ℝ, |deriv (fun s ↦ c z y s (pfUnitNormal ψ z)) r| ≤ M₁)
    (hgrad_bdd : ∀ z ∈ V, ∀ y ∈ Ω,
      ‖gradient (fun w ↦ deriv (fun r ↦ c w y r (pfUnitNormal ψ w)) (ρa w)) z‖ ≤ M₂) :
    ∫ x in U, ⟪momentumForceH Ω ε c φ ψ ρa x, ξ x⟫ =
      -∫ x in U, ⟪(glEnergyDensity ε ψ x * ρa x) •
        matVecMul (pfTangentProj ψ x)
          (gradient (fun z ↦ deriv (fun r ↦ couplingIntMembr Ω ε c φ ψ (fun _ ↦ r) z) (ρa z)) x),
        ξ x⟫ := by
  let k : E3 → E3 → ℝ := fun z y ↦ deriv (fun r ↦ c z y r (pfUnitNormal ψ z)) (ρa z)
  rw [← integral_neg]; refine setIntegral_congr_fun hU_meas fun x hx ↦ ?_
  have hxV : x ∈ V := hUV hx
  have hev_eq : (fun z ↦ deriv (fun r ↦ couplingIntMembr Ω ε c φ ψ (fun _ ↦ r) z) (ρa z))
      =ᶠ[𝓝 x] fun z ↦ ∫ y in Ω, glEnergyDensity ε φ y * k z y :=
    eventually_of_mem (hV_open.mem_nhds hxV) fun z hz ↦
      deriv_couplingIntMembr_eq hΩ_meas ε c φ ψ ρa z hint_φ (hc_cont z hz) (hcr_cont z hz)
        (hc_bdd z hz) (hcr_hd z hz) (hcr_bdd z hz)
  let F' : E3 → E3 → (E3 →L[ℝ] ℝ) :=
    fun z y ↦ glEnergyDensity ε φ y • InnerProductSpace.toDual ℝ E3 (gradient (fun w ↦ k w y) z)
  have hF'_int : Integrable (fun y ↦ glEnergyDensity ε φ y • gradient (fun w ↦ k w y) x)
      (volume.restrict Ω) :=
    (hint_φ.norm.mul_const (max M₂ 0)).mono'
      (hint_φ.aestronglyMeasurable.smul ((hgrad_cont x hxV).aestronglyMeasurable hΩ_meas))
      ((ae_restrict_mem hΩ_meas).mono fun y hy ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((hgrad_bdd x hxV y hy).trans (le_max_left _ _))
          (norm_nonneg _))
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y ↦ glEnergyDensity ε φ y * k z y) (F' := F')
    (bound := fun y ↦ ‖glEnergyDensity ε φ y‖ * max M₂ 0) (hV_open.mem_nhds hxV)
    (eventually_of_mem (hV_open.mem_nhds hxV) fun z hz ↦
      hint_φ.aestronglyMeasurable.mul ((hcr_cont z hz).aestronglyMeasurable hΩ_meas))
    ((hint_φ.norm.mul_const M₁).mono'
      (hint_φ.aestronglyMeasurable.mul ((hcr_cont x hxV).aestronglyMeasurable hΩ_meas))
      ((ae_restrict_mem hΩ_meas).mono fun y hy ↦ by
        change ‖glEnergyDensity ε φ y * k x y‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hcr_bdd x hxV y hy (ρa x)) (abs_nonneg _)))
    (hint_φ.aestronglyMeasurable.smul
      ((InnerProductSpace.toDual ℝ E3).continuous.comp_continuousOn (hgrad_cont x hxV)
        |>.aestronglyMeasurable hΩ_meas))
    ((ae_restrict_mem hΩ_meas).mono fun y hy z hz ↦ by
      dsimp only [F']; rw [norm_smul, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left ((hgrad_bdd z hz y hy).trans (le_max_left _ _))
        (norm_nonneg _))
    (hint_φ.norm.mul_const (max M₂ 0))
    ((ae_restrict_mem hΩ_meas).mono fun y hy z hz ↦ by
      simpa [F'] using
        (hasGradientAt_iff_hasFDerivAt.mp (hdiff y hy z hz).hasGradientAt).const_mul
          (glEnergyDensity ε φ y))
  have hgrad_eq :
      gradient (fun z ↦ deriv (fun r ↦ couplingIntMembr Ω ε c φ ψ (fun _ ↦ r) z) (ρa z)) x =
        ∫ y in Ω, glEnergyDensity ε φ y • gradient (fun w ↦ k w y) x := by
    rw [hev_eq.gradient_eq, gradient, hfd.fderiv]
    change (InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry (∫ y in Ω, F' x y) = _
    rw [← (InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.integral_comp_comm
      (μ := volume.restrict Ω) (fun y ↦ F' x y)]
    refine setIntegral_congr_fun hΩ_meas fun y _ ↦ ?_
    dsimp only [F']; rw [map_smul]
    exact congrArg _ ((InnerProductSpace.toDual ℝ E3).symm_apply_apply _)
  let Lx : E3 →L[ℝ] E3 := (glEnergyDensity ε ψ x * ρa x) •
    (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (pfUnitNormal ψ x)).smulRight (pfUnitNormal ψ x))
  have hLx_apply (v : E3) : Lx v =
      (glEnergyDensity ε ψ x * ρa x) • matVecMul (pfTangentProj ψ x) v := by
    simp only [Lx, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, matVecMul_pfTangentProj]
  have hH_eq : momentumForceH Ω ε c φ ψ ρa x =
      -((glEnergyDensity ε ψ x * ρa x) • matVecMul (pfTangentProj ψ x)
        (gradient (fun z ↦ deriv (fun r ↦ couplingIntMembr Ω ε c φ ψ (fun _ ↦ r) z)
          (ρa z)) x)) := by
    rw [hgrad_eq, ← hLx_apply, ← Lx.integral_comp_comm hF'_int, momentumForceH_def]
    congr 1; refine setIntegral_congr_fun hΩ_meas fun y _ ↦ ?_
    dsimp only [k]; rw [map_smul, hLx_apply, smul_smul]; congr 1; ring
  rw [hH_eq, inner_neg_left]

end InnerMomentumAndRHS

end Papers.arxiv_2302_04612
