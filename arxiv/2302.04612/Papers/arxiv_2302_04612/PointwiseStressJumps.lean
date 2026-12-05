module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Nöldner, Martin Burger, Harald
   Garcke, "Sharp interface analysis of a diffuse interface model for cell blebbing with linker
   dynamics", arXiv:2302.04612, https://arxiv.org/abs/2302.04612. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04612.CouplingJumpLimits
public import Papers.arxiv_2302_04612.MomentumLimit
public import Papers.arxiv_2302_04612.SharpLimit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pointwise Sharp-Interface Normal Stress-Jump Balances

Formalization of the pointwise recovery step in Section 4.2.6 (`Deriving the jump conditions`,
L8593–8635) of Nöldner–Burger–Garcke (`arXiv:2302.04612v1`) in $\mathbb{R}^3$, proved under
standard Lean axioms. Combining the variational stress-jump limits (`tendsto_membr_variational_jump`
and `tendsto_cortex_variational_jump`) with continuity of both sides on the sharp interfaces yields
pointwise normal stress-jump balances on $\Gamma$ and $\Sigma$.

## Main declarations

- **Pointwise normal stress-jump balances**: `membr_variational_stress_jump_balance`,
  `cortex_variational_stress_jump_balance`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`), Section 4.2.6
(L8593–8635,
`\label{equ:modelling:sharp interface classical PDE model:normal stress jump if one}`,
`\label{equ:modelling:sharp interface classical PDE model:normal stress jump if two}`):
`membr_variational_stress_jump_balance`, `cortex_variational_stress_jump_balance`.

## Formalization notes

- **L7835, L7861, L8518–8635**: Using exact equipartition $\frac{1}{2}(q')^2 + W(q) = (q')^2$, all
  sharp coupling jump functionals carry uniform sharp prefactor $Z^2$.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N0" => 𝓝[>] (0 : ℝ)

/-! ### Pointwise continuity helpers and stress-jump balances -/

section PointwiseStressJumps

private lemma continuousOn_matVecMul' {M : E3 → Matrix (Fin 3) (Fin 3) ℝ} {v : E3 → E3}
    {U : Set E3} (hM : ContinuousOn M U) (hv : ContinuousOn v U) :
    ContinuousOn (fun x ↦ matVecMul (M x) (v x)) U := by
  rw [show (fun x ↦ matVecMul (M x) (v x)) = fun x ↦ ∑ i : Fin 3,
      (∑ j : Fin 3, M x i j * v x j) • stdBasisVec i from
    funext fun x ↦ by ext k; simp [matVecMul_apply, Finset.sum_apply, stdBasisVec_apply]]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_finsetSum Finset.univ
    fun j _ ↦ (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hM).mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn hv)).smul
    continuousOn_const

private lemma continuousOn_ambientJacobianMat' {v : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 1 v U) : ContinuousOn (ambientJacobianMat v) U :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
    have hi : ContDiffOn ℝ 1 (fun x ↦ v x i) U :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn hv
    have hg : ContinuousOn (gradient (fun x ↦ v x i)) U :=
      (contDiffOn_gradient_of_contDiffOn (n := 0) hU hi).continuousOn
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn hg).congr
      fun x _ ↦ (ambientJacobianMat_apply v x i j).symm

private lemma continuousOn_cauchyStress' {η : ℝ} {U : Set E3} (hU : IsOpen U)
    {v : E3 → E3} {p : E3 → ℝ} (hv : ContDiffOn ℝ 1 v U) (hp : ContinuousOn p U) :
    ContinuousOn (cauchyStress η v p) U := by
  have hjac := continuousOn_ambientJacobianMat' hU hv
  have htr : ContinuousOn (fun x ↦ (ambientJacobianMat v x)ᵀ) U :=
    (Continuous.matrix_transpose continuous_id).comp_continuousOn hjac
  rw [show cauchyStress η v p = fun x ↦
      η • (ambientJacobianMat v x + (ambientJacobianMat v x)ᵀ) -
        p x • (1 : Matrix (Fin 3) (Fin 3) ℝ) from funext (cauchyStress_def η v p)]
  exact ((continuousOn_const (c := η)).smul (hjac.add htr)).sub
    (hp.smul (continuousOn_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ))))

private lemma continuousOn_sharpStressJump {η : ℝ} {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    {v_plus v_minus : E3 → E3} {p_plus p_minus : E3 → ℝ}
    (hvp : ContDiffOn ℝ 1 v_plus (openTube d δ)) (hvm : ContDiffOn ℝ 1 v_minus (openTube d δ))
    (hpp : ContinuousOn p_plus (openTube d δ)) (hpm : ContinuousOn p_minus (openTube d δ)) :
    ContinuousOn (sharpStressJump η d v_plus v_minus p_plus p_minus) (levelSet d 0) := by
  have hU := isOpen_openTube hcont δ
  have hS_sub : levelSet d 0 ⊆ openTube d δ := levelSet_subset_openTube (abs_zero.trans_lt hδ)
  have hgd : ContinuousOn (gradient d) (openTube d δ) :=
    (contDiffOn_gradient_of_contDiffOn (n := 1) hU hC2).continuousOn
  have hsub : ContinuousOn (fun x ↦
      cauchyStress η v_plus p_plus x - cauchyStress η v_minus p_minus x) (openTube d δ) :=
    (continuousOn_cauchyStress' hU hvp hpp).sub (continuousOn_cauchyStress' hU hvm hpm)
  rw [show sharpStressJump η d v_plus v_minus p_plus p_minus = fun x ↦
      matVecMul (cauchyStress η v_plus p_plus x - cauchyStress η v_minus p_minus x) (gradient d x)
    from funext (sharpStressJump_def η d v_plus v_minus p_plus p_minus)]
  exact (continuousOn_matVecMul' hsub hgd).mono hS_sub

private lemma continuousOn_tube_curv_terms' {d : E3 → ℝ} {δ₀ : ℝ}
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (openTube d δ₀)) :
    ContinuousOn (extMeanCurv d) (openTube d δ₀) ∧
      ContinuousOn (extGaussCurv d) (openTube d δ₀) ∧
      ContinuousOn (surfaceLaplacian d (extMeanCurv d)) (openTube d δ₀) := by
  have hU₀ := isOpen_openTube hcont δ₀
  have hC2 : ContDiffOn ℝ 2 d (openTube d δ₀) := hC4.of_le (by norm_num)
  have hH_c2 : ContDiffOn ℝ 2 (extMeanCurv d) (openTube d δ₀) := by
    rw [show extMeanCurv d = fun x ↦ -(euclideanHessian d x).trace from
      funext (extMeanCurv_def d)]
    have htr (i : Fin 3) : ContDiffOn ℝ 2 (fun x ↦ euclideanHessian d x i i) (openTube d δ₀) :=
      contDiffOn_euclideanHessian_apply hU₀ hC4 i i
    rw [show (fun x ↦ -(euclideanHessian d x).trace) = fun x ↦
        -(euclideanHessian d x 0 0 + euclideanHessian d x 1 1 + euclideanHessian d x 2 2) from
      funext fun x ↦ by simp [Matrix.trace, Fin.sum_univ_three, add_assoc]]
    exact (((htr 0).add (htr 1)).add (htr 2)).neg
  have hgd := contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ (hC4.of_le (by norm_num))
  have hgH := contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ hH_c2
  have htan : ContDiffOn ℝ 1 (tangentialGrad d (extMeanCurv d)) (openTube d δ₀) := by
    rw [show tangentialGrad d (extMeanCurv d) = fun x ↦
        gradient (extMeanCurv d) x - ⟪gradient d x, gradient (extMeanCurv d) x⟫ • gradient d x
      from funext (tangentialGrad_eq_sub d (extMeanCurv d))]
    exact hgH.sub ((hgd.inner ℝ hgH).smul hgd)
  have hdiv : ContinuousOn (surfaceLaplacian d (extMeanCurv d)) (openTube d δ₀) := by
    rw [show surfaceLaplacian d (extMeanCurv d) = fun x ↦
        ∑ i : Fin 3, fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
          (EuclideanSpace.single i 1) from
      funext fun x ↦ by rw [surfaceLaplacian_def, euclideanDiv_def]]
    have hsum : (fun x ↦
        ∑ i : Fin 3, fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
          (EuclideanSpace.single i 1)) = fun x ↦
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 1) x (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y 2) x (EuclideanSpace.single 2 1) :=
      funext fun x ↦ by simp [Fin.sum_univ_three, add_assoc]
    have hcomp (i : Fin 3) : ContinuousOn
        (fun x ↦ fderiv ℝ (fun y ↦ tangentialGrad d (extMeanCurv d) y i) x
          (EuclideanSpace.single i 1)) (openTube d δ₀) :=
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn
        htan).continuousOn_fderiv_of_isOpen hU₀ le_rfl).clm_apply continuousOn_const
    rw [hsum]; exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  exact ⟨hH_c2.continuousOn, continuousOn_extGaussCurv hcont hC2, hdiv⟩

private lemma continuousOn_sharpWillmoreForce' {C : ℝ} {d : E3 → ℝ} {δ₀ : ℝ}
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (openTube d δ₀)) :
    ContinuousOn (sharpWillmoreForce C d) (openTube d δ₀) := by
  have hU₀ := isOpen_openTube hcont δ₀
  obtain ⟨hH_c, hK_c, hlap_c⟩ := continuousOn_tube_curv_terms' hcont hC4
  have hgd_c :=
    (contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ (hC4.of_le (by norm_num))).continuousOn
  rw [show sharpWillmoreForce C d = fun x ↦
      (-C * (2 * surfaceLaplacian d (extMeanCurv d) x +
        extMeanCurv d x * (extMeanCurv d x ^ 2 - 4 * extGaussCurv d x))) • gradient d x from
    funext (sharpWillmoreForce_def C d)]
  exact (continuousOn_const.mul ((continuousOn_const.mul hlap_c).add
    (hH_c.mul ((hH_c.pow 2).sub (continuousOn_const.mul hK_c))))).smul hgd_c

private lemma continuousOn_sharpSurfaceTensionForce' {Cγ : ℝ} {d : E3 → ℝ} {δ₀ : ℝ}
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ₀)) :
    ContinuousOn (sharpSurfaceTensionForce Cγ d) (openTube d δ₀) := by
  have hU₀ := isOpen_openTube hcont δ₀
  have hH_c := continuousOn_extMeanCurv hcont hC2
  have hgd_c := (contDiffOn_gradient_of_contDiffOn (n := 1) hU₀ hC2).continuousOn
  rw [show sharpSurfaceTensionForce Cγ d = fun x ↦ (Cγ * extMeanCurv d x) • gradient d x from
    funext (sharpSurfaceTensionForce_def Cγ d)]
  exact (continuousOn_const.mul hH_c).smul hgd_c

private lemma integrableOn_levelSet_compact_vec' {S : Set E3} (hS_comp : IsCompact S)
    (hS_fin : μHE[2] S < ⊤) {V : Type*} [NormedAddCommGroup V]
    {g : E3 → V} (hg : ContinuousOn g S) : IntegrableOn g S μHE[2] := by
  obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hg
  exact (integrableOn_const hS_fin.ne (C := max M 0)).mono'
    (hg.aestronglyMeasurable hS_comp.isClosed.measurableSet)
    ((ae_restrict_mem hS_comp.isClosed.measurableSet).mono fun y hy ↦
      (hM y hy).trans (le_max_left _ _))

private lemma sharpCouplingIntCortex_cont_and_grad {S U : Set E3} (hS_comp : IsCompact S)
    (hS_fin : μHE[2] S < ⊤) (hU : IsOpen U) {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {dC ρa₀ : E3 → ℝ} (hdC_grad : ContinuousOn (gradient dC) S)
    (hρa_cont : ContinuousOn ρa₀ S) :
    ContinuousOn (sharpCouplingIntCortex S c dC ρa₀) U ∧
      ContinuousOn (gradient (sharpCouplingIntCortex S c dC ρa₀)) U := by
  have hgy := (contDiff_partials_of_contDiff_coupling (k := 0) hc).2.1.continuous
  have hS_meas := hS_comp.isClosed.measurableSet
  have hmap : ContinuousOn (fun p : E3 × E3 ↦ (p.2, p.1, ρa₀ p.2, gradient dC p.2)) (U ×ˢ S) :=
    continuousOn_snd.prodMk (continuousOn_fst.prodMk
      ((hρa_cont.comp continuousOn_snd mapsTo_snd_prod).prodMk
        (hdC_grad.comp continuousOn_snd mapsTo_snd_prod)))
  have hdiff : ∀ y ∈ U, HasGradientAt (sharpCouplingIntCortex S c dC ρa₀)
      (∫ x in S, gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y ∂μHE[2]) y := fun y hy ↦ by
    rw [show sharpCouplingIntCortex S c dC ρa₀ =
        fun z ↦ ∫ x in S, c x z (ρa₀ x) (gradient dC x) ∂μHE[2] from
      funext (sharpCouplingIntCortex_def S c dC ρa₀)]
    exact hasGradientAt_surfaceIntegral_compact hS_comp hS_fin hU hy
      (F := fun z x ↦ c x z (ρa₀ x) (gradient dC x)) (hc.continuous.comp_continuousOn hmap)
      (fun x _ z _ ↦ (((hc.comp ((contDiff_const (c := x)).prodMk (contDiff_id.prodMk
        (contDiff_const (c := (ρa₀ x, gradient dC x)))))).contDiffAt).differentiableAt
          one_ne_zero))
      (hgy.comp_continuousOn hmap)
  have hint_c : ContinuousOn
      (fun y ↦ ∫ x in S, gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y ∂μHE[2]) U := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]; intro η hη
    by_cases hS0 : μHE[2] S = 0
    · exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [Measure.restrict_eq_zero.mpr hS0, hη]⟩
    · have hS_pos : 0 < (μHE[2] S).toReal := ENNReal.toReal_pos hS0 hS_fin.ne
      obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hy₀)
      have huc := ((isCompact_closedBall y₀ r).prod hS_comp).uniformContinuousOn_of_continuous
        ((hgy.comp_continuousOn hmap).mono (Set.prod_mono_left hr_sub))
      obtain ⟨δu, hδu, hdu⟩ := Metric.uniformContinuousOn_iff.mp huc
        (η / (2 * (μHE[2] S).toReal)) (by positivity)
      have hcb (y : E3) (hy : y ∈ Metric.closedBall y₀ r) : IntegrableOn
          (fun x ↦ gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y) S μHE[2] :=
        integrableOn_levelSet_compact_vec' hS_comp hS_fin
          ((hgy.comp_continuousOn hmap).mono (Set.prod_mono_left hr_sub) |>.comp
            (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hy, hx⟩)
      refine ⟨min r δu, lt_min hr hδu, fun y _ hdy ↦ ?_⟩
      have hy_cb : y ∈ Metric.closedBall y₀ r :=
        Metric.mem_closedBall.mpr (hdy.le.trans (min_le_left _ _))
      have hy0_cb : y₀ ∈ Metric.closedBall y₀ r := Metric.mem_closedBall_self hr.le
      rw [dist_eq_norm, ← integral_sub (hcb y hy_cb) (hcb y₀ hy0_cb)]
      calc ‖∫ x in S, (gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y -
              gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y₀) ∂μHE[2]‖
          ≤ ∫ _ in S, η / (2 * (μHE[2] S).toReal) ∂μHE[2] :=
            (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
              ((hcb y hy_cb).sub (hcb y₀ hy0_cb)).norm (integrableOn_const hS_fin.ne)
              hS_meas fun x hx ↦ by
                have hlt := hdu (y, x) ⟨hy_cb, hx⟩ (y₀, x) ⟨hy0_cb, hx⟩
                  (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
                      exact hdy.trans_le (min_le_right _ _))
                exact (dist_eq_norm (E := E3) _ _ ▸ hlt).le
        _ = η / 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]; field_simp [hS_pos.ne']
        _ < η := half_lt_self hη
  exact ⟨fun y hy ↦ (hdiff y hy).continuousAt.continuousWithinAt,
    hint_c.congr fun y hy ↦ (hdiff y hy).gradient⟩

private lemma continuousOn_sharpMembrJumpRHS {dM dC : E3 → ℝ} {δM δC : ℝ}
    (hδM : 0 < δM) (hδC : 0 < δC) (CβM CγM : ℝ)
    (hdM_cont : Continuous dM) (hdM_C4 : ContDiffOn ℝ 4 dM (openTube dM δM))
    (hdC_cont : Continuous dC) (hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC))
    (hdC_eik : IsEikonalOn dC (openTube dC δC)) (hdC_comp : IsCompact (levelSet dC 0))
    {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {ρa₀ : E3 → ℝ} (hρa_cont : ContinuousOn ρa₀ (levelSet dC 0)) :
    ContinuousOn (sharpMembrJumpRHS CβM CγM (levelSet dC 0) c dM dC ρa₀) (levelSet dM 0) := by
  have hUM := isOpen_openTube hdM_cont δM
  have hUC := isOpen_openTube hdC_cont δC
  have hGM_sub : levelSet dM 0 ⊆ openTube dM δM := levelSet_subset_openTube (abs_zero.trans_lt hδM)
  have hSC_sub : levelSet dC 0 ⊆ openTube dC δC := levelSet_subset_openTube (abs_zero.trans_lt hδC)
  have hSC_fin := levelSet_zero_hausdorffMeasure_lt_top hδC hdC_cont hdC_C2 hdC_eik hdC_comp
  have hgdC_c : ContinuousOn (gradient dC) (levelSet dC 0) :=
    ((contDiffOn_gradient_of_contDiffOn (n := 1) hUC hdC_C2).continuousOn).mono hSC_sub
  obtain ⟨hCS_c, hCS_gc⟩ := sharpCouplingIntCortex_cont_and_grad hdC_comp hSC_fin hUM hc hgdC_c
    hρa_cont
  have hW_c := (continuousOn_sharpWillmoreForce' (C := CβM) hdM_cont hdM_C4).mono hGM_sub
  have hS_c := (continuousOn_sharpSurfaceTensionForce' (Cγ := CγM) hdM_cont
    (hdM_C4.of_le (by norm_num))).mono hGM_sub
  have hHM_c := (continuousOn_extMeanCurv hdM_cont (hdM_C4.of_le (by norm_num))).mono hGM_sub
  have hgdM_c := ((contDiffOn_gradient_of_contDiffOn (n := 1) hUM
    (hdM_C4.of_le (by norm_num))).continuousOn).mono hGM_sub
  rw [show sharpMembrJumpRHS CβM CγM (levelSet dC 0) c dM dC ρa₀ = fun y ↦
      sharpWillmoreForce CβM dM y + sharpSurfaceTensionForce CγM dM y -
        ⟪gradient (sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀) y, gradient dM y⟫ •
          gradient dM y +
        (extMeanCurv dM y * sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ y) • gradient dM y
      from funext (sharpMembrJumpRHS_def CβM CγM (levelSet dC 0) c dM dC ρa₀)]
  exact (((hW_c.add hS_c).sub (((hCS_gc.mono hGM_sub).inner (𝕜 := ℝ) hgdM_c).smul hgdM_c)).add
    ((hHM_c.mul (hCS_c.mono hGM_sub)).smul hgdM_c))

private lemma sharpMembrKernel_cont_and_grad {Φ : E3 → E3 → ℝ → E3 → ℝ}
    (hΦ1 : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2))
    {G U : Set E3} (hG_comp : IsCompact G) (hG_fin : μHE[2] G < ⊤) (hU : IsOpen U)
    {dC ρa₀ : E3 → ℝ} (hdC_C2 : ContDiffOn ℝ 2 dC U) (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ U) :
    (∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ ∫ y in G, Φ w y (ρa₀ w) (gradient dC w) ∂μHE[2]) z) ∧
    ContinuousOn (fun z ↦ ∫ y in G, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2]) U ∧
    ContinuousOn (gradient (fun z ↦ ∫ y in G, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2])) U := by
  obtain ⟨hgx, _, hcr, hgν⟩ := contDiff_partials_of_contDiff_coupling (k := 0) hΦ1
  have hgdC_C1 := contDiffOn_gradient_of_contDiffOn (n := 1) hU hdC_C2
  have hhess_c : ContinuousOn (euclideanHessian dC) U :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      have hi : ContDiffOn ℝ 1 (fun z ↦ gradient dC z i) U :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn hgdC_C1
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous
        |>.comp_continuousOn (hi.continuousOn_fderiv_of_isOpen hU le_rfl)).congr
        fun x _ ↦ euclideanHessian_apply dC x i j
  have hmap : ContinuousOn (fun p : E3 × E3 ↦ (p.1, p.2, ρa₀ p.1, gradient dC p.1)) (U ×ˢ G) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk
      ((hρa₀_C1.continuousOn.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (hgdC_C1.continuousOn.comp continuousOn_fst mapsTo_fst_prod)))
  have hcomp_pt (y z : E3) (hz : z ∈ U) :=
    sharp_composite_gradient_eq (Φ := Φ) (y := y) ((hdC_C2 z hz).contDiffAt (hU.mem_nhds hz))
      (((hρa₀_C1 z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (((hΦ1.comp (contDiff_fst.prodMk ((contDiff_const (c := y)).prodMk
        contDiff_snd))).contDiffAt).differentiableAt one_ne_zero)
  have hgrad_sum : ContinuousOn (fun p : E3 × E3 ↦
      gradient (fun w ↦ Φ w p.2 (ρa₀ p.1) (gradient dC p.1)) p.1 +
        deriv (fun r ↦ Φ p.1 p.2 r (gradient dC p.1)) (ρa₀ p.1) • gradient ρa₀ p.1 +
        matVecMul (euclideanHessian dC p.1)
          (gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1))) (U ×ˢ G) := by
    have hmv : ContinuousOn (fun p : E3 × E3 ↦ matVecMul (euclideanHessian dC p.1)
        (gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1))) (U ×ˢ G) := by
      have heq : (fun p : E3 × E3 ↦ matVecMul (euclideanHessian dC p.1)
          (gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1))) = fun p ↦
          ∑ i : Fin 3, (∑ j : Fin 3, euclideanHessian dC p.1 i j *
            gradient (fun ν ↦ Φ p.1 p.2 (ρa₀ p.1) ν) (gradient dC p.1) j) •
              stdBasisVec i := funext fun p ↦ by
        ext k; simp [matVecMul_apply, Finset.sum_apply, stdBasisVec_apply]
      rw [heq]
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_finsetSum Finset.univ
        fun j _ ↦ ((((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
          (hhess_c.comp continuousOn_fst mapsTo_fst_prod)).mul
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn
            (hgν.continuous.comp_continuousOn hmap)))).smul continuousOn_const
    exact ((hgx.continuous.comp_continuousOn hmap).add ((hcr.continuous.comp_continuousOn hmap).smul
      ((contDiffOn_gradient_of_contDiffOn hU hρa₀_C1).continuousOn.comp continuousOn_fst
        mapsTo_fst_prod))).add hmv
  have hhd_at (z : E3) (hz : z ∈ U) :=
    hasGradientAt_surfaceIntegral_compact hG_comp hG_fin hU hz
      (F := fun z y ↦ Φ z y (ρa₀ z) (gradient dC z)) (hΦ1.continuous.comp_continuousOn hmap)
      (fun y _ w hw ↦ (hcomp_pt y w hw).1) (hgrad_sum.congr fun p hp ↦ (hcomp_pt p.2 p.1 hp.1).2)
  have hG_meas := hG_comp.isClosed.measurableSet
  have hgrad_c : ContinuousOn
      (gradient (fun z ↦ ∫ y in G, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2])) U := by
    let F_g : E3 → E3 → E3 := fun z y ↦ gradient (fun w ↦ Φ w y (ρa₀ w) (gradient dC w)) z
    have hFg_c : ContinuousOn (fun p : E3 × E3 ↦ F_g p.1 p.2) (U ×ˢ G) :=
      hgrad_sum.congr fun p hp ↦ (hcomp_pt p.2 p.1 hp.1).2
    have hint_c : ContinuousOn (fun z ↦ ∫ y in G, F_g z y ∂μHE[2]) U := by
      intro z₀ hz₀; rw [Metric.continuousWithinAt_iff]; intro η hη
      by_cases hG0 : μHE[2] G = 0
      · exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [Measure.restrict_eq_zero.mpr hG0, hη]⟩
      · have hG_pos : 0 < (μHE[2] G).toReal := ENNReal.toReal_pos hG0 hG_fin.ne
        obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
        have huc := ((isCompact_closedBall z₀ r).prod hG_comp).uniformContinuousOn_of_continuous
          (hFg_c.mono (Set.prod_mono_left hr_sub))
        obtain ⟨δu, hδu, hdu⟩ := Metric.uniformContinuousOn_iff.mp huc
          (η / (2 * (μHE[2] G).toReal)) (by positivity)
        have hcb (z : E3) (hz : z ∈ Metric.closedBall z₀ r) : IntegrableOn (F_g z) G μHE[2] :=
          integrableOn_levelSet_compact_vec' hG_comp hG_fin
            ((hFg_c.mono (Set.prod_mono_left hr_sub)).comp
              (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hz, hy⟩)
        refine ⟨min r δu, lt_min hr hδu, fun z _ hdz ↦ ?_⟩
        have hz_cb : z ∈ Metric.closedBall z₀ r :=
          Metric.mem_closedBall.mpr (hdz.le.trans (min_le_left _ _))
        have hz0_cb : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
        rw [dist_eq_norm, ← integral_sub (hcb z hz_cb) (hcb z₀ hz0_cb)]
        calc ‖∫ y in G, (F_g z y - F_g z₀ y) ∂μHE[2]‖
            ≤ ∫ _ in G, η / (2 * (μHE[2] G).toReal) ∂μHE[2] :=
              (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
                ((hcb z hz_cb).sub (hcb z₀ hz0_cb)).norm (integrableOn_const hG_fin.ne)
                hG_meas fun y hy ↦ by
                  have hlt := hdu (z, y) ⟨hz_cb, hy⟩ (z₀, y) ⟨hz0_cb, hy⟩
                    (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
                        exact hdz.trans_le (min_le_right _ _))
                  exact (dist_eq_norm (E := E3) _ _ ▸ hlt).le
          _ = η / 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]; field_simp [hG_pos.ne']
          _ < η := half_lt_self hη
    exact hint_c.congr fun z hz ↦ (hhd_at z hz).gradient
  exact ⟨fun z hz ↦ (hhd_at z hz).differentiableAt,
    fun z hz ↦ (hhd_at z hz).continuousAt.continuousWithinAt, hgrad_c⟩

private lemma continuousOn_sharpCortexJumpRHS {dM dC : E3 → ℝ} {δM δC : ℝ}
    (hδM : 0 < δM) (hδC : 0 < δC) (CβC CγC : ℝ)
    (hdM_cont : Continuous dM) (hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM))
    (hdM_eik : IsEikonalOn dM (openTube dM δM)) (hdM_comp : IsCompact (levelSet dM 0))
    (hdC_cont : Continuous dC) (hdC_C4 : ContDiffOn ℝ 4 dC (openTube dC δC))
    {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 2 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {ρa₀ : E3 → ℝ} (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC)) :
    ContinuousOn (sharpCortexJumpRHS CβC CγC (levelSet dM 0) c dC ρa₀) (levelSet dC 0) := by
  have hUC := isOpen_openTube hdC_cont δC
  have hSC_sub : levelSet dC 0 ⊆ openTube dC δC := levelSet_subset_openTube (abs_zero.trans_lt hδC)
  have hGM_fin := levelSet_zero_hausdorffMeasure_lt_top hδM hdM_cont hdM_C2 hdM_eik hdM_comp
  have hC2 := hdC_C4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hgdC_c := (contDiffOn_gradient_of_contDiffOn (n := 1) hUC hC2).continuousOn
  have hc1 : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    hc.of_le (by norm_num)
  obtain ⟨_, _, hcr_1, hgν_1⟩ := contDiff_partials_of_contDiff_coupling (k := 1) hc
  have hcr_1' : ContDiff ℝ 1
      (fun p : E3 × E3 × ℝ × E3 ↦ deriv (fun r ↦ c p.1 p.2.1 r p.2.2.2) p.2.2.1) :=
    hcr_1.of_le (by norm_num)
  obtain ⟨_, hCM_c, hCM_gc⟩ := sharpMembrKernel_cont_and_grad hc1 hdM_comp hGM_fin hUC hC2 hρa₀_C1
  obtain ⟨_, hdr_c, hdr_gc⟩ := sharpMembrKernel_cont_and_grad
    (Φ := fun x y r ν ↦ deriv (fun s ↦ c x y s ν) r) hcr_1' hdM_comp hGM_fin hUC hC2 hρa₀_C1
  have hCM_c' : ContinuousOn (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) (openTube dC δC) := by
    rwa [show sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ =
        fun z ↦ ∫ y in levelSet dM 0, c z y (ρa₀ z) (gradient dC z) ∂μHE[2] from
      funext (sharpCouplingIntMembr_def _ _ _ _)]
  have hCM_gc' : ContinuousOn
      (gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀)) (openTube dC δC) := by
    rwa [show sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ =
        fun z ↦ ∫ y in levelSet dM 0, c z y (ρa₀ z) (gradient dC z) ∂μHE[2] from
      funext (sharpCouplingIntMembr_def _ _ _ _)]
  have hW_vec_eq (j : Fin 3) :
      (fun z ↦ (∫ y in levelSet dM 0,
        gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) ∂μHE[2]) j) =
      fun z ↦ ∫ y in levelSet dM 0,
        gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) j ∂μHE[2] := funext fun z ↦ by
    let pr := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
    have hg_c : ContinuousOn (fun y : E3 ↦ gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z))
        (levelSet dM 0) :=
      hgν_1.continuous.comp_continuousOn (continuousOn_const.prodMk (continuousOn_id.prodMk
        (continuousOn_const.prodMk continuousOn_const)))
    simpa only [pr, Function.comp_def, PiLp.proj_apply] using
      (pr.integral_comp_comm (integrableOn_levelSet_compact_vec' hdM_comp hGM_fin hg_c)).symm
  have hcj_C1 (j : Fin 3) : ContDiff ℝ 1
      (fun p : E3 × E3 × ℝ × E3 ↦ gradient (fun w ↦ c p.1 p.2.1 p.2.2.1 w) p.2.2.2 j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp hgν_1).of_le (by norm_num)
  have hWj_props (j : Fin 3) :=
    sharpMembrKernel_cont_and_grad (Φ := fun x y r ν ↦ gradient (fun w ↦ c x y r w) ν j)
      (hcj_C1 j) hdM_comp hGM_fin hUC hC2 hρa₀_C1
  let W₀ : E3 → E3 := fun z ↦ ∫ y in levelSet dM 0,
    gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) ∂μHE[2]
  have hW₀_c : ContinuousOn W₀ (openTube dC δC) :=
    continuousOn_finsetSum Finset.univ (fun j _ ↦
      ((hWj_props j).2.1.congr fun z _ ↦ congrFun (hW_vec_eq j) z).smul
        continuousOn_const) |>.congr fun z _ ↦ (sum_smul_stdBasisVec (W₀ z)).symm
  have hW₀_diff (z : E3) (hz : z ∈ openTube dC δC) : DifferentiableAt ℝ W₀ z := by
    rw [show W₀ = fun w ↦ ∑ j : Fin 3, (W₀ w j) • stdBasisVec j from
      funext fun w ↦ (sum_smul_stdBasisVec (W₀ w)).symm]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (((hWj_props j).1 z hz).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ congrFun (hW_vec_eq j) w)).smul_const _
  have hW₀_div_c : ContinuousOn (tangentialDiv dC W₀) (openTube dC δC) := by
    have hdiv_eq : ∀ z ∈ openTube dC δC,
        tangentialDiv dC W₀ z =
          ∑ j : Fin 3, (gradient (fun w ↦ W₀ w j) z j -
            ⟪gradient dC z, gradient (fun w ↦ W₀ w j) z⟫ * gradient dC z j) := fun z hz ↦ by
      rw [← trace_transpose_ambientJacobianMat_mul_tangentProjMatrix dC (hW₀_diff z hz)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        ambientJacobianMat_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmv : matVecMul (tangentProjMatrix dC z) (gradient (fun w ↦ W₀ w j) z) j =
          ∑ i : Fin 3, gradient (fun w ↦ W₀ w j) z i * tangentProjMatrix dC z j i := by
        rw [matVecMul_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [← hmv, ← tangentialGrad_def, tangentialGrad_eq_sub, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
    have hsum_c : ContinuousOn (fun z ↦ ∑ j : Fin 3, (gradient (fun w ↦ W₀ w j) z j -
        ⟪gradient dC z, gradient (fun w ↦ W₀ w j) z⟫ * gradient dC z j))
        (openTube dC δC) := continuousOn_finsetSum Finset.univ fun j _ ↦ by
      have hgj_c : ContinuousOn (gradient (fun w ↦ W₀ w j)) (openTube dC δC) := by
        have heq : (fun w ↦ W₀ w j) = fun w ↦ ∫ y in levelSet dM 0,
            gradient (fun ν ↦ c w y (ρa₀ w) ν) (gradient dC w) j ∂μHE[2] := hW_vec_eq j
        rw [heq]; exact (hWj_props j).2.2
      exact
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn hgj_c).sub
          ((ContinuousOn.inner (𝕜 := ℝ) hgdC_c hgj_c).mul
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn hgdC_c))
    exact hsum_c.congr fun z hz ↦ hdiv_eq z hz
  have htan_dr_c : ContinuousOn (tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
      deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2])) (openTube dC δC) := by
    let dr : E3 → ℝ := fun z ↦ ∫ y in levelSet dM 0,
      deriv (fun s ↦ c z y s (gradient dC z)) (ρa₀ z) ∂μHE[2]
    exact (hdr_gc.sub ((ContinuousOn.inner (𝕜 := ℝ) hgdC_c hdr_gc).smul hgdC_c)).congr
      fun z _ ↦ tangentialGrad_eq_sub dC dr z
  have hW_c := continuousOn_sharpWillmoreForce' (C := CβC) hdC_cont hdC_C4
  have hS_c := continuousOn_sharpSurfaceTensionForce' (Cγ := CγC) hdC_cont hC2
  have hHC_c := continuousOn_extMeanCurv hdC_cont hC2
  rw [show sharpCortexJumpRHS CβC CγC (levelSet dM 0) c dC ρa₀ = fun x ↦
      sharpWillmoreForce CβC dC x + sharpSurfaceTensionForce CγC dC x -
        ⟪gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) x, gradient dC x⟫ •
          gradient dC x +
        (extMeanCurv dC x * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x) • gradient dC x -
        ((∫ y in levelSet dM 0, deriv (fun r ↦ c x y r (gradient dC x)) (ρa₀ x) ∂μHE[2]) *
          extMeanCurv dC x * ρa₀ x) • gradient dC x -
        ρa₀ x • tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
          deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2]) x -
        tangentialDiv dC W₀ x • gradient dC x -
        (extMeanCurv dC x * ⟪W₀ x, gradient dC x⟫) • gradient dC x from
      funext (sharpCortexJumpRHS_def CβC CγC (levelSet dM 0) c dC ρa₀)]
  exact (((((((hW_c.add hS_c).sub
    (((hCM_gc'.inner (𝕜 := ℝ) hgdC_c).smul hgdC_c))).add
    ((hHC_c.mul hCM_c').smul hgdC_c)).sub
    (((hdr_c.mul hHC_c).mul hρa₀_C1.continuousOn).smul hgdC_c)).sub
    (hρa₀_C1.continuousOn.smul htan_dr_c)).sub
    (hW₀_div_c.smul hgdC_c)).sub
    ((hHC_c.mul (hW₀_c.inner (𝕜 := ℝ) hgdC_c)).smul hgdC_c)).mono hSC_sub

/-- **Pointwise membrane normal stress-jump balance** (`Section 4.2.6`): pairing against arbitrary
continuous test vector fields $\xi$ on `closedTube dM δM` and applying the fundamental lemma of the
calculus of variations yields $-\llbracket \mathbb{T}\nu_\Gamma \rrbracket(y) =
\mathrm{sharpMembrJumpRHS}(y)$ for every $y \in \Gamma = \{d_M = 0\}$. -/
theorem membr_variational_stress_jump_balance {dM dC : E3 → ℝ} {δM δM₀ δC η βM γM : ℝ}
    (hδM : 0 < δM) (hδM₀ : δM < δM₀) (hδC : 0 < δC)
    (hdM_cont : Continuous dM) (hdM_C4 : ContDiffOn ℝ 4 dM (openTube dM δM₀))
    (hdM_eik : IsEikonalOn dM (openTube dM δM₀)) (hdM_comp : IsCompact (levelSet dM 0))
    (hdC_cont : Continuous dC) (hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC))
    (hdC_eik : IsEikonalOn dC (openTube dC δC)) (hdC_comp : IsCompact (levelSet dC 0))
    {p_gC p_M p_aux p_remW p_remG : ℝ → ℝ}
    (hp_gC_meas : Measurable p_gC) (hp_gC_int : Integrable p_gC)
    (hp_M_meas : Measurable p_M) (hp_M_int : Integrable p_M)
    (hp_aux_meas : Measurable p_aux) (hp_aux_int : Integrable p_aux)
    (hp_remW_meas : Measurable p_remW) (hp_remW_int : Integrable p_remW)
    (hp_remG_meas : Measurable p_remG) (hp_remG_int : Integrable p_remG)
    {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {vM_plus vM_minus : E3 → E3} {pM_plus pM_minus : E3 → ℝ}
    (hvMp : ContDiffOn ℝ 1 vM_plus (openTube dM δM))
    (hvMm : ContDiffOn ℝ 1 vM_minus (openTube dM δM))
    (hpMp : ContinuousOn pM_plus (openTube dM δM))
    (hpMm : ContinuousOn pM_minus (openTube dM δM))
    {τ dτ : E3 × ℝ → E3} {p_τ : ℝ → ℝ}
    (hdτ_cont : ContinuousOn dτ (openTube dM δM₀ ×ˢ univ))
    (hτ_deriv : ∀ y ∈ levelSet dM 0, ∀ z : ℝ, HasDerivAt (fun s ↦ τ (y, s)) (dτ (y, z)) z)
    (hp_τ_meas : Measurable p_τ) (hp_τ_int : Integrable p_τ)
    (hdτ_le : ∀ y ∈ levelSet dM 0, ∀ z : ℝ, ‖dτ (y, z)‖ ≤ p_τ z)
    (hτ_top : ∀ y ∈ levelSet dM 0, Tendsto (fun z ↦ τ (y, z)) atTop
      (𝓝 (matVecMul (cauchyStress η vM_plus pM_plus y) (gradient dM y))))
    (hτ_bot : ∀ y ∈ levelSet dM 0, Tendsto (fun z ↦ τ (y, z)) atBot
      (𝓝 (matVecMul (cauchyStress η vM_minus pM_minus y) (gradient dM y))))
    {φ ψ ρa rem_gC rem_curvM rem_gradM rem_W rem_G : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ}
    {q_aux : E3 × ℝ → ℝ}
    (hq_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_aux (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube dM δM₀ ×ˢ univ))
    (hq_le : ∀ y ∈ levelSet dM 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_aux (y, s)) z) * optimalProfileDeriv z| ≤ p_aux z)
    (hq_int_eq_zero : ∀ y ∈ levelSet dM 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_aux (y, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_aux (y, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_aux (y, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (y, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_aux (y, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_aux (y, z) *
          optimalProfileDeriv z))
    (hgC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      glEnergyDensity ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gC ε) (openTube dC δC))
    (hrem_gC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gC ε x| ≤ C₁ * |p_gC (dC x / ε)| + C₂ * ε)
    (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε) (openTube dC δC))
    (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |ρa ε x| ≤ R_ρ)
    (hρa_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ ρa q.1 q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (ρa₀ x₀)))
    (hνC_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
    (hνC_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (gradient dC x₀)))
    (hνM_cont : ∀ ε > 0, ContinuousOn (pfUnitNormal (φ ε)) (openTube dM δM))
    (hνM_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ y ∈ openTube dM δM, ‖pfUnitNormal (φ ε) y‖ ≤ Mν)
    (hνM_lim : ∀ y₀ ∈ levelSet dM 0,
      Tendsto (fun r : ℝ × E3 ↦ pfUnitNormal (φ r.1) r.2) (N0 ×ˢ 𝓝 y₀) (𝓝 (gradient dM y₀)))
    (hcurvM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      pfMeanCurv ε (φ ε) y = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 * extMeanCurv dM y +
        rem_curvM ε y)
    (hrem_curvM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvM ε) (openTube dM δM))
    (hrem_curvM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_curvM ε y| ≤ C₁ * |p_M (dM y / ε)| + C₂ * ε)
    (hgradM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      ε * ‖gradient (φ ε) y‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 + rem_gradM ε y)
    (hrem_gradM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradM ε) (openTube dM δM))
    (hrem_gradM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_gradM ε y| ≤ C₁ * |p_M (dM y / ε)| + C₂ * ε)
    {CW₁ CW₂ CG₁ CG₂ : ℝ}
    (hremW_cont : ∀ᶠ ε in N0, ContinuousOn (rem_W ε) (openTube dM δM))
    (hremW_le : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_W ε y| ≤ CW₁ * |p_remW (dM y / ε)| + CW₂ * ε)
    (hremG_cont : ∀ᶠ ε in N0, ContinuousOn (rem_G ε) (openTube dM δM))
    (hremG_le : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_G ε y| ≤ CG₁ * |p_remG (dM y / ε)| + CG₂ * ε)
    (hW_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube dM δM) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube dM δM,
        l2GradWillmore βM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
          βM * ε⁻¹ *
            ((-optimalProfileDeriv (dM x / ε) ^ 2 * surfaceLaplacian dM (extMeanCurv dM) x +
              2 * extMeanCurv dM x *
                deriv (fun s : ℝ ↦
                  -(extMeanCurv dM (closestPointMap dM x) ^ 2 -
                    4 * extGaussCurv dM (closestPointMap dM x)) * PhaseField.wangProfile s)
                  (dM x / ε) * optimalProfileDeriv (dM x / ε) +
              (optimalProfileDeriv (dM x / ε) ^ 2 *
                  (extMeanCurv dM x * (extMeanCurv dM x ^ 2 - 2 * extGaussCurv dM x)) +
                2 * (dM x / ε) * optimalProfileDeriv2 (dM x / ε) *
                  optimalProfileDeriv (dM x / ε) *
                  (extMeanCurv dM (closestPointMap dM x) *
                    (extMeanCurv dM (closestPointMap dM x) ^ 2 -
                      2 * extGaussCurv dM (closestPointMap dM x)))) +
              (-2 * optimalProfileDeriv (dM x / ε) ^ 2 *
                  (extMeanCurv dM x ^ 3 - 3 * extMeanCurv dM x * extGaussCurv dM x) -
                4 * (dM x / ε) * optimalProfileDeriv2 (dM x / ε) *
                  optimalProfileDeriv (dM x / ε) *
                  (extMeanCurv dM (closestPointMap dM x) ^ 3 -
                    3 * extMeanCurv dM (closestPointMap dM x) *
                      extGaussCurv dM (closestPointMap dM x))) -
              linearizedAllenCahnOp (fun s ↦ q_aux (closestPointMap dM x, s)) (dM x / ε) *
                optimalProfileDeriv (dM x / ε)) * ⟪pfUnitNormal (φ ε) x, ξ x⟫) +
            rem_W ε x)
    (hGL_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube dM δM) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube dM δM,
        l2GradGL γM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫ =
          ε⁻¹ * optimalProfileDeriv (dM x / ε) ^ 2 *
              (γM * extMeanCurv dM x * ⟪pfUnitNormal (φ ε) x, ξ x⟫) +
            rem_G ε x)
    (hmatch : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube dM δM) →
      ∀ᶠ ε in N0,
        ε⁻¹ * ∫ x in openTube dM δM, ⟪-dτ (closestPointMap dM x, dM x / ε), ξ x⟫ =
          (∫ x in openTube dM δM,
              l2GradWillmore βM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫) +
            (∫ x in openTube dM δM, l2GradGL γM ε (φ ε) x * ⟪gradient (φ ε) x, ξ x⟫) +
            membrCouplingPairingA (openTube dM δM) (openTube dC δC) ε c (φ ε) (ψ ε) (ρa ε) ξ +
            membrCouplingPairingB (openTube dM δM) (openTube dC δC) ε c (φ ε) (ψ ε) (ρa ε) ξ) :
    ∀ y ∈ levelSet dM 0,
      -sharpStressJump η dM vM_plus vM_minus pM_plus pM_minus y =
        sharpMembrJumpRHS (βM * PhaseField.surfaceTensionConst / 2)
          (γM * PhaseField.surfaceTensionConst) (levelSet dC 0)
          (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν) dM dC ρa₀ y := by
  have hsubM := (openTube_subset_closedTube dM δM).trans (closedTube_subset_openTube_of_lt hδM₀)
  have hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM₀) := hdM_C4.of_le (by norm_num)
  have hdM_C4δ : ContDiffOn ℝ 4 dM (openTube dM δM) := hdM_C4.mono hsubM
  have hF_cont : ContinuousOn (fun y ↦ -sharpStressJump η dM vM_plus vM_minus pM_plus pM_minus y)
      (levelSet dM 0) :=
    (continuousOn_sharpStressJump hδM hdM_cont (hdM_C2.mono hsubM) hvMp hvMm hpMp hpMm).neg
  have hcZ : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦
      PhaseField.surfaceTensionConst ^ 2 * c p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    contDiff_const.mul hc
  have hG_cont : ContinuousOn (sharpMembrJumpRHS (βM * PhaseField.surfaceTensionConst / 2)
      (γM * PhaseField.surfaceTensionConst) (levelSet dC 0)
      (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν) dM dC ρa₀)
      (levelSet dM 0) :=
    continuousOn_sharpMembrJumpRHS hδM hδC _ _ hdM_cont hdM_C4δ hdC_cont hdC_C2 hdC_eik hdC_comp
      hcZ (continuousOn_of_tendsto_prod_nhds hρa_lim)
  intro y hy
  refine pointwise_eq_of_variational_pairing_levelSet hδM hdM_cont (hdM_C2.mono hsubM)
    (hdM_eik.mono hsubM) hdM_comp hF_cont hG_cont (fun ξ hξ ↦ ?_) hy
  have hpair := tendsto_membr_variational_jump hδM hδM₀ hδC hdM_cont hdM_C4 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gC_meas hp_gC_int hp_M_meas hp_M_int hp_aux_meas hp_aux_int
    hp_remW_meas hp_remW_int hp_remG_meas hp_remG_int hc hdτ_cont hτ_deriv hp_τ_meas hp_τ_int
    hdτ_le hτ_top hτ_bot hq_cont hq_le hq_int_eq_zero hgC_decomp hrem_gC_cont hrem_gC_bdd hρa_cont
    hρa_bdd hρa_lim hνC_cont hνC_lim hνM_cont hνM_bdd hνM_lim hcurvM_decomp hrem_curvM_cont
    hrem_curvM_bdd hgradM_decomp hrem_gradM_cont hrem_gradM_bdd hremW_cont hremW_le hremG_cont
    hremG_le hξ (hW_decomp ξ hξ) (hGL_decomp ξ hξ) (hmatch ξ hξ)
  rw [← hpair, ← integral_neg]
  exact setIntegral_congr_fun (isClosed_levelSet hdM_cont 0).measurableSet fun z _ ↦
    inner_neg_left _ _

/-- **Pointwise cortex normal stress-jump balance** (`Section 4.2.6`): pairing against arbitrary
continuous test vector fields $\xi$ on `closedTube dC δC` and applying the fundamental lemma of the
calculus of variations yields $-\llbracket \mathbb{T}\nu_\Sigma \rrbracket(x) =
\mathrm{sharpCortexJumpRHS}(x)$ for every $x \in \Sigma = \{d_C = 0\}$. -/
theorem cortex_variational_stress_jump_balance {dM dC : E3 → ℝ} {δM δC δC₀ η βC γC : ℝ}
    (hδM : 0 < δM) (hδC : 0 < δC) (hδC₀ : δC < δC₀)
    (hdM_cont : Continuous dM) (hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM))
    (hdM_eik : IsEikonalOn dM (openTube dM δM)) (hdM_comp : IsCompact (levelSet dM 0))
    (hdC_cont : Continuous dC) (hdC_C4 : ContDiffOn ℝ 4 dC (openTube dC δC₀))
    (hdC_eik : IsEikonalOn dC (openTube dC δC₀)) (hdC_comp : IsCompact (levelSet dC 0))
    {p_gM p_C p_aux p_remW p_remG : ℝ → ℝ}
    (hp_gM_meas : Measurable p_gM) (hp_gM_int : Integrable p_gM)
    (hp_C_meas : Measurable p_C) (hp_C_int : Integrable p_C)
    (hp_aux_meas : Measurable p_aux) (hp_aux_int : Integrable p_aux)
    (hp_remW_meas : Measurable p_remW) (hp_remW_int : Integrable p_remW)
    (hp_remG_meas : Measurable p_remG) (hp_remG_int : Integrable p_remG)
    {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 2 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {vC_plus vC_minus : E3 → E3} {pC_plus pC_minus : E3 → ℝ}
    (hvCp : ContDiffOn ℝ 1 vC_plus (openTube dC δC))
    (hvMm : ContDiffOn ℝ 1 vC_minus (openTube dC δC))
    (hpCp : ContinuousOn pC_plus (openTube dC δC))
    (hpCm : ContinuousOn pC_minus (openTube dC δC))
    {τ dτ : E3 × ℝ → E3} {p_τ : ℝ → ℝ}
    (hdτ_cont : ContinuousOn dτ (openTube dC δC₀ ×ˢ univ))
    (hτ_deriv : ∀ x ∈ levelSet dC 0, ∀ z : ℝ, HasDerivAt (fun s ↦ τ (x, s)) (dτ (x, z)) z)
    (hp_τ_meas : Measurable p_τ) (hp_τ_int : Integrable p_τ)
    (hdτ_le : ∀ x ∈ levelSet dC 0, ∀ z : ℝ, ‖dτ (x, z)‖ ≤ p_τ z)
    (hτ_top : ∀ x ∈ levelSet dC 0, Tendsto (fun z ↦ τ (x, z)) atTop
      (𝓝 (matVecMul (cauchyStress η vC_plus pC_plus x) (gradient dC x))))
    (hτ_bot : ∀ x ∈ levelSet dC 0, Tendsto (fun z ↦ τ (x, z)) atBot
      (𝓝 (matVecMul (cauchyStress η vC_minus pC_minus x) (gradient dC x))))
    {φ ψ ρa rem_gM rem_gC rem_curvC rem_gradC rem_W rem_G : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ}
    {q_aux : E3 × ℝ → ℝ}
    (hq_cont : ContinuousOn (fun p : E3 × ℝ ↦
      -(linearizedAllenCahnOp (fun s ↦ q_aux (p.1, s)) p.2) * optimalProfileDeriv p.2)
      (openTube dC δC₀ ×ˢ univ))
    (hq_le : ∀ x ∈ levelSet dC 0, ∀ z : ℝ,
      |-(linearizedAllenCahnOp (fun s ↦ q_aux (x, s)) z) * optimalProfileDeriv z| ≤ p_aux z)
    (hq_int_eq_zero : ∀ x ∈ levelSet dC 0,
      (∀ z : ℝ, DifferentiableAt ℝ (fun s ↦ q_aux (x, s)) z) ∧
        (∀ z : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ q_aux (x, s))) z) ∧
        Integrable (fun z ↦ deriv (deriv (fun s ↦ q_aux (x, s))) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (x, s)) z * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ deriv (fun s ↦ q_aux (x, s)) z * optimalProfileDeriv z) ∧
        Integrable (fun z ↦ q_aux (x, z) * optimalProfileDeriv2 z) ∧
        Integrable (fun z ↦ q_aux (x, z) * optimalProfileDeriv3 z) ∧
        Integrable (fun z ↦ doubleWellDeriv2 (optimalProfile z) * q_aux (x, z) *
          optimalProfileDeriv z))
    (hgM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      glEnergyDensity ε (φ ε) y = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 + rem_gM ε y)
    (hrem_gM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gM ε) (openTube dM δM))
    (hrem_gM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_gM ε y| ≤ C₁ * |p_gM (dM y / ε)| + C₂ * ε)
    (hgC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      glEnergyDensity ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gC ε) (openTube dC δC))
    (hrem_gC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hψ_reg : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ContDiffAt ℝ 2 (ψ ε) x ∧ gradient (ψ ε) x ≠ 0 ∧ DifferentiableAt ℝ (ρa ε) x)
    (hψ_grad_cont : ∀ᶠ ε in N0, ContinuousOn (gradient (ψ ε)) (openTube dC δC))
    (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε) (openTube dC δC))
    (hρa_C1 : ∀ᶠ ε in N0, ContDiffOn ℝ 1 (ρa ε) (openTube dC δC))
    (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |ρa ε x| ≤ R_ρ)
    (hρa_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ ρa q.1 q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (ρa₀ x₀)))
    (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC₀))
    (horth : ∀ x ∈ levelSet dC 0, ⟪gradient ρa₀ x, gradient dC x⟫ = 0)
    (hρa_tgrad_bdd : ∃ R_gρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖matVecMul (pfTangentProj (ψ ε) x) (gradient (ρa ε) x)‖ ≤ R_gρ)
    (hρa_tgrad_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      matVecMul (pfTangentProj (ψ q.1) q.2) (gradient (ρa q.1) q.2))
      (N0 ×ˢ 𝓝 x₀) (𝓝 (tangentialGrad dC ρa₀ x₀)))
    (hJν_cont : ∀ᶠ ε in N0,
      ContinuousOn (ambientJacobianMat (pfUnitNormal (ψ ε))) (openTube dC δC))
    (hJν_bdd : ∃ R_J ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖ambientJacobianMat (pfUnitNormal (ψ ε)) x‖ ≤ R_J)
    (hJν_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      ambientJacobianMat (pfUnitNormal (ψ q.1)) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (euclideanHessian dC x₀)))
    (hrem_ρ : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |ε * ‖gradient (ψ ε) x‖ * ⟪gradient (ρa ε) x, gradient (ψ ε) x⟫| ≤
        C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hrem_Jν : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖(ε * ‖gradient (ψ ε) x‖) •
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x)‖ ≤
        C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hνC_cont : ∀ ε > 0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
    (hνC_bdd : ∃ Mν ≥ 0, ∀ ε > 0, ∀ x ∈ openTube dC δC, ‖pfUnitNormal (ψ ε) x‖ ≤ Mν)
    (hνC_lim : ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (gradient dC x₀)))
    (hcurvC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      pfMeanCurv ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 * extMeanCurv dC x +
        rem_curvC ε x)
    (hrem_curvC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvC ε) (openTube dC δC))
    (hrem_curvC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_curvC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hgradC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ε * ‖gradient (ψ ε) x‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gradC ε x)
    (hrem_gradC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradC ε) (openTube dC δC))
    (hrem_gradC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gradC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    {CW₁ CW₂ CG₁ CG₂ : ℝ}
    (hremW_cont : ∀ᶠ ε in N0, ContinuousOn (rem_W ε) (openTube dC δC))
    (hremW_le : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_W ε x| ≤ CW₁ * |p_remW (dC x / ε)| + CW₂ * ε)
    (hremG_cont : ∀ᶠ ε in N0, ContinuousOn (rem_G ε) (openTube dC δC))
    (hremG_le : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_G ε x| ≤ CG₁ * |p_remG (dC x / ε)| + CG₂ * ε)
    (hW_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube dC δC) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
        l2GradWillmore βC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫ =
          βC * ε⁻¹ *
            ((-optimalProfileDeriv (dC x / ε) ^ 2 * surfaceLaplacian dC (extMeanCurv dC) x +
              2 * extMeanCurv dC x *
                deriv (fun s : ℝ ↦
                  -(extMeanCurv dC (closestPointMap dC x) ^ 2 -
                    4 * extGaussCurv dC (closestPointMap dC x)) * PhaseField.wangProfile s)
                  (dC x / ε) * optimalProfileDeriv (dC x / ε) +
              (optimalProfileDeriv (dC x / ε) ^ 2 *
                  (extMeanCurv dC x * (extMeanCurv dC x ^ 2 - 2 * extGaussCurv dC x)) +
                2 * (dC x / ε) * optimalProfileDeriv2 (dC x / ε) *
                  optimalProfileDeriv (dC x / ε) *
                  (extMeanCurv dC (closestPointMap dC x) *
                    (extMeanCurv dC (closestPointMap dC x) ^ 2 -
                      2 * extGaussCurv dC (closestPointMap dC x)))) +
              (-2 * optimalProfileDeriv (dC x / ε) ^ 2 *
                  (extMeanCurv dC x ^ 3 - 3 * extMeanCurv dC x * extGaussCurv dC x) -
                4 * (dC x / ε) * optimalProfileDeriv2 (dC x / ε) *
                  optimalProfileDeriv (dC x / ε) *
                  (extMeanCurv dC (closestPointMap dC x) ^ 3 -
                    3 * extMeanCurv dC (closestPointMap dC x) *
                      extGaussCurv dC (closestPointMap dC x))) -
              linearizedAllenCahnOp (fun s ↦ q_aux (closestPointMap dC x, s)) (dC x / ε) *
                optimalProfileDeriv (dC x / ε)) * ⟪pfUnitNormal (ψ ε) x, ξ x⟫) +
            rem_W ε x)
    (hGL_decomp : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube dC δC) →
      ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
        l2GradGL γC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫ =
          ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 *
              (γC * extMeanCurv dC x * ⟪pfUnitNormal (ψ ε) x, ξ x⟫) +
            rem_G ε x)
    (hmatch : ∀ ξ : E3 → E3, ContinuousOn ξ (closedTube dC δC) →
      ∀ᶠ ε in N0,
        ε⁻¹ * ∫ x in openTube dC δC, ⟪-dτ (closestPointMap dC x, dC x / ε), ξ x⟫ =
          (∫ x in openTube dC δC,
              l2GradWillmore βC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫) +
            (∫ x in openTube dC δC, l2GradGL γC ε (ψ ε) x * ⟪gradient (ψ ε) x, ξ x⟫) +
            cortexCouplingPairingC (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
            cortexCouplingPairingD (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
            cortexCouplingPairingE (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
            activeLinkerPairingG (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ +
            activeLinkerPairingH (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) ξ) :
    ∀ x ∈ levelSet dC 0,
      -sharpStressJump η dC vC_plus vC_minus pC_plus pC_minus x =
        sharpCortexJumpRHS (βC * PhaseField.surfaceTensionConst / 2)
          (γC * PhaseField.surfaceTensionConst) (levelSet dM 0)
          (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν) dC ρa₀ x := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  have hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC₀) := hdC_C4.of_le (by norm_num)
  have hdC_C4δ : ContDiffOn ℝ 4 dC (openTube dC δC) := hdC_C4.mono hsubC
  have hF_cont : ContinuousOn (fun x ↦ -sharpStressJump η dC vC_plus vC_minus pC_plus pC_minus x)
      (levelSet dC 0) :=
    (continuousOn_sharpStressJump hδC hdC_cont (hdC_C2.mono hsubC) hvCp hvMm hpCp hpCm).neg
  have hcZ : ContDiff ℝ 2 (fun p : E3 × E3 × ℝ × E3 ↦
      PhaseField.surfaceTensionConst ^ 2 * c p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    contDiff_const.mul hc
  have hG_cont : ContinuousOn (sharpCortexJumpRHS (βC * PhaseField.surfaceTensionConst / 2)
      (γC * PhaseField.surfaceTensionConst) (levelSet dM 0)
      (fun x y r ν ↦ PhaseField.surfaceTensionConst ^ 2 * c x y r ν) dC ρa₀)
      (levelSet dC 0) :=
    continuousOn_sharpCortexJumpRHS hδM hδC _ _ hdM_cont hdM_C2 hdM_eik hdM_comp hdC_cont hdC_C4δ
      hcZ (hρa₀_C1.mono hsubC)
  intro x hx
  refine pointwise_eq_of_variational_pairing_levelSet hδC hdC_cont (hdC_C2.mono hsubC)
    (hdC_eik.mono hsubC) hdC_comp hF_cont hG_cont (fun ξ hξ ↦ ?_) hx
  have hpair := tendsto_cortex_variational_jump hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C4 hdC_eik hdC_comp hp_gM_meas hp_gM_int hp_C_meas hp_C_int hp_aux_meas hp_aux_int
    hp_remW_meas hp_remW_int hp_remG_meas hp_remG_int hc hdτ_cont hτ_deriv hp_τ_meas hp_τ_int
    hdτ_le hτ_top hτ_bot hq_cont hq_le hq_int_eq_zero hgM_decomp hrem_gM_cont hrem_gM_bdd hgC_decomp
    hrem_gC_cont hrem_gC_bdd hψ_reg hψ_grad_cont hρa_cont hρa_C1 hρa_bdd hρa_lim hρa₀_C1 horth
    hρa_tgrad_bdd hρa_tgrad_lim hJν_cont hJν_bdd hJν_lim hrem_ρ hrem_Jν hνC_cont hνC_bdd hνC_lim
    hcurvC_decomp hrem_curvC_cont hrem_curvC_bdd hgradC_decomp hrem_gradC_cont hrem_gradC_bdd
    hremW_cont hremW_le hremG_cont hremG_le hξ (hW_decomp ξ hξ) (hGL_decomp ξ hξ) (hmatch ξ hξ)
  rw [← hpair, ← integral_neg]
  exact setIntegral_congr_fun (isClosed_levelSet hdC_cont 0).measurableSet fun z _ ↦
    inner_neg_left _ _

end PointwiseStressJumps

end Papers.arxiv_2302_04612
