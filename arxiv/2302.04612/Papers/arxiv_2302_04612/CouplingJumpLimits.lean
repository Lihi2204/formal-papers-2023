module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import Papers.arxiv_2302_04612.CouplingIntegralLimits

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2302_04612.MomentumLimit

/-!
# Sharp-Interface Coupling Force Pairing Limits

Formalization of the sharp-interface limits for the seven variational coupling pairings
$\bar A_\varepsilon, \bar B_\varepsilon, \bar C_\varepsilon, \bar D_\varepsilon,
\bar E_\varepsilon, \bar G_\varepsilon, \bar H_\varepsilon$ (Section 4.2.5, L7915–8505) and
their curved concentric-spheres witness from Nöldner–Burger–Garcke (`arXiv:2302.04612v1`) in
$\mathbb{R}^3$, proved under standard Lean axioms.

## Main declarations

- **Sharp-interface coupling force limits**: `tendsto_membrCouplingPairingA_tube`,
  `tendsto_membrCouplingPairingB_tube`, `tendsto_cortexCouplingPairingC_tube`,
  `tendsto_cortexCouplingPairingD_tube`, `tendsto_cortexCouplingPairingE_tube`,
  `tendsto_activeLinkerPairingG_tube`, `tendsto_activeLinkerPairingH_tube`.
- **Curved concentric-spheres witness**: `concentricSpheres_tendsto_couplingIntCortex`,
  `concentricSpheres_membrCouplingPairingA_limit`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`), Section 4.2.5
(L7915–8505): `tendsto_membrCouplingPairingA_tube`–`tendsto_activeLinkerPairingH_tube`.

## Formalization notes

- **L7955, L8018, L8101, L8277, L8362, L8439, L8495**: Propagating the L7835 equipartition factor
  yields sharp-interface prefactors $\frac{3}{2}Z^2$ or $\frac{9}{4}Z^2$ in the paper; exact
  equipartition yields the uniform prefactor $Z^2$ across all seven pairings.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N0" => 𝓝[>] (0 : ℝ)

/-! ### 1. Sharp-interface coupling force limits ($\bar A_\varepsilon$–$\bar H_\varepsilon$) -/

section SharpCouplingForceLimits
private lemma sq_surfaceTension_integral_eq {S : Set E3} (g : E3 → ℝ) :
    surfaceTensionConst * (∫ z in S, surfaceTensionConst * g z ∂μHE[2]) =
      surfaceTensionConst ^ 2 * ∫ z in S, g z ∂μHE[2] := by
  rw [integral_const_mul, sq, mul_assoc]

private lemma neg_sq_surfaceTension_integral_eq {S : Set E3} (g : E3 → ℝ) :
    surfaceTensionConst * (∫ z in S, -(surfaceTensionConst * g z) ∂μHE[2]) =
      -(surfaceTensionConst ^ 2) * ∫ z in S, g z ∂μHE[2] := by
  rw [show (fun z ↦ -(surfaceTensionConst * g z)) = fun z ↦ (-surfaceTensionConst) * g z from
    funext fun _ ↦ by ring, integral_const_mul]; ring

private lemma matVecMul_eq_sum (M : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    matVecMul M v = ∑ i : Fin 3, (∑ j : Fin 3, M i j * v j) • stdBasisVec i := by
  ext k; simp [matVecMul_apply, Finset.sum_apply, stdBasisVec_apply]

private lemma norm_matVecMul_le (M : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    ‖matVecMul M v‖ ≤ 9 * ‖M‖ * ‖v‖ := by
  rw [matVecMul_eq_sum]
  calc ‖∑ i : Fin 3, (∑ j : Fin 3, M i j * v j) • stdBasisVec i‖
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖M‖ * ‖v‖ := (norm_sum_le _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul (Matrix.norm_apply_le_norm M (i := i) (j := j))
              (PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg _)
    _ = 9 * ‖M‖ * ‖v‖ := by simp [Finset.sum_const]; ring

private lemma norm_matVecMul_transpose_le (M : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    ‖matVecMul Mᵀ v‖ ≤ 9 * ‖M‖ * ‖v‖ := by
  refine (norm_matVecMul_le Mᵀ v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Matrix.norm_le_iff (norm_nonneg M)).mpr fun i j ↦ ?_) (by norm_num)) (norm_nonneg v))
  simpa [Matrix.transpose_apply] using Matrix.norm_apply_le_norm M (i := j) (j := i)

private lemma continuousOn_matVecMul {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 3) (Fin 3) ℝ} {v : X → E3} {S : Set X}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) :
    ContinuousOn (fun x ↦ matVecMul (M x) (v x)) S := by
  rw [show (fun x ↦ matVecMul (M x) (v x)) = fun x ↦ ∑ i : Fin 3,
      (∑ j : Fin 3, M x i j * v x j) • stdBasisVec i from funext fun _ ↦ matVecMul_eq_sum _ _]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_finsetSum Finset.univ
    fun j _ ↦ (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hM).mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn hv)).smul
    continuousOn_const

private lemma tendsto_matVecMul {α : Type*} {l : Filter α} {M : α → Matrix (Fin 3) (Fin 3) ℝ}
    {v : α → E3} {M₀ : Matrix (Fin 3) (Fin 3) ℝ} {v₀ : E3} (hM : Tendsto M l (𝓝 M₀))
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ matVecMul (M a) (v a)) l (𝓝 (matVecMul M₀ v₀)) := by
  rw [show (fun a ↦ matVecMul (M a) (v a)) = fun a ↦ ∑ i : Fin 3,
      (∑ j : Fin 3, M a i j * v a j) • stdBasisVec i from funext fun _ ↦ matVecMul_eq_sum _ _,
    matVecMul_eq_sum M₀ v₀]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp (continuous_apply i)).tendsto M₀ |>.comp hM).mul
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.tendsto v₀).comp hv)).smul_const _

private lemma differentiableAt_inv_norm_gradient_and_pfUnitNormal {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ ‖gradient ψ z‖⁻¹) x ∧ DifferentiableAt ℝ (pfUnitNormal ψ) x := by
  have h0 := (hasGradientAt_sphereSignedDist 0 hne).hasFDerivAt
  rw [show sphereSignedDist 0 = fun g : E3 ↦ ‖g‖ from funext fun g ↦ by simp] at h0
  have hinv : DifferentiableAt ℝ (fun z ↦ ‖gradient ψ z‖⁻¹) x :=
    (((hasDerivAt_inv (norm_ne_zero_iff.mpr hne)).comp_hasFDerivAt (gradient ψ x) h0).comp x
      (differentiableAt_gradient_of_contDiffAt_two hψ).hasFDerivAt).differentiableAt
  exact ⟨hinv,
    (hinv.fun_smul (differentiableAt_gradient_of_contDiffAt_two hψ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (pfUnitNormal_def ψ z).symm)⟩

private lemma pfTangentProj_grad_glEnergyDensity_eq (ε : ℝ) {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    matVecMul (pfTangentProj ψ x) (gradient (glEnergyDensity ε ψ) x) =
      (ε * ‖gradient ψ x‖) • matVecMul (ambientJacobianMat (pfUnitNormal ψ) x) (gradient ψ x) := by
  have hn : ‖gradient ψ x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [gradient_glEnergyDensity_eq ε hψ, matVecMul_add, matVecMul_smul, matVecMul_smul,
    matVecMul_pfTangentProj_gradient_eq_zero, smul_zero, add_zero,
    ambientJacobianMat_pfUnitNormal_eq hψ hne, smul_matVecMul, matVecMul_mul, smul_smul]
  congr 1; field_simp [hn]

private lemma norm_grad_smul_matrixDiv_inv_gradNorm_pfTangentProj_eq {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    ‖gradient ψ x‖ • matrixDiv (fun w ↦ ‖gradient ψ w‖⁻¹ • pfTangentProj ψ w) x =
      -(2 : ℝ) • matVecMul (ambientJacobianMat (pfUnitNormal ψ) x) (pfUnitNormal ψ x) -
        (ambientJacobianMat (pfUnitNormal ψ) x).trace • pfUnitNormal ψ x := by
  have hn : ‖gradient ψ x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  obtain ⟨hinv_d, hν_d⟩ := differentiableAt_inv_norm_gradient_and_pfUnitNormal hψ hne
  let toLp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hdiv : matrixDiv (fun w ↦ ‖gradient ψ w‖⁻¹ • pfTangentProj ψ w) x =
      matVecMul (pfTangentProj ψ x) (gradient (fun w ↦ ‖gradient ψ w‖⁻¹) x) +
        ‖gradient ψ x‖⁻¹ • matrixDiv (pfTangentProj ψ) x := by
    ext i; let row : E3 → E3 := fun w ↦ WithLp.toLp 2 (fun j ↦ pfTangentProj ψ w i j)
    have hrow_d : DifferentiableAt ℝ row x := toLp.differentiableAt.comp x
      (differentiableAt_pi.mpr fun j ↦ by
        rw [show (fun z ↦ pfTangentProj ψ z i j) = fun z ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
            pfUnitNormal ψ z i * pfUnitNormal ψ z j from funext fun _ ↦ by
          simp [pfTangentProj_def, outerProd_apply]]
        exact (differentiableAt_const _).fun_sub
          (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hν_d).fun_mul
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp x hν_d)))
    rw [matrixDiv_apply, show (fun w ↦ WithLp.toLp 2 (fun j ↦ (‖gradient ψ w‖⁻¹ •
        pfTangentProj ψ w) i j)) = fun w ↦ ‖gradient ψ w‖⁻¹ • row w from by ext w j; simp [row],
      euclideanDiv_smul hinv_d hrow_d]
    simp only [PiLp.add_apply, PiLp.smul_apply, matrixDiv_apply, smul_eq_mul]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [PiLp.inner_apply, matVecMul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [row, RCLike.inner_apply, conj_trivial]
  have hterm1 : matVecMul (pfTangentProj ψ x) (gradient (fun w ↦ ‖gradient ψ w‖⁻¹) x) =
      (-‖gradient ψ x‖⁻¹) •
        matVecMul (ambientJacobianMat (pfUnitNormal ψ) x) (pfUnitNormal ψ x) := by
    rw [gradient_inv_norm_gradient_eq hψ hne, matVecMul_smul,
      ambientJacobianMat_pfUnitNormal_eq hψ hne,
      smul_matVecMul, matVecMul_mul, smul_smul,
      show -(‖gradient ψ x‖ ^ 2)⁻¹ = (-‖gradient ψ x‖⁻¹) * ‖gradient ψ x‖⁻¹ by field_simp [hn]]
  rw [hdiv, hterm1, matrixDiv_pfTangentProj_eq hψ hne, ← trace_ambientJacobianMat hν_d]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hn]; ring

private lemma trace_transpose_ambientJacobianMat_symm_eq (V : E3 → E3)
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.IsSymm) (x : E3) :
    ((ambientJacobianMat V x)ᵀ * P).trace =
      ∑ j : Fin 3, matVecMul P (gradient (fun z ↦ V z j) x) j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ambientJacobianMat_apply, matVecMul_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hP.apply i j]; ring

section MembrForceLimits

variable {dM dC : E3 → ℝ} {δM δM₀ δC : ℝ} (hδM : 0 < δM) (hδM₀ : δM < δM₀) (hδC : 0 < δC)
  (hdM_cont : Continuous dM) (hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM₀))
  (hdM_eik : IsEikonalOn dM (openTube dM δM₀)) (hdM_comp : IsCompact (levelSet dM 0))
  (hdC_cont : Continuous dC) (hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC))
  (hdC_eik : IsEikonalOn dC (openTube dC δC)) (hdC_comp : IsCompact (levelSet dC 0))
  {p_gC p_M : ℝ → ℝ} (hp_gC_meas : Measurable p_gC) (hp_gC_int : Integrable p_gC)
  (hp_M_meas : Measurable p_M) (hp_M_int : Integrable p_M)
  {φ ψ ρa rem_gC : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ} {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube dM δM))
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
  (hνM_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (φ ε)) (openTube dM δM))
  (hνM_lim : ∀ y₀ ∈ levelSet dM 0,
    Tendsto (fun r : ℝ × E3 ↦ pfUnitNormal (φ r.1) r.2) (N0 ×ˢ 𝓝 y₀) (𝓝 (gradient dM y₀)))

include hδM hδM₀ hδC hdM_cont hdM_C2 hdM_eik hdM_comp hdC_cont hdC_C2 hdC_eik hdC_comp
  hp_gC_meas hp_gC_int hp_M_meas hp_M_int hξ hgC_decomp hrem_gC_cont hrem_gC_bdd
  hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim hνM_cont hνM_lim

/-- **Sharp-interface limit of $\bar A_\varepsilon$** (`membrCouplingPairingA`). -/
theorem tendsto_membrCouplingPairingA_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {rem_curvM : ℝ → E3 → ℝ} (hcurvM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      pfMeanCurv ε (φ ε) y = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 * extMeanCurv dM y +
        rem_curvM ε y)
    (hrem_curvM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvM ε) (openTube dM δM))
    (hrem_curvM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_curvM ε y| ≤ C₁ * |p_M (dM y / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ membrCouplingPairingA (openTube dM δM) (openTube dC δC) ε c (φ ε) (ψ ε)
        (ρa ε) ξ) N0 (𝓝 (surfaceTensionConst ^ 2 * ∫ y in levelSet dM 0,
        extMeanCurv dM y * sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ y *
          ⟪gradient dM y, ξ y⟫ ∂μHE[2])) := by
  have hsubM := (openTube_subset_closedTube dM δM).trans (closedTube_subset_openTube_of_lt hδM₀)
  obtain ⟨hC_lim, hC_cont, hC_bdd⟩ := tendsto_couplingIntCortex_joint hδC hdC_cont hdC_C2 hdC_eik
    hdC_comp hc hp_gC_meas hp_gC_int hgC_decomp hrem_gC_cont hrem_gC_bdd hρa_cont hρa_bdd hρa_lim
    hνC_cont hνC_lim
  have hlim := tendsto_outer_mul_inner_normal_tube hδM hδM₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hp_M_meas hp_M_int hξ hνM_cont hνM_lim
    (F := fun ε y ↦ couplingGradMembrA (openTube dC δC) ε c (φ ε) (ψ ε) (ρa ε) y *
      ⟪gradient (φ ε) y, ξ y⟫)
    (Q := fun ε y ↦ pfMeanCurv ε (φ ε) y) (rem_Q := rem_curvM) (q₀ := extMeanCurv dM)
    (J_ε := fun ε y ↦ couplingIntCortex (openTube dC δC) ε c (ψ ε) (ρa ε) y)
    (J₀ := fun y ↦ surfaceTensionConst * sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ y)
    (Eventually.of_forall fun ε y _ ↦ by
      rw [couplingGradMembrA_def, inner_gradient_eq_norm_mul_inner_pfUnitNormal, pfMeanCurv_def]
      ring)
    hcurvM_decomp ((continuousOn_extMeanCurv hdM_cont hdM_C2).mono
      (closedTube_subset_openTube_of_lt hδM₀)) hrem_curvM_cont hrem_curvM_bdd
    (hC_cont.mono fun _ hcε ↦ hcε.continuousOn)
    (hC_bdd (isBounded_openTube hdM_cont (hdM_C2.mono hsubM) (hdM_eik.mono hsubM) hdM_comp))
    (fun y₀ _ ↦ hC_lim y₀)
  refine (hlim.congr fun ε ↦ (membrCouplingPairingA_def _ _ _ _ _ _ _ _).symm).trans_eq
    (congrArg nhds <| (congrArg (surfaceTensionConst * ·) (integral_congr_ae (.of_forall fun _ ↦ by
      ring))).trans (sq_surfaceTension_integral_eq _))

/-- **Sharp-interface limit of $\bar B_\varepsilon$** (`membrCouplingPairingB`). -/
theorem tendsto_membrCouplingPairingB_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {rem_gradM : ℝ → E3 → ℝ} (hgradM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      ε * ‖gradient (φ ε) y‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 + rem_gradM ε y)
    (hrem_gradM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradM ε) (openTube dM δM))
    (hrem_gradM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |rem_gradM ε y| ≤ C₁ * |p_M (dM y / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ membrCouplingPairingB (openTube dM δM) (openTube dC δC) ε c (φ ε) (ψ ε)
        (ρa ε) ξ) N0 (𝓝 (-(surfaceTensionConst ^ 2) * ∫ y in levelSet dM 0,
        ⟪gradient (sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀) y, gradient dM y⟫ *
          ⟪gradient dM y, ξ y⟫ ∂μHE[2])) := by
  have hsubM := (openTube_subset_closedTube dM δM).trans (closedTube_subset_openTube_of_lt hδM₀)
  have hgy := (contDiff_partials_of_contDiff_coupling (k := 0) hc).2.1.continuous
  obtain ⟨hW_lim, hW_cont, hW_bdd⟩ := tendsto_glEnergy_param_vec_tube hδC hdC_cont hdC_C2 hdC_eik
    hdC_comp hp_gC_meas hp_gC_int hgC_decomp hrem_gC_cont hrem_gC_bdd hρa_cont hρa_bdd hρa_lim
    hνC_cont (fun ε x ↦ norm_pfUnitNormal_le_one (ψ ε) x) hνC_lim
    (K := fun y x r ν ↦ gradient (fun z ↦ c x z r ν) y)
    (hgy.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk
      (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd))))
  obtain ⟨M_W, hMW0, hMW⟩ := hW_bdd
    (isBounded_openTube hdM_cont (hdM_C2.mono hsubM) (hdM_eik.mono hsubM) hdM_comp)
  have hρ₀_c := continuousOn_of_tendsto_prod_nhds hρa_lim
  have hgdC_c := (contDiffOn_gradient_of_contDiffOn (isOpen_openTube hdC_cont δC)
    hdC_C2).continuousOn.mono (levelSet_subset_openTube (abs_zero.trans_lt hδC))
  have hgrad_surf (y₀ : E3) : (∫ x in levelSet dC 0,
      gradient (fun z ↦ c x z (ρa₀ x) (gradient dC x)) y₀ ∂μHE[2]) =
      gradient (sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀) y₀ := by
    rw [show sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ =
        fun y ↦ ∫ x in levelSet dC 0, c x y (ρa₀ x) (gradient dC x) ∂μHE[2] from
        funext (sharpCouplingIntCortex_def _ _ _ _)]
    have hmap : ContinuousOn (fun p : E3 × E3 ↦ (p.2, p.1, ρa₀ p.2, gradient dC p.2))
        (univ ×ˢ levelSet dC 0) := continuousOn_snd.prodMk (continuousOn_fst.prodMk
      ((hρ₀_c.comp continuousOn_snd mapsTo_snd_prod).prodMk
        (hgdC_c.comp continuousOn_snd mapsTo_snd_prod)))
    exact (hasGradientAt_surfaceIntegral_compact hdC_comp
      (levelSet_zero_hausdorffMeasure_lt_top hδC hdC_cont hdC_C2 hdC_eik hdC_comp) isOpen_univ
      (mem_univ y₀) (F := fun y x ↦ c x y (ρa₀ x) (gradient dC x))
      (hc.continuous.comp_continuousOn hmap)
      (fun x _ y _ ↦ (((hc.comp ((contDiff_const (c := x)).prodMk (contDiff_id.prodMk
        (contDiff_const (c := (ρa₀ x, gradient dC x)))))).contDiffAt (x := y)).differentiableAt
          one_ne_zero))
      (hgy.comp_continuousOn hmap)).gradient.symm
  have hlim := tendsto_outer_mul_inner_normal_tube hδM hδM₀ hdM_cont hdM_C2 hdM_eik hdM_comp
    hp_M_meas hp_M_int hξ hνM_cont hνM_lim
    (F := fun ε y ↦ couplingGradMembrB (openTube dC δC) ε c (φ ε) (ψ ε) (ρa ε) y *
      ⟪gradient (φ ε) y, ξ y⟫)
    (Q := fun ε y ↦ ε * ‖gradient (φ ε) y‖ ^ 2) (rem_Q := rem_gradM) (q₀ := fun _ ↦ 1)
    (J_ε := fun ε y ↦ -⟪pfUnitNormal (φ ε) y, ∫ x in openTube dC δC,
      glEnergyDensity ε (ψ ε) x • gradient (fun z ↦ c x z (ρa ε x) (pfUnitNormal (ψ ε) x)) y⟫)
    (J₀ := fun y ↦ -⟪gradient dM y, surfaceTensionConst •
      gradient (sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀) y⟫)
    (hW_cont.mono fun ε ⟨hi, _⟩ y _ ↦ by
      rw [couplingGradMembrB_eq_neg_inner (hi y), real_inner_smul_left,
        inner_gradient_eq_norm_mul_inner_pfUnitNormal (φ ε) (fun _ ↦ _) y,
        inner_gradient_eq_norm_mul_inner_pfUnitNormal (φ ε) ξ y]; ring)
    (hgradM_decomp.mono fun ε h y hy ↦ by rw [h y hy, mul_one]) continuousOn_const
    hrem_gradM_cont hrem_gradM_bdd
    ((hW_cont.and hνM_cont).mono fun ε ⟨⟨_, hw⟩, hν⟩ ↦ (hν.inner hw.continuousOn).neg)
    ⟨M_W, hMW0, hMW.mono fun ε hw y hy ↦ by
      rw [abs_neg]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_pfUnitNormal_le_one _ _) (norm_nonneg _)).trans
          (by simpa [one_mul] using hw y hy))⟩
    (fun y₀ hy₀ ↦ by rw [← hgrad_surf y₀]; exact ((hνM_lim y₀ hy₀).inner (hW_lim y₀)).neg)
  refine (hlim.congr fun ε ↦ (membrCouplingPairingB_def _ _ _ _ _ _ _ _).symm).trans_eq
    (congrArg nhds <| (congrArg (surfaceTensionConst * ·) (integral_congr_ae (.of_forall fun y ↦ by
      rw [real_inner_smul_right, real_inner_comm (gradient dM y)]; ring))).trans
      (neg_sq_surfaceTension_integral_eq _))

end MembrForceLimits

section CortexForceLimits

variable {dM dC : E3 → ℝ} {δM δC δC₀ : ℝ} (hδM : 0 < δM) (hδC : 0 < δC) (hδC₀ : δC < δC₀)
  (hdM_cont : Continuous dM) (hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM))
  (hdM_eik : IsEikonalOn dM (openTube dM δM)) (hdM_comp : IsCompact (levelSet dM 0))
  (hdC_cont : Continuous dC) (hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC₀))
  (hdC_eik : IsEikonalOn dC (openTube dC δC₀)) (hdC_comp : IsCompact (levelSet dC 0))
  {p_gM p_C : ℝ → ℝ} (hp_gM_meas : Measurable p_gM) (hp_gM_int : Integrable p_gM)
  (hp_C_meas : Measurable p_C) (hp_C_int : Integrable p_C)
  {φ ψ ρa rem_gM : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ} {ξ : E3 → E3} (hξ : ContinuousOn ξ (closedTube dC δC))
  (hgM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
    glEnergyDensity ε (φ ε) y = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 + rem_gM ε y)
  (hrem_gM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gM ε) (openTube dM δM))
  (hrem_gM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
    |rem_gM ε y| ≤ C₁ * |p_gM (dM y / ε)| + C₂ * ε)
  (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε) (openTube dC δC))
  (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |ρa ε x| ≤ R_ρ)
  (hρa_lim : ∀ x₀ ∈ levelSet dC 0,
    Tendsto (fun q : ℝ × E3 ↦ ρa q.1 q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (ρa₀ x₀)))
  (hνC_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
  (hνC_lim : ∀ x₀ ∈ levelSet dC 0,
    Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (gradient dC x₀)))

include hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik hdM_comp hdC_cont hdC_C2 hdC_eik hdC_comp
  hp_gM_meas hp_gM_int hp_C_meas hp_C_int hξ hgM_decomp hrem_gM_cont hrem_gM_bdd
  hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim

/-- **Sharp-interface limit of $\bar C_\varepsilon$** (`cortexCouplingPairingC`). -/
theorem tendsto_cortexCouplingPairingC_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {rem_curvC : ℝ → E3 → ℝ} (hcurvC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      pfMeanCurv ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 * extMeanCurv dC x +
        rem_curvC ε x)
    (hrem_curvC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvC ε) (openTube dC δC))
    (hrem_curvC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_curvC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ cortexCouplingPairingC (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε)
        (ρa ε) ξ) N0 (𝓝 (surfaceTensionConst ^ 2 * ∫ x in levelSet dC 0,
        extMeanCurv dC x * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x *
          ⟪gradient dC x, ξ x⟫ ∂μHE[2])) := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  obtain ⟨hM_lim, hM_cont, M_M, hMM0, hMM⟩ := tendsto_couplingIntMembr_joint hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont (hdC_C2.mono hsubC) (hdC_eik.mono hsubC) hdC_comp hp_gM_meas
    hp_gM_int hgM_decomp hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim hc
  have hlim := tendsto_outer_mul_inner_normal_tube hδC hδC₀ hdC_cont hdC_C2 hdC_eik hdC_comp
    hp_C_meas hp_C_int hξ hνC_cont hνC_lim
    (F := fun ε x ↦ couplingGradCortexC (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x *
      ⟪gradient (ψ ε) x, ξ x⟫)
    (Q := fun ε x ↦ pfMeanCurv ε (ψ ε) x) (rem_Q := rem_curvC) (q₀ := extMeanCurv dC)
    (J_ε := fun ε x ↦ couplingIntMembr (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x)
    (J₀ := fun x ↦ surfaceTensionConst * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x)
    (Eventually.of_forall fun ε x _ ↦ by
      rw [couplingGradCortexC_def, inner_gradient_eq_norm_mul_inner_pfUnitNormal, pfMeanCurv_def]
      ring)
    hcurvC_decomp ((continuousOn_extMeanCurv hdC_cont hdC_C2).mono
      (closedTube_subset_openTube_of_lt hδC₀)) hrem_curvC_cont hrem_curvC_bdd hM_cont
    ⟨M_M, hMM0, hMM⟩ hM_lim
  refine (hlim.congr fun ε ↦ (cortexCouplingPairingC_def _ _ _ _ _ _ _ _).symm).trans_eq
    (congrArg nhds <| (congrArg (surfaceTensionConst * ·) (integral_congr_ae (.of_forall fun _ ↦ by
      ring))).trans (sq_surfaceTension_integral_eq _))

/-- **Sharp-interface limit of $\bar G_\varepsilon$** (`activeLinkerPairingG`). -/
theorem tendsto_activeLinkerPairingG_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {rem_curvC : ℝ → E3 → ℝ} (hcurvC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      pfMeanCurv ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 * extMeanCurv dC x +
        rem_curvC ε x)
    (hrem_curvC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_curvC ε) (openTube dC δC))
    (hrem_curvC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_curvC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ activeLinkerPairingG (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε)
        (ρa ε) ξ) N0 (𝓝 (-(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
        (∫ y in levelSet dM 0, deriv (fun r ↦ c x y r (gradient dC x)) (ρa₀ x) ∂μHE[2]) *
          extMeanCurv dC x * ρa₀ x * ⟪gradient dC x, ξ x⟫ ∂μHE[2])) := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  have hcr := (contDiff_partials_of_contDiff_coupling (k := 0) hc).2.2.1.continuous
  obtain ⟨hI_lim, hI_cont, M_I, hMI0, hMI⟩ := tendsto_membr_param_scalar hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont (hdC_C2.mono hsubC) (hdC_eik.mono hsubC) hdC_comp hp_gM_meas
    hp_gM_int hgM_decomp hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ deriv (fun s ↦ c x y s ν) r) hcr
  obtain ⟨R_ρ, hRρ0, hρ_le⟩ := hρa_bdd
  have hlim := tendsto_outer_mul_inner_normal_tube hδC hδC₀ hdC_cont hdC_C2 hdC_eik hdC_comp
    hp_C_meas hp_C_int hξ hνC_cont hνC_lim
    (F := fun ε x ↦ ⟪momentumForceG (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x, ξ x⟫)
    (Q := fun ε x ↦ pfMeanCurv ε (ψ ε) x) (rem_Q := rem_curvC) (q₀ := extMeanCurv dC)
    (J_ε := fun ε x ↦ -ρa ε x * ∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y *
      deriv (fun r ↦ c x y r (pfUnitNormal (ψ ε) x)) (ρa ε x))
    (J₀ := fun x ↦ -ρa₀ x * (surfaceTensionConst * ∫ y in levelSet dM 0,
      deriv (fun r ↦ c x y r (gradient dC x)) (ρa₀ x) ∂μHE[2]))
    (Eventually.of_forall fun ε x _ ↦ by rw [momentumForceG_def, real_inner_smul_left]; ring)
    hcurvC_decomp ((continuousOn_extMeanCurv hdC_cont hdC_C2).mono
      (closedTube_subset_openTube_of_lt hδC₀)) hrem_curvC_cont hrem_curvC_bdd
    ((hρa_cont.and hI_cont).mono fun ε ⟨hρc, _, hic⟩ ↦ hρc.neg.mul hic)
    ⟨R_ρ * M_I, mul_nonneg hRρ0 hMI0, (hρ_le.and hMI).mono fun ε ⟨hρx, hix⟩ x hx ↦ by
      rw [abs_mul, abs_neg]; exact mul_le_mul (hρx x hx) (hix x hx) (abs_nonneg _) hRρ0⟩
    (fun x₀ hx₀ ↦ (hρa_lim x₀ hx₀).neg.mul (hI_lim x₀ hx₀))
  refine (hlim.congr fun ε ↦ (activeLinkerPairingG_def _ _ _ _ _ _ _ _).symm).trans_eq
    (congrArg nhds <| (congrArg (surfaceTensionConst * ·) (integral_congr_ae (.of_forall fun _ ↦ by
      ring))).trans (neg_sq_surfaceTension_integral_eq _))

omit hξ hp_C_meas hp_C_int hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim hgM_decomp hrem_gM_cont
  hrem_gM_bdd hp_gM_meas hp_gM_int hdC_eik hdC_comp in
private lemma hasGradientAt_sharpMembrKernel_tube {Φ : E3 → E3 → ℝ → E3 → ℝ}
    (hΦ : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC₀)) {x₀ : E3} (hx₀ : x₀ ∈ levelSet dC 0) :
    HasGradientAt (fun z ↦ ∫ y in levelSet dM 0, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2])
      ((∫ y in levelSet dM 0, gradient (fun w ↦ Φ w y (ρa₀ x₀) (gradient dC x₀)) x₀ ∂μHE[2]) +
        (∫ y in levelSet dM 0, deriv (fun r ↦ Φ x₀ y r (gradient dC x₀)) (ρa₀ x₀) ∂μHE[2]) •
          gradient ρa₀ x₀ +
        matVecMul (euclideanHessian dC x₀)
          (∫ y in levelSet dM 0, gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀) ∂μHE[2]))
      x₀ := by
  have hUC₀ := isOpen_openTube hdC_cont δC₀
  have hx₀U := levelSet_subset_openTube (abs_zero.trans_lt (hδC.trans hδC₀)) hx₀
  have hGM_fin := levelSet_zero_hausdorffMeasure_lt_top hδM hdM_cont hdM_C2 hdM_eik hdM_comp
  have hGM_meas := hdM_comp.isClosed.measurableSet
  obtain ⟨hgx, _, hcr, hgν⟩ := contDiff_partials_of_contDiff_coupling (k := 0) hΦ
  have hgdC_C1 := contDiffOn_gradient_of_contDiffOn (n := 1) hUC₀ hdC_C2
  have hhess_c : ContinuousOn (euclideanHessian dC) (openTube dC δC₀) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      have hi : ContDiffOn ℝ 1 (fun z ↦ gradient dC z i) (openTube dC δC₀) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn hgdC_C1
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous
        |>.comp_continuousOn (hi.continuousOn_fderiv_of_isOpen hUC₀ le_rfl)).congr
        fun x _ ↦ euclideanHessian_apply dC x i j
  have hmap : ContinuousOn (fun p : E3 × E3 ↦ (p.1, p.2, ρa₀ p.1, gradient dC p.1))
      (openTube dC δC₀ ×ˢ levelSet dM 0) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk
      ((hρa₀_C1.continuousOn.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (hgdC_C1.continuousOn.comp continuousOn_fst mapsTo_fst_prod)))
  have hcomp_pt (y : E3) (z : E3) (hz : z ∈ openTube dC δC₀) :=
    sharp_composite_gradient_eq (Φ := Φ) (y := y) ((hdC_C2 z hz).contDiffAt (hUC₀.mem_nhds hz))
      (((hρa₀_C1 z hz).contDiffAt (hUC₀.mem_nhds hz)).differentiableAt one_ne_zero)
      (((hΦ.comp (contDiff_fst.prodMk ((contDiff_const (c := y)).prodMk
        contDiff_snd))).contDiffAt).differentiableAt one_ne_zero)
  have hhd := hasGradientAt_surfaceIntegral_compact hdM_comp hGM_fin hUC₀ hx₀U
    (F := fun z y ↦ Φ z y (ρa₀ z) (gradient dC z)) (hΦ.continuous.comp_continuousOn hmap)
    (fun y _ z hz ↦ (hcomp_pt y z hz).1)
    (((hgx.continuous.comp_continuousOn hmap).add
      ((hcr.continuous.comp_continuousOn hmap).smul
        ((contDiffOn_gradient_of_contDiffOn hUC₀ hρa₀_C1).continuousOn.comp continuousOn_fst
          mapsTo_fst_prod))).add
      (continuousOn_matVecMul (hhess_c.comp continuousOn_fst mapsTo_fst_prod)
        (hgν.continuous.comp_continuousOn hmap)) |>.congr fun p hp ↦ (hcomp_pt p.2 p.1 hp.1).2)
  have hsurf_int {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E3 → V}
      (hg : ContinuousOn g (levelSet dM 0)) : IntegrableOn g (levelSet dM 0) μHE[2] := by
    obtain ⟨M, hM⟩ := hdM_comp.exists_bound_of_continuousOn hg
    exact (integrableOn_const hGM_fin.ne (C := max M 0)).mono' (hg.aestronglyMeasurable hGM_meas)
      ((ae_restrict_mem hGM_meas).mono fun y hy ↦ (hM y hy).trans (le_max_left _ _))
  have hmap0 : ContinuousOn (fun y : E3 ↦ (x₀, y, ρa₀ x₀, gradient dC x₀)) (levelSet dM 0) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)
  let g1 : E3 → E3 := fun y ↦ gradient (fun w ↦ Φ w y (ρa₀ x₀) (gradient dC x₀)) x₀
  let g2 : E3 → E3 := fun y ↦
    deriv (fun r ↦ Φ x₀ y r (gradient dC x₀)) (ρa₀ x₀) • gradient ρa₀ x₀
  let g3 : E3 → E3 := fun y ↦ matVecMul (euclideanHessian dC x₀)
    (gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀))
  let g12 : E3 → E3 := fun y ↦ g1 y + g2 y
  have hi1 : IntegrableOn g1 (levelSet dM 0) μHE[2] :=
    hsurf_int (hgx.continuous.comp_continuousOn hmap0)
  have hi2r := hsurf_int (hcr.continuous.comp_continuousOn hmap0)
  have hi2 : IntegrableOn g2 (levelSet dM 0) μHE[2] := hi2r.smul_const _
  have hi3v : IntegrableOn (fun y ↦ gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀))
      (levelSet dM 0) μHE[2] :=
    hsurf_int (hgν.continuous.comp_continuousOn hmap0)
  have hi3 : IntegrableOn g3 (levelSet dM 0) μHE[2] :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian dC x₀)).integrable_comp hi3v).congr
      ((ae_restrict_mem hGM_meas).mono fun _ _ ↦ (matVecMul_def _ _).symm)
  have hi12 : IntegrableOn g12 (levelSet dM 0) μHE[2] := hi1.add hi2
  have hgeq : ∫ y in levelSet dM 0, gradient (fun w ↦ Φ w y (ρa₀ w) (gradient dC w)) x₀ ∂μHE[2] =
      (∫ y in levelSet dM 0, g1 y ∂μHE[2]) + (∫ y in levelSet dM 0,
        deriv (fun r ↦ Φ x₀ y r (gradient dC x₀)) (ρa₀ x₀) ∂μHE[2]) • gradient ρa₀ x₀ +
      matVecMul (euclideanHessian dC x₀) (∫ y in levelSet dM 0,
        gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀) ∂μHE[2]) := by
    rw [setIntegral_congr_fun hGM_meas fun y _ ↦ (hcomp_pt y x₀ hx₀U).2,
      integral_add (f := g12) (g := g3) hi12 hi3, integral_add (f := g1) (g := g2) hi1 hi2]
    dsimp only [g1, g2, g3]; rw [integral_smul_const]; congr 1
    exact ((setIntegral_congr_fun hGM_meas fun _ _ ↦ matVecMul_def _ _).trans
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian dC x₀)).integral_comp_comm hi3v)).trans
      (matVecMul_def _ _).symm
  exact hgeq ▸ hhd

omit hp_C_meas hp_C_int hξ in
private lemma tendsto_membr_proj_grad_tube {Φ : E3 → E3 → ℝ → E3 → ℝ}
    (hΦ : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hψ_reg : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, ContDiffAt ℝ 2 (ψ ε) x ∧ gradient (ψ ε) x ≠ 0)
    (hρa_C1 : ∀ᶠ ε in N0, ContDiffOn ℝ 1 (ρa ε) (openTube dC δC))
    (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC₀))
    (hρa_tgrad_bdd : ∃ R_gρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖matVecMul (pfTangentProj (ψ ε) x) (gradient (ρa ε) x)‖ ≤ R_gρ)
    (hρa_tgrad_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      matVecMul (pfTangentProj (ψ q.1) q.2) (gradient (ρa q.1) q.2))
      (N0 ×ˢ 𝓝 x₀) (𝓝 (tangentialGrad dC ρa₀ x₀)))
    (hJν_cont : ∀ᶠ ε in N0, ContinuousOn (ambientJacobianMat (pfUnitNormal (ψ ε))) (openTube dC δC))
    (hJν_bdd : ∃ R_J ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖ambientJacobianMat (pfUnitNormal (ψ ε)) x‖ ≤ R_J)
    (hJν_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      ambientJacobianMat (pfUnitNormal (ψ q.1)) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (euclideanHessian dC x₀))) :
    (∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, IntegrableOn (fun y ↦ glEnergyDensity ε (φ ε) y •
      gradient (fun z ↦ Φ z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x) (openTube dM δM)) ∧
    (∀ᶠ ε in N0, ContinuousOn (fun x ↦ matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM,
      glEnergyDensity ε (φ ε) y • gradient (fun z ↦ Φ z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x))
      (openTube dC δC)) ∧
    (∃ M ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
        gradient (fun z ↦ Φ z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x)‖ ≤ M) ∧
    (∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
        matVecMul (pfTangentProj (ψ q.1) q.2) (∫ y in openTube dM δM,
          glEnergyDensity q.1 (φ q.1) y •
            gradient (fun z ↦ Φ z y (ρa q.1 z) (pfUnitNormal (ψ q.1) z)) q.2))
      (N0 ×ˢ 𝓝 x₀) (𝓝 (surfaceTensionConst • tangentialGrad dC
        (fun z ↦ ∫ y in levelSet dM 0, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2]) x₀))) := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  have hdC_C2δ := hdC_C2.mono hsubC; have hdC_eikδ := hdC_eik.mono hsubC
  have hUC := isOpen_openTube hdC_cont δC; have hUM := isOpen_openTube hdM_cont δM
  obtain ⟨hgx, _, hcr, hgν⟩ := contDiff_partials_of_contDiff_coupling (k := 0) hΦ
  obtain ⟨hW1_lim, hW1_cont, M1, hM10, hW1_bd⟩ := tendsto_membr_param_vec hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gM_meas hp_gM_int hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ gradient (fun w ↦ Φ w y r ν) x) hgx.continuous
  obtain ⟨hIr_lim, hIr_cont, Mr, hMr0, hIr_bd⟩ := tendsto_membr_param_scalar hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gM_meas hp_gM_int hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ deriv (fun s ↦ Φ x y s ν) r) hcr.continuous
  obtain ⟨hW3_lim, hW3_cont, M3, hM30, hW3_bd⟩ := tendsto_membr_param_vec hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gM_meas hp_gM_int hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ gradient (fun w ↦ Φ x y r w) ν) hgν.continuous
  obtain ⟨R_gρ, hRgρ0, hgρ_bd⟩ := hρa_tgrad_bdd; obtain ⟨R_J, hRJ0, hJ_bd⟩ := hJν_bdd
  have hproj_le (ε : ℝ) (x w : E3) : ‖matVecMul (pfTangentProj (ψ ε) x) w‖ ≤ 2 * ‖w‖ := by
    rw [matVecMul_pfTangentProj]
    calc ‖w - ⟪pfUnitNormal (ψ ε) x, w⟫ • pfUnitNormal (ψ ε) x‖
        ≤ ‖w‖ + |⟪pfUnitNormal (ψ ε) x, w⟫| * ‖pfUnitNormal (ψ ε) x‖ :=
          (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ‖w‖ + (1 * ‖w‖) * 1 := add_le_add_right (mul_le_mul
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (norm_pfUnitNormal_le_one _ _) (norm_nonneg _)))
          (norm_pfUnitNormal_le_one _ _) (norm_nonneg _) (by positivity)) _
      _ = 2 * ‖w‖ := by ring
  have hproj_cont {ε : ℝ} {u : E3 → E3} (hν : ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
      (hu : ContinuousOn u (openTube dC δC)) :
      ContinuousOn (fun x ↦ matVecMul (pfTangentProj (ψ ε) x) (u x)) (openTube dC δC) := by
    rw [show (fun x ↦ matVecMul (pfTangentProj (ψ ε) x) (u x)) =
      fun x ↦ u x - ⟪pfUnitNormal (ψ ε) x, u x⟫ • pfUnitNormal (ψ ε) x from
      funext fun _ ↦ matVecMul_pfTangentProj _ _ _]
    exact hu.sub ((hν.inner (𝕜 := ℝ) hu).smul hν)
  have hsplit : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      IntegrableOn (fun y ↦ glEnergyDensity ε (φ ε) y •
        gradient (fun z ↦ Φ z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x) (openTube dM δM) ∧
      matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
        gradient (fun z ↦ Φ z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x) =
      matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun w ↦ Φ w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x) +
        (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y *
          deriv (fun s ↦ Φ x y s (pfUnitNormal (ψ ε) x)) (ρa ε x)) •
          matVecMul (pfTangentProj (ψ ε) x) (gradient (ρa ε) x) +
        matVecMul (pfTangentProj (ψ ε) x)
          (matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x)ᵀ
            (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
              gradient (fun w ↦ Φ x y (ρa ε x) w) (pfUnitNormal (ψ ε) x))) := by
    filter_upwards [hψ_reg, hρa_C1, hW1_cont, hIr_cont, hW3_cont] with
      ε hψr hρ1 ⟨hi1, _⟩ ⟨hir, _⟩ ⟨hi3, _⟩ x hx
    have hρ_d := ((hρ1 x hx).contDiffAt (hUC.mem_nhds hx)).differentiableAt one_ne_zero
    have hpt (y : E3) := gradient_couplingDensity_cortex_eq (c := Φ) (hψr x hx).1 (hψr x hx).2 hρ_d
      (((hΦ.comp (contDiff_fst.prodMk ((contDiff_const (c := y)).prodMk
        contDiff_snd))).contDiffAt).differentiableAt one_ne_zero)
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (ambientJacobianMat (pfUnitNormal (ψ ε)) x)ᵀ
    let u1 : E3 → E3 := fun y ↦ glEnergyDensity ε (φ ε) y •
      gradient (fun w ↦ Φ w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x
    let u2 : E3 → E3 := fun y ↦ (glEnergyDensity ε (φ ε) y *
      deriv (fun s ↦ Φ x y s (pfUnitNormal (ψ ε) x)) (ρa ε x)) • gradient (ρa ε) x
    let u3 : E3 → E3 := fun y ↦ glEnergyDensity ε (φ ε) y •
      matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x)ᵀ
        (gradient (fun w ↦ Φ x y (ρa ε x) w) (pfUnitNormal (ψ ε) x))
    let u12 : E3 → E3 := fun y ↦ u1 y + u2 y
    have hi3' : IntegrableOn u3 (openTube dM δM) :=
      (L.integrable_comp (hi3 x)).congr ((ae_restrict_mem hUM.measurableSet).mono fun _ _ ↦ by
        simp only [L, u3, map_smul, ← matVecMul_def])
    have hi2' : IntegrableOn u2 (openTube dM δM) := (hir x).smul_const _
    have hi12 : IntegrableOn u12 (openTube dM δM) := (hi1 x).add hi2'
    have hfun : (fun y ↦ glEnergyDensity ε (φ ε) y •
        gradient (fun z ↦ Φ z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x) = fun y ↦ u12 y + u3 y :=
      funext fun y ↦ by dsimp only [u12, u1, u2, u3]; rw [hpt y, smul_add, smul_add, smul_smul]
    refine ⟨hfun ▸ hi12.add hi3', ?_⟩
    rw [hfun, integral_add (f := u12) (g := u3) hi12 hi3',
      integral_add (f := u1) (g := u2) (hi1 x) hi2']
    dsimp only [u1, u2, u3]
    rw [integral_smul_const, matVecMul_add, matVecMul_add, matVecMul_smul]; congr 2
    exact (setIntegral_congr_fun hUM.measurableSet fun _ _ ↦ by
      simp only [L, map_smul, ← matVecMul_def]).trans (L.integral_comp_comm (hi3 x))
  refine ⟨hsplit.mono fun ε h x hx ↦ (h x hx).1, ?_, ?_, fun x₀ hx₀ ↦ ?_⟩
  · filter_upwards [hsplit, hνC_cont, hρa_C1, hW1_cont, hIr_cont, hW3_cont, hJν_cont] with
      ε hs hνc hρ1 ⟨_, hc1⟩ ⟨_, hcr_c⟩ ⟨_, hc3⟩ hJc
    have hJcT : ContinuousOn (fun x ↦ (ambientJacobianMat (pfUnitNormal (ψ ε)) x)ᵀ)
        (openTube dC δC) :=
      (Continuous.matrix_transpose continuous_id).comp_continuousOn hJc
    exact ((hproj_cont hνc hc1).add (hcr_c.smul (hproj_cont hνc
      (contDiffOn_gradient_of_contDiffOn hUC hρ1).continuousOn))).add
      (hproj_cont hνc (continuousOn_matVecMul hJcT hc3))
      |>.congr fun x hx ↦ (hs x hx).2
  · refine ⟨2 * M1 + Mr * R_gρ + 18 * R_J * M3, by positivity, ?_⟩
    filter_upwards [hsplit, hW1_bd, hIr_bd, hgρ_bd, hJ_bd, hW3_bd] with
      ε hs hw1 hir hgρ hj hw3 x hx
    rw [(hs x hx).2]
    have hb12 := (norm_add_le
        (matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun w ↦ Φ w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x))
        ((∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y *
          deriv (fun s ↦ Φ x y s (pfUnitNormal (ψ ε) x)) (ρa ε x)) •
          matVecMul (pfTangentProj (ψ ε) x) (gradient (ρa ε) x))).trans <|
      add_le_add ((hproj_le _ _ _).trans (mul_le_mul_of_nonneg_left (hw1 x hx) zero_le_two))
        ((norm_smul _ _).trans_le (Real.norm_eq_abs _ ▸
          mul_le_mul (hir x hx) (hgρ x hx) (norm_nonneg _) hMr0))
    have hb3 := (hproj_le ε x _).trans (mul_le_mul_of_nonneg_left
      ((norm_matVecMul_transpose_le _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hj x hx) (by norm_num)) (hw3 x hx)
        (norm_nonneg _) (by positivity))) zero_le_two)
    exact ((norm_add_le _ _).trans (add_le_add hb12 hb3)).trans_eq (by ring)
  · have hUC₀ := isOpen_openTube hdC_cont δC₀
    have hx₀U := levelSet_subset_openTube (abs_zero.trans_lt (hδC.trans hδC₀)) hx₀
    have hUC_nhds : openTube dC δC ∈ 𝓝 x₀ :=
      hUC.mem_nhds (levelSet_subset_openTube (abs_zero.trans_lt hδC) hx₀)
    have hproj_lim {u : ℝ × E3 → E3} {u₀ : E3} (hu : Tendsto u (N0 ×ˢ 𝓝 x₀) (𝓝 u₀)) :
        Tendsto (fun q : ℝ × E3 ↦ matVecMul (pfTangentProj (ψ q.1) q.2) (u q)) (N0 ×ˢ 𝓝 x₀)
          (𝓝 (matVecMul (tangentProjMatrix dC x₀) u₀)) := by
      rw [show (fun q : ℝ × E3 ↦ matVecMul (pfTangentProj (ψ q.1) q.2) (u q)) =
          fun q ↦ u q - ⟪pfUnitNormal (ψ q.1) q.2, u q⟫ • pfUnitNormal (ψ q.1) q.2 from
          funext fun _ ↦ matVecMul_pfTangentProj _ _ _, matVecMul_tangentProjMatrix]
      exact hu.sub (((hνC_lim x₀ hx₀).inner hu).smul (hνC_lim x₀ hx₀))
    have hJT_lim : Tendsto (fun q : ℝ × E3 ↦
        (ambientJacobianMat (pfUnitNormal (ψ q.1)) q.2)ᵀ) (N0 ×ˢ 𝓝 x₀)
        (𝓝 (euclideanHessian dC x₀)ᵀ) :=
      ((Continuous.matrix_transpose (continuous_id :
        Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M))).tendsto _).comp (hJν_lim x₀ hx₀)
    have hsum_lim := ((hproj_lim (hW1_lim x₀ hx₀)).add
      ((hIr_lim x₀ hx₀).smul (hρa_tgrad_lim x₀ hx₀))).add
      (hproj_lim (tendsto_matVecMul hJT_lim (hW3_lim x₀ hx₀)))
    refine (hsum_lim.congr' ?_).trans_eq (congrArg nhds ?_)
    · filter_upwards [Filter.prod_mem_prod hsplit hUC_nhds] with ⟨ε, x⟩ ⟨hs, hx⟩
      exact ((hs x hx).2).symm
    · have hhd := hasGradientAt_sharpMembrKernel_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik
        hdM_comp hdC_cont hdC_C2 hΦ hρa₀_C1 hx₀
      have htg : tangentialGrad dC
          (fun z ↦ ∫ y in levelSet dM 0, Φ z y (ρa₀ z) (gradient dC z) ∂μHE[2]) x₀ =
          matVecMul (tangentProjMatrix dC x₀) (∫ y in levelSet dM 0,
            gradient (fun w ↦ Φ w y (ρa₀ x₀) (gradient dC x₀)) x₀ ∂μHE[2]) +
          (∫ y in levelSet dM 0,
            deriv (fun r ↦ Φ x₀ y r (gradient dC x₀)) (ρa₀ x₀) ∂μHE[2]) •
            tangentialGrad dC ρa₀ x₀ +
          matVecMul (tangentProjMatrix dC x₀) (matVecMul (euclideanHessian dC x₀)ᵀ
            (∫ y in levelSet dM 0,
              gradient (fun ν ↦ Φ x₀ y (ρa₀ x₀) ν) (gradient dC x₀) ∂μHE[2])) := by
        rw [tangentialGrad_def, hhd.gradient, tangentialGrad_def,
          (euclideanHessian_isSymm ((hdC_C2 x₀ hx₀U).contDiffAt (hUC₀.mem_nhds hx₀U))).eq,
          matVecMul_add, matVecMul_add, matVecMul_smul]
      rw [htg, smul_add, smul_add, matVecMul_smul, matVecMul_smul, matVecMul_smul,
        smul_smul, mul_comm surfaceTensionConst]

/-- **Sharp-interface limit of $\bar D_\varepsilon$** (`cortexCouplingPairingD`). -/
theorem tendsto_cortexCouplingPairingD_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hψ_reg : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ContDiffAt ℝ 2 (ψ ε) x ∧ gradient (ψ ε) x ≠ 0 ∧ DifferentiableAt ℝ (ρa ε) x)
    (hρa_C1 : ∀ᶠ ε in N0, ContDiffOn ℝ 1 (ρa ε) (openTube dC δC))
    (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC₀))
    (horth : ∀ x ∈ levelSet dC 0, ⟪gradient ρa₀ x, gradient dC x⟫ = 0)
    (hJν_cont : ∀ᶠ ε in N0, ContinuousOn (ambientJacobianMat (pfUnitNormal (ψ ε))) (openTube dC δC))
    {rem_gradC : ℝ → E3 → ℝ} (hgradC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ε * ‖gradient (ψ ε) x‖ ^ 2 = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gradC ε x)
    (hrem_gradC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gradC ε) (openTube dC δC))
    (hrem_gradC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gradC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hψ_grad_cont : ∀ᶠ ε in N0, ContinuousOn (gradient (ψ ε)) (openTube dC δC))
    (hrem_ρ : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |ε * ‖gradient (ψ ε) x‖ * ⟪gradient (ρa ε) x, gradient (ψ ε) x⟫| ≤
        C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hrem_Jν : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖(ε * ‖gradient (ψ ε) x‖) •
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x)‖ ≤
        C₁ * |p_C (dC x / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ cortexCouplingPairingD (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε)
        (ρa ε) ξ) N0 (𝓝 (-(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
        ⟪gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) x, gradient dC x⟫ *
          ⟪gradient dC x, ξ x⟫ ∂μHE[2])) := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  have hdC_C2δ := hdC_C2.mono hsubC; have hdC_eikδ := hdC_eik.mono hsubC
  have hUC := isOpen_openTube hdC_cont δC
  obtain ⟨hgx, _, hcr, hgν⟩ := contDiff_partials_of_contDiff_coupling (k := 0) hc
  obtain ⟨hW1_lim, hW1_cont, M1, hM10, hW1_bd⟩ := tendsto_membr_param_vec hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gM_meas hp_gM_int hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ gradient (fun w ↦ c w y r ν) x) hgx.continuous
  obtain ⟨_, hIr_cont, Mr, hMr0, hIr_bd⟩ := tendsto_membr_param_scalar hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gM_meas hp_gM_int hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ deriv (fun s ↦ c x y s ν) r) hcr.continuous
  obtain ⟨_, hW3_cont, M3, hM30, hW3_bd⟩ := tendsto_membr_param_vec hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gM_meas hp_gM_int hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ gradient (fun w ↦ c x y r w) ν) hgν.continuous
  obtain ⟨M_ξ, hMξ0, hMξ⟩ := exists_bound_on_openTube_of_continuousOn_closedTube
    hdC_cont hdC_C2δ hdC_eikδ hdC_comp hξ
  have hξ_open := hξ.mono (openTube_subset_closedTube dC δC)
  let D2 : ℝ → E3 → ℝ := fun ε x ↦
    -(ε * ‖gradient (ψ ε) x‖ * ⟪gradient (ρa ε) x, gradient (ψ ε) x⟫) *
      (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y *
        deriv (fun s ↦ c x y s (pfUnitNormal (ψ ε) x)) (ρa ε x)) * ⟪pfUnitNormal (ψ ε) x, ξ x⟫
  let D3 : ℝ → E3 → ℝ := fun ε x ↦ -⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
      gradient (fun w ↦ c x y (ρa ε x) w) (pfUnitNormal (ψ ε) x),
      (ε * ‖gradient (ψ ε) x‖) • matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x)
        (gradient (ψ ε) x)⟫ * ⟪pfUnitNormal (ψ ε) x, ξ x⟫
  have hpt_eq : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      couplingGradCortexD (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x * ⟪gradient (ψ ε) x, ξ x⟫ =
        (ε * ‖gradient (ψ ε) x‖ ^ 2) * (-⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun w ↦ c w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x, pfUnitNormal (ψ ε) x⟫ *
          ⟪pfUnitNormal (ψ ε) x, ξ x⟫) + (D2 ε x + D3 ε x) := by
    filter_upwards [hψ_reg, hW1_cont, hIr_cont, hW3_cont] with
      ε hψr ⟨hi1, _⟩ ⟨hir, _⟩ ⟨hi3, _⟩ x hx
    obtain ⟨hψ2, hne, hρd⟩ := hψr x hx
    have hgrad_y (y : E3) := gradient_couplingDensity_cortex_eq hψ2 hne hρd
      (((hc.comp (contDiff_fst.prodMk ((contDiff_const (c := y)).prodMk
        contDiff_snd))).contDiffAt).differentiableAt one_ne_zero)
    let L1 : E3 →L[ℝ] ℝ := innerSL ℝ (gradient (ψ ε) x)
    let L3 : E3 →L[ℝ] ℝ := innerSL ℝ (matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x)
      (gradient (ψ ε) x))
    let fD1 : E3 → ℝ := fun y ↦ ε * L1 (glEnergyDensity ε (φ ε) y •
      gradient (fun w ↦ c w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x)
    let fD2 : E3 → ℝ := fun y ↦ (ε * ⟪gradient (ρa ε) x, gradient (ψ ε) x⟫) *
      (glEnergyDensity ε (φ ε) y * deriv (fun s ↦ c x y s (pfUnitNormal (ψ ε) x)) (ρa ε x))
    let fD3 : E3 → ℝ := fun y ↦ ε * L3 (glEnergyDensity ε (φ ε) y •
      gradient (fun w ↦ c x y (ρa ε x) w) (pfUnitNormal (ψ ε) x))
    let fD12 : E3 → ℝ := fun y ↦ fD1 y + fD2 y
    have hf1 : IntegrableOn fD1 (openTube dM δM) := (L1.integrable_comp (hi1 x)).const_mul ε
    have hf2 : IntegrableOn fD2 (openTube dM δM) := (hir x).const_mul _
    have hf3 : IntegrableOn fD3 (openTube dM δM) := (L3.integrable_comp (hi3 x)).const_mul ε
    have hf12 : IntegrableOn fD12 (openTube dM δM) := hf1.add hf2
    have hfun : (fun y ↦ ε * glEnergyDensity ε (φ ε) y *
        ⟪gradient (fun z ↦ c z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x, gradient (ψ ε) x⟫) =
        fun y ↦ fD12 y + fD3 y := funext fun y ↦ by
      dsimp only [fD12, fD1, fD2, fD3]
      rw [hgrad_y y, inner_add_left, inner_add_left, real_inner_smul_left,
        inner_matVecMul_left, Matrix.transpose_transpose]
      simp only [L1, L3, map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm]; ring
    rw [couplingGradCortexD_def, hfun, integral_add (f := fD12) (g := fD3) hf12 hf3,
      integral_add (f := fD1) (g := fD2) hf1 hf2]
    dsimp only [fD1, fD2, fD3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      L1.integral_comp_comm (hi1 x), L3.integral_comp_comm (hi3 x)]
    have hL1 : L1 (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
        gradient (fun w ↦ c w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x) =
        ‖gradient (ψ ε) x‖ * ⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun w ↦ c w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x,
          pfUnitNormal (ψ ε) x⟫ := by
      simp only [L1, innerSL_apply_apply]
      rw [inner_gradient_eq_norm_mul_inner_pfUnitNormal (ψ ε) (fun _ ↦ _) x, real_inner_comm]
    rw [hL1]
    simp only [L3, innerSL_apply_apply, D2, D3]
    rw [inner_gradient_eq_norm_mul_inner_pfUnitNormal (ψ ε) ξ x,
      real_inner_comm (gradient (ψ ε) x) (gradient (ρa ε) x), real_inner_smul_right,
      real_inner_comm (∫ y in openTube dM δM, _) (matVecMul _ _)]; ring
  obtain ⟨Cρ1, hCρ1, Cρ2, hCρ2, hrρ⟩ := hrem_ρ; obtain ⟨CJ1, hCJ1, CJ2, hCJ2, hrJ⟩ := hrem_Jν
  have hlim := tendsto_outer_mul_inner_normal_add_rem_tube hδC hδC₀ hdC_cont hdC_C2 hdC_eik
    hdC_comp hp_C_meas hp_C_int hξ hνC_cont hνC_lim
    (F := fun ε x ↦ couplingGradCortexD (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x *
      ⟪gradient (ψ ε) x, ξ x⟫)
    (Q := fun ε x ↦ ε * ‖gradient (ψ ε) x‖ ^ 2) (rem_Q := rem_gradC) (q₀ := fun _ ↦ 1)
    (J_ε := fun ε x ↦ -⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
      gradient (fun w ↦ c w y (ρa ε x) (pfUnitNormal (ψ ε) x)) x, pfUnitNormal (ψ ε) x⟫)
    (J₀ := fun x ↦ -⟪surfaceTensionConst • ∫ y in levelSet dM 0,
      gradient (fun w ↦ c w y (ρa₀ x) (gradient dC x)) x ∂μHE[2], gradient dC x⟫)
    (R := fun ε x ↦ D2 ε x + D3 ε x) hpt_eq
    (hgradC_decomp.mono fun ε h x hx ↦ by rw [h x hx, mul_one]) continuousOn_const
    hrem_gradC_cont hrem_gradC_bdd
    ((hW1_cont.and hνC_cont).mono fun ε ⟨⟨_, hc1⟩, hν⟩ ↦ (hc1.inner hν).neg)
    ⟨M1, hM10, hW1_bd.mono fun ε hw1 x hx ↦ by
      rw [abs_neg]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (norm_pfUnitNormal_le_one _ _) (norm_nonneg _)).trans
          (by simpa [mul_one] using hw1 x hx))⟩
    (fun x₀ hx₀ ↦ ((hW1_lim x₀ hx₀).inner (hνC_lim x₀ hx₀)).neg)
    (by filter_upwards [hψ_grad_cont, hρa_C1, hIr_cont, hJν_cont, hW3_cont, hνC_cont] with
          ε hgψ hρ1 ⟨_, hirc⟩ hJc ⟨_, hc3⟩ hν
        exact (((((continuousOn_const.mul hgψ.norm).mul
          ((contDiffOn_gradient_of_contDiffOn hUC hρ1).continuousOn.inner hgψ)).neg.mul hirc).mul
          (hν.inner hξ_open)).add (((hc3.inner ((continuousOn_const.mul hgψ.norm).smul
            (continuousOn_matVecMul hJc hgψ))).neg.mul (hν.inner hξ_open)))))
    ⟨Cρ1 * Mr * M_ξ + CJ1 * M3 * M_ξ, by positivity,
     Cρ2 * Mr * M_ξ + CJ2 * M3 * M_ξ, by positivity, by
      filter_upwards [Filter.eventually_of_mem self_mem_nhdsWithin (fun ε (hε : 0 < ε) ↦ hε),
        hrρ, hIr_bd, hrJ, hW3_bd] with ε hε h1 hir h2 hw3 x hx
      have hξx : |⟪pfUnitNormal (ψ ε) x, ξ x⟫| ≤ M_ξ := (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_pfUnitNormal_le_one _ _) (norm_nonneg _)).trans
          (by simpa [one_mul] using hMξ x hx))
      have hb2 : |D2 ε x| ≤ (Cρ1 * |p_C (dC x / ε)| + Cρ2 * ε) * (Mr * M_ξ) := by
        dsimp only [D2]; rw [abs_mul, abs_mul, abs_neg, mul_assoc]
        exact mul_le_mul (h1 x hx) (mul_le_mul (hir x hx) hξx (abs_nonneg _) hMr0)
          (by positivity) (by positivity)
      have hb3 : |D3 ε x| ≤ (M3 * (CJ1 * |p_C (dC x / ε)| + CJ2 * ε)) * M_ξ := by
        dsimp only [D3]; rw [abs_mul, abs_neg]
        exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hw3 x hx) (h2 x hx) (norm_nonneg _) hM30)) hξx (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add hb2 hb3).trans_eq (by ring))⟩
  have hUC₀ := isOpen_openTube hdC_cont δC₀
  have hsurf_eq : ∀ x₀ ∈ levelSet dC 0,
      ⟪∫ y in levelSet dM 0, gradient (fun w ↦ c w y (ρa₀ x₀) (gradient dC x₀)) x₀ ∂μHE[2],
        gradient dC x₀⟫ =
      ⟪gradient (sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀) x₀, gradient dC x₀⟫ := by
    intro x₀ hx₀
    have hx₀U := levelSet_subset_openTube (abs_zero.trans_lt (hδC.trans hδC₀)) hx₀
    have hhd := hasGradientAt_sharpMembrKernel_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik
      hdM_comp hdC_cont hdC_C2 hc hρa₀_C1 hx₀
    rw [show sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ =
        fun z ↦ ∫ y in levelSet dM 0, c z y (ρa₀ z) (gradient dC z) ∂μHE[2] from
        funext (sharpCouplingIntMembr_def _ _ _ _), hhd.gradient,
      inner_add_left, inner_add_left, real_inner_smul_left, horth x₀ hx₀, mul_zero, add_zero,
      inner_matVecMul_of_isSymm (euclideanHessian_isSymm ((hdC_C2 x₀ hx₀U).contDiffAt
        (hUC₀.mem_nhds hx₀U))),
      matVecMul_euclideanHessian_gradient_eq_zero hUC₀ hdC_C2 hdC_eik hx₀U, inner_zero_right,
      add_zero]
  refine (hlim.congr fun ε ↦ (cortexCouplingPairingD_def _ _ _ _ _ _ _ _).symm).trans_eq
    (congrArg nhds <| (congrArg (surfaceTensionConst * ·)
      (setIntegral_congr_fun hdC_comp.isClosed.measurableSet fun x hx ↦ by
        rw [real_inner_smul_left, hsurf_eq x hx]; ring)).trans
      (neg_sq_surfaceTension_integral_eq _))

/-- **Sharp-interface limit of $\bar E_\varepsilon$** (`cortexCouplingPairingE`). -/
theorem tendsto_cortexCouplingPairingE_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 2 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hψ_reg : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, ContDiffAt ℝ 2 (ψ ε) x ∧ gradient (ψ ε) x ≠ 0)
    (hρa_C1 : ∀ᶠ ε in N0, ContDiffOn ℝ 1 (ρa ε) (openTube dC δC))
    (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC₀))
    (hρa_tgrad_bdd : ∃ R_gρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖matVecMul (pfTangentProj (ψ ε) x) (gradient (ρa ε) x)‖ ≤ R_gρ)
    (hρa_tgrad_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      matVecMul (pfTangentProj (ψ q.1) q.2) (gradient (ρa q.1) q.2))
      (N0 ×ˢ 𝓝 x₀) (𝓝 (tangentialGrad dC ρa₀ x₀)))
    (hJν_cont : ∀ᶠ ε in N0, ContinuousOn (ambientJacobianMat (pfUnitNormal (ψ ε))) (openTube dC δC))
    (hJν_bdd : ∃ R_J ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖ambientJacobianMat (pfUnitNormal (ψ ε)) x‖ ≤ R_J)
    (hJν_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      ambientJacobianMat (pfUnitNormal (ψ q.1)) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (euclideanHessian dC x₀)))
    {rem_gC : ℝ → E3 → ℝ} (hgC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      glEnergyDensity ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gC ε) (openTube dC δC))
    (hrem_gC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε)
    (hψ_grad_cont : ∀ᶠ ε in N0, ContinuousOn (gradient (ψ ε)) (openTube dC δC))
    (hrem_Jν : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖(ε * ‖gradient (ψ ε) x‖) •
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x)‖ ≤
        C₁ * |p_C (dC x / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ cortexCouplingPairingE (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε)
        (ρa ε) ξ) N0 (𝓝 (-(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
        (tangentialDiv dC (fun z ↦ ∫ y in levelSet dM 0,
            gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) ∂μHE[2]) x +
          extMeanCurv dC x * ⟪∫ y in levelSet dM 0,
            gradient (fun ν ↦ c x y (ρa₀ x) ν) (gradient dC x) ∂μHE[2], gradient dC x⟫) *
          ⟪gradient dC x, ξ x⟫ ∂μHE[2])) := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  have hdC_C2δ := hdC_C2.mono hsubC; have hdC_eikδ := hdC_eik.mono hsubC
  have hUC := isOpen_openTube hdC_cont δC
  have hgν_C1 := (contDiff_partials_of_contDiff_coupling (k := 1) hc).2.2.2
  let cj : Fin 3 → E3 → E3 → ℝ → E3 → ℝ :=
    fun j x y r ν ↦ gradient (fun w ↦ c x y r w) ν j
  have hcoord_C1 (j : Fin 3) : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦
      cj j p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp hgν_C1
  have hJ_coord (j : Fin 3) := tendsto_membr_proj_grad_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik
    hdM_comp hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hgM_decomp hrem_gM_cont
    hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim (Φ := cj j) (hcoord_C1 j)
    hψ_reg hρa_C1 hρa₀_C1 hρa_tgrad_bdd hρa_tgrad_lim hJν_cont hJν_bdd hJν_lim
  obtain ⟨hW3_lim, hW3_cont, M3, hM30, hW3_bd⟩ := tendsto_membr_param_vec hδM hdM_cont hdM_C2
    hdM_eik hdM_comp hdC_cont hdC_C2δ hdC_eikδ hdC_comp hp_gM_meas hp_gM_int hgM_decomp
    hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim
    (Φ := fun x y r ν ↦ gradient (fun w ↦ c x y r w) ν) hgν_C1.continuous
  obtain ⟨M_ξ, hMξ0, hMξ⟩ := exists_bound_on_openTube_of_continuousOn_closedTube
    hdC_cont hdC_C2δ hdC_eikδ hdC_comp hξ
  have hξ_open := hξ.mono (openTube_subset_closedTube dC δC)
  let K_div : ℝ → E3 → E3 := fun ε x ↦
    -(2 : ℝ) • matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (pfUnitNormal (ψ ε) x) -
      (ambientJacobianMat (pfUnitNormal (ψ ε)) x).trace • pfUnitNormal (ψ ε) x
  let E1 : ℝ → E3 → ℝ := fun ε x ↦ -⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
      gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x),
      (ε * ‖gradient (ψ ε) x‖) • matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x)
        (gradient (ψ ε) x)⟫ * ⟪pfUnitNormal (ψ ε) x, ξ x⟫
  have hpt_eq : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      couplingGradCortexE (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x * ⟪gradient (ψ ε) x, ξ x⟫ =
        glEnergyDensity ε (ψ ε) x * ((-((∑ j : Fin 3, matVecMul (pfTangentProj (ψ ε) x)
          (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y • gradient (fun z ↦
            gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z) j) x) j) +
          ⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
            gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x), K_div ε x⟫)) *
          ⟪pfUnitNormal (ψ ε) x, ξ x⟫) + E1 ε x := by
    filter_upwards [hψ_reg, hρa_C1, hW3_cont, Filter.eventually_all.mpr fun j ↦ (hJ_coord j).1]
      with ε hψr hρ1 ⟨hi3, _⟩ hi_j x hx
    obtain ⟨hψ2, hne⟩ := hψr x hx
    have hn : ‖gradient (ψ ε) x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hν_d := (differentiableAt_inv_norm_gradient_and_pfUnitNormal hψ2 hne).2
    have hρ_d := ((hρ1 x hx).contDiffAt (hUC.mem_nhds hx)).differentiableAt one_ne_zero
    have hV_diff (y : E3) : DifferentiableAt ℝ
        (fun z ↦ gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z)) x :=
      (((hgν_C1.comp (contDiff_fst.prodMk ((contDiff_const (c := y)).prodMk
        contDiff_snd))).contDiffAt).differentiableAt one_ne_zero).comp x
        (differentiableAt_id.prodMk (hρ_d.prodMk hν_d))
    let L1 : E3 →L[ℝ] ℝ := innerSL ℝ ((ε * ‖gradient (ψ ε) x‖) •
      matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x))
    let L3 : E3 →L[ℝ] ℝ := innerSL ℝ (matrixDiv (fun z ↦ ‖gradient (ψ ε) z‖⁻¹ •
      pfTangentProj (ψ ε) z) x)
    let P_clm (j : Fin 3) : E3 →L[ℝ] ℝ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (pfTangentProj (ψ ε) x))
    let fE1 : E3 → ℝ := fun y ↦ ‖gradient (ψ ε) x‖⁻¹ * L1 (glEnergyDensity ε (φ ε) y •
      gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x))
    let fE2 : E3 → ℝ := fun y ↦ (glEnergyDensity ε (ψ ε) x * ‖gradient (ψ ε) x‖⁻¹) *
      ∑ j : Fin 3, P_clm j (glEnergyDensity ε (φ ε) y • gradient (fun z ↦
        gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z) j) x)
    let fE3 : E3 → ℝ := fun y ↦ glEnergyDensity ε (ψ ε) x * L3 (glEnergyDensity ε (φ ε) y •
      gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x))
    let fE12 : E3 → ℝ := fun y ↦ fE1 y + fE2 y
    have hi_sum : IntegrableOn (fun y ↦ ∑ j : Fin 3, P_clm j (glEnergyDensity ε (φ ε) y •
        gradient (fun z ↦ gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z) j) x))
        (openTube dM δM) :=
      integrable_finsetSum Finset.univ fun j _ ↦ (P_clm j).integrable_comp (hi_j j x hx)
    have hf1 : IntegrableOn fE1 (openTube dM δM) := (L1.integrable_comp (hi3 x)).const_mul _
    have hf2 : IntegrableOn fE2 (openTube dM δM) := hi_sum.const_mul _
    have hf3 : IntegrableOn fE3 (openTube dM δM) := (L3.integrable_comp (hi3 x)).const_mul _
    have hf12 : IntegrableOn fE12 (openTube dM δM) := hf1.add hf2
    have hfun : (fun y ↦ glEnergyDensity ε (φ ε) y * cortexNormalDiv ε c (ψ ε) (ρa ε) y x) =
        fun y ↦ fE12 y + fE3 y := funext fun y ↦ by
      dsimp only [fE12, fE1, fE2, fE3]
      rw [cortexNormalDiv_decomp_eq ε hψ2 hne (hV_diff y),
        pfTangentProj_grad_glEnergyDensity_eq ε hψ2 hne,
        trace_transpose_ambientJacobianMat_symm_eq _ (pfTangentProj_isSymm (ψ ε) x)]
      have hL1 : L1 (glEnergyDensity ε (φ ε) y •
          gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x)) =
          (ε * ‖gradient (ψ ε) x‖ * glEnergyDensity ε (φ ε) y) *
            ⟪gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x),
              matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x)⟫ := by
        simp only [L1, innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
        ring
      have hL3 : L3 (glEnergyDensity ε (φ ε) y •
          gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x)) =
          glEnergyDensity ε (φ ε) y * ⟪gradient (fun ν ↦ c x y (ρa ε x) ν)
            (pfUnitNormal (ψ ε) x), matrixDiv (fun z ↦ ‖gradient (ψ ε) z‖⁻¹ •
              pfTangentProj (ψ ε) z) x⟫ := by
        simp only [L3, innerSL_apply_apply, real_inner_comm, real_inner_smul_left]
      have hP (j : Fin 3) : P_clm j (glEnergyDensity ε (φ ε) y • gradient (fun z ↦
          gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z) j) x) =
          glEnergyDensity ε (φ ε) y * matVecMul (pfTangentProj (ψ ε) x) (gradient (fun z ↦
            gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z) j) x) j := by
        simp only [P_clm, ContinuousLinearMap.comp_apply, PiLp.proj_apply, map_smul, smul_eq_mul,
          ← matVecMul_def]
      rw [hL1, hL3, Finset.sum_congr rfl fun j _ ↦ hP j, mul_add, mul_add]
      have hS_eq : glEnergyDensity ε (φ ε) y * (glEnergyDensity ε (ψ ε) x *
            ‖gradient (ψ ε) x‖⁻¹ * ∑ i : Fin 3, matVecMul (pfTangentProj (ψ ε) x)
              (gradient (fun z ↦ gradient (fun ν ↦ c z y (ρa ε z) ν)
                (pfUnitNormal (ψ ε) z) i) x) i) =
          glEnergyDensity ε (ψ ε) x * ‖gradient (ψ ε) x‖⁻¹ *
            ∑ i : Fin 3, glEnergyDensity ε (φ ε) y *
              matVecMul (pfTangentProj (ψ ε) x) (gradient (fun z ↦
                gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z) i) x) i := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hS_eq, real_inner_smul_right]; ring
    rw [couplingGradCortexE_def, hfun, integral_add (f := fE12) (g := fE3) hf12 hf3,
      integral_add (f := fE1) (g := fE2) hf1 hf2]
    dsimp only [fE1, fE2, fE3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (P_clm j).integrable_comp (hi_j j x hx),
      L1.integral_comp_comm (hi3 x), L3.integral_comp_comm (hi3 x)]
    have hP_comm (j : Fin 3) : (∫ y in openTube dM δM, P_clm j (glEnergyDensity ε (φ ε) y •
        gradient (fun z ↦ cj j z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x)) =
        matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun z ↦ cj j z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x) j := by
      simpa only [P_clm, ContinuousLinearMap.comp_apply, PiLp.proj_apply, ← matVecMul_def] using
        (P_clm j).integral_comp_comm (hi_j j x hx)
    simp_rw [hP_comm]
    have hL1_int : L1 (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
        gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x)) =
        (ε * ‖gradient (ψ ε) x‖) * ⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x),
          matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x)⟫ := by
      simp only [L1, innerSL_apply_apply, real_inner_smul_left, real_inner_comm]
    have hL3_int : L3 (∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
        gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x)) =
        ⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x),
          matrixDiv (fun z ↦ ‖gradient (ψ ε) z‖⁻¹ • pfTangentProj (ψ ε) z) x⟫ := by
      simp only [L3, innerSL_apply_apply, real_inner_comm]
    have hK_inner : ‖gradient (ψ ε) x‖ * ⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x),
        matrixDiv (fun z ↦ ‖gradient (ψ ε) z‖⁻¹ • pfTangentProj (ψ ε) z) x⟫ =
        ⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
          gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x), K_div ε x⟫ := by
      rw [← real_inner_smul_right, norm_grad_smul_matrixDiv_inv_gradNorm_pfTangentProj_eq hψ2 hne]
    have hE1 : E1 ε x = -((ε * ‖gradient (ψ ε) x‖) * ⟪∫ y in openTube dM δM,
        glEnergyDensity ε (φ ε) y •
          gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x),
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (gradient (ψ ε) x)⟫) *
        ⟪pfUnitNormal (ψ ε) x, ξ x⟫ := by
      simp only [E1, real_inner_smul_right]
    rw [hL1_int, hL3_int, inner_gradient_eq_norm_mul_inner_pfUnitNormal (ψ ε) ξ x, hE1, ← hK_inner]
    dsimp only [cj]; field_simp [hn]; ring
  obtain ⟨R_J, hRJ0, hJ_bd⟩ := hJν_bdd; obtain ⟨CJ1, hCJ1, CJ2, hCJ2, hrJ⟩ := hrem_Jν
  have htr_cont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.trace) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have hK_cont : ∀ᶠ ε in N0, ContinuousOn (K_div ε) (openTube dC δC) := by
    filter_upwards [hJν_cont, hνC_cont] with ε hJc hν
    exact ((continuousOn_matVecMul hJc hν).const_smul (-(2 : ℝ))).sub
      ((htr_cont.comp_continuousOn hJc).smul hν)
  have hK_bdd : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, ‖K_div ε x‖ ≤ 21 * R_J := by
    filter_upwards [hJ_bd] with ε hj x hx
    have htr : |(ambientJacobianMat (pfUnitNormal (ψ ε)) x).trace| ≤ 3 * R_J := by
      rw [Matrix.trace]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        (Matrix.norm_apply_le_norm _ (i := i) (j := i)).trans (hj x hx)).trans_eq
        (by simp))
    have hnorm_mv : ‖matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x)
        (pfUnitNormal (ψ ε) x)‖ ≤ 9 * R_J * 1 :=
      (norm_matVecMul_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hj x hx) (by norm_num))
        (norm_pfUnitNormal_le_one _ _) (norm_nonneg _) (by positivity))
    dsimp only [K_div]
    calc ‖-(2 : ℝ) • matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) x) (pfUnitNormal (ψ ε) x) -
            (ambientJacobianMat (pfUnitNormal (ψ ε)) x).trace • pfUnitNormal (ψ ε) x‖
        ≤ 2 * (9 * R_J * 1) + 3 * R_J * 1 := (norm_sub_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_eq_abs]; norm_num; linarith)
          (by rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul htr (norm_pfUnitNormal_le_one _ _) (norm_nonneg _) (by positivity)))
      _ = 21 * R_J := by ring
  have hK_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦ K_div q.1 q.2) (N0 ×ˢ 𝓝 x₀)
      (𝓝 (extMeanCurv dC x₀ • gradient dC x₀)) := fun x₀ hx₀ ↦ by
    have hUC₀ := isOpen_openTube hdC_cont δC₀
    have hx₀U := levelSet_subset_openTube (abs_zero.trans_lt (hδC.trans hδC₀)) hx₀
    have hlim := ((tendsto_matVecMul (hJν_lim x₀ hx₀) (hνC_lim x₀ hx₀)).const_smul (-(2 : ℝ))).sub
      ((htr_cont.tendsto _ |>.comp (hJν_lim x₀ hx₀)).smul (hνC_lim x₀ hx₀))
    rwa [matVecMul_euclideanHessian_gradient_eq_zero hUC₀ hdC_C2 hdC_eik hx₀U, smul_zero, zero_sub,
      ← neg_smul, ← extMeanCurv_def] at hlim
  choose Mj hMj0 hMj using fun j : Fin 3 ↦ (hJ_coord j).2.2.1
  let W₀ : E3 → E3 := fun z ↦ ∫ y in levelSet dM 0,
    gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) ∂μHE[2]
  have hlim := tendsto_outer_mul_inner_normal_add_rem_tube hδC hδC₀ hdC_cont hdC_C2 hdC_eik
    hdC_comp hp_C_meas hp_C_int hξ hνC_cont hνC_lim
    (F := fun ε x ↦ couplingGradCortexE (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x *
      ⟪gradient (ψ ε) x, ξ x⟫)
    (Q := fun ε x ↦ glEnergyDensity ε (ψ ε) x) (rem_Q := rem_gC) (q₀ := fun _ ↦ 1)
    (J_ε := fun ε x ↦ -((∑ j : Fin 3, matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM,
        glEnergyDensity ε (φ ε) y • gradient (fun z ↦
          gradient (fun ν ↦ c z y (ρa ε z) ν) (pfUnitNormal (ψ ε) z) j) x) j) +
      ⟪∫ y in openTube dM δM, glEnergyDensity ε (φ ε) y •
        gradient (fun ν ↦ c x y (ρa ε x) ν) (pfUnitNormal (ψ ε) x), K_div ε x⟫))
    (J₀ := fun x ↦ -(surfaceTensionConst * tangentialDiv dC W₀ x +
      ⟪surfaceTensionConst • W₀ x, extMeanCurv dC x • gradient dC x⟫))
    (R := E1) hpt_eq (hgC_decomp.mono fun ε h x hx ↦ by rw [h x hx, mul_one]) continuousOn_const
    hrem_gC_cont hrem_gC_bdd
    (((Filter.eventually_all.mpr fun j ↦ (hJ_coord j).2.1).and (hW3_cont.and hK_cont)).mono
      fun ε ⟨hjc, ⟨_, hc3⟩, hkc⟩ ↦ ((continuousOn_finsetSum Finset.univ fun j _ ↦
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp_continuousOn (hjc j)).add
        (hc3.inner hkc)).neg)
    ⟨(∑ j : Fin 3, Mj j) + M3 * (21 * R_J),
      add_nonneg (Finset.sum_nonneg fun j _ ↦ hMj0 j) (by positivity),
      ((Filter.eventually_all.mpr hMj).and (hW3_bd.and hK_bdd)).mono fun ε ⟨hmj, hw3, hk⟩ x hx ↦ by
        rw [abs_neg]; exact (abs_add_le _ _).trans (add_le_add
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            (PiLp.norm_apply_le _ j).trans (hmj j x hx)))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hw3 x hx) (hk x hx)
            (norm_nonneg _) hM30)))⟩
    (fun x₀ hx₀ ↦ by
      have hGM_meas := hdM_comp.isClosed.measurableSet
      have hGM_fin := levelSet_zero_hausdorffMeasure_lt_top hδM hdM_cont hdM_C2 hdM_eik hdM_comp
      have hWj_eq (j : Fin 3) : (fun z ↦ W₀ z j) = fun z ↦ ∫ y in levelSet dM 0,
          gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) j ∂μHE[2] := funext fun z ↦ by
        let pr := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
        have hg_c : Continuous (fun y : E3 ↦ gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z)) :=
          hgν_C1.continuous.comp (continuous_const.prodMk
            (continuous_id.prodMk (continuous_const.prodMk continuous_const)) :
            Continuous fun y : E3 ↦ (z, y, ρa₀ z, gradient dC z))
        obtain ⟨Mw, hMw⟩ := hdM_comp.exists_bound_of_continuousOn hg_c.continuousOn
        have hint : IntegrableOn (fun y ↦ gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z))
            (levelSet dM 0) μHE[2] :=
          (integrableOn_const hGM_fin.ne (C := max Mw 0)).mono'
            (hg_c.continuousOn.aestronglyMeasurable hGM_meas)
            ((ae_restrict_mem hGM_meas).mono fun y hy ↦ (hMw y hy).trans (le_max_left _ _))
        simpa only [W₀, pr, Function.comp_def, PiLp.proj_apply] using
          (pr.integral_comp_comm hint).symm
      have hWj_diff (j : Fin 3) : DifferentiableAt ℝ (fun z ↦ W₀ z j) x₀ := by
        rw [hWj_eq j]
        exact (hasGradientAt_sharpMembrKernel_tube hδM hδC hδC₀ hdM_cont hdM_C2 hdM_eik
          hdM_comp hdC_cont hdC_C2 (hcoord_C1 j) hρa₀_C1 hx₀).differentiableAt
      have hW₀_diff : DifferentiableAt ℝ W₀ x₀ := by
        rw [show W₀ = fun z ↦ ∑ j : Fin 3, (W₀ z j) • stdBasisVec j from
          funext fun z ↦ (sum_smul_stdBasisVec (W₀ z)).symm]
        exact DifferentiableAt.fun_sum fun j _ ↦ (hWj_diff j).smul_const (stdBasisVec j)
      have hdiv_eq : ∑ j : Fin 3, (surfaceTensionConst • tangentialGrad dC
          (fun z ↦ ∫ y in levelSet dM 0, gradient (fun ν ↦ c z y (ρa₀ z) ν) (gradient dC z) j
            ∂μHE[2]) x₀) j = surfaceTensionConst * tangentialDiv dC W₀ x₀ := by
        simp_rw [← hWj_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, tangentialGrad_def]
        rw [← trace_transpose_ambientJacobianMat_symm_eq W₀ (tangentProjMatrix_isSymm dC x₀) x₀,
          trace_transpose_ambientJacobianMat_mul_tangentProjMatrix dC hW₀_diff]
      rw [← hdiv_eq]
      exact ((tendsto_finsetSum Finset.univ fun j _ ↦
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.tendsto _).comp
          ((hJ_coord j).2.2.2 x₀ hx₀)).add ((hW3_lim x₀ hx₀).inner (hK_lim x₀ hx₀))).neg)
    (by filter_upwards [hψ_grad_cont, hJν_cont, hW3_cont, hνC_cont] with ε hgψ hJc ⟨_, hc3⟩ hν
        exact ((hc3.inner ((continuousOn_const.mul hgψ.norm).smul
          (continuousOn_matVecMul hJc hgψ))).neg.mul (hν.inner hξ_open)))
    ⟨CJ1 * M3 * M_ξ, by positivity, CJ2 * M3 * M_ξ, by positivity, by
      filter_upwards [Filter.eventually_of_mem self_mem_nhdsWithin (fun ε (hε : 0 < ε) ↦ hε),
        hrJ, hW3_bd] with ε hε h2 hw3 x hx
      have hξx : |⟪pfUnitNormal (ψ ε) x, ξ x⟫| ≤ M_ξ := (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_pfUnitNormal_le_one _ _) (norm_nonneg _)).trans
          (by simpa [one_mul] using hMξ x hx))
      dsimp only [E1]; rw [abs_mul, abs_neg]
      exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hw3 x hx) (h2 x hx) (norm_nonneg _) hM30)) hξx (abs_nonneg _)
        (by positivity)).trans_eq (by ring)⟩
  refine (hlim.congr fun ε ↦ (cortexCouplingPairingE_def _ _ _ _ _ _ _ _).symm).trans_eq
    (congrArg nhds <| (congrArg (surfaceTensionConst * ·) (integral_congr_ae (.of_forall fun x ↦ by
      dsimp [W₀]; rw [real_inner_smul_left, real_inner_smul_right]; ring))).trans
      (neg_sq_surfaceTension_integral_eq _))

/-- **Sharp-interface limit of $\bar H_\varepsilon$** (`activeLinkerPairingH`). -/
theorem tendsto_activeLinkerPairingH_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ 2 (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hψ_reg : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, ContDiffAt ℝ 2 (ψ ε) x ∧ gradient (ψ ε) x ≠ 0)
    (hρa_C1 : ∀ᶠ ε in N0, ContDiffOn ℝ 1 (ρa ε) (openTube dC δC))
    (hρa₀_C1 : ContDiffOn ℝ 1 ρa₀ (openTube dC δC₀))
    (hρa_tgrad_bdd : ∃ R_gρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖matVecMul (pfTangentProj (ψ ε) x) (gradient (ρa ε) x)‖ ≤ R_gρ)
    (hρa_tgrad_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      matVecMul (pfTangentProj (ψ q.1) q.2) (gradient (ρa q.1) q.2))
      (N0 ×ˢ 𝓝 x₀) (𝓝 (tangentialGrad dC ρa₀ x₀)))
    (hJν_cont : ∀ᶠ ε in N0, ContinuousOn (ambientJacobianMat (pfUnitNormal (ψ ε))) (openTube dC δC))
    (hJν_bdd : ∃ R_J ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      ‖ambientJacobianMat (pfUnitNormal (ψ ε)) x‖ ≤ R_J)
    (hJν_lim : ∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦
      ambientJacobianMat (pfUnitNormal (ψ q.1)) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (euclideanHessian dC x₀)))
    {rem_gC : ℝ → E3 → ℝ} (hgC_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      glEnergyDensity ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_gC ε x)
    (hrem_gC_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gC ε) (openTube dC δC))
    (hrem_gC_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |rem_gC ε x| ≤ C₁ * |p_C (dC x / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ activeLinkerPairingH (openTube dC δC) (openTube dM δM) ε c (φ ε) (ψ ε)
        (ρa ε) ξ) N0 (𝓝 (-(surfaceTensionConst ^ 2) * ∫ x in levelSet dC 0,
        ρa₀ x * ⟪tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
          deriv (fun r ↦ c z y r (gradient dC z)) (ρa₀ z) ∂μHE[2]) x, ξ x⟫ ∂μHE[2])) := by
  have hsubC := (openTube_subset_closedTube dC δC).trans (closedTube_subset_openTube_of_lt hδC₀)
  let cr : E3 → E3 → ℝ → E3 → ℝ := fun x y r ν ↦ deriv (fun s ↦ c x y s ν) r
  have hcr_C1 : ContDiff ℝ 1 (fun p : E3 × E3 × ℝ × E3 ↦ cr p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (contDiff_partials_of_contDiff_coupling (k := 1) hc).2.2.1
  obtain ⟨hint_H, hT_cont, ⟨M_T, hMT0, hMT⟩, hT_lim⟩ := tendsto_membr_proj_grad_tube hδM hδC hδC₀
    hdM_cont hdM_C2 hdM_eik hdM_comp hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int
    hgM_decomp hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hνC_cont hνC_lim (Φ := cr)
    hcr_C1 hψ_reg hρa_C1 hρa₀_C1 hρa_tgrad_bdd hρa_tgrad_lim hJν_cont hJν_bdd hJν_lim
  obtain ⟨R_ρ, hRρ0, hρ_le⟩ := hρa_bdd
  obtain ⟨M_ξ, hMξ0, hMξ⟩ := exists_bound_on_openTube_of_continuousOn_closedTube
    hdC_cont (hdC_C2.mono hsubC) (hdC_eik.mono hsubC) hdC_comp hξ
  have hξ_open := hξ.mono (openTube_subset_closedTube dC δC)
  have hlim := tendsto_outer_mul_inner_tube hδC hδC₀ hdC_cont hdC_C2 hdC_eik hdC_comp
    hp_C_meas hp_C_int
    (F := fun ε x ↦ ⟪momentumForceH (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x, ξ x⟫)
    (Q := fun ε x ↦ glEnergyDensity ε (ψ ε) x) (rem_Q := rem_gC) (q₀ := fun _ ↦ 1)
    (I_ε := fun ε x ↦ -ρa ε x * ⟪matVecMul (pfTangentProj (ψ ε) x) (∫ y in openTube dM δM,
      glEnergyDensity ε (φ ε) y • gradient (fun z ↦ cr z y (ρa ε z) (pfUnitNormal (ψ ε) z)) x),
      ξ x⟫)
    (I₀ := fun x ↦ -ρa₀ x * ⟪surfaceTensionConst • tangentialGrad dC (fun z ↦ ∫ y in levelSet dM 0,
      cr z y (ρa₀ z) (gradient dC z) ∂μHE[2]) x, ξ x⟫)
    (hint_H.mono fun ε hi x hx ↦ by
      rw [momentumForceH_eq_smul_integral (hi x hx), real_inner_smul_left]; ring)
    (hgC_decomp.mono fun ε h x hx ↦ by rw [h x hx, mul_one]) continuousOn_const
    hrem_gC_cont hrem_gC_bdd
    ((hρa_cont.and hT_cont).mono fun ε ⟨hρc, htc⟩ ↦ hρc.neg.mul (htc.inner (𝕜 := ℝ) hξ_open))
    ⟨R_ρ * (M_T * M_ξ), by positivity, (hρ_le.and hMT).mono fun ε ⟨hρx, htx⟩ x hx ↦ by
      rw [abs_mul, abs_neg]; exact mul_le_mul (hρx x hx) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (htx x hx) (hMξ x hx) (norm_nonneg _) hMT0)) (abs_nonneg _) hRρ0⟩
    (fun x₀ hx₀ ↦ (hρa_lim x₀ hx₀).neg.mul ((hT_lim x₀ hx₀).inner
      ((hξ_open.continuousAt ((isOpen_openTube hdC_cont δC).mem_nhds
        (levelSet_subset_openTube (abs_zero.trans_lt hδC) hx₀))).tendsto.comp tendsto_snd)))
  refine (hlim.congr fun ε ↦ (activeLinkerPairingH_def _ _ _ _ _ _ _ _).symm).trans_eq
    (congrArg nhds <| (congrArg (surfaceTensionConst * ·) (integral_congr_ae (.of_forall fun _ ↦ by
      rw [real_inner_smul_left]; ring))).trans (neg_sq_surfaceTension_integral_eq _))

end CortexForceLimits

end SharpCouplingForceLimits

/-! ### 5. Curved concentric-spheres sharp-interface witness -/

section ConcentricSpheresWitness

private lemma sphereOptimalProfile_tube_props (R δ : ℝ) (hδR : δ < R) :
    (∀ x ∈ openTube (sphereSignedDist (d := 3) R) δ, x ≠ 0) ∧
    ContDiffOn ℝ 2 (sphereSignedDist (d := 3) R) (openTube (sphereSignedDist (d := 3) R) δ) ∧
    IsEikonalOn (sphereSignedDist (d := 3) R) (openTube (sphereSignedDist (d := 3) R) δ) ∧
    IsCompact (levelSet (sphereSignedDist (d := 3) R) 0) ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ {x : E3}, x ≠ 0 →
      gradient (fun z : E3 ↦ optimalProfile (sphereSignedDist R z / ε)) x =
        (ε⁻¹ * optimalProfileDeriv (sphereSignedDist R x / ε)) • gradient (sphereSignedDist R) x ∧
      pfUnitNormal (fun z : E3 ↦ optimalProfile (sphereSignedDist R z / ε)) x =
        gradient (sphereSignedDist R) x ∧
      glEnergyDensity ε (fun z : E3 ↦ optimalProfile (sphereSignedDist R z / ε)) x =
        ε⁻¹ * optimalProfileDeriv (sphereSignedDist R x / ε) ^ 2 := by
  have hne : ∀ x ∈ openTube (sphereSignedDist (d := 3) R) δ, x ≠ 0 := fun x hx h0 ↦ by
    rw [mem_openTube_iff, sphereSignedDist_apply, h0, norm_zero] at hx
    linarith [(abs_lt.mp hx).1]
  refine ⟨hne, fun x hx ↦ (((contDiffAt_norm ℝ (hne x hx)).sub
      contDiffAt_const).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (sphereSignedDist_apply R y).symm)).contDiffWithinAt,
    (isEikonalOn_sphereSignedDist R).mono hne,
    (levelSet_zero_sphereSignedDist (d := 3) R).symm ▸ isCompact_sphere (0 : E3) R,
    fun {ε} hε {x} hx ↦ ?_⟩
  have hd : HasGradientAt (sphereSignedDist R) (gradient (sphereSignedDist R) x) x := by
    rw [gradient_sphereSignedDist R hx]; exact hasGradientAt_sphereSignedDist R hx
  have hg : HasDerivAt (fun r : ℝ ↦ optimalProfile (r / ε))
      (ε⁻¹ * optimalProfileDeriv (sphereSignedDist R x / ε)) (sphereSignedDist R x) :=
    ((hasDerivAt_optimalProfile _).comp (sphereSignedDist R x)
      (by simpa using (hasDerivAt_id' (sphereSignedDist R x)).div_const ε)).congr_deriv
      (mul_comm _ _)
  have hgrad : gradient (fun z : E3 ↦ optimalProfile (sphereSignedDist R z / ε)) x =
      (ε⁻¹ * optimalProfileDeriv (sphereSignedDist R x / ε)) • gradient (sphereSignedDist R) x := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr <|
      (hg.hasFDerivAt.comp x (hasGradientAt_iff_hasFDerivAt.mp hd)).congr_fderiv ?_).gradient
    ext v; simp [map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]
  have hnorm_d : ‖gradient (sphereSignedDist R) x‖ = 1 := (isEikonalOn_sphereSignedDist R).2 x hx
  have hc_pos : 0 < ε⁻¹ * optimalProfileDeriv (sphereSignedDist R x / ε) :=
    mul_pos (inv_pos.mpr hε) (optimalProfileDeriv_pos _)
  refine ⟨hgrad, ?_, ?_⟩
  · rw [pfUnitNormal_def, hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hnorm_d, mul_one,
      smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  · rw [glEnergyDensity_def, hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hnorm_d,
      mul_one, ← half_optimalProfileDeriv_sq_eq_doubleWell]
    field_simp [hε.ne']; ring

/-- **Curved concentric-spheres witness (`couplingIntCortex`)**: for cortex sphere $S^2(1)$ with
exact optimal-profile phase field $\psi_\varepsilon(x) = q(d_C(x)/\varepsilon)$, the inner cortex
integral on $T_{1/4}(S^2(1))$ converges jointly to $Z\,C_\Sigma^0$ along $\mathcal{N}_0^+ \times
\mathcal{N}(y_0)$. -/
theorem concentricSpheres_tendsto_couplingIntCortex {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {ρa₀ : E3 → ℝ} (hρa₀ : Continuous ρa₀) (y₀ : E3) :
    Tendsto (fun q : ℝ × E3 ↦ couplingIntCortex (openTube (sphereSignedDist 1) (1 / 4)) q.1 c
        (fun x ↦ optimalProfile (sphereSignedDist 1 x / q.1)) ρa₀ q.2)
      (N0 ×ˢ 𝓝 y₀)
      (𝓝 (surfaceTensionConst *
        sharpCouplingIntCortex (Metric.sphere (0 : E3) 1) c (sphereSignedDist 1) ρa₀ y₀)) := by
  obtain ⟨hne1, hC2_1, heik1, hcomp1, hid1⟩ :=
    sphereOptimalProfile_tube_props 1 (1 / 4) (by norm_num)
  have hgd1_c := (contDiffOn_gradient_of_contDiffOn
    (isOpen_openTube (continuous_sphereSignedDist 1) (1 / 4)) hC2_1).continuousOn
  obtain ⟨R_ρ, hRρ0, hρ_le⟩ := exists_bound_on_openTube_of_continuousOn_closedTube
    (continuous_sphereSignedDist 1) hC2_1 heik1 hcomp1 hρa₀.continuousOn
  obtain ⟨hjoint, -, -⟩ := tendsto_couplingIntCortex_joint (by norm_num : (0 : ℝ) < 1 / 4)
    (continuous_sphereSignedDist 1) hC2_1 heik1 hcomp1 hc (p_g := fun _ ↦ 0) measurable_const
    (integrable_zero _ _ _) (ψ := fun ε x ↦ optimalProfile (sphereSignedDist 1 x / ε))
    (ρa := fun _ ↦ ρa₀) (rem_g := fun _ _ ↦ 0) (ρa₀ := ρa₀)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) x hx ↦ by
      rw [(hid1 hε (hne1 x hx)).2.2, add_zero])
    (Eventually.of_forall fun _ ↦ continuousOn_const)
    ⟨0, le_rfl, 0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩
    (Eventually.of_forall fun _ ↦ hρa₀.continuousOn)
    ⟨R_ρ, hRρ0, Eventually.of_forall fun _ x hx ↦ by simpa [Real.norm_eq_abs] using hρ_le x hx⟩
    (fun x _ ↦ hρa₀.continuousAt.tendsto.comp tendsto_snd)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      hgd1_c.congr fun x hx ↦ (hid1 hε (hne1 x hx)).2.1)
    (fun x hx ↦ by
      have hxU := (isOpen_openTube (continuous_sphereSignedDist 1) (1 / 4)).mem_nhds
        (levelSet_subset_openTube (by norm_num) hx)
      exact ((hgd1_c.continuousAt hxU).tendsto.comp tendsto_snd).congr'
        (Eventually.mono (Filter.prod_mem_prod self_mem_nhdsWithin hxU) fun ⟨ε, z⟩ ⟨hε, hz⟩ ↦
          ((hid1 hε (hne1 z hz)).2.1).symm))
  simpa only [levelSet_zero_sphereSignedDist] using hjoint y₀

/-- **Curved concentric-spheres witness (`membrCouplingPairingA`)**: on the concentric 3D spheres
$S^2(1)$ (cortex) and $S^2(2)$ (membrane) with exact optimal-profile phase fields, the diffuse
membrane coupling pairing $\bar A_\varepsilon$ converges to its sharp-interface limit with prefactor
$Z^2$. -/
theorem concentricSpheres_membrCouplingPairingA_limit {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2))
    {ρa₀ : E3 → ℝ} (hρa₀ : Continuous ρa₀) {ξ : E3 → E3} (hξ : Continuous ξ) :
    Tendsto (fun ε ↦ membrCouplingPairingA (openTube (sphereSignedDist 2) (1 / 4))
        (openTube (sphereSignedDist 1) (1 / 4)) ε c
        (fun y ↦ optimalProfile (sphereSignedDist 2 y / ε))
        (fun x ↦ optimalProfile (sphereSignedDist 1 x / ε)) ρa₀ ξ) N0
      (𝓝 (surfaceTensionConst ^ 2 * ∫ y in Metric.sphere (0 : E3) 2,
        extMeanCurv (sphereSignedDist 2) y *
          sharpCouplingIntCortex (Metric.sphere (0 : E3) 1) c (sphereSignedDist 1) ρa₀ y *
          ⟪gradient (sphereSignedDist 2) y, ξ y⟫ ∂μHE[2])) := by
  obtain ⟨hne1, hC2_1, heik1, hcomp1, hid1⟩ :=
    sphereOptimalProfile_tube_props 1 (1 / 4) (by norm_num)
  obtain ⟨hne2, hC2_2, heik2, hcomp2, hid2⟩ :=
    sphereOptimalProfile_tube_props 2 (1 / 2) (by norm_num)
  have hsub2 : openTube (sphereSignedDist (d := 3) 2) (1 / 4) ⊆
      openTube (sphereSignedDist (d := 3) 2) (1 / 2) :=
    (openTube_subset_closedTube _ _).trans (closedTube_subset_openTube_of_lt (by norm_num))
  have hgd1_c := (contDiffOn_gradient_of_contDiffOn
    (isOpen_openTube (continuous_sphereSignedDist 1) (1 / 4)) hC2_1).continuousOn
  have hgd2_c := (contDiffOn_gradient_of_contDiffOn
    (isOpen_openTube (continuous_sphereSignedDist 2) (1 / 2)) hC2_2).continuousOn.mono hsub2
  obtain ⟨R_ρ, hRρ0, hρ_le⟩ := exists_bound_on_openTube_of_continuousOn_closedTube
    (continuous_sphereSignedDist 1) hC2_1 heik1 hcomp1 hρa₀.continuousOn
  have hlim := tendsto_membrCouplingPairingA_tube (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (continuous_sphereSignedDist 2) hC2_2 heik2 hcomp2 (continuous_sphereSignedDist 1) hC2_1 heik1
    hcomp1 (p_gC := fun _ ↦ 0) measurable_const (integrable_zero _ _ _) (p_M := fun _ ↦ 0)
    measurable_const (integrable_zero _ _ _) hξ.continuousOn
    (φ := fun ε y ↦ optimalProfile (sphereSignedDist 2 y / ε))
    (ψ := fun ε x ↦ optimalProfile (sphereSignedDist 1 x / ε))
    (ρa := fun _ ↦ ρa₀) (rem_gC := fun _ _ ↦ 0) (ρa₀ := ρa₀)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) x hx ↦ by
      rw [(hid1 hε (hne1 x hx)).2.2, add_zero])
    (Eventually.of_forall fun _ ↦ continuousOn_const)
    ⟨0, le_rfl, 0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩
    (Eventually.of_forall fun _ ↦ hρa₀.continuousOn)
    ⟨R_ρ, hRρ0, Eventually.of_forall fun _ x hx ↦ by simpa [Real.norm_eq_abs] using hρ_le x hx⟩
    (fun x _ ↦ hρa₀.continuousAt.tendsto.comp tendsto_snd)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      hgd1_c.congr fun x hx ↦ (hid1 hε (hne1 x hx)).2.1)
    (fun x hx ↦ by
      have hxU := (isOpen_openTube (continuous_sphereSignedDist 1) (1 / 4)).mem_nhds
        (levelSet_subset_openTube (by norm_num) hx)
      exact ((hgd1_c.continuousAt hxU).tendsto.comp tendsto_snd).congr'
        (Eventually.mono (Filter.prod_mem_prod self_mem_nhdsWithin hxU) fun ⟨ε, z⟩ ⟨hε, hz⟩ ↦
          ((hid1 hε (hne1 z hz)).2.1).symm))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      hgd2_c.congr fun y hy ↦ (hid2 hε (hne2 y (hsub2 hy))).2.1)
    (fun y hy ↦ by
      have hyU := (isOpen_openTube (continuous_sphereSignedDist 2) (1 / 4)).mem_nhds
        (levelSet_subset_openTube (by norm_num) hy)
      exact ((hgd2_c.continuousAt hyU).tendsto.comp tendsto_snd).congr'
        (Eventually.mono (Filter.prod_mem_prod self_mem_nhdsWithin hyU) fun ⟨ε, z⟩ ⟨hε, hz⟩ ↦
          ((hid2 hε (hne2 z (hsub2 hz))).2.1).symm))
    hc (rem_curvM := fun _ _ ↦ 0)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) y hy ↦ by
      have hy0 := hne2 y (hsub2 hy)
      have hc_pos : 0 < ε⁻¹ * optimalProfileDeriv (sphereSignedDist 2 y / ε) :=
        mul_pos (inv_pos.mpr hε) (optimalProfileDeriv_pos _)
      rw [pfMeanCurv_def, (hid2 hε hy0).1, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
        (isEikonalOn_sphereSignedDist 2).2 y hy0, mul_one, concentricSpheres_glChemPot hε hy0,
        extMeanCurv_sphereSignedDist 2 hy0]
      ring)
    (Eventually.of_forall fun _ ↦ continuousOn_const)
    ⟨0, le_rfl, 0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩
  simpa only [levelSet_zero_sphereSignedDist] using hlim

end ConcentricSpheresWitness

end Papers.arxiv_2302_04612
