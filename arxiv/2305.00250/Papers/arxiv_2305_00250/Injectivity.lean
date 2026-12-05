module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Ning, Fuqun Han, Jun Zou, "A
   direct sampling-based deep learning approach for inverse medium scattering problems",
   arXiv:2305.00250, https://arxiv.org/abs/2305.00250, DOI:
   https://doi.org/10.1088/1361-6420/ad0dba. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00250.Defs
public import Papers.arxiv_2305_00250.HankelDerivatives
public import Papers.arxiv_2305_00250.AnalyticContinuation
public import Papers.arxiv_2305_00250.MomentCompleteness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import all Papers.arxiv_2305_00250.Defs
import all Papers.arxiv_2305_00250.HankelDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Regularity and Injectivity of the Direct Sampling Operator

Proves `C^∞(Ω)` smoothness, `ℂ`-linearity, and injectivity of the direct sampling integral
operator `𝒯 : L²(S) → C^∞(Ω)` on `S = ∂B(0, R) ⊂ ℝ^N` (`N ∈ {2, 3}`, `k > 0`, `R > 0`) for any
nonempty open subdomain `Ω ⊆ B(0, R)` (Theorem 1), together with the
comparison between phased and modulus near-field index functions (Remark 1):

* `C^∞` smoothness of `𝒯(u)` on `B(0, R)` and `Ω`, and the `ℂ`-linear map `dsmOperatorLpLinear`.
* Radial conjugate Green's kernel `radialConjGreen` matching `star (G(t • v, y))` along rays
  `t • v` (`t ∈ (-R, R)`), together with derivative non-vanishing at `s = R²`.
* Inductive differentiation under the integral sign along `t • v` and moment extraction via
  `iteratedDeriv_comp_quad_zero` and `ae_eq_zero_of_forall_sphere_moment_eq_zero`.
* Injectivity of both `dsmOperatorLp` and its outgoing `ℝ³` variant (`dsmOperatorOutgoing`).
* Remark 1: injectivity of `phasedNearFieldIndex`, phase invariance of `nearFieldIndex`,
  non-injectivity of `nearFieldIndex`, and a concrete non-vacuity witness.

## Main declarations

* `Papers.arxiv_2305_00250.dsmOperator_smoothOn_ball`,
  `Papers.arxiv_2305_00250.dsmOperator_smoothOn_open`,
  `Papers.arxiv_2305_00250.dsmOperatorLp_smoothOn`: `C^∞` regularity of `𝒯(u)` inside `B(0, R)`.
* `Papers.arxiv_2305_00250.dsmOperator_add`, `Papers.arxiv_2305_00250.dsmOperator_smul`,
  `Papers.arxiv_2305_00250.dsmOperatorLpLinear`: `ℂ`-linearity of `𝒯`.
* `Papers.arxiv_2305_00250.radialConjGreen`,
  `Papers.arxiv_2305_00250.radialConjGreen_eq_star_freeSpaceGreen`,
  `Papers.arxiv_2305_00250.hasDerivAt_iteratedDeriv_radialConjGreen`,
  `Papers.arxiv_2305_00250.iteratedDeriv_radialConjGreen_ne_zero`: radial conjugate Green's
  kernel calculus.
* `Papers.arxiv_2305_00250.iteratedDeriv_dsmOperator_radial`: ray-derivative integral formula.
* `Papers.arxiv_2305_00250.theorem1_dsmOperator_eq_zero_of_eqOn`,
  `Papers.arxiv_2305_00250.theorem1_dsmOperator_injective`,
  `Papers.arxiv_2305_00250.theorem1_dsmOperator_injective_outgoing`: Theorem 1 (`𝒯` is smooth
  and injective, both for literal Eq. (4) and outgoing `ℝ³` Green's kernels).
* `Papers.arxiv_2305_00250.remark1_phased_injective`,
  `Papers.arxiv_2305_00250.remark1_nearFieldIndex_phase_invariant`,
  `Papers.arxiv_2305_00250.remark1_nearFieldIndex_not_injective`: Remark 1.
* `Papers.arxiv_2305_00250.theorem1_nonvacuity_witness`: explicit non-vacuity witness on `ℝ²`.

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`):
  * Theorem 1 (`\label{operator,theorem}`, lines 158–181): `𝒯 : L²(S) → C^∞(Ω)` is injective.
  * Remark 1 (lines 251–253): injectivity of phased index functions vs. modulus index functions.

## Formalization Notes

Theorem 1 itself holds unconditionally for every `k > 0`, `R > 0`, and nonempty open `Ω ⊆ B(0, R)`
in `ℝ²` and `ℝ³`. In the source proof (`dl_dsm27april23.tex:167-181`), the final appeal to
injectivity of the boundary single-layer potential on `S = ∂B(0, R)` overlooks interior Dirichlet
eigenvalues of `-Δ` on `B(0, R)`; here the theorem is proved directly inside `B(0, R)` via
real-analytic continuation and radial multipole moments.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_00250

/-! ### Private definitional bridges and smooth kernel helper -/

private lemma dsmOperatorLp_eq (N : ℕ) (k R : ℝ) (Ω : Set (Euc N))
    (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Ω) :
    dsmOperatorLp N k R Ω u x = dsmOperator N k R (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) := by
  rfl

private lemma radialHankel1_eq (ν k s : ℝ) :
    radialHankel1 ν k s =
      ((s ^ (-ν / 2) : ℝ) : ℂ) * Complex.hankelH1 (ν : ℂ) ((k * Real.sqrt s : ℝ) : ℂ) := by
  rfl

private lemma radialHankel2_eq (ν k s : ℝ) :
    radialHankel2 ν k s =
      ((s ^ (-ν / 2) : ℝ) : ℂ) * Complex.hankelH2 (ν : ℂ) ((k * Real.sqrt s : ℝ) : ℂ) := by
  rfl

private lemma integrable_of_lp {N : ℕ} {R : ℝ}
    (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) :
    Integrable (u : sphere (0 : Euc N) R → ℂ) (sphereSurfaceMeasure N R) :=
  (Lp.memLp u).integrable one_le_two

private lemma contDiffOn_ofReal_mul_norm {N : ℕ} (c : ℝ) :
    ContDiffOn ℝ ∞ (fun p : Euc N × Euc N ↦ ((c * ‖p.1 - p.2‖ : ℝ) : ℂ))
      {p : Euc N × Euc N | p.1 ≠ p.2} := by
  let W : Set (Euc N × Euc N) := {p : Euc N × Euc N | p.1 ≠ p.2}
  have hnorm : ContDiffOn ℝ ∞ (fun p : Euc N × Euc N ↦ ‖p.1 - p.2‖) W :=
    (contDiff_fst.sub contDiff_snd).contDiffOn.norm ℝ fun p hp ↦ sub_ne_zero.mpr hp
  have heq : (fun p : Euc N × Euc N ↦ ((c * ‖p.1 - p.2‖ : ℝ) : ℂ)) =
      fun p ↦ Complex.ofRealCLM (c * ‖p.1 - p.2‖) := by
    ext p; simp [Complex.ofRealCLM_apply]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hnorm)

private lemma contDiffOn_star_freeSpaceGreen {N : ℕ} {k : ℝ} (hk : 0 < k) :
    ContDiffOn ℝ ∞ (fun p : Euc N × Euc N ↦ star (freeSpaceGreen N k p.1 p.2))
      {p : Euc N × Euc N | p.1 ≠ p.2} := by
  let W : Set (Euc N × Euc N) := {p : Euc N × Euc N | p.1 ≠ p.2}
  have hnorm_pos : ∀ p ∈ W, 0 < ‖p.1 - p.2‖ := fun p hp ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have harg : ContDiffOn ℝ ∞ (fun p : Euc N × Euc N ↦ ((k * ‖p.1 - p.2‖ : ℝ) : ℂ)) W :=
    contDiffOn_ofReal_mul_norm k
  have hker : ContDiffOn ℝ ∞
      (fun p : Euc N × Euc N ↦
        if N = 2 then
          (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖p.1 - p.2‖ : ℝ) : ℂ)
        else
          Complex.exp (-Complex.I * ((k * ‖p.1 - p.2‖ : ℝ) : ℂ)) /
            ((4 * Real.pi * ‖p.1 - p.2‖ : ℝ) : ℂ)) W := by
    split_ifs
    · have hh1 : ContDiffOn ℝ ∞ (Complex.hankelH1 0) Complex.slitPlane :=
        ((Complex.analyticOnNhd_hankelH1 0).contDiffOn_of_completeSpace (𝕜 := ℂ)).restrict_scalars
          ℝ
      refine contDiffOn_const.mul (hh1.comp harg fun p hp ↦ ?_)
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl (by simpa using mul_pos hk (hnorm_pos p hp))
    · have hnum : ContDiffOn ℝ ∞
          (fun p : Euc N × Euc N ↦ Complex.exp (-Complex.I * ((k * ‖p.1 - p.2‖ : ℝ) : ℂ))) W :=
        (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ |>.comp_contDiffOn
          (contDiffOn_const.mul harg)
      have hden : ContDiffOn ℝ ∞
          (fun p : Euc N × Euc N ↦ ((4 * Real.pi * ‖p.1 - p.2‖ : ℝ) : ℂ)) W := by
        simpa [mul_assoc] using contDiffOn_ofReal_mul_norm (N := N) (4 * Real.pi)
      have hden_inv : ContDiffOn ℝ ∞
          (fun p : Euc N × Euc N ↦ (((4 * Real.pi * ‖p.1 - p.2‖ : ℝ) : ℂ))⁻¹) W :=
        hden.fun_inv fun p hp ↦
          Complex.ofReal_ne_zero.mpr (by have := hnorm_pos p hp; positivity)
      exact (hnum.mul hden_inv).congr fun p _ ↦ div_eq_mul_inv _ _
  have hstar := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hker
  refine hstar.congr fun p hp ↦ ?_
  have hne : p.1 ≠ p.2 := hp
  simp only [Function.comp_apply, freeSpaceGreen_def, hne, ↓reduceIte]
  rfl

/-! ### Smoothness and linearity of the direct sampling operator `𝒯` -/

/-- For `k > 0` and any `sphereSurfaceMeasure N R`-integrable density `u`, the direct sampling
output `𝒯(u)` is `C^∞` on the open ball `B(0, R)`. -/
theorem dsmOperator_smoothOn_ball {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R)) :
    ContDiffOn ℝ ∞ (dsmOperator N k R u) (Metric.ball (0 : Euc N) R) := by
  let μ := sphereSurfaceMeasure N R
  let W : Set (Euc N × Euc N) := {p : Euc N × Euc N | p.1 ≠ p.2}
  let F : Euc N × Euc N → ℂ := fun p ↦ star (freeSpaceGreen N k p.1 p.2)
  have hW_open : IsOpen W := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hF_smooth : ContDiffOn ℝ ∞ F W := contDiffOn_star_freeSpaceGreen hk
  have hUW : ∀ x ∈ Metric.ball (0 : Euc N) R, ∀ y : sphere (0 : Euc N) R, (x, (y : Euc N)) ∈ W := by
    intro x hx y hxy
    have hx_norm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hy_norm : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
    have hxy' : x = (y : Euc N) := hxy
    linarith [hxy' ▸ hy_norm]
  have hCompact : CompactSpace (sphere (0 : Euc N) R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc N) R)
  have hre_int : Integrable (fun y : sphere (0 : Euc N) R ↦ (u y).re) μ :=
    Complex.reCLM.integrable_comp hu
  have him_int : Integrable (fun y : sphere (0 : Euc N) R ↦ (u y).im) μ :=
    Complex.imCLM.integrable_comp hu
  have hs_re : ContDiffOn ℝ ∞
      (fun x : Euc N ↦ ∫ y : sphere (0 : Euc N) R, (u y).re • F (x, (y : Euc N)) ∂μ)
      (Metric.ball (0 : Euc N) R) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hre_int continuous_subtype_val
      hW_open hF_smooth hUW
  have hs_im : ContDiffOn ℝ ∞
      (fun x : Euc N ↦ ∫ y : sphere (0 : Euc N) R, (u y).im • F (x, (y : Euc N)) ∂μ)
      (Metric.ball (0 : Euc N) R) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn him_int continuous_subtype_val
      hW_open hF_smooth hUW
  refine (hs_re.add ((contDiffOn_const (c := Complex.I)).mul hs_im)).congr fun x hx ↦ ?_
  have hint_re : Integrable (fun y : sphere (0 : Euc N) R ↦ (u y).re • F (x, (y : Euc N))) μ :=
    TauCeti.integrable_smul_of_continuousOn hre_int continuous_subtype_val
      hF_smooth.continuousOn (hUW x hx)
  have hint_im :
      Integrable (fun y : sphere (0 : Euc N) R ↦ Complex.I * ((u y).im • F (x, (y : Euc N)))) μ :=
    (TauCeti.integrable_smul_of_continuousOn him_int continuous_subtype_val
      hF_smooth.continuousOn (hUW x hx)).const_mul Complex.I
  rw [dsmOperator_def]
  have hsplit :
      (fun y : sphere (0 : Euc N) R ↦ u y * F (x, (y : Euc N))) =
        fun y : sphere (0 : Euc N) R ↦
          (u y).re • F (x, (y : Euc N)) + Complex.I * ((u y).im • F (x, (y : Euc N))) := by
    ext y
    have hdecomp : u y = ((u y).re : ℂ) + Complex.I * ((u y).im : ℂ) := by
      simpa [mul_comm] using (Complex.re_add_im (u y)).symm
    conv_lhs => rw [hdecomp]
    rw [Complex.real_smul, Complex.real_smul]
    ring
  change (∫ y : sphere (0 : Euc N) R, u y * F (x, (y : Euc N)) ∂μ) = _
  rw [hsplit, integral_add hint_re hint_im, integral_const_mul]

/-- For `k > 0` and any subdomain `Ω ⊆ B(0, R)`, `𝒯(u)` is `C^∞` on `Ω` for every integrable
`u : ∂B(0, R) → ℂ`. -/
theorem dsmOperator_smoothOn_open {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {Ω : Set (Euc N)} (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R)) :
    ContDiffOn ℝ ∞ (dsmOperator N k R u) Ω :=
  (dsmOperator_smoothOn_ball hk hu).mono hΩsub

/-- For `k > 0` and `Ω ⊆ B(0, R)`, `𝒯(u)` is `C^∞` on `Ω` for every `u ∈ L²(∂B(0, R))`. -/
theorem dsmOperatorLp_smoothOn {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {Ω : Set (Euc N)} (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R)
    (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) :
    ContDiffOn ℝ ∞ (dsmOperator N k R (u : sphere (0 : Euc N) R → ℂ)) Ω :=
  dsmOperator_smoothOn_open hk hΩsub (integrable_of_lp u)

/-- Almost-everywhere congruence of the direct sampling operator `𝒯`. -/
theorem dsmOperator_congr_ae {N : ℕ} (k R : ℝ)
    {u₁ u₂ : sphere (0 : Euc N) R → ℂ} (h : u₁ =ᵐ[sphereSurfaceMeasure N R] u₂) :
    dsmOperator N k R u₁ = dsmOperator N k R u₂ := by
  ext x
  simp only [dsmOperator_def]
  exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

private lemma integrable_mul_star_freeSpaceGreen {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R))
    {x : Euc N} (hx : x ∈ Metric.ball (0 : Euc N) R) :
    Integrable (fun y : sphere (0 : Euc N) R ↦ u y * star (freeSpaceGreen N k x (y : Euc N)))
      (sphereSurfaceMeasure N R) := by
  have hx_norm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hcont : Continuous (fun y : sphere (0 : Euc N) R ↦
      star (freeSpaceGreen N k x (y : Euc N))) :=
    continuous_star.comp (continuous_freeSpaceGreen_sphere hk hx_norm)
  have hCompact : CompactSpace (sphere (0 : Euc N) R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc N) R)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hcomm : (fun y : sphere (0 : Euc N) R ↦ u y * star (freeSpaceGreen N k x (y : Euc N))) =
      fun y : sphere (0 : Euc N) R ↦ star (freeSpaceGreen N k x (y : Euc N)) * u y :=
    funext fun y ↦ mul_comm _ _
  rw [hcomm]
  exact hu.bdd_mul (c := C) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hC y (Set.mem_univ y))

/-- Additivity of `𝒯` at points `x ∈ B(0, R)` for `k > 0` and integrable densities. -/
theorem dsmOperator_add {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {u v : sphere (0 : Euc N) R → ℂ}
    (hu : Integrable u (sphereSurfaceMeasure N R))
    (hv : Integrable v (sphereSurfaceMeasure N R))
    {x : Euc N} (hx : x ∈ Metric.ball (0 : Euc N) R) :
    dsmOperator N k R (u + v) x = dsmOperator N k R u x + dsmOperator N k R v x := by
  simp only [dsmOperator_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_star_freeSpaceGreen hk hu hx)
    (integrable_mul_star_freeSpaceGreen hk hv hx)

/-- `ℂ`-homogeneity of `𝒯`. -/
theorem dsmOperator_smul (N : ℕ) (k R : ℝ) (c : ℂ)
    (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    dsmOperator N k R (c • u) x = c * dsmOperator N k R u x := by
  simp only [dsmOperator_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Additivity of `dsmOperatorLp` on `Ω ⊆ B(0, R)` when `k > 0`. -/
theorem dsmOperatorLp_add {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {Ω : Set (Euc N)} (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R)
    (u v : Lp ℂ 2 (sphereSurfaceMeasure N R)) :
    dsmOperatorLp N k R Ω (u + v) = dsmOperatorLp N k R Ω u + dsmOperatorLp N k R Ω v := by
  ext x
  have heq := congrFun (dsmOperator_congr_ae k R (Lp.coeFn_add u v)) (x : Euc N)
  simp only [Pi.add_apply, dsmOperatorLp_eq] at heq ⊢
  rw [heq]
  exact dsmOperator_add hk (integrable_of_lp u) (integrable_of_lp v) (hΩsub x.2)

/-- `ℂ`-homogeneity of `dsmOperatorLp`. -/
theorem dsmOperatorLp_smul (N : ℕ) (k R : ℝ) (Ω : Set (Euc N)) (c : ℂ)
    (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) :
    dsmOperatorLp N k R Ω (c • u) = c • dsmOperatorLp N k R Ω u := by
  ext x
  have heq := congrFun (dsmOperator_congr_ae k R (Lp.coeFn_smul c u)) (x : Euc N)
  simp only [Pi.smul_apply, smul_eq_mul, dsmOperatorLp_eq] at heq ⊢
  rw [heq]
  exact dsmOperator_smul N k R c (u : sphere (0 : Euc N) R → ℂ) (x : Euc N)

/-- The direct sampling operator `𝒯 : L²(S) →ₗ[ℂ] (Ω → ℂ)` as a `ℂ`-linear map for `k > 0`
and `Ω ⊆ B(0, R)`. -/
def dsmOperatorLpLinear (N : ℕ) (k R : ℝ) (Ω : Set (Euc N)) (hk : 0 < k)
    (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R) :
    Lp ℂ 2 (sphereSurfaceMeasure N R) →ₗ[ℂ] (Ω → ℂ) where
  toFun := dsmOperatorLp N k R Ω
  map_add' := dsmOperatorLp_add hk hΩsub
  map_smul' := dsmOperatorLp_smul N k R Ω

@[simp]
theorem dsmOperatorLpLinear_apply (N : ℕ) (k R : ℝ) (Ω : Set (Euc N)) (hk : 0 < k)
    (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R) (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Ω) :
    dsmOperatorLpLinear N k R Ω hk hΩsub u x = dsmOperatorLp N k R Ω u x := by
  rw [dsmOperatorLpLinear]
  rfl

/-! ### Radial conjugate Green's kernel and derivative non-vanishing -/

/-- Radial conjugate Helmholtz Green's kernel `s ↦ star(G(x, y))` as a function of `s = ‖x - y‖²`
in `ℝ²` (`(-i/4) H_0^{(2)}(k √s)`) and `ℝ³` (`(i/4) √(k/(2π)) s^{-1/4} H_{1/2}^{(1)}(k √s)`). -/
def radialConjGreen (N : ℕ) (k s : ℝ) : ℂ :=
  if N = 2 then
    (-Complex.I / 4) * radialHankel2 0 k s
  else
    (Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
      radialHankel1 (1 / 2) k s

theorem radialConjGreen_two (k s : ℝ) :
    radialConjGreen 2 k s = (-Complex.I / 4) * radialHankel2 0 k s := by
  simp [radialConjGreen]

theorem radialConjGreen_three (k s : ℝ) :
    radialConjGreen 3 k s =
      (Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
        radialHankel1 (1 / 2) k s := by
  simp [radialConjGreen]

private lemma star_hankelH1_zero_pos {x : ℝ} (hx : 0 < x) :
    star (Complex.hankelH1 0 (x : ℂ)) = Complex.hankelH2 0 (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.hankelH1_eq 0 hx0, Complex.hankelH2_eq 0 hx0]
  obtain ⟨rY, hrY⟩ := exists_ofReal_besselY 0 hx
  have hrY' : Complex.besselY 0 (x : ℂ) = (rY : ℂ) := by simpa using hrY
  have hrJ : Complex.besselJ 0 (x : ℂ) = ((Real.besselJ 0 x : ℝ) : ℂ) :=
    (Real.ofReal_besselJ_of_pos 0 hx).symm
  rw [hrJ, hrY']
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma star_hankelH2_one_half_pos {x : ℝ} (hx : 0 < x) :
    star (Complex.hankelH2 (1 / 2 : ℂ) (x : ℂ)) = Complex.hankelH1 (1 / 2 : ℂ) (x : ℂ) := by
  rw [Complex.hankelH2_one_half hx, Complex.hankelH1_one_half hx]
  simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma norm_smul_sub_sq_eq {N : ℕ} {R : ℝ} {v : Euc N} (hv : ‖v‖ = 1)
    (t : ℝ) (y : sphere (0 : Euc N) R) :
    ‖t • v - (y : Euc N)‖ ^ 2 = t ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * t + R ^ 2 := by
  have hy : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs,
    real_inner_smul_left, hy]
  ring

/-- Along any unit ray `x = t • v` with `t ∈ (-R, R)` and `y ∈ ∂B(0, R)`, `radialConjGreen` at
`t² - 2 ⟨v, y⟩ t + R²` equals `star (freeSpaceGreen N k (t • v) y)` for `N ∈ {2, 3}`. -/
theorem radialConjGreen_eq_star_freeSpaceGreen {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R : ℝ} (hk : 0 < k) {v : Euc N} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (-R) R) (y : sphere (0 : Euc N) R) :
    radialConjGreen N k (t ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * t + R ^ 2) =
      star (freeSpaceGreen N k (t • v) (y : Euc N)) := by
  have habs : |t| < R := abs_lt.mpr ht
  have hy_norm : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
  have htv_norm : ‖t • v‖ < R := by
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact habs
  have hne : t • v ≠ (y : Euc N) := fun heq ↦ by linarith [heq ▸ hy_norm]
  set r : ℝ := ‖t • v - (y : Euc N)‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hs_eq : t ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * t + R ^ 2 = r ^ 2 :=
    (norm_smul_sub_sq_eq hv t y).symm
  have hsqrt : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr_pos.le
  have hkr : 0 < k * r := mul_pos hk hr_pos
  rw [hs_eq]
  rcases hN with rfl | rfl
  · rw [radialConjGreen_two, freeSpaceGreen_two hne]
    have h2 := radialGreen2_eq_radialHankel1 k (r ^ 2)
    rw [hsqrt] at h2
    have h2' := congrArg star h2
    have hcoeff : star (Complex.I / 4 : ℂ) = -Complex.I / 4 := by
      simp only [star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
    have hrad : star (radialHankel1 0 k (r ^ 2)) = radialHankel2 0 k (r ^ 2) := by
      rw [radialHankel1_eq, radialHankel2_eq, hsqrt]
      simp only [neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul,
        Complex.ofReal_zero, star_hankelH1_zero_pos hkr]
    conv_rhs at h2' => rw [star_mul, hcoeff, hrad, mul_comm]
    exact h2'.symm
  · rw [radialConjGreen_three, freeSpaceGreen_three hne]
    have h3 : Complex.exp (-Complex.I * ((k * ‖t • v - (y : Euc 3)‖ : ℝ) : ℂ)) /
          ((4 * Real.pi * ‖t • v - (y : Euc 3)‖ : ℝ) : ℂ) =
        (-Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
          radialHankel2 (1 / 2) k (r ^ 2) := by
      simpa [r, hsqrt] using radialGreen3_eq_radialHankel2 hk (sq_pos_of_pos hr_pos)
    have h3' := congrArg star h3
    have hcoeff :
        star (-Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) =
          Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ) := by
      simp only [star_mul, star_div₀, Complex.star_def, map_neg, Complex.conj_I, map_ofNat,
        Complex.conj_ofReal, neg_neg]
      ring
    have hrad : star (radialHankel2 (1 / 2) k (r ^ 2)) = radialHankel1 (1 / 2) k (r ^ 2) := by
      rw [radialHankel2_eq, radialHankel1_eq, hsqrt, star_mul]
      have hre : star (((r ^ 2) ^ (-(1 / 2 : ℝ) / 2) : ℝ) : ℂ) =
          (((r ^ 2) ^ (-(1 / 2 : ℝ) / 2) : ℝ) : ℂ) := by
        simp
      have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [hre, h12, star_hankelH2_one_half_pos hkr, mul_comm]
    conv_rhs at h3' => rw [star_mul, hcoeff, hrad, mul_comm]
    exact h3'.symm

private lemma iteratedDeriv_const_mul_on_Ioi {c : ℂ} {f : ℝ → ℂ}
    (hf : ∀ r : ℕ, ∀ {s : ℝ}, s ∈ Ioi (0 : ℝ) →
      HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f s) s) :
    ∀ r : ℕ, ∀ {s : ℝ}, s ∈ Ioi (0 : ℝ) →
      iteratedDeriv r (fun t ↦ c * f t) s = c * iteratedDeriv r f s := by
  intro r
  induction r with
  | zero => intro s _; simp
  | succ r ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have heq : EqOn (iteratedDeriv r (fun t ↦ c * f t)) (fun t ↦ c * iteratedDeriv r f t)
        (Ioi 0) := fun t ht ↦ ih ht
    rw [heq.deriv isOpen_Ioi hs]
    exact ((hf r hs).const_mul c).deriv

private lemma radialConjGreen_eq_const_mul (N : ℕ) (k : ℝ) :
    (N = 2 ∧ radialConjGreen N k = fun t ↦ (-Complex.I / 4) * radialHankel2 0 k t) ∨
    (N ≠ 2 ∧ radialConjGreen N k = fun t ↦
      (Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
        radialHankel1 (1 / 2) k t) := by
  by_cases hN2 : N = 2
  · left
    exact ⟨hN2, by subst hN2; ext t; exact radialConjGreen_two k t⟩
  · right
    exact ⟨hN2, by ext t; simp [radialConjGreen, hN2]⟩

/-- `r`-th `s`-derivative of `radialConjGreen N k` satisfies `HasDerivAt` for `k > 0`, `s > 0`. -/
theorem hasDerivAt_iteratedDeriv_radialConjGreen (N r : ℕ) {k s : ℝ}
    (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (iteratedDeriv r (radialConjGreen N k))
      (iteratedDeriv (r + 1) (radialConjGreen N k) s) s := by
  rcases radialConjGreen_eq_const_mul N k with ⟨_, hfun⟩ | ⟨_, hfun⟩
  · have hmul : ∀ q : ℕ, ∀ {t : ℝ}, t ∈ Ioi (0 : ℝ) →
        iteratedDeriv q (radialConjGreen N k) t =
          (-Complex.I / 4) * iteratedDeriv q (radialHankel2 0 k) t := by
      intro q t ht
      rw [hfun]
      exact iteratedDeriv_const_mul_on_Ioi
        (fun m _ hm ↦ hasDerivAt_iteratedDeriv_radialHankel2 m 0 hk hm) q ht
    have hd := (hasDerivAt_iteratedDeriv_radialHankel2 r 0 hk hs).const_mul (-Complex.I / 4)
    have heq : EqOn (iteratedDeriv r (radialConjGreen N k))
        (fun t ↦ (-Complex.I / 4) * iteratedDeriv r (radialHankel2 0 k) t) (Ioi 0) :=
      fun t ht ↦ hmul r ht
    rw [hmul (r + 1) hs]
    exact hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs))
  · have hmul : ∀ q : ℕ, ∀ {t : ℝ}, t ∈ Ioi (0 : ℝ) →
        iteratedDeriv q (radialConjGreen N k) t =
          (Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
            iteratedDeriv q (radialHankel1 (1 / 2) k) t := by
      intro q t ht
      rw [hfun]
      exact iteratedDeriv_const_mul_on_Ioi
        (fun m _ hm ↦ hasDerivAt_iteratedDeriv_radialHankel1 m (1 / 2) hk hm) q ht
    have hd := (hasDerivAt_iteratedDeriv_radialHankel1 r (1 / 2) hk hs).const_mul
      (Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ))
    have heq : EqOn (iteratedDeriv r (radialConjGreen N k))
        (fun t ↦ (Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
          iteratedDeriv r (radialHankel1 (1 / 2) k) t) (Ioi 0) :=
      fun t ht ↦ hmul r ht
    rw [hmul (r + 1) hs]
    exact hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs))

/-- Non-vanishing of `iteratedDeriv m (radialConjGreen N k) s` for `k > 0`, `s > 0`
(in particular at `s = R²`). -/
theorem iteratedDeriv_radialConjGreen_ne_zero (N m : ℕ) {k s : ℝ}
    (hk : 0 < k) (hs : 0 < s) :
    iteratedDeriv m (radialConjGreen N k) s ≠ 0 := by
  rcases radialConjGreen_eq_const_mul N k with ⟨_, hfun⟩ | ⟨_, hfun⟩
  · rw [hfun, iteratedDeriv_const_mul_on_Ioi
      (fun r _ hr ↦ hasDerivAt_iteratedDeriv_radialHankel2 r 0 hk hr) m hs]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
      (iteratedDeriv_radialHankel2_ne_zero m 0 hk hs)
  · rw [hfun, iteratedDeriv_const_mul_on_Ioi
      (fun r _ hr ↦ hasDerivAt_iteratedDeriv_radialHankel1 r (1 / 2) hk hr) m hs]
    have hsq_pos : 0 < Real.sqrt (k / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero
      (mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num))
        (Complex.ofReal_ne_zero.mpr hsq_pos.ne'))
      (iteratedDeriv_radialHankel1_ne_zero m (1 / 2) hk hs)

/-! ### Differentiation of `𝒯(u)(t • v)` along rays and moment extraction -/

private lemma quad_pos_on_Ioo {N : ℕ} {R : ℝ} (hR : 0 < R) {v : Euc N} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (-R / 2) (R / 2)) (y : sphere (0 : Euc N) R) :
    0 < t ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * t + R ^ 2 := by
  rw [← norm_smul_sub_sq_eq hv t y]
  have habs : |t| < R / 2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htv_norm : ‖t • v‖ < R := by
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    linarith
  have hy_norm : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
  have hne : t • v - (y : Euc N) ≠ 0 := by
    intro hsub
    have heq : t • v = (y : Euc N) := sub_eq_zero.mp hsub
    linarith [heq ▸ hy_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma continuousOn_sum_aux {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℂ} {S : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) S) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) S := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hf' : ∀ b ∈ s, ContinuousOn (f b) S := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

private lemma continuousOn_iteratedDeriv_radialConjGreen_quad (N r : ℕ) {k R : ℝ}
    (hk : 0 < k) (hR : 0 < R) {v : Euc N} (hv : ‖v‖ = 1) :
    ContinuousOn
      (fun p : ℝ × sphere (0 : Euc N) R ↦
        iteratedDeriv r (fun τ ↦
          radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * τ + R ^ 2)) p.1)
      (Ioo (-R / 2) (R / 2) ×ˢ Set.univ) := by
  have heq :
      EqOn
        (fun p : ℝ × sphere (0 : Euc N) R ↦
          iteratedDeriv r (fun τ ↦
            radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * τ + R ^ 2)) p.1)
        (fun p : ℝ × sphere (0 : Euc N) R ↦
          (((2 * p.1 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ) ^ r : ℝ) : ℂ) *
            iteratedDeriv r (radialConjGreen N k)
              (p.1 ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * p.1 + R ^ 2) +
          ∑ q ∈ Finset.range r, ∑ j ∈ Finset.range (q + 1),
            ((((polyT r q j).eval p.1 * ⟪v, (p.2 : Euc N)⟫_ℝ ^ j) : ℝ) : ℂ) *
              iteratedDeriv q (radialConjGreen N k)
                (p.1 ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * p.1 + R ^ 2))
        (Ioo (-R / 2) (R / 2) ×ˢ Set.univ) := fun p hp ↦
    iteratedDeriv_comp_quad r
      (fun q _ hq ↦ hasDerivAt_iteratedDeriv_radialConjGreen N q hk hq)
      isOpen_Ioo ⟪v, (p.2 : Euc N)⟫_ℝ R
      (fun t ht ↦ quad_pos_on_Ioo hR hv ht p.2) p.1 hp.1
  refine ContinuousOn.congr ?_ heq
  have hquad_cont : Continuous (fun p : ℝ × sphere (0 : Euc N) R ↦
      p.1 ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * p.1 + R ^ 2) := by fun_prop
  have hrad_cont : ∀ q : ℕ, ContinuousOn
      (fun p : ℝ × sphere (0 : Euc N) R ↦
        iteratedDeriv q (radialConjGreen N k)
          (p.1 ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * p.1 + R ^ 2))
      (Ioo (-R / 2) (R / 2) ×ˢ Set.univ) := by
    intro q
    have hcont_Ioi : ContinuousOn (iteratedDeriv q (radialConjGreen N k)) (Ioi (0 : ℝ)) :=
      fun s hs ↦
        (hasDerivAt_iteratedDeriv_radialConjGreen N q hk hs).continuousAt.continuousWithinAt
    exact hcont_Ioi.comp hquad_cont.continuousOn fun p hp ↦ quad_pos_on_Ioo hR hv hp.1 p.2
  have hlead_cont : ContinuousOn
      (fun p : ℝ × sphere (0 : Euc N) R ↦
        (((2 * p.1 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ) ^ r : ℝ) : ℂ) *
          iteratedDeriv r (radialConjGreen N k)
            (p.1 ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * p.1 + R ^ 2))
      (Ioo (-R / 2) (R / 2) ×ˢ Set.univ) :=
    (by fun_prop : Continuous fun p : ℝ × sphere (0 : Euc N) R ↦
      (((2 * p.1 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ) ^ r : ℝ) : ℂ)).continuousOn.mul (hrad_cont r)
  have hsum_cont : ContinuousOn
      (fun p : ℝ × sphere (0 : Euc N) R ↦
        ∑ q ∈ Finset.range r, ∑ j ∈ Finset.range (q + 1),
          ((((polyT r q j).eval p.1 * ⟪v, (p.2 : Euc N)⟫_ℝ ^ j) : ℝ) : ℂ) *
            iteratedDeriv q (radialConjGreen N k)
              (p.1 ^ 2 - 2 * ⟪v, (p.2 : Euc N)⟫_ℝ * p.1 + R ^ 2))
      (Ioo (-R / 2) (R / 2) ×ˢ Set.univ) := by
    refine continuousOn_sum_aux _ fun q _ ↦ continuousOn_sum_aux _ fun j _ ↦ ?_
    have hpoly : Continuous (fun p : ℝ × sphere (0 : Euc N) R ↦
        ((((polyT r q j).eval p.1 * ⟪v, (p.2 : Euc N)⟫_ℝ ^ j) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((polyT r q j).continuous.comp continuous_fst).mul (by fun_prop))
    exact hpoly.continuousOn.mul (hrad_cont q)
  exact hlead_cont.add hsum_cont

private lemma integrable_mul_iteratedDeriv_quad (N q : ℕ) {k R : ℝ}
    (hk : 0 < k) (hR : 0 < R) {v : Euc N} (hv : ‖v‖ = 1)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R))
    {t : ℝ} (ht : t ∈ Ioo (-R / 2) (R / 2)) :
    Integrable (fun y : sphere (0 : Euc N) R ↦
      u y * iteratedDeriv q (fun τ ↦
        radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * τ + R ^ 2)) t)
      (sphereSurfaceMeasure N R) := by
  have hcont : Continuous (fun y : sphere (0 : Euc N) R ↦
      iteratedDeriv q (fun τ ↦
        radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * τ + R ^ 2)) t) :=
    (continuousOn_iteratedDeriv_radialConjGreen_quad N q hk hR hv).comp_continuous
      (f := fun y : sphere (0 : Euc N) R ↦ (t, y))
      (continuous_const.prodMk continuous_id) (fun y ↦ ⟨ht, Set.mem_univ y⟩)
  have hCompact : CompactSpace (sphere (0 : Euc N) R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc N) R)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hcomm :
      (fun y : sphere (0 : Euc N) R ↦
        u y * iteratedDeriv q (fun τ ↦
          radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * τ + R ^ 2)) t) =
      fun y : sphere (0 : Euc N) R ↦
        iteratedDeriv q (fun τ ↦
          radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * τ + R ^ 2)) t * u y :=
    funext fun y ↦ mul_comm _ _
  rw [hcomm]
  exact hu.bdd_mul (c := C) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hC y (Set.mem_univ y))

private lemma hasDerivAt_iteratedDeriv_radialConjGreen_quad (N m : ℕ) {k R : ℝ}
    (hk : 0 < k) (hR : 0 < R) {v : Euc N} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (-R / 2) (R / 2)) (y : sphere (0 : Euc N) R) :
    HasDerivAt
      (fun τ ↦ iteratedDeriv m (fun s ↦
        radialConjGreen N k (s ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * s + R ^ 2)) τ)
      (iteratedDeriv (m + 1) (fun s ↦
        radialConjGreen N k (s ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * s + R ^ 2)) t) t := by
  set a : ℝ := ⟪v, (y : Euc N)⟫_ℝ
  let rhs : ℝ → ℂ := fun τ ↦
    (((2 * τ - 2 * a) ^ m : ℝ) : ℂ) *
      iteratedDeriv m (radialConjGreen N k) (τ ^ 2 - 2 * a * τ + R ^ 2) +
    ∑ q ∈ Finset.range m, ∑ j ∈ Finset.range (q + 1),
      ((((polyT m q j).eval τ * a ^ j) : ℝ) : ℂ) *
        iteratedDeriv q (radialConjGreen N k) (τ ^ 2 - 2 * a * τ + R ^ 2)
  have heq : EqOn (fun τ ↦ iteratedDeriv m (fun s ↦
      radialConjGreen N k (s ^ 2 - 2 * a * s + R ^ 2)) τ) rhs (Ioo (-R / 2) (R / 2)) :=
    iteratedDeriv_comp_quad m (fun q _ hq ↦ hasDerivAt_iteratedDeriv_radialConjGreen N q hk hq)
      isOpen_Ioo a R (fun τ hτ ↦ quad_pos_on_Ioo hR hv hτ y)
  have hq_diff : DifferentiableAt ℝ (fun τ : ℝ ↦ τ ^ 2 - 2 * a * τ + R ^ 2) t := by fun_prop
  have hrad_diff : ∀ q : ℕ, DifferentiableAt ℝ
      (fun τ : ℝ ↦ iteratedDeriv q (radialConjGreen N k) (τ ^ 2 - 2 * a * τ + R ^ 2)) t := by
    intro q
    change DifferentiableAt ℝ
      (iteratedDeriv q (radialConjGreen N k) ∘ fun τ : ℝ ↦ τ ^ 2 - 2 * a * τ + R ^ 2) t
    exact (hasDerivAt_iteratedDeriv_radialConjGreen N q hk
      (quad_pos_on_Ioo hR hv ht y)).differentiableAt.comp t hq_diff
  have hrhs_diff : DifferentiableAt ℝ rhs t := by
    refine ((by fun_prop : DifferentiableAt ℝ (fun τ : ℝ ↦ (((2 * τ - 2 * a) ^ m : ℝ) : ℂ))
      t).mul (hrad_diff m)).add ?_
    refine DifferentiableAt.fun_sum fun q _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (Complex.ofRealCLM.differentiableAt.comp t
      ((Polynomial.differentiableAt (polyT m q j)).mul_const _)).mul (hrad_diff q)
  have hdiff : DifferentiableAt ℝ
      (fun τ ↦ iteratedDeriv m (fun s ↦
        radialConjGreen N k (s ^ 2 - 2 * a * s + R ^ 2)) τ) t :=
    hrhs_diff.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

/-- Inductive differentiation under the integral sign along rays `τ ↦ τ • v` (`‖v‖ = 1`) on
`(-R/2, R/2)` for `N ∈ {2, 3}` and `k > 0`, `R > 0`. -/
theorem iteratedDeriv_dsmOperator_radial {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R : ℝ} (hk : 0 < k) (hR : 0 < R) {v : Euc N} (hv : ‖v‖ = 1)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R))
    (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (-R / 2) (R / 2)) :
    iteratedDeriv m (fun τ ↦ dsmOperator N k R u (τ • v)) t =
      ∫ y : sphere (0 : Euc N) R,
        u y * iteratedDeriv m (fun τ ↦
          radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * τ + R ^ 2)) t
        ∂sphereSurfaceMeasure N R := by
  let μ := sphereSurfaceMeasure N R
  let ψ : ℕ → ℝ → sphere (0 : Euc N) R → ℂ := fun q τ y ↦
    iteratedDeriv q (fun s ↦
      radialConjGreen N k (s ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * s + R ^ 2)) τ
  induction m generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero]
    rw [dsmOperator_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have htR : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [radialConjGreen_eq_star_freeSpaceGreen hN hk hv htR y]
  | succ m ih =>
    have heq_m : EqOn (iteratedDeriv m (fun τ ↦ dsmOperator N k R u (τ • v)))
        (fun τ ↦ ∫ y : sphere (0 : Euc N) R, u y * ψ m τ y ∂μ) (Ioo (-R / 2) (R / 2)) :=
      fun τ hτ ↦ ih hτ
    rw [iteratedDeriv_succ, heq_m.deriv isOpen_Ioo ht]
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds ht)
    have hcomp_set : IsCompact (Metric.closedBall t ρ ×ˢ (Set.univ : Set (sphere (0 : Euc N) R))) :=
      (isCompact_closedBall t ρ).prod isCompact_univ
    have hnorm_cont : ContinuousOn (fun p : ℝ × sphere (0 : Euc N) R ↦ ‖ψ (m + 1) p.1 p.2‖)
        (Metric.closedBall t ρ ×ˢ Set.univ) :=
      continuous_norm.comp_continuousOn
        ((continuousOn_iteratedDeriv_radialConjGreen_quad N (m + 1) hk hR hv).mono
          (Set.prod_mono hρ_sub Subset.rfl))
    obtain ⟨M₀, hM₀⟩ := (hcomp_set.image_of_continuousOn hnorm_cont).bddAbove
    obtain ⟨M_K, hM_K_le⟩ : ∃ M_K : ℝ, ∀ τ ∈ Metric.closedBall t ρ, ∀ y : sphere (0 : Euc N) R,
        ‖ψ (m + 1) τ y‖ ≤ M_K :=
      ⟨M₀, fun τ hτ y ↦ hM₀ ⟨(τ, y), ⟨hτ, Set.mem_univ y⟩, rfl⟩⟩
    have hint_m : ∀ τ ∈ Metric.closedBall t ρ,
        Integrable (fun y : sphere (0 : Euc N) R ↦ u y * ψ m τ y) μ :=
      fun τ hτ ↦ integrable_mul_iteratedDeriv_quad N m hk hR hv hu (hρ_sub hτ)
    have hint_deriv0 : Integrable (fun y : sphere (0 : Euc N) R ↦ u y * ψ (m + 1) t y) μ :=
      integrable_mul_iteratedDeriv_quad N (m + 1) hk hR hv hu ht
    have hbound : ∀ τ ∈ Metric.closedBall t ρ, ∀ y : sphere (0 : Euc N) R,
        ‖u y * ψ (m + 1) τ y‖ ≤ ‖u y‖ * M_K := fun τ hτ y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM_K_le τ hτ y) (norm_nonneg _)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ y ↦ u y * ψ m τ y) (F' := fun τ y ↦ u y * ψ (m + 1) τ y)
      (bound := fun y ↦ ‖u y‖ * M_K) (s := Metric.closedBall t ρ)
      (Metric.closedBall_mem_nhds t hρ_pos)
      (Filter.eventually_of_mem (Metric.closedBall_mem_nhds t hρ_pos)
        fun τ hτ ↦ (hint_m τ hτ).aestronglyMeasurable)
      (hint_m t (Metric.mem_closedBall_self hρ_pos.le))
      hint_deriv0.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y τ hτ ↦ hbound τ hτ y)
      (hu.norm.mul_const M_K)
      (Filter.Eventually.of_forall fun y τ hτ ↦
        (hasDerivAt_iteratedDeriv_radialConjGreen_quad N m hk hR hv (hρ_sub hτ) y).const_mul
          (u y))).2
    exact hd.deriv

/-! ### Theorem 1: Smoothness and injectivity of `𝒯` -/

private lemma iteratedDeriv_eq_zero_of_eqOn {f : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : EqOn f 0 U) : ∀ m : ℕ, EqOn (iteratedDeriv m f) 0 U := by
  intro m
  induction m with
  | zero => exact hf
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ, ih.deriv hU ht]
    simp

private lemma integrable_mul_inner_pow {N : ℕ} {R : ℝ}
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R))
    (v : Euc N) (j : ℕ) :
    Integrable (fun y : sphere (0 : Euc N) R ↦ u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ j)
      (sphereSurfaceMeasure N R) := by
  have hcont : Continuous (fun y : sphere (0 : Euc N) R ↦ ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ j) :=
    by fun_prop
  have hCompact : CompactSpace (sphere (0 : Euc N) R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc N) R)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hcomm :
      (fun y : sphere (0 : Euc N) R ↦ u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ j) =
        fun y : sphere (0 : Euc N) R ↦ ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ j * u y :=
    funext fun y ↦ mul_comm _ _
  rw [hcomm]
  exact hu.bdd_mul (c := C) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hC y (Set.mem_univ y))

private lemma integrable_sum_aux {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℂ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ b ∈ s, Integrable (f b) μ := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

private lemma integral_sum_aux {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℂ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    (∫ x, ∑ a ∈ s, f a x ∂μ) = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ b ∈ s, Integrable (f b) μ := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_aux s hf'),
      ih hf', Finset.sum_insert ha]

/-- If `N ∈ {2, 3}`, `k > 0`, `R > 0`, `Ω ⊆ B(0, R)` is nonempty and open, `u : ∂B(0, R) → ℂ` is
integrable, and `𝒯(u)` vanishes on `Ω`, then `u =ᵐ[sphereSurfaceMeasure N R] 0`. -/
theorem theorem1_dsmOperator_eq_zero_of_eqOn {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {Ω : Set (Euc N)} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R))
    (hzero : Set.EqOn (dsmOperator N k R u) 0 Ω) :
    u =ᵐ[sphereSurfaceMeasure N R] 0 := by
  let μ := sphereSurfaceMeasure N R
  have hball : ∀ x ∈ Metric.ball (0 : Euc N) R, dsmOperator N k R u x = 0 :=
    dsmOperator_eq_zero_on_ball_of_eq_zero_on_open hk hΩopen hΩne hΩsub hu fun x hx ↦ hzero hx
  have h0_mem : (0 : ℝ) ∈ Ioo (-R / 2) (R / 2) := ⟨by linarith, by linarith⟩
  have hmom : ∀ v : Euc N, ‖v‖ = 1 → ∀ m : ℕ,
      ∫ y : sphere (0 : Euc N) R, u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m ∂μ = 0 := by
    intro v hv m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hray_zero : EqOn (fun τ : ℝ ↦ dsmOperator N k R u (τ • v)) 0 (Ioo (-R / 2) (R / 2)) := by
        intro τ hτ
        have habs : |τ| < R / 2 := abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hmem : τ • v ∈ Metric.ball (0 : Euc N) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hv, mul_one]
          linarith
        exact hball (τ • v) hmem
      have hint_zero :
          ∫ y : sphere (0 : Euc N) R,
            u y * iteratedDeriv m (fun τ ↦
              radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * τ + R ^ 2)) 0 ∂μ = 0 := by
        rw [← iteratedDeriv_dsmOperator_radial hN hk hR hv hu m h0_mem]
        exact iteratedDeriv_eq_zero_of_eqOn isOpen_Ioo hray_zero m h0_mem
      have hexpand : ∀ y : sphere (0 : Euc N) R,
          u y * iteratedDeriv m (fun τ ↦
            radialConjGreen N k (τ ^ 2 - 2 * ⟪v, (y : Euc N)⟫_ℝ * τ + R ^ 2)) 0 =
          (((-2 : ℝ) ^ m : ℝ) : ℂ) * iteratedDeriv m (radialConjGreen N k) (R ^ 2) *
              (u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m) +
            ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
              (((polyT m r j).eval 0 : ℝ) : ℂ) * iteratedDeriv r (radialConjGreen N k) (R ^ 2) *
                (u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ j) := by
        intro y
        have hq := iteratedDeriv_comp_quad_zero m
          (fun r _ hr ↦ hasDerivAt_iteratedDeriv_radialConjGreen N r hk hr)
          isOpen_Ioo h0_mem ⟪v, (y : Euc N)⟫_ℝ R
          (fun τ hτ ↦ quad_pos_on_Ioo hR hv hτ y)
        rw [hq, mul_add, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        congr 1
        · push_cast; ring
        · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
      simp_rw [hexpand] at hint_zero
      have hint_lead :
          Integrable (fun y : sphere (0 : Euc N) R ↦
            (((-2 : ℝ) ^ m : ℝ) : ℂ) * iteratedDeriv m (radialConjGreen N k) (R ^ 2) *
              (u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ m)) μ :=
        (integrable_mul_inner_pow hu v m).const_mul _
      have hint_tail :
          Integrable (fun y : sphere (0 : Euc N) R ↦
            ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
              (((polyT m r j).eval 0 : ℝ) : ℂ) * iteratedDeriv r (radialConjGreen N k) (R ^ 2) *
                (u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ j)) μ :=
        integrable_sum_aux _ fun r _ ↦ integrable_sum_aux _ fun j _ ↦
          (integrable_mul_inner_pow hu v j).const_mul _
      rw [integral_add hint_lead hint_tail, integral_const_mul] at hint_zero
      have htail_zero :
          ∫ y : sphere (0 : Euc N) R,
            ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
              (((polyT m r j).eval 0 : ℝ) : ℂ) * iteratedDeriv r (radialConjGreen N k) (R ^ 2) *
                (u y * ((⟪v, (y : Euc N)⟫_ℝ : ℝ) : ℂ) ^ j) ∂μ = 0 := by
        rw [integral_sum_aux _ fun r _ ↦ integrable_sum_aux _ fun j _ ↦
          (integrable_mul_inner_pow hu v j).const_mul _]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [integral_sum_aux _ fun j _ ↦ (integrable_mul_inner_pow hu v j).const_mul _]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [integral_const_mul, ih j (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          (Finset.mem_range.mp hr)), mul_zero]
      rw [htail_zero, add_zero] at hint_zero
      have hm2_ne : (((-2 : ℝ) ^ m : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero m (by norm_num))
      have hrad_ne : iteratedDeriv m (radialConjGreen N k) (R ^ 2) ≠ 0 :=
        iteratedDeriv_radialConjGreen_ne_zero N m hk (sq_pos_of_pos hR)
      exact (mul_eq_zero.mp hint_zero).resolve_left (mul_ne_zero hm2_ne hrad_ne)
  exact ae_eq_zero_of_forall_sphere_moment_eq_zero (by omega) R hu hmom

/-- **Theorem 1** — Regularity and injectivity of the direct sampling
operator `𝒯 : L²(S) → C^∞(Ω)` for `S = ∂B(0, R) ⊂ ℝ^N` (`N ∈ {2, 3}`), `k > 0`, `R > 0`, and
any nonempty open subdomain `Ω ⊆ B(0, R)`. -/
theorem theorem1_dsmOperator_injective {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {Ω : Set (Euc N)} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R) :
    (∀ u : Lp ℂ 2 (sphereSurfaceMeasure N R),
      ContDiffOn ℝ ∞ (dsmOperator N k R (u : sphere (0 : Euc N) R → ℂ)) Ω) ∧
    Function.Injective (dsmOperatorLp N k R Ω) := by
  refine ⟨fun u ↦ dsmOperatorLp_smoothOn hk hΩsub u, ?_⟩
  intro u₁ u₂ heq
  have hdiff_zero : Set.EqOn
      (dsmOperator N k R ((u₁ - u₂ : Lp ℂ 2 (sphereSurfaceMeasure N R)) :
        sphere (0 : Euc N) R → ℂ)) 0 Ω := by
    intro x hx
    have heq_x : dsmOperatorLp N k R Ω u₁ ⟨x, hx⟩ = dsmOperatorLp N k R Ω u₂ ⟨x, hx⟩ :=
      congrFun heq ⟨x, hx⟩
    rw [dsmOperatorLp_eq, dsmOperatorLp_eq] at heq_x
    have hcongr := congrFun (dsmOperator_congr_ae k R (Lp.coeFn_sub u₁ u₂)) x
    have hsub : dsmOperator N k R ((u₁ : sphere (0 : Euc N) R → ℂ) -
        (u₂ : sphere (0 : Euc N) R → ℂ)) x =
        dsmOperator N k R (u₁ : sphere (0 : Euc N) R → ℂ) x -
          dsmOperator N k R (u₂ : sphere (0 : Euc N) R → ℂ) x := by
      have hneg : (u₁ : sphere (0 : Euc N) R → ℂ) - (u₂ : sphere (0 : Euc N) R → ℂ) =
          (u₁ : sphere (0 : Euc N) R → ℂ) + (-1 : ℂ) • (u₂ : sphere (0 : Euc N) R → ℂ) := by
        ext y; simp [sub_eq_add_neg]
      rw [hneg, dsmOperator_add hk (integrable_of_lp u₁) ((integrable_of_lp u₂).smul _)
        (hΩsub hx), dsmOperator_smul]
      ring
    simp only [Pi.zero_apply]
    rw [hcongr, hsub, heq_x, sub_self]
  have hae : ((u₁ - u₂ : Lp ℂ 2 (sphereSurfaceMeasure N R)) :
      sphere (0 : Euc N) R → ℂ) =ᵐ[sphereSurfaceMeasure N R] 0 :=
    theorem1_dsmOperator_eq_zero_of_eqOn hN hk hR hΩopen hΩne hΩsub
      (integrable_of_lp (u₁ - u₂)) hdiff_zero
  exact sub_eq_zero.mp (Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 (sphereSurfaceMeasure N R)).symm))

private lemma star_dsmOperatorOutgoing_three (k R : ℝ) (u : sphere (0 : Euc 3) R → ℂ)
    (x : Euc 3) :
    star (dsmOperatorOutgoing 3 k R u x) =
      dsmOperator 3 k R (fun y : sphere (0 : Euc 3) R ↦ star (u y)) x := by
  rw [dsmOperatorOutgoing_def, dsmOperator_def]
  change (starRingEnd ℂ) (∫ y, u y * star (freeSpaceGreenOutgoing 3 k x (y : Euc 3))
    ∂sphereSurfaceMeasure 3 R) = _
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [freeSpaceGreenOutgoing_three_eq_star, star_star]
  change (starRingEnd ℂ) (u y * freeSpaceGreen 3 k x (y : Euc 3)) = _
  rw [map_mul]
  rfl

/-- Outgoing `ℝ³` smoothness: `dsmOperatorOutgoing N k R u` is `C^∞` on `B(0, R)` for `k > 0`,
`N ∈ {2, 3}`, and integrable `u`. -/
theorem dsmOperatorOutgoing_smoothOn_ball {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R : ℝ} (hk : 0 < k)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R)) :
    ContDiffOn ℝ ∞ (dsmOperatorOutgoing N k R u) (Metric.ball (0 : Euc N) R) := by
  rcases hN with rfl | rfl
  · have heq : dsmOperatorOutgoing 2 k R u = dsmOperator 2 k R u := by
      ext x; simp only [dsmOperatorOutgoing_def, dsmOperator_def, freeSpaceGreenOutgoing_two]
    rw [heq]
    exact dsmOperator_smoothOn_ball hk hu
  · have hu_star : Integrable (fun y : sphere (0 : Euc 3) R ↦ star (u y))
        (sphereSurfaceMeasure 3 R) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hu
    have hconj : (fun z : ℂ ↦ star z) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := rfl
    have hs' : ContDiffOn ℝ ∞ (fun x : Euc 3 ↦
        star (dsmOperator 3 k R (fun y : sphere (0 : Euc 3) R ↦ star (u y)) x))
        (Metric.ball (0 : Euc 3) R) := by
      change ContDiffOn ℝ ∞ ((fun z : ℂ ↦ star z) ∘ _) _
      rw [hconj]
      exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
        (dsmOperator_smoothOn_ball hk hu_star)
    refine hs'.congr fun x _ ↦ ?_
    rw [← star_dsmOperatorOutgoing_three, star_star]

/-- **Theorem 1, outgoing `ℝ³` variant**: injectivity of the
outgoing direct sampling operator `u ↦ (x ∈ Ω ↦ dsmOperatorOutgoing N k R u x)` on `L²(∂B(0, R))`
for `N ∈ {2, 3}`, `k > 0`, `R > 0`, and nonempty open `Ω ⊆ B(0, R)`. -/
theorem theorem1_dsmOperator_injective_outgoing {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {Ω : Set (Euc N)} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R) :
    Function.Injective (fun (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Ω) ↦
      dsmOperatorOutgoing N k R (u : sphere (0 : Euc N) R → ℂ) (x : Euc N)) := by
  rcases hN with rfl | rfl
  · intro u₁ u₂ heq
    apply (theorem1_dsmOperator_injective (Or.inl rfl) hk hR hΩopen hΩne hΩsub).2
    ext x
    have hx := congrFun heq x
    dsimp only at hx
    rw [dsmOperatorLp_eq, dsmOperatorLp_eq]
    simpa only [dsmOperatorOutgoing_def, dsmOperator_def, freeSpaceGreenOutgoing_two] using hx
  · intro u₁ u₂ heq
    have hcongr_out : ∀ {v₁ v₂ : sphere (0 : Euc 3) R → ℂ},
        v₁ =ᵐ[sphereSurfaceMeasure 3 R] v₂ →
        dsmOperatorOutgoing 3 k R v₁ = dsmOperatorOutgoing 3 k R v₂ := fun hv ↦ by
      ext x; simp only [dsmOperatorOutgoing_def]
      exact integral_congr_ae (hv.mono fun y hy ↦ by dsimp only; rw [hy])
    have hint_out : ∀ {v : sphere (0 : Euc 3) R → ℂ},
        Integrable v (sphereSurfaceMeasure 3 R) → ∀ {x : Euc 3}, x ∈ Metric.ball (0 : Euc 3) R →
        Integrable (fun y : sphere (0 : Euc 3) R ↦
          v y * star (freeSpaceGreenOutgoing 3 k x (y : Euc 3)))
          (sphereSurfaceMeasure 3 R) := by
      intro v hv x hx
      have hx_norm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hcont : Continuous (fun y : sphere (0 : Euc 3) R ↦
          star (freeSpaceGreenOutgoing 3 k x (y : Euc 3))) :=
        continuous_star.comp (continuous_freeSpaceGreenOutgoing_sphere hk hx_norm)
      have hCompact : CompactSpace (sphere (0 : Euc 3) R) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) R)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
      have hcomm : (fun y : sphere (0 : Euc 3) R ↦
          v y * star (freeSpaceGreenOutgoing 3 k x (y : Euc 3))) =
          fun y : sphere (0 : Euc 3) R ↦
            star (freeSpaceGreenOutgoing 3 k x (y : Euc 3)) * v y :=
        funext fun y ↦ mul_comm _ _
      rw [hcomm]
      exact hv.bdd_mul (c := C) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ hC y (Set.mem_univ y))
    have hdiff_star_zero : Set.EqOn
        (dsmOperator 3 k R (fun y : sphere (0 : Euc 3) R ↦
          star ((u₁ - u₂ : Lp ℂ 2 (sphereSurfaceMeasure 3 R)) y))) 0 Ω := by
      intro x hx
      have hx_eq := congrFun heq ⟨x, hx⟩
      dsimp only at hx_eq
      have hcongr := congrFun (hcongr_out (Lp.coeFn_sub u₁ u₂)) x
      have hsub_out : dsmOperatorOutgoing 3 k R
          ((u₁ : sphere (0 : Euc 3) R → ℂ) - (u₂ : sphere (0 : Euc 3) R → ℂ)) x =
          dsmOperatorOutgoing 3 k R (u₁ : sphere (0 : Euc 3) R → ℂ) x -
            dsmOperatorOutgoing 3 k R (u₂ : sphere (0 : Euc 3) R → ℂ) x := by
        simp only [dsmOperatorOutgoing_def, Pi.sub_apply, sub_mul]
        exact integral_sub (hint_out (integrable_of_lp u₁) (hΩsub hx))
          (hint_out (integrable_of_lp u₂) (hΩsub hx))
      have hout0 : dsmOperatorOutgoing 3 k R
          ((u₁ - u₂ : Lp ℂ 2 (sphereSurfaceMeasure 3 R)) : sphere (0 : Euc 3) R → ℂ) x = 0 := by
        rw [hcongr, hsub_out, hx_eq, sub_self]
      simp only [Pi.zero_apply]
      rw [← star_dsmOperatorOutgoing_three, hout0, star_zero]
    have hae_star : (fun y : sphere (0 : Euc 3) R ↦
        star ((u₁ - u₂ : Lp ℂ 2 (sphereSurfaceMeasure 3 R)) y)) =ᵐ[sphereSurfaceMeasure 3 R] 0 :=
      theorem1_dsmOperator_eq_zero_of_eqOn (Or.inr rfl) hk hR hΩopen hΩne hΩsub
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (integrable_of_lp (u₁ - u₂)))
        hdiff_star_zero
    have hae : ((u₁ - u₂ : Lp ℂ 2 (sphereSurfaceMeasure 3 R)) :
        sphere (0 : Euc 3) R → ℂ) =ᵐ[sphereSurfaceMeasure 3 R] 0 := by
      filter_upwards [hae_star] with y hy
      simpa using congrArg star hy
    exact sub_eq_zero.mp
      (Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 (sphereSurfaceMeasure 3 R)).symm))

/-! ### Remark 1 and Theorem 1 non-vacuity -/

/-- **Remark 1 (first claim)**: the phased near-field index function `u ↦ 𝒯(u)|_Ω` is injective
on `L²(∂B(0, R))` for `N ∈ {2, 3}`, `k > 0`, `R > 0`, and nonempty open `Ω ⊆ B(0, R)`. -/
theorem remark1_phased_injective {N : ℕ} (hN : N = 2 ∨ N = 3)
    {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {Ω : Set (Euc N)} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R) :
    Function.Injective (fun (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Ω) ↦
      phasedNearFieldIndex N k R (u : sphere (0 : Euc N) R → ℂ) (x : Euc N)) := by
  intro u₁ u₂ heq
  apply (theorem1_dsmOperator_injective hN hk hR hΩopen hΩne hΩsub).2
  ext x
  rw [dsmOperatorLp_eq, dsmOperatorLp_eq]
  simpa only [phasedNearFieldIndex_def] using congrFun heq x

/-- **Remark 1 (phase invariance)**: multiplying `u` by a unit-modulus scalar `c` (`‖c‖ = 1`)
leaves the modulus near-field index function `nearFieldIndex` unchanged. -/
theorem remark1_nearFieldIndex_phase_invariant (N : ℕ) (k R : ℝ) {c : ℂ} (hc : ‖c‖ = 1)
    (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    nearFieldIndex N k R (fun y ↦ c * u y) x = nearFieldIndex N k R u x := by
  have hsmul : (fun y : sphere (0 : Euc N) R ↦ c * u y) = c • u := by ext y; simp
  rw [nearFieldIndex_def, nearFieldIndex_def, hsmul, dsmOperator_smul, norm_mul, hc, one_mul]

/-- **Remark 1 (non-injectivity of modulus index)**: passing from `u ∈ L²(∂B(0, R))` to the
modulus near-field index function `Φ(x) = |𝒯(u)(x)|` on `Ω` is not injective for `N ∈ {2, 3}` and
`R > 0`, witnessed by `Lp.const 2 _ 1` versus `Lp.const 2 _ (-1)`. -/
theorem remark1_nearFieldIndex_not_injective {N : ℕ} (hN : N = 2 ∨ N = 3)
    (k : ℝ) {R : ℝ} (hR : 0 < R) (Ω : Set (Euc N)) :
    ¬ Function.Injective (fun (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Ω) ↦
      nearFieldIndex N k R (u : sphere (0 : Euc N) R → ℂ) (x : Euc N)) := by
  have : Nontrivial (Euc N) := by rcases hN with rfl | rfl <;> infer_instance
  let μ := sphereSurfaceMeasure N R
  let u₁ : Lp ℂ 2 μ := Lp.const 2 μ (1 : ℂ)
  let u₂ : Lp ℂ 2 μ := Lp.const 2 μ (-1 : ℂ)
  have harea_pos : 0 < μ.real Set.univ := sphereSurfaceMeasure_real_univ_pos hR
  have hne : u₁ ≠ u₂ := by
    intro heq
    have hnorm0 : ‖u₁ - u₂‖ = 0 := by rw [sub_eq_zero.mpr heq, norm_zero]
    have hsub_const : u₁ - u₂ = Lp.const 2 μ (2 : ℂ) := by
      dsimp only [u₁, u₂]
      rw [← map_sub (Lp.const 2 μ)]
      norm_num
    have hnorm_val :=
      Lp.norm_const' (p := (2 : ENNReal)) (μ := μ) (c := (2 : ℂ)) (by norm_num) ENNReal.ofNat_ne_top
    rw [hsub_const, hnorm_val] at hnorm0
    have hpos : 0 < ‖(2 : ℂ)‖ * μ.real Set.univ ^ (1 / ENNReal.toReal 2) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos harea_pos _)
    linarith
  have heq_idx :
      (fun x : Ω ↦ nearFieldIndex N k R (u₁ : sphere (0 : Euc N) R → ℂ) (x : Euc N)) =
        fun x : Ω ↦ nearFieldIndex N k R (u₂ : sphere (0 : Euc N) R → ℂ) (x : Euc N) := by
    ext x
    have hae : (u₂ : sphere (0 : Euc N) R → ℂ) =ᵐ[μ]
        fun y ↦ (-1 : ℂ) * (u₁ : sphere (0 : Euc N) R → ℂ) y := by
      filter_upwards [Lp.coeFn_const 2 μ (-1 : ℂ), Lp.coeFn_const 2 μ (1 : ℂ)] with y hy2 hy1
      simp only [Function.const_apply] at hy1 hy2
      rw [hy1, hy2, mul_one]
    have hcongr := congrFun (dsmOperator_congr_ae k R hae) (x : Euc N)
    rw [nearFieldIndex_def, nearFieldIndex_def, hcongr, ← nearFieldIndex_def,
      ← nearFieldIndex_def]
    exact (remark1_nearFieldIndex_phase_invariant N k R (by norm_num)
      (u₁ : sphere (0 : Euc N) R → ℂ) (x : Euc N)).symm
  intro hinj
  exact hne (hinj heq_idx)

/-- Non-vacuity witness for Theorem 1 (`N = 2`, `k = 1`, `R = 2`, `Ω = B(0, 1)`, and constant
unit density `u = Lp.const 2 _ 1 ≠ 0` producing a non-vanishing `C^∞(Ω)` output). -/
theorem theorem1_nonvacuity_witness :
    ((2 : ℕ) = 2 ∨ (2 : ℕ) = 3) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
    IsOpen (Metric.ball (0 : Euc 2) 1) ∧ (Metric.ball (0 : Euc 2) 1).Nonempty ∧
    Metric.ball (0 : Euc 2) 1 ⊆ Metric.ball (0 : Euc 2) 2 ∧
    ∃ u : Lp ℂ 2 (sphereSurfaceMeasure 2 2),
      u ≠ 0 ∧
      ContDiffOn ℝ ∞ (dsmOperator 2 1 2 (u : sphere (0 : Euc 2) 2 → ℂ))
        (Metric.ball (0 : Euc 2) 1) ∧
      dsmOperatorLp 2 1 2 (Metric.ball (0 : Euc 2) 1) u ≠ 0 := by
  have hball_sub : Metric.ball (0 : Euc 2) 1 ⊆ Metric.ball (0 : Euc 2) 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hthm := theorem1_dsmOperator_injective (Or.inl rfl) zero_lt_one zero_lt_two
    isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ hball_sub
  let u : Lp ℂ 2 (sphereSurfaceMeasure 2 2) := Lp.const 2 (sphereSurfaceMeasure 2 2) (1 : ℂ)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hnorm0 : ‖u‖ = 0 := by rw [hu0, norm_zero]
    dsimp only [u] at hnorm0
    have hnorm_val := Lp.norm_const' (p := (2 : ENNReal)) (μ := sphereSurfaceMeasure 2 2)
      (c := (1 : ℂ)) (by norm_num) ENNReal.ofNat_ne_top
    rw [hnorm_val] at hnorm0
    have harea : 0 < (sphereSurfaceMeasure 2 2).real Set.univ :=
      sphereSurfaceMeasure_real_univ_pos zero_lt_two
    have hpos : 0 < ‖(1 : ℂ)‖ * (sphereSurfaceMeasure 2 2).real Set.univ ^
        (1 / ENNReal.toReal 2) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos harea _)
    linarith
  have hdsm_ne : dsmOperatorLp 2 1 2 (Metric.ball (0 : Euc 2) 1) u ≠ 0 := by
    intro hzero
    have hzero0 : dsmOperatorLp 2 1 2 (Metric.ball (0 : Euc 2) 1) 0 = 0 := by
      ext x
      have hae : ((0 : Lp ℂ 2 (sphereSurfaceMeasure 2 2)) :
          sphere (0 : Euc 2) 2 → ℂ) =ᵐ[sphereSurfaceMeasure 2 2] 0 :=
        Lp.coeFn_zero ℂ 2 (sphereSurfaceMeasure 2 2)
      have hcongr := congrFun (dsmOperator_congr_ae 1 2 hae) (x : Euc 2)
      simp only [Pi.zero_apply]
      rw [dsmOperatorLp_eq, hcongr, dsmOperator_def]
      simp
    exact hu_ne (hthm.2 (hzero.trans hzero0.symm))
  exact ⟨Or.inl rfl, zero_lt_one, zero_lt_two, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩,
    hball_sub, u, hu_ne, hthm.1 u, hdsm_ne⟩

end Papers.arxiv_2305_00250
