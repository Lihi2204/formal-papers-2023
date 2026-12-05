module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v2), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RadialNodalSchrodinger.Sobolev
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2311_18308.RadialSymplectic
public import TauCeti.Analysis.PDE.Spectrum.Sequence
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2311_18308.DiscBesselSpectrum
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# 3D Ball Dirichlet Spectrum, Sinc Ground State, and Smooth Radial Solution Classes

Formalization of the 3D ball Dirichlet eigenvalue problem, $O(3)$ equivariance,
simplicity-to-radiality transfer, $\mathrm{sinc}$ ground-state identification
$\lambda_1 = \pi / R_0$, $H^\infty_{\mathrm{loc}}(\mathbb{R}^3)$ regularity, and globally smooth
radial classes $\mathbb{X}^s_E, \mathbb{X}^s_{NS}$ from Section 2 of Yongqian Han
(`arXiv:2311.18308v2`), under standard Lean axioms.

## Main declarations
* `sincEvenSeries`, `sincEvenFormalSeries`, `smoothRadialSin3D`, `laplacian_smoothRadialSin3D`,
  `exists_wkp_smoothRadialSin3D`: entire even sinc series and smooth radial Helmholtz mode.
* `exists_ballDirichletSpectrum`, `isDirichletEigenfunction_ball_comp_linearIsometryEquiv`,
  `isRadial_ball_of_simple_eigenspace`: Dirichlet spectrum on
  `PaperLib.RadialNodalSchrodinger.ballOpens3 R₀` and $O(3)$.
* `ballSincGroundMode`, `picone_ball_poincare_le`, `groundState_ball_eigenspace_simple`,
  `exists_ballDirichletSpectrum_groundState_sinc`: Picone proof for $\lambda_0 = \pi / R_0$.
* `smoothRadialEulerClass`, `smoothRadialNSClass`,
  `isSteadyEulerFlow_of_mem_smoothRadialEulerClass`,
  `isClassicalNavierStokesOn_univ_of_mem_smoothRadialNSClass`: smooth classes $\mathbb{X}^s_E,
  \mathbb{X}^s_{NS}$.

## Source correspondence
* Section 2 of `main.tex` (`arXiv:2311.18308v2`, lines 345–401):
  `L-eq3`, `DBC03`, `DEF-1`, `SC-RS-ES`, `SC-RS-NSS`.

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_18308

open Bornology EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  PaperLib.Analysis.PDE PaperLib.RadialNodalSchrodinger TauCeti TauCeti.PDE TopologicalSpace
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private theorem mem_ballOpens3_iff_bs (R₀ : ℝ) (x : Vec3) : x ∈ ballOpens3 R₀ ↔ ‖x‖ < R₀ := by
  rw [← SetLike.mem_coe, coe_ballOpens3, Metric.mem_ball, dist_zero_right]
private theorem mem_ballOpens3_map_bs {R₀ : ℝ} (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3) {x : Vec3}
    (hx : x ∈ ballOpens3 R₀) : ρ x ∈ ballOpens3 R₀ :=
  (mem_ballOpens3_iff_bs R₀ (ρ x)).2 (by rw [ρ.norm_map]; exact (mem_ballOpens3_iff_bs R₀ x).1 hx)
private theorem laplacian_const_mul_bs (c : ℝ) {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec3) :
    Δ (fun y ↦ c * f y) x = c * Δ f x := by
  have hclm : (fun y ↦ c * f y) = (c • ContinuousLinearMap.id ℝ ℝ) ∘ f := rfl
  rw [hclm, hf.contDiffAt.laplacian_CLM_comp_left, Function.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]

/-! ### 1. Entire Even Sinc Power Series and Smooth 3D Radial Mode -/

/-- Even Taylor series $\sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)!} u^n$ (`sincEvenSeries (r^2) =
Real.sinc r`). -/
def sincEvenSeries (u : ℝ) : ℝ := ∑' n : ℕ, ((-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) * u ^ n
/-- Definitional unfolding of `sincEvenSeries`. -/
theorem sincEvenSeries_def (u : ℝ) :
    sincEvenSeries u = ∑' n : ℕ, ((-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) * u ^ n := by rfl
/-- Value of `sincEvenSeries` at the origin: `sincEvenSeries 0 = 1`. -/
@[simp, grind =] theorem sincEvenSeries_zero : sincEvenSeries 0 = 1 := by
  rw [sincEvenSeries_def]
  have h : (fun n : ℕ ↦ ((-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) * (0 : ℝ) ^ n) =
      fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by ext n; rcases n with _ | n <;> simp
  rw [h, tsum_ite_eq]
/-- Formal multilinear power series of `sincEvenSeries` centered at `0`. -/
def sincEvenFormalSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)
/-- Coefficient formula for `sincEvenFormalSeries`. -/
@[simp, grind =] theorem sincEvenFormalSeries_coeff (n : ℕ) :
    sincEvenFormalSeries.coeff n = (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ) := by
  simp [sincEvenFormalSeries]
private theorem radius_sincEvenFormalSeries_eq_top : sincEvenFormalSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _
    (Filter.Eventually.of_forall fun n ↦ div_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
  have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) + 2) atTop atTop :=
    (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) + 3) atTop atTop :=
    (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (h1.atTop_mul_atTop₀ h2)).congr'
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hfac : (Nat.factorial (2 * (n + 1) + 1) : ℝ) =
      (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) * (Nat.factorial (2 * n + 1) : ℝ) := by
    have hn : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
    have hn2 : 2 * n + 2 = (2 * n + 1) + 1 := by omega
    rw [hn, Nat.factorial_succ, hn2, Nat.factorial_succ]; push_cast; ring
  simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  rw [hfac, abs_of_pos (by positivity), abs_of_pos (by positivity)]; field_simp
/-- `sincEvenSeries` is represented globally on $\mathbb{R}$ by `sincEvenFormalSeries`. -/
theorem hasFPowerSeriesOnBall_sincEvenSeries :
    HasFPowerSeriesOnBall sincEvenSeries sincEvenFormalSeries 0 ⊤ := by
  have hsum : sincEvenFormalSeries.sum = sincEvenSeries := by
    ext u; rw [sincEvenFormalSeries, ← FormalMultilinearSeries.ofScalarsSum,
      FormalMultilinearSeries.ofScalarsSum_eq_tsum, sincEvenSeries_def]
    exact tsum_congr fun _ ↦ smul_eq_mul _ _
  exact hsum ▸ radius_sincEvenFormalSeries_eq_top ▸
    sincEvenFormalSeries.hasFPowerSeriesOnBall (by rw [radius_sincEvenFormalSeries_eq_top]; simp)
/-- `sincEvenSeries` is infinitely differentiable ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_sincEvenSeries : ContDiff ℝ ∞ sincEvenSeries := by
  have han : AnalyticOnNhd ℝ sincEvenSeries Set.univ := fun _ _ ↦
    hasFPowerSeriesOnBall_sincEvenSeries.analyticAt_of_mem (by simp)
  exact han.contDiff
/-- Evaluation of `sincEvenSeries` at $r^2$ recovers `Real.sinc r`. -/
theorem sincEvenSeries_sq (r : ℝ) : sincEvenSeries (r ^ 2) = Real.sinc r := by
  have hs := Complex.reCLM.hasSum (PaperLib.Complex.hasSum_sinc (r : ℂ))
  have hre : Complex.reCLM (PaperLib.Complex.sinc (r : ℂ)) = Real.sinc r := by
    rw [PaperLib.Complex.sinc_ofReal]; rfl
  rw [hre] at hs
  have hterm : (fun n : ℕ ↦
        Complex.reCLM ((-1 : ℂ) ^ n * (r : ℂ) ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ))) =
      fun n : ℕ ↦ ((-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) * (r ^ 2) ^ n := by
    ext n; have hc : (-1 : ℂ) ^ n * (r : ℂ) ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ) =
        ((((-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) * (r ^ 2) ^ n : ℝ) : ℂ) := by
      rw [← pow_mul r 2 n]; push_cast; ring
    rw [hc]; rfl
  rw [hterm] at hs; rw [sincEvenSeries_def, hs.tsum_eq]
/-- Globally smooth 3D radial sine Helmholtz mode $\Psi_{\lambda, 1, 0}(x) =
\lambda\,\mathrm{sinc}(\lambda \|x\|)$. -/
def smoothRadialSin3D (lam : ℝ) (x : Vec3) : ℝ := lam * sincEvenSeries (lam ^ 2 * ‖x‖ ^ 2)
/-- Definitional unfolding of `smoothRadialSin3D`. -/
theorem smoothRadialSin3D_def (lam : ℝ) :
    smoothRadialSin3D lam = fun x ↦ lam * sincEvenSeries (lam ^ 2 * ‖x‖ ^ 2) := by rfl
@[grind =] theorem smoothRadialSin3D_apply (lam : ℝ) (x : Vec3) :
    smoothRadialSin3D lam x = lam * sincEvenSeries (lam ^ 2 * ‖x‖ ^ 2) := by rfl
/-- Value of `smoothRadialSin3D lam` at the origin: $\Psi_{\lambda, 1, 0}(0) = \lambda$. -/
theorem smoothRadialSin3D_zero (lam : ℝ) : smoothRadialSin3D lam 0 = lam := by
  simp [smoothRadialSin3D_apply]
/-- At $\lambda = 0$, `smoothRadialSin3D 0` vanishes identically. -/
theorem smoothRadialSin3D_zero_left (x : Vec3) : smoothRadialSin3D 0 x = 0 := by
  simp [smoothRadialSin3D_apply]
/-- Representation of `smoothRadialSin3D` in terms of `Real.sinc`. -/
theorem smoothRadialSin3D_eq_mul_sinc (lam : ℝ) (x : Vec3) :
    smoothRadialSin3D lam x = lam * Real.sinc (lam * ‖x‖) := by
  rw [smoothRadialSin3D_apply, ← mul_pow, sincEvenSeries_sq]
/-- Off the origin, `smoothRadialSin3D lam x` agrees with `radialSinProfile lam ‖x‖`. -/
theorem smoothRadialSin3D_eq_radialSinProfile_of_ne_zero (lam : ℝ) {x : Vec3} (hx : x ≠ 0) :
    smoothRadialSin3D lam x = radialSinProfile lam ‖x‖ := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [smoothRadialSin3D_eq_mul_sinc, radialSinProfile_apply]
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hlam hnx)]; field_simp [hlam, hnx]
/-- `smoothRadialSin3D lam` is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_smoothRadialSin3D (lam : ℝ) : ContDiff ℝ ∞ (smoothRadialSin3D lam) := by
  rw [smoothRadialSin3D_def]
  exact contDiff_const.mul (contDiff_sincEvenSeries.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
/-- **Global Helmholtz equation on $\mathbb{R}^3$:**
$-\Delta(\mathrm{smoothRadialSin3D}\,\lambda) x = \lambda^2 (\mathrm{smoothRadialSin3D}\,\lambda) x$
for every $x \in \mathbb{R}^3$. -/
theorem laplacian_smoothRadialSin3D (lam : ℝ) (x : Vec3) :
    -Δ (smoothRadialSin3D lam) x = lam ^ 2 * smoothRadialSin3D lam x := by
  have hpunc : ∀ {z : Vec3}, z ≠ 0 →
      -Δ (smoothRadialSin3D lam) z = lam ^ 2 * smoothRadialSin3D lam z := fun {z} hz ↦ by
    have hmem : z ∈ puncturedVec3 := (mem_puncturedVec3_iff z).mpr hz
    have hev : smoothRadialSin3D lam =ᶠ[𝓝 z] fun y ↦ radialSinProfile lam ‖y‖ :=
      Filter.Eventually.mono (isOpen_puncturedVec3.mem_nhds hmem) fun _ hy ↦
        smoothRadialSin3D_eq_radialSinProfile_of_ne_zero lam ((mem_puncturedVec3_iff _).mp hy)
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_radialSinProfile_norm lam hmem,
      smoothRadialSin3D_eq_radialSinProfile_of_ne_zero lam hz]
  by_cases hx : x = 0
  · subst hx; let e0 : Vec3 := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : e0 ≠ 0 := fun h ↦ by have h1 : e0 0 = 0 := by rw [h]; simp
                                    simp [e0] at h1
    have hseq_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • e0) atTop (𝓝 (0 : Vec3)) := by
      simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).smul_const e0
    have hcont_lhs : Continuous fun y : Vec3 ↦ -Δ (smoothRadialSin3D lam) y :=
      ((contDiff_smoothRadialSin3D lam).of_le (by simp)).continuous_laplacian.neg
    have hcont_rhs : Continuous fun y : Vec3 ↦ lam ^ 2 * smoothRadialSin3D lam y :=
      continuous_const.mul (contDiff_smoothRadialSin3D lam).continuous
    exact tendsto_nhds_unique ((hcont_lhs.tendsto 0).comp hseq_tend)
      (((hcont_rhs.tendsto 0).comp hseq_tend).congr fun n ↦
        (hpunc (smul_ne_zero (inv_ne_zero (by positivity)) he0)).symm)
  · exact hpunc hx
private theorem deriv_sincEvenSeries_zero : deriv sincEvenSeries 0 = -(1 / 6 : ℝ) := by
  have h1 : Δ (smoothRadialSin3D 1) 0 = -1 := by
    have h := laplacian_smoothRadialSin3D 1 0; rw [smoothRadialSin3D_zero] at h; linarith
  have heq : smoothRadialSin3D 1 = fun y : Vec3 ↦ sincEvenSeries (‖y‖ ^ 2) := by
    ext y; simp [smoothRadialSin3D_apply]
  have h2 := (contDiff_sincEvenSeries.of_le (by simp)).laplacian_comp_norm_sq (0 : Vec3)
  rw [← heq, h1, finrank_euclideanSpace_fin] at h2; norm_num at h2; linarith
/-- **Local Sobolev regularity $H^\infty_{\mathrm{loc}}(\mathbb{R}^3)$:**
$\alpha\,\mathrm{smoothRadialSin3D}\,\lambda$ represents an element of $W^{k,2}(V)$ on every
bounded open set $V \subset \mathbb{R}^3$ and every $k \in \mathbb{N}$. -/
theorem exists_wkp_smoothRadialSin3D (lam α : ℝ) {V : Opens Vec3}
    (hV : IsBounded (V : Set Vec3)) (k : ℕ) :
    ∃ U : Wkp volume V 2 k,
      (Wkp.value k U : Vec3 → ℝ) =ᵐ[volume.restrict V] fun x ↦ α * smoothRadialSin3D lam x :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k isOpen_univ
    ((contDiff_const.mul (contDiff_smoothRadialSin3D lam)).of_le (by simp)).contDiffOn
    hV.isCompact_closure subset_closure (subset_univ _)

/-! ### 2. 3D Ball Dirichlet Eigenvalue Problem, O(3) Equivariance, and Sinc Ground State -/

private theorem one_mul_norm_sq_le_dotProduct_vec3 (ξ : Vec3) :
    1 * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) ξ) := by
  rw [one_mul, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Fin.sum_univ_three, sq]
private theorem exists_wkp_ae_eq_of_weakEigenfunction_vec3
    {Omega : Opens Vec3} {κ : ℝ} {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ ↦ 1) 0 0 u
      (v : W1p volume Omega 2) = κ * ⟪W1p.value u, W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∀ k : ℕ,
      (∀ V : Opens Vec3, IsCompact (closure (V : Set Vec3)) → closure (V : Set Vec3) ⊆ Omega →
        ∃ U : Wkp volume V 2 k, (Wkp.value k U : Vec3 → ℝ) =ᵐ[volume.restrict V] W1p.value u) ∧
      (∀ V : Opens Vec3, IsCompact (closure (V : Set Vec3)) → closure (V : Set Vec3) ⊆ Omega →
        ∃ U : Wkp volume V 2 (k + 1),
          (Wkp.value (k + 1) U : Vec3 → ℝ) =ᵐ[volume.restrict V] W1p.value u) := by
  have hu_int : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ ↦ 1) 0 0 u
      (v : W1p volume Omega 2) =
      ∫ x in Omega, (κ * W1p.value u x) * W1p.value (v : W1p volume Omega 2) x := fun v ↦ by
    rw [hu v, W1p.inner_value_eq_setIntegral, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  intro k; induction k with
  | zero =>
    refine ⟨fun V _ hVΩ ↦ ?_, fun V _ hVΩ ↦ ?_⟩
    · have hle : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
      exact ⟨_, by rw [Wkp.value_zero]; exact W1p.value_restrictL_ae hle u⟩
    · have hle : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
      let U : Wkp volume V 2 1 := W1p.restrictL hle u
      exact ⟨U, by rw [Wkp.value_one U]; exact W1p.value_restrictL_ae hle u⟩
  | succ k ih =>
    refine ⟨ih.2, fun V hVc hVΩ ↦ ?_⟩
    obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
      exists_open_between_and_isCompact_closure hVc Omega.isOpen hVΩ
    let W : Opens Vec3 := ⟨W₀, hW₀⟩
    have hWΩ : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
    have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW₀)
    obtain ⟨Uk, hUk⟩ := ih.1 W hWc hWΩ₀
    obtain ⟨Z, hZ⟩ := UniformlyEllipticOn.exists_value_eq_value_restrictL zero_lt_one
      one_mul_norm_sq_le_dotProduct_vec3 (b := 0) (c := 0) contDiffOn_const contDiffOn_const k
      (fun v ↦ by
        rw [energyFormH1_restrictL_eq_setIntegral hWΩ hu_int v]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul κ (Wkp.value k Uk), hUk] with x hx1 hx2
        rw [Wkp.value_smul, hx1, Pi.smul_apply, smul_eq_mul, hx2]) hVc hVW₀
    exact ⟨Z, hZ ▸ (W1p.value_restrictL_ae hVW _).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr hVW) (W1p.value_restrictL_ae hWΩ u))⟩
private theorem exists_contDiffOn_laplacian_eig_vec3
    {Omega : Opens Vec3} {κ : ℝ} {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ ↦ 1) 0 0 u
      (v : W1p volume Omega 2) = κ * ⟪W1p.value u, W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∃ Psi : Vec3 → ℝ, ContDiffOn ℝ ∞ Psi Omega ∧
      W1p.value u =ᵐ[volume.restrict Omega] Psi ∧ ∀ x ∈ Omega, -Δ Psi x = κ * Psi x := by
  have hwkp := exists_wkp_ae_eq_of_weakEigenfunction_vec3 hu
  have hf : ∀ x ∈ Omega, ∃ V : Opens Vec3, x ∈ V ∧ ∀ k, ∃ F : Wkp volume V 2 k,
      (Wkp.value k F : Vec3 → ℝ) =ᵐ[volume.restrict V] (fun y ↦ κ * W1p.value u y) := fun x hx ↦ by
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
    let V : Opens Vec3 := ⟨Metric.ball x r, Metric.isOpen_ball⟩
    have hVc : IsCompact (closure (V : Set Vec3)) :=
      (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    refine ⟨V, Metric.mem_ball_self hr, fun k ↦ ?_⟩
    obtain ⟨Uk, hUk⟩ := (hwkp k).1 V hVc (Metric.closure_ball_subset_closedBall.trans hrΩ)
    refine ⟨κ • Uk, ?_⟩; filter_upwards [Lp.coeFn_smul κ (Wkp.value k Uk), hUk] with y hy1 hy2
    rw [Wkp.value_smul, hy1, Pi.smul_apply, smul_eq_mul, hy2]
  obtain ⟨Psi, hPsi, huPsi⟩ := UniformlyEllipticOn.exists_contDiffOn_ae_eq zero_lt_one
    one_mul_norm_sq_le_dotProduct_vec3 (b := 0) (c := 0) contDiffOn_const contDiffOn_const hf
    (fun v ↦ by
      rw [hu v, W1p.inner_value_eq_setIntegral, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hPsi2 : ContDiffOn ℝ 2 Psi Omega := hPsi.of_le (by simp)
  have hpoint := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq (A := 1)
    hPsi2 ((continuousOn_const (c := κ)).mul hPsi.continuousOn) huPsi fun φ ↦ by
      rw [hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, W1p.inner_value_eq_setIntegral,
        ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [huPsi, W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx1 hx2
      rw [hx1, hx2]; change κ * (Psi x * φ x) = (κ * Psi x) * φ x; ring
  refine ⟨Psi, hPsi, huPsi, fun x hx ↦ ?_⟩
  have hdiff2 := ((hPsi2.fderiv_of_isOpen Omega.isOpen (by norm_num)).differentiableOn
    one_ne_zero).differentiableAt (Omega.isOpen.mem_nhds hx)
  have hΔ : Δ Psi x = divMatrixGradient (fun _ ↦ 1) Psi x := by
    rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hPsi2 hx,
      laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff2]
    simp [Matrix.one_apply]
  rw [hΔ, hpoint x hx]; change -(-(κ * Psi x)) = κ * Psi x; ring

/-- **Countable Dirichlet spectrum on the 3D ball $B_0 = \{r < R_0\}$.** For every $R_0 > 0$,
the Dirichlet Laplacian $-\Delta$ on `ballOpens3 R₀` admits an orthonormal eigenbasis `b` of
$L^2(B_0)$ associated with an increasing sequence $0 < \lambda_0 \le \lambda_1 \le \cdots \to
\infty$, weak eigenstates $u_j \in H^1_0(B_0)$, and smooth classical representatives
$\Psi_j \in C^\infty(B_0)$ satisfying $-\Delta \Psi_j = \lambda_j^2 \Psi_j$ pointwise in $B_0$,
where $\lambda_0^2$ is the optimal Poincaré constant on $H^1_0(B_0)$ and $\{\lambda_j^2\}$
exhausts the Dirichlet spectrum. -/
theorem exists_ballDirichletSpectrum {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (b : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (ballOpens3 R₀ : Set (EuclideanSpace ℝ (Fin 3))))))
      (lam : ℕ → ℝ) (u : ℕ → W1p0 volume (ballOpens3 R₀) 2) (Psi : ℕ → Vec3 → ℝ),
      0 < lam 0 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      IsGreatest {C : ℝ | ∀ v : W1p0 volume (ballOpens3 R₀) 2,
          C * ‖W1p.value (v : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 ≤
            energyFormH1 (fun _ ↦ 1) 0 0
              (v : W1p volume (ballOpens3 R₀) 2) (v : W1p volume (ballOpens3 R₀) 2)}
        ((lam 0) ^ 2) ∧
      (∀ j, W1p.value (u j : W1p volume (ballOpens3 R₀) 2) = b j) ∧
      (∀ (j : ℕ) (v : W1p0 volume (ballOpens3 R₀) 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u j : W1p volume (ballOpens3 R₀) 2)
          (v : W1p volume (ballOpens3 R₀) 2) =
          (lam j) ^ 2 * ⟪W1p.value (u j : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) ∧
      (∀ j, ContDiffOn ℝ ∞ (Psi j) (ballOpens3 R₀)) ∧
      (∀ j, W1p.value (u j : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)]
        Psi j) ∧
      (∀ j, ∀ x ∈ ballOpens3 R₀, -Δ (Psi j) x = (lam j) ^ 2 * Psi j x) ∧
      ∀ kappa' : ℝ, IsDirichletEigenvalue volume (ballOpens3 R₀) (fun _ ↦ 1) 0 0 kappa' ↔
        ∃ j, (lam j) ^ 2 = kappa' := by
  have hbnd : IsBounded (ballOpens3 R₀ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [coe_ballOpens3]; exact Metric.isBounded_ball
  have hne : (ballOpens3 R₀ : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    ⟨0, by rw [coe_ballOpens3]; exact Metric.mem_ball_self hR₀⟩
  refine (@exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone 2 (ballOpens3 R₀)
    hbnd hne).elim fun b h ↦ h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
  let lam : ℕ → ℝ := fun j ↦ √(kappa j)
  have hlam_sq : ∀ j, (lam j) ^ 2 = kappa j := fun j ↦
    Real.sq_sqrt (lt_of_lt_of_le h.1 (h.2.1 (Nat.zero_le j))).le
  have htend_lam : Tendsto lam atTop atTop := Filter.tendsto_atTop_atTop.2 fun M ↦
    let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 h.2.2.1 (M ^ 2)
    ⟨N, fun n hn ↦ Real.le_sqrt_of_sq_le (hN n hn)⟩
  choose Psi hPsi_smooth hPsi_ae hPsi_pde using fun j ↦
    exists_contDiffOn_laplacian_eig_vec3 (h.2.2.2.2.2.1 j)
  exact ⟨b, lam, u, Psi, Real.sqrt_pos.2 h.1, fun _ _ hij ↦ Real.sqrt_le_sqrt (h.2.1 hij),
    htend_lam, by rw [hlam_sq 0]; exact h.2.2.2.1, h.2.2.2.2.1,
    fun j v ↦ (h.2.2.2.2.2.1 j v).trans (by rw [hlam_sq j]),
    hPsi_smooth, hPsi_ae,
    fun j x hx ↦ (hPsi_pde j x hx).trans (by rw [hlam_sq j]),
    fun kappa' ↦ (h.2.2.2.2.2.2 kappa').trans (exists_congr fun j ↦ by rw [hlam_sq j])⟩

private def compW1p0Ball (R₀ : ℝ) (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (u : W1p0 volume (ballOpens3 R₀) 2) : W1p0 volume (ballOpens3 R₀) 2 :=
  ⟨W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv (ballOpens3_eq_preimage R₀ ρ)
    (u : W1p volume (ballOpens3 R₀) 2),
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule ρ.toAffineIsometryEquiv
      (ballOpens3_eq_preimage R₀ ρ) u.2⟩
private theorem compW1p0Ball_symm_comp (R₀ : ℝ) (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (u : W1p0 volume (ballOpens3 R₀) 2) : compW1p0Ball R₀ ρ.symm (compW1p0Ball R₀ ρ u) = u :=
  Subtype.ext (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL ρ.toAffineIsometryEquiv
    (ballOpens3_eq_preimage R₀ ρ) (ballOpens3_eq_preimage R₀ ρ.symm)
    (u : W1p volume (ballOpens3 R₀) 2))
private theorem compW1p0Ball_comp_symm (R₀ : ℝ) (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (u : W1p0 volume (ballOpens3 R₀) 2) : compW1p0Ball R₀ ρ (compW1p0Ball R₀ ρ.symm u) = u := by
  simpa only [LinearIsometryEquiv.symm_symm] using compW1p0Ball_symm_comp R₀ ρ.symm u
private theorem setIntegral_comp_linearIsometryEquiv_ball {R₀ : ℝ}
    (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3) (f : Vec3 → ℝ) :
    ∫ x in ballOpens3 R₀, f (ρ x) = ∫ y in ballOpens3 R₀, f y := by
  have hpre : (ballOpens3 R₀ : Set Vec3) = ρ ⁻¹' (ballOpens3 R₀ : Set Vec3) := by ext x; simp
  simpa only [← hpre] using ρ.measurePreserving.setIntegral_preimage_emb
    ρ.toHomeomorph.measurableEmbedding f (ballOpens3 R₀ : Set Vec3)
private theorem dotProduct_ofLp_eq_inner_vec3 (a b : Vec3) : a.ofLp ⬝ᵥ b.ofLp = ⟪b, a⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
private theorem energyFormH1_compAffineIsometryEquivL_ball (R₀ : ℝ) (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (u₁ u₂ : W1p volume (ballOpens3 R₀) 2) :
    energyFormH1 (fun _ ↦ 1) 0 0
      (W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv (ballOpens3_eq_preimage R₀ ρ) u₁)
      (W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv (ballOpens3_eq_preimage R₀ ρ) u₂) =
      energyFormH1 (fun _ ↦ 1) 0 0 u₁ u₂ := by
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  refine (integral_congr_ae ?_).trans (setIntegral_comp_linearIsometryEquiv_ball ρ
    (fun y ↦ matrixBilinearForm 1 (W1p.gradient u₂ y) (W1p.gradient u₁ y)))
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae ρ.toAffineIsometryEquiv
      (ballOpens3_eq_preimage R₀ ρ) u₁,
    W1p.gradient_compAffineIsometryEquivL_ae ρ.toAffineIsometryEquiv
      (ballOpens3_eq_preimage R₀ ρ) u₂] with x hx1 hx2
  rw [hx1, hx2]; simp only [matrixBilinearForm_apply, Matrix.one_mulVec]
  rw [dotProduct_ofLp_eq_inner_vec3, dotProduct_ofLp_eq_inner_vec3]
  exact ρ.toAffineIsometryEquiv.linearIsometryEquiv.symm.inner_map_map _ _
private theorem inner_compAffineIsometryEquivL_ball (R₀ : ℝ) (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (u v : W1p volume (ballOpens3 R₀) 2) :
    ⟪W1p.value u, W1p.value (W1p.compAffineIsometryEquivL (U := ballOpens3 R₀)
        ρ.symm.toAffineIsometryEquiv (ballOpens3_eq_preimage R₀ ρ.symm) v)⟫_ℝ =
      ⟪W1p.value (W1p.compAffineIsometryEquivL (U := ballOpens3 R₀) ρ.toAffineIsometryEquiv
        (ballOpens3_eq_preimage R₀ ρ) u), W1p.value v⟫_ℝ := by
  simp_rw [L2.inner_def, RCLike.inner_apply, conj_trivial]
  let cu := W1p.compAffineIsometryEquivL (U := ballOpens3 R₀) ρ.toAffineIsometryEquiv
    (ballOpens3_eq_preimage R₀ ρ) u
  let cv := W1p.compAffineIsometryEquivL (U := ballOpens3 R₀) ρ.symm.toAffineIsometryEquiv
    (ballOpens3_eq_preimage R₀ ρ.symm) v
  have hae1 : (W1p.value cu : Vec3 → ℝ) =ᵐ[volume.restrict (ballOpens3 R₀)]
      fun x ↦ W1p.value u (ρ x) := W1p.value_compAffineIsometryEquivL_ae _ _ u
  have hae2 : (W1p.value cv : Vec3 → ℝ) =ᵐ[volume.restrict (ballOpens3 R₀)]
      fun x ↦ W1p.value v (ρ.symm x) := W1p.value_compAffineIsometryEquivL_ae _ _ v
  calc ∫ x in ballOpens3 R₀, W1p.value cv x * W1p.value u x
      = ∫ y in ballOpens3 R₀, W1p.value v (ρ.symm y) * W1p.value u y :=
        integral_congr_ae (hae2.mono fun x hx ↦ by dsimp only; rw [hx])
    _ = ∫ x in ballOpens3 R₀, W1p.value v (ρ (ρ.symm x)) * W1p.value u (ρ x) := by
        simpa [ρ.apply_symm_apply] using (setIntegral_comp_linearIsometryEquiv_ball ρ
          (fun y ↦ W1p.value v (ρ.symm y) * W1p.value u y)).symm
    _ = ∫ x in ballOpens3 R₀, W1p.value v x * W1p.value cu x :=
        integral_congr_ae (hae1.mono fun x hx ↦ by dsimp only; rw [hx, ρ.apply_symm_apply])

/-- **Orthogonal equivariance of Dirichlet eigenfunctions on $B_0 \subset \mathbb{R}^3$.** If
$\rho \in O(3)$ is a linear isometry of $\mathbb{R}^3$ and $(u, \Psi)$ is a weak/classical
Dirichlet eigenfunction of $-\Delta$ on `ballOpens3 R₀` with eigenvalue $\kappa$, then
$\Psi \circ \rho$ (paired with $u \circ \rho \in H^1_0(B_0)$) is also a Dirichlet eigenfunction
on `ballOpens3 R₀` with eigenvalue $\kappa$. -/
theorem isDirichletEigenfunction_ball_comp_linearIsometryEquiv {R₀ : ℝ}
    (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3) {κ : ℝ} {u : W1p0 volume (ballOpens3 R₀) 2} {Psi : Vec3 → ℝ}
    (hPsi : ContDiffOn ℝ ∞ Psi (ballOpens3 R₀))
    (huPsi : W1p.value (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi)
    (heig : ∀ v : W1p0 volume (ballOpens3 R₀) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (ballOpens3 R₀) 2)
        (v : W1p volume (ballOpens3 R₀) 2) =
        κ * ⟪W1p.value (u : W1p volume (ballOpens3 R₀) 2),
          W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) :
    ∃ uρ : W1p0 volume (ballOpens3 R₀) 2,
      (u ≠ 0 → uρ ≠ 0) ∧ ContDiffOn ℝ ∞ (Psi ∘ ρ) (ballOpens3 R₀) ∧
      W1p.value (uρ : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi ∘ ρ ∧
      (∀ v : W1p0 volume (ballOpens3 R₀) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (uρ : W1p volume (ballOpens3 R₀) 2)
          (v : W1p volume (ballOpens3 R₀) 2) =
          κ * ⟪W1p.value (uρ : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) ∧
      ((∀ y ∈ ballOpens3 R₀, -Δ Psi y = κ * Psi y) →
        ∀ x ∈ ballOpens3 R₀, -Δ (Psi ∘ ρ) x = κ * (Psi ∘ ρ) x) := by
  let uρ := compW1p0Ball R₀ ρ u
  have hmp : MeasurePreserving ρ (volume.restrict (ballOpens3 R₀ : Set Vec3))
      (volume.restrict (ballOpens3 R₀ : Set Vec3)) := by
    have hpre : (ballOpens3 R₀ : Set Vec3) = ρ ⁻¹' (ballOpens3 R₀ : Set Vec3) := by ext x; simp
    conv_lhs => rw [hpre]
    exact ρ.measurePreserving.restrict_preimage (ballOpens3 R₀).isOpen.measurableSet
  refine ⟨uρ, fun hu hzero ↦ hu ((compW1p0Ball_symm_comp R₀ ρ u).symm.trans
      ((congrArg (compW1p0Ball R₀ ρ.symm) hzero).trans (Subtype.ext (map_zero _)))),
    hPsi.comp ρ.contDiff.contDiffOn fun _ hx ↦ mem_ballOpens3_map_bs ρ hx,
    (W1p.value_compAffineIsometryEquivL_ae ρ.toAffineIsometryEquiv
      (ballOpens3_eq_preimage R₀ ρ) _).trans (hmp.quasiMeasurePreserving.ae huPsi),
    fun v ↦ ?_, fun hΔ x hx ↦ ?_⟩
  · have hv' : (v : W1p volume (ballOpens3 R₀) 2) = W1p.compAffineIsometryEquivL
        ρ.toAffineIsometryEquiv (ballOpens3_eq_preimage R₀ ρ)
        (compW1p0Ball R₀ ρ.symm v : W1p volume (ballOpens3 R₀) 2) :=
      congrArg Subtype.val (compW1p0Ball_comp_symm R₀ ρ v).symm
    have hE := energyFormH1_compAffineIsometryEquivL_ball R₀ ρ
      (u : W1p volume (ballOpens3 R₀) 2)
      (compW1p0Ball R₀ ρ.symm v : W1p volume (ballOpens3 R₀) 2)
    rw [← hv'] at hE
    change energyFormH1 (fun _ ↦ 1) 0 0
      (W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv
        (ballOpens3_eq_preimage R₀ ρ) (u : W1p volume (ballOpens3 R₀) 2))
      (v : W1p volume (ballOpens3 R₀) 2) = _
    rw [hE, heig (compW1p0Ball R₀ ρ.symm v)]
    exact congrArg (κ * ·) (inner_compAffineIsometryEquivL_ball R₀ ρ _ _)
  · rw [laplacian_comp_linearIsometryEquiv_right ρ Psi, Function.comp_apply]
    exact hΔ (ρ x) (mem_ballOpens3_map_bs ρ hx)

private def reflectionIso3D (v : Vec3) (hv : ‖v‖ = 1) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hinv : ∀ x : Vec3,
      (x - (2 * ⟪x, v⟫_ℝ) • v) - (2 * ⟪x - (2 * ⟪x, v⟫_ℝ) • v, v⟫_ℝ) • v = x := fun x ↦ by
    rw [inner_sub_left, inner_smul_left, conj_trivial, hvv,
      show ⟪x, v⟫_ℝ - 2 * ⟪x, v⟫_ℝ * 1 = -⟪x, v⟫_ℝ by ring,
      mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toFun := fun x ↦ x - (2 * ⟪x, v⟫_ℝ) • v, invFun := fun x ↦ x - (2 * ⟪x, v⟫_ℝ) • v
    left_inv := hinv, right_inv := hinv
    map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
    map_smul' := fun c x ↦ by
      rw [inner_smul_left, conj_trivial, RingHom.id_apply, smul_sub, smul_smul]
      exact congrArg (fun a ↦ c • x - a • v) (by ring)
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      change ⟪x - (2 * ⟪x, v⟫_ℝ) • v, x - (2 * ⟪x, v⟫_ℝ) • v⟫_ℝ = ⟪x, x⟫_ℝ
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, conj_trivial, hvv, real_inner_comm v x]; ring }
private theorem reflectionIso3D_map_eq_of_norm_eq {x y : Vec3} (hxy : ‖x‖ = ‖y‖) (hne : x ≠ y) :
    ∃ (v : Vec3) (hv : ‖v‖ = 1), reflectionIso3D v hv x = y := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  let v : Vec3 := ‖x - y‖⁻¹ • (x - y)
  refine ⟨v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne'], ?_⟩
  have hinner : 2 * ⟪x, x - y⟫_ℝ = ‖x - y‖ ^ 2 := by
    have h1 := norm_sub_sq_real x y; rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [congrArg (· ^ 2) hxy]
  change x - (2 * ⟪x, v⟫_ℝ) • v = y; simp only [v, inner_smul_right, smul_smul]
  rw [show 2 * (‖x - y‖⁻¹ * ⟪x, x - y⟫_ℝ) * ‖x - y‖⁻¹ =
      (2 * ⟪x, x - y⟫_ℝ) * (‖x - y‖ ^ 2)⁻¹ by ring,
    hinner, mul_inv_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), one_smul, sub_sub_cancel]
private theorem exists_orth_unit_vec3 (v : Vec3) : ∃ w : Vec3, ‖w‖ = 1 ∧ ⟪w, v⟫_ℝ = 0 := by
  by_cases hv0 : v 0 = 0
  · refine ⟨EuclideanSpace.single 0 (1 : ℝ), by simp, ?_⟩
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, hv0]
  · let u : Vec3 := WithLp.toLp 2 ![-(v 1), v 0, 0]
    have hu_ne : u ≠ 0 := fun h ↦ hv0 (by have h1 : u 1 = 0 := by rw [h]; simp
                                          simpa [u] using h1)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne'], ?_⟩
    rw [inner_smul_left, conj_trivial]
    have hu_orth : ⟪u, v⟫_ℝ = 0 := by simp [u, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hu_orth, mul_zero]
private theorem value_zero_ae_eq_ball (R₀ : ℝ) :
    (W1p.value ((0 : W1p0 volume (ballOpens3 R₀) 2) : W1p volume (ballOpens3 R₀) 2) :
        Vec3 → ℝ) =ᵐ[volume.restrict (ballOpens3 R₀)] (0 : Vec3 → ℝ) := by
  rw [← W1p0.valueL_apply, map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (ballOpens3 R₀ : Set Vec3))
private theorem eq_zero_of_value_ae_eq_zero_ball {R₀ : ℝ} {u : W1p0 volume (ballOpens3 R₀) 2}
    {Psi : Vec3 → ℝ}
    (huPsi : W1p.value (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi)
    (hPsi0 : ∀ x ∈ ballOpens3 R₀, Psi x = 0) : u = 0 := by
  ext1; refine W1p.ext_value (Lp.ext ?_)
  have hPsi_ae : Psi =ᵐ[volume.restrict (ballOpens3 R₀)] (0 : Vec3 → ℝ) :=
    (ae_restrict_iff' (ballOpens3 R₀).isOpen.measurableSet).2 (ae_of_all _ hPsi0)
  exact huPsi.trans (hPsi_ae.trans (value_zero_ae_eq_ball R₀).symm)

/-- **Simplicity implies radiality on $B_0 \subset \mathbb{R}^3$.** If the Dirichlet eigenspace
of $-\Delta$ on `ballOpens3 R₀` at eigenvalue $\kappa$ has dimension at most $1$, then any smooth
Dirichlet eigenfunction $\Psi$ for $\kappa$ is invariant under every $\rho \in O(3)$ and depends
only on $\|x\|$ throughout `ballOpens3 R₀`. -/
theorem isRadial_ball_of_simple_eigenspace {R₀ : ℝ} {κ : ℝ}
    {u : W1p0 volume (ballOpens3 R₀) 2} {Psi : Vec3 → ℝ}
    (hPsi : ContDiffOn ℝ ∞ Psi (ballOpens3 R₀))
    (huPsi : W1p.value (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi)
    (heig : ∀ v : W1p0 volume (ballOpens3 R₀) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (ballOpens3 R₀) 2)
        (v : W1p volume (ballOpens3 R₀) 2) =
        κ * ⟪W1p.value (u : W1p volume (ballOpens3 R₀) 2),
          W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ)
    (hsimple : ∀ u₁ u₂ : W1p0 volume (ballOpens3 R₀) 2, u₁ ≠ 0 →
      (∀ v : W1p0 volume (ballOpens3 R₀) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p volume (ballOpens3 R₀) 2)
          (v : W1p volume (ballOpens3 R₀) 2) =
          κ * ⟪W1p.value (u₁ : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) →
      (∀ v : W1p0 volume (ballOpens3 R₀) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u₂ : W1p volume (ballOpens3 R₀) 2)
          (v : W1p volume (ballOpens3 R₀) 2) =
          κ * ⟪W1p.value (u₂ : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) →
      ∃ c : ℝ, u₂ = c • u₁) :
    (∀ (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3) {x : Vec3}, x ∈ ballOpens3 R₀ → Psi (ρ x) = Psi x) ∧
    (∀ {x y : Vec3}, x ∈ ballOpens3 R₀ → y ∈ ballOpens3 R₀ → ‖x‖ = ‖y‖ → Psi x = Psi y) := by
  have ho3 : ∀ (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3) {x : Vec3}, x ∈ ballOpens3 R₀ → Psi (ρ x) = Psi x := by
    intro ρ x hx
    by_cases hu : u = 0
    · have hPsizero : ∀ z ∈ ballOpens3 R₀, Psi z = 0 := fun z hz ↦
        Measure.eqOn_open_of_ae_eq (huPsi.symm.trans (by rw [hu]; exact value_zero_ae_eq_ball R₀))
          (ballOpens3 R₀).isOpen hPsi.continuousOn continuousOn_const hz
      rw [hPsizero (ρ x) (mem_ballOpens3_map_bs ρ hx), hPsizero x hx]
    · have hscale : ∀ τ : Vec3 ≃ₗᵢ[ℝ] Vec3, ∃ c : ℝ, ∀ z ∈ ballOpens3 R₀, Psi (τ z) = c * Psi z :=
        fun τ ↦ by
          obtain ⟨uτ, -, hPsiτ, huPsiτ, heigτ, -⟩ :=
            isDirichletEigenfunction_ball_comp_linearIsometryEquiv τ hPsi huPsi heig
          obtain ⟨c, hc⟩ := hsimple u uτ hu heig heigτ; refine ⟨c, fun z hz ↦ ?_⟩
          have hae : (fun w ↦ Psi (τ w)) =ᵐ[volume.restrict (ballOpens3 R₀)] fun w ↦ c * Psi w := by
            have hval : W1p.value (uτ : W1p volume (ballOpens3 R₀) 2) =
                c • W1p.value (u : W1p volume (ballOpens3 R₀) 2) := by
              rw [hc, ← W1p0.valueL_apply, map_smul, W1p0.valueL_apply]
            filter_upwards [huPsiτ, huPsi, Lp.coeFn_smul c
              (W1p.value (u : W1p volume (ballOpens3 R₀) 2))] with w hw1 hw2 hw3
            have hw1' : W1p.value (uτ : W1p volume (ballOpens3 R₀) 2) w = Psi (τ w) := hw1
            rw [← hw1', hval, hw3, Pi.smul_apply, smul_eq_mul, hw2]
          exact Measure.eqOn_open_of_ae_eq hae (ballOpens3 R₀).isOpen
            hPsiτ.continuousOn ((continuousOn_const (c := c)).mul hPsi.continuousOn) hz
      have hrefl : ∀ (v : Vec3) (hv : ‖v‖ = 1) {z : Vec3},
          z ∈ ballOpens3 R₀ → Psi (reflectionIso3D v hv z) = Psi z := by
        intro v hv z hz; obtain ⟨c, hc⟩ := hscale (reflectionIso3D v hv)
        obtain ⟨x₀, hx₀, hPsix₀⟩ : ∃ x₀ ∈ ballOpens3 R₀, Psi x₀ ≠ 0 := by
          by_contra! hall; exact hu (eq_zero_of_value_ae_eq_zero_ball huPsi hall)
        have hc2 : c ^ 2 = 1 := by
          have h1 := hc (reflectionIso3D v hv x₀) (mem_ballOpens3_map_bs _ hx₀)
          have h2 := hc x₀ hx₀
          have hinv : reflectionIso3D v hv (reflectionIso3D v hv x₀) = x₀ :=
            (reflectionIso3D v hv).left_inv x₀
          rw [hinv, h2] at h1
          exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_right hPsix₀)
        rcases sq_eq_one_iff.1 hc2 with rfl | rfl
        · simpa using hc z hz
        · exfalso; obtain ⟨w, hw, hwv⟩ := exists_orth_unit_vec3 v; apply hPsix₀
          let p : Vec3 := ‖x₀‖ • w
          have hp_norm : ‖p‖ = ‖x₀‖ := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_norm]
          have hp_mem : p ∈ ballOpens3 R₀ :=
            (mem_ballOpens3_iff_bs R₀ p).2 (hp_norm ▸ (mem_ballOpens3_iff_bs R₀ x₀).1 hx₀)
          have hPsip : Psi p = 0 := by
            have h1 := hc p hp_mem
            have hfix : reflectionIso3D v hv p = p := by simp [reflectionIso3D, p, hwv]
            rw [hfix] at h1; linarith
          by_cases hpx₀ : p = x₀
          · rw [← hpx₀, hPsip]
          · obtain ⟨v', hv', hv'eq⟩ := reflectionIso3D_map_eq_of_norm_eq hp_norm hpx₀
            obtain ⟨c', hc'⟩ := hscale (reflectionIso3D v' hv')
            have h1 := hc' p hp_mem; rw [hv'eq, hPsip, mul_zero] at h1; exact h1
      by_cases hρx : ρ x = x
      · rw [hρx]
      · obtain ⟨v, hv, hveq⟩ := reflectionIso3D_map_eq_of_norm_eq (ρ.norm_map x).symm (Ne.symm hρx)
        rw [← hveq]; exact hrefl v hv hx
  refine ⟨ho3, fun {x y} hx _ hxy ↦ ?_⟩
  by_cases hne : x = y
  · rw [hne]
  · obtain ⟨v, hv, hveq⟩ := reflectionIso3D_map_eq_of_norm_eq hxy hne
    rw [← hveq, ho3 (reflectionIso3D v hv) hx]

/-- Unit-normalized ground-state radial sinc mode
$w_0(x) = \mathrm{sinc}((\pi / R_0) \|x\|)$ on $B_0 = \{r < R_0\} \subset \mathbb{R}^3$. -/
def ballSincGroundMode (R₀ : ℝ) (x : Vec3) : ℝ := Real.sinc ((Real.pi / R₀) * ‖x‖)
/-- Definitional unfolding of `ballSincGroundMode`. -/
theorem ballSincGroundMode_def (R₀ : ℝ) :
    ballSincGroundMode R₀ = fun x ↦ Real.sinc ((Real.pi / R₀) * ‖x‖) := by rfl
@[grind =] theorem ballSincGroundMode_apply (R₀ : ℝ) (x : Vec3) :
    ballSincGroundMode R₀ x = Real.sinc ((Real.pi / R₀) * ‖x‖) := by rfl
/-- Value of `ballSincGroundMode R₀` at the origin: $w_0(0) = 1$. -/
theorem ballSincGroundMode_zero (R₀ : ℝ) : ballSincGroundMode R₀ 0 = 1 := by
  simp [ballSincGroundMode_apply]
/-- Proportionality between `ballSincGroundMode R₀` and `smoothRadialSin3D (Real.pi / R₀)` when
$R_0 \neq 0$. -/
theorem ballSincGroundMode_eq_mul_smoothRadialSin3D {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (x : Vec3) :
    ballSincGroundMode R₀ x = (R₀ / Real.pi) * smoothRadialSin3D (Real.pi / R₀) x := by
  rw [ballSincGroundMode_apply, smoothRadialSin3D_eq_mul_sinc]; field_simp [hR₀, Real.pi_ne_zero]
/-- `ballSincGroundMode R₀` is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_ballSincGroundMode (R₀ : ℝ) : ContDiff ℝ ∞ (ballSincGroundMode R₀) := by
  have heq : ballSincGroundMode R₀ = fun x ↦ sincEvenSeries ((Real.pi / R₀) ^ 2 * ‖x‖ ^ 2) := by
    ext x; rw [ballSincGroundMode_apply, ← mul_pow, sincEvenSeries_sq]
  rw [heq]; exact contDiff_sincEvenSeries.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
/-- **Helmholtz equation for `ballSincGroundMode`:** for $R_0 \neq 0$,
$-\Delta(\mathrm{ballSincGroundMode}\,R_0)(x) = (\pi / R_0)^2\,\mathrm{ballSincGroundMode}\,R_0\,x$
everywhere on $\mathbb{R}^3$. -/
theorem laplacian_ballSincGroundMode {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (x : Vec3) :
    -Δ (ballSincGroundMode R₀) x = (Real.pi / R₀) ^ 2 * ballSincGroundMode R₀ x := by
  rw [funext (ballSincGroundMode_eq_mul_smoothRadialSin3D hR₀),
    laplacian_const_mul_bs (R₀ / Real.pi) ((contDiff_smoothRadialSin3D _).of_le (by simp)) x]
  dsimp only; linear_combination (R₀ / Real.pi) * laplacian_smoothRadialSin3D (Real.pi / R₀) x
/-- Strict positivity of `ballSincGroundMode R₀` throughout the open ball `ballOpens3 R₀`. -/
theorem ballSincGroundMode_pos {R₀ : ℝ} (hR₀ : 0 < R₀) {x : Vec3} (hx : x ∈ ballOpens3 R₀) :
    0 < ballSincGroundMode R₀ x := by
  rw [ballSincGroundMode_apply]
  have hx_lt : ‖x‖ < R₀ := (mem_ballOpens3_iff_bs R₀ x).1 hx
  have hnn : 0 ≤ (Real.pi / R₀) * ‖x‖ := mul_nonneg (div_pos Real.pi_pos hR₀).le (norm_nonneg x)
  have hlt : (Real.pi / R₀) * ‖x‖ < Real.pi :=
    (mul_lt_mul_of_pos_left hx_lt (div_pos Real.pi_pos hR₀)).trans_eq
      (div_mul_cancel₀ Real.pi hR₀.ne')
  exact Real.sinc_pos (by rwa [abs_of_nonneg hnn])
/-- Boundary vanishing of `ballSincGroundMode R₀` on the sphere $\|x\| = R_0$. -/
theorem ballSincGroundMode_eq_zero_of_mem_sphere {R₀ : ℝ} (hR₀ : 0 < R₀) {x : Vec3}
    (hx : x ∈ Metric.sphere (0 : Vec3) R₀) : ballSincGroundMode R₀ x = 0 := by
  have hx' : ‖x‖ = R₀ := by simpa using hx
  rw [ballSincGroundMode_apply, hx', div_mul_cancel₀ Real.pi hR₀.ne',
    Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
private def piconeBallTestFunction {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ : 𝓓(ballOpens3 R₀, ℝ)) : 𝓓(ballOpens3 R₀, ℝ) :=
  let w₀ := ballSincGroundMode R₀
  let ψFun : Vec3 → ℝ := fun x ↦ (φ : Vec3 → ℝ) x ^ 2 / w₀ x
  have hw₀_pos : ∀ x ∈ ballOpens3 R₀, 0 < w₀ x := fun _ ↦ ballSincGroundMode_pos hR₀
  have hψ_smooth : ContDiff ℝ ∞ ψFun := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ ballOpens3 R₀
    · exact ((φ.contDiff.contDiffOn.pow 2).div (contDiff_ballSincGroundMode R₀).contDiffOn
        (fun y hy ↦ (hw₀_pos y hy).ne')).contDiffAt ((ballOpens3 R₀).isOpen.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1
        fun h ↦ hx (φ.tsupport_subset h)).mono fun y hy ↦ by
          have hy0 : (φ : Vec3 → ℝ) y = 0 := hy
          change (φ : Vec3 → ℝ) y ^ 2 / w₀ y = 0; rw [hy0]; norm_num)
  have hsupp_sub : tsupport ψFun ⊆ tsupport (φ : Vec3 → ℝ) := closure_minimal
    (fun x hx ↦ by by_contra h; exact hx (by simp [ψFun, image_eq_zero_of_notMem_tsupport h]))
    (isClosed_tsupport _)
  ⟨ψFun, hψ_smooth, φ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hsupp_sub,
    hsupp_sub.trans φ.tsupport_subset⟩
private theorem integrableOn_ball_of_continuous_of_support_subset {R₀ : ℝ}
    {g : Vec3 → ℝ} (hg : Continuous g) {K : Set Vec3} (hK : IsCompact K)
    (hsupp : ∀ x, x ∉ K → g x = 0) : IntegrableOn g (ballOpens3 R₀) volume :=
  (hg.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx ↦ by by_contra h; exact hx (hsupp x h)) hK.isClosed))).integrableOn
private theorem integrableOn_ball_norm_gradient_sq_testFunction {R₀ : ℝ}
    (φ : 𝓓(ballOpens3 R₀, ℝ)) :
    IntegrableOn (fun x ↦ ‖∇ (φ : Vec3 → ℝ) x‖ ^ 2) (ballOpens3 R₀) volume :=
  integrableOn_ball_of_continuous_of_support_subset
    ((φ.contDiff.gradient_right (m := 1) (by simp)).continuous.norm.pow 2)
    φ.hasCompactSupport.isCompact fun _ h ↦ by simp [gradient_of_notMem_tsupport h]
private theorem integrableOn_ball_inner_gradient_picone {R₀ : ℝ} {w₀ : Vec3 → ℝ}
    (hw₀ : ContDiff ℝ ∞ w₀) (ψ : 𝓓(ballOpens3 R₀, ℝ)) :
    IntegrableOn (fun x ↦ ⟪∇ (ψ : Vec3 → ℝ) x, ∇ w₀ x⟫_ℝ) (ballOpens3 R₀) volume :=
  integrableOn_ball_of_continuous_of_support_subset
    ((ψ.contDiff.gradient_right (m := 1) (by simp)).continuous.inner
      (hw₀.gradient_right (m := 1) (by simp)).continuous)
    ψ.hasCompactSupport.isCompact fun _ h ↦ by rw [gradient_of_notMem_tsupport h, inner_zero_left]
private theorem continuous_w1p_value_ball (R₀ : ℝ) :
    Continuous (W1p.value : W1p volume (ballOpens3 R₀) 2 → _) :=
  W1p.valueL.continuous.congr fun w ↦ W1p.valueL_apply w
private theorem continuous_w1p_gradient_ball (R₀ : ℝ) :
    Continuous (W1p.gradient : W1p volume (ballOpens3 R₀) 2 → _) :=
  W1p.gradientL.continuous.congr fun w ↦ W1p.gradientL_apply w
private theorem energyFormH1_one_zero_zero_eq_norm_sq_ball (R₀ : ℝ)
    (w : W1p volume (ballOpens3 R₀) 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 w w = ‖W1p.gradient w‖ ^ 2 := by
  rw [energyFormH1_zero_zero_eq_setIntegral, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [matrixBilinearForm_apply, Matrix.one_mulVec, dotProduct_ofLp_eq_inner_vec3]
private theorem continuous_dirichletRayleighGap_ball (R₀ lam : ℝ) :
    Continuous fun w : W1p volume (ballOpens3 R₀) 2 ↦
      energyFormH1 (fun _ ↦ 1) 0 0 w w - lam ^ 2 * ‖W1p.value w‖ ^ 2 :=
  (((continuous_w1p_gradient_ball R₀).norm.pow 2).congr fun w ↦
    (energyFormH1_one_zero_zero_eq_norm_sq_ball R₀ w).symm).sub
    (continuous_const.mul ((continuous_w1p_value_ball R₀).norm.pow 2))
/-- **Integrated Picone identity on $B_0 \subset \mathbb{R}^3$:** for every
$\varphi \in C_c^\infty(B_0)$, setting $\lambda_1 = \pi / R_0$ and
$w_0(x) = \mathrm{sinc}(\lambda_1 \|x\|)$,
$\int_{B_0} \|\nabla \varphi\|^2 - \lambda_1^2 \int_{B_0} \varphi^2 =
\int_{B_0} \|\nabla \varphi - (\varphi / w_0) \nabla w_0\|^2$. -/
theorem picone_ball_testFunction_identity {R₀ : ℝ} (hR₀ : 0 < R₀) (φ : 𝓓(ballOpens3 R₀, ℝ)) :
    (∫ x in ballOpens3 R₀, ‖∇ (φ : Vec3 → ℝ) x‖ ^ 2) -
      (Real.pi / R₀) ^ 2 * (∫ x in ballOpens3 R₀, (φ : Vec3 → ℝ) x ^ 2) =
      ∫ x in ballOpens3 R₀,
        ‖∇ (φ : Vec3 → ℝ) x -
          ((φ : Vec3 → ℝ) x / ballSincGroundMode R₀ x) •
            ∇ (ballSincGroundMode R₀) x‖ ^ 2 := by
  let lam₁ := Real.pi / R₀; let w₀ := ballSincGroundMode R₀; let ψ := piconeBallTestFunction hR₀ φ
  have hw₀_smooth : ContDiff ℝ ∞ w₀ := contDiff_ballSincGroundMode R₀
  have hw₀_pos : ∀ x ∈ ballOpens3 R₀, 0 < w₀ x := fun _ hx ↦ ballSincGroundMode_pos hR₀ hx
  have hgreen1 := (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ballOpens3 R₀)
    (hw₀_smooth.of_le (by simp)).contDiffOn).integral_laplacian_smul_eq_neg_integral_inner ψ
  have hgreen2 := ((hw₀_smooth.of_le (by norm_num)).contDiffOn
    (s := (ballOpens3 R₀ : Set Vec3))).integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := volume) ψ
  have hpair : ∫ x in ballOpens3 R₀, ⟪∇ (ψ : Vec3 → ℝ) x, ∇ w₀ x⟫_ℝ =
      lam₁ ^ 2 * ∫ x in ballOpens3 R₀, (φ : Vec3 → ℝ) x ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)],
      ← integral_const_mul]
    have hneg : ∫ x, ⟪∇ (ψ : Vec3 → ℝ) x, ∇ w₀ x⟫_ℝ = ∫ x, (ψ : Vec3 → ℝ) x * (-Δ w₀ x) := by
      have heq : -∫ x, ⟪∇ (ψ : Vec3 → ℝ) x, ∇ w₀ x⟫_ℝ = ∫ x, (ψ : Vec3 → ℝ) x * Δ w₀ x := by
        simpa [smul_eq_mul] using hgreen1.symm.trans hgreen2
      have h2 := congrArg Neg.neg heq; rw [neg_neg] at h2; rw [h2, ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_neg])
    rw [hneg]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ ballOpens3 R₀
    · have hψx : (ψ : Vec3 → ℝ) x = (φ : Vec3 → ℝ) x ^ 2 / w₀ x := rfl
      change (ψ : Vec3 → ℝ) x * (-Δ w₀ x) = lam₁ ^ 2 * (φ : Vec3 → ℝ) x ^ 2
      rw [hψx, laplacian_ballSincGroundMode hR₀.ne' x]
      change ((φ : Vec3 → ℝ) x ^ 2 / w₀ x) * (lam₁ ^ 2 * w₀ x) = _
      have hne : w₀ x ≠ 0 := (hw₀_pos x hx).ne'; field_simp
    · have hφ0 : (φ : Vec3 → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
      have hψ0 : (ψ : Vec3 → ℝ) x = 0 := by change (φ : Vec3 → ℝ) x ^ 2 / w₀ x = 0; simp [hφ0]
      simp [hφ0, hψ0]
  rw [← hpair, ← integral_sub (integrableOn_ball_norm_gradient_sq_testFunction φ)
    (integrableOn_ball_inner_gradient_picone hw₀_smooth ψ)]
  exact setIntegral_congr_fun (ballOpens3 R₀).isOpen.measurableSet fun x hx ↦
    picone_pointwise (φ.contDiff.differentiable (by simp) x)
      (hw₀_smooth.differentiable (by simp) x) (hw₀_pos x hx).ne'
private theorem testFunction_value_sq_ball (R₀ : ℝ) (φ : 𝓓(ballOpens3 R₀, ℝ)) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ)‖ ^ 2 =
      ∫ x in ballOpens3 R₀, (φ : Vec3 → ℝ) x ^ 2 := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq]; refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx; rw [hx]
private theorem testFunction_energyFormH1_ball (R₀ : ℝ) (φ : 𝓓(ballOpens3 R₀, ℝ)) :
    energyFormH1 (fun _ ↦ 1) 0 0 (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ)
      (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ) =
      ∫ x in ballOpens3 R₀, ‖∇ (φ : Vec3 → ℝ) x‖ ^ 2 := by
  rw [energyFormH1_zero_zero_eq_setIntegral]; refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_apply, Matrix.one_mulVec,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
private theorem testFunction_norm_gradient_sq_ball (R₀ : ℝ) (φ : 𝓓(ballOpens3 R₀, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ)‖ ^ 2 =
      ∫ x in ballOpens3 R₀, ‖∇ (φ : Vec3 → ℝ) x‖ ^ 2 := by
  rw [← energyFormH1_one_zero_zero_eq_norm_sq_ball, testFunction_energyFormH1_ball]
/-- **Picone–Poincaré lower bound on $H^1_0(B_0)$:** for every $v \in H^1_0(B_0)$,
$(\pi / R_0)^2 \|v\|_{L^2(B_0)}^2 \le \int_{B_0} \|\nabla v\|^2$. -/
theorem picone_ball_poincare_le {R₀ : ℝ} (hR₀ : 0 < R₀) (v : W1p0 volume (ballOpens3 R₀) 2) :
    (Real.pi / R₀) ^ 2 * ‖W1p.value (v : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 0
        (v : W1p volume (ballOpens3 R₀) 2) (v : W1p volume (ballOpens3 R₀) 2) := by
  refine sub_nonneg.1 (w1p0Submodule_subset_of_isClosed
    (isClosed_le continuous_const (continuous_dirichletRayleighGap_ball R₀ (Real.pi / R₀)))
    (fun φ ↦ ?_) v.2)
  change 0 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ)
      (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ) -
    (Real.pi / R₀) ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ)‖ ^ 2
  rw [testFunction_value_sq_ball, testFunction_energyFormH1_ball,
    picone_ball_testFunction_identity hR₀ φ]
  exact setIntegral_nonneg (ballOpens3 R₀).isOpen.measurableSet fun _ _ ↦ sq_nonneg _
/-- The sinc ground state `ballSincGroundMode R₀` belongs to $H^1_0(B_0)$ and is a nonzero weak
Dirichlet eigenfunction with eigenvalue $(\pi / R_0)^2$. -/
theorem exists_ballGroundState_weakEigenfunction {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ u₁ : W1p0 volume (ballOpens3 R₀) 2, u₁ ≠ 0 ∧
      W1p.value (u₁ : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)]
        ballSincGroundMode R₀ ∧
      ∀ v : W1p0 volume (ballOpens3 R₀) 2,
        energyFormH1 (fun _ ↦ 1) 0 0
          (u₁ : W1p volume (ballOpens3 R₀) 2) (v : W1p volume (ballOpens3 R₀) 2) =
          (Real.pi / R₀) ^ 2 *
            ⟪W1p.value (u₁ : W1p volume (ballOpens3 R₀) 2),
              W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ := by
  let w₀ := ballSincGroundMode R₀; have hw₀_smooth := contDiff_ballSincGroundMode R₀
  have hbnd : IsBounded (ballOpens3 R₀ : Set Vec3) := by
    rw [coe_ballOpens3]; exact Metric.isBounded_ball
  obtain ⟨u₁, hu₁_ae, hu₁_eig⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume) (Omega := ballOpens3 R₀) hbnd
    (hw₀_smooth.of_le (by norm_num)).contDiffOn hw₀_smooth.continuous.continuousOn
    (fun x hx ↦ by
      rw [coe_ballOpens3, frontier_ball (0 : Vec3) hR₀.ne'] at hx
      exact ballSincGroundMode_eq_zero_of_mem_sphere hR₀ hx)
    (fun x (_ : x ∈ (ballOpens3 R₀ : Set Vec3)) ↦ by
      have h := congrArg Neg.neg (laplacian_ballSincGroundMode hR₀.ne' x); rw [neg_neg] at h
      change Δ w₀ x = -((Real.pi / R₀) ^ 2) * w₀ x; linarith)
  refine ⟨u₁, fun hzero ↦ ?_, hu₁_ae, hu₁_eig⟩
  have h0 : w₀ 0 = 0 := Measure.eqOn_open_of_ae_eq
    (hu₁_ae.symm.trans (by rw [hzero]; exact value_zero_ae_eq_ball R₀))
    (ballOpens3 R₀).isOpen hw₀_smooth.continuous.continuousOn continuousOn_const
    ((mem_ballOpens3_iff_bs R₀ 0).2 (by simpa using hR₀))
  simp [w₀, ballSincGroundMode_zero] at h0
/-- $(\pi / R_0)^2$ is a Dirichlet eigenvalue of $-\Delta$ on `ballOpens3 R₀`. -/
theorem isDirichletEigenvalue_ball_pi_div {R₀ : ℝ} (hR₀ : 0 < R₀) :
    IsDirichletEigenvalue volume (ballOpens3 R₀) (fun _ ↦ 1) 0 0 ((Real.pi / R₀) ^ 2) := by
  obtain ⟨u₁, h1, -, h2⟩ := exists_ballGroundState_weakEigenfunction hR₀
  rw [isDirichletEigenvalue_iff]; exact ⟨u₁, h1, h2⟩

private theorem norm_add3_sq_le_vec3 (a b c : Vec3) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
private theorem integrableOn_lp_sub_norm_sq_ball {E : Type*} [NormedAddCommGroup E] (R₀ : ℝ)
    (f g : Lp E 2 (volume.restrict (ballOpens3 R₀ : Set Vec3))) :
    IntegrableOn (fun y ↦ ‖f y - g y‖ ^ 2) (ballOpens3 R₀ : Set Vec3) volume := by
  refine ((Lp.memLp (f - g)).norm.integrable_sq : IntegrableOn _ _ volume).congr ?_
  filter_upwards [Lp.coeFn_sub f g] with y hy; rw [hy, Pi.sub_apply]
private theorem setIntegral_ball_lp_sub_sq_le_vec3 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R₀ r : ℝ}
    (hB_sub : Metric.ball (0 : Vec3) r ⊆ (ballOpens3 R₀ : Set Vec3))
    (f g : Lp E 2 (volume.restrict (ballOpens3 R₀ : Set Vec3))) :
    ∫ y in Metric.ball (0 : Vec3) r, ‖f y - g y‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
  refine (setIntegral_mono_set (integrableOn_lp_sub_norm_sq_ball R₀ f g)
    (ae_of_all _ fun _ ↦ sq_nonneg _) hB_sub.eventuallySubset).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with y hy; rw [hy, Pi.sub_apply, real_inner_self_eq_norm_sq]
private theorem integrableOn_picone_res_testFunction_ball {R₀ : ℝ} {w₀ : Vec3 → ℝ}
    (hw₀_smooth : ContDiff ℝ ∞ w₀) (hw₀_pos : ∀ x ∈ ballOpens3 R₀, 0 < w₀ x)
    (φ : 𝓓(ballOpens3 R₀, ℝ)) :
    IntegrableOn (fun y ↦ ‖∇ (φ : Vec3 → ℝ) y - ((φ : Vec3 → ℝ) y / w₀ y) • ∇ w₀ y‖ ^ 2)
      (ballOpens3 R₀ : Set Vec3) volume := by
  let K := tsupport (φ : Vec3 → ℝ)
  let f : Vec3 → ℝ := fun y ↦ ‖∇ (φ : Vec3 → ℝ) y - ((φ : Vec3 → ℝ) y / w₀ y) • ∇ w₀ y‖ ^ 2
  have hcont : ContinuousOn f (ballOpens3 R₀ : Set Vec3) :=
    ((φ.contDiff.gradient_right (m := 1) (by simp)).continuous.continuousOn.sub
      ((φ.contDiff.continuous.continuousOn.div hw₀_smooth.continuous.continuousOn
        fun y hy ↦ (hw₀_pos y hy).ne').smul
        (hw₀_smooth.gradient_right (m := 1) (by simp)).continuous.continuousOn)).norm.pow 2
  have hK := (hcont.mono φ.tsupport_subset).integrableOn_compact (μ := volume)
    φ.hasCompactSupport.isCompact
  have hdiff : IntegrableOn f ((ballOpens3 R₀ : Set Vec3) \ K) volume :=
    (integrableOn_zero : IntegrableOn (fun _ : Vec3 ↦ (0 : ℝ)) _ volume).congr_fun
      (fun _ hy ↦ by simp [f, image_eq_zero_of_notMem_tsupport hy.2,
        gradient_of_notMem_tsupport hy.2])
      ((ballOpens3 R₀).isOpen.measurableSet.diff (isClosed_tsupport _).measurableSet)
  classical
  exact (hK.union hdiff).mono_set fun y hy ↦ if h : y ∈ K then Or.inl h else Or.inr ⟨hy, h⟩
private theorem hasFDerivAt_inv_comp_vec3 {w : Vec3 → ℝ} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) (hwx : w x ≠ 0) :
    HasFDerivAt (fun y ↦ (w y)⁻¹) (-(w x ^ 2)⁻¹ • fderiv ℝ w x) x :=
  ((hasFDerivAt_inv hwx).comp x hw.hasFDerivAt).congr_fderiv (by
    ext v; rw [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_comm])
private theorem picone_res_integral_ball_le_vec3 {R₀ r m M : ℝ}
    (hr0 : 0 < r) (hrR₀ : r < R₀) (hm_pos : 0 < m)
    {w₀ : Vec3 → ℝ} (hw₀_smooth : ContDiff ℝ ∞ w₀) (hw₀_pos : ∀ x ∈ ballOpens3 R₀, 0 < w₀ x)
    (u : W1p0 volume (ballOpens3 R₀) 2) (Psi : Vec3 → ℝ)
    (hres_int : IntegrableOn (fun y ↦ ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2)
      (Metric.ball (0 : Vec3) r) volume)
    (huPsi : W1p.value (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi)
    (hgrad_ae :
      W1p.gradient (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] ∇ Psi)
    (hw₀_ge : ∀ y ∈ Metric.ball (0 : Vec3) r, m ≤ w₀ y)
    (hgradw₀_le : ∀ y ∈ Metric.ball (0 : Vec3) r, ‖∇ w₀ y‖ ≤ M)
    (φ : 𝓓(ballOpens3 R₀, ℝ)) :
    ∫ y in Metric.ball (0 : Vec3) r, ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2 ≤
      3 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ) -
          W1p.gradient (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 +
      3 * (∫ y in ballOpens3 R₀, ‖∇ (φ : Vec3 → ℝ) y -
          ((φ : Vec3 → ℝ) y / w₀ y) • ∇ w₀ y‖ ^ 2) +
      3 * (M / m) ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ) -
          W1p.value (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 := by
  let uφ := W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 φ
  let B := Metric.ball (0 : Vec3) r
  have hB_sub : B ⊆ (ballOpens3 R₀ : Set Vec3) := by
    rw [coe_ballOpens3]; exact Metric.ball_subset_ball hrR₀.le
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hgradw₀_le 0 (Metric.mem_ball_self hr0))
  let f1 := fun y ↦ ‖W1p.gradient uφ y - W1p.gradient (u : W1p volume (ballOpens3 R₀) 2) y‖ ^ 2
  let f2 := fun y ↦ ‖∇ (φ : Vec3 → ℝ) y - ((φ : Vec3 → ℝ) y / w₀ y) • ∇ w₀ y‖ ^ 2
  let f3 := fun y ↦ ‖W1p.value uφ y - W1p.value (u : W1p volume (ballOpens3 R₀) 2) y‖ ^ 2
  have hf1_int := (integrableOn_lp_sub_norm_sq_ball R₀ (W1p.gradient uφ)
    (W1p.gradient (u : W1p volume (ballOpens3 R₀) 2))).mono_set hB_sub
  have hf2_int := integrableOn_picone_res_testFunction_ball hw₀_smooth hw₀_pos φ
  have hf3_int := (integrableOn_lp_sub_norm_sq_ball R₀ (W1p.value uφ)
    (W1p.value (u : W1p volume (ballOpens3 R₀) 2))).mono_set hB_sub
  have hae_bound : ∀ᵐ y ∂volume.restrict B,
      ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2 ≤ 3 * f1 y + 3 * f2 y + 3 * (M / m) ^ 2 * f3 y := by
    have hmono := ae_mono (Measure.restrict_mono (μ := volume) hB_sub le_rfl)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, huPsi.filter_mono hmono,
      hgrad_ae.filter_mono hmono, (W1p.value_ofTestFunctionₗ_ae (p := 2) φ).filter_mono hmono,
      (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono hmono]
      with y hyB hyPsi hygPsi hyφ hygφ
    have hsplit : ∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y =
        (∇ Psi y - ∇ (φ : Vec3 → ℝ) y) +
        (∇ (φ : Vec3 → ℝ) y - ((φ : Vec3 → ℝ) y / w₀ y) • ∇ w₀ y) +
        ((((φ : Vec3 → ℝ) y - Psi y) / w₀ y) • ∇ w₀ y) := by rw [sub_div, sub_smul]; abel
    have hterm1 : ‖∇ Psi y - ∇ (φ : Vec3 → ℝ) y‖ ^ 2 = f1 y := by
      dsimp only [f1]; rw [W1p.gradient_ofTestFunctionₗ, hygφ, hygPsi, norm_sub_rev]
    have hterm3 : ‖(((φ : Vec3 → ℝ) y - Psi y) / w₀ y) • ∇ w₀ y‖ ^ 2 ≤ (M / m) ^ 2 * f3 y := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hw₀_pos y (hB_sub hyB))]
      have hle : |(φ : Vec3 → ℝ) y - Psi y| / w₀ y * ‖∇ w₀ y‖ ≤
          (M / m) * ‖W1p.value uφ y - W1p.value (u : W1p volume (ballOpens3 R₀) 2) y‖ := by
        rw [hyφ, hyPsi, Real.norm_eq_abs]
        have hwy_pos : 0 < w₀ y := hw₀_pos y (hB_sub hyB)
        have hinv : (w₀ y)⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos (hw₀_ge y hyB)
        have hg_le := hgradw₀_le y hyB
        calc |(φ : Vec3 → ℝ) y - Psi y| / w₀ y * ‖∇ w₀ y‖
            = (‖∇ w₀ y‖ * (w₀ y)⁻¹) * |(φ : Vec3 → ℝ) y - Psi y| := by ring
          _ ≤ (M * m⁻¹) * |(φ : Vec3 → ℝ) y - Psi y| := by gcongr
          _ = (M / m) * |(φ : Vec3 → ℝ) y - Psi y| := by ring
      have hnn : 0 ≤ |(φ : Vec3 → ℝ) y - Psi y| / w₀ y * ‖∇ w₀ y‖ := by
        have := hw₀_pos y (hB_sub hyB); positivity
      calc _ ≤ ((M / m) * ‖W1p.value uφ y - W1p.value (u : W1p volume (ballOpens3 R₀) 2) y‖) ^ 2 :=
            pow_le_pow_left₀ hnn hle 2
        _ = (M / m) ^ 2 * f3 y := by dsimp only [f3]; rw [mul_pow]
    calc _ ≤ 3 * ‖∇ Psi y - ∇ (φ : Vec3 → ℝ) y‖ ^ 2 + 3 * f2 y +
            3 * ‖(((φ : Vec3 → ℝ) y - Psi y) / w₀ y) • ∇ w₀ y‖ ^ 2 :=
          hsplit ▸ norm_add3_sq_le_vec3 _ _ _
      _ ≤ 3 * f1 y + 3 * f2 y + 3 * (M / m) ^ 2 * f3 y := by rw [hterm1]; nlinarith
  have hint_mono := integral_mono_ae hres_int
    (((hf1_int.const_mul 3).add ((hf2_int.mono_set hB_sub).const_mul 3)).add
      (hf3_int.const_mul (3 * (M / m) ^ 2))) hae_bound
  have hint_split : ∫ y in B, 3 * f1 y + 3 * f2 y + 3 * (M / m) ^ 2 * f3 y =
      3 * (∫ y in B, f1 y) + 3 * (∫ y in B, f2 y) + 3 * (M / m) ^ 2 * (∫ y in B, f3 y) := by
    have h12 := integral_add (hf1_int.const_mul 3) ((hf2_int.mono_set hB_sub).const_mul 3)
    have h123 := integral_add ((hf1_int.const_mul 3).add ((hf2_int.mono_set hB_sub).const_mul 3))
      (hf3_int.const_mul (3 * (M / m) ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at h12 h123; rw [h123, h12]
  have hB_D1 := setIntegral_ball_lp_sub_sq_le_vec3 hB_sub
    (W1p.gradient uφ) (W1p.gradient (u : W1p volume (ballOpens3 R₀) 2))
  have hB_D2 : ∫ y in B, f2 y ≤ ∫ y in ballOpens3 R₀, f2 y :=
    setIntegral_mono_set hf2_int (ae_of_all _ fun _ ↦ sq_nonneg _) hB_sub.eventuallySubset
  have hB_D3 := setIntegral_ball_lp_sub_sq_le_vec3 hB_sub
    (W1p.value uφ) (W1p.value (u : W1p volume (ballOpens3 R₀) 2))
  exact (hint_mono.trans_eq hint_split).trans (by gcongr)
private theorem eq_mul_of_picone_res_ball_eq_zero_vec3 {R₀ r : ℝ} (hrR₀ : r < R₀)
    {w₀ : Vec3 → ℝ} (hw₀_smooth : ContDiff ℝ ∞ w₀)
    (hw₀_pos : ∀ x ∈ ballOpens3 R₀, 0 < w₀ x) (hw₀0 : w₀ 0 = 1)
    {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ ∞ Psi (ballOpens3 R₀))
    (hres_cont : ContinuousOn (fun y ↦ ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2)
      (Metric.ball (0 : Vec3) r))
    (hres_int : IntegrableOn (fun y ↦ ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2)
      (Metric.ball (0 : Vec3) r) volume)
    (hI_zero : ∫ y in Metric.ball (0 : Vec3) r, ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2 = 0) :
    ∀ y ∈ Metric.ball (0 : Vec3) r, Psi y = Psi 0 * w₀ y := by
  have hB_sub : Metric.ball (0 : Vec3) r ⊆ (ballOpens3 R₀ : Set Vec3) := by
    rw [coe_ballOpens3]; exact Metric.ball_subset_ball hrR₀.le
  have hpt_zero : ∀ y ∈ Metric.ball (0 : Vec3) r,
      ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2 = 0 := fun y hy ↦ Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hres_int).1 hI_zero)
    Metric.isOpen_ball hres_cont continuousOn_const hy
  have hq0 : ∀ y ∈ Metric.ball (0 : Vec3) r,
      HasFDerivAt (fun z ↦ Psi z / w₀ z) (0 : Vec3 →L[ℝ] ℝ) y := fun y hy ↦ by
    have hgrad_eq : ∇ Psi y = (Psi y / w₀ y) • ∇ w₀ y := by
      have h := hpt_zero y hy; simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h; exact h
    have hPsiy := (hPsi.differentiableOn (by simp)).differentiableAt
      ((ballOpens3 R₀).isOpen.mem_nhds (hB_sub hy))
    have hq : HasFDerivAt (fun z ↦ Psi z / w₀ z)
        (Psi y • (-(w₀ y ^ 2)⁻¹ • fderiv ℝ w₀ y) + (w₀ y)⁻¹ • fderiv ℝ Psi y) y := by
      simpa only [div_eq_mul_inv] using hPsiy.hasFDerivAt.fun_mul
        (hasFDerivAt_inv_comp_vec3 (hw₀_smooth.differentiable (by simp) y)
          (hw₀_pos y (hB_sub hy)).ne')
    have hzero : Psi y • (-(w₀ y ^ 2)⁻¹ • fderiv ℝ w₀ y) + (w₀ y)⁻¹ • fderiv ℝ Psi y =
        (0 : Vec3 →L[ℝ] ℝ) := by
      ext v; simp only [zero_apply, add_apply, smul_apply, smul_eq_mul]
      rw [← inner_gradient_left (f := Psi), ← inner_gradient_left (f := w₀), hgrad_eq,
        inner_smul_left, conj_trivial]
      have hw₀y_ne : w₀ y ≠ 0 := (hw₀_pos y (hB_sub hy)).ne'; field_simp; ring
    rwa [hzero] at hq
  intro y hy; let g : ℝ → ℝ := fun t ↦ Psi (t • y) / w₀ (t • y)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • y ∈ Metric.ball (0 : Vec3) r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt (by simpa using hy)
  have hg_fderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) t := fun t ht ↦ by
    have hd := (hq0 (t • y) (hseg t ht)).comp t ((hasFDerivAt_id t).smul_const y)
    rwa [ContinuousLinearMap.zero_comp] at hd
  have hg_eq : g 1 = g 0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hg_fderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hg_fderiv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffWithinAt_convex
      (convex_Icc 0 1) (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num⟩) (subset_closure ht)))
    (by simp : (1 : ℝ) ∈ Set.Icc 0 1) (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
  have hg0 : g 0 = Psi 0 := by dsimp only [g]; rw [zero_smul]; simp [hw₀0]
  rw [show g 1 = Psi y / w₀ y by simp [g], hg0] at hg_eq
  exact (div_eq_iff (hw₀_pos y (hB_sub hy)).ne').1 hg_eq
private theorem groundState_ball_eq_on_ball {R₀ : ℝ}
    {w₀ : Vec3 → ℝ} (hw₀_smooth : ContDiff ℝ ∞ w₀)
    (hw₀_pos : ∀ x ∈ ballOpens3 R₀, 0 < w₀ x) (hw₀0 : w₀ 0 = 1)
    (u : W1p0 volume (ballOpens3 R₀) 2) (Psi : Vec3 → ℝ)
    (hPsi : ContDiffOn ℝ ∞ Psi (ballOpens3 R₀))
    (huPsi : W1p.value (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi)
    (φ : ℕ → 𝓓(ballOpens3 R₀, ℝ))
    (hφ_tend : Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 (φ n)) atTop
      (𝓝 (u : W1p volume (ballOpens3 R₀) 2)))
    (htend_res : Tendsto (fun n ↦ ∫ x in ballOpens3 R₀,
      ‖∇ (φ n : Vec3 → ℝ) x - ((φ n : Vec3 → ℝ) x / w₀ x) • ∇ w₀ x‖ ^ 2) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hrR₀ : r < R₀) :
    ∀ y ∈ Metric.ball (0 : Vec3) r, Psi y = Psi 0 * w₀ y := by
  have hgrad_ae :
      W1p.gradient (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] ∇ Psi :=
    (((W1p.hasWeakFDerivOn _).congr_ae huPsi).ae_eq
      (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (hPsi.of_le (by decide)))).mono
      fun _ hx ↦ innerSL_inj.mp hx
  let B : Set Vec3 := Metric.ball 0 r
  have hB_sub : B ⊆ (ballOpens3 R₀ : Set Vec3) := by
    rw [coe_ballOpens3]; exact Metric.ball_subset_ball hrR₀.le
  have hCB_sub : Metric.closedBall (0 : Vec3) r ⊆ (ballOpens3 R₀ : Set Vec3) := by
    rw [coe_ballOpens3]; exact Metric.closedBall_subset_ball hrR₀
  have hCB_ne : (Metric.closedBall (0 : Vec3) r).Nonempty := ⟨0, Metric.mem_closedBall_self hr0.le⟩
  obtain ⟨x_min, hx_min, hmin⟩ := (isCompact_closedBall (0 : Vec3) r).exists_isMinOn
    hCB_ne hw₀_smooth.continuous.continuousOn
  have hm_pos : 0 < w₀ x_min := hw₀_pos x_min (hCB_sub hx_min)
  obtain ⟨x_max, _, hmax⟩ := (isCompact_closedBall (0 : Vec3) r).exists_isMaxOn
    hCB_ne (hw₀_smooth.gradient_right (m := 1) (by simp)).continuous.norm.continuousOn
  let res : Vec3 → ℝ := fun y ↦ ‖∇ Psi y - (Psi y / w₀ y) • ∇ w₀ y‖ ^ 2
  have hres_cont_on : ∀ S ⊆ (ballOpens3 R₀ : Set Vec3), ContinuousOn res S :=
    fun S hS ↦ ((((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp_continuousOn
      (hPsi.fderiv_of_isOpen (ballOpens3 R₀).isOpen (m := 1) (by simp)).continuousOn).mono hS).sub
      (((hPsi.continuousOn.mono hS).div (hw₀_smooth.continuous.continuousOn.mono hS)
        fun y hy ↦ (hw₀_pos y (hS hy)).ne').smul
        ((hw₀_smooth.gradient_right (m := 1) (by simp)).continuous.continuousOn.mono
          hS))).norm.pow 2
  have hres_int : IntegrableOn res B volume := ((hres_cont_on _ hCB_sub).integrableOn_compact
    (μ := volume) (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  have htend_val : Tendsto (fun n ↦
      ‖W1p.value (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 (φ n)) -
      W1p.value (u : W1p volume (ballOpens3 R₀) 2)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((continuous_w1p_value_ball R₀).tendsto _).comp hφ_tend)
  have htend_grad : Tendsto (fun n ↦
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 (φ n)) -
      W1p.gradient (u : W1p volume (ballOpens3 R₀) 2)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((continuous_w1p_gradient_ball R₀).tendsto _).comp hφ_tend)
  have hRHS_tend : Tendsto (fun n ↦
      3 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 (φ n)) -
        W1p.gradient (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 +
      3 * (∫ y in ballOpens3 R₀, ‖∇ (φ n : Vec3 → ℝ) y -
        ((φ n : Vec3 → ℝ) y / w₀ y) • ∇ w₀ y‖ ^ 2) +
      3 * (‖∇ w₀ x_max‖ / w₀ x_min) ^ 2 *
        ‖W1p.value (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 (φ n)) -
          W1p.value (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2) atTop (𝓝 0) := by
    have h123 := (((tendsto_const_nhds (x := (3 : ℝ))).mul (htend_grad.pow 2)).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul htend_res)).add
      ((tendsto_const_nhds (x := 3 * (‖∇ w₀ x_max‖ / w₀ x_min) ^ 2)).mul (htend_val.pow 2))
    convert h123 using 2; ring
  have hI_zero : ∫ y in B, res y = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hRHS_tend fun n ↦
      picone_res_integral_ball_le_vec3 hr0 hrR₀ hm_pos hw₀_smooth hw₀_pos u Psi hres_int
        huPsi hgrad_ae (fun y hy ↦ hmin (Metric.ball_subset_closedBall hy))
        (fun y hy ↦ hmax (Metric.ball_subset_closedBall hy)) (φ n))
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  exact eq_mul_of_picone_res_ball_eq_zero_vec3 hrR₀ hw₀_smooth hw₀_pos hw₀0 hPsi
    (hres_cont_on B hB_sub) hres_int hI_zero
private theorem exists_testFunction_tendsto_w1p0_ball {R₀ : ℝ}
    (u : W1p0 volume (ballOpens3 R₀) 2) :
    ∃ φ : ℕ → 𝓓(ballOpens3 R₀, ℝ),
      Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 (φ n)) atTop
        (𝓝 (u : W1p volume (ballOpens3 R₀) 2)) := by
  have hex : ∀ n : ℕ, ∃ w ∈ Set.range (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2),
      dist w (u : W1p volume (ballOpens3 R₀) 2) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hmem_clos : (u : W1p volume (ballOpens3 R₀) 2) ∈
        closure (Set.range (W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2)) := by
      rw [← coe_w1p0Submodule]; exact u.2
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.1 hmem_clos
      (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact ⟨w, hw, by rwa [dist_comm]⟩
  choose w hw_mem hw_dist using hex; choose φ hφ using hw_mem
  refine ⟨φ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn ↦ (hφ n) ▸ (hw_dist n).trans_le (le_trans (Nat.one_div_le_one_div hn) hN.le)⟩
private theorem tendsto_picone_res_zero_ball {R₀ : ℝ} (hR₀ : 0 < R₀)
    (u : W1p0 volume (ballOpens3 R₀) 2) (heig : ∀ v : W1p0 volume (ballOpens3 R₀) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (ballOpens3 R₀) 2)
        (v : W1p volume (ballOpens3 R₀) 2) =
        (Real.pi / R₀) ^ 2 *
          ⟪W1p.value (u : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ)
    (φ : ℕ → 𝓓(ballOpens3 R₀, ℝ))
    (hφ_tend : Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume (ballOpens3 R₀) 2 (φ n)) atTop
      (𝓝 (u : W1p volume (ballOpens3 R₀) 2))) :
    Tendsto (fun n ↦ ∫ x in ballOpens3 R₀,
      ‖∇ (φ n : Vec3 → ℝ) x -
        ((φ n : Vec3 → ℝ) x / ballSincGroundMode R₀ x) •
          ∇ (ballSincGroundMode R₀) x‖ ^ 2) atTop (𝓝 0) := by
  have hnorm_eq : ‖W1p.gradient (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 -
      (Real.pi / R₀) ^ 2 * ‖W1p.value (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 = 0 := by
    rw [← energyFormH1_one_zero_zero_eq_norm_sq_ball, heig u, real_inner_self_eq_norm_sq, sub_self]
  have hlim : Tendsto (fun w : W1p volume (ballOpens3 R₀) 2 ↦
      ‖W1p.gradient w‖ ^ 2 - (Real.pi / R₀) ^ 2 * ‖W1p.value w‖ ^ 2)
      (𝓝 (u : W1p volume (ballOpens3 R₀) 2))
      (𝓝 (‖W1p.gradient (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2 -
        (Real.pi / R₀) ^ 2 * ‖W1p.value (u : W1p volume (ballOpens3 R₀) 2)‖ ^ 2)) :=
    (((continuous_w1p_gradient_ball R₀).norm.pow 2).sub
      (continuous_const.mul ((continuous_w1p_value_ball R₀).norm.pow 2))).tendsto _
  rw [hnorm_eq] at hlim
  exact (hlim.comp hφ_tend).congr fun n ↦ by
    rw [Function.comp_apply, testFunction_norm_gradient_sq_ball, testFunction_value_sq_ball,
      picone_ball_testFunction_identity hR₀ (φ n)]

/-- **Characterization of ground-state eigenfunctions on $B_0$ via Picone's identity:** every
smooth Dirichlet eigenfunction $\Psi$ on `ballOpens3 R₀` with eigenvalue $(\pi / R_0)^2$ satisfies
$\Psi(x) = \Psi(0)\,\mathrm{sinc}((\pi / R_0) \|x\|)$ for all $x \in B_0$. -/
theorem groundState_ball_eq_smul_ballSincGroundMode {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : W1p0 volume (ballOpens3 R₀) 2} {Psi : Vec3 → ℝ}
    (hPsi : ContDiffOn ℝ ∞ Psi (ballOpens3 R₀))
    (huPsi : W1p.value (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi)
    (heig : ∀ v : W1p0 volume (ballOpens3 R₀) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (ballOpens3 R₀) 2)
        (v : W1p volume (ballOpens3 R₀) 2) =
        (Real.pi / R₀) ^ 2 *
          ⟪W1p.value (u : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) :
    ∀ x ∈ ballOpens3 R₀, Psi x = Psi 0 * ballSincGroundMode R₀ x := by
  obtain ⟨φ, hφ_tend⟩ := exists_testFunction_tendsto_w1p0_ball u
  have htend_res := tendsto_picone_res_zero_ball hR₀ u heig φ hφ_tend
  intro x hx
  have hx_norm : ‖x‖ < R₀ := (mem_ballOpens3_iff_bs R₀ x).1 hx
  exact groundState_ball_eq_on_ball (contDiff_ballSincGroundMode R₀)
    (fun _ hy ↦ ballSincGroundMode_pos hR₀ hy) (ballSincGroundMode_zero R₀) u Psi hPsi huPsi
    φ hφ_tend htend_res (by linarith [norm_nonneg x] : 0 < (‖x‖ + R₀) / 2)
    (by linarith : (‖x‖ + R₀) / 2 < R₀) x
    (by rw [Metric.mem_ball, dist_zero_right]; linarith)

/-- **Simplicity of the first Dirichlet eigenspace on $B_0$:** any two weak eigenfunctions in
$H^1_0(B_0)$ at the ground-state eigenvalue $(\pi / R_0)^2$ are linearly dependent. -/
theorem groundState_ball_eigenspace_simple {R₀ : ℝ} (hR₀ : 0 < R₀)
    (u₁ u₂ : W1p0 volume (ballOpens3 R₀) 2) (hu₁ : u₁ ≠ 0)
    (heig₁ : ∀ v : W1p0 volume (ballOpens3 R₀) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p volume (ballOpens3 R₀) 2)
        (v : W1p volume (ballOpens3 R₀) 2) =
        (Real.pi / R₀) ^ 2 *
          ⟪W1p.value (u₁ : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ)
    (heig₂ : ∀ v : W1p0 volume (ballOpens3 R₀) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u₂ : W1p volume (ballOpens3 R₀) 2)
        (v : W1p volume (ballOpens3 R₀) 2) =
        (Real.pi / R₀) ^ 2 *
          ⟪W1p.value (u₂ : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) :
    ∃ c : ℝ, u₂ = c • u₁ := by
  obtain ⟨Psi₁, hPsi₁, hu₁Psi, -⟩ := exists_contDiffOn_laplacian_eig_vec3 heig₁
  obtain ⟨Psi₂, hPsi₂, hu₂Psi, -⟩ := exists_contDiffOn_laplacian_eig_vec3 heig₂
  have h1 := groundState_ball_eq_smul_ballSincGroundMode hR₀ hPsi₁ hu₁Psi heig₁
  have h2 := groundState_ball_eq_smul_ballSincGroundMode hR₀ hPsi₂ hu₂Psi heig₂
  have hPsi₁0 : Psi₁ 0 ≠ 0 := fun h0 ↦
    hu₁ (eq_zero_of_value_ae_eq_zero_ball hu₁Psi fun x hx ↦ by rw [h1 x hx, h0, zero_mul])
  refine ⟨Psi₂ 0 / Psi₁ 0, ?_⟩; ext1; refine W1p.ext_value (Lp.ext ?_)
  have hcoe : (((Psi₂ 0 / Psi₁ 0) • u₁ : W1p0 volume (ballOpens3 R₀) 2) :
      W1p volume (ballOpens3 R₀) 2) =
      (Psi₂ 0 / Psi₁ 0) • (u₁ : W1p volume (ballOpens3 R₀) 2) := rfl
  have hval : W1p.value ((Psi₂ 0 / Psi₁ 0) • (u₁ : W1p volume (ballOpens3 R₀) 2)) =
      (Psi₂ 0 / Psi₁ 0) • W1p.value (u₁ : W1p volume (ballOpens3 R₀) 2) := by
    simp only [← W1p.valueL_apply, map_smul]
  rw [hcoe, hval]
  filter_upwards [hu₂Psi, hu₁Psi, Lp.coeFn_smul (Psi₂ 0 / Psi₁ 0)
    (W1p.value (u₁ : W1p volume (ballOpens3 R₀) 2)),
    ae_restrict_mem (ballOpens3 R₀).isOpen.measurableSet] with x hx2 hx1 hsmul hx
  have hmul : Psi₂ x = (Psi₂ 0 / Psi₁ 0) * Psi₁ x := by
    rw [h2 x hx, h1 x hx, ← mul_assoc, div_mul_cancel₀ _ hPsi₁0]
  exact Eq.trans hx2 (hmul.trans ((congrArg ((Psi₂ 0 / Psi₁ 0) * ·) hx1).symm.trans hsmul.symm))

/-- **Radiality, nonvanishing, and explicit radial-sine formula for ground-state eigenfunctions on
$B_0$:** every nonzero ground-state eigenfunction $(u, \Psi)$ for $(\pi / R_0)^2$ on
`ballOpens3 R₀` is $O(3)$-invariant, nowhere vanishing on $B_0$, and satisfies
$\Psi(x) = \alpha\,\mathrm{smoothRadialSin3D}(\pi / R_0)(x)$ (hence
$\Psi(x) = \alpha \|x\|^{-1} \sin((\pi / R_0)\|x\|)$ for $x \neq 0$) for some $\alpha \neq 0$. -/
theorem isRadial_ball_groundState {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : W1p0 volume (ballOpens3 R₀) 2} {Psi : Vec3 → ℝ} (hu : u ≠ 0)
    (hPsi : ContDiffOn ℝ ∞ Psi (ballOpens3 R₀))
    (huPsi : W1p.value (u : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi)
    (heig : ∀ v : W1p0 volume (ballOpens3 R₀) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (ballOpens3 R₀) 2)
        (v : W1p volume (ballOpens3 R₀) 2) =
        (Real.pi / R₀) ^ 2 *
          ⟪W1p.value (u : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) :
    (∀ (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3) {x : Vec3}, x ∈ ballOpens3 R₀ → Psi (ρ x) = Psi x) ∧
    (∀ x ∈ ballOpens3 R₀, Psi x ≠ 0) ∧
    ∃ α : ℝ, α ≠ 0 ∧ (∀ x ∈ ballOpens3 R₀, Psi x = α * smoothRadialSin3D (Real.pi / R₀) x) ∧
      (∀ x ∈ ballOpens3 R₀, x ≠ 0 → Psi x = α * radialSinProfile (Real.pi / R₀) ‖x‖) := by
  have hrad := isRadial_ball_of_simple_eigenspace hPsi huPsi heig
    (groundState_ball_eigenspace_simple hR₀)
  have hmul := groundState_ball_eq_smul_ballSincGroundMode hR₀ hPsi huPsi heig
  have hPsi0 : Psi 0 ≠ 0 := fun h0 ↦
    hu (eq_zero_of_value_ae_eq_zero_ball huPsi fun y hy ↦ by rw [hmul y hy, h0, zero_mul])
  refine ⟨hrad.1, fun x hx ↦ ?_, Psi 0 * (R₀ / Real.pi),
    mul_ne_zero hPsi0 (div_ne_zero hR₀.ne' Real.pi_ne_zero), fun x hx ↦ ?_, fun x hx hne ↦ ?_⟩
  · rw [hmul x hx]; exact mul_ne_zero hPsi0 (ballSincGroundMode_pos hR₀ hx).ne'
  · rw [hmul x hx, ballSincGroundMode_eq_mul_smoothRadialSin3D hR₀.ne' x, mul_assoc]
  · rw [hmul x hx, ballSincGroundMode_eq_mul_smoothRadialSin3D hR₀.ne' x,
      smoothRadialSin3D_eq_radialSinProfile_of_ne_zero _ hne, mul_assoc]

/-- **Complete 3D ball Dirichlet spectrum with explicit sinc ground-state identification:**
combines `exists_ballDirichletSpectrum` with $\lambda_0 = \pi / R_0$, $O(3)$ radiality and
strict nonvanishing of $\Psi_0$ throughout $B_0$, the explicit representation
$\Psi_0(x) = \alpha\,\mathrm{smoothRadialSin3D}(\pi / R_0)(x) =
\alpha \|x\|^{-1} \sin((\pi / R_0)\|x\|)$ ($x \neq 0$) with $\alpha \neq 0$, and global
$H^2(B_0)$ Sobolev regularity (`Wkp volume (ballOpens3 R₀) 2 2`). -/
theorem exists_ballDirichletSpectrum_groundState_sinc {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (b : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (ballOpens3 R₀ : Set (EuclideanSpace ℝ (Fin 3))))))
      (lam : ℕ → ℝ) (u : ℕ → W1p0 volume (ballOpens3 R₀) 2) (Psi : ℕ → Vec3 → ℝ),
      lam 0 = Real.pi / R₀ ∧
      0 < lam 0 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ j, W1p.value (u j : W1p volume (ballOpens3 R₀) 2) = b j) ∧
      (∀ (j : ℕ) (v : W1p0 volume (ballOpens3 R₀) 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u j : W1p volume (ballOpens3 R₀) 2)
          (v : W1p volume (ballOpens3 R₀) 2) =
          (lam j) ^ 2 * ⟪W1p.value (u j : W1p volume (ballOpens3 R₀) 2),
            W1p.value (v : W1p volume (ballOpens3 R₀) 2)⟫_ℝ) ∧
      (∀ j, ContDiffOn ℝ ∞ (Psi j) (ballOpens3 R₀)) ∧
      (∀ j, W1p.value (u j : W1p volume (ballOpens3 R₀) 2) =ᵐ[volume.restrict (ballOpens3 R₀)]
        Psi j) ∧
      (∀ j, ∀ x ∈ ballOpens3 R₀, -Δ (Psi j) x = (lam j) ^ 2 * Psi j x) ∧
      (∀ (ρ : Vec3 ≃ₗᵢ[ℝ] Vec3) {x : Vec3}, x ∈ ballOpens3 R₀ → Psi 0 (ρ x) = Psi 0 x) ∧
      (∀ x ∈ ballOpens3 R₀, Psi 0 x ≠ 0) ∧
      (∃ α : ℝ, α ≠ 0 ∧ (∀ x ∈ ballOpens3 R₀, Psi 0 x = α * smoothRadialSin3D (Real.pi / R₀) x) ∧
        (∀ x ∈ ballOpens3 R₀, x ≠ 0 → Psi 0 x = α * radialSinProfile (Real.pi / R₀) ‖x‖)) ∧
      (∃ U₂ : Wkp volume (ballOpens3 R₀) 2 2,
        (Wkp.value 2 U₂ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (ballOpens3 R₀)]
          Psi 0) ∧
      ∀ kappa' : ℝ, IsDirichletEigenvalue volume (ballOpens3 R₀) (fun _ ↦ 1) 0 0 kappa' ↔
        ∃ j, (lam j) ^ 2 = kappa' := by
  refine (exists_ballDirichletSpectrum hR₀).elim fun b h ↦ h.elim fun lam h ↦
    h.elim fun u h ↦ h.elim fun Psi h ↦ ?_
  have hlam0_eq : lam 0 = Real.pi / R₀ := by
    have hle1 : (Real.pi / R₀) ^ 2 ≤ (lam 0) ^ 2 := h.2.2.2.1.2 (picone_ball_poincare_le hR₀)
    obtain ⟨j, hj⟩ := (h.2.2.2.2.2.2.2.2.2 ((Real.pi / R₀) ^ 2)).1
      (isDirichletEigenvalue_ball_pi_div hR₀)
    have h1 := congrArg Real.sqrt (le_antisymm
      (hj ▸ pow_le_pow_left₀ h.1.le (h.2.1 (Nat.zero_le j)) 2) hle1)
    rwa [Real.sqrt_sq h.1.le, Real.sqrt_sq (div_pos Real.pi_pos hR₀).le] at h1
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ by
    have hnorm := b.orthonormal.norm_eq_one 0
    rw [← h.2.2.2.2.1 0, h0, ← W1p0.valueL_apply, map_zero, norm_zero] at hnorm; norm_num at hnorm
  have hground := isRadial_ball_groundState hR₀ hu0_ne (h.2.2.2.2.2.2.1 0) (h.2.2.2.2.2.2.2.1 0)
    (fun v ↦ (h.2.2.2.2.2.1 0 v).trans (by rw [hlam0_eq]))
  have hwkp2 : ∃ U₂ : Wkp volume (ballOpens3 R₀) 2 2,
      (Wkp.value 2 U₂ : Vec3 → ℝ) =ᵐ[volume.restrict (ballOpens3 R₀)] Psi 0 := by
    obtain ⟨α, -, hα_eq, -⟩ := hground.2.2
    have hbnd : IsBounded (ballOpens3 R₀ : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [coe_ballOpens3]; exact Metric.isBounded_ball
    obtain ⟨U₂, hU₂⟩ := exists_wkp_smoothRadialSin3D (Real.pi / R₀) α hbnd 2
    exact ⟨U₂, hU₂.trans ((ae_restrict_iff' (ballOpens3 R₀).isOpen.measurableSet).2
      (ae_of_all _ fun x hx ↦ (hα_eq x hx).symm))⟩
  exact ⟨b, lam, u, Psi, hlam0_eq, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, hground.1, hground.2.1,
    hground.2.2, hwkp2, h.2.2.2.2.2.2.2.2.2⟩

/-! ### 3. Globally Smooth Radial Solution Classes `𝕏^s_E` and `𝕏^s_NS` -/

/-- Globally smooth radial steady Euler generator on $\mathbb{R}^3$. -/
def smoothRadialEulerGen (A : Vec3) (lam : ℝ) : Vec3 → Vec3 :=
  symplecticBeltramiField A lam (smoothRadialSin3D lam)
/-- Definitional unfolding of `smoothRadialEulerGen`. -/
theorem smoothRadialEulerGen_def (A : Vec3) (lam : ℝ) :
    smoothRadialEulerGen A lam = symplecticBeltramiField A lam (smoothRadialSin3D lam) := by rfl
@[grind =] theorem smoothRadialEulerGen_apply (A : Vec3) (lam : ℝ) (x : Vec3) :
    smoothRadialEulerGen A lam x = symplecticBeltramiField A lam (smoothRadialSin3D lam) x := by
  rfl
/-- Globally smooth radial Navier–Stokes generator on $\mathbb{R} \times \mathbb{R}^3$. -/
def smoothRadialNSGen (ν : ℝ) (A : Vec3) (lam : ℝ) : ℝ × Vec3 → Vec3 :=
  symplecticBeltramiFlow ν lam A (smoothRadialSin3D lam)
/-- Definitional unfolding of `smoothRadialNSGen`. -/
theorem smoothRadialNSGen_def (ν : ℝ) (A : Vec3) (lam : ℝ) :
    smoothRadialNSGen ν A lam = symplecticBeltramiFlow ν lam A (smoothRadialSin3D lam) := by rfl
@[grind =] theorem smoothRadialNSGen_apply (ν : ℝ) (A : Vec3) (lam : ℝ) (p : ℝ × Vec3) :
    smoothRadialNSGen ν A lam p = symplecticBeltramiFlow ν lam A (smoothRadialSin3D lam) p := by
  rfl
/-- Off the origin, `smoothRadialEulerGen A lam` agrees with `radialEulerSinGen A lam`. -/
theorem smoothRadialEulerGen_eq_radialEulerSinGen_of_ne_zero (A : Vec3) (lam : ℝ) {x : Vec3}
    (hx : x ≠ 0) : smoothRadialEulerGen A lam x = radialEulerSinGen A lam x := by
  have hmem : x ∈ puncturedVec3 := (mem_puncturedVec3_iff x).mpr hx
  rw [smoothRadialEulerGen_apply, radialEulerSinGen_apply]
  exact symplecticBeltramiField_congr_nhds A lam
    (Filter.Eventually.mono (isOpen_puncturedVec3.mem_nhds hmem) fun _ hy ↦
      smoothRadialSin3D_eq_radialSinProfile_of_ne_zero lam ((mem_puncturedVec3_iff _).mp hy))
/-- Off the origin, `smoothRadialNSGen ν A lam` agrees with `radialNSSinGen ν A lam`. -/
theorem smoothRadialNSGen_eq_radialNSSinGen_of_ne_zero (ν : ℝ) (A : Vec3) (lam t : ℝ) {x : Vec3}
    (hx : x ≠ 0) : smoothRadialNSGen ν A lam (t, x) = radialNSSinGen ν A lam (t, x) := by
  rw [smoothRadialNSGen_apply, symplecticBeltramiFlow_eq_exp_smul, radialNSSinGen_apply,
    ← smoothRadialEulerGen_apply, smoothRadialEulerGen_eq_radialEulerSinGen_of_ne_zero A lam hx]
/-- One-dimensional linear subspace $X^s_{e\lambda}$ spanned by `smoothRadialEulerGen A lam`. -/
def smoothRadialEulerSubspace (A : Vec3) (lam : ℝ) : Submodule ℝ (Vec3 → Vec3) :=
  Submodule.span ℝ {smoothRadialEulerGen A lam}
/-- Definitional unfolding of `smoothRadialEulerSubspace`. -/
theorem smoothRadialEulerSubspace_def (A : Vec3) (lam : ℝ) :
    smoothRadialEulerSubspace A lam = Submodule.span ℝ {smoothRadialEulerGen A lam} := by rfl
@[grind =] theorem mem_smoothRadialEulerSubspace_iff (A : Vec3) (lam : ℝ) (u : Vec3 → Vec3) :
    u ∈ smoothRadialEulerSubspace A lam ↔ ∃ α : ℝ, u = α • smoothRadialEulerGen A lam := by
  simp only [smoothRadialEulerSubspace_def, Submodule.mem_span_singleton, eq_comm]
/-- One-dimensional linear subspace $X^s_{ns\lambda}$ spanned by `smoothRadialNSGen ν A lam`. -/
def smoothRadialNSSubspace (ν : ℝ) (A : Vec3) (lam : ℝ) : Submodule ℝ (ℝ × Vec3 → Vec3) :=
  Submodule.span ℝ {smoothRadialNSGen ν A lam}
/-- Definitional unfolding of `smoothRadialNSSubspace`. -/
theorem smoothRadialNSSubspace_def (ν : ℝ) (A : Vec3) (lam : ℝ) :
    smoothRadialNSSubspace ν A lam = Submodule.span ℝ {smoothRadialNSGen ν A lam} := by rfl
@[grind =]
theorem mem_smoothRadialNSSubspace_iff (ν : ℝ) (A : Vec3) (lam : ℝ) (u : ℝ × Vec3 → Vec3) :
    u ∈ smoothRadialNSSubspace ν A lam ↔ ∃ α : ℝ, u = α • smoothRadialNSGen ν A lam := by
  simp only [smoothRadialNSSubspace_def, Submodule.mem_span_singleton, eq_comm]
/-- Smooth radial steady Euler solution class $\mathbb{X}^s_E = \bigcup_\lambda X^s_{e\lambda}$. -/
def smoothRadialEulerClass (A : Vec3) : Set (Vec3 → Vec3) :=
  ⋃ lam : ℝ, (smoothRadialEulerSubspace A lam : Set (Vec3 → Vec3))
/-- Definitional unfolding of `smoothRadialEulerClass`. -/
theorem smoothRadialEulerClass_def (A : Vec3) :
    smoothRadialEulerClass A =
      ⋃ lam : ℝ, (smoothRadialEulerSubspace A lam : Set (Vec3 → Vec3)) := by rfl
@[grind =] theorem mem_smoothRadialEulerClass_iff (A : Vec3) (u : Vec3 → Vec3) :
    u ∈ smoothRadialEulerClass A ↔ ∃ lam : ℝ, u ∈ smoothRadialEulerSubspace A lam := by
  rw [smoothRadialEulerClass_def, Set.mem_iUnion]; rfl
/-- Smooth radial Navier–Stokes class $\mathbb{X}^s_{NS} = \bigcup_\lambda X^s_{ns\lambda}$. -/
def smoothRadialNSClass (ν : ℝ) (A : Vec3) : Set (ℝ × Vec3 → Vec3) :=
  ⋃ lam : ℝ, (smoothRadialNSSubspace ν A lam : Set (ℝ × Vec3 → Vec3))
/-- Definitional unfolding of `smoothRadialNSClass`. -/
theorem smoothRadialNSClass_def (ν : ℝ) (A : Vec3) :
    smoothRadialNSClass ν A =
      ⋃ lam : ℝ, (smoothRadialNSSubspace ν A lam : Set (ℝ × Vec3 → Vec3)) := by rfl
@[grind =] theorem mem_smoothRadialNSClass_iff (ν : ℝ) (A : Vec3) (u : ℝ × Vec3 → Vec3) :
    u ∈ smoothRadialNSClass ν A ↔ ∃ lam : ℝ, u ∈ smoothRadialNSSubspace ν A lam := by
  rw [smoothRadialNSClass_def, Set.mem_iUnion]; rfl
/-- Every smooth radial steady Euler generator is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_smoothRadialEulerGen (A : Vec3) (lam : ℝ) :
    ContDiff ℝ ∞ (smoothRadialEulerGen A lam) := by
  rw [smoothRadialEulerGen_def]
  exact contDiff_symplecticBeltramiField A lam (contDiff_smoothRadialSin3D lam) (by simp)
/-- Every velocity field $u \in \mathbb{X}^s_E$ is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_of_mem_smoothRadialEulerClass {A : Vec3} {u : Vec3 → Vec3}
    (hu : u ∈ smoothRadialEulerClass A) : ContDiff ℝ ∞ u := by
  obtain ⟨lam, hlam⟩ := (mem_smoothRadialEulerClass_iff A u).mp hu
  obtain ⟨α, rfl⟩ := (mem_smoothRadialEulerSubspace_iff A lam u).mp hlam
  exact contDiff_const.smul (contDiff_smoothRadialEulerGen A lam)
/-- **Local Sobolev regularity $\mathbb{X}^s_E \subset H^\infty_{\mathrm{loc}}(\mathbb{R}^3)$:**
every coordinate of $u \in \mathbb{X}^s_E$ lies in $W^{k,2}(V)$ on every bounded open $V$. -/
theorem exists_wkp_of_mem_smoothRadialEulerClass {A : Vec3} {u : Vec3 → Vec3}
    (hu : u ∈ smoothRadialEulerClass A) {V : Opens Vec3} (hV : IsBounded (V : Set Vec3))
    (k : ℕ) (i : Fin 3) :
    ∃ U : Wkp volume V 2 k, (Wkp.value k U : Vec3 → ℝ) =ᵐ[volume.restrict V] fun x ↦ u x i :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k isOpen_univ
    (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
      (contDiff_of_mem_smoothRadialEulerClass hu)).of_le (by simp)).contDiffOn
    hV.isCompact_closure subset_closure (subset_univ _)
/-- Every smooth radial Navier–Stokes generator is globally $C^\infty$ on
$\mathbb{R} \times \mathbb{R}^3$. -/
theorem contDiff_smoothRadialNSGen (ν : ℝ) (A : Vec3) (lam : ℝ) :
    ContDiff ℝ ∞ (smoothRadialNSGen ν A lam) := by
  rw [smoothRadialNSGen_def, symplecticBeltramiFlow_def]
  exact ((contDiff_const.mul contDiff_fst).exp).smul
    ((contDiff_smoothRadialEulerGen A lam).comp contDiff_snd)
/-- Every spatial slice $x \mapsto u(t, x)$ of $u \in \mathbb{X}^s_{NS}$ is globally $C^\infty$. -/
theorem contDiff_slice_of_mem_smoothRadialNSClass {ν : ℝ} {A : Vec3} {u : ℝ × Vec3 → Vec3}
    (hu : u ∈ smoothRadialNSClass ν A) (t : ℝ) : ContDiff ℝ ∞ fun x ↦ u (t, x) := by
  obtain ⟨lam, hlam⟩ := (mem_smoothRadialNSClass_iff ν A u).mp hu
  obtain ⟨α, rfl⟩ := (mem_smoothRadialNSSubspace_iff ν A lam u).mp hlam
  exact (contDiff_const.smul (contDiff_smoothRadialNSGen ν A lam)).comp
    (contDiff_const.prodMk contDiff_id)
/-- **Local Sobolev regularity $\mathbb{X}^s_{NS} \subset H^\infty_{\mathrm{loc}}(\mathbb{R}^3)$:**
every coordinate of every slice $x \mapsto u(t, x)$ lies in $W^{k,2}(V)$ on bounded open $V$. -/
theorem exists_wkp_slice_of_mem_smoothRadialNSClass {ν : ℝ} {A : Vec3} {u : ℝ × Vec3 → Vec3}
    (hu : u ∈ smoothRadialNSClass ν A) (t : ℝ) {V : Opens Vec3} (hV : IsBounded (V : Set Vec3))
    (k : ℕ) (i : Fin 3) :
    ∃ U : Wkp volume V 2 k,
      (Wkp.value k U : Vec3 → ℝ) =ᵐ[volume.restrict V] fun x ↦ u (t, x) i :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k isOpen_univ
    (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
      (contDiff_slice_of_mem_smoothRadialNSClass hu t)).of_le (by simp)).contDiffOn
    hV.isCompact_closure subset_closure (subset_univ _)
/-- Every $u \in X^s_{e\lambda}$ solves steady Euler globally on $\mathbb{R}^3$ with pressure
$P(x) = -\frac{1}{2} \|u(x)\|^2$. -/
theorem isSteadyEulerFlow_of_mem_smoothRadialEulerSubspace (A : Vec3) (lam : ℝ)
    {u : Vec3 → Vec3} (hu : u ∈ smoothRadialEulerSubspace A lam) :
    IsSteadyEulerFlow u (symplecticBeltramiPressure u) := by
  obtain ⟨α, rfl⟩ := (mem_smoothRadialEulerSubspace_iff A lam u).mp hu
  let Psi : Vec3 → ℝ := fun y ↦ α * smoothRadialSin3D lam y
  have hHelm : ∀ x : Vec3, -Δ Psi x = lam ^ 2 * Psi x := fun x ↦ by
    dsimp only [Psi]; rw [laplacian_const_mul_bs α ((contDiff_smoothRadialSin3D lam).of_le
      (by simp)) x]; linear_combination α * laplacian_smoothRadialSin3D lam x
  have heq : α • smoothRadialEulerGen A lam = symplecticBeltramiField A lam Psi := by
    ext x i; rw [Pi.smul_apply, smoothRadialEulerGen_apply, ← symplecticBeltramiField_const_mul]
  rw [heq]; exact isSteadyEulerFlow_symplecticBeltramiField A lam
    ((contDiff_const.mul (contDiff_smoothRadialSin3D lam)).of_le (by simp)) hHelm
/-- **Global steady Euler theorem for $\mathbb{X}^s_E$:** every $u \in \mathbb{X}^s_E$ solves
steady Euler globally on $\mathbb{R}^3$. -/
theorem isSteadyEulerFlow_of_mem_smoothRadialEulerClass (A : Vec3) {u : Vec3 → Vec3}
    (hu : u ∈ smoothRadialEulerClass A) : ∃ P : Vec3 → ℝ, IsSteadyEulerFlow u P := by
  obtain ⟨lam, hlam⟩ := (mem_smoothRadialEulerClass_iff A u).mp hu
  exact ⟨_, isSteadyEulerFlow_of_mem_smoothRadialEulerSubspace A lam hlam⟩
/-- Every $u \in X^s_{ns\lambda}$ solves unforced Navier–Stokes globally on
$\mathbb{R} \times \mathbb{R}^3$ with pressure $P(t, x) = -\frac{1}{2} \|u(t, x)\|^2$. -/
theorem isClassicalNavierStokesOn_univ_of_mem_smoothRadialNSSubspace (ν : ℝ) (A : Vec3) (lam : ℝ)
    {u : ℝ × Vec3 → Vec3} (hu : u ∈ smoothRadialNSSubspace ν A lam) :
    IsClassicalNavierStokesOn ν 0 Set.univ Set.univ u (fun p ↦ -(1 / 2 : ℝ) * ‖u p‖ ^ 2) := by
  obtain ⟨α, rfl⟩ := (mem_smoothRadialNSSubspace_iff ν A lam u).mp hu
  let Psi : Vec3 → ℝ := fun y ↦ α * smoothRadialSin3D lam y
  have hHelm : ∀ x ∈ (Set.univ : Set Vec3), -Δ Psi x = lam ^ 2 * Psi x := fun x _ ↦ by
    dsimp only [Psi]; rw [laplacian_const_mul_bs α ((contDiff_smoothRadialSin3D lam).of_le
      (by simp)) x]; linear_combination α * laplacian_smoothRadialSin3D lam x
  have heq : α • smoothRadialNSGen ν A lam = symplecticBeltramiFlow ν lam A Psi := by
    ext ⟨t, x⟩ i; simp only [Pi.smul_apply, smoothRadialNSGen_apply,
      symplecticBeltramiFlow_eq_exp_smul, Psi, symplecticBeltramiField_const_mul, smul_comm α]
  have hPeq : (fun p : ℝ × Vec3 ↦ -(1 / 2 : ℝ) * ‖(α • smoothRadialNSGen ν A lam) p‖ ^ 2) =
      symplecticBeltramiFlowPressure ν lam A Psi := by
    ext p; rw [heq, symplecticBeltramiFlowPressure_apply]
  rw [hPeq, heq]; exact isClassicalNavierStokesOn_symplecticBeltramiFlow isOpen_univ ν lam A
    (((contDiff_const.mul (contDiff_smoothRadialSin3D lam)).of_le (by simp)).contDiffOn) hHelm
/-- **Global Navier–Stokes theorem for $\mathbb{X}^s_{NS}$:** every $u \in \mathbb{X}^s_{NS}$
solves unforced Navier–Stokes globally on $\mathbb{R} \times \mathbb{R}^3$. -/
theorem isClassicalNavierStokesOn_univ_of_mem_smoothRadialNSClass (ν : ℝ) (A : Vec3)
    {u : ℝ × Vec3 → Vec3} (hu : u ∈ smoothRadialNSClass ν A) :
    ∃ P : ℝ × Vec3 → ℝ, IsClassicalNavierStokesOn ν 0 Set.univ Set.univ u P := by
  obtain ⟨lam, hlam⟩ := (mem_smoothRadialNSClass_iff ν A u).mp hu
  exact ⟨_, isClassicalNavierStokesOn_univ_of_mem_smoothRadialNSSubspace ν A lam hlam⟩
private theorem gradient_smoothRadialSin3D (lam : ℝ) (x : Vec3) :
    ∇ (smoothRadialSin3D lam) x =
      (2 * lam ^ 3 * deriv sincEvenSeries (lam ^ 2 * ‖x‖ ^ 2)) • x := by
  let ρ : ℝ → ℝ := fun t ↦ lam * sincEvenSeries (lam ^ 2 * t)
  have hρ_eq : smoothRadialSin3D lam = fun y : Vec3 ↦ ρ (‖y‖ ^ 2) := by ext y; rfl
  have hd_ρ : HasDerivAt ρ (lam * (deriv sincEvenSeries (lam ^ 2 * ‖x‖ ^ 2) * lam ^ 2))
      (‖x‖ ^ 2) :=
    ((contDiff_sincEvenSeries.differentiable (by simp) (lam ^ 2 * ‖x‖ ^ 2)).hasDerivAt.comp
      (‖x‖ ^ 2) (by simpa using (hasDerivAt_id (‖x‖ ^ 2)).const_mul (lam ^ 2))).const_mul lam
  have hfderiv : fderiv ℝ (smoothRadialSin3D lam) x =
      (lam * (deriv sincEvenSeries (lam ^ 2 * ‖x‖ ^ 2) * lam ^ 2)) • (2 • innerSL ℝ x) := by
    rw [hρ_eq]; exact (hd_ρ.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv
  have hdual : (InnerProductSpace.toDual ℝ Vec3).symm (innerSL ℝ x) = x := by
    apply ext_inner_right ℝ; intro v; rw [toDual_symm_apply, innerSL_apply_apply]
  rw [gradient, hfderiv, map_smul, map_nsmul, hdual, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
  congr 1; ring
/-- **Explicit origin evaluation of `smoothRadialEulerGen`:**
$\mathrm{smoothRadialEulerGen}\,A\,\lambda(0) = \left(\frac{2}{3} \lambda^3\right) A$. -/
theorem smoothRadialEulerGen_zero (A : Vec3) (lam : ℝ) :
    smoothRadialEulerGen A lam 0 = ((2 / 3 : ℝ) * lam ^ 3) • A := by
  let f := smoothRadialSin3D lam; have hf_cd : ContDiff ℝ ∞ f := contDiff_smoothRadialSin3D lam
  have hgrad_f : ∀ y : Vec3, spatialGrad f y =
      (2 * lam ^ 3 * deriv sincEvenSeries (lam ^ 2 * ‖y‖ ^ 2)) • y := fun y ↦ by
    rw [spatialGrad_eq_gradient, gradient_smoothRadialSin3D]
  have hop1 : symplecticOp1 A f 0 = 0 := by
    rw [symplecticOp1_def, hgrad_f 0, smul_zero, crossVec3_zero_right]
  let h : Vec3 → ℝ := fun y ↦ 2 * lam ^ 3 * deriv sincEvenSeries (lam ^ 2 * ‖y‖ ^ 2)
  have hh_diff : DifferentiableAt ℝ h 0 := (contDiff_const.mul
    ((contDiff_sincEvenSeries.deriv' (n := ∞)).comp
      (contDiff_const.mul (contDiff_norm_sq ℝ)))).differentiable (by simp) 0
  have hg_eq : (fun y : Vec3 ↦ ⟪A, spatialGrad f y⟫_ℝ) = fun y : Vec3 ↦ h y * ⟪A, y⟫_ℝ := by
    ext y; rw [hgrad_f y, inner_smul_right]
  have hg_fderiv : HasFDerivAt (fun y : Vec3 ↦ h y * ⟪A, y⟫_ℝ) (h 0 • innerSL ℝ A) 0 :=
    (hh_diff.hasFDerivAt.fun_mul (innerSL ℝ A).hasFDerivAt).congr_fderiv (by simp)
  have hgrad_g : spatialGrad (fun y : Vec3 ↦ ⟪A, spatialGrad f y⟫_ℝ) 0 = h 0 • A := by
    have hdual : (InnerProductSpace.toDual ℝ Vec3).symm (innerSL ℝ A) = A := by
      apply ext_inner_right ℝ; intro v; rw [toDual_symm_apply, innerSL_apply_apply]
    rw [spatialGrad_eq_gradient, hg_eq, gradient, hg_fderiv.fderiv, map_smul, hdual]
  have hh0 : h 0 = -(1 / 3 : ℝ) * lam ^ 3 := by
    dsimp only [h]; rw [norm_zero, zero_pow two_ne_zero, mul_zero, deriv_sincEvenSeries_zero]; ring
  have hlap0 : Δ f 0 = -(lam ^ 3) := by
    have hlap := laplacian_smoothRadialSin3D lam 0
    dsimp only [f] at *; rw [smoothRadialSin3D_zero] at hlap; linarith
  rw [smoothRadialEulerGen_apply, symplecticBeltramiField_eq_smul_add, hop1, smul_zero, zero_add,
    symplecticOp2_eq_spatialGrad_sub_laplacian A ((hf_cd.of_le (by simp)).contDiffAt),
    hgrad_g, hh0, hlap0, ← sub_smul]
  congr 1; ring
/-- **Non-triviality of `smoothRadialEulerGen`:** for $A \neq 0$ and $\lambda \neq 0$,
`smoothRadialEulerGen A lam` is nonzero at the origin. -/
theorem exists_smoothRadialEulerGen_ne_zero {A : Vec3} (hA : A ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ x : Vec3, smoothRadialEulerGen A lam x ≠ 0 := by
  refine ⟨0, ?_⟩; rw [smoothRadialEulerGen_zero]
  exact smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hlam)) hA

end Papers.arxiv_2311_18308
end
