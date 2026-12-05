module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03295.Defs
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Weighted Energy Method for 2D Convection-Diffusion Problems in `H¹₀(Ω)`

Establishes weak-solution existence, uniqueness, integration-by-parts identities, and the weighted
energy stability estimate for the singularly perturbed convection-diffusion equation
`L_ε u = -ε Δu - u_y = f` in `H¹₀(Ω)` on any bounded open domain `Ω ⊂ ℝ²`.

## Main declarations

* `setIntegral_mul_value_mul_grad_y_eq_neg_half`: weighted integration by parts
  `∫_Ω ψ w w_y = -1/2 ∫_Ω ψ_y w²` for `w ∈ H¹₀(Ω)`.
* `setIntegral_value_mul_grad_y_eq_zero`: `∫_Ω w w_y = 0` for `w ∈ H¹₀(Ω)`.
* `existsUnique_weakConvectionDiffSolution`: Lax--Milgram existence and uniqueness of the weak
  solution `u^ε ∈ H¹₀(Ω)` for any `ε > 0` and bounded open `Ω ⊂ ℝ²`.
* `convectionDiff_energy_estimate`: master weighted energy bound showing that any `C²(Ω) ∩ C(Ω̄)`
  approximate solution `U₀` vanishing on `∂Ω` satisfies
  `‖u^ε - U₀‖_{L²(Ω)} + √ε ‖u^ε - U₀‖_{H¹(Ω)} ≤ 5 (2 B + 1) ‖f - L_ε U₀‖_{L²(Ω)}`.

## Source correspondence

Formalizes the weak energy framework underlying Theorems `\ref{conver_thm_circle}`
(`Circular_Domain.tex:82-88`), `\ref{conver_thm_ellipse}` (`Elliptical_Domain.tex:102-108`), and
the Appendix convergence theorem (`Appendix.tex:327-380`) of `arXiv:2312.03295`.

-/

public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology Gradient InnerProductSpace Distributions

private noncomputable def projY : E2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (1 : Fin 2)

private lemma projY_apply (x : E2) : projY x = x 1 := rfl

private lemma abs_coord_one_le_norm (x : E2) : |x 1| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)

private lemma norm_single_one : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single, norm_one]

private lemma inner_single_one_eq (g : E2) :
    ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), g⟫_ℝ = g 1 := by
  rw [EuclideanSpace.inner_single_left]
  simp

private lemma single_one_apply (i : Fin 2) :
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) i = if i = 1 then 1 else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma memLp_bdd_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E2} {c : E2 → ℝ} {f : E2 → F} {M : ℝ}
    (hc_meas : AEStronglyMeasurable c μ)
    (hc_bdd : ∀ᵐ x ∂μ, |c x| ≤ M) (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ c x • f x) 2 μ := by
  refine (hf.norm.const_mul M).mono' (hc_meas.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hc_bdd] with x hcx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)

private lemma partialY_eq_gradient_one {u : E2 → ℝ} {x : E2}
    (hu : DifferentiableAt ℝ u x) :
    partialY u x = (∇ u x) 1 := by
  have hpath : HasDerivAt (fun y : ℝ ↦ mkE2 (x 0) y)
      (EuclideanSpace.single (1 : Fin 2) 1) (x 1) := by
    have hfun : (fun y : ℝ ↦ mkE2 (x 0) y) =
        fun y ↦ mkE2 (x 0) 0 + y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext y
      ext i
      fin_cases i <;> simp [mkE2_apply_zero, mkE2_apply_one]
    rw [hfun]
    simpa [one_smul] using ((hasDerivAt_id' (x 1)).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (mkE2 (x 0) 0)
  have hcomp : HasDerivAt (fun y : ℝ ↦ u (mkE2 (x 0) y))
      (fderiv ℝ u x (EuclideanSpace.single (1 : Fin 2) 1)) (x 1) := by
    have hu' : HasFDerivAt u (fderiv ℝ u x) (mkE2 (x 0) (x 1)) := by
      rw [mkE2_eta]; exact hu.hasFDerivAt
    exact hu'.comp_hasDerivAt (x 1) hpath
  rw [partialY_apply, hcomp.deriv, ← inner_single_one_eq, real_inner_comm]
  exact (toDual_symm_apply (y := fderiv ℝ u x) (x := EuclideanSpace.single (1 : Fin 2) 1)).symm

/-- The pointwise energy integrand of `L_ε = -ε Δ - ∂_y` is essentially bounded on any open set. -/
theorem memLp_energyIntegrand_convectionDiff (Ω : Opens E2) (ε : ℝ) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diffMatrix ε x) (convectionDrift x)
        ((0 : E2 → ℝ) x)) ⊤
      (volume.restrict (Ω : Set E2)) := by
  have hconst :
      (fun x : E2 ↦ TauCeti.PDE.energyIntegrand (diffMatrix ε x) (convectionDrift x)
          ((0 : E2 → ℝ) x)) =
        fun _ ↦ TauCeti.PDE.energyIntegrand
          (ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (-EuclideanSpace.single 1 1) 0 := rfl
  rw [hconst]
  exact memLp_top_const _

/-- Integral expansion of the weak bilinear form of `L_ε = -ε Δ - ∂_y`. -/
theorem energyFormH1_convectionDiff_eq_integral (Ω : Opens E2) (ε : ℝ)
    (u v : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0 u v =
      ε * (∫ x in (Ω : Set E2),
          ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ) -
        ∫ x in (Ω : Set E2),
          (TauCeti.W1p.gradient u x) 1 * TauCeti.W1p.value v x := by
  have hint_g : Integrable
      (fun x ↦ ε * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set E2)) :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)).const_mul ε
  have hint_d : Integrable
      (fun x ↦ (TauCeti.W1p.gradient u x) 1 * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set E2)) :=
    (projY.comp_memLp (TauCeti.W1p.gradient u)).integrable_mul
      (Lp.memLp (TauCeti.W1p.value v))
  have hpt : ∀ x,
      TauCeti.PDE.energyIntegrand (diffMatrix ε x) (convectionDrift x) ((0 : E2 → ℝ) x)
        (TauCeti.PDE.jetField u x) (TauCeti.PDE.jetField v x) =
      ε * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ -
        (TauCeti.W1p.gradient u x) 1 * TauCeti.W1p.value v x := by
    intro x
    simp only [Pi.zero_apply, TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
      diffMatrix_apply, convectionDrift_apply, TauCeti.PDE.matrixBilinearForm_apply,
      TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, inner_neg_left, inner_single_one_eq,
      zero_mul, add_zero]
    have hdot : (TauCeti.W1p.gradient v x : E2) ⬝ᵥ (TauCeti.W1p.gradient u x : E2) =
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hdot]
    ring
  rw [TauCeti.PDE.energyFormH1_def]
  simp_rw [hpt]
  rw [integral_sub hint_g hint_d, integral_const_mul]

/-- Expansion of the weak bilinear form of `L_ε = -ε Δ - ∂_y` into its diffusion and drift parts. -/
theorem energyFormH1_convectionDiff_eq (Ω : Opens E2) (ε : ℝ)
    (u v : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0 u v =
      ε * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u v -
        ∫ x in (Ω : Set E2),
          (TauCeti.W1p.gradient u x) 1 * TauCeti.W1p.value v x := by
  rw [energyFormH1_convectionDiff_eq_integral,
    TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, L2.inner_def]

private lemma integrable_mul_value_grad_y {Ω : Opens E2} {ψ : E2 → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set E2), |ψ x| ≤ M)
    (u : TauCeti.W1p volume Ω 2) :
    Integrable
      (fun x ↦ ψ x * TauCeti.W1p.value u x * (TauCeti.W1p.gradient u x) 1)
      (volume.restrict (Ω : Set E2)) := by
  have h1 : MemLp (fun x ↦ ψ x * TauCeti.W1p.value u x) 2 (volume.restrict (Ω : Set E2)) := by
    simpa only [smul_eq_mul] using TauCeti.W1p.memLp_smul_value hψ hM hψM u
  have h2 : MemLp (fun x ↦ (TauCeti.W1p.gradient u x) 1) 2 (volume.restrict (Ω : Set E2)) :=
    projY.comp_memLp (TauCeti.W1p.gradient u)
  exact h1.integrable_mul h2

private lemma integrable_grad_psi_mul_value_sq {Ω : Opens E2} {ψ : E2 → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hgradM : ∀ x ∈ (Ω : Set E2), ‖∇ ψ x‖ ≤ M)
    (u : TauCeti.W1p volume Ω 2) :
    Integrable
      (fun x ↦ (∇ ψ x) 1 * (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set E2)) := by
  have hgrad_cont : Continuous (fun x ↦ (∇ ψ x) 1) :=
    projY.continuous.comp
      ((InnerProductSpace.toDual ℝ E2).symm.continuous.comp
        (hψ.continuous_fderiv (by simp)))
  have hbdd : ∀ᵐ x ∂volume.restrict (Ω : Set E2), |(∇ ψ x) 1| ≤ M := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (abs_coord_one_le_norm (∇ ψ x)).trans (hgradM x hx)
  have hmem : MemLp (fun x ↦ (∇ ψ x) 1 * TauCeti.W1p.value u x) 2
      (volume.restrict (Ω : Set E2)) := by
    simpa only [smul_eq_mul] using
      memLp_bdd_smul hgrad_cont.aestronglyMeasurable hbdd (Lp.memLp (TauCeti.W1p.value u))
  refine (hmem.integrable_mul (Lp.memLp (TauCeti.W1p.value u))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.mul_apply]
  ring

private noncomputable def mulBoundedL2 {μ : Measure E2} {c : E2 → ℝ} {M : ℝ}
    (hc : AEStronglyMeasurable c μ) (hM : 0 ≤ M) (hbdd : ∀ᵐ x ∂μ, |c x| ≤ M) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_bdd_smul hc hbdd (Lp.memLp f)).toLp (fun x ↦ c x • f x)
      map_add' := fun f g ↦ by
        let hf := memLp_bdd_smul hc hbdd (Lp.memLp f)
        let hg := memLp_bdd_smul hc hbdd (Lp.memLp g)
        let hfg := memLp_bdd_smul hc hbdd (Lp.memLp (f + g))
        apply Lp.ext
        filter_upwards [hfg.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add (hf.toLp _) (hg.toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
        simp only [smul_eq_mul]
        ring
      map_smul' := fun r f ↦ by
        let hf := memLp_bdd_smul hc hbdd (Lp.memLp f)
        let hrf := memLp_bdd_smul hc hbdd (Lp.memLp (r • f))
        apply Lp.ext
        filter_upwards [hrf.coeFn_toLp, hf.coeFn_toLp,
          Lp.coeFn_smul r f, Lp.coeFn_smul r (hf.toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]
        simp only [smul_eq_mul]
        ring }
    M fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hf := memLp_bdd_smul hc hbdd (Lp.memLp f)
      have hcongr : eLpNorm (hf.toLp (fun x ↦ c x • f x)) 2 μ =
          eLpNorm (fun x ↦ c x • f x) 2 μ :=
        eLpNorm_congr_ae hf.coeFn_toLp
      have hle : eLpNorm (fun x ↦ c x • f x) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
        calc eLpNorm (fun x ↦ c x • f x) 2 μ
            ≤ eLpNorm (M • (f : E2 → ℝ)) 2 μ :=
              eLpNorm_mono_ae hf.aestronglyMeasurable (by
                filter_upwards [hbdd] with x hbx
                rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_mul, abs_mul, abs_of_nonneg hM]
                exact mul_le_mul_of_nonneg_right hbx (abs_nonneg _))
          _ = ENNReal.ofReal M * eLpNorm f 2 μ := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
      rw [Lp.norm_def, Lp.norm_def, hcongr]
      calc (eLpNorm (fun x ↦ c x • f x) 2 μ).toReal
          ≤ (ENNReal.ofReal M * eLpNorm f 2 μ).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top) hle
        _ = M * (eLpNorm f 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

private lemma mulBoundedL2_apply_ae {μ : Measure E2} {c : E2 → ℝ} {M : ℝ}
    (hc : AEStronglyMeasurable c μ) (hM : 0 ≤ M) (hbdd : ∀ᵐ x ∂μ, |c x| ≤ M)
    (f : Lp ℝ 2 μ) :
    (mulBoundedL2 hc hM hbdd f : E2 → ℝ) =ᵐ[μ] fun x ↦ c x * f x :=
  (memLp_bdd_smul hc hbdd (Lp.memLp f)).coeFn_toLp

private lemma continuous_weighted_grad_y {Ω : Opens E2} {ψ : E2 → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set E2), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set E2), ‖∇ ψ x‖ ≤ M) :
    Continuous (fun u : TauCeti.W1p volume Ω 2 ↦
      ∫ x in (Ω : Set E2), ψ x * TauCeti.W1p.value u x * (TauCeti.W1p.gradient u x) 1) := by
  let L₁ : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E2)) :=
    TauCeti.W1p.valueL.comp (TauCeti.W1p.contDiffSMulL ψ hψ hM hψM hgradM)
  let L₂ : TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E2)) :=
    (projY.compLpL 2 (volume.restrict (Ω : Set E2))).comp TauCeti.W1p.gradientL
  have heq : (fun u : TauCeti.W1p volume Ω 2 ↦
      ∫ x in (Ω : Set E2), ψ x * TauCeti.W1p.value u x * (TauCeti.W1p.gradient u x) 1) =
      fun u ↦ ⟪L₁ u, L₂ u⟫_ℝ := by
    funext u
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have h1 := TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgradM u
    have h2 := projY.coeFn_compLpL (TauCeti.W1p.gradient u)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.contDiffSMulL_apply, TauCeti.W1p.gradientL_apply, hx1, hx2,
      smul_eq_mul, projY_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [heq]
  exact L₁.continuous.inner L₂.continuous

private lemma continuous_weighted_value_sq {Ω : Opens E2} {ψ : E2 → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hM : 0 ≤ M) (hgradM : ∀ x ∈ (Ω : Set E2), ‖∇ ψ x‖ ≤ M) :
    Continuous (fun u : TauCeti.W1p volume Ω 2 ↦
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set E2), (∇ ψ x) 1 * (TauCeti.W1p.value u x) ^ 2) := by
  have hgrad_cont : Continuous (fun x ↦ (∇ ψ x) 1) :=
    projY.continuous.comp
      ((InnerProductSpace.toDual ℝ E2).symm.continuous.comp (hψ.continuous_fderiv (by simp)))
  have hbdd : ∀ᵐ x ∂volume.restrict (Ω : Set E2), |(∇ ψ x) 1| ≤ M := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (abs_coord_one_le_norm (∇ ψ x)).trans (hgradM x hx)
  let mulG := mulBoundedL2 hgrad_cont.aestronglyMeasurable hM hbdd
  have heq : (fun u : TauCeti.W1p volume Ω 2 ↦
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set E2), (∇ ψ x) 1 * (TauCeti.W1p.value u x) ^ 2) =
      fun u ↦ -(1 / 2 : ℝ) * ⟪mulG (TauCeti.W1p.valueL u), TauCeti.W1p.valueL u⟫_ℝ := by
    funext u
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulBoundedL2_apply_ae hgrad_cont.aestronglyMeasurable hM hbdd
      (TauCeti.W1p.value u)] with x hx
    simp only [mulG, TauCeti.W1p.valueL_apply, RCLike.inner_apply, conj_trivial]
    rw [hx]
    ring
  rw [heq]
  exact continuous_const.mul ((mulG.comp TauCeti.W1p.valueL).continuous.inner
    TauCeti.W1p.valueL.continuous)

/-- Weighted integration by parts in `y` for `w ∈ H¹₀(Ω)`:
`∫_Ω ψ w w_y = -1/2 ∫_Ω (∂_y ψ) w²` whenever `ψ ∈ C^∞(ℝ²)` has bounded value and gradient on `Ω`. -/
theorem setIntegral_mul_value_mul_grad_y_eq_neg_half {Ω : Opens E2} {ψ : E2 → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set E2), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set E2), ‖∇ ψ x‖ ≤ M) (w : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set E2),
        ψ x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1 =
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set E2),
        (∇ ψ x) 1 * (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2 := by
  have hclosed : IsClosed {u : TauCeti.W1p volume Ω 2 |
      ∫ x in (Ω : Set E2), ψ x * TauCeti.W1p.value u x * (TauCeti.W1p.gradient u x) 1 =
        -(1 / 2 : ℝ) * ∫ x in (Ω : Set E2), (∇ ψ x) 1 * (TauCeti.W1p.value u x) ^ 2} :=
    isClosed_eq (continuous_weighted_grad_y hψ hM hψM hgradM)
      (continuous_weighted_value_sq hψ hM hgradM)
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) w.2
  let g : E2 → ℝ := fun x ↦ ψ x * φ x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : E2 → ℝ) := φ.contDiff
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hψ.mul hφ_cd
  have hg_supp : HasCompactSupport g := φ.hasCompactSupport.mul_left
  have hg_tsupp : tsupport g ⊆ (Ω : Set E2) :=
    (tsupport_mul_subset_right (f := ψ) (g := (φ : E2 → ℝ))).trans φ.tsupport_subset
  obtain ⟨L, hg_lip⟩ := hg_cd.lipschitzWith_of_hasCompactSupport hg_supp (by simp)
  have hibp := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg (p := 2) (by simp)
    (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) hg_lip hg_supp hg_tsupp
    (EuclideanSpace.single (1 : Fin 2) 1)
  have hval := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
  have hgrad : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x = ∇ (φ : E2 → ℝ) x := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hline : ∀ x,
      lineDeriv ℝ g x (EuclideanSpace.single (1 : Fin 2) 1) =
        (∇ ψ x) 1 * φ x + ψ x * (∇ (φ : E2 → ℝ) x) 1 := by
    intro x
    have hdψ : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
      (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hdφ : HasFDerivAt (φ : E2 → ℝ) (fderiv ℝ (φ : E2 → ℝ) x) x :=
      (hφ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hdg : HasFDerivAt g (ψ x • fderiv ℝ (φ : E2 → ℝ) x + φ x • fderiv ℝ ψ x) x :=
      hdψ.mul hdφ
    rw [hdg.differentiableAt.lineDeriv_eq_fderiv, hdg.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ ψ x (EuclideanSpace.single (1 : Fin 2) 1) = (∇ ψ x) 1 := by
      rw [← inner_single_one_eq, real_inner_comm]
      exact (toDual_symm_apply (y := fderiv ℝ ψ x) (x := EuclideanSpace.single (1 : Fin 2) 1)).symm
    have h2 : fderiv ℝ (φ : E2 → ℝ) x (EuclideanSpace.single (1 : Fin 2) 1) =
        (∇ (φ : E2 → ℝ) x) 1 := by
      rw [← inner_single_one_eq, real_inner_comm]
      exact (toDual_symm_apply (y := fderiv ℝ (φ : E2 → ℝ) x)
        (x := EuclideanSpace.single (1 : Fin 2) 1)).symm
    rw [h1, h2]
    ring
  have hlhs_eq :
      (∫ x in (Ω : Set E2),
          lineDeriv ℝ g x (EuclideanSpace.single (1 : Fin 2) 1) *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) =
        (∫ x in (Ω : Set E2), (∇ ψ x) 1 *
            (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2) +
          (∫ x in (Ω : Set E2), ψ x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x *
            (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) 1) := by
    rw [← integral_add (integrable_grad_psi_mul_value_sq hψ hgradM _)
      (integrable_mul_value_grad_y hψ hM hψM _)]
    refine integral_congr_ae ?_
    filter_upwards [hval, hgrad] with x hxv hxg
    rw [hline x, hxv, hxg]
    ring
  have hrhs_eq :
      (-∫ x in (Ω : Set E2), g x *
          ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x,
            EuclideanSpace.single (1 : Fin 2) 1⟫_ℝ) =
        -(∫ x in (Ω : Set E2), ψ x *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x *
          (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) 1) := by
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hval] with x hxv
    dsimp only [g]
    rw [real_inner_comm, inner_single_one_eq, hxv]
  change (∫ x in (Ω : Set E2), ψ x *
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x *
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) 1) = _
  linarith [hibp, hlhs_eq, hrhs_eq]

/-- Skew-symmetry of the constant convection term on `H¹₀(Ω)`: `∫_Ω w w_y = 0`. -/
theorem setIntegral_value_mul_grad_y_eq_zero {Ω : Opens E2} (w : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set E2),
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1 = 0 := by
  have h := setIntegral_mul_value_mul_grad_y_eq_neg_half (Ω := Ω) (ψ := fun _ ↦ (1 : ℝ)) (M := 1)
    contDiff_const zero_le_one (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [gradient]) w
  simpa [gradient] using h

/-- Coercivity lower bound for the convection-diffusion bilinear form on `H¹₀(Ω)` when `Ω` lies
in a ball `B(0, R₀)`. -/
theorem convectionDiff_coercive_of_subset_ball {Ω : Opens E2} {R₀ ε : ℝ}
    (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (hball : (Ω : Set E2) ⊆ Metric.ball 0 R₀)
    (w : TauCeti.W1p0 volume Ω 2) :
    (ε / ((2 * R₀) ^ 2 + 1)) * ‖w‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
  rw [energyFormH1_convectionDiff_eq]
  have hdrift : ∫ x in (Ω : Set E2),
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1 *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x = 0 := by
    simpa [mul_comm] using setIntegral_value_mul_grad_y_eq_zero w
  rw [hdrift, sub_zero, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
  have hpoinc : ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
      2 * R₀ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball w.2
  have hsq : ‖w‖ ^ 2 = ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
      ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : TauCeti.W1p volume Ω 2)
  have h2R₀ : 0 ≤ 2 * R₀ := by linarith
  have hval_sq : ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      (2 * R₀) ^ 2 * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    have hnonneg : 0 ≤ 2 * R₀ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ :=
      mul_nonneg h2R₀ (norm_nonneg _)
    have h1 := sq_le_sq'
      (by linarith [norm_nonneg (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))]) hpoinc
    linarith [mul_pow (2 * R₀) ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ 2]
  have hden : 0 < (2 * R₀) ^ 2 + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

/-- Existence and uniqueness of the weak `H¹₀(Ω)` solution `u^ε` of `-ε Δu - u_y = f` on any
bounded open domain `Ω ⊂ ℝ²` and `ε > 0`. -/
theorem existsUnique_weakConvectionDiffSolution {Ω : Opens E2} {ε : ℝ}
    (hb : Bornology.IsBounded (Ω : Set E2)) (hε : 0 < ε)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    ∃! u : TauCeti.W1p0 volume Ω 2, IsWeakConvectionDiffSolution Ω ε f u := by
  obtain ⟨R₀, hball⟩ := hb.subset_ball (0 : E2)
  let R₁ : ℝ := max R₀ 0
  have hball' : (Ω : Set E2) ⊆ Metric.ball 0 R₁ :=
    hball.trans (Metric.ball_subset_ball (le_max_left R₀ 0))
  have hC : 0 < ε / ((2 * R₁) ^ 2 + 1) := div_pos hε (by positivity)
  exact TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (memLp_energyIntegrand_convectionDiff Ω ε) hC
    (fun w ↦ convectionDiff_coercive_of_subset_ball (le_max_right R₀ 0) hε hball' w) f

/-! ### Linear Weight Multiplier `ψ(x, y) = B + 1 + y` -/

private noncomputable def linearWeight (B : ℝ) (x : E2) : ℝ :=
  B + 1 + x 1

private lemma contDiff_linearWeight (B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (linearWeight B) :=
  contDiff_const.add projY.contDiff

private lemma gradient_linearWeight (B : ℝ) (x : E2) :
    ∇ (linearWeight B) x = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have hdf : HasFDerivAt (linearWeight B) projY x :=
    (projY.hasFDerivAt (x := x)).const_add (B + 1)
  rw [gradient, hdf.fderiv]
  apply (InnerProductSpace.toDual ℝ E2).injective
  ext v
  simp [InnerProductSpace.toDual_apply_apply, inner_single_one_eq, projY_apply]

private lemma linearWeight_abs_le {Ω : Opens E2} {B : ℝ}
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) :
    ∀ x ∈ (Ω : Set E2), |linearWeight B x| ≤ 2 * B + 1 := by
  intro x hx
  rw [linearWeight, abs_le]
  constructor <;> linarith [(hΩy x hx).1, (hΩy x hx).2]

private lemma linearWeight_grad_le {Ω : Opens E2} {B : ℝ} (hB : 0 < B) :
    ∀ x ∈ (Ω : Set E2), ‖∇ (linearWeight B) x‖ ≤ 2 * B + 1 := by
  intro x _
  rw [gradient_linearWeight B x, norm_single_one]
  linarith

/-- Multiply `w ∈ H¹₀(Ω)` by the smooth weight `ψ(x, y) = B + 1 + y`. -/
noncomputable def mulLinearWeight {Ω : Opens E2} {B : ℝ} (hB : 0 < B)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) (w : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p0 volume Ω 2 :=
  ⟨TauCeti.W1p.contDiffSMul (linearWeight B) (contDiff_linearWeight B) (by linarith)
      (linearWeight_abs_le hΩy) (linearWeight_grad_le hB) (w : TauCeti.W1p volume Ω 2),
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule (contDiff_linearWeight B) (by linarith)
      (linearWeight_abs_le hΩy) (linearWeight_grad_le hB) w.2⟩

private lemma value_mulLinearWeight_ae {Ω : Opens E2} {B : ℝ} (hB : 0 < B)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) (w : TauCeti.W1p0 volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2) x =
        linearWeight B x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x :=
  TauCeti.W1p.value_contDiffSMul_ae (contDiff_linearWeight B) (by linarith)
    (linearWeight_abs_le hΩy) (linearWeight_grad_le hB) (w : TauCeti.W1p volume Ω 2)

private lemma gradient_mulLinearWeight_ae {Ω : Opens E2} {B : ℝ} (hB : 0 < B)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) (w : TauCeti.W1p0 volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      TauCeti.W1p.gradient (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2) x =
        linearWeight B x • TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x +
          TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x • ∇ (linearWeight B) x :=
  TauCeti.W1p.gradient_contDiffSMul_ae (contDiff_linearWeight B) (by linarith)
    (linearWeight_abs_le hΩy) (linearWeight_grad_le hB) (w : TauCeti.W1p volume Ω 2)

private lemma inner_grad_linearWeight_pt (c a : ℝ) (g : E2) :
    ⟪g, c • g + a • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = c * ‖g‖ ^ 2 + a * g 1 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right, real_inner_comm, inner_single_one_eq]

private lemma integrable_linearWeight_mul_norm_grad_sq {Ω : Opens E2} {B : ℝ}
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) (u : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ linearWeight B x * ‖TauCeti.W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set E2)) := by
  have hsq := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  refine (hsq.const_mul (2 * B + 1)).mono'
    ((contDiff_linearWeight B).continuous.aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖TauCeti.W1p.gradient u x‖)]
  exact mul_le_mul_of_nonneg_right (linearWeight_abs_le hΩy x hx) (sq_nonneg _)

private lemma setIntegral_inner_grad_linearWeight_eq {Ω : Opens E2} {B : ℝ}
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B)
    (w : TauCeti.W1p0 volume Ω 2) (v : TauCeti.W1p volume Ω 2)
    (hv_grad : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      TauCeti.W1p.gradient v x =
        linearWeight B x • TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x +
          TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x • ∇ (linearWeight B) x) :
    ∫ x in (Ω : Set E2),
        ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x, TauCeti.W1p.gradient v x⟫_ℝ =
      ∫ x in (Ω : Set E2),
        linearWeight B x * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
  have hint_g1 := integrable_linearWeight_mul_norm_grad_sq hΩy (w : TauCeti.W1p volume Ω 2)
  have hint_g2 : Integrable
      (fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1)
      (volume.restrict (Ω : Set E2)) :=
    (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))).integrable_mul
      (projY.comp_memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)))
  have hcongr : ∫ x in (Ω : Set E2),
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x, TauCeti.W1p.gradient v x⟫_ℝ =
      ∫ x in (Ω : Set E2),
        (linearWeight B x * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x‖ ^ 2 +
          TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
            (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hv_grad] with x hxg
    rw [hxg, gradient_linearWeight B x]
    exact inner_grad_linearWeight_pt (linearWeight B x)
      (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x)
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x)
  rw [hcongr, integral_add hint_g1 hint_g2, setIntegral_value_mul_grad_y_eq_zero w, add_zero]

private lemma setIntegral_grad_y_mul_value_linearWeight_eq {Ω : Opens E2} {B : ℝ} (hB : 0 < B)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B)
    (w : TauCeti.W1p0 volume Ω 2) (v : TauCeti.W1p volume Ω 2)
    (hv_val : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      TauCeti.W1p.value v x = linearWeight B x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) :
    ∫ x in (Ω : Set E2),
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1 * TauCeti.W1p.value v x =
      -(1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  have hcongr :
      ∫ x in (Ω : Set E2),
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1 * TauCeti.W1p.value v x =
        ∫ x in (Ω : Set E2),
          linearWeight B x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
            (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x) 1 := by
    refine integral_congr_ae ?_
    filter_upwards [hv_val] with x hxv
    rw [hxv]
    ring
  rw [hcongr, setIntegral_mul_value_mul_grad_y_eq_neg_half (contDiff_linearWeight B) (by linarith)
    (linearWeight_abs_le hΩy) (linearWeight_grad_le hB) w]
  have h1 : ∫ x in (Ω : Set E2),
      (∇ (linearWeight B) x) 1 * (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2 =
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (w : TauCeti.W1p volume Ω 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [gradient_linearWeight B x, single_one_apply]
    simp
  rw [h1]

private lemma norm_gradient_sq_le_linearWeight {Ω : Opens E2} {B : ℝ}
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) (u : TauCeti.W1p volume Ω 2) :
    ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
      ∫ x in (Ω : Set E2), linearWeight B x * ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
  refine integral_mono_ae (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
    (integrable_linearWeight_mul_norm_grad_sq hΩy u) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hψ1 : 1 ≤ linearWeight B x := by rw [linearWeight]; linarith [(hΩy x hx).1]
  exact le_mul_of_one_le_left (sq_nonneg _) hψ1

private lemma weighted_energy_lower_bound_of_ae {Ω : Opens E2} {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B)
    (w : TauCeti.W1p0 volume Ω 2) (v : TauCeti.W1p volume Ω 2)
    (hv_val : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      TauCeti.W1p.value v x = linearWeight B x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x)
    (hv_grad : ∀ᵐ x ∂volume.restrict (Ω : Set E2),
      TauCeti.W1p.gradient v x =
        linearWeight B x • TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x +
          TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x • ∇ (linearWeight B) x) :
    ε * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        (w : TauCeti.W1p volume Ω 2) v := by
  have hdiff_ge := norm_gradient_sq_le_linearWeight hΩy (w : TauCeti.W1p volume Ω 2)
  have hmul := mul_le_mul_of_nonneg_left hdiff_ge hε.le
  have h0 := energyFormH1_convectionDiff_eq_integral Ω ε (w : TauCeti.W1p volume Ω 2) v
  have h1 := setIntegral_inner_grad_linearWeight_eq hΩy w v hv_grad
  have h2 := setIntegral_grad_y_mul_value_linearWeight_eq hB hΩy w v hv_val
  rw [h0, h1, h2, neg_mul, sub_neg_eq_add]
  exact add_le_add hmul le_rfl

/-- Weighted coercivity lower bound with weight `ψ(x, y) = B + 1 + y`: for every `w ∈ H¹₀(Ω)`
on a domain with `y ∈ [-B, B]`, testing `L_ε w` against `(B + 1 + y) w` yields
`ε ‖∇w‖²_{L²} + (1/2) ‖w‖²_{L²} ≤ a_ε(w, (B + 1 + y) w)`. -/
theorem weighted_energy_lower_bound {Ω : Opens E2} {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) (w : TauCeti.W1p0 volume Ω 2) :
    ε * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        (w : TauCeti.W1p volume Ω 2) (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2) :=
  weighted_energy_lower_bound_of_ae hB hε hΩy w
    (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2)
    (value_mulLinearWeight_ae hB hΩy w) (gradient_mulLinearWeight_ae hB hΩy w)

private lemma norm_value_mulLinearWeight_le {Ω : Opens E2} {B : ℝ} (hB : 0 < B)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B) (w : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2)‖ ≤
      (2 * B + 1) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ := by
  have hM : (0 : ℝ) ≤ 2 * B + 1 := by linarith
  have hv_ae := value_mulLinearWeight_ae hB hΩy w
  have hlp : eLpNorm (TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2)) 2
      (volume.restrict (Ω : Set E2)) ≤
      ENNReal.ofReal (2 * B + 1) *
        eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) 2
          (volume.restrict (Ω : Set E2)) := by
    calc eLpNorm (TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2)) 2
          (volume.restrict (Ω : Set E2))
        ≤ eLpNorm ((2 * B + 1) • (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) : E2 → ℝ)) 2
            (volume.restrict (Ω : Set E2)) :=
          eLpNorm_mono_ae
            (Lp.memLp (TauCeti.W1p.value
              (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2))).aestronglyMeasurable
            (by
              filter_upwards [hv_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hxv hx
              rw [hxv, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_mul, abs_mul, abs_of_nonneg hM]
              exact mul_le_mul_of_nonneg_right (linearWeight_abs_le hΩy x hx) (abs_nonneg _))
      _ = ENNReal.ofReal (2 * B + 1) *
            eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) 2
              (volume.restrict (Ω : Set E2)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2)) 2
          (volume.restrict (Ω : Set E2))).toReal
      ≤ (ENNReal.ofReal (2 * B + 1) *
          eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) 2
            (volume.restrict (Ω : Set E2))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))).eLpNorm_ne_top) hlp
    _ = (2 * B + 1) * (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) 2
          (volume.restrict (Ω : Set E2))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

private lemma energyFormH1_convectionDiff_of_contDiffOn {Ω : Opens E2} (ε : ℝ)
    {U0 : E2 → ℝ} (hU0_c2 : ContDiffOn ℝ 2 U0 (Ω : Set E2))
    (hU0_lap : MemLp (Δ U0) 2 (volume.restrict (Ω : Set E2)))
    {U0_h1 : TauCeti.W1p volume Ω 2}
    (hU0_val : TauCeti.W1p.value U0_h1 =ᵐ[volume.restrict (Ω : Set E2)] U0)
    (hU0_grad_ae : TauCeti.W1p.gradient U0_h1 =ᵐ[volume.restrict (Ω : Set E2)] ∇ U0)
    (v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        U0_h1 (v : TauCeti.W1p volume Ω 2) =
      ∫ x in (Ω : Set E2),
        convectionDiffOp ε U0 x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
  rw [energyFormH1_convectionDiff_eq,
    TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      hU0_c2 hU0_val hU0_lap v,
    ← integral_const_mul]
  have h1 : Integrable
      (fun x ↦ ε * (-Δ U0 x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x))
      (volume.restrict (Ω : Set E2)) :=
    (hU0_lap.neg.integrable_mul
      (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)))).const_mul ε
  have h2 : Integrable
      (fun x ↦ (TauCeti.W1p.gradient U0_h1 x) 1 *
        TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)
      (volume.restrict (Ω : Set E2)) :=
    (projY.comp_memLp (TauCeti.W1p.gradient U0_h1)).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)))
  rw [← integral_sub h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hU0_grad_ae] with x hx hg
  have hdiff : DifferentiableAt ℝ U0 x :=
    (hU0_c2.differentiableOn (by norm_num) x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  rw [hg, ← partialY_eq_gradient_one hdiff, convectionDiffOp_apply]
  ring

private lemma memLp_convectionDiffOp {Ω : Opens E2} {ε : ℝ} {U0 : E2 → ℝ}
    (hU0_c2 : ContDiffOn ℝ 2 U0 (Ω : Set E2))
    (hU0_grad : MemLp (∇ U0) 2 (volume.restrict (Ω : Set E2)))
    (hU0_lap : MemLp (Δ U0) 2 (volume.restrict (Ω : Set E2))) :
    MemLp (convectionDiffOp ε U0) 2 (volume.restrict (Ω : Set E2)) := by
  have hpy_ae : (fun x ↦ partialY U0 x) =ᵐ[volume.restrict (Ω : Set E2)]
      fun x ↦ projY (∇ U0 x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact partialY_eq_gradient_one
      ((hU0_c2.differentiableOn (by norm_num) x hx).differentiableAt (Ω.isOpen.mem_nhds hx))
  exact (hU0_lap.const_mul (-ε)).sub ((projY.comp_memLp' hU0_grad).ae_eq hpy_ae.symm)

private lemma setIntegral_mul_le_eLpNorm_mul_norm {Ω : Opens E2} {r : E2 → ℝ} {R : ℝ}
    (hr : MemLp r 2 (volume.restrict (Ω : Set E2)))
    (hnorm : (eLpNorm r 2 (volume.restrict (Ω : Set E2))).toReal ≤ R)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set E2))) :
    ∫ x in (Ω : Set E2), r x * v x ≤ R * ‖v‖ := by
  have hinner : ∫ x in (Ω : Set E2), r x * v x = ⟪hr.toLp r, v⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hlp : ‖hr.toLp r‖ ≤ R := by
    rw [Lp.norm_def, eLpNorm_congr_ae hr.coeFn_toLp]
    exact hnorm
  calc ∫ x in (Ω : Set E2), r x * v x
      = ⟪hr.toLp r, v⟫_ℝ := hinner
    _ ≤ ‖hr.toLp r‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right hlp (norm_nonneg v)

private lemma energy_algebra_bound {ε M nv ng nw : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M) (hnv : 0 ≤ nv)
    (hcomb : ε * ng ^ 2 + (1 / 2 : ℝ) * nv ^ 2 ≤ M * nv)
    (hnw : nw ≤ nv + ng) :
    nv + Real.sqrt ε * nw ≤ 5 * M := by
  have hyoung : M * nv ≤ (1 / 4 : ℝ) * nv ^ 2 + M ^ 2 := by nlinarith [sq_nonneg (nv / 2 - M)]
  have hmain : (1 / 4 : ℝ) * nv ^ 2 + ε * ng ^ 2 ≤ M ^ 2 := by linarith
  have hnv_le : nv ≤ 2 * M := by nlinarith [sq_nonneg ng]
  have hng_le : Real.sqrt ε * ng ≤ M := by
    have h1 : (Real.sqrt ε * ng) ^ 2 ≤ M ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.le]
      nlinarith [sq_nonneg nv]
    nlinarith
  have hsqrt_le : Real.sqrt ε ≤ 1 := by rw [Real.sqrt_le_one]; exact hε1
  have h1 : (1 + Real.sqrt ε) * nv ≤ 2 * (2 * M) := by nlinarith [Real.sqrt_nonneg ε]
  have h2 : Real.sqrt ε * nw ≤ Real.sqrt ε * (nv + ng) :=
    mul_le_mul_of_nonneg_left hnw (Real.sqrt_nonneg ε)
  linarith

private lemma norm_energy_bound_of_residual_eq {Ω : Opens E2} {B ε R : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B)
    (w : TauCeti.W1p0 volume Ω 2) {r : E2 → ℝ}
    (hr : MemLp r 2 (volume.restrict (Ω : Set E2))) (hR : 0 ≤ R)
    (hres : (eLpNorm r 2 (volume.restrict (Ω : Set E2))).toReal ≤ R)
    (hweak : TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        (w : TauCeti.W1p volume Ω 2) (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2) =
      ∫ x in (Ω : Set E2), r x *
        TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2) x) :
    ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ +
      Real.sqrt ε * ‖(w : TauCeti.W1p volume Ω 2)‖ ≤ 5 * (2 * B + 1) * R := by
  have hrhs_le :
      ∫ x in (Ω : Set E2), r x *
          TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2) x ≤
        (2 * B + 1) * R * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ := by
    calc ∫ x in (Ω : Set E2), r x *
          TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2) x
        ≤ R * ‖TauCeti.W1p.value (mulLinearWeight hB hΩy w : TauCeti.W1p volume Ω 2)‖ :=
          setIntegral_mul_le_eLpNorm_mul_norm hr hres _
      _ ≤ R * ((2 * B + 1) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖) :=
          mul_le_mul_of_nonneg_left (norm_value_mulLinearWeight_le hB hΩy w) hR
      _ = (2 * B + 1) * R * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ := by ring
  have hcomb :
      ε * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        ((2 * B + 1) * R) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ :=
    (weighted_energy_lower_bound hB hε hΩy w).trans (hweak.le.trans hrhs_le)
  have hbound := energy_algebra_bound hε hε1 (mul_nonneg (by linarith) hR) (norm_nonneg _) hcomb
    (TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w : TauCeti.W1p volume Ω 2))
  linarith

private lemma residual_weak_eq {Ω : Opens E2} {ε : ℝ}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E2))} {u_eps U0_w : TauCeti.W1p0 volume Ω 2}
    (hu_eps : IsWeakConvectionDiffSolution Ω ε f u_eps)
    {U0 : E2 → ℝ} (hU0_c2 : ContDiffOn ℝ 2 U0 (Ω : Set E2))
    (hU0_grad : MemLp (∇ U0) 2 (volume.restrict (Ω : Set E2)))
    (hU0_lap : MemLp (Δ U0) 2 (volume.restrict (Ω : Set E2)))
    (hU0_val : TauCeti.W1p.value (U0_w : TauCeti.W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set E2)] U0)
    (hU0_grad_ae : TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set E2)] ∇ U0)
    (v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        ((u_eps - U0_w : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)
        (v : TauCeti.W1p volume Ω 2) =
      ∫ x in (Ω : Set E2),
        (f x - convectionDiffOp ε U0 x) * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
  have hcoe : ((u_eps - U0_w : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      (u_eps : TauCeti.W1p volume Ω 2) - (U0_w : TauCeti.W1p volume Ω 2) :=
    Submodule.coe_sub _ u_eps U0_w
  have hsub := TauCeti.PDE.energyFormH1_sub_left
    (memLp_energyIntegrand_convectionDiff Ω ε)
    (u_eps : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2)
    (U0_w : TauCeti.W1p volume Ω 2)
  have hu := (isWeakConvectionDiffSolution_iff Ω ε f u_eps).mp hu_eps v
  have hU := energyFormH1_convectionDiff_of_contDiffOn ε hU0_c2 hU0_lap hU0_val hU0_grad_ae v
  have hf_int : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)
      (volume.restrict (Ω : Set E2)) :=
    (Lp.memLp f).integrable_mul (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)))
  have hLU0_int : Integrable
      (fun x ↦ convectionDiffOp ε U0 x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)
      (volume.restrict (Ω : Set E2)) :=
    (memLp_convectionDiffOp (ε := ε) hU0_c2 hU0_grad hU0_lap).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)))
  rw [hcoe, hsub, hu, hU, ← integral_sub hf_int hLU0_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Master weighted energy estimate for `L_ε u = -ε Δu - u_y = f` on any bounded open domain
`Ω ⊂ ℝ²` contained in `{|y| ≤ B}`. If `u^ε ∈ H¹₀(Ω)` is a weak solution and `U₀ ∈ C²(Ω) ∩ C(Ω̄)`
vanishes on `∂Ω` with `∇U₀, ΔU₀ ∈ L²(Ω)`, then `U₀` determines an element `U₀_w ∈ H¹₀(Ω)` such
that `w = u^ε - U₀_w` satisfies
`‖w‖_{L²(Ω)} + √ε ‖w‖_{H¹(Ω)} ≤ 5 (2 B + 1) ‖f - L_ε U₀‖_{L²(Ω)}`. -/
theorem convectionDiff_energy_estimate {Ω : Opens E2} {B ε R : ℝ}
    (hb : Bornology.IsBounded (Ω : Set E2)) (hB : 0 < B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΩy : ∀ x ∈ (Ω : Set E2), x 1 ∈ Icc (-B) B)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E2))} {u_eps : TauCeti.W1p0 volume Ω 2}
    (hu_eps : IsWeakConvectionDiffSolution Ω ε f u_eps)
    {U0 : E2 → ℝ} (hU0_c2 : ContDiffOn ℝ 2 U0 (Ω : Set E2))
    (hU0_cont : ContinuousOn U0 (closure (Ω : Set E2)))
    (hU0_bdry : ∀ x ∈ frontier (Ω : Set E2), U0 x = 0)
    (hU0_grad : MemLp (∇ U0) 2 (volume.restrict (Ω : Set E2)))
    (hU0_lap : MemLp (Δ U0) 2 (volume.restrict (Ω : Set E2)))
    (hR : 0 ≤ R)
    (hres : (eLpNorm (fun x ↦ f x - convectionDiffOp ε U0 x) 2
      (volume.restrict (Ω : Set E2))).toReal ≤ R) :
    ∃ U0_w : TauCeti.W1p0 volume Ω 2,
      TauCeti.W1p.value (U0_w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E2)] U0 ∧
      TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E2)] ∇ U0 ∧
      ‖TauCeti.W1p.value ((u_eps - U0_w : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)‖ +
        Real.sqrt ε * ‖((u_eps - U0_w : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)‖ ≤
          5 * (2 * B + 1) * R := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E2)) :=
    ⟨by simpa using hb.measure_lt_top⟩
  have hU0_mem : MemLp U0 2 (volume.restrict (Ω : Set E2)) := by
    obtain ⟨C0, hC0⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hU0_cont
    refine MemLp.of_bound
      ((hU0_cont.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) C0 ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hC0 x (subset_closure hx)
  obtain ⟨U0_h1, hU0_val, hU0_grad_ae⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
      (hU0_c2.of_le (by norm_num)) hU0_mem hU0_grad
  let U0_w : TauCeti.W1p0 volume Ω 2 :=
    ⟨U0_h1, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) hb hU0_cont hU0_bdry
      hU0_val⟩
  refine ⟨U0_w, hU0_val, hU0_grad_ae, ?_⟩
  have hres_mem : MemLp (fun x ↦ f x - convectionDiffOp ε U0 x) 2
      (volume.restrict (Ω : Set E2)) :=
    (Lp.memLp f).sub (memLp_convectionDiffOp hU0_c2 hU0_grad hU0_lap)
  exact norm_energy_bound_of_residual_eq hB hε hε1 hΩy (u_eps - U0_w) hres_mem hR hres
    (residual_weak_eq hu_eps hU0_c2 hU0_grad hU0_lap hU0_val hU0_grad_ae _)

end Papers.arxiv_2312_03295
