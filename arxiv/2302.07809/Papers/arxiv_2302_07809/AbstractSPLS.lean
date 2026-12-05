module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07809.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.LeastSquares

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.PDE.EnergyForm.Linearity

/-!
# Multi-D Well-Posedness and Abstract SPLS Theory (`arXiv:2302.07809v2`)

Formalizes Sections 1–3 and the data-splitting remark in Section 6 of
`NotesArxivFE4CD-V2.tex`:

1. **Multi-dimensional model `\eqref{PDE_RD}`, `\eqref{eq:var1}`**: skew-symmetry of
   divergence-free drift on `H_0^1(Ω)`, coercivity under `c(x) ≥ c_0 > 0`, unique solvability and
   energy bound for `IsMultiDimRDWeak`, plus the mass-floor variant `β^2 < 4 ε c_0`.
2. **Continuous abstract mixed / SPLS theory**
   (`\eqref{VFabstract}`–`\eqref{abstract:variational2}`, Prop 2.1): Riesz operator `B`,
   closedness of `V_0 = Ker(B)`, compatibility well-posedness, and equivalence with saddle-point
   reformulations using `a_0` or `a`.
3. **Abstract SPLS discretization (`\eqref{inf-sup_h}`–`\eqref{eq:er4LS}`, Theorem 3.1)**:
   discrete Petrov–Galerkin under `V_{h,0} ⊆ V_0`, general SPLS existence-uniqueness, sharp
   two-sided error estimates, and equivalent-form extensions.
4. **1D model `\eqref{VF1d}` instantiation and data splitting**: sharp Poincaré bound on
   `H_0^1(0, 1)`, continuity and coercivity/inf–sup bounds for `convDiffForm ε`, unique
   solvability `variationalSolution1D`, and `f = (f - \overline{f}) + \overline{f}` splitting.

## Main declarations (`namespace Papers.«arxiv-2302.07809»`)

* Multi-D: `energyFormH1_drift_self_eq_zero`, `coercive_multiDimRD`,
  `existsUnique_isMultiDimRDWeak`, `norm_le_of_isMultiDimRDWeak`,
  `existsUnique_isMultiDimRDWeak_massFloor`
* Continuous SPLS: `rieszOp_supSupBound`, `rieszOp_surjective_and_ker`, `prop_well4mixed`,
  `abstractMixedSolution`, `abstract_variational2_iff`, `abstract_variational2_existsUnique`,
  `abstract_variational2_withForm_iff`, `abstract_variational2_withForm_existsUnique`
* Discrete SPLS: `discretePG_existsUnique_of_ker_subset`, `discreteSPLS_existsUnique`,
  `thm_sharpEE`, `thm_sharpEE_of_solution`, `discreteSPLS_withForm_existsUnique`,
  `thm_sharpEE_withForm`
* 1D model & data splitting: `poincare_h01ValueL_le`, `abs_convDiffForm_le`, `convDiffForm_self`,
  `convDiffForm_coercive`, `convDiffForm_satisfiesInfSupWith`, `convDiffForm_ker_eq_bot`,
  `existsUnique_isVariational1D`, `variationalSolution1D`, `norm_variationalSolution1D_le`,
  `meanValL2`, `meanConstL2`, `meanZeroPartL2`, `variationalSolution1D_split`
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-! ### 1. Multi-Dimensional Convection-Reaction-Diffusion Model -/

section MultiDimRD

private lemma energyFormH1_drift_testFunction_eq_zero {d : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdiv : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (b x) = 0)
    (φ : 𝓓(Omega, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) b (fun _ ↦ 0)
      (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)
      (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) = 0 := by
  let ψ : 𝓓(Omega, ℝ) := TestFunction.smulLeftCLM φ.contDiff φ
  have hderiv (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (b x) =
        2 * (⟪b x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * φ x) := by
    have hfun : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ φ y * φ y := by
      ext y
      exact TestFunction.smulLeftCLM_apply φ.contDiff φ y
    have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    have hmul : HasFDerivAt (fun y ↦ φ y * φ y)
        (φ x • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x +
          φ x • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) x :=
      hdiff.hasFDerivAt.mul hdiff.hasFDerivAt
    rw [hfun, hmul.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [real_inner_comm (gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (b x),
      inner_gradient_left]
    ring
  rw [TauCeti.PDE.energyFormH1_def]
  have hcongr :
      ∫ x in Omega, TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (b x) 0
        (TauCeti.PDE.jetField (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x)
        (TauCeti.PDE.jetField (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x) =
      ∫ x in Omega, (1 / 2 : ℝ) * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (b x) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega)
        (p := 2) φ,
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ] with x hv hg
    simp only [TauCeti.PDE.jetField_apply, TauCeti.PDE.energyIntegrand_apply,
      TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
      TauCeti.PDE.massForm_apply, Matrix.zero_mulVec, dotProduct_zero, zero_mul, zero_add,
      add_zero, TauCeti.W1p.gradient_ofTestFunctionₗ, hv, hg, hderiv x]
    ring
  rw [hcongr, integral_const_mul, hdiv ψ, mul_zero]

/-- Skew-symmetry of the divergence-free convection term on `W^{1,2}_0(Ω)`: when `div b = 0` in
the sense of distributions on `Ω` and `b` is bounded measurable, `∫_Ω (b · ∇w) w = 0` for all
`w ∈ W^{1,2}_0(Ω)`. -/
theorem energyFormH1_drift_self_eq_zero {d : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ β)
    (hdiv : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (b x) = 0)
    (w : TauCeti.W1p0 volume Omega 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) b (fun _ ↦ 0)
      (w : TauCeti.W1p volume Omega 2) (w : TauCeti.W1p volume Omega 2) = 0 := by
  have hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (b x) 0)
      ⊤ (volume.restrict Omega) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := 0) (beta := β) (gamma := 0) le_rfl
      aestronglyMeasurable_const hb aestronglyMeasurable_const
      (fun _ _ η ξ ↦ by simp) hb_bound (fun _ _ ↦ by simp)
  have hcont : Continuous fun u : TauCeti.W1p volume Omega 2 ↦
      TauCeti.PDE.energyFormH1L hcoeff u u :=
    (TauCeti.PDE.energyFormH1L hcoeff).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  have hclosed : IsClosed {u : TauCeti.W1p volume Omega 2 |
      TauCeti.PDE.energyFormH1L hcoeff u u = 0} :=
    isClosed_eq hcont continuous_const
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ by
    change TauCeti.PDE.energyFormH1L hcoeff
      (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)
      (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) = 0
    rw [TauCeti.PDE.energyFormH1L_apply]
    exact energyFormH1_drift_testFunction_eq_zero Omega hdiv φ) w.2
  change TauCeti.PDE.energyFormH1L hcoeff
    (w : TauCeti.W1p volume Omega 2) (w : TauCeti.W1p volume Omega 2) = 0 at hmem
  rwa [TauCeti.PDE.energyFormH1L_apply] at hmem

/-- Coercivity of the multi-D convection-reaction-diffusion energy form `\eqref{eq:var1}`
with constant `min ε c₀` when `ε > 0`, `div b = 0`, and `c(x) ≥ c₀`. -/
theorem coercive_multiDimRD {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {ε c₀ β γ : ℝ} (hε : 0 < ε)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ β)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ γ)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ c x)
    (hdiv : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (b x) = 0)
    (w : TauCeti.W1p0 volume Omega 2) :
    min ε c₀ * ‖w‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (fun _ ↦ ε • (1 : Matrix (Fin d) (Fin d) ℝ)) b c
        (w : TauCeti.W1p volume Omega 2) (w : TauCeti.W1p volume Omega 2) := by
  let aMat : Matrix (Fin d) (Fin d) ℝ := ε • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hu_ell := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := Fin d)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) hε
  have hcoeff_p :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Omega)
      (a := fun _ ↦ aMat) (b := fun _ ↦ 0) (c := fun _ ↦ 0) (Lam := ε) (beta := 0) (gamma := 0)
      hε.le aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hu_ell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hcoeff_b :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Omega)
      (a := fun _ ↦ 0) (b := b) (c := fun _ ↦ 0) (Lam := 0) (beta := β) (gamma := 0)
      le_rfl aestronglyMeasurable_const hb aestronglyMeasurable_const
      (fun _ _ η ξ ↦ by simp) hb_bound (fun _ _ ↦ by simp)
  have hcoeff_c :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Omega)
      (a := fun _ ↦ 0) (b := fun _ ↦ 0) (c := c) (Lam := 0) (beta := 0) (gamma := γ)
      le_rfl aestronglyMeasurable_const aestronglyMeasurable_const hc
      (fun _ _ η ξ ↦ by simp) (fun _ _ ↦ by simp) hc_bound
  let uw := (w : TauCeti.W1p volume Omega 2)
  have hsplit : TauCeti.PDE.energyFormH1 (fun _ ↦ aMat) b c uw uw =
      TauCeti.PDE.energyFormH1 (fun _ ↦ aMat) 0 0 uw uw +
        TauCeti.PDE.energyFormH1 (fun _ ↦ 0) b (fun _ ↦ 0) uw uw +
        TauCeti.PDE.energyFormH1 (fun _ ↦ 0) 0 c uw uw := by
    rw [TauCeti.PDE.energyFormH1_def, TauCeti.PDE.energyFormH1_def,
      TauCeti.PDE.energyFormH1_def, TauCeti.PDE.energyFormH1_def]
    have hi_p := TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff_p uw uw
    have hi_b := TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff_b uw uw
    have hi_c := TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff_c uw uw
    have hi_pb : Integrable (fun x ↦
        TauCeti.PDE.energyIntegrand aMat (0 : EuclideanSpace ℝ (Fin d)) 0
          (TauCeti.PDE.jetField uw x) (TauCeti.PDE.jetField uw x) +
        TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (b x) 0
          (TauCeti.PDE.jetField uw x) (TauCeti.PDE.jetField uw x))
        (volume.restrict Omega) := hi_p.add hi_b
    have hcongr :
        ∫ x in Omega, TauCeti.PDE.energyIntegrand aMat (b x) (c x)
          (TauCeti.PDE.jetField uw x) (TauCeti.PDE.jetField uw x) =
        ∫ x in Omega,
          ((TauCeti.PDE.energyIntegrand aMat (0 : EuclideanSpace ℝ (Fin d)) 0
              (TauCeti.PDE.jetField uw x) (TauCeti.PDE.jetField uw x) +
            TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (b x) 0
              (TauCeti.PDE.jetField uw x) (TauCeti.PDE.jetField uw x)) +
            TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ)
              (0 : EuclideanSpace ℝ (Fin d)) (c x)
              (TauCeti.PDE.jetField uw x) (TauCeti.PDE.jetField uw x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [TauCeti.PDE.energyIntegrand_principal_drift_mass aMat (b x) (c x)]
      simp only [add_apply]
    rw [hcongr, integral_add hi_pb hi_c, integral_add hi_p hi_b]
    simp only [Pi.zero_apply]
  have hp_eq : TauCeti.PDE.energyFormH1 (fun _ ↦ aMat) 0 0 uw uw =
      ε * ‖TauCeti.W1p.gradient uw‖ ^ 2 := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq uw, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TauCeti.PDE.matrixBilinearForm_self (n := Fin d)]
    exact TauCeti.PDE.toQuadraticForm'_smul_one ε (TauCeti.W1p.gradient uw x)
  have hb_eq : TauCeti.PDE.energyFormH1 (fun _ ↦ 0) b (fun _ ↦ 0) uw uw = 0 :=
    energyFormH1_drift_self_eq_zero Omega hb hb_bound hdiv w
  have hc_ge :
      c₀ * ‖TauCeti.W1p.value uw‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 (fun _ ↦ 0) 0 c uw uw := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq uw, ← integral_const_mul,
      TauCeti.PDE.energyFormH1_def]
    have hi1 : Integrable (fun x ↦ c₀ * TauCeti.W1p.value uw x ^ 2) (volume.restrict Omega) :=
      (Lp.memLp (TauCeti.W1p.value uw)).integrable_sq.const_mul c₀
    have hi2 : Integrable (fun x ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ)
        0 (c x) (TauCeti.PDE.jetField uw x) (TauCeti.PDE.jetField uw x))
        (volume.restrict Omega) :=
      TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff_c uw uw
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
      TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
      TauCeti.PDE.massForm_apply, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero,
      inner_zero_left, zero_mul, zero_add]
    have hmul := mul_le_mul_of_nonneg_right (hc_lower x hx) (sq_nonneg (TauCeti.W1p.value uw x))
    linarith
  have hnorm : ‖w‖ = ‖uw‖ := (Submodule.norm_coe w).symm
  rw [hsplit, hp_eq, hb_eq, add_zero, hnorm,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq uw]
  have h1 : min ε c₀ * ‖TauCeti.W1p.value uw‖ ^ 2 ≤ c₀ * ‖TauCeti.W1p.value uw‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right ε c₀) (sq_nonneg _)
  have h2 : min ε c₀ * ‖TauCeti.W1p.gradient uw‖ ^ 2 ≤ ε * ‖TauCeti.W1p.gradient uw‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left ε c₀) (sq_nonneg _)
  linarith

/-- Existence and uniqueness of a weak solution to `\eqref{eq:var1}` when `ε > 0`, `div b = 0`,
and `c(x) ≥ c₀ > 0` on `Ω`. -/
theorem existsUnique_isMultiDimRDWeak {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {ε c₀ β γ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ β)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ γ)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ c x)
    (hdiv : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (b x) = 0)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : TauCeti.W1p0 volume Omega 2, IsMultiDimRDWeak Omega ε b c f u := by
  have hu_ell := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := Fin d)
    (Omega : Set (EuclideanSpace ℝ (Fin d))) hε
  have hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (b x) (c x))
      ⊤ (volume.restrict Omega) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds hε.le aestronglyMeasurable_const hb hc
      (fun _ hx η ξ ↦ hu_ell.upper_bound hx η ξ) hb_bound hc_bound
  simpa only [isMultiDimRDWeak_iff] using
    TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le hcoeff
      (lt_min hε hc₀) (coercive_multiDimRD Omega hε hb hc hb_bound hc_bound hc_lower hdiv) f

/-- A priori energy estimate `‖u‖_{H^1(Ω)} ≤ ‖f‖_{L^2(Ω)} / min ε c₀` for weak solutions of
`\eqref{eq:var1}`. -/
theorem norm_le_of_isMultiDimRDWeak {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {ε c₀ β γ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ β)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ γ)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ c x)
    (hdiv : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (b x) = 0)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {u : TauCeti.W1p0 volume Omega 2} (hu : IsMultiDimRDWeak Omega ε b c f u) :
    ‖u‖ ≤ ‖f‖ / min ε c₀ :=
  TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet (lt_min hε hc₀)
    (coercive_multiDimRD Omega hε hb hc hb_bound hc_bound hc_lower hdiv)
    ((isMultiDimRDWeak_iff Omega ε b c f u).mp hu)

/-- Existence and uniqueness of a weak solution to `\eqref{eq:var1}` under the mass-floor
condition `β^2 < 4 ε c₀` without requiring `div b = 0`. -/
theorem existsUnique_isMultiDimRDWeak_massFloor {d : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {ε β γ c₀ : ℝ} (hε : 0 < ε)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ β)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ γ)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ c x)
    (hmass : β ^ 2 < 4 * ε * c₀)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u : TauCeti.W1p0 volume Omega 2, IsMultiDimRDWeak Omega ε b c f u := by
  simpa only [isMultiDimRDWeak_iff] using
    (TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := Fin d)
      (Omega : Set (EuclideanSpace ℝ (Fin d)))
      hε).existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound
      aestronglyMeasurable_const hb hc hb_bound hc_bound hc_lower hmass f

end MultiDimRD

/-! ### 2. Continuous Abstract Mixed / SPLS Theory -/

section AbstractMixed

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Continuity bound `\eqref{sup-sup_a}` transferred to the Riesz constraint operator
`B = b.rieszBilinearOp : V →L[ℝ] Q`: `‖B‖ ≤ M` and `|⟪B v, q⟫_ℝ| ≤ M * ‖v‖ * ‖q‖`. -/
theorem rieszOp_supSupBound [CompleteSpace Q] (b : V →L[ℝ] Q →L[ℝ] ℝ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ v q, |b v q| ≤ M * ‖v‖ * ‖q‖) :
    ‖b.rieszBilinearOp‖ ≤ M ∧ ∀ v q, |⟪b.rieszBilinearOp v, q⟫_ℝ| ≤ M * ‖v‖ * ‖q‖ := by
  have hb_le : ‖b‖ ≤ M := by
    refine b.opNorm_le_bound₂ hM_nn fun v q ↦ ?_
    simpa [Real.norm_eq_abs] using hM v q
  refine ⟨(b.norm_rieszBilinearOp_le).trans hb_le, fun v q ↦ ?_⟩
  rw [b.inner_rieszBilinearOp]
  exact hM v q

/-- Under the continuous inf–sup condition `\eqref{inf-sup_a}`, the Riesz operator
`B = b.rieszBilinearOp : V →L[ℝ] Q` is surjective, `Ker(B) = b.ker`, and `V_0 = Ker(B)` is
closed in `V`. -/
theorem rieszOp_surjective_and_ker [CompleteSpace V] [CompleteSpace Q]
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) :
    Function.Surjective b.rieszBilinearOp ∧
      (b.rieszBilinearOp).ker = b.ker ∧ IsClosed (b.ker : Set V) :=
  ⟨b.surjective_rieszBilinearOp hm, b.ker_rieszBilinearOp, b.isClosed_ker⟩

/-- **Proposition 2.1 (Well-posedness of `\eqref{VFabstract}`):** under the inf–sup condition
`\eqref{inf-sup_a}` and compatibility `\eqref{eq:BBsuf}` (`F` vanishes on `V_0 = b.ker`),
`\eqref{VFabstract}` has a unique solution `u ∈ Q` satisfying `‖u‖ ≤ ‖F‖ / m`. -/
theorem prop_well4mixed [CompleteSpace V] [CompleteSpace Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    (∃! u : Q, ∀ v : V, b v u = F v) ∧
      ∀ u : Q, (∀ v : V, b v u = F v) → ‖u‖ ≤ ‖F‖ / m := by
  refine ⟨b.existsUnique_of_compatible_infSup hm hcomp, fun u hu ↦ ?_⟩
  rw [b.eq_compatibleSolution hm hcomp hu]
  exact b.norm_compatibleSolution_le hm hcomp

/-- Unique solution `u : Q` of the compatible abstract mixed problem `\eqref{VFabstract}`. -/
def abstractMixedSolution [CompleteSpace V] [CompleteSpace Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) : Q :=
  b.compatibleSolution hm hcomp

/-- Unfolding identity for `abstractMixedSolution`. -/
theorem abstractMixedSolution_def [CompleteSpace V] [CompleteSpace Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    abstractMixedSolution b hm hcomp = b.compatibleSolution hm hcomp := by rfl

/-- Variational equation `\eqref{VFabstract}` satisfied by `abstractMixedSolution`. -/
@[simp, grind =]
theorem apply_abstractMixedSolution [CompleteSpace V] [CompleteSpace Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) (v : V) :
    b v (abstractMixedSolution b hm hcomp) = F v := by
  rw [abstractMixedSolution_def]
  exact b.apply_compatibleSolution hm hcomp v

/-- Uniqueness characterization of `abstractMixedSolution`. -/
theorem eq_abstractMixedSolution [CompleteSpace V] [CompleteSpace Q]
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) {u : Q} (hu : ∀ v : V, b v u = F v) :
    u = abstractMixedSolution b hm hcomp := by
  rw [abstractMixedSolution_def]
  exact b.eq_compatibleSolution hm hcomp hu

/-- Continuous dependence bound `‖abstractMixedSolution b hm hcomp‖ ≤ ‖F‖ / m`. -/
theorem norm_abstractMixedSolution_le [CompleteSpace V] [CompleteSpace Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    ‖abstractMixedSolution b hm hcomp‖ ≤ ‖F‖ / m := by
  rw [abstractMixedSolution_def]
  exact b.norm_compatibleSolution_le hm hcomp

/-- **Saddle-point equivalence `\eqref{abstract:variational2}` (Part (a)):** under compatibility
`\eqref{eq:BBsuf}`, `(w, p) ∈ V × Q` solves `\eqref{abstract:variational2}` with `a_0 = ⟪·, ·⟫_ℝ`
iff `w = 0` and `p` solves `\eqref{VFabstract}`. -/
theorem abstract_variational2_iff {b : V →L[ℝ] Q →L[ℝ] ℝ} {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) (w : V) (p : Q) :
    ((∀ v : V, ⟪w, v⟫_ℝ + b v p = F v) ∧ (∀ q : Q, b w q = 0)) ↔
      w = 0 ∧ ∀ v : V, b v p = F v := by
  have ha : ∀ v ∈ b.ker, (1 : ℝ) * ‖v‖ ^ 2 ≤ ContinuousLinearMap.realInnerForm V v v :=
    fun v _ ↦ by rw [one_mul, ContinuousLinearMap.realInnerForm_apply, real_inner_self_eq_norm_sq]
  simpa only [ContinuousLinearMap.realInnerForm_apply] using
    ContinuousLinearMap.compatible_eq_saddlePoint_iff zero_lt_one ha hcomp w p

/-- **Saddle-point well-posedness for `\eqref{abstract:variational2}` (Part (a)):** under
`\eqref{inf-sup_a}` and `\eqref{eq:BBsuf}`, `\eqref{abstract:variational2}` with `a_0 = ⟪·, ·⟫_ℝ`
has a unique solution `(w, p) ∈ V × Q`, namely `(0, abstractMixedSolution b hm hcomp)`. -/
theorem abstract_variational2_existsUnique [CompleteSpace V] [CompleteSpace Q]
    (b : V →L[ℝ] Q →L[ℝ] ℝ) {m : ℝ} (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    ∃! wu : V × Q,
      (∀ v : V, ⟪wu.1, v⟫_ℝ + b v wu.2 = F v) ∧ (∀ q : Q, b wu.1 q = 0) := by
  refine ⟨(0, abstractMixedSolution b hm hcomp), ?_, ?_⟩
  · exact (abstract_variational2_iff hcomp 0 _).mpr
      ⟨rfl, fun v ↦ apply_abstractMixedSolution b hm hcomp v⟩
  · rintro ⟨w, p⟩ hwp
    obtain ⟨hw0, hp⟩ := (abstract_variational2_iff hcomp w p).mp hwp
    exact Prod.ext hw0 (eq_abstractMixedSolution hm hcomp hp)

/-- **Saddle-point equivalence `\eqref{abstract:variational2}` with an equivalent form `a`
(Part (b)):** replacing `a_0` by any continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` coercive on
`V_0 = b.ker` (in particular any symmetric bilinear form inducing an equivalent norm on `V`),
`(w, p)` solves the modified saddle-point system iff `w = 0` and `p` solves
`\eqref{VFabstract}`. -/
theorem abstract_variational2_withForm_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    {F : StrongDual ℝ V} (hcomp : ∀ v ∈ b.ker, F v = 0) (w : V) (p : Q) :
    ((∀ v : V, a w v + b v p = F v) ∧ (∀ q : Q, b w q = 0)) ↔
      w = 0 ∧ ∀ v : V, b v p = F v :=
  ContinuousLinearMap.compatible_eq_saddlePoint_iff hα ha hcomp w p

/-- Uniqueness of the saddle-point solution `(0, abstractMixedSolution b hm hcomp)` for the
modified system `\eqref{abstract:variational2}` with an equivalent coercive form `a`. -/
theorem abstract_variational2_withForm_existsUnique [CompleteSpace V] [CompleteSpace Q]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α m : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hm : b.flip.SatisfiesInfSupWith m) {F : StrongDual ℝ V}
    (hcomp : ∀ v ∈ b.ker, F v = 0) :
    (∃! wu : V × Q,
      (∀ v : V, a wu.1 v + b v wu.2 = F v) ∧ (∀ q : Q, b wu.1 q = 0)) ∧
      ∀ w : V, ∀ p : Q,
        ((∀ v : V, a w v + b v p = F v) ∧ (∀ q : Q, b w q = 0)) ↔
          w = 0 ∧ p = abstractMixedSolution b hm hcomp := by
  refine ⟨ContinuousLinearMap.existsUnique_saddlePoint hα ha hm F 0, fun w p ↦ ?_⟩
  rw [abstract_variational2_withForm_iff hα ha hcomp]
  exact ⟨fun ⟨hw0, hp⟩ ↦ ⟨hw0, eq_abstractMixedSolution hm hcomp hp⟩,
    fun ⟨hw0, hp⟩ ↦ ⟨hw0, fun v ↦ hp ▸ apply_abstractMixedSolution b hm hcomp v⟩⟩

end AbstractMixed

/-! ### 3. Abstract SPLS Discretization (`\eqref{inf-sup_h}`–`\eqref{eq:er4LS}`) -/

section AbstractSPLS

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- **Discrete Petrov–Galerkin well-posedness (`\eqref{discrete_var_form}`):** when
`V_{h,0} ⊆ V_0`, compatibility `\eqref{eq:BBsuf}` transfers to `(V_h, M_h)` and
`\eqref{discrete_var_form}` admits a unique solution `u_h ∈ M_h`. -/
theorem discretePG_existsUnique_of_ker_subset {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (hker : ∀ v_h ∈ b.discreteConstraintKer V_h M_h, (v_h : V) ∈ b.ker)
    {F : StrongDual ℝ V} (hcomp : ∀ v ∈ b.ker, F v = 0) :
    (∀ v_h ∈ (b.bilinearComp V_h.subtypeL M_h.subtypeL).ker, (F.comp V_h.subtypeL) v_h = 0) ∧
      ∃! u_h : M_h, ∀ v_h : V_h, b v_h.1 u_h.1 = F v_h.1 :=
  ⟨b.discreteCompatible_of_ker_subset V_h M_h hker hcomp,
    b.existsUnique_pg_of_discreteInfSup_of_ker_subset V_h M_h hm_h hker hcomp⟩

/-- **SPLS discrete well-posedness (`\eqref{discrete:variationalSPP}`):** under the discrete
inf–sup condition `\eqref{inf-sup_h}`, without assuming `V_{h,0} ⊆ V_0`,
`\eqref{discrete:variationalSPP}` admits a unique solution `(w_h, u_h) ∈ V_h × M_h` for every
`F ∈ V^*`. -/
theorem discreteSPLS_existsUnique {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] {m_h : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (F : StrongDual ℝ V) :
    ∃! wu : V_h × M_h,
      (∀ v_h : V_h, ⟪wu.1.1, v_h.1⟫_ℝ + b v_h.1 wu.2.1 = F v_h.1) ∧
      (∀ q_h : M_h, b wu.1.1 q_h.1 = 0) :=
  b.existsUnique_spls V_h M_h hm_h F

/-- **Theorem 3.1 (`\eqref{eq:er4LS}`) for compatible continuous solutions:** under continuous
continuity `M`, continuous inf–sup `m`, compatibility `\eqref{eq:BBsuf}`, and discrete inf–sup
`m_h`, the SPLS solution `(w_h, u_h)` satisfies
`(1 / M) * ‖w_h‖ ≤ ‖u - u_h‖ ≤ (M / m_h) * inf_{q_h ∈ M_h} ‖u - q_h‖`. -/
theorem thm_sharpEE [CompleteSpace V] [CompleteSpace Q] {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] [Nontrivial M_h]
    {m m_h M : ℝ}
    (hm : b.flip.SatisfiesInfSupWith m)
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (hM_pos : 0 < M) (hM : ∀ v q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {F : StrongDual ℝ V} (hcomp : ∀ v ∈ b.ker, F v = 0) :
    let u := abstractMixedSolution b hm hcomp
    let w_h := b.splsResidual V_h M_h hm_h F
    let u_h := b.splsPrimal V_h M_h hm_h F
    (1 / M) * ‖w_h.1‖ ≤ ‖u - u_h.1‖ ∧
      ‖u - u_h.1‖ ≤ (M / m_h) * Metric.infDist u (M_h : Set Q) := by
  simpa only [abstractMixedSolution_def, one_div, inv_mul_eq_div] using
    b.spls_error_bounds_compatible V_h M_h hm hm_h hM_pos hM hcomp

/-- **Theorem 3.1 (`\eqref{eq:er4LS}`) for any exact solution `u` of `\eqref{VFabstract}`:**
`(1 / M) * ‖w_h‖ ≤ ‖u - u_h‖ ≤ (M / m_h) * inf_{q_h ∈ M_h} ‖u - q_h‖`. -/
theorem thm_sharpEE_of_solution {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] [Nontrivial M_h]
    {m_h M : ℝ}
    (hm_h : (b.bilinearComp V_h.subtypeL M_h.subtypeL).flip.SatisfiesInfSupWith m_h)
    (hM_pos : 0 < M) (hM : ∀ v q, |b v q| ≤ M * ‖v‖ * ‖q‖)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v : V, b v u = F v) :
    let w_h := b.splsResidual V_h M_h hm_h F
    let u_h := b.splsPrimal V_h M_h hm_h F
    (1 / M) * ‖w_h.1‖ ≤ ‖u - u_h.1‖ ∧
      ‖u - u_h.1‖ ≤ (M / m_h) * Metric.infDist u (M_h : Set Q) := by
  simpa only [one_div, inv_mul_eq_div] using
    b.spls_error_bounds V_h M_h hm_h hM_pos hM (fun v_h ↦ hu v_h.1)

/-- **Equivalent-form SPLS well-posedness (Section 3 remark):** replacing `a_0` on `V_h` by any
coercive continuous bilinear form `a` satisfying discrete `a`-norm inf–sup stability yields a
unique solution `(w_h, u_h) ∈ V_h × M_h`. -/
theorem discreteSPLS_withForm_existsUnique {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h]
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.1‖ ^ 2 ≤ a v_h.1 v_h.1)
    {m_ha : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.1 q_h.1| ≤ c * Real.sqrt (a v_h.1 v_h.1)) → m_ha * ‖q_h‖ ≤ c)
    (F : StrongDual ℝ V) :
    ∃! wu : V_h × M_h,
      (∀ v_h : V_h, a wu.1.1 v_h.1 + b v_h.1 wu.2.1 = F v_h.1) ∧
      (∀ q_h : M_h, b wu.1.1 q_h.1 = 0) :=
  ContinuousLinearMap.existsUnique_spls_with_form V_h M_h hα_a ha_coer hm_a F

/-- **Theorem 3.1 (`\eqref{eq:er4LS}`) in an equivalent symmetric inner-product form `a` on
`V_h`:** `(1 / M_a) * √(a w_h w_h) ≤ ‖u - u_h‖ ≤ (M_a / m_ha) * inf_{q_h ∈ M_h} ‖u - q_h‖`. -/
theorem thm_sharpEE_withForm {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (M_h : Submodule ℝ Q) [CompleteSpace M_h] [Nontrivial M_h]
    (ha_symm : ∀ x y : V, a x y = a y x) {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_coer : ∀ v_h : V_h, α_a * ‖v_h.1‖ ^ 2 ≤ a v_h.1 v_h.1)
    {m_ha M_a : ℝ}
    (hm_a : 0 < m_ha ∧ ∀ (q_h : M_h) (c : ℝ), 0 ≤ c →
      (∀ v_h : V_h, |b v_h.1 q_h.1| ≤ c * Real.sqrt (a v_h.1 v_h.1)) → m_ha * ‖q_h‖ ≤ c)
    (hM_a_pos : 0 < M_a)
    (hM_a : ∀ (v_h : V_h) (q : Q), |b v_h.1 q| ≤ M_a * Real.sqrt (a v_h.1 v_h.1) * ‖q‖)
    {F : StrongDual ℝ V} {u : Q} (hu : ∀ v_h : V_h, b v_h.1 u = F v_h.1) :
    let w_h := ContinuousLinearMap.splsWithFormResidual a b V_h M_h hα_a ha_coer hm_a F
    let u_h := ContinuousLinearMap.splsWithFormPrimal a b V_h M_h hα_a ha_coer hm_a F
    (1 / M_a) * Real.sqrt (a w_h.1 w_h.1) ≤ ‖u - u_h.1‖ ∧
      ‖u - u_h.1‖ ≤ (M_a / m_ha) * Metric.infDist u (M_h : Set Q) := by
  simpa only [one_div, inv_mul_eq_div] using
    ContinuousLinearMap.spls_error_bounds_with_form V_h M_h ha_symm hα_a ha_coer hm_a hM_a_pos
      hM_a hu

end AbstractSPLS

/-! ### 4. 1D Model Problem `\eqref{VF1d}` Instantiation and Data Splitting -/

section Model1D

/-- Sharp 1D Dirichlet Poincaré–Wirtinger inequality on `H_0^1(0, 1)`:
`‖v‖_{L^2} ≤ (1 / π) |v|`. -/
theorem poincare_h01ValueL_le (v : H01) : ‖h01ValueL v‖ ≤ (1 / Real.pi) * ‖v‖ := by
  have hsq_eq : ‖h01ValueL v‖ ^ 2 = ∫ t in (0 : ℝ)..1, (h01Rep v t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (h01ValueL v), L2.inner_def,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [h01ValueL_ae_eq_h01Rep v] with x hx
    simp [hx, sq]
  have hrep_eq : ∫ t in (0 : ℝ)..1, (h01Rep v t) ^ 2 =
      ∫ t in (0 : ℝ)..1,
        (TauCeti.D1p0.intervalRepresentativeL zero_lt_one v
          (Set.projIcc 0 1 zero_le_one t)) ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [h01Rep_def]
  have hpoinc := TauCeti.D1p0.integral_intervalRepresentativeL_sq_le_poincare zero_lt_one v
  rw [Sobolev.dirichletPrincipalEigenvalue_def, sub_zero, div_one] at hpoinc
  have hsq : ‖h01ValueL v‖ ^ 2 ≤ ((1 / Real.pi) * ‖v‖) ^ 2 := by
    calc ‖h01ValueL v‖ ^ 2 = ∫ t in (0 : ℝ)..1, (h01Rep v t) ^ 2 := hsq_eq
      _ = ∫ t in (0 : ℝ)..1,
            (TauCeti.D1p0.intervalRepresentativeL zero_lt_one v
              (Set.projIcc 0 1 zero_le_one t)) ^ 2 := hrep_eq
      _ ≤ (1 / Real.pi ^ 2) * ‖v‖ ^ 2 := hpoinc
      _ = ((1 / Real.pi) * ‖v‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le) (norm_nonneg v))

/-- Sharp continuity bound `|b_ε(v, u)| ≤ (|ε| + 1 / π) |v| |u|` for `convDiffForm ε`. -/
theorem abs_convDiffForm_le (ε : ℝ) (v u : H01) :
    |convDiffForm ε v u| ≤ (|ε| + 1 / Real.pi) * ‖v‖ * ‖u‖ := by
  rw [convDiffForm_apply, convectionForm_apply]
  calc |ε * ⟪u, v⟫_ℝ + ⟪h01DerivL u, h01ValueL v⟫_ℝ|
      ≤ |ε * ⟪u, v⟫_ℝ| + |⟪h01DerivL u, h01ValueL v⟫_ℝ| := abs_add_le _ _
    _ ≤ |ε| * (‖u‖ * ‖v‖) + ‖h01DerivL u‖ * ‖h01ValueL v‖ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg ε))
          (abs_real_inner_le_norm (h01DerivL u) (h01ValueL v))
    _ ≤ |ε| * (‖u‖ * ‖v‖) + ‖u‖ * ((1 / Real.pi) * ‖v‖) := by
        rw [norm_h01DerivL]
        gcongr
        exact poincare_h01ValueL_le v
    _ = (|ε| + 1 / Real.pi) * ‖v‖ * ‖u‖ := by ring

/-- Exact diagonal identity `convDiffForm ε u u = ε * ‖u‖ ^ 2`. -/
theorem convDiffForm_self (ε : ℝ) (u : H01) : convDiffForm ε u u = ε * ‖u‖ ^ 2 := by
  rw [convDiffForm_apply, convectionForm_self, add_zero, real_inner_self_eq_norm_sq]

/-- Coercivity lower bound `ε * ‖u‖ ^ 2 ≤ convDiffForm ε u u`. -/
theorem convDiffForm_coercive (ε : ℝ) (u : H01) : ε * ‖u‖ ^ 2 ≤ convDiffForm ε u u :=
  (convDiffForm_self ε u).ge

/-- Adjoint inf–sup stability `(convDiffForm ε).flip.SatisfiesInfSupWith ε` for `0 < ε`. -/
theorem convDiffForm_satisfiesInfSupWith {ε : ℝ} (hε : 0 < ε) :
    (convDiffForm ε).flip.SatisfiesInfSupWith ε := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hε, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmul : ε * ‖u‖ ^ 2 ≤ ‖(convDiffForm ε).flip u‖ * ‖u‖ := by
      calc ε * ‖u‖ ^ 2 = (convDiffForm ε).flip u u := (convDiffForm_self ε u).symm
        _ ≤ |(convDiffForm ε).flip u u| := le_abs_self _
        _ = ‖(convDiffForm ε).flip u u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(convDiffForm ε).flip u‖ * ‖u‖ := ((convDiffForm ε).flip u).le_opNorm u
    exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hmul) hu_pos

/-- Injectivity of `convDiffForm ε` (`(convDiffForm ε).ker = ⊥`) for `0 < ε`, so compatibility
`\eqref{eq:BBsuf}` holds automatically for every forcing `F ∈ (H_0^1(0, 1))^*`. -/
theorem convDiffForm_ker_eq_bot {ε : ℝ} (hε : 0 < ε) : (convDiffForm ε).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : convDiffForm ε v v = 0 := by
    have hker : convDiffForm ε v = 0 := hv
    rw [hker, zero_apply]
  rw [convDiffForm_self] at hv0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hv0).resolve_left hε.ne'))

/-- Dual norm estimate `‖l2Forcing f‖ ≤ (1 / π) * ‖f‖` for `f ∈ L^2(0, 1)`. -/
theorem norm_l2Forcing_le (f : UnitIntervalL2) : ‖l2Forcing f‖ ≤ (1 / Real.pi) * ‖f‖ := by
  refine (l2Forcing f).opNorm_le_bound
      (mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le) (norm_nonneg f)) fun v ↦ ?_
  rw [l2Forcing_apply, Real.norm_eq_abs]
  calc |⟪f, h01ValueL v⟫_ℝ| ≤ ‖f‖ * ‖h01ValueL v‖ := abs_real_inner_le_norm f (h01ValueL v)
    _ ≤ ‖f‖ * ((1 / Real.pi) * ‖v‖) := by gcongr; exact poincare_h01ValueL_le v
    _ = (1 / Real.pi) * ‖f‖ * ‖v‖ := by ring

/-- Unique solvability of the 1D model variational problem `\eqref{VF1d}` for `ε > 0` and
`f ∈ L^2(0, 1)`. -/
theorem existsUnique_isVariational1D {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) :
    ∃! u : H01, IsVariational1D ε f u := by
  have hcomp : ∀ v ∈ (convDiffForm ε).ker, l2Forcing f v = 0 := fun v hv ↦ by
    rw [convDiffForm_ker_eq_bot hε, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  simpa only [isVariational1D_def] using
    (prop_well4mixed (convDiffForm ε) (convDiffForm_satisfiesInfSupWith hε) hcomp).1

/-- Unique solution `u ∈ H_0^1(0, 1)` of the 1D model problem `\eqref{VF1d}`. -/
def variationalSolution1D (ε : ℝ) (hε : 0 < ε) (f : UnitIntervalL2) : H01 :=
  (existsUnique_isVariational1D hε f).choose

/-- Unfolding identity for `variationalSolution1D`. -/
theorem variationalSolution1D_def (ε : ℝ) (hε : 0 < ε) (f : UnitIntervalL2) :
    variationalSolution1D ε hε f = (existsUnique_isVariational1D hε f).choose := by rfl

/-- `variationalSolution1D ε hε f` solves `\eqref{VF1d}`. -/
theorem isVariational1D_variationalSolution1D {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) :
    IsVariational1D ε f (variationalSolution1D ε hε f) := by
  rw [variationalSolution1D_def]
  exact (existsUnique_isVariational1D hε f).choose_spec.1

/-- Uniqueness characterization of `variationalSolution1D`. -/
theorem eq_variationalSolution1D {ε : ℝ} (hε : 0 < ε) {f : UnitIntervalL2} {u : H01}
    (hu : IsVariational1D ε f u) : u = variationalSolution1D ε hε f := by
  rw [variationalSolution1D_def]
  exact (existsUnique_isVariational1D hε f).choose_spec.2 u hu

/-- Sharp energy stability `|u|_{H^1} ≤ ‖f‖_{L^2} / (π ε)` for `\eqref{VF1d}`. -/
theorem norm_variationalSolution1D_le {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) :
    ‖variationalSolution1D ε hε f‖ ≤ ‖f‖ / (Real.pi * ε) := by
  have hcomp : ∀ v ∈ (convDiffForm ε).ker, l2Forcing f v = 0 := fun v hv ↦ by
    rw [convDiffForm_ker_eq_bot hε, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  have hu := (isVariational1D_def ε f (variationalSolution1D ε hε f)) ▸
    isVariational1D_variationalSolution1D hε f
  have hle := (prop_well4mixed (convDiffForm ε) (convDiffForm_satisfiesInfSupWith hε) hcomp).2
    (variationalSolution1D ε hε f) hu
  calc ‖variationalSolution1D ε hε f‖ ≤ ‖l2Forcing f‖ / ε := hle
    _ ≤ ((1 / Real.pi) * ‖f‖) / ε := by gcongr; exact norm_l2Forcing_le f
    _ = ‖f‖ / (Real.pi * ε) := by rw [one_div_mul_eq_div, div_div]

/-! #### Data Splitting `f = (f - \overline{f}) + \overline{f}` (Section 6) -/

/-- Mean value `\overline{f} = ∫_0^1 f(x) dx` of `f ∈ L^2(0, 1)`. -/
def meanValL2 (f : UnitIntervalL2) : ℝ :=
  ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x

/-- Unfolding identity for `meanValL2`. -/
theorem meanValL2_def (f : UnitIntervalL2) :
    meanValL2 f = ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x := by rfl

/-- Constant function `\overline{f}` embedded into `L^2(0, 1)`. -/
def meanConstL2 (f : UnitIntervalL2) : UnitIntervalL2 :=
  (memLp_unitInterval_of_continuousOn
    (continuousOn_const : ContinuousOn (fun _ ↦ meanValL2 f) (Icc (0 : ℝ) 1))).toLp
    (fun _ ↦ meanValL2 f)

/-- Unfolding identity for `meanConstL2`. -/
theorem meanConstL2_def (f : UnitIntervalL2) :
    meanConstL2 f = (memLp_unitInterval_of_continuousOn
      (continuousOn_const : ContinuousOn (fun _ ↦ meanValL2 f) (Icc (0 : ℝ) 1))).toLp
      (fun _ ↦ meanValL2 f) := by rfl

/-- Almost-everywhere constant representation of `meanConstL2 f` on `(0, 1)`. -/
theorem meanConstL2_ae (f : UnitIntervalL2) :
    (meanConstL2 f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ meanValL2 f := by
  rw [meanConstL2_def]
  exact (memLp_unitInterval_of_continuousOn continuousOn_const).coeFn_toLp

/-- Mean-zero component `f - \overline{f}` in `L^2(0, 1)`. -/
def meanZeroPartL2 (f : UnitIntervalL2) : UnitIntervalL2 :=
  f - meanConstL2 f

/-- Unfolding identity for `meanZeroPartL2`. -/
theorem meanZeroPartL2_def (f : UnitIntervalL2) :
    meanZeroPartL2 f = f - meanConstL2 f := by rfl

/-- Vanishing mean `∫_0^1 (f - \overline{f})(x) dx = 0` (the simplified compatibility condition
`\int_0^1 (f - \overline{f}) = 0` in Sections 4 and 6). -/
@[simp]
theorem integral_meanZeroPartL2_eq_zero (f : UnitIntervalL2) :
    ∫ x in (0 : ℝ)..1, (meanZeroPartL2 f : ℝ → ℝ) x = 0 := by
  rw [meanZeroPartL2_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hf_int : Integrable (f : ℝ → ℝ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp f).integrable one_le_two
  have hc_int : Integrable (fun _ : ℝ ↦ meanValL2 f) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    integrable_const _
  have hcongr : ∫ x in Ioo (0 : ℝ) 1, ((f - meanConstL2 f : UnitIntervalL2) : ℝ → ℝ) x =
      ∫ x in Ioo (0 : ℝ) 1, ((f : ℝ → ℝ) x - meanValL2 f) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f (meanConstL2 f), meanConstL2_ae f] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have hmean : ∫ _ in Ioo (0 : ℝ) 1, meanValL2 f = meanValL2 f := by
    simp
  have hf_eq : ∫ x in Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x = meanValL2 f := by
    rw [meanValL2_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hcongr, integral_sub hf_int hc_int, hf_eq, hmean, sub_self]

/-- Exact data splitting identity `(f - \overline{f}) + \overline{f} = f` in `L^2(0, 1)`. -/
@[simp]
theorem meanZeroPartL2_add_meanConstL2 (f : UnitIntervalL2) :
    meanZeroPartL2 f + meanConstL2 f = f := by
  rw [meanZeroPartL2_def, sub_add_cancel]

/-- Additivity of `variationalSolution1D` with respect to `L^2(0, 1)` forcing data. -/
theorem variationalSolution1D_add {ε : ℝ} (hε : 0 < ε) (f g : UnitIntervalL2) :
    variationalSolution1D ε hε (f + g) =
      variationalSolution1D ε hε f + variationalSolution1D ε hε g := by
  symm
  refine eq_variationalSolution1D hε ?_
  rw [isVariational1D_def]
  intro v
  have h1 := (isVariational1D_def ε f _).mp (isVariational1D_variationalSolution1D hε f) v
  have h2 := (isVariational1D_def ε g _).mp (isVariational1D_variationalSolution1D hε g) v
  rw [map_add, h1, h2, l2Forcing_apply, l2Forcing_apply, l2Forcing_apply, inner_add_left]

/-- **Section 6 data-splitting decomposition for `\eqref{VF1d}`:** the solution for `f` splits
linearly as the sum of the solutions for the mean-zero component `f - \overline{f}` and the
constant mean component `\overline{f}`. -/
theorem variationalSolution1D_split {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) :
    variationalSolution1D ε hε f =
      variationalSolution1D ε hε (meanZeroPartL2 f) +
        variationalSolution1D ε hε (meanConstL2 f) := by
  conv_lhs => rw [← meanZeroPartL2_add_meanConstL2 f]
  exact variationalSolution1D_add hε (meanZeroPartL2 f) (meanConstL2 f)

end Model1D

end Papers.arxiv_2302_07809

end
