module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Shuhao Yan, Eilyan Bitar, "A
   Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance",
   arXiv:2304.06783v2, https://arxiv.org/abs/2304.06783v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.WassersteinDRO.BorelDuality
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2304_06783.Formulation

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Strong Duality for Quadratic Worst-Case Expectation Problems

Formalization of Section IV-A (`Reformulation.tex`) of Al Taha, Yan, and Bitar, *A Distributionally
Robust Approach to Regret Optimal Control using the Wasserstein Distance* (`arXiv:2304.06783`),
inside `namespace Papers.«arxiv-2304.06783»`, under standard Lean axioms:

1. **Type-2 Wasserstein Ambiguity Set and General Strong Duality**: characterization of the type-2
   Wasserstein ball `Optimization.wassersteinMomentBall 2 P₀ r` on `EuclideanSpace ℝ ι_x`,
   coupling upper bounds for `TauCeti.wassersteinEDist 2`, and strong duality for Borel-measurable
   objectives (`strong_duality_wasserstein_euclidean`).
2. **Absolute Continuity and Positive Definiteness of `M₀`**: under `P₀ ≪ volume`, every nonzero
   linear functional is `P₀`-a.e. nonzero (`ae_inner_ne_zero_of_absolutelyContinuous`) and the raw
   second-moment matrix `M₀ = 𝔼_{P₀}[w wᵀ]` is positive definite
   (`posDef_secondMomentMatrix_of_absolutelyContinuous`).
3. **Closed-Form Moreau Envelope for Quadratic Objectives**: for `f(w) = wᵀ C w`, exact completing
   the square when `γ I - C ≻ 0` (`wassersteinMoreauEnv_quadFormEval_of_posDef`), divergence
   `𝔼_{P₀}[ϕ(γ, w)] = -∞` when `γ I - C ⊁ 0` and `λ_max(C) ≠ 0`
   (`extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_bot_of_not_posDef`), and equivalence of
   dual feasibility with `γ ≥ 0` and `γ I - C ≻ 0`.
4. **Quadratic Strong Duality**: weak duality (`integral_quadForm_le_quadDualObjective`),
   finiteness of primal supremum and dual infimum, and strong duality equality
   (`strong_duality_quadratic`).

## Main declarations

- `mem_wassersteinAmbiguityBall_euclidean_iff`,
  `wassersteinEDist_two_le_of_integral_norm_sub_sq_le`,
  `strong_duality_wasserstein_euclidean_ereal`, `strong_duality_wasserstein_euclidean`.
- `ae_inner_ne_zero_of_absolutelyContinuous`, `posDef_secondMomentMatrix_of_absolutelyContinuous`,
  `isUnit_secondMomentMatrix_of_absolutelyContinuous`,
  `posDef_inv_secondMomentMatrix_of_absolutelyContinuous`.
- `quadFormEval`, `quadDualObjective`, `wassersteinMoreauEnv_quadFormEval_of_posDef`,
  `sub_extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_quadDual`,
  `extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_bot_of_not_posDef`,
  `bot_lt_extendedIntegral_wassersteinMoreauEnv_quadFormEval_iff`.
- `integral_quadForm_le_quadDualObjective`, `strong_duality_quadratic_eq`,
  `strong_duality_quadratic`.

## Source correspondence

`Reformulation.tex` (`\label{sec:reformulation}`, Section IV-A):
`\label{defn:wass_dist}`, `\label{eq:amb_set}`, `\label{thm:strong_duality}`,
`\label{ass:AC}`, `\label{thm:strong_duality_quadratic}`, `\label{eq:quadratic}`,
`\label{eq:quad_SDP_reform}`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set WithLp
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2304_06783

/-! ### Section 1: Type-2 Wasserstein Ambiguity Set and General Strong Duality -/

section WassersteinBridge
variable {ι_x : Type*} [Fintype ι_x]

/-- Membership characterization for the type-2 Wasserstein ambiguity ball
`\mathcal{P} = \{P \in \mathcal{M}(\mathbb{R}^{N_x}) \mid W_2(P, P_0) \leq r\}` (`eq:amb_set`). -/
theorem mem_wassersteinAmbiguityBall_euclidean_iff
    {P₀ P : Measure (EuclideanSpace ℝ ι_x)} {r : ℝ} :
    P ∈ Optimization.wassersteinMomentBall 2 P₀ r ↔
      IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P ∧
        TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r :=
  Optimization.mem_wassersteinMomentBall_iff

/-- Any coupling `π` of `P` and `P₀` with expected squared Euclidean distance `≤ r ^ 2` (`0 ≤ r`)
certifies `W_2(P, P₀) ≤ r` (`defn:wass_dist`). -/
theorem wassersteinEDist_two_le_of_integral_norm_sub_sq_le
    {P P₀ : Measure (EuclideanSpace ℝ ι_x)}
    {π : Measure (EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x)}
    (hπ : TauCeti.IsCoupling π P P₀)
    (hint : Integrable (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ ‖z.1 - z.2‖ ^ 2) π)
    {r : ℝ} (hr : 0 ≤ r)
    (hle : ∫ z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x, ‖z.1 - z.2‖ ^ 2 ∂π ≤ r ^ 2) :
    TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r := by
  have hcongr : (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) = fun z ↦ ‖edist z.1 z.2‖ₑ ^ 2 :=
    funext fun z ↦ by
      rw [eNorm_eq_self, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hsq : eLpNorm (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ edist z.1 z.2)
      2 π ^ 2 ≤ ENNReal.ofReal r ^ 2 := by
    have hlp : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π =
        eLpNorm (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ edist z.1 z.2) 2 π ^ 2 := by
      rw [hcongr]
      simpa using TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (by decide : (2 : ℕ) ≠ 0)
        (measurable_edist (α := EuclideanSpace ℝ ι_x)).aestronglyMeasurable
    rw [← hlp, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_pow hr]
    exact ENNReal.ofReal_le_ofReal hle
  exact (TauCeti.wassersteinEDist_le hπ 2).trans <|
    (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
      (by simpa [ENNReal.rpow_two] using hsq)

/-- Extended-real strong duality (`thm:strong_duality`, Gao–Kleywegt 2023) on `EuclideanSpace ℝ ι_x`
for `0 < r` and `P₀`-integrable Borel-measurable `f`. -/
theorem strong_duality_wasserstein_euclidean_ereal
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ ι_x → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀) :
    (⨆ P ∈ Optimization.wassersteinMomentBall 2 P₀ r,
        Optimization.extendedIntegral P (fun w ↦ (f w : EReal))) =
      ⨅ γ ∈ Set.Ici (0 : ℝ),
        (((γ * r ^ 2 : ℝ) : EReal) -
          Optimization.extendedIntegral P₀ (Optimization.wassersteinMoreauEnv f γ)) :=
  Optimization.sSup_extendedIntegral_wassersteinMomentBall_two_eq_iInf hP₀ hr hf_meas hf_int

/-- Real-valued strong duality (`thm:strong_duality`, Gao–Kleywegt 2023) on `EuclideanSpace ℝ ι_x`
when `f` is integrable across `wassersteinMomentBall 2 P₀ r` and the dual feasible set is
nonempty. -/
theorem strong_duality_wasserstein_euclidean
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ ι_x → ℝ} (hf_meas : Measurable f)
    (hf_int : ∀ P ∈ Optimization.wassersteinMomentBall 2 P₀ r, Integrable f P)
    (hdual : ∃ γ : ℝ, 0 ≤ γ ∧
      ⊥ < Optimization.extendedIntegral P₀ (Optimization.wassersteinMoreauEnv f γ)) :
    sSup ((fun P ↦ ∫ w, f w ∂P) '' Optimization.wassersteinMomentBall 2 P₀ r) =
      sInf ((fun γ : ℝ ↦ γ * r ^ 2 -
          ∫ w, (Optimization.wassersteinMoreauEnv f γ w).toReal ∂P₀) ''
        {γ : ℝ | 0 ≤ γ ∧
          ⊥ < Optimization.extendedIntegral P₀ (Optimization.wassersteinMoreauEnv f γ)}) :=
  Optimization.sSup_integral_wassersteinMomentBall_two_eq_sInf hP₀ hr hf_meas hf_int hdual

end WassersteinBridge

/-! ### Section 2: Assumption 1 (`P₀ ≪ volume`) and Positive Definiteness of `M₀` -/

section AbsolutelyContinuousSecondMoment
variable {ι_x : Type*} [Fintype ι_x]

/-- Under Assumption 1 (`P₀ ≪ volume`), every hyperplane `⟪w, v⟫_ℝ = 0` (`v ≠ 0`) has `P₀`-measure
zero, so `⟪w, v⟫_ℝ ≠ 0` holds `P₀`-almost surely. -/
theorem ae_inner_ne_zero_of_absolutelyContinuous
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} (hAC : P₀ ≪ volume)
    {v : EuclideanSpace ℝ ι_x} (hv : v ≠ 0) :
    ∀ᵐ w ∂P₀, ⟪w, v⟫_ℝ ≠ 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ ι_x) :=
    LinearMap.ker (innerSL ℝ v : EuclideanSpace ℝ ι_x →ₗ[ℝ] ℝ)
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have hv_mem : v ∈ K := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_self_eq_zero] at hv_mem
    exact hv hv_mem
  have hvol_zero :
      (volume : Measure (EuclideanSpace ℝ ι_x)) (K : Set (EuclideanSpace ℝ ι_x)) = 0 := by
    rw [← (EuclideanSpace.basisFun ι_x ℝ).addHaar_eq_volume]
    exact Measure.addHaar_submodule _ K hK_ne_top
  rw [ae_iff]; convert hAC hvol_zero using 2; ext w
  simp only [Set.mem_ofPred_eq, not_not, SetLike.mem_coe]
  exact ⟨fun h ↦ (real_inner_comm w v).trans h, fun h ↦ (real_inner_comm v w).trans h⟩

/-- Under Assumption 1 (`P₀ ≪ volume`) and finite second moment, the raw second-moment matrix
`M₀ = 𝔼_{P₀}[w wᵀ]` is positive definite. -/
theorem posDef_secondMomentMatrix_of_absolutelyContinuous
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume) :
    (ProbabilityTheory.secondMomentMatrix P₀ id).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (ProbabilityTheory.isHermitian_secondMomentMatrix P₀ id) fun x hx ↦ ?_
  simp only [star_trivial]
  rw [ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec hP₀.memLp_id x]
  have hint : Integrable (fun w : EuclideanSpace ℝ ι_x ↦ (x ⬝ᵥ w.ofLp) ^ 2) P₀ := by
    have hmem : MemLp (fun w : EuclideanSpace ℝ ι_x ↦ ⟪toLp 2 x, w⟫_ℝ) 2 P₀ := by
      simpa only [Function.comp_def, innerSL_apply_apply, id_eq] using
        (innerSL ℝ (toLp 2 x)).comp_memLp' hP₀.memLp_id
    have heq : (fun w : EuclideanSpace ℝ ι_x ↦ (x ⬝ᵥ w.ofLp) ^ 2) =
        fun w ↦ ⟪toLp 2 x, w⟫_ℝ ^ 2 :=
      funext fun w ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [heq]; exact hmem.integrable_sq
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hae_sq : (fun w : EuclideanSpace ℝ ι_x ↦ (x ⬝ᵥ w.ofLp) ^ 2) =ᵐ[P₀] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero.symm
  have hv : (toLp 2 x : EuclideanSpace ℝ ι_x) ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  obtain ⟨w, hw_sq, hw_in⟩ := (hae_sq.and (ae_inner_ne_zero_of_absolutelyContinuous hAC hv)).exists
  dsimp only [Pi.zero_apply] at hw_sq
  apply hw_in
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using sq_eq_zero_iff.mp hw_sq

/-- Under Assumption 1 (`P₀ ≪ volume`) and finite second moment, `M₀ = 𝔼_{P₀}[w wᵀ]` is
invertible (`IsUnit`). -/
theorem isUnit_secondMomentMatrix_of_absolutelyContinuous [DecidableEq ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume) :
    IsUnit (ProbabilityTheory.secondMomentMatrix P₀ id) :=
  (posDef_secondMomentMatrix_of_absolutelyContinuous hP₀ hAC).isUnit

/-- Under Assumption 1 (`P₀ ≪ volume`) and finite second moment, `M₀⁻¹` is positive definite. -/
theorem posDef_inv_secondMomentMatrix_of_absolutelyContinuous [DecidableEq ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume) :
    (ProbabilityTheory.secondMomentMatrix P₀ id)⁻¹.PosDef :=
  (posDef_secondMomentMatrix_of_absolutelyContinuous hP₀ hAC).inv

end AbsolutelyContinuousSecondMoment

/-! ### Section 3: Closed-Form Moreau Envelope for Quadratic Objectives -/

section QuadraticMoreauEnvelope

section QuadDefs
variable {ι_x : Type*} [Fintype ι_x]

/-- Quadratic objective `w ↦ wᵀ C w` on `EuclideanSpace ℝ ι_x`. -/
@[expose] def quadFormEval (C : Matrix ι_x ι_x ℝ) (w : EuclideanSpace ℝ ι_x) : ℝ :=
  w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)

theorem quadFormEval_def (C : Matrix ι_x ι_x ℝ) :
    quadFormEval C = fun w : EuclideanSpace ℝ ι_x ↦ w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) := rfl

@[simp, grind =] theorem quadFormEval_apply (C : Matrix ι_x ι_x ℝ) (w : EuclideanSpace ℝ ι_x) :
    quadFormEval C w = w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) := rfl

/-- Borel measurability of `quadFormEval C`. -/
theorem measurable_quadFormEval (C : Matrix ι_x ι_x ℝ) : Measurable (quadFormEval C) := by
  have hcont : Continuous (quadFormEval C) := by
    dsimp only [quadFormEval_def, dotProduct, Matrix.mulVec]; fun_prop
  exact hcont.measurable

/-- Bochner integrability of `quadFormEval C` under any probability measure with finite second
moment. -/
theorem integrable_quadFormEval {P : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) (C : Matrix ι_x ι_x ℝ) : Integrable (quadFormEval C) P :=
  integrable_quadForm_euclidean hP C

/-- Bochner integrability of `quadFormEval C` for every member of `wassersteinMomentBall 2 P₀ r`. -/
theorem integrable_quadFormEval_of_mem_wassersteinMomentBall
    {P₀ P : Measure (EuclideanSpace ℝ ι_x)} {r : ℝ} (C : Matrix ι_x ι_x ℝ)
    (hP : P ∈ Optimization.wassersteinMomentBall 2 P₀ r) : Integrable (quadFormEval C) P := by
  have := hP.1; exact integrable_quadFormEval hP.2.1 C

/-- Expectation of `quadFormEval C` expressed as `tr(C * secondMomentMatrix P id)`. -/
theorem integral_quadFormEval_eq_trace {P : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) (C : Matrix ι_x ι_x ℝ) :
    ∫ w : EuclideanSpace ℝ ι_x, quadFormEval C w ∂P =
      (C * ProbabilityTheory.secondMomentMatrix P id).trace :=
  integral_quadForm_eq_trace_mul_secondMomentMatrix hP C

/-- Dual objective `g(γ) := γ (r² - tr(M₀)) + γ² tr(M₀ (γ I - C)⁻¹)` in `eq:quad_SDP_reform`. -/
@[expose] def quadDualObjective [DecidableEq ι_x] (r : ℝ) (M₀ C : Matrix ι_x ι_x ℝ) (γ : ℝ) : ℝ :=
  γ * (r ^ 2 - M₀.trace) + γ ^ 2 * (M₀ * (γ • 1 - C)⁻¹).trace

theorem quadDualObjective_def [DecidableEq ι_x] (r : ℝ) (M₀ C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    quadDualObjective r M₀ C γ =
      γ * (r ^ 2 - M₀.trace) + γ ^ 2 * (M₀ * (γ • 1 - C)⁻¹).trace := rfl

@[simp, grind =]
theorem quadDualObjective_apply [DecidableEq ι_x] (r : ℝ) (M₀ C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    quadDualObjective r M₀ C γ =
      γ * (r ^ 2 - M₀.trace) + γ ^ 2 * (M₀ * (γ • 1 - C)⁻¹).trace := rfl

end QuadDefs

section PosDefCase
variable {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]

private lemma norm_sq_euclidean_eq_dotProduct (w : EuclideanSpace ℝ ι_x) :
    ‖w‖ ^ 2 = w.ofLp ⬝ᵥ ((1 : Matrix ι_x ι_x ℝ) *ᵥ w.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.one_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

omit [DecidableEq ι_x] in
private lemma norm_sq_euclidean_eq_dotProduct_self (w : EuclideanSpace ℝ ι_x) :
    ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma quadForm_shift_eq_sub_linear (C : Matrix ι_x ι_x ℝ) (γ : ℝ)
    (z w : EuclideanSpace ℝ ι_x) :
    γ * ‖z - w‖ ^ 2 - quadFormEval C z =
      z.ofLp ⬝ᵥ ((γ • 1 - C) *ᵥ z.ofLp) - 2 * γ * ⟪w, z⟫_ℝ + γ * ‖w‖ ^ 2 := by
  have hnorm_sub : ‖z - w‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp - 2 * ⟪w, z⟫_ℝ + w.ofLp ⬝ᵥ w.ofLp := by
    rw [norm_sub_sq_real, real_inner_comm z w, norm_sq_euclidean_eq_dotProduct_self z,
      norm_sq_euclidean_eq_dotProduct_self w]
  have hquad : z.ofLp ⬝ᵥ ((γ • 1 - C) *ᵥ z.ofLp) =
      γ * (z.ofLp ⬝ᵥ z.ofLp) - z.ofLp ⬝ᵥ (C *ᵥ z.ofLp) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [hnorm_sub, hquad, norm_sq_euclidean_eq_dotProduct_self w, quadFormEval_apply]; ring

private lemma quadForm_shift_completing_square {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) (z w : EuclideanSpace ℝ ι_x) :
    γ * ‖z - w‖ ^ 2 - quadFormEval C z =
      (z.ofLp - γ • ((γ • 1 - C)⁻¹ *ᵥ w.ofLp)) ⬝ᵥ
          ((γ • 1 - C) *ᵥ (z.ofLp - γ • ((γ • 1 - C)⁻¹ *ᵥ w.ofLp))) +
        (-γ ^ 2 * (w.ofLp ⬝ᵥ ((γ • 1 - C)⁻¹ *ᵥ w.ofLp)) + γ * ‖w‖ ^ 2) := by
  set Cγ : Matrix ι_x ι_x ℝ := γ • 1 - C
  set zstar : ι_x → ℝ := γ • (Cγ⁻¹ *ᵥ w.ofLp)
  have hCγ_symm : Cγ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hCγ.isHermitian
  have hdet : IsUnit Cγ.det := (Matrix.isUnit_iff_isUnit_det Cγ).mp hCγ.isUnit
  have hCγ_zstar : Cγ *ᵥ zstar = γ • w.ofLp := by
    dsimp [zstar]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Cγ hdet,
      Matrix.one_mulVec]
  have hcross : zstar ⬝ᵥ (Cγ *ᵥ z.ofLp) = γ * ⟪w, z⟫_ℝ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCγ_symm.eq, hCγ_zstar,
      smul_dotProduct, smul_eq_mul]
    congr 1; simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hquad_star : zstar ⬝ᵥ (Cγ *ᵥ zstar) = γ ^ 2 * (w.ofLp ⬝ᵥ (Cγ⁻¹ *ᵥ w.ofLp)) := by
    rw [hCγ_zstar]; dsimp [zstar]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]; ring
  have hexpand : (z.ofLp - zstar) ⬝ᵥ (Cγ *ᵥ (z.ofLp - zstar)) =
      z.ofLp ⬝ᵥ (Cγ *ᵥ z.ofLp) - 2 * (zstar ⬝ᵥ (Cγ *ᵥ z.ofLp)) + zstar ⬝ᵥ (Cγ *ᵥ zstar) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]
    have hsym : z.ofLp ⬝ᵥ (Cγ *ᵥ zstar) = zstar ⬝ᵥ (Cγ *ᵥ z.ofLp) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCγ_symm.eq]
    rw [hsym, hcross]; ring
  rw [quadForm_shift_eq_sub_linear C γ z w, hexpand, hcross, hquad_star]; ring

/-- When `γ I - C ≻ 0`, the quadratic Moreau envelope `ϕ(γ, w)` has closed form
`-γ² wᵀ (γ I - C)⁻¹ w + γ ‖w‖²`. -/
theorem wassersteinMoreauEnv_quadFormEval_of_posDef {C : Matrix ι_x ι_x ℝ}
    {γ : ℝ} (hCγ : (γ • 1 - C).PosDef) (w : EuclideanSpace ℝ ι_x) :
    Optimization.wassersteinMoreauEnv (quadFormEval C) γ w =
      ((-γ ^ 2 * (w.ofLp ⬝ᵥ ((γ • 1 - C)⁻¹ *ᵥ w.ofLp)) + γ * ‖w‖ ^ 2 : ℝ) : EReal) := by
  rw [Optimization.wassersteinMoreauEnv_eq_iInf_norm]
  refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
  · let z₀ : EuclideanSpace ℝ ι_x := toLp 2 (γ • ((γ • 1 - C)⁻¹ *ᵥ w.ofLp))
    refine (iInf_le _ z₀).trans_eq ?_
    rw [EReal.coe_eq_coe_iff, quadForm_shift_completing_square hCγ z₀ w]; simp [z₀]
  · rw [EReal.coe_le_coe_iff, quadForm_shift_completing_square hCγ z w]
    have hnn : 0 ≤ (z.ofLp - γ • ((γ • 1 - C)⁻¹ *ᵥ w.ofLp)) ⬝ᵥ
        ((γ • 1 - C) *ᵥ (z.ofLp - γ • ((γ • 1 - C)⁻¹ *ᵥ w.ofLp))) := by
      have h := hCγ.posSemidef.dotProduct_mulVec_nonneg (z.ofLp - γ • ((γ • 1 - C)⁻¹ *ᵥ w.ofLp))
      rwa [star_trivial] at h
    linarith

private lemma toReal_wassersteinMoreauEnv_quadFormEval_of_posDef {C : Matrix ι_x ι_x ℝ}
    {γ : ℝ} (hCγ : (γ • 1 - C).PosDef) :
    (fun w : EuclideanSpace ℝ ι_x ↦
        (Optimization.wassersteinMoreauEnv (quadFormEval C) γ w).toReal) =
      fun w ↦ -γ ^ 2 * (w.ofLp ⬝ᵥ ((γ • 1 - C)⁻¹ *ᵥ w.ofLp)) +
        γ * (w.ofLp ⬝ᵥ ((1 : Matrix ι_x ι_x ℝ) *ᵥ w.ofLp)) :=
  funext fun w ↦ by
    rw [wassersteinMoreauEnv_quadFormEval_of_posDef hCγ w, EReal.toReal_coe,
      norm_sq_euclidean_eq_dotProduct]

/-- Bochner expectation of `(ϕ(γ, w)).toReal` under `P₀` when `γ I - C ≻ 0`. -/
theorem integral_toReal_wassersteinMoreauEnv_quadFormEval_of_posDef
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ}
    {γ : ℝ} (hCγ : (γ • 1 - C).PosDef) :
    ∫ w : EuclideanSpace ℝ ι_x,
        (Optimization.wassersteinMoreauEnv (quadFormEval C) γ w).toReal ∂P₀ =
      -γ ^ 2 * (ProbabilityTheory.secondMomentMatrix P₀ id * (γ • 1 - C)⁻¹).trace +
        γ * (ProbabilityTheory.secondMomentMatrix P₀ id).trace := by
  rw [toReal_wassersteinMoreauEnv_quadFormEval_of_posDef hCγ,
    integral_add ((integrable_quadForm_euclidean hP₀ (γ • 1 - C)⁻¹).const_mul _)
      ((integrable_quadForm_euclidean hP₀ 1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_quadForm_eq_trace_mul_secondMomentMatrix hP₀ (γ • 1 - C)⁻¹,
    integral_quadForm_eq_trace_mul_secondMomentMatrix hP₀ 1,
    Matrix.trace_mul_comm (γ • 1 - C)⁻¹, Matrix.one_mul]

/-- When `γ I - C ≻ 0`, `⊥ < 𝔼_{P₀}[ϕ(γ, w)]` for `f(w) = wᵀ C w`. -/
theorem bot_lt_extendedIntegral_wassersteinMoreauEnv_quadFormEval_of_posDef
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ}
    {γ : ℝ} (hCγ : (γ • 1 - C).PosDef) :
    ⊥ < Optimization.extendedIntegral P₀
      (Optimization.wassersteinMoreauEnv (quadFormEval C) γ) := by
  refine (Optimization.bot_lt_extendedIntegral_wassersteinMoreauEnv_iff
    (measurable_quadFormEval C) (integrable_quadFormEval hP₀ C) γ).mpr
    ⟨Filter.Eventually.of_forall fun w ↦ by
      rw [wassersteinMoreauEnv_quadFormEval_of_posDef hCγ w]; exact EReal.coe_ne_bot _, ?_⟩
  rw [toReal_wassersteinMoreauEnv_quadFormEval_of_posDef hCγ]
  exact ((integrable_quadForm_euclidean hP₀ (γ • 1 - C)⁻¹).const_mul _).add
    ((integrable_quadForm_euclidean hP₀ 1).const_mul _)

/-- Exact evaluation `γ r² - 𝔼_{P₀}[ϕ(γ, w)] = quadDualObjective r M₀ C γ` when `γ I - C ≻ 0`. -/
theorem sub_extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_quadDual
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (r : ℝ) {C : Matrix ι_x ι_x ℝ}
    {γ : ℝ} (hCγ : (γ • 1 - C).PosDef) :
    ((γ * r ^ 2 : ℝ) : EReal) -
        Optimization.extendedIntegral P₀
          (Optimization.wassersteinMoreauEnv (quadFormEval C) γ) =
      (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C γ : EReal) := by
  have hbot := bot_lt_extendedIntegral_wassersteinMoreauEnv_quadFormEval_of_posDef hP₀ hCγ
  rw [Optimization.extendedIntegral_wassersteinMoreauEnv_eq_integral_toReal
      (measurable_quadFormEval C) (integrable_quadFormEval hP₀ C) hbot,
    integral_toReal_wassersteinMoreauEnv_quadFormEval_of_posDef hP₀ hCγ,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, quadDualObjective_def]
  ring

end PosDefCase

section NotPosDefCase

/-- Symmetry of `γ • 1 - C` when `C` is real symmetric. -/
theorem isHermitian_smul_one_sub {ι_x : Type*} [DecidableEq ι_x] {C : Matrix ι_x ι_x ℝ}
    (hC : C.IsSymm) (γ : ℝ) : (γ • 1 - C).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hC.apply, eq_comm]

variable {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x] [Nonempty ι_x]

/-- Minimum eigenvalue identity `λ_min(γ I - C) = γ - λ_max(C)` for real symmetric `C`. -/
theorem minEigenvalue_smul_one_sub {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) (γ : ℝ) :
    (isHermitian_smul_one_sub hC γ).minEigenvalue =
      γ - (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue := by
  have hC_herm : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
  have hCγ : (γ • 1 - C).IsHermitian := isHermitian_smul_one_sub hC γ
  have hT := isSymmetric_toEuclideanLin_iff.mpr hC_herm
  set w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  set μ : Fin (Fintype.card ι_x) → ℝ := fun r ↦ γ - hC_herm.eigenvalues₀ r.rev
  have hw : ∀ r, (γ • 1 - C).toEuclideanLin (w r) = (μ r : ℝ) • w r := fun r ↦ by
    have hCr : C.toEuclideanLin (w r) = (hC_herm.eigenvalues₀ r.rev : ℝ) • w r := by
      simpa only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev
    simp only [map_sub, map_smul, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hCr, μ, sub_smul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hCγ) finrank_euclideanSpace w
    (fun _ _ hrs ↦ sub_le_sub_left (hC_herm.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs)) γ) hw
  have hlast : hCγ.eigenvalues₀
      ⟨Fintype.card ι_x - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      μ ⟨Fintype.card ι_x - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    congrFun heq ⟨Fintype.card ι_x - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [hCγ.minEigenvalue_eq_eigenvalues₀_last, hlast, hC_herm.maxEigenvalue_def]
  dsimp only [μ]; congr 2
  exact Fin.ext (by simp only [Fin.val_rev]; have := Fintype.card_pos (α := ι_x); omega)

/-- Characterization `(γ I - C).PosDef ↔ λ_max(C) < γ` for real symmetric `C`. -/
theorem posDef_smul_one_sub_iff {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) (γ : ℝ) :
    (γ • 1 - C).PosDef ↔ (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ := by
  rw [(isHermitian_smul_one_sub hC γ).posDef_iff_minEigenvalue_pos,
    minEigenvalue_smul_one_sub hC γ, sub_pos]

private lemma quadForm_shift_along_minEigenvector {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) (γ : ℝ) :
    ∃ v : EuclideanSpace ℝ ι_x, v ≠ 0 ∧ ∀ (w : EuclideanSpace ℝ ι_x) (θ : ℝ),
      γ * ‖(θ • v) - w‖ ^ 2 - quadFormEval C (θ • v) =
        (isHermitian_smul_one_sub hC γ).minEigenvalue * θ ^ 2 -
          2 * γ * ⟪w, v⟫_ℝ * θ + γ * ‖w‖ ^ 2 := by
  have hCγ : (γ • 1 - C).IsHermitian := isHermitian_smul_one_sub hC γ
  let i_last : Fin (Fintype.card ι_x) :=
    ⟨Fintype.card ι_x - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let k : ι_x := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι_x)) i_last
  let v : EuclideanSpace ℝ ι_x := hCγ.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hCγ.eigenvectorBasis.norm_eq_one k
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← norm_sq_euclidean_eq_dotProduct_self, hv_norm, one_pow]
  have heig_val : hCγ.eigenvalues k = hCγ.minEigenvalue := by
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hCγ i_last,
      hCγ.minEigenvalue_eq_eigenvalues₀_last]
  have hmul : (γ • 1 - C) *ᵥ v.ofLp = hCγ.minEigenvalue • v.ofLp := by
    have h := hCγ.mulVec_eigenvectorBasis k; rwa [heig_val] at h
  refine ⟨v, hv_ne, fun w θ ↦ ?_⟩
  rw [quadForm_shift_eq_sub_linear C γ (θ • v) w]
  have hquad : (θ • v).ofLp ⬝ᵥ ((γ • 1 - C) *ᵥ (θ • v).ofLp) = hCγ.minEigenvalue * θ ^ 2 := by
    change (θ • v.ofLp) ⬝ᵥ ((γ • 1 - C) *ᵥ (θ • v.ofLp)) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hmul, dotProduct_smul, hv_dot,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [hquad, inner_smul_right]; ring

/-- When `γ I - C ⊁ 0`, `λ_max(C) ≠ 0`, and `P₀ ≪ volume`, the expected quadratic Moreau
envelope diverges to `-∞` (`𝔼_{P₀}[ϕ(γ, w)] = ⊥`). -/
theorem extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_bot_of_not_posDef
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0)
    {γ : ℝ} (hnot_pd : ¬ (γ • 1 - C).PosDef) :
    Optimization.extendedIntegral P₀
        (Optimization.wassersteinMoreauEnv (quadFormEval C) γ) = ⊥ := by
  have hpos_ne_top :=
    Optimization.lintegral_toENNReal_wassersteinMoreauEnv_ne_top (integrable_quadFormEval hP₀ C) γ
  suffices hneg_top :
      (∫⁻ w, (-Optimization.wassersteinMoreauEnv (quadFormEval C) γ w).toENNReal ∂P₀) = ⊤ by
    rw [Optimization.extendedIntegral_def, hneg_top, EReal.coe_ennreal_top, EReal.sub_top]
  obtain ⟨v, hv_ne, hray⟩ := quadForm_shift_along_minEigenvector hC γ
  have hae_bot : ∀ᵐ w ∂P₀, Optimization.wassersteinMoreauEnv (quadFormEval C) γ w = ⊥ := by
    have hCγ : (γ • 1 - C).IsHermitian := isHermitian_smul_one_sub hC γ
    have hlam_le : hCγ.minEigenvalue ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hnot_pd (hCγ.posDef_iff_minEigenvalue_pos.mpr hpos)
    rcases lt_or_eq_of_le hlam_le with hlam_neg | hlam_zero
    · refine Filter.Eventually.of_forall fun w ↦ ?_
      rw [Optimization.wassersteinMoreauEnv_eq_iInf_norm, EReal.eq_bot_iff_forall_lt]
      intro M
      let A : ℝ := -hCγ.minEigenvalue
      let B : ℝ := |2 * γ * ⟪w, v⟫_ℝ|
      let K : ℝ := |γ * ‖w‖ ^ 2| + |M| + 1
      have hA : 0 < A := neg_pos.mpr hlam_neg
      let θ : ℝ := (B + K + 1) / A + 1
      have hθ1 : 1 ≤ θ := le_add_of_nonneg_left (div_nonneg (by positivity) hA.le)
      have hAθ : B + K + 1 ≤ A * θ := by
        have h1 : A * θ = B + K + 1 + A := by
          dsimp only [θ]; rw [mul_add, mul_div_cancel₀ _ hA.ne', mul_one]
        linarith
      refine (iInf_le _ (θ • v)).trans_lt ?_
      rw [EReal.coe_lt_coe_iff, hray w θ]
      have hquad_neg : hCγ.minEigenvalue * θ ^ 2 = -(A * θ ^ 2) := by dsimp [A]; ring
      have hlin_bd : -(2 * γ * ⟪w, v⟫_ℝ * θ) ≤ B * θ := by
        have h1 := neg_abs_le (2 * γ * ⟪w, v⟫_ℝ); nlinarith [abs_nonneg (2 * γ * ⟪w, v⟫_ℝ)]
      have hsq_ge : B * θ + K + 1 ≤ A * θ ^ 2 := by
        have h1 : (B + K + 1) * θ ≤ (A * θ) * θ := mul_le_mul_of_nonneg_right hAθ (by linarith)
        nlinarith [abs_nonneg (2 * γ * ⟪w, v⟫_ℝ), abs_nonneg (γ * ‖w‖ ^ 2), abs_nonneg M]
      linarith [le_abs_self (γ * ‖w‖ ^ 2), neg_abs_le M]
    · have hγ_eq : γ = (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue := by
        have h := minEigenvalue_smul_one_sub hC γ; rw [hlam_zero] at h; linarith
      have hγ_ne : γ ≠ 0 := hγ_eq ▸ hC_max
      filter_upwards [ae_inner_ne_zero_of_absolutelyContinuous hAC hv_ne] with w hw_ne
      rw [Optimization.wassersteinMoreauEnv_eq_iInf_norm, EReal.eq_bot_iff_forall_lt]
      intro M
      have ha_ne : 2 * γ * ⟪w, v⟫_ℝ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hγ_ne) hw_ne
      let θ : ℝ := (γ * ‖w‖ ^ 2 - M + 1) / (2 * γ * ⟪w, v⟫_ℝ)
      refine (iInf_le _ (θ • v)).trans_lt ?_
      rw [EReal.coe_lt_coe_iff, hray w θ, hlam_zero]
      have hcancel : 2 * γ * ⟪w, v⟫_ℝ * θ = γ * ‖w‖ ^ 2 - M + 1 := mul_div_cancel₀ _ ha_ne
      linarith
  have hcongr :
      (fun w ↦ (-Optimization.wassersteinMoreauEnv (quadFormEval C) γ w).toENNReal) =ᵐ[P₀]
        fun _ ↦ ⊤ := hae_bot.mono fun w hw ↦ by dsimp only; rw [hw]; simp
  rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

/-- Exact characterization `⊥ < 𝔼_{P₀}[ϕ(γ, w)] ↔ γ I - C ≻ 0` under Assumption 1 (`P₀ ≪ volume`)
and `λ_max(C) ≠ 0`. -/
theorem bot_lt_extendedIntegral_wassersteinMoreauEnv_quadFormEval_iff
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0) (γ : ℝ) :
    ⊥ < Optimization.extendedIntegral P₀
        (Optimization.wassersteinMoreauEnv (quadFormEval C) γ) ↔
      (γ • 1 - C).PosDef := by
  refine ⟨fun hlt ↦ ?_, bot_lt_extendedIntegral_wassersteinMoreauEnv_quadFormEval_of_posDef hP₀⟩
  by_contra hnot_pd
  rw [extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_bot_of_not_posDef
    hP₀ hAC hC hC_max hnot_pd] at hlt
  exact lt_irrefl _ hlt

/-- Identification of the dual feasible multiplier set with
`{γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}`. -/
theorem dualFeasible_quadFormEval_eq
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0) :
    {γ : ℝ | 0 ≤ γ ∧
        ⊥ < Optimization.extendedIntegral P₀
          (Optimization.wassersteinMoreauEnv (quadFormEval C) γ)} =
      {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef} := by
  ext γ; simp [bot_lt_extendedIntegral_wassersteinMoreauEnv_quadFormEval_iff hP₀ hAC hC hC_max]

end NotPosDefCase

/-- Nonemptiness of `{γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}` (witnessed by `max λ_max(C) 0 + 1`). -/
theorem nonempty_dualFeasible_quadFormEval {ι_x : Type*} [Finite ι_x] [DecidableEq ι_x]
    [Nonempty ι_x] {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) :
    {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}.Nonempty := by
  have := Fintype.ofFinite ι_x
  let γ₀ : ℝ := max (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue 0 + 1
  refine ⟨γ₀, ?_, (posDef_smul_one_sub_iff hC γ₀).mpr ?_⟩
  · linarith [le_max_right (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue 0]
  · linarith [le_max_left (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue 0]

end QuadraticMoreauEnvelope

/-! ### Section 4: Strong Duality for Quadratic Worst-Case Expectation Problems -/

section QuadraticStrongDuality
variable {ι_x : Type*} [Fintype ι_x]

/-- **Quadratic weak duality**: for every `P` in the type-2 Wasserstein ball of radius `r ≥ 0`
centered at `P₀` and every `γ ≥ 0` with `γ I - C ≻ 0`,
`𝔼_P[wᵀ C w] ≤ γ (r² - tr(M₀)) + γ² tr(M₀ (γ I - C)⁻¹)`. -/
theorem integral_quadForm_le_quadDualObjective [DecidableEq ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 ≤ r)
    {P : Measure (EuclideanSpace ℝ ι_x)} (hP : P ∈ Optimization.wassersteinMomentBall 2 P₀ r)
    (C : Matrix ι_x ι_x ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hCγ : (γ • 1 - C).PosDef) :
    ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P ≤
      quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C γ := by
  simp only [← quadFormEval_apply]
  have hweak := Optimization.extendedIntegral_le_sub_wassersteinMoreauEnv hr
    (measurable_quadFormEval C) (integrable_quadFormEval hP₀ C) hP hγ
  rw [Optimization.extendedIntegral_coe_eq_integral
      (integrable_quadFormEval_of_mem_wassersteinMomentBall C hP),
    sub_extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_quadDual hP₀ r hCγ,
    EReal.coe_le_coe_iff] at hweak
  exact hweak

/-- Lower boundedness of the dual objective values over `{γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}`. -/
theorem bddBelow_quadDualObjective_image [DecidableEq ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 ≤ r) (C : Matrix ι_x ι_x ℝ) :
    BddBelow (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C ''
      {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}) := by
  refine ⟨∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P₀, ?_⟩
  rintro _ ⟨γ, ⟨hγ, hCγ⟩, rfl⟩
  exact integral_quadForm_le_quadDualObjective hP₀ hr
    (Optimization.self_mem_wassersteinMomentBall hP₀ r) C hγ hCγ

/-- Upper boundedness of the primal quadratic objective values over
`wassersteinMomentBall 2 P₀ r`. -/
theorem bddAbove_quadForm_image_wassersteinMomentBall [Nonempty ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 ≤ r)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) :
    BddAbove ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
      Optimization.wassersteinMomentBall 2 P₀ r) := by
  classical
  obtain ⟨γ₀, hγ₀, hCγ₀⟩ := nonempty_dualFeasible_quadFormEval hC
  refine ⟨quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C γ₀, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact integral_quadForm_le_quadDualObjective hP₀ hr hP C hγ₀ hCγ₀

variable [DecidableEq ι_x] [Nonempty ι_x]

/-- **Theorem 2 (`thm:strong_duality_quadratic`, equality part)**: for `r > 0`, `P₀ ≪ volume`,
and symmetric `C` with `λ_max(C) ≠ 0`, `sup_{P ∈ \mathcal{P}} 𝔼_P[wᵀ C w]` equals
`inf_{γ ≥ 0, γ I ≻ C} (γ (r² - tr(M₀)) + γ² tr(M₀ (γ I - C)⁻¹))`. -/
theorem strong_duality_quadratic_eq
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume)
    {r : ℝ} (hr : 0 < r) {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0) :
    sSup ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
        Optimization.wassersteinMomentBall 2 P₀ r) =
      sInf (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C ''
        {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}) := by
  simp only [← quadFormEval_apply]
  have hfeas := dualFeasible_quadFormEval_eq hP₀ hAC hC hC_max
  have hstrong := strong_duality_wasserstein_euclidean hP₀ hr (measurable_quadFormEval C)
    (fun _ hP ↦ integrable_quadFormEval_of_mem_wassersteinMomentBall C hP)
    (by
      obtain ⟨γ₀, hγ₀, hCγ₀⟩ := nonempty_dualFeasible_quadFormEval hC
      exact ⟨γ₀, hγ₀, (bot_lt_extendedIntegral_wassersteinMoreauEnv_quadFormEval_iff
        hP₀ hAC hC hC_max γ₀).mpr hCγ₀⟩)
  rw [hstrong, hfeas]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor <;>
    (rintro ⟨γ, ⟨hγ, hCγ⟩, rfl⟩; refine ⟨γ, ⟨hγ, hCγ⟩, ?_⟩
     rw [integral_toReal_wassersteinMoreauEnv_quadFormEval_of_posDef hP₀ hCγ,
       quadDualObjective_def]; ring)

/-- **Theorem 2 (`thm:strong_duality_quadratic`)**: under `r > 0`, Assumption 1 (`P₀ ≪ volume`),
and `λ_max(C) ≠ 0` (`C` symmetric), the primal quadratic worst-case expectation and the
one-dimensional convex dual problem have nonempty feasible sets, finite optimal values, and equal
optimal values (`eq:quadratic` = `eq:quad_SDP_reform`). -/
theorem strong_duality_quadratic
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume)
    {r : ℝ} (hr : 0 < r) {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0) :
    ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
        Optimization.wassersteinMomentBall 2 P₀ r).Nonempty ∧
      BddAbove ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
        Optimization.wassersteinMomentBall 2 P₀ r) ∧
      (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C ''
        {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}).Nonempty ∧
      BddBelow (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C ''
        {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}) ∧
      sSup ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
          Optimization.wassersteinMomentBall 2 P₀ r) =
        sInf (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C ''
          {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - C).PosDef}) :=
  ⟨⟨_, ⟨P₀, Optimization.self_mem_wassersteinMomentBall hP₀ r, rfl⟩⟩,
    bddAbove_quadForm_image_wassersteinMomentBall hP₀ hr.le hC,
    (nonempty_dualFeasible_quadFormEval hC).image _,
    bddBelow_quadDualObjective_image hP₀ hr.le C,
    strong_duality_quadratic_eq hP₀ hAC hr hC hC_max⟩

end QuadraticStrongDuality

end Papers.arxiv_2304_06783
