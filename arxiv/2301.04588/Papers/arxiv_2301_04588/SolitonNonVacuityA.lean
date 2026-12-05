module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.EvolutionCaseA
public import Papers.arxiv_2301_04588.SolitonScattering
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Example 1, Case (A): Joint Non-Vacuity Witness for Theorem 1

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4.1
  (Theorem 1, `main.tex`, lines 443–449) and
  Example 1, Case (A) (`\label{exm1}`, `main.tex`, lines 572–597).
- Declarations: `solitonAU`, `solitonAU_def`, `theorem1_evolution_caseA_example1`.

## Mathematical summary
Verifies every hypothesis of `theorem1_evolution_caseA` jointly on `exampleSolitonParams` with
$A_1 \equiv 1$, $\alpha_1 \equiv 1$ ($g(t) = 2t$), applying `theorem1_evolution_caseA` directly
alongside `InPotentialClass` and `SatisfiesInitialDecay` under standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588
open Complex Matrix MeasureTheory Filter Topology
public section
noncomputable section

/-- Uniformized one-soliton transmission coefficient
$a(z) = (z - \zeta - i\nu) / (z - \zeta + i\nu)$ on the upper half-plane. -/
def solitonAU (S : SolitonParams) (z : ℂ) : ℂ :=
  (z - ((S.zeta : ℂ) + I * (S.ν : ℂ))) / (z - ((S.zeta : ℂ) - I * (S.ν : ℂ)))

theorem solitonAU_def (S : SolitonParams) (z : ℂ) : solitonAU S z =
    (z - ((S.zeta : ℂ) + I * (S.ν : ℂ))) / (z - ((S.zeta : ℂ) - I * (S.ν : ℂ))) := by rfl

private abbrev TWD (f : ℝ → ℝ → ℂ) (t : ℝ) (l : Filter ℝ) : Prop :=
  Tendsto (fun x ↦ f x t) l (𝓝 0) ∧ Tendsto (fun x ↦ deriv (fun s ↦ f x s) t) l (𝓝 0)

private theorem TWD.cmul {f : ℝ → ℝ → ℂ} {t : ℝ} {l : Filter ℝ} (c : ℂ) (h : TWD f t l) :
    TWD (fun x s ↦ c * f x s) t l :=
  ⟨by simpa only [mul_zero] using h.1.const_mul c,
    by simpa only [deriv_const_mul_field, mul_zero] using h.2.const_mul c⟩

private theorem solitonAU_denom_ne (S : SolitonParams) {z : ℂ} (hz : 0 ≤ z.im) :
    z - ((S.zeta : ℂ) - I * (S.ν : ℂ)) ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h; simp at him; linarith [S.hν]

private theorem solitonAU_holo_cont (S : SolitonParams) :
    DifferentiableOn ℂ (solitonAU S) {z : ℂ | 0 < z.im} ∧
      ContinuousOn (solitonAU S) {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ S.P.ρ < |z.re|)} := by
  rw [show solitonAU S = _ from funext (solitonAU_def S)]
  exact ⟨fun _ hz ↦ (((differentiableAt_id (𝕜 := ℂ)).sub_const _).div
      ((differentiableAt_id (𝕜 := ℂ)).sub_const _)
      (solitonAU_denom_ne S hz.le)).differentiableWithinAt,
    (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      fun _ hz ↦ solitonAU_denom_ne S (hz.elim le_of_lt fun h ↦ le_of_eq h.1.symm)⟩

private theorem soliton_ab_cont (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    ContinuousOn (fun ξ : ℝ ↦ (solitonScatteringData S g).a (ξ : ℂ) t) (continuousSpectrum S.P.ρ) ∧
    ContinuousOn (fun ξ : ℝ ↦ (solitonScatteringData S g).b (ξ : ℂ) t)
      (continuousSpectrum S.P.ρ) := by
  refine ⟨?_, by simp only [solitonScatteringData_b]; exact continuousOn_const⟩
  have hcomp : ∀ (T : Set ℝ) (f : ℝ → ℝ), ContinuousOn f T →
      (∀ s ∈ T, (solitonScatteringData S g).a (s : ℂ) t = solitonAU S (f s : ℂ)) →
      ContinuousOn (fun s : ℝ ↦ (solitonScatteringData S g).a (s : ℂ) t) T := fun T f hf heq ↦
    ContinuousOn.congr (by
      rw [show (fun s : ℝ ↦ solitonAU S (f s : ℂ)) = _ from funext fun s ↦ solitonAU_def S _]
      have hfc : ContinuousOn (fun s ↦ (f s : ℂ)) T :=
        Complex.continuous_ofReal.comp_continuousOn hf
      exact (hfc.sub continuousOn_const).div (hfc.sub continuousOn_const)
        fun _ _ ↦ solitonAU_denom_ne S (by simp)) heq
  rw [show continuousSpectrum S.P.ρ = Set.Iic (-S.P.ρ) ∪ Set.Ici S.P.ρ from
    Set.ext fun _ ↦ mem_continuousSpectrum_iff]
  have hsq : ∀ T : Set ℝ, ContinuousOn (fun s : ℝ ↦ Real.sqrt (s ^ 2 - S.P.ρ ^ 2)) T := fun _ ↦
    ((continuousOn_id.pow 2).sub continuousOn_const).sqrt
  refine (hcomp _ (fun s ↦ s - Real.sqrt (s ^ 2 - S.P.ρ ^ 2)) (continuousOn_id.sub (hsq _))
      fun s hs ↦ by
        rw [solitonScatteringData_a, solitonA_def, solitonAU_def,
          solitonSpectralZ_cont S.P.hρ (mem_continuousSpectrum_iff.mpr (Or.inl hs)), spectralP_def,
          ite_eq_right_iff.mpr fun h ↦ by linarith [S.P.hρ, show s ≤ -S.P.ρ from hs],
          ← sub_eq_add_neg]).union_of_isClosed
    (hcomp _ (fun s ↦ s + Real.sqrt (s ^ 2 - S.P.ρ ^ 2)) (continuousOn_id.add (hsq _))
      fun s hs ↦ by
        rw [solitonScatteringData_a, solitonA_def, solitonAU_def,
          solitonSpectralZ_cont S.P.hρ (mem_continuousSpectrum_iff.mpr (Or.inr hs)), spectralP_def,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [S.P.hρ, show S.P.ρ ≤ s from hs]) h])
    isClosed_Iic isClosed_Ici

private theorem solitonA_zero_imp (S : SolitonParams) {y : ℝ} (hy : solitonA S (y : ℂ) = 0) :
    y = S.zeta := by
  have hz_im : 0 ≤ (solitonSpectralZ S.P.ρ (y : ℂ)).im := by
    rw [solitonSpectralZ_def]; split_ifs <;> simp [discreteP_def, Real.sqrt_nonneg]
  rw [solitonA_def, div_eq_zero_iff] at hy
  have hnum := sub_eq_zero.mp (hy.resolve_right (solitonAU_denom_ne S hz_im))
  rw [solitonSpectralZ_def] at hnum; split_ifs at hnum
  · simpa [discreteP_def] using congrArg Complex.re hnum
  · have him := congrArg Complex.im hnum; simp at him; linarith [S.hν]

private theorem soliton_c_reg (S : SolitonParams) {g : ℝ → ℝ} (hg : ∀ t, DifferentiableAt ℝ g t)
    (m : Fin 1) (t : ℝ) :
    (solitonScatteringData S g).c m t ≠ 0 ∧
      DifferentiableAt ℝ ((solitonScatteringData S g).c m) t := by
  refine ⟨by rw [solitonScatteringData_c]; exact mul_ne_zero (mul_ne_zero (div_ne_zero
      (mul_ne_zero I_ne_zero S.zeta_sub_I_nu_ne_zero) S.rho_ne_zero)
      (Complex.ofReal_ne_zero.mpr S.hc.ne')) (Complex.exp_ne_zero _), ?_⟩
  rw [show (solitonScatteringData S g).c m = _ from funext (solitonScatteringData_c S g m)]
  exact (differentiableAt_const _).mul ((((differentiableAt_const _).sub
    ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)).add
    ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)).sub
    (Complex.ofRealCLM.differentiableAt.comp t (hg t))).cexp

private def solQ (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t

private theorem solQ_props (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    0 < solQ S g x t ∧ solQ S g x t < 1 ∧
      1 - solQ S g x t = Real.exp (S.ν * x) / solitonDenom S g x t := by
  have h1 : 1 - solQ S g x t = Real.exp (S.ν * x) / solitonDenom S g x t := by
    dsimp only [solQ]; rw [one_sub_div (solitonDenom_pos S g x t).ne', solitonDenom_def]; ring
  have hpos : 0 < 1 - solQ S g x t := h1 ▸ div_pos (Real.exp_pos _) (solitonDenom_pos S g x t)
  exact ⟨div_pos (mul_pos S.hc (Real.exp_pos _)) (solitonDenom_pos S g x t), by linarith, h1⟩

private theorem inv_denom_bounds (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (solitonDenom S g x t)⁻¹ ≤ Real.exp (-S.ν * x) ∧
    (solitonDenom S g x t)⁻¹ ≤
      (S.c * Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹ * Real.exp (S.ν * x) ∧
    ‖(solitonDenom S g x t : ℂ)⁻¹‖ ≤ max 1 (S.c * Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹ := by
  have h1 : (solitonDenom S g x t)⁻¹ ≤ Real.exp (-S.ν * x) := by
    rw [show Real.exp (-S.ν * x) = (Real.exp (S.ν * x))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
    exact inv_anti₀ (Real.exp_pos _)
      (by rw [solitonDenom_def]; exact le_add_of_nonneg_right (by positivity [S.hc]))
  have h2 : (solitonDenom S g x t)⁻¹ ≤
      (S.c * Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹ * Real.exp (S.ν * x) :=
    (inv_anti₀ (mul_pos S.hc (Real.exp_pos _)) (by
      rw [solitonDenom_def]; exact le_add_of_nonneg_left (Real.exp_pos _).le)).trans (le_of_eq <| by
        rw [mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg, mul_assoc S.c⁻¹, ← Real.exp_add]
        congr 2; ring)
  refine ⟨h1, h2, ?_⟩
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (solitonDenom_pos S g x t).le]
  rcases le_total 0 x with hx | hx
  · exact h1.trans ((Real.exp_le_one_iff.mpr (by nlinarith [S.hν])).trans (le_max_left _ _))
  · exact h2.trans ((mul_le_of_le_one_right (by positivity [S.hc])
      (Real.exp_le_one_iff.mpr (by nlinarith [S.hν]))).trans (le_max_right _ _))

private theorem tendsto_solQ_inv (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ solQ S g x t) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ 1 - solQ S g x t) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ (solitonDenom S g x t)⁻¹) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ (solitonDenom S g x t)⁻¹) atTop (𝓝 0) ∧
    Integrable (fun x : ℝ ↦ (solitonDenom S g x t)⁻¹) volume := by
  set M := S.c * Real.exp (4 * S.zeta * S.ν * t - g t)
  have hcontInv : Continuous (fun x : ℝ ↦ (solitonDenom S g x t)⁻¹) :=
    (show Continuous (fun x : ℝ ↦ solitonDenom S g x t) by
      simpa only [solitonDenom_def] using by fun_prop).inv₀ fun x ↦ (solitonDenom_pos S g x t).ne'
  have hmulB : ∀ {a c : ℝ}, 0 < c → Tendsto (fun x ↦ a * Real.exp (c * x)) atBot (𝓝 0) := by
    intro a c hc; simpa only [mul_zero, Function.comp_def, id_eq] using
      (tendsto_const_nhds (x := a)).mul
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hc tendsto_id))
  have hmulT : ∀ {a c : ℝ}, c < 0 → Tendsto (fun x ↦ a * Real.exp (c * x)) atTop (𝓝 0) := by
    intro a c hc; simpa only [mul_zero, Function.comp_def, id_eq] using
      (tendsto_const_nhds (x := a)).mul
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hc tendsto_id))
  have hnn := fun x ↦ inv_nonneg.mpr (solitonDenom_pos S g x t).le
  refine ⟨squeeze_zero (fun x ↦ (solQ_props S g x t).1.le) (fun x ↦ by
      rw [solQ, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left (inv_denom_bounds S g x t).1
        (by positivity [S.hc])).trans (le_of_eq ?_)
      rw [mul_assoc S.c, mul_assoc S.c, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
      (hmulT (a := M) (c := -(2 * S.ν)) (by linarith [S.hν])),
    squeeze_zero (fun x ↦ sub_nonneg.mpr (solQ_props S g x t).2.1.le) (fun x ↦ by
      rw [(solQ_props S g x t).2.2, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left (inv_denom_bounds S g x t).2.1
        (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      (hmulB (a := M⁻¹) (c := 2 * S.ν) (by linarith [S.hν])),
    squeeze_zero hnn (fun x ↦ (inv_denom_bounds S g x t).2.1) (hmulB S.hν),
    squeeze_zero hnn (fun x ↦ (inv_denom_bounds S g x t).1)
      (by simpa only [one_mul] using hmulT (a := 1) (c := -S.ν) (neg_lt_zero.mpr S.hν)), ?_⟩
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact IntegrableOn.union
    (((integrableOn_exp_mul_Iic S.hν 0).const_mul M⁻¹).mono' hcontInv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hnn x)]; exact (inv_denom_bounds S g x t).2.1))
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr S.hν) 0).mono' hcontInv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hnn x)]; exact (inv_denom_bounds S g x t).1))

private theorem tendsto_mul_zero_bd {f g : ℝ → ℂ} {l : Filter ℝ} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) (hg : Tendsto g l (𝓝 0)) : Tendsto (fun x ↦ f x * g x) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hC : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [Metric.tendsto_nhds.mp hg (ε / max C 1) (div_pos hε hC)] with x hx
  rw [dist_zero_right] at hx ⊢
  calc ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ max C 1 * ‖g x‖ :=
        mul_le_mul_of_nonneg_right ((hf x).trans (le_max_left _ _)) (norm_nonneg _)
    _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left hx hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private theorem tendsto_convex_sub (S : SolitonParams) {g : ℝ → ℝ}
    (hg : ∀ t, DifferentiableAt ℝ g t) {u v e : ℝ → ℂ} (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) (he : ∀ x, ‖e x‖ ≤ 1) :
    (∀ x, ‖(u t * ((1 - solQ S g x t : ℝ) : ℂ) + v t * (solQ S g x t : ℂ)) * e x‖ ≤
      ‖u t‖ + ‖v t‖) ∧
    TWD (fun x s ↦ (u s * ((1 - solQ S g x s : ℝ) : ℂ) + v s * (solQ S g x s : ℂ)) * e x -
      v s * e x) t atBot ∧
    TWD (fun x s ↦ (u s * ((1 - solQ S g x s : ℝ) : ℂ) + v s * (solQ S g x s : ℂ)) * e x -
      u s * e x) t atTop := by
  have hdq : ∀ x, HasDerivAt (fun s ↦ (solQ S g x s : ℂ)) (((4 * S.zeta * S.ν - deriv g t : ℝ) : ℂ)
      * (((1 - solQ S g x t) * solQ S g x t : ℝ) : ℂ)) t := fun x ↦ by
    have hnum := ((((hasDerivAt_id t).const_mul (4 * S.zeta * S.ν)).const_add
      (-S.ν * x)).fun_sub (hg t).hasDerivAt).exp.const_mul S.c
    have hD := (solitonDenom_pos S g x t).ne'
    have hreal : HasDerivAt (fun s ↦ solQ S g x s)
        ((4 * S.zeta * S.ν - deriv g t) * ((1 - solQ S g x t) * solQ S g x t)) t := by
      refine (hnum.div ((hnum.const_add (Real.exp (S.ν * x))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [solitonDenom_def]; rfl))
        hD).congr_deriv ?_
      rw [(solQ_props S g x t).2.2]; dsimp only [solQ, id_eq]
      rw [div_mul_div_comm, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero 2 hD) (mul_ne_zero hD hD),
        solitonDenom_def]; ring
    simpa only [Complex.ofReal_mul] using hreal.ofReal_comp
  have hof : ∀ {f : ℝ → ℝ} {l : Filter ℝ}, Tendsto f l (𝓝 0) →
      Tendsto (fun x ↦ (f x : ℂ)) l (𝓝 0) := fun hf ↦ by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hf
  have hstep : ∀ {C : ℝ → ℂ} (w : ℝ → ℝ → ℂ) {dw : ℝ → ℂ} {l : Filter ℝ},
      DifferentiableAt ℝ C t → (∀ x, HasDerivAt (fun s ↦ w x s) (dw x) t) →
      Tendsto (fun x ↦ w x t) l (𝓝 0) → Tendsto dw l (𝓝 0) →
      TWD (fun x s ↦ C s * w x s * e x) t l := fun {C} w {dw l} hC hdw hw hdwL ↦ by
    have h1 : Tendsto (fun x ↦ deriv C t * w x t + C t * dw x) l (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hw.const_mul (deriv C t)).add (hdwL.const_mul (C t))
    exact ⟨(tendsto_mul_zero_bd he (by simpa only [mul_zero] using hw.const_mul (C t))).congr
        fun _ ↦ by ring,
      (tendsto_mul_zero_bd he h1).congr fun x ↦ by
        rw [((hC.hasDerivAt.fun_mul (hdw x)).mul_const (e x)).deriv]; ring⟩
  have h1qR := (tendsto_solQ_inv S g t).2.1; have hqR := (tendsto_solQ_inv S g t).1
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have h0 := (solQ_props S g x t).1.le; have h1 := (solQ_props S g x t).2.1.le
    calc ‖(u t * ((1 - solQ S g x t : ℝ) : ℂ) + v t * (solQ S g x t : ℂ)) * e x‖
        ≤ ‖u t * ((1 - solQ S g x t : ℝ) : ℂ) + v t * (solQ S g x t : ℂ)‖ * 1 := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (he x) (norm_nonneg _)
      _ ≤ ‖u t‖ * (1 - solQ S g x t) + ‖v t‖ * solQ S g x t := by
          rw [mul_one]; refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
      _ ≤ ‖u t‖ + ‖v t‖ := by nlinarith [norm_nonneg (u t), norm_nonneg (v t)]
  · have hprodB : Tendsto (fun x ↦ (1 - solQ S g x t) * solQ S g x t) atBot (𝓝 0) := by
      simpa only [sub_zero, zero_mul] using
        (h1qR.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1qR)).congr fun _ ↦ by ring
    convert hstep (fun x s ↦ ((1 - solQ S g x s : ℝ) : ℂ)) (hu.fun_sub hv) (fun x ↦ by
        have h := (hdq x).const_sub 1
        rwa [show (fun s ↦ 1 - (solQ S g x s : ℂ)) = fun s ↦ ((1 - solQ S g x s : ℝ) : ℂ) from
          funext fun s ↦ by push_cast; rfl] at h) (hof h1qR) (by simpa only [mul_zero, neg_zero]
        using ((hof hprodB).const_mul (((4 * S.zeta * S.ν - deriv g t : ℝ) : ℂ))).neg) using 1
    ext x s; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
  · have hprodT : Tendsto (fun x ↦ (1 - solQ S g x t) * solQ S g x t) atTop (𝓝 0) := by
      simpa only [sub_zero, one_mul, mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hqR).mul hqR
    convert hstep (fun x s ↦ (solQ S g x s : ℂ)) (hv.fun_sub hu) hdq (hof hqR)
      (by simpa only [mul_zero] using
        (hof hprodT).const_mul (((4 * S.zeta * S.ν - deriv g t : ℝ) : ℂ))) using 1
    ext x s; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring

private theorem solitonPhiPsi_conv (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x s : ℝ) :
    let a := solitonA S ξ; let z := solitonSpectralZ S.P.ρ ξ; let r := (S.P.ρ : ℂ) / z
    let em := Complex.exp (-I * (z - ξ) * (x : ℂ)); let ep := Complex.exp (I * (z - ξ) * (x : ℂ))
    solitonPhiVec S g ξ x s 0 = (a * ((1 - solQ S g x s : ℝ) : ℂ) + 1 * (solQ S g x s : ℂ)) * em ∧
    solitonPhiVec S g ξ x s 1 =
      ((I * r * a * Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) *
        ((1 - solQ S g x s : ℝ) : ℂ) +
      (I * r * Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) *
        (solQ S g x s : ℂ)) * em ∧
    solitonPsiVec S g ξ x s 0 =
      ((-I * r * Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) *
        ((1 - solQ S g x s : ℝ) : ℂ) +
      (-I * r * a * Complex.exp (-I * (S.P.αMinus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) *
        (solQ S g x s : ℂ)) * ep ∧
    solitonPsiVec S g ξ x s 1 =
      (1 * ((1 - solQ S g x s : ℝ) : ℂ) + a * (solQ S g x s : ℂ)) * ep := by
  have hconv : ∀ (u v E : ℂ), (u * (Real.exp (S.ν * x) : ℂ) +
      v * ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * s - g s) : ℂ))) /
      (solitonDenom S g x s : ℂ) * E =
      (u * ((1 - solQ S g x s : ℝ) : ℂ) + v * (solQ S g x s : ℂ)) * E := fun u v E ↦ by
    rw [(solQ_props S g x s).2.2, Complex.ofReal_div]; dsimp only [solQ]
    rw [Complex.ofReal_div, Complex.ofReal_mul]; ring
  exact ⟨by rw [solitonPhiVec_def, vecTwo_zero, ← hconv]; ring,
    by rw [solitonPhiVec_def, vecTwo_one, ← hconv]; ring,
    by rw [solitonPsiVec_def, vecTwo_zero, ← hconv]; ring,
    by rw [solitonPsiVec_def, vecTwo_one, ← hconv]; ring⟩

private theorem soliton_jost_twd (S : SolitonParams) {g : ℝ → ℝ} (hg : ∀ t, DifferentiableAt ℝ g t)
    {ξ p : ℂ} (wM wP : ℝ → ℂ) (t : ℝ) (hsub : solitonSpectralZ S.P.ρ ξ - ξ = p)
    (hrat : (ξ - p) / (S.P.ρ : ℂ) = (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ ξ)
    (hwM : ∀ x, ‖wM x * Complex.exp (-I * p * (x : ℂ))‖ ≤ 1)
    (hwP : ∀ x, ‖wP x * Complex.exp (I * p * (x : ℂ))‖ ≤ 1) :
    (∀ i, ∃ C, ∀ x, ‖wM x * solitonPhiVec S g ξ x t i‖ ≤ C) ∧
    (∀ i, ∃ C, ∀ x, ‖wP x * solitonPsiVec S g ξ x t i‖ ≤ C) ∧
    (∀ i,
      TWD (fun x s ↦ wM x * (solitonPhiVec S g ξ x s i -
        col0 (S.P.jostModelMinus ξ p x s) i)) t atBot ∧
      TWD (fun x s ↦ wP x * (solitonPsiVec S g ξ x s i -
        solitonA S ξ * col1 (S.P.jostModelMinus ξ p x s) i)) t atBot ∧
      TWD (fun x s ↦ wM x * (solitonPhiVec S g ξ x s i -
        solitonA S ξ * col0 (S.P.jostModelPlus ξ p x s) i)) t atTop ∧
      TWD (fun x s ↦ wP x * (solitonPsiVec S g ξ x s i -
        col1 (S.P.jostModelPlus ξ p x s) i)) t atTop) := by
  set a := solitonA S ξ; set r := (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ ξ
  set em := fun x : ℝ ↦ wM x * Complex.exp (-I * p * (x : ℂ))
  set ep := fun x : ℝ ↦ wP x * Complex.exp (I * p * (x : ℂ))
  have hde : ∀ c d : ℂ, DifferentiableAt ℝ (fun s : ℝ ↦ Complex.exp (c + d * (s : ℂ))) t :=
    fun _ _ ↦ ((differentiableAt_const _).add
      ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)).cexp
  have hph_d : ∀ α : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.exp (I * (α : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) t := fun α ↦ by
    simpa only [sub_eq_add_neg, neg_mul] using hde (I * (α : ℂ)) (-(2 * I * (S.P.ρ : ℂ) ^ 2))
  have hC0 := tendsto_convex_sub S hg (u := fun _ ↦ a) (v := fun _ ↦ 1) t (differentiableAt_const _)
    (differentiableAt_const _) hwM
  have hC1 := tendsto_convex_sub S hg
    (u := fun s ↦ I * r * a * Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)))
    (v := fun s ↦ I * r * Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)))
    t ((differentiableAt_const _).mul (hph_d _)) ((differentiableAt_const _).mul (hph_d _)) hwM
  have hC2 := tendsto_convex_sub S hg
    (u := fun s ↦ -I * r * Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)))
    (v := fun s ↦ -I * r * a * Complex.exp (-I * (S.P.αMinus : ℂ) +
      2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)))
    t ((differentiableAt_const _).mul (hde _ _)) ((differentiableAt_const _).mul (hde _ _)) hwP
  have hC3 := tendsto_convex_sub S hg (u := fun _ ↦ 1) (v := fun _ ↦ a) t (differentiableAt_const _)
    (differentiableAt_const _) hwP
  have hE : ∀ α x s, wM x * col0 (jostModelMatrix S.P.ρ α ξ p x s) 0 = 1 * em x ∧
      wM x * col0 (jostModelMatrix S.P.ρ α ξ p x s) 1 =
        (I * r * Complex.exp (I * (α : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) * em x ∧
      wP x * col1 (jostModelMatrix S.P.ρ α ξ p x s) 0 =
        (-I * r * Complex.exp (-I * (α : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) * ep x ∧
      wP x * col1 (jostModelMatrix S.P.ρ α ξ p x s) 1 = 1 * ep x := fun α x s ↦ by
    simp only [jostModelMatrix_def, matrixTwo_mul, col0_matrixTwo, col1_matrixTwo,
      vecTwo_zero, vecTwo_one, mul_zero, add_zero, zero_add, one_mul, em, ep]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · rw [show I * (ξ - p) / (S.P.ρ : ℂ) = I * ((ξ - p) / (S.P.ρ : ℂ)) by ring, hrat]; ring
    · rw [show -I * (ξ - p) / (S.P.ρ : ℂ) = -I * ((ξ - p) / (S.P.ρ : ℂ)) by ring, hrat]; ring
  have hP := fun x s ↦ solitonPhiPsi_conv S g ξ x s
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact ⟨_, fun x ↦ by rw [(hP x t).1, hsub, mul_left_comm]; exact hC0.1 x⟩
    · exact ⟨_, fun x ↦ by rw [(hP x t).2.1, hsub, mul_left_comm]; exact hC1.1 x⟩
  · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact ⟨_, fun x ↦ by rw [(hP x t).2.2.1, hsub, mul_left_comm]; exact hC2.1 x⟩
    · exact ⟨_, fun x ↦ by rw [(hP x t).2.2.2, hsub, mul_left_comm]; exact hC3.1 x⟩
  · simp only [BoundaryParams.jostModelMinus_def, BoundaryParams.jostModelPlus_def]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · convert hC0.2.1 using 1; ext x s; rw [mul_sub, (hP x s).1, hsub, (hE _ _ _).1]; ring
    · convert hC1.2.1 using 1; ext x s; rw [mul_sub, (hP x s).2.1, hsub, (hE _ _ _).2.1]; ring
    · convert hC2.2.1 using 1; ext x s
      rw [mul_sub, (hP x s).2.2.1, hsub, mul_left_comm (wP x) a, (hE _ _ _).2.2.1]; ring
    · convert hC3.2.1 using 1; ext x s
      rw [mul_sub, (hP x s).2.2.2, hsub, mul_left_comm (wP x) a, (hE _ _ _).2.2.2]; ring
    · convert hC0.2.2 using 1; ext x s
      rw [mul_sub, (hP x s).1, hsub, mul_left_comm (wM x) a, (hE _ _ _).1]; ring
    · convert hC1.2.2 using 1; ext x s
      rw [mul_sub, (hP x s).2.1, hsub, mul_left_comm (wM x) a, (hE _ _ _).2.1]; ring
    · convert hC2.2.2 using 1; ext x s; rw [mul_sub, (hP x s).2.2.1, hsub, (hE _ _ _).2.2.1]; ring
    · convert hC3.2.2 using 1; ext x s; rw [mul_sub, (hP x s).2.2.2, hsub, (hE _ _ _).2.2.2]; ring

private theorem solitonCont_asymp (S : SolitonParams) {g : ℝ → ℝ}
    (hg : ∀ t, DifferentiableAt ℝ g t) {ξ : ℝ} (hξ : ξ ∈ continuousSpectrum S.P.ρ) (t : ℝ) :
    (∀ i, ∃ C, ∀ x, ‖solitonPhiVec S g (ξ : ℂ) x t i‖ ≤ C) ∧
    (∀ i, ∃ C, ∀ x, ‖solitonPsiVec S g (ξ : ℂ) x t i‖ ≤ C) ∧
    (∀ i,
      TWD (fun x s ↦ col0 (solitonFMinus S g (ξ : ℂ) x s) i -
        col0 (S.P.jostModelMinus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) i) t atBot ∧
      TWD (fun x s ↦ col1 (solitonFMinus S g (ξ : ℂ) x s) i -
        col1 (S.P.jostModelMinus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) i) t atBot ∧
      TWD (fun x s ↦ col0 (solitonFPlus S g (ξ : ℂ) x s) i -
        col0 (S.P.jostModelPlus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) i) t atTop ∧
      TWD (fun x s ↦ col1 (solitonFPlus S g (ξ : ℂ) x s) i -
        col1 (S.P.jostModelPlus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) i) t atTop) := by
  have hz := solitonSpectralZ_cont S.P.hρ hξ; have ha_ne := (solitonA_cont_props S hξ).1
  have hz_ne : (ξ : ℂ) + (spectralP S.P.ρ ξ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.ofReal_ne_zero, spectralP_def]
    rcases mem_continuousSpectrum_iff.mp hξ with hL | hR
    · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [S.P.hρ]]
      linarith [S.P.hρ, Real.sqrt_nonneg (ξ ^ 2 - S.P.ρ ^ 2)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [S.P.hρ]) h]
      linarith [S.P.hρ, Real.sqrt_nonneg (ξ ^ 2 - S.P.ρ ^ 2)]
  have h := soliton_jost_twd S hg (ξ := (ξ : ℂ)) (p := (spectralP S.P.ρ ξ : ℂ))
    (fun _ ↦ 1) (fun _ ↦ 1) t (by rw [hz, Complex.ofReal_add]; ring) (by
      have hp2 : (spectralP S.P.ρ ξ : ℂ) ^ 2 = (ξ : ℂ) ^ 2 - (S.P.ρ : ℂ) ^ 2 := by
        exact_mod_cast spectralP_sq S.P.hρ.le hξ
      rw [hz, Complex.ofReal_add, div_eq_div_iff S.rho_ne_zero hz_ne]; linear_combination -hp2)
    (fun x ↦ by rw [one_mul, show -I * (spectralP S.P.ρ ξ : ℂ) * (x : ℂ) =
      I * ((-(spectralP S.P.ρ ξ * x) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal])
    (fun x ↦ by rw [one_mul, show I * (spectralP S.P.ρ ξ : ℂ) * (x : ℂ) =
      I * ((spectralP S.P.ρ ξ * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal])
  simp only [one_mul] at h; refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
  simp only [col0_solitonFMinus, col1_solitonFMinus, col0_solitonFPlus, col1_solitonFPlus,
    Pi.smul_apply, smul_eq_mul]
  exact ⟨(h.2.2 i).1,
    by convert (h.2.2 i).2.1.cmul (solitonA S (ξ : ℂ))⁻¹ using 1; ext x s
       rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul],
    by convert (h.2.2 i).2.2.1.cmul (solitonA S (ξ : ℂ))⁻¹ using 1; ext x s
       rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul],
    (h.2.2 i).2.2.2⟩

private theorem diff_t_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (2 : ℕ) f) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (x, s)) t :=
  ((hf.differentiable (by decide) (x, t)).hasFDerivAt.comp_hasDerivAt t (by
    simpa [Prod.mk_add_mk] using (((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
      (x := t)).const_add (x, (0 : ℝ))).hasDerivAt)).differentiableAt

private theorem hasZSMixed_of_cd {u : ℝ → ℝ → ℂ} {ξ : ℂ} {f : ℝ → ℝ → Fin 2 → ℂ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hspec : ∀ s, SatisfiesSpectralVecAt u ξ (fun y ↦ f y s) x s)
    (hsm : ∀ i : Fin 2, ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2 i)) :
    HasZSMixedDerivAt u ξ f x t := by
  have hfd := fun i ↦ diff_t_cd (hsm i) x t
  have huS : HasDerivAt (fun s ↦ star (u x s)) (star (deriv (fun s ↦ u x s) t)) t := by
    simpa [Function.comp_def, Complex.star_def] using
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  have hUt : entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t =
      matrixTwo 0 (star (deriv (fun s ↦ u x s) t)) (deriv (fun s ↦ u x s) t) 0 := by
    rw [show (fun s ↦ zsSpatialMatrix u ξ x s) = _ from funext (zsSpatialMatrix_def u ξ x),
      entrywiseDeriv_matrixTwo, deriv_const, deriv_const, huS.deriv]
  have hpr : ∀ a b : ℝ, HasDerivAt (fun r : ℝ ↦ (a, r)) ((0 : ℝ), 1) b := fun a b ↦ by
    simpa [Prod.mk_add_mk] using
      (((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt (x := b)).const_add (a, (0 : ℝ))).hasDerivAt
  have hpl : ∀ a b : ℝ, HasDerivAt (fun r : ℝ ↦ (r, b)) ((1 : ℝ), 0) a := fun a b ↦ by
    simpa [Prod.mk_add_mk] using
      (((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt (x := a)).const_add ((0 : ℝ), b)).hasDerivAt
  have hswap : ∀ {h : ℝ × ℝ → ℂ}, ContDiff ℝ (2 : ℕ) h →
      HasDerivAt (fun y ↦ deriv (fun s ↦ h (y, s)) t)
        (deriv (fun s ↦ deriv (fun y ↦ h (y, s)) x) t) x := fun {h} hh ↦ by
    have hd1 := hh.differentiable (by decide)
    have hd2 := (hh.fderiv_right (m := (1 : ℕ)) (by decide)).differentiable (by decide)
    have hxy : HasDerivAt (fun y ↦ deriv (fun s ↦ h (y, s)) t)
        (fderiv ℝ (fderiv ℝ h) (x, t) (1, 0) (0, 1)) x := by
      rw [show (fun y ↦ deriv (fun s ↦ h (y, s)) t) = fun y ↦ fderiv ℝ h (y, t) (0, 1) from
        funext fun y ↦ ((hd1 (y, t)).hasFDerivAt.comp_hasDerivAt t (hpr y t)).deriv]
      exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), 1)).hasFDerivAt.comp_hasDerivAt x
        ((hd2 (x, t)).hasFDerivAt.comp_hasDerivAt x (hpl x t))
    have hyx : HasDerivAt (fun s ↦ deriv (fun y ↦ h (y, s)) x)
        (fderiv ℝ (fderiv ℝ h) (x, t) (0, 1) (1, 0)) t := by
      rw [show (fun s ↦ deriv (fun y ↦ h (y, s)) x) = fun s ↦ fderiv ℝ h (x, s) (1, 0) from
        funext fun s ↦ ((hd1 (x, s)).hasFDerivAt.comp_hasDerivAt x (hpl x s)).deriv]
      exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), 0)).hasFDerivAt.comp_hasDerivAt t
        ((hd2 (x, t)).hasFDerivAt.comp_hasDerivAt t (hpr x t))
    rwa [hyx.deriv, ← (hh.contDiffAt (x := (x, t)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; rfl)).eq (1, 0) (0, 1)]
  rw [hasZSMixedDerivAt_iff]; intro i; have hs := hswap (hsm i)
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hs ⊢
  · rw [show (fun s ↦ deriv (fun y ↦ f y s 0) x) =
        fun s ↦ star (u x s) * f x s 1 - I * ξ * f x s 0 from funext fun s ↦ by
      linear_combination ((satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hspec s)).2.1,
      ((huS.fun_mul (hfd 1).hasDerivAt).fun_sub ((hfd 0).hasDerivAt.const_mul (I * ξ))).deriv] at hs
    convert hs using 1; rw [hUt, zsSpatialMatrix_def, ← eta_vecTwo (f x t)]
    simp only [matrixTwo_mulVec_vecTwo, Pi.add_apply, vecTwo_zero, vecTwo_one]; ring
  · rw [show (fun s ↦ deriv (fun y ↦ f y s 1) x) =
        fun s ↦ u x s * f x s 0 + I * ξ * f x s 1 from funext fun s ↦ by
      linear_combination ((satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hspec s)).2.2,
      ((hu.hasDerivAt.fun_mul (hfd 0).hasDerivAt).fun_add
        ((hfd 1).hasDerivAt.const_mul (I * ξ))).deriv] at hs
    convert hs using 1; rw [hUt, zsSpatialMatrix_def, ← eta_vecTwo (f x t)]
    simp only [matrixTwo_mulVec_vecTwo, Pi.add_apply, vecTwo_zero, vecTwo_one]; ring

private theorem cd_solitonPhi_Psi (S : SolitonParams) {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ) g)
    (ξ : ℂ) (i : Fin 2) :
    ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ solitonPhiVec S g ξ p.1 p.2 i) ∧
      ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ solitonPsiVec S g ξ p.1 p.2 i) := by
  have hEp : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ Real.exp (S.ν * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hEm : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦
      S.c * Real.exp (-S.ν * p.1 + 4 * S.zeta * S.ν * p.2 - g p.2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)).sub (hg.comp contDiff_snd)))
  have hQ : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ (solQ S g p.1 p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hEm.div (show ContDiff ℝ (2 : ℕ)
      (fun p : ℝ × ℝ ↦ solitonDenom S g p.1 p.2) by simpa only [solitonDenom_def] using hEp.add hEm)
      fun p ↦ (solitonDenom_pos S g p.1 p.2).ne')
  have hexp : ContDiff ℝ (2 : ℕ) Complex.exp := Complex.contDiff_exp (𝕜 := ℝ)
  have hcomb : ∀ {c₁ c₂ : ℝ → ℂ}, ContDiff ℝ (2 : ℕ) c₁ → ContDiff ℝ (2 : ℕ) c₂ → ∀ k : ℂ,
      ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦
        (c₁ p.2 * ((1 - solQ S g p.1 p.2 : ℝ) : ℂ) + c₂ p.2 * (solQ S g p.1 p.2 : ℂ)) *
          Complex.exp (k * (p.1 : ℂ))) := fun hc₁ hc₂ k ↦
    (((hc₁.comp contDiff_snd).mul (show ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦
        ((1 - solQ S g p.1 p.2 : ℝ) : ℂ)) by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using contDiff_const.sub hQ)).add
      ((hc₂.comp contDiff_snd).mul hQ)).mul
      (hexp.comp ((contDiff_const (c := k)).mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
  have hph : ∀ a b : ℂ, ContDiff ℝ (2 : ℕ) (fun s : ℝ ↦ Complex.exp (a + b * (s : ℂ))) :=
    fun _ _ ↦ hexp.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hwp (α : ℝ) : ContDiff ℝ (2 : ℕ) (fun s : ℝ ↦
      Complex.exp (I * (α : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ))) := by
    simpa only [sub_eq_add_neg, neg_mul] using hph (I * (α : ℂ)) (-(2 * I * (S.P.ρ : ℂ) ^ 2))
  have hP := fun p : ℝ × ℝ ↦ solitonPhiPsi_conv S g ξ p.1 p.2
  constructor <;> fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · rw [show (fun p : ℝ × ℝ ↦ solitonPhiVec S g ξ p.1 p.2 0) = _ from funext fun p ↦ (hP p).1]
    exact hcomb contDiff_const contDiff_const _
  · rw [show (fun p : ℝ × ℝ ↦ solitonPhiVec S g ξ p.1 p.2 1) = _ from funext fun p ↦ (hP p).2.1]
    exact hcomb (contDiff_const.mul (hwp S.P.αPlus)) (contDiff_const.mul (hwp S.P.αMinus)) _
  · rw [show (fun p : ℝ × ℝ ↦ solitonPsiVec S g ξ p.1 p.2 0) = _ from funext fun p ↦ (hP p).2.2.1]
    exact hcomb (contDiff_const.mul (hph _ _)) (contDiff_const.mul (hph _ _)) _
  · rw [show (fun p : ℝ × ℝ ↦ solitonPsiVec S g ξ p.1 p.2 1) = _ from funext fun p ↦ (hP p).2.2.2]
    exact hcomb contDiff_const contDiff_const _

private theorem hasZSMixed_smul {u : ℝ → ℝ → ℂ} {ξ c : ℂ} {f : ℝ → ℝ → Fin 2 → ℂ} {x t : ℝ}
    (hfd : ∀ y i, DifferentiableAt ℝ (fun s ↦ f y s i) t) (hf : HasZSMixedDerivAt u ξ f x t) :
    HasZSMixedDerivAt u ξ (fun y s ↦ c • f y s) x t := by
  rw [hasZSMixedDerivAt_iff] at hf ⊢; intro i
  have hdm : ∀ y j, deriv (fun s ↦ (c • f y s) j) t = c * deriv (fun s ↦ f y s j) t := fun y j ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using ((hfd y j).hasDerivAt.const_mul c).deriv
  rw [show (fun y ↦ deriv (fun s ↦ (c • f y s) i) t) = _ from funext fun y ↦ hdm y i]
  refine ((hf i).const_mul c).congr_deriv ?_
  rw [hdm x 0, hdm x 1, ← vecTwo_smul, mulVec_smul, mulVec_smul, ← smul_add]; rfl

private theorem tendsto_zsTime_sub (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (t : ℝ) :
    (∀ i j, Tendsto (fun x ↦
      (zsTimeMatrix (solitonU S g) ξ x t - zsTimeMatrixAsymp S.P.ρ S.P.αMinus ξ t) i j)
      atBot (𝓝 0)) ∧
    (∀ i j, Tendsto (fun x ↦
      (zsTimeMatrix (solitonU S g) ξ x t - zsTimeMatrixAsymp S.P.ρ S.P.αPlus ξ t) i j)
      atTop (𝓝 0)) := by
  obtain ⟨huB, huT, huxB, huxT⟩ := solitonU_tendsto_asymp S g t
  have haux : ∀ {α : ℝ} {l : Filter ℝ},
      Tendsto (fun x ↦ solitonU S g x t) l
        (𝓝 ((S.P.ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)))) →
      Tendsto (fun x ↦ deriv (fun y ↦ solitonU S g y t) x) l (𝓝 0) → ∀ i j, Tendsto (fun x ↦
        (zsTimeMatrix (solitonU S g) ξ x t - zsTimeMatrixAsymp S.P.ρ α ξ t) i j) l (𝓝 0) := by
    intro α l hu hux i j
    set uInf : ℂ := (S.P.ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
    have hnorm : Tendsto (fun x ↦ (‖solitonU S g x t‖ : ℂ) ^ 2) l (𝓝 ((S.P.ρ : ℂ) ^ 2)) := by
      have h1 : ‖uInf‖ = S.P.ρ := by
        simp only [uInf, norm_mul, Complex.norm_real, Real.norm_of_nonneg S.P.hρ.le,
          show I * (α : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) =
            I * ((α - 2 * S.P.ρ ^ 2 * t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      simpa only [Function.comp_def, h1] using
        ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hu).pow 2
    have huS : Tendsto (fun x ↦ star (solitonU S g x t)) l (𝓝 (star uInf)) := by
      simpa only [Function.comp_def, Complex.star_def, Complex.conjCLE_apply] using
        Complex.conjCLE.continuous.continuousAt.tendsto.comp hu
    have huxS : Tendsto (fun x ↦ star (deriv (fun y ↦ solitonU S g y t) x)) l (𝓝 0) := by
      simpa only [Function.comp_def, Complex.star_def, Complex.conjCLE_apply, map_zero] using
        Complex.conjCLE.continuous.continuousAt.tendsto.comp hux
    simp_rw [show ∀ x, zsTimeMatrix (solitonU S g) ξ x t - zsTimeMatrixAsymp S.P.ρ α ξ t =
        matrixTwo (I * ((‖solitonU S g x t‖ : ℂ) ^ 2 - (S.P.ρ : ℂ) ^ 2))
          (-I * star (deriv (fun y ↦ solitonU S g y t) x) -
            2 * ξ * (star (solitonU S g x t) - star uInf))
          (I * deriv (fun y ↦ solitonU S g y t) x - 2 * ξ * (solitonU S g x t - uInf))
          (-I * ((‖solitonU S g x t‖ : ℂ) ^ 2 - (S.P.ρ : ℂ) ^ 2)) from fun x ↦ by
      rw [zsTimeMatrix_def, zsTimeMatrixAsymp_def, matrixTwo_sub, matrixTwo_inj]
      exact ⟨by ring, by ring, by ring, by ring⟩]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
      matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one]
    · convert (hnorm.sub (tendsto_const_nhds (x := (S.P.ρ : ℂ) ^ 2))).const_mul I using 2; ring
    · convert (huxS.const_mul (-I)).sub
        ((huS.sub (tendsto_const_nhds (x := star uInf))).const_mul (2 * ξ)) using 2; ring
    · convert (hux.const_mul I).sub
        ((hu.sub (tendsto_const_nhds (x := uInf))).const_mul (2 * ξ)) using 2; ring
    · convert (hnorm.sub (tendsto_const_nhds (x := (S.P.ρ : ℂ) ^ 2))).const_mul (-I) using 2; ring
  exact ⟨haux (by simpa only [BoundaryParams.bgMinus_def] using huB) huxB,
    haux (by simpa only [BoundaryParams.bgPlus_def] using huT) huxT⟩

private theorem extSourceVec_form (S : SolitonParams) (A₁ α₁ : ℝ → ℂ)
    (k : Fin 1 ⊕ Fin 1) (t : ℝ) :
    (∃ v : Fin 2 → ℂ, ∀ x : ℝ, extSourceVec (fun _ : Fin 1 ↦ solitonGVecA S A₁ α₁) k x t =
        (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹ • v) ∧
    (∃ v : Fin 2 → ℂ, ∀ x : ℝ, extSourceVec (fun _ : Fin 1 ↦ solitonFA S A₁ α₁) k x t =
        (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹ • v) := by
  have hinv : ∀ (c : ℂ) (v : Fin 2 → ℂ), ∃ w : Fin 2 → ℂ, ∀ x : ℝ,
      vecInvolution ((c * (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹) • v) =
        (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹ • w := fun c v ↦
    ⟨star c • vecInvolution v, fun x ↦ by
      rw [← eta_vecTwo v, vecTwo_smul, vecInvolution_vecTwo, vecInvolution_vecTwo,
        vecTwo_smul, vecTwo_smul, vecTwo_inj]
      simp only [star_mul, star_inv₀, Complex.star_def, conj_ofReal]; exact ⟨by ring, by ring⟩⟩
  cases k with
  | inl m => fin_cases m; exact ⟨⟨_, fun x ↦ by rw [extSourceVec_inl, solitonGVecA_def,
      mul_comm _ (_⁻¹), mul_smul]⟩, ⟨_, fun x ↦ by rw [extSourceVec_inl, solitonFA_def,
      mul_comm _ (_⁻¹), mul_smul]⟩⟩
  | inr m => fin_cases m; exact ⟨by simp only [extSourceVec_inr, solitonGVecA_def]; apply hinv,
      by simp only [extSourceVec_inr, solitonFA_def]; apply hinv⟩

private theorem tendsto_laxVec_sub (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (α : ℝ) (ξ ω : ℂ)
    (f E : ℝ → ℝ → Fin 2 → ℂ) (φ : (Fin 1 ⊕ Fin 1) → ℝ → ℝ → ℂ) (w : ℝ → ℂ) (Cw : ℝ) (t : ℝ)
    (l : Filter ℝ) (hE : ∀ x i, deriv (fun s ↦ E x s i) t -
      (zsTimeMatrixAsymp S.P.ρ α ξ t *ᵥ E x t) i = ω * E x t i)
    (hdiff : ∀ x i, DifferentiableAt ℝ (fun s ↦ f x s i) t ∧ DifferentiableAt ℝ (fun s ↦ E x s i) t)
    (hsub : ∀ i, TWD (fun x s ↦ w x * (f x s i - E x s i)) t l)
    (hbd : ∀ i, ∃ C, ∀ x, ‖w x * f x t i‖ ≤ C)
    (hA : ∀ i j, Tendsto (fun x ↦ (zsTimeMatrix (solitonU S (solitonGA A₁)) ξ x t -
      zsTimeMatrixAsymp S.P.ρ α ξ t) i j) l (𝓝 0))
    (hwD : ∀ x, ‖w x * (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹‖ ≤ Cw)
    (hφ : ∀ k, Tendsto (fun x ↦ φ k x t) l (𝓝 0)) :
    ∀ i : Fin 2, Tendsto (fun x ↦ w x * (laxEvolutionVec 1 (solitonU S (solitonGA A₁)) ξ
      (fun _ ↦ solitonFA S A₁ α₁) f φ x t i - ω * E x t i)) l (𝓝 0) := fun i ↦ by
  set g := solitonGA A₁; set F : Fin 1 → ℝ → ℝ → Fin 2 → ℂ := fun _ ↦ solitonFA S A₁ α₁
  have hsrc : ∀ k, Tendsto (fun x ↦ w x * (φ k x t * extSourceVec F k x t i)) l (𝓝 0) := fun k ↦ by
    obtain ⟨v, hv⟩ := (extSourceVec_form S A₁ α₁ k t).2
    exact (tendsto_mul_zero_bd (f := fun x ↦ w x * extSourceVec F k x t i) (C := Cw * ‖v i‖)
      (fun x ↦ by
        rw [hv x, Pi.smul_apply, smul_eq_mul, ← mul_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_right (hwD x) (norm_nonneg _)) (hφ k)).congr fun _ ↦ by ring
  simp_rw [show ∀ x, w x * (laxEvolutionVec 1 (solitonU S g) ξ F f φ x t i - ω * E x t i) =
      deriv (fun s ↦ w x * (f x s i - E x s i)) t -
      ((zsTimeMatrix (solitonU S g) ξ x t - zsTimeMatrixAsymp S.P.ρ α ξ t) i 0 * (w x * f x t 0) +
        (zsTimeMatrix (solitonU S g) ξ x t - zsTimeMatrixAsymp S.P.ρ α ξ t) i 1 * (w x * f x t 1)) -
      (zsTimeMatrixAsymp S.P.ρ α ξ t i 0 * (w x * (f x t 0 - E x t 0)) +
        zsTimeMatrixAsymp S.P.ρ α ξ t i 1 * (w x * (f x t 1 - E x t 1))) +
      (w x * (φ (Sum.inl 0) x t * extSourceVec F (Sum.inl 0) x t i) +
        w x * (φ (Sum.inr 0) x t * extSourceVec F (Sum.inr 0) x t i)) from fun x ↦ by
    rw [(((hdiff x i).1.hasDerivAt.fun_sub (hdiff x i).2.hasDerivAt).const_mul (w x)).deriv,
      ← hE x i, laxEvolutionVec_def]
    fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.sub_apply, vecTwo_zero,
      vecTwo_one, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Fintype.sum_sum_type, Fin.sum_univ_one]; ring)]
  obtain ⟨C0, hC0⟩ := hbd 0; obtain ⟨C1, hC1⟩ := hbd 1
  simpa only [add_zero, sub_zero, mul_zero] using
    (((hsub i).2.sub (((tendsto_mul_zero_bd hC0 (hA i 0)).congr fun _ ↦ mul_comm _ _).add
      ((tendsto_mul_zero_bd hC1 (hA i 1)).congr fun _ ↦ mul_comm _ _))).sub
      ((((hsub 0).1).const_mul _).add (((hsub 1).1).const_mul _))).add
      ((hsrc (Sum.inl 0)).add (hsrc (Sum.inr 0)))

private theorem jostModel_ode (S : SolitonParams) (α : ℝ) {ξ p : ℂ}
    (hp : p ^ 2 = ξ ^ 2 - (S.P.ρ : ℂ) ^ 2) (x t : ℝ) :
    (∀ i, deriv (fun s ↦ col0 (jostModelMatrix S.P.ρ α ξ p x s) i) t -
        (zsTimeMatrixAsymp S.P.ρ α ξ t *ᵥ col0 (jostModelMatrix S.P.ρ α ξ p x t)) i =
      (-(I * (S.P.ρ : ℂ) ^ 2 + 2 * I * ξ * p)) * col0 (jostModelMatrix S.P.ρ α ξ p x t) i) ∧
    (∀ i, deriv (fun s ↦ col1 (jostModelMatrix S.P.ρ α ξ p x s) i) t -
        (zsTimeMatrixAsymp S.P.ρ α ξ t *ᵥ col1 (jostModelMatrix S.P.ρ α ξ p x t)) i =
      (I * (S.P.ρ : ℂ) ^ 2 + 2 * I * ξ * p) * col1 (jostModelMatrix S.P.ρ α ξ p x t) i) ∧
    (∀ i, DifferentiableAt ℝ (fun s ↦ col0 (jostModelMatrix S.P.ρ α ξ p x s) i) t ∧
      DifferentiableAt ℝ (fun s ↦ col1 (jostModelMatrix S.P.ρ α ξ p x s) i) t) := by
  have hM := entrywiseDeriv_jostModelMatrix_sub_mul (α := α) S.P.hρ.ne' hp x t
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := congrFun (congrFun hM i) 0
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, col0_zero, col0_one, Matrix.sub_apply,
        entrywiseDeriv_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Fin.sum_univ_two, pauli3_eq_matrixTwo, matrixTwo_zero_zero, matrixTwo_one_zero] at h ⊢
      linear_combination h
  · have h := congrFun (congrFun hM i) 1
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, col1_zero, col1_one, Matrix.sub_apply,
        entrywiseDeriv_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Fin.sum_univ_two, pauli3_eq_matrixTwo, matrixTwo_zero_one, matrixTwo_one_one] at h ⊢
      linear_combination h
  · have hfun : ∀ s, jostModelMatrix S.P.ρ α ξ p x s = _ := fun s ↦ by
      rw [jostModelMatrix_def, matrixTwo_mul]
    constructor <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, col0_zero, col0_one, col1_zero, col1_one, hfun,
        matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one, mul_zero,
        add_zero, zero_add, one_mul]
    · exact differentiableAt_const _
    · exact ((differentiableAt_const _).mul (((differentiableAt_const _).sub
        ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)).cexp)).mul
        (differentiableAt_const _)
    · exact ((differentiableAt_const _).mul (((differentiableAt_const _).add
        ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)).cexp)).mul
        (differentiableAt_const _)
    · exact differentiableAt_const _

private theorem tendsto_laxMat_col (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (α : ℝ) {ξ p : ℂ}
    (hp : p ^ 2 = ξ ^ 2 - (S.P.ρ : ℂ) ^ 2) (fM : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (Φ : (Fin 1 ⊕ Fin 1) → ℝ → ℝ → Fin 2 → ℂ) (φv : (Fin 1 ⊕ Fin 1) → ℝ → ℝ → ℂ)
    (t : ℝ) (l : Filter ℝ) (i j : Fin 2) (hΦ : ∀ k y, Φ k y t j = φv k y t)
    (hdiff : ∀ x i', DifferentiableAt ℝ (fun s ↦ fM x s i' j) t)
    (hsub : ∀ i', TWD (fun x s ↦ fM x s i' j - jostModelMatrix S.P.ρ α ξ p x s i' j) t l)
    (hbd : ∀ i', ∃ C, ∀ x, ‖fM x t i' j‖ ≤ C)
    (hA : ∀ i' j', Tendsto (fun x ↦ (zsTimeMatrix (solitonU S (solitonGA A₁)) ξ x t -
      zsTimeMatrixAsymp S.P.ρ α ξ t) i' j') l (𝓝 0))
    (hPh : ∀ k, Tendsto (fun x ↦ φv k x t) l (𝓝 0)) :
    Tendsto (fun x ↦ (laxEvolutionMat 1 (solitonU S (solitonGA A₁)) ξ (fun _ ↦ solitonFA S A₁ α₁)
      fM Φ x t - jostModelMatrix S.P.ρ α ξ p x t *
        (-(I * (S.P.ρ : ℂ) ^ 2 + 2 * I * ξ * p) • pauli3)) i j) l (𝓝 0) := by
  set ω := I * (S.P.ρ : ℂ) ^ 2 + 2 * I * ξ * p; set JM := jostModelMatrix S.P.ρ α ξ p
  set F : Fin 1 → ℝ → ℝ → Fin 2 → ℂ := fun _ ↦ solitonFA S A₁ α₁
  have hM := fun x ↦ jostModel_ode S α hp x t
  have hcol : ∀ (col : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ) (ω' : ℂ),
      (∀ (M : Matrix (Fin 2) (Fin 2) ℂ) i', col M i' = M i' j) →
      (∀ x, (JM x t * (-ω • pauli3)) i j = ω' * col (JM x t) i) →
      (∀ x, col (laxEvolutionMat 1 (solitonU S (solitonGA A₁)) ξ F fM Φ x t) i =
        laxEvolutionVec 1 (solitonU S (solitonGA A₁)) ξ F (fun y s ↦ col (fM y s)) φv x t i) →
      (∀ x i', deriv (fun s ↦ col (JM x s) i') t -
        (zsTimeMatrixAsymp S.P.ρ α ξ t *ᵥ col (JM x t)) i' = ω' * col (JM x t) i') →
      (∀ x i', DifferentiableAt ℝ (fun s ↦ col (JM x s) i') t) →
      Tendsto (fun x ↦ (laxEvolutionMat 1 (solitonU S (solitonGA A₁)) ξ F fM Φ x t -
        JM x t * (-ω • pauli3)) i j) l (𝓝 0) := fun col ω' hc hEm hLm hOde hJd ↦
    (tendsto_laxVec_sub S A₁ α₁ α ξ ω' (fun y s ↦ col (fM y s)) (fun y s ↦ col (JM y s)) φv
      (fun _ ↦ 1) _ t l hOde (fun x i' ↦ ⟨by simpa only [hc] using hdiff x i', hJd x i'⟩)
      (fun i' ↦ by simpa only [one_mul, hc] using hsub i')
      (fun i' ↦ by simpa only [one_mul, hc] using hbd i') hA
      (fun x ↦ by simpa only [one_mul] using (inv_denom_bounds S _ x t).2.2) hPh i).congr
      fun x ↦ by rw [one_mul, Matrix.sub_apply, hEm x, ← hLm x, hc]
  fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hΦ hdiff hsub hbd ⊢
  · refine hcol col0 (-ω) (fun M i' ↦ by fin_cases i' <;> simp [col0_zero, col0_one]) (fun x ↦ by
        fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul, Fin.sum_univ_two, pauli3_eq_matrixTwo, matrixTwo_zero_zero,
          matrixTwo_one_zero, col0_zero, col0_one]; ring))
      (fun x ↦ by
        have h := congrFun (col_laxEvolutionMat 1 (solitonU S (solitonGA A₁)) ξ F fM Φ x t).1 i
        rw [h, laxEvolutionVec_def, laxEvolutionVec_def]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hΦ])
      (fun x ↦ (hM x).1) (fun x i' ↦ ((hM x).2.2 i').1)
  · refine hcol col1 ω (fun M i' ↦ by fin_cases i' <;> simp [col1_zero, col1_one]) (fun x ↦ by
        fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul, Fin.sum_univ_two, pauli3_eq_matrixTwo, matrixTwo_zero_one,
          matrixTwo_one_one, col1_zero, col1_one]; ring))
      (fun x ↦ by
        have h := congrFun (col_laxEvolutionMat 1 (solitonU S (solitonGA A₁)) ξ F fM Φ x t).2 i
        rw [h, laxEvolutionVec_def, laxEvolutionVec_def]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hΦ])
      (fun x ↦ (hM x).2.1) (fun x i' ↦ ((hM x).2.2 i').2)

private theorem soliton_vecDot_int (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (k : Fin 1 ⊕ Fin 1)
    (t : ℝ) (f : ℝ → Fin 2 → ℂ) (hf_cont : ∀ i, Continuous (fun x ↦ f x i))
    (hf_bd : ∀ i, ∃ C, ∀ x, ‖f x i‖ ≤ C) :
    Integrable (fun s ↦ vecDot (extSourceVec (fun _ : Fin 1 ↦ solitonGVecA S A₁ α₁) k s t) (f s))
        volume ∧
      Tendsto (fun y ↦ sigma3Pairing
        (extSourceVec (fun _ : Fin 1 ↦ solitonGVecA S A₁ α₁) k y t) (f y)) atBot (𝓝 0) ∧
      Tendsto (fun y ↦ sigma3Pairing
        (extSourceVec (fun _ : Fin 1 ↦ solitonGVecA S A₁ α₁) k y t) (f y)) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := (extSourceVec_form S A₁ α₁ k t).1
  obtain ⟨C0, hC0⟩ := hf_bd 0; obtain ⟨C1, hC1⟩ := hf_bd 1
  set M := ‖v 0‖ * max C0 0 + ‖v 1‖ * max C1 0
  have hbd2 : ∀ (σ : ℂ) (s : ℝ), ‖σ‖ = 1 → ‖v 0 * f s 0 + σ * (v 1 * f s 1)‖ ≤ M := fun σ s hσ ↦
    (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hC0 s).trans (le_max_left _ _))
            (norm_nonneg _))
      (by rw [norm_mul, hσ, one_mul, norm_mul]; exact mul_le_mul_of_nonneg_left
            ((hC1 s).trans (le_max_left _ _)) (norm_nonneg _)))
  have hinv_lim : ∀ {l : Filter ℝ},
      Tendsto (fun x : ℝ ↦ (solitonDenom S (solitonGA A₁) x t)⁻¹) l (𝓝 0) →
      Tendsto (fun y ↦ sigma3Pairing
        (extSourceVec (fun _ : Fin 1 ↦ solitonGVecA S A₁ α₁) k y t) (f y)) l (𝓝 0) := fun hl ↦ by
    rw [show (fun y ↦ sigma3Pairing (extSourceVec (fun _ : Fin 1 ↦ solitonGVecA S A₁ α₁) k y t)
        (f y)) = fun y ↦ (v 0 * f y 0 + (-1 : ℂ) * (v 1 * f y 1)) *
          (solitonDenom S (solitonGA A₁) y t : ℂ)⁻¹ from funext fun y ↦ by
      rw [hv y, sigma3Pairing_def]; simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact tendsto_mul_zero_bd (fun y ↦ hbd2 (-1) y (by simp)) (by
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hl)
  have hdec := tendsto_solQ_inv S (solitonGA A₁) t
  refine ⟨?_, hinv_lim hdec.2.2.1, hinv_lim hdec.2.2.2.1⟩
  rw [show (fun s ↦ vecDot (extSourceVec (fun _ : Fin 1 ↦ solitonGVecA S A₁ α₁) k s t) (f s)) =
      fun s ↦ (solitonDenom S (solitonGA A₁) s t : ℂ)⁻¹ * (v 0 * f s 0 + (1 : ℂ) * (v 1 * f s 1))
    from funext fun s ↦ by rw [hv s, vecDot_def]; simp only [Pi.smul_apply, smul_eq_mul]; ring]
  have hcontD : Continuous (fun s : ℝ ↦ (solitonDenom S (solitonGA A₁) s t : ℂ)) := by
    simpa only [solitonDenom_def, Complex.ofReal_add, Complex.ofReal_mul] using by fun_prop
  refine (hdec.2.2.2.2.const_mul M).mono' ((hcontD.inv₀ fun s ↦ solitonDenom_ne_zero S _ s t).mul
    ((continuous_const.mul (hf_cont 0)).add (continuous_const.mul
      (continuous_const.mul (hf_cont 1))))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (solitonDenom_pos S _ s t).le,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd2 1 s (by simp))
        (inv_nonneg.mpr (solitonDenom_pos S _ s t).le))

private theorem solitonPsi_zeta_invol (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    ∃ μ : ℂ, ∀ y : ℝ, vecInvolution (solitonPsiVec S g (S.zeta : ℂ) y t) =
      μ • solitonPsiVec S g (S.zeta : ℂ) y t := by
  set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  refine ⟨I * ((S.zeta : ℂ) + I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * wp, fun y ↦ ?_⟩
  rw [solitonPsiVec_zeta_eq, vecTwo_smul, vecInvolution_vecTwo, vecTwo_smul, vecTwo_inj]
  have hwpS : star (Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) =
      wp := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_add, map_neg, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]; ring
  have hwpP : wp * Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hD : star (solitonDenom S g y t : ℂ)⁻¹ = (solitonDenom S g y t : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, conj_ofReal]
  have hzm : star ((S.zeta : ℂ) - I * (S.ν : ℂ)) = (S.zeta : ℂ) + I * (S.ν : ℂ) := by
    simp only [Complex.star_def, map_sub, map_mul, conj_I, conj_ofReal]; ring
  refine ⟨?_, by simp only [star_mul, hD, star_div₀, star_neg, hzm, hwpS, Complex.star_def,
      conj_I, conj_ofReal, mul_one]; ring⟩
  rw [mul_one, hD]; symm
  have hsq : I * ((S.zeta : ℂ) + I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
      (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ)) = 1 := by
    have : I * ((S.zeta : ℂ) + I * (S.ν : ℂ)) * (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ))) =
        -(I * I) * (((S.zeta : ℂ) + I * (S.ν : ℂ)) * ((S.zeta : ℂ) - I * (S.ν : ℂ))) := by ring
    rw [div_mul_div_comm, this, I_mul_I, S.complex_sq_identity]; field_simp [S.rho_ne_zero]
  calc _ = (I * ((S.zeta : ℂ) + I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
        (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ))) *
        (wp * Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) *
        (solitonDenom S g y t : ℂ)⁻¹ := by ring
    _ = (solitonDenom S g y t : ℂ)⁻¹ := by rw [hsq, hwpP, one_mul, one_mul]

/-! ### Main joint non-vacuity witness for Theorem 1 -/

/-- Joint non-vacuity instantiation of **Theorem 1** (`theorem1_evolution_caseA`) on the concrete
one-soliton solution `exampleSolitonParams` of Example 1, Case (A) with nontrivial constant source
$A_1(t) = 1$, $\alpha_1(t) = 1$ (so $g(t) = 2t$, $N = 1$, $\rho = 1$, $\nu = 4/5$, $\zeta = 3/5$,
$c = 1$). Every hypothesis of `theorem1_evolution_caseA` is verified jointly and passed directly to
`theorem1_evolution_caseA`, together with `InPotentialClass` and `SatisfiesInitialDecay`. -/
theorem theorem1_evolution_caseA_example1 :
    let S := exampleSolitonParams; let A₁ : ℝ → ℂ := fun _ ↦ 1; let g := solitonGA A₁
    let u := solitonU S g; let D := solitonScatteringData S g
    let aU : ℂ → ℝ → ℂ := fun z _ ↦ solitonAU S z
    InPotentialClass S.P u ∧ SatisfiesInitialDecay S.P (fun x ↦ u x 0) ∧ ∀ t : ℝ, 0 ≤ t →
      ((∀ ξ : ℝ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧
        (∀ z : ℂ, 0 < z.im → aU z t = aU z 0)) ∧
      (∀ ξ ∈ continuousSpectrum S.P.ρ, D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 *
        Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (ξ : ℂ) * (spectralP S.P.ρ ξ : ℂ) * (t : ℂ))) ∧
      (∀ k : Fin 1, D.ξ k t = D.ξ k 0) ∧
      (∀ k : Fin 1, D.c k t = D.c k 0 *
        Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (D.ξ k 0 : ℂ) * discreteP S.P.ρ (D.ξ k 0) * (t : ℂ) -
          ∫ _τ in (0 : ℝ)..t, ((1 : ℂ) + star (1 : ℂ)))) := by
  set S := exampleSolitonParams; set A₁ : ℝ → ℂ := fun _ ↦ 1; set α₁ : ℝ → ℂ := fun _ ↦ 1
  set g := solitonGA A₁; set u := solitonU S g
  set F : Fin 1 → ℝ → ℝ → Fin 2 → ℂ := fun _ ↦ solitonFA S A₁ α₁
  set G : Fin 1 → ℝ → ℝ → Fin 2 → ℂ := fun _ ↦ solitonGVecA S A₁ α₁
  set A : Fin 1 → ℝ → ℂ := fun _ ↦ A₁; set fMinus := solitonFMinus S g
  set fPlus := solitonFPlus S g; set D := solitonScatteringData S g
  set aU : ℂ → ℝ → ℂ := fun z _ ↦ solitonAU S z
  have hg_cd : ContDiff ℝ (2 : ℕ) g := by
    rw [show g = fun t ↦ 2 * t from funext fun t ↦ by
      rw [show g t = solitonGA A₁ t from rfl, solitonGA_def]
      simp [A₁, intervalIntegral.integral_const]; ring]
    exact contDiff_const.mul contDiff_id
  have hg_diff : ∀ t, DifferentiableAt ℝ g t := fun t ↦
    (hasDerivAt_solitonGA continuous_const t).differentiableAt
  have hmem_gt : ∀ {ξ : ℝ}, S.P.ρ < |ξ| → ξ ∈ continuousSpectrum S.P.ρ := fun h ↦
    mem_continuousSpectrum_iff.mpr ((lt_abs.mp h).elim (fun h1 ↦ Or.inr h1.le)
      (fun h1 ↦ Or.inl (by linarith)))
  have hζ : S.zeta ∈ Set.Ioo (-S.P.ρ) S.P.ρ := ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩
  have hcd := fun ξ i ↦ cd_solitonPhi_Psi S hg_cd ξ i
  have hdisc := fun t ↦ soliton_jost_twd S hg_diff (ξ := (S.zeta : ℂ)) (p := discreteP S.P.ρ S.zeta)
    (fun x ↦ Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ)))
    (fun x ↦ Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ))) t
    (by rw [solitonSpectralZ_Ioo hζ]; ring)
    (by rw [solitonSpectralZ_Ioo hζ, S.discreteP_zeta, div_eq_div_iff S.rho_ne_zero
          S.zeta_add_I_nu_ne_zero, mul_comm, ← sq]; exact S.complex_sq_identity)
    (fun x ↦ by rw [← Complex.exp_add, show I * discreteP S.P.ρ S.zeta * (x : ℂ) +
      -I * discreteP S.P.ρ S.zeta * (x : ℂ) = 0 by ring, Complex.exp_zero, norm_one])
    (fun x ↦ by rw [← Complex.exp_add, show -I * discreteP S.P.ρ S.zeta * (x : ℂ) +
      I * discreteP S.P.ρ S.zeta * (x : ℂ) = 0 by ring, Complex.exp_zero, norm_one])
  have hbd_sm : ∀ (c : ℂ) {v : ℝ → Fin 2 → ℂ}, (∀ i, ∃ C, ∀ x, ‖v x i‖ ≤ C) →
      ∀ i, ∃ C, ∀ x, ‖(c • v x) i‖ ≤ C := fun c {v} hv i ↦ let ⟨C, hC⟩ := hv i
    ⟨‖c‖ * max C 0, fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg _)⟩
  have hsm_int := fun (k : Fin 1 ⊕ Fin 1) (t : ℝ) (c : ℂ) (v : ℝ → Fin 2 → ℂ)
      (hvC : ∀ i, Continuous (fun x ↦ v x i)) (hvB : ∀ i, ∃ C, ∀ x, ‖v x i‖ ≤ C) ↦
    soliton_vecDot_int S A₁ α₁ k t (fun x ↦ c • v x)
      (fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using (hvC i).const_mul c) (hbd_sm c hvB)
  have hGF_c := fun (ξ : ℝ) (hξ : S.P.ρ < |ξ|) (k : Fin 1 ⊕ Fin 1) (t : ℝ) ↦ by
    obtain ⟨hbdφ, hbdψ, _⟩ := solitonCont_asymp S hg_diff (hmem_gt hξ) t
    have hφC : ∀ i, Continuous (fun x ↦ solitonPhiVec S g (ξ : ℂ) x t i) := fun i ↦
      (hcd (ξ : ℂ) i).1.continuous.comp (continuous_id.prodMk continuous_const)
    have hψC : ∀ i, Continuous (fun x ↦ solitonPsiVec S g (ξ : ℂ) x t i) := fun i ↦
      (hcd (ξ : ℂ) i).2.continuous.comp (continuous_id.prodMk continuous_const)
    exact And.intro (And.intro (soliton_vecDot_int S A₁ α₁ k t _ hφC hbdφ)
      (hsm_int k t (solitonA S (ξ : ℂ))⁻¹ _ hψC hbdψ))
      (And.intro (hsm_int k t (solitonA S (ξ : ℂ))⁻¹ _ hφC hbdφ)
      (soliton_vecDot_int S A₁ α₁ k t _ hψC hbdψ))
  have hGF_d := fun (k : Fin 1 ⊕ Fin 1) (t : ℝ) ↦ by
    have hbdψ : ∀ i, ∃ C, ∀ x, ‖solitonPsiVec S g (S.zeta : ℂ) x t i‖ ≤ C := fun i ↦ by
      set v : Fin 2 → ℂ := vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
        Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1
      exact ⟨max 1 (S.c * Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹ * ‖v i‖, fun x ↦ by
        rw [solitonPsiVec_zeta_eq, Pi.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (inv_denom_bounds S g x t).2.2 (norm_nonneg _)⟩
    have hψC : ∀ i, Continuous (fun x ↦ solitonPsiVec S g (S.zeta : ℂ) x t i) := fun i ↦
      (hcd (S.zeta : ℂ) i).2.continuous.comp (continuous_id.prodMk continuous_const)
    have hφ := hsm_int k t ((solitonScatteringData S g).c 0 t) _ hψC hbdψ
    simp_rw [← solitonPhiVec_zeta_eq_c_smul_solitonPsiVec] at hφ
    exact And.intro hφ (soliton_vecDot_int S A₁ α₁ k t _ hψC hbdψ)
  refine ⟨solitonU_inPotentialClass S g,
    solitonU0_satisfiesInitialDecay S g,
    theorem1_evolution_caseA S.P 1 u F G A fMinus fPlus D aU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun x t _ ↦ solitonCaseA_satisfiesNLSWithSourceAt S continuous_const x t one_ne_zero
  · simpa only [D, solitonScatteringData_ξ] using
      solitonCaseA_satisfiesConditionA S continuous_const fun _ _ ↦ one_ne_zero
  · exact solitonU_isScatteringDataFor S g
  · exact fun x t _ ↦ solitonU_reg S x t (hg_diff t)
  · exact fun t _ ↦ soliton_ab_cont S g t
  · intro ξ _ t _
    refine ⟨by simp only [D, solitonScatteringData_a]; exact differentiableAt_const _,
      by simp only [D, solitonScatteringData_b]; exact differentiableAt_const _, fun i j ↦ ?_⟩
    rw [show (fun s ↦ fPlus (ξ : ℂ) 0 s i j) = _ from
      funext fun s ↦ congrFun (congrFun (solitonFPlus_def S g (ξ : ℂ) 0 s) i) j]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, fromCols_def,
      matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one,
      Pi.smul_apply, smul_eq_mul]
    · exact (diff_t_cd (hcd (ξ : ℂ) 0).1 0 t).const_mul _
    · exact diff_t_cd (hcd (ξ : ℂ) 0).2 0 t
    · exact (diff_t_cd (hcd (ξ : ℂ) 1).1 0 t).const_mul _
    · exact diff_t_cd (hcd (ξ : ℂ) 1).2 0 t
  · intro ξ hξ x t _
    have hφ := hasZSMixed_of_cd (solitonU_reg S x t (hg_diff t)).1
      (fun s ↦ solitonPhiVec_satisfiesSpectralVecAt_cont S g (hmem_gt hξ) x s)
      (fun i ↦ (hcd (ξ : ℂ) i).1)
    have hψ := hasZSMixed_of_cd (solitonU_reg S x t (hg_diff t)).1
      (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_cont S g (hmem_gt hξ) x s)
      (fun i ↦ (hcd (ξ : ℂ) i).2)
    simp only [fMinus, fPlus, col0_solitonFMinus, col1_solitonFMinus, col0_solitonFPlus,
      col1_solitonFPlus]
    exact ⟨hφ, hasZSMixed_smul (fun y i ↦ diff_t_cd (hcd (ξ : ℂ) i).2 y t) hψ,
      hasZSMixed_smul (fun y i ↦ diff_t_cd (hcd (ξ : ℂ) i).1 y t) hφ, hψ⟩
  · intro ξ hξ k t _; simp only [fMinus, fPlus, col0_solitonFMinus, col1_solitonFMinus,
      col0_solitonFPlus, col1_solitonFPlus]
    exact ⟨(hGF_c ξ hξ k t).1.1.1, (hGF_c ξ hξ k t).1.2.1, (hGF_c ξ hξ k t).2.1.1,
      (hGF_c ξ hξ k t).2.2.1⟩
  · intro ξ hξ k t _; simp only [fMinus, fPlus, col0_solitonFMinus, col1_solitonFMinus,
      col0_solitonFPlus, col1_solitonFPlus]
    exact ⟨(hGF_c ξ hξ k t).1.1.2.1, (hGF_c ξ hξ k t).1.2.2.1, (hGF_c ξ hξ k t).2.1.2.2,
      (hGF_c ξ hξ k t).2.2.2.2⟩
  · intro ξ hξ t _ i j
    have hsub := (solitonCont_asymp S hg_diff (hmem_gt hξ) t).2.2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, fMinus, fPlus,
      Matrix.sub_apply]
    · simpa only [col0_zero] using And.intro (hsub 0).1.1 (hsub 0).2.2.1.1
    · simpa only [col1_zero] using And.intro (hsub 0).2.1.1 (hsub 0).2.2.2.1
    · simpa only [col0_one] using And.intro (hsub 1).1.1 (hsub 1).2.2.1.1
    · simpa only [col1_one] using And.intro (hsub 1).2.1.1 (hsub 1).2.2.2.1
  · intro ξ hξ t _ i j
    have hp2 : (spectralP S.P.ρ ξ : ℂ) ^ 2 = (ξ : ℂ) ^ 2 - (S.P.ρ : ℂ) ^ 2 := by
      exact_mod_cast spectralP_sq S.P.hρ.le (hmem_gt hξ)
    obtain ⟨hbdφ, hbdψ, hsub⟩ := solitonCont_asymp S hg_diff (hmem_gt hξ) t
    obtain ⟨hA_bot, hA_top⟩ := tendsto_zsTime_sub S g (ξ : ℂ) t
    have hc0 : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) i', M i' 0 = col0 M i' := fun M i' ↦ by
      fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, col0_zero, col0_one]
    have hc1 : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) i', M i' 1 = col1 M i' := fun M i' ↦ by
      fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, col1_zero, col1_one]
    simp only [BoundaryParams.jostModelMinus_def, BoundaryParams.jostModelPlus_def] at hsub ⊢
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> refine ⟨?_, ?_⟩
    · exact tendsto_laxMat_col S A₁ α₁ S.P.αMinus hp2 (fMinus (ξ : ℂ))
        (auxPhiMinusMat G (fMinus (ξ : ℂ))) (auxPhiMinusVec G (fun y s ↦ col0 (fMinus (ξ : ℂ) y s)))
        t atBot i 0 (fun _ _ ↦ by simp only [auxPhiMinusMat_def, vecTwo_zero])
        (fun x i' ↦ by
          simpa only [hc0, fMinus, col0_solitonFMinus] using diff_t_cd (hcd _ i').1 x t)
        (fun i' ↦ by simpa only [hc0] using (hsub i').1)
        (fun i' ↦ by simpa only [hc0, fMinus, col0_solitonFMinus] using hbdφ i') hA_bot
        (fun k ↦ by simpa only [auxPhiMinusVec_def, fMinus, col0_solitonFMinus] using
          tendsto_setIntegral_Iic_atBot (hGF_c ξ hξ k t).1.1.1)
    · exact tendsto_laxMat_col S A₁ α₁ S.P.αPlus hp2 (fPlus (ξ : ℂ))
        (auxPhiPlusMat G (fPlus (ξ : ℂ))) (auxPhiPlusVec G (fun y s ↦ col0 (fPlus (ξ : ℂ) y s)))
        t atTop i 0 (fun _ _ ↦ by simp only [auxPhiPlusMat_def, vecTwo_zero])
        (fun x i' ↦ by simpa only [hc0, fPlus, col0_solitonFPlus, Pi.smul_apply, smul_eq_mul] using
          (diff_t_cd (hcd _ i').1 x t).const_mul (solitonA S (ξ : ℂ))⁻¹)
        (fun i' ↦ by simpa only [hc0] using (hsub i').2.2.1)
        (fun i' ↦ by simpa only [hc0, fPlus, col0_solitonFPlus] using hbd_sm _ hbdφ i') hA_top
        (fun k ↦ by simpa only [auxPhiPlusVec_def, fPlus, col0_solitonFPlus] using
          tendsto_neg_setIntegral_Ici_atTop (hGF_c ξ hξ k t).2.1.1)
    · exact tendsto_laxMat_col S A₁ α₁ S.P.αMinus hp2 (fMinus (ξ : ℂ))
        (auxPhiMinusMat G (fMinus (ξ : ℂ))) (auxPhiMinusVec G (fun y s ↦ col1 (fMinus (ξ : ℂ) y s)))
        t atBot i 1 (fun _ _ ↦ by simp only [auxPhiMinusMat_def, vecTwo_one])
        (fun x i' ↦ by
          simpa only [hc1, fMinus, col1_solitonFMinus, Pi.smul_apply, smul_eq_mul] using
            (diff_t_cd (hcd _ i').2 x t).const_mul (solitonA S (ξ : ℂ))⁻¹)
        (fun i' ↦ by simpa only [hc1] using (hsub i').2.1)
        (fun i' ↦ by simpa only [hc1, fMinus, col1_solitonFMinus] using hbd_sm _ hbdψ i') hA_bot
        (fun k ↦ by simpa only [auxPhiMinusVec_def, fMinus, col1_solitonFMinus] using
          tendsto_setIntegral_Iic_atBot (hGF_c ξ hξ k t).1.2.1)
    · exact tendsto_laxMat_col S A₁ α₁ S.P.αPlus hp2 (fPlus (ξ : ℂ))
        (auxPhiPlusMat G (fPlus (ξ : ℂ))) (auxPhiPlusVec G (fun y s ↦ col1 (fPlus (ξ : ℂ) y s)))
        t atTop i 1 (fun _ _ ↦ by simp only [auxPhiPlusMat_def, vecTwo_one])
        (fun x i' ↦ by
          simpa only [hc1, fPlus, col1_solitonFPlus] using diff_t_cd (hcd _ i').2 x t)
        (fun i' ↦ by simpa only [hc1] using (hsub i').2.2.2)
        (fun i' ↦ by simpa only [hc1, fPlus, col1_solitonFPlus] using hbdψ i') hA_top
        (fun k ↦ by simpa only [auxPhiPlusVec_def, fPlus, col1_solitonFPlus] using
          tendsto_neg_setIntegral_Ici_atTop (hGF_c ξ hξ k t).2.2.1)
  · exact fun _ _ ↦ (solitonAU_holo_cont S).1
  · exact fun _ _ ↦ (solitonAU_holo_cont S).2
  · exact fun ξ t _ hξ ↦ by simp only [D, aU]; rw [solitonScatteringData_a, solitonA_def,
      solitonAU_def, solitonSpectralZ_cont S.P.hρ hξ, Complex.ofReal_add]
  · exact fun ξ t _ hξ ↦ by simp only [D, aU]; rw [solitonScatteringData_a, solitonA_def,
      solitonAU_def, solitonSpectralZ_Ioo hξ]
  · intro k; rw [show D.ξ k = fun _ ↦ S.zeta from funext (solitonScatteringData_ξ S g k)]
    exact continuousOn_const
  · exact fun x hx ↦ Filter.Eventually.of_forall fun y hy ↦
      (solitonA_zero_imp S (by simpa only [D, solitonScatteringData_a] using hy)).trans
        (solitonA_zero_imp S (by simpa only [D, solitonScatteringData_a] using hx)).symm
  · exact fun a b _ ↦ Subsingleton.elim a b
  · exact fun m t _ ↦ soliton_c_reg S hg_diff m t
  · intro m x t _
    simp only [D, fMinus, fPlus, solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
    exact ⟨fun i ↦ diff_t_cd (hcd (S.zeta : ℂ) i).2 x t,
      solitonPhiVec_satisfiesSpectralVecAt_Ioo S g hζ x t,
      solitonPsiVec_satisfiesSpectralVecAt_Ioo S g hζ x t⟩
  · intro m x t _
    simp only [D, fMinus, fPlus, solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
    exact ⟨hasZSMixed_of_cd (solitonU_reg S x t (hg_diff t)).1
        (fun s ↦ solitonPhiVec_satisfiesSpectralVecAt_Ioo S g hζ x s) (fun i ↦ (hcd _ i).1),
      hasZSMixed_of_cd (solitonU_reg S x t (hg_diff t)).1
        (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_Ioo S g hζ x s) (fun i ↦ (hcd _ i).2)⟩
  · intro m t _; refine ⟨1, fun y ↦ ?_⟩
    simp only [F, D, fPlus, solitonScatteringData_ξ, col1_solitonFPlus, one_smul]
    rw [solitonFA_def, solitonPsiVec_zeta_eq]; simp only [g, α₁, one_mul]
  · intro m t _
    obtain ⟨μ, hμ⟩ := solitonPsi_zeta_invol S g t
    have hc_ne := (soliton_c_reg S hg_diff 0 t).1
    refine ⟨star (D.c 0 t) * μ / D.c 0 t, fun y ↦ ?_⟩
    simp only [D, fMinus, solitonScatteringData_ξ, col0_solitonFMinus]
    rw [solitonPhiVec_zeta_eq_c_smul_solitonPsiVec, vecInvolution_propor rfl, hμ y,
      smul_smul, smul_smul]; congr 1; field_simp [hc_ne]
  · intro m k t _; simp only [D, fMinus, fPlus, solitonScatteringData_ξ, col0_solitonFMinus,
      col1_solitonFPlus]; exact ⟨(hGF_d k t).1.1, (hGF_d k t).2.1⟩
  · intro m k t _; simp only [D, fMinus, fPlus, solitonScatteringData_ξ, col0_solitonFMinus,
      col1_solitonFPlus]; exact ⟨(hGF_d k t).1.2.1, (hGF_d k t).1.2.2, (hGF_d k t).2.2.2⟩
  · intro m t _ i; simp only [D, fMinus, fPlus, solitonScatteringData_ξ, col0_solitonFMinus,
      col1_solitonFPlus]; exact ⟨((hdisc t).2.2 i).1.1, ((hdisc t).2.2 i).2.2.2.1⟩
  · intro m t _ i
    simp only [D, fMinus, fPlus, solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus,
      BoundaryParams.jostModelMinus_def, BoundaryParams.jostModelPlus_def]
    have hsq : (S.zeta : ℂ) ^ 2 + (S.ν : ℂ) ^ 2 = (S.P.ρ : ℂ) ^ 2 := by
      exact_mod_cast S.zeta_sq_add_nu_sq
    have hp2 : discreteP S.P.ρ S.zeta ^ 2 = (S.zeta : ℂ) ^ 2 - (S.P.ρ : ℂ) ^ 2 := by
      rw [S.discreteP_zeta, mul_pow, I_sq]; linear_combination -hsq
    obtain ⟨hA_bot, hA_top⟩ := tendsto_zsTime_sub S g (S.zeta : ℂ) t
    have hbd_emD : ∀ x : ℝ, ‖Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
        (solitonDenom S g x t : ℂ)⁻¹‖ ≤ (S.c * Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹ :=
      fun x ↦ by
        rw [show Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ)) = (Real.exp (-S.ν * x) : ℂ) by
          rw [S.discreteP_zeta, Complex.ofReal_exp]; congr 1; push_cast
          linear_combination (S.ν : ℂ) * (x : ℂ) * I_mul_I, norm_mul, norm_inv, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (solitonDenom_pos S g x t).le]
        refine (mul_le_mul_of_nonneg_left (inv_denom_bounds S g x t).2.1
          (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_left_comm, ← Real.exp_add, show -S.ν * x + S.ν * x = 0 by ring, Real.exp_zero,
          mul_one]
    have hbd_epD : ∀ x : ℝ, ‖Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
        (solitonDenom S g x t : ℂ)⁻¹‖ ≤ 1 := fun x ↦ by
      rw [show Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ)) = (Real.exp (S.ν * x) : ℂ) by
        rw [S.discreteP_zeta, Complex.ofReal_exp]; congr 1; push_cast
        linear_combination -(S.ν : ℂ) * (x : ℂ) * I_mul_I, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← div_eq_mul_inv, ← (solQ_props S g x t).2.2, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (solQ_props S g x t).2.1.le)]
      linarith [(solQ_props S g x t).1]
    set JM := fun α ↦ jostModelMatrix S.P.ρ α (S.zeta : ℂ) (discreteP S.P.ρ S.zeta)
    have hM := fun α x ↦ jostModel_ode S α hp2 x t
    have hDA := hdisc t
    simp only [BoundaryParams.jostModelMinus_def, BoundaryParams.jostModelPlus_def] at hDA
    refine ⟨tendsto_laxVec_sub S A₁ α₁ S.P.αMinus (S.zeta : ℂ)
        (-I * (S.P.ρ : ℂ) ^ 2 - 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta)
        (solitonPhiVec S g (S.zeta : ℂ)) (fun y s ↦ col0 (JM S.P.αMinus y s))
        (auxPhiMinusVec G (solitonPhiVec S g (S.zeta : ℂ)))
        (fun x ↦ Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ))) _ t atBot
        (fun x i' ↦ by
          rw [show -I * (S.P.ρ : ℂ) ^ 2 - 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta =
            -(I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) by ring]
          exact (hM S.P.αMinus x).1 i')
        (fun x i' ↦ ⟨diff_t_cd (hcd (S.zeta : ℂ) i').1 x t, ((hM S.P.αMinus x).2.2 i').1⟩)
        (fun i' ↦ (hDA.2.2 i').1) hDA.1 hA_bot hbd_emD
        (fun k ↦ by simpa only [auxPhiMinusVec_def] using
          tendsto_setIntegral_Iic_atBot (hGF_d k t).1.1) i,
      tendsto_laxVec_sub S A₁ α₁ S.P.αPlus (S.zeta : ℂ)
        (I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta)
        (solitonPsiVec S g (S.zeta : ℂ)) (fun y s ↦ col1 (JM S.P.αPlus y s))
        (auxPhiPlusVec G (solitonPsiVec S g (S.zeta : ℂ)))
        (fun x ↦ Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ))) _ t atTop
        (fun x ↦ (hM S.P.αPlus x).2.1)
        (fun x i' ↦ ⟨diff_t_cd (hcd (S.zeta : ℂ) i').2 x t, ((hM S.P.αPlus x).2.2 i').2⟩)
        (fun i' ↦ (hDA.2.2 i').2.2.2) hDA.2.1 hA_top hbd_epD
        (fun k ↦ by simpa only [auxPhiPlusVec_def] using
          tendsto_neg_setIntegral_Ici_atTop (hGF_d k t).2.1) i⟩

end
end
end Papers.arxiv_2301_04588
