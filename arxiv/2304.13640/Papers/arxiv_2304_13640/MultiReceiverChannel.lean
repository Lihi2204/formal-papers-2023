module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Abdulhamid N. M. Ansari,
   Maurizio Magarini, "Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive
   Molecular Communication Channels", arXiv:2304.13640 (v1), https://arxiv.org/abs/2304.13640.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13640.SISOChannel
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# SITO and SIMO Diffusive Molecular Communication Channels

Formalization of Sections II-B (`Single Input Two Output (SITO)`, Eqs. 6–10) and II-C
(`Single Input Multiple Output (SIMO)`, Eqs. 11–12) of Vakilipoor, Ansari, and Magarini,
*Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive Molecular Communication
Channels* (`arXiv:2304.13640v1`):

- **SITO coupled Volterra convolution equations** (`causalConvolution`, `SitoVolterraSystem`,
  Eq. 6).
- **Laplace-domain SITO `2 × 2` linear system and matrix inversion** (`sitoLaplaceMatrix`,
  `sitoLaplaceRhs`, `sitoLaplaceSol₁`, `sitoLaplaceSol₂`, Eqs. 7–9): explicit determinant
  `1 - f̂_{(C₁, B₂)}(s) f̂_{(C₂, B₁)}(s) > 0` and unique inverse solution.
- **Closed-form time-domain series for `N₁(t)`** (`sitoCumulativeAbsorbed₁`, Eq. 10): proof of
  summability of both geometric-`erfc` series and exact Laplace-domain equivalence
  `∫ t in Set.Ioi 0, exp (-s * t) * N₁(t) = N̂₁(s)` (`sitoCumulativeAbsorbed₁_laplace_eq_sol₁`).
- **SIMO `p`-receiver Laplace-domain linear system** (`simoLaplaceMatrix`, `simoLaplaceRhs`,
  Eqs. 11–12): strict row diagonal dominance implies nonsingularity (`IsUnit det`) and unique
  matrix-inverse solution `M⁻¹ b`, reducing at `p = 2` to the SITO system.

## Main declarations

- `causalConvolution`, `SitoVolterraSystem`: time-domain coupled absorption equations (Eq. 6).
- `sitoLaplaceMatrix`, `sitoLaplaceRhs`, `sitoLaplaceDet`, `sitoLaplaceSol₁`, `sitoLaplaceSol₂`,
  `sitoLaplaceMatrix_mulVec_sol`: SITO `2 × 2` Laplace system and inverse (Eqs. 7–9).
- `sitoCumulativeAbsorbed₁`, `summable_sitoDirectTerm`, `summable_sitoCrossTerm`,
  `sitoCumulativeAbsorbed₁_laplace_eq_sol₁`: closed-form SITO series (Eq. 10) and Laplace bridge.
- `simoLaplaceMatrix`, `simoLaplaceRhs`, `simoLaplaceMatrix_isUnit_det`: SIMO `p × p` Laplace
  system (Eqs. 11–12) and diagonal-dominance nonsingularity.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_13640

/-! ### SITO coupled Volterra convolution system (Eq. 6) -/

/-- Causal one-sided convolution `(g ⋆ h)(t) = ∫ u in (0 : ℝ)..t, g u * h (t - u)` for functions
supported on `(0, ∞)`. -/
def causalConvolution (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, g u * h (t - u)

/-- Coupled Volterra convolution system for the absorption rates `n₁(t)` and `n₂(t)` of two
fully absorbing spherical receivers in a SITO channel (Eq. 6, `\label{eq:B_SE}` of
`arXiv:2304.13640v1`). -/
def SitoVolterraSystem (N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D : ℝ) (n₁ n₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    n₁ t = N_T * sisoHittingRate d₁T R₁ D t -
      causalConvolution n₂ (sisoHittingRate d₁B₂ R₁ D) t ∧
    n₂ t = N_T * sisoHittingRate d₂T R₂ D t -
      causalConvolution n₁ (sisoHittingRate d₂B₁ R₂ D) t

/-! ### Laplace-domain SITO `2 × 2` linear system and matrix inversion (Eqs. 7–9) -/

/-- `2 × 2` Laplace-domain coupling matrix for a SITO channel (Eq. 8, `\label{eq:1*2Mat}`). -/
def sitoLaplaceMatrix (d₁B₂ d₂B₁ R₁ R₂ D s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, laplaceHittingRate d₁B₂ R₁ D s;
     laplaceHittingRate d₂B₁ R₂ D s, 1]

/-- Right-hand side vector `[N_T f̂_{(C₁, T)}(s) / s, N_T f̂_{(C₂, T)}(s) / s]` in Eq. (8). -/
def sitoLaplaceRhs (N_T d₁T d₂T R₁ R₂ D s : ℝ) : Fin 2 → ℝ :=
  ![N_T * laplaceHittingRate d₁T R₁ D s / s, N_T * laplaceHittingRate d₂T R₂ D s / s]

/-- Componentwise Laplace-domain SITO system (Eq. 7, `\label{eq:SITO_S}`). -/
def SitoLaplaceSystem (N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s Nhat₁ Nhat₂ : ℝ) : Prop :=
  Nhat₁ = N_T * laplaceHittingRate d₁T R₁ D s / s -
      Nhat₂ * laplaceHittingRate d₁B₂ R₁ D s ∧
    Nhat₂ = N_T * laplaceHittingRate d₂T R₂ D s / s -
      Nhat₁ * laplaceHittingRate d₂B₁ R₂ D s

private theorem lintegral_Ioi_ofReal_exp_neg_mul {s u : ℝ} (hs : 0 < s) :
    ∫⁻ t in Set.Ioi u, ENNReal.ofReal (Real.exp (-s * t)) =
      ENNReal.ofReal (Real.exp (-s * u) / s) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Set.Ioi u) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) u
  have hderiv : ∀ t ∈ Set.Ioi u,
      HasDerivAt (fun τ : ℝ ↦ -(Real.exp (-s * τ) / s)) (Real.exp (-s * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun τ : ℝ ↦ -s * τ) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    refine (((Real.hasDerivAt_exp _).comp t hlin).div_const s).neg.congr_deriv ?_
    field_simp [hs.ne']
  have htop : Tendsto (fun τ : ℝ ↦ -(Real.exp (-s * τ) / s)) atTop (𝓝 0) := by
    have h1 := tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hs tendsto_id)
    have hlin : Tendsto (fun τ : ℝ ↦ -s * τ) atTop atBot := by
      refine h1.congr fun τ ↦ ?_
      dsimp only [Function.comp_def, id_eq]
      ring
    simpa using ((Real.tendsto_exp_atBot.comp hlin).div_const s).neg
  have hcont : ContinuousWithinAt (fun τ : ℝ ↦ -(Real.exp (-s * τ) / s)) (Set.Ici u) u := by
    have hc : Continuous (fun τ : ℝ ↦ -(Real.exp (-s * τ) / s)) := by fun_prop
    exact hc.continuousWithinAt
  have hval : ∫ t in Set.Ioi u, Real.exp (-s * t) = Real.exp (-s * u) / s := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hval]

private theorem integrableOn_of_lintegral_ofReal_lt_top {f : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hf : Measurable f) (hnn : ∀ x ∈ s, 0 ≤ f x)
    (hlt : (∫⁻ x in s, ENNReal.ofReal (f x)) < ⊤) :
    IntegrableOn f s := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in s, ‖f x‖ₑ) < ⊤
  have hcongr : (∫⁻ x in s, ‖f x‖ₑ) = ∫⁻ x in s, ENNReal.ofReal (f x) := by
    refine setLIntegral_congr_fun hs fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x hx)]
  rwa [hcongr]

/-- Laplace transform of the cumulative integral `G(t) = ∫ u in Set.Ioc 0 t, g u` of a
non-negative causal function `g` on `(0, ∞)` equals `(1 / s) ℒ{g}(s)` (`MAIN.tex:265-273`). -/
theorem laplace_setIntegral_Ioc_eq {g : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hmeas : Measurable g) (hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ g t)
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * g t) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, Real.exp (-s * t) * (∫ u in Set.Ioc 0 t, g u) =
        (∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) / s := by
  have hg_loc : ∀ t : ℝ, 0 < t → IntegrableOn g (Set.Ioc 0 t) := by
    intro t _
    refine (hint.mono_set Set.Ioc_subset_Ioi_self |>.const_mul (Real.exp (s * t))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    rw [Real.norm_of_nonneg (hnonneg u hu_pos)]
    have hexp_le : Real.exp (s * u) ≤ Real.exp (s * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hs.le)
    calc
      g u = Real.exp (s * u) * (Real.exp (-s * u) * g u) := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
      _ ≤ Real.exp (s * t) * (Real.exp (-s * u) * g u) :=
            mul_le_mul_of_nonneg_right hexp_le
              (mul_nonneg (Real.exp_pos _).le (hnonneg u hu_pos))
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ENNReal := fun u t ↦
    if u ≤ t then ENNReal.ofReal (Real.exp (-s * t) * g u) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_const
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.mul
      (hmeas.comp measurable_fst)).ennreal_ofReal
  have hswap := lintegral_lintegral_swap hF_meas.aemeasurable (μ := μ₀) (ν := μ₀)
  have hlhs : (∫⁻ u, ∫⁻ t, F u t ∂μ₀ ∂μ₀) =
      ENNReal.ofReal ((∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) / s) := by
    have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
        (∫⁻ t, F u t ∂μ₀) = ENNReal.ofReal (Real.exp (-s * u) * g u / s) := by
      intro u (hu : 0 < u)
      have hset : Set.Ioi (0 : ℝ) ∩ {t : ℝ | u ≤ t} = Set.Ici u := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ici]
        exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h ↦ ⟨lt_of_lt_of_le hu h, h⟩⟩
      have hrew : (∫⁻ t, F u t ∂μ₀) =
          ∫⁻ t in Set.Ici u, ENNReal.ofReal (Real.exp (-s * t) * g u) := by
        dsimp [μ₀, F]
        rw [← lintegral_indicator measurableSet_Ioi]
        have h_ind : (Set.Ioi (0 : ℝ)).indicator (fun t ↦
              if u ≤ t then ENNReal.ofReal (Real.exp (-s * t) * g u) else 0) =
            (Set.Ioi (0 : ℝ) ∩ {t : ℝ | u ≤ t}).indicator
              (fun t ↦ ENNReal.ofReal (Real.exp (-s * t) * g u)) := by
          ext t
          simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
          split_ifs <;> simp_all
        rw [h_ind, hset, lintegral_indicator measurableSet_Ici]
      have hcongr_ici : volume.restrict (Set.Ici u) = volume.restrict (Set.Ioi u) :=
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      rw [hrew, hcongr_ici]
      have hmul_const : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-s * t) * g u) =
          ENNReal.ofReal (g u) * ENNReal.ofReal (Real.exp (-s * t)) := by
        intro t
        rw [mul_comm, ENNReal.ofReal_mul (hnonneg u hu)]
      simp_rw [hmul_const]
      rw [lintegral_const_mul (ENNReal.ofReal (g u))
          (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)))
          ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).measurable.ennreal_ofReal),
        lintegral_Ioi_ofReal_exp_neg_mul hs, ← ENNReal.ofReal_mul (hnonneg u hu)]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const s)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg u hu)) hs.le)]
    rw [integral_div]
  have hrhs_inner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ u, F u t ∂μ₀) = ENNReal.ofReal (Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u) := by
    intro t (ht : 0 < t)
    have hset : Set.Ioi (0 : ℝ) ∩ {u : ℝ | u ≤ t} = Set.Ioc 0 t := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioc]
    have hrew : (∫⁻ u, F u t ∂μ₀) =
        ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-s * t) * g u) := by
      dsimp [μ₀, F]
      rw [← lintegral_indicator measurableSet_Ioi]
      have h_ind : (Set.Ioi (0 : ℝ)).indicator (fun u ↦
            if u ≤ t then ENNReal.ofReal (Real.exp (-s * t) * g u) else 0) =
          (Set.Ioi (0 : ℝ) ∩ {u : ℝ | u ≤ t}).indicator
            (fun u ↦ ENNReal.ofReal (Real.exp (-s * t) * g u)) := by
        ext u
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
        split_ifs <;> simp_all
      rw [h_ind, hset, lintegral_indicator measurableSet_Ioc]
    rw [hrew]
    have hmul_const : ∀ u : ℝ, ENNReal.ofReal (Real.exp (-s * t) * g u) =
        ENNReal.ofReal (Real.exp (-s * t)) * ENNReal.ofReal (g u) := fun u ↦
      ENNReal.ofReal_mul (Real.exp_pos _).le
    simp_rw [hmul_const]
    rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (-s * t)))
        (f := fun u : ℝ ↦ ENNReal.ofReal (g u)) hmeas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (hg_loc t ht)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hnonneg u hu.1),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hrhs : (∫⁻ t, ∫⁻ u, F u t ∂μ₀ ∂μ₀) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u) :=
    setLIntegral_congr_fun measurableSet_Ioi hrhs_inner
  have hmeas_G : Measurable (fun t : ℝ ↦ Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u) := by
    have hG_meas : Measurable (fun t : ℝ ↦ ∫ u in Set.Ioc 0 t, g u) := by
      have heq : (fun t : ℝ ↦ ∫ u in Set.Ioc 0 t, g u) =
          fun t : ℝ ↦ ∫ u, (Set.Ioc 0 t).indicator g u := by
        ext t
        rw [integral_indicator measurableSet_Ioc]
      rw [heq]
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_right ?_
      have hind_meas : Measurable (Function.uncurry fun t u : ℝ ↦ (Set.Ioc 0 t).indicator g u) := by
        have hset_meas : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        have h_eq : (Function.uncurry fun t u : ℝ ↦ (Set.Ioc 0 t).indicator g u) =
            {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ ↦ g p.2) := by
          ext ⟨t, u⟩
          simp [Set.indicator_apply, Set.mem_Ioc]
        rw [h_eq]
        exact (hmeas.comp measurable_snd).indicator hset_meas
      exact hind_meas.stronglyMeasurable
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul hG_meas
  have hnonneg_G : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u := by
    intro t _
    refine mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_)
    exact hnonneg u hu.1
  have hlint_fin : (∫⁻ t in Set.Ioi 0,
      ENNReal.ofReal (Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u)) < ⊤ := by
    rw [← hrhs, ← hswap, hlhs]
    exact ENNReal.ofReal_lt_top
  have hint_G :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u) (Set.Ioi 0) :=
    integrableOn_of_lintegral_ofReal_lt_top measurableSet_Ioi hmeas_G hnonneg_G hlint_fin
  refine ⟨hint_G, ?_⟩
  have hnonneg_lhs : 0 ≤ ∫ t in Set.Ioi 0, Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u :=
    setIntegral_nonneg measurableSet_Ioi hnonneg_G
  have hnonneg_rhs : 0 ≤ (∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) / s :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
      mul_nonneg (Real.exp_pos _).le (hnonneg u hu)) hs.le
  have heq_enn : ENNReal.ofReal (∫ t in Set.Ioi 0, Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, g u) =
      ENNReal.ofReal ((∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) / s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_G
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hnonneg_G t ht), ← hrhs, ← hswap, hlhs]
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg_lhs hnonneg_rhs).mp heq_enn

/-- Laplace transform of the causal convolution `g ⋆ f(d, R, D, ·)` on `(0, ∞)` equals the product
`ℒ{g}(s) * f̂(d, R, D, s)` (`MAIN.tex:249-273`). -/
theorem laplace_causalConvolution_eq {g : ℝ → ℝ} {d R D s : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (hs : 0 < s)
    (hmeas : Measurable g) (hnonneg : ∀ u : ℝ, 0 < u → 0 ≤ g u)
    (hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * g u) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦
        Real.exp (-s * t) * causalConvolution g (sisoHittingRate d R D) t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, Real.exp (-s * t) * causalConvolution g (sisoHittingRate d R D) t =
        (∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) * laplaceHittingRate d R D s := by
  let h := sisoHittingRate d R D
  have hh_meas : Measurable h := measurable_sisoHittingRate d R D
  have hh_nonneg : ∀ v : ℝ, 0 ≤ h v := fun _ ↦ sisoHittingRate_nonneg hR hdR.le
  have hh_int : IntegrableOn (fun v : ℝ ↦ Real.exp (-s * v) * h v) (Set.Ioi 0) :=
    integrableOn_exp_mul_sisoHittingRate hR hdR hD hs
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let K : ℝ → ℝ → ENNReal := fun u t ↦
    if u < t then ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u))) else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    have hsub : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) :=
      measurable_snd.sub measurable_fst
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.mul
      ((hmeas.comp measurable_fst).mul (hh_meas.comp hsub))).ennreal_ofReal
  have hswap := lintegral_lintegral_swap hK_meas.aemeasurable (μ := μ₀) (ν := μ₀)
  have hlhs : (∫⁻ u, ∫⁻ t, K u t ∂μ₀ ∂μ₀) =
      ENNReal.ofReal
        ((∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) * laplaceHittingRate d R D s) := by
    have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
        (∫⁻ t, K u t ∂μ₀) =
          ENNReal.ofReal (Real.exp (-s * u) * g u * laplaceHittingRate d R D s) := by
      intro u (hu : 0 < u)
      have hset : Set.Ioi (0 : ℝ) ∩ {t : ℝ | u < t} = Set.Ioi u := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨lt_trans hu h2, h2⟩⟩
      have hrew : (∫⁻ t, K u t ∂μ₀) =
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u))) := by
        dsimp [μ₀, K]
        rw [← lintegral_indicator measurableSet_Ioi]
        have h_ind : (Set.Ioi (0 : ℝ)).indicator (fun t ↦
              if u < t then ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u))) else 0) =
            (Set.Ioi (0 : ℝ) ∩ {t : ℝ | u < t}).indicator
              (fun t ↦ ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u)))) := by
          ext t
          simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
          split_ifs <;> simp_all
        rw [h_ind, hset, lintegral_indicator measurableSet_Ioi]
      have hshift :
          (∫⁻ t in Set.Ioi u, ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u)))) =
          ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (Real.exp (-s * (v + u)) * (g u * h v)) := by
        have hmap : Measure.map (· + u) (volume.restrict (Set.Ioi 0)) =
            volume.restrict (Set.Ioi u) := by
          have hpre : (· + u) ⁻¹' Set.Ioi u = Set.Ioi 0 := by
            ext v
            simp
          rw [← hpre, ← (measurableEmbedding_addRight u).restrict_map, map_add_right_eq_self]
        rw [← hmap, (measurableEmbedding_addRight u).lintegral_map]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        simp [add_sub_cancel_right]
      rw [hrew, hshift]
      have hfac : ∀ v : ℝ,
          ENNReal.ofReal (Real.exp (-s * (v + u)) * (g u * h v)) =
          ENNReal.ofReal (Real.exp (-s * u) * g u) * ENNReal.ofReal (Real.exp (-s * v) * h v) := by
        intro v
        have hprod : Real.exp (-s * (v + u)) * (g u * h v) =
            (Real.exp (-s * u) * g u) * (Real.exp (-s * v) * h v) := by
          have hexp : Real.exp (-s * (v + u)) = Real.exp (-s * u) * Real.exp (-s * v) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
        rw [hprod, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hnonneg u hu))]
      simp_rw [hfac]
      rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (-s * u) * g u))
          (f := fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-s * v) * h v))
          (((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).measurable.mul hh_meas).ennreal_ofReal),
        ← ofReal_integral_eq_lintegral_ofReal hh_int
          (Filter.Eventually.of_forall fun v ↦ mul_nonneg (Real.exp_pos _).le (hh_nonneg v)),
        sisoHittingRate_laplace hR hdR hD hs,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hnonneg u hu))]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal
        (hint.mul_const (laplaceHittingRate d R D s))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg u hu))
            (laplaceHittingRate_pos hR (lt_trans hR hdR)).le),
      integral_mul_const]
  have hrhs_inner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ u, K u t ∂μ₀) =
        ENNReal.ofReal (Real.exp (-s * t)) *
          ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (g u * h (t - u)) := by
    intro t (ht : 0 < t)
    have hset : Set.Ioi (0 : ℝ) ∩ {u : ℝ | u < t} = Set.Ioo 0 t := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
    have hrew : (∫⁻ u, K u t ∂μ₀) =
        ∫⁻ u in Set.Ioo 0 t, ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u))) := by
      dsimp [μ₀, K]
      rw [← lintegral_indicator measurableSet_Ioi]
      have h_ind : (Set.Ioi (0 : ℝ)).indicator (fun u ↦
            if u < t then ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u))) else 0) =
          (Set.Ioi (0 : ℝ) ∩ {u : ℝ | u < t}).indicator
            (fun u ↦ ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u)))) := by
        ext u
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
        split_ifs <;> simp_all
      rw [h_ind, hset, lintegral_indicator measurableSet_Ioo]
    have hcongr_ioo : volume.restrict (Set.Ioo 0 t) = volume.restrict (Set.Ioc 0 t) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [hrew, hcongr_ioo]
    have hmul_const : ∀ u : ℝ, ENNReal.ofReal (Real.exp (-s * t) * (g u * h (t - u))) =
        ENNReal.ofReal (Real.exp (-s * t)) * ENNReal.ofReal (g u * h (t - u)) := fun u ↦
      ENNReal.ofReal_mul (Real.exp_pos _).le
    simp_rw [hmul_const]
    rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (-s * t)))
      (f := fun u : ℝ ↦ ENNReal.ofReal (g u * h (t - u)))
      ((hmeas.mul (hh_meas.comp (continuous_const.sub continuous_id).measurable)).ennreal_ofReal)]
  have hrhs_fin : (∫⁻ t in Set.Ioi 0,
      ENNReal.ofReal (Real.exp (-s * t)) *
        ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (g u * h (t - u))) < ⊤ := by
    rw [← setLIntegral_congr_fun measurableSet_Ioi hrhs_inner, ← hswap, hlhs]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (g u * h (t - u)) < ⊤ := by
    have hmeas_inner : Measurable (fun t : ℝ ↦ ∫⁻ u, K u t ∂μ₀) :=
      hK_meas.lintegral_prod_left'
    have hlt_top : ∀ᵐ t ∂μ₀, (∫⁻ u, K u t ∂μ₀) < ⊤ := by
      refine ae_lt_top hmeas_inner ?_
      rw [← hswap, hlhs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [hlt_top, ae_restrict_mem measurableSet_Ioi] with t ht_fin (ht : 0 < t)
    rw [hrhs_inner t ht] at ht_fin
    rcases ENNReal.mul_lt_top_iff.mp ht_fin with ⟨_, hb⟩ | ha0 | hb0
    · exact hb
    · exact absurd ha0 (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    · simp [hb0]
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (∫⁻ u, K u t ∂μ₀) = ENNReal.ofReal (Real.exp (-s * t) * causalConvolution g h t) := by
    filter_upwards [hae_fin, ae_restrict_mem measurableSet_Ioi] with t ht_fin (ht : 0 < t)
    have hmeas_slice : Measurable (fun u : ℝ ↦ g u * h (t - u)) :=
      hmeas.mul (hh_meas.comp (continuous_const.sub continuous_id).measurable)
    have hint_slice : IntegrableOn (fun u : ℝ ↦ g u * h (t - u)) (Set.Ioc 0 t) :=
      integrableOn_of_lintegral_ofReal_lt_top measurableSet_Ioc hmeas_slice
        (fun u hu ↦ mul_nonneg (hnonneg u hu.1) (hh_nonneg _)) ht_fin
    rw [hrhs_inner t ht,
      ← ofReal_integral_eq_lintegral_ofReal hint_slice
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact mul_nonneg (hnonneg u hu.1) (hh_nonneg _)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    dsimp [causalConvolution]
    rw [intervalIntegral.integral_of_le ht.le]
  have hmeas_conv : Measurable (fun t : ℝ ↦ Real.exp (-s * t) * causalConvolution g h t) := by
    have hc_pos :
        Measurable (fun t : ℝ ↦ ∫ u, (Set.Ioc 0 t).indicator (fun u ↦ g u * h (t - u)) u) := by
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_right ?_
      have hind_meas : Measurable
          (Function.uncurry fun t u : ℝ ↦ (Set.Ioc 0 t).indicator (fun u ↦ g u * h (t - u)) u) := by
        have hset_meas : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        have h_eq : (Function.uncurry fun t u : ℝ ↦
              (Set.Ioc 0 t).indicator (fun u ↦ g u * h (t - u)) u) =
            {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator
              (fun p : ℝ × ℝ ↦ g p.2 * h (p.1 - p.2)) := by
          ext ⟨t, u⟩
          simp [Set.indicator_apply, Set.mem_Ioc]
        rw [h_eq]
        exact ((hmeas.comp continuous_snd.measurable).mul
          (hh_meas.comp (continuous_fst.measurable.sub continuous_snd.measurable))).indicator
            hset_meas
      exact hind_meas.stronglyMeasurable
    have hc_neg :
        Measurable (fun t : ℝ ↦ -(∫ u, (Set.Ioc t 0).indicator (fun u ↦ g u * h (t - u)) u)) := by
      refine Measurable.neg ?_
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_right ?_
      have hind_meas : Measurable
          (Function.uncurry fun t u : ℝ ↦ (Set.Ioc t 0).indicator (fun u ↦ g u * h (t - u)) u) := by
        have hset_meas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0} :=
          (measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)
        have h_eq : (Function.uncurry fun t u : ℝ ↦
              (Set.Ioc t 0).indicator (fun u ↦ g u * h (t - u)) u) =
            {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0}.indicator
              (fun p : ℝ × ℝ ↦ g p.2 * h (p.1 - p.2)) := by
          ext ⟨t, u⟩
          simp [Set.indicator_apply, Set.mem_Ioc]
        rw [h_eq]
        exact ((hmeas.comp continuous_snd.measurable).mul
          (hh_meas.comp (continuous_fst.measurable.sub continuous_snd.measurable))).indicator
            hset_meas
      exact hind_meas.stronglyMeasurable
    have hc_meas : Measurable (fun t : ℝ ↦ causalConvolution g h t) := by
      have heq : (fun t : ℝ ↦ causalConvolution g h t) =
          fun t : ℝ ↦ if 0 ≤ t then ∫ u, (Set.Ioc 0 t).indicator (fun u ↦ g u * h (t - u)) u
            else -(∫ u, (Set.Ioc t 0).indicator (fun u ↦ g u * h (t - u)) u) := by
        ext t
        split_ifs with ht
        · dsimp [causalConvolution]
          rw [intervalIntegral.integral_of_le ht, integral_indicator measurableSet_Ioc]
        · push Not at ht
          dsimp [causalConvolution]
          rw [intervalIntegral.integral_of_ge ht.le, integral_indicator measurableSet_Ioc]
      rw [heq]
      exact Measurable.ite measurableSet_Ici hc_pos hc_neg
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul hc_meas
  have hnonneg_conv : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ Real.exp (-s * t) * causalConvolution g h t := by
    intro t (ht : 0 < t)
    refine mul_nonneg (Real.exp_pos _).le ?_
    dsimp [causalConvolution]
    rw [intervalIntegral.integral_of_le ht.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ mul_nonneg (hnonneg u hu.1) (hh_nonneg _)
  have hint_conv :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * causalConvolution g h t) (Set.Ioi 0) :=
    integrableOn_of_lintegral_ofReal_lt_top measurableSet_Ioi hmeas_conv hnonneg_conv
      (by
        rw [← lintegral_congr_ae hae_eq, ← hswap, hlhs]
        exact ENNReal.ofReal_lt_top)
  refine ⟨hint_conv, ?_⟩
  have hnonneg_lhs : 0 ≤ ∫ t in Set.Ioi 0, Real.exp (-s * t) * causalConvolution g h t :=
    setIntegral_nonneg measurableSet_Ioi hnonneg_conv
  have hnonneg_rhs :
      0 ≤ (∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) * laplaceHittingRate d R D s :=
    mul_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_nonneg (Real.exp_pos _).le (hnonneg u hu))
      (laplaceHittingRate_pos hR (lt_trans hR hdR)).le
  have heq_enn : ENNReal.ofReal (∫ t in Set.Ioi 0, Real.exp (-s * t) * causalConvolution g h t) =
      ENNReal.ofReal
        ((∫ u in Set.Ioi 0, Real.exp (-s * u) * g u) * laplaceHittingRate d R D s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_conv
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hnonneg_conv t ht), ← lintegral_congr_ae hae_eq, ← hswap, hlhs]
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg_lhs hnonneg_rhs).mp heq_enn

/-- Laplace-domain derivation of Eq. (7) (`SitoLaplaceSystem`, `\label{eq:SITO_S}`) from the
coupled time-domain Volterra convolution equations Eq. (6) (`SitoVolterraSystem`,
`\label{eq:B_SE}`, `MAIN.tex:252-273`). -/
theorem SitoVolterraSystem.toSitoLaplaceSystem
    {N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s : ℝ} {n₁ n₂ : ℝ → ℝ}
    (hR₁ : 0 < R₁) (hd₁T : R₁ < d₁T) (hd₁B : R₁ < d₁B₂)
    (hR₂ : 0 < R₂) (hd₂T : R₂ < d₂T) (hd₂B : R₂ < d₂B₁)
    (hD : 0 < D) (hs : 0 < s)
    (hm₁ : Measurable n₁) (hm₂ : Measurable n₂)
    (hnn₁ : ∀ t : ℝ, 0 < t → 0 ≤ n₁ t) (hnn₂ : ∀ t : ℝ, 0 < t → 0 ≤ n₂ t)
    (hint₁ : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * n₁ t) (Set.Ioi 0))
    (hint₂ : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * n₂ t) (Set.Ioi 0))
    (hvolt : SitoVolterraSystem N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D n₁ n₂) :
    SitoLaplaceSystem N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s
      (∫ t in Set.Ioi 0, Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, n₁ u)
      (∫ t in Set.Ioi 0, Real.exp (-s * t) * ∫ u in Set.Ioc 0 t, n₂ u) := by
  obtain ⟨_, hN₁_lap⟩ := laplace_setIntegral_Ioc_eq hs hm₁ hnn₁ hint₁
  obtain ⟨_, hN₂_lap⟩ := laplace_setIntegral_Ioc_eq hs hm₂ hnn₂ hint₂
  obtain ⟨hconv₂_int, hconv₂_lap⟩ := laplace_causalConvolution_eq hR₁ hd₁B hD hs hm₂ hnn₂ hint₂
  obtain ⟨hconv₁_int, hconv₁_lap⟩ := laplace_causalConvolution_eq hR₂ hd₂B hD hs hm₁ hnn₁ hint₁
  have hf₁_int := integrableOn_exp_mul_sisoHittingRate hR₁ hd₁T hD hs
  have hf₂_int := integrableOn_exp_mul_sisoHittingRate hR₂ hd₂T hD hs
  have hlap₁ : ∫ t in Set.Ioi 0, Real.exp (-s * t) * n₁ t =
      N_T * laplaceHittingRate d₁T R₁ D s -
        (∫ u in Set.Ioi 0, Real.exp (-s * u) * n₂ u) * laplaceHittingRate d₁B₂ R₁ D s := by
    have heq : EqOn (fun t : ℝ ↦ Real.exp (-s * t) * n₁ t)
        (fun t : ℝ ↦ N_T * (Real.exp (-s * t) * sisoHittingRate d₁T R₁ D t) -
          Real.exp (-s * t) * causalConvolution n₂ (sisoHittingRate d₁B₂ R₁ D) t) (Set.Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only
      rw [(hvolt t ht).1]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_sub (hf₁_int.const_mul N_T) hconv₂_int,
      integral_const_mul, sisoHittingRate_laplace hR₁ hd₁T hD hs, hconv₂_lap]
  have hlap₂ : ∫ t in Set.Ioi 0, Real.exp (-s * t) * n₂ t =
      N_T * laplaceHittingRate d₂T R₂ D s -
        (∫ u in Set.Ioi 0, Real.exp (-s * u) * n₁ u) * laplaceHittingRate d₂B₁ R₂ D s := by
    have heq : EqOn (fun t : ℝ ↦ Real.exp (-s * t) * n₂ t)
        (fun t : ℝ ↦ N_T * (Real.exp (-s * t) * sisoHittingRate d₂T R₂ D t) -
          Real.exp (-s * t) * causalConvolution n₁ (sisoHittingRate d₂B₁ R₂ D) t) (Set.Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only
      rw [(hvolt t ht).2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_sub (hf₂_int.const_mul N_T) hconv₁_int,
      integral_const_mul, sisoHittingRate_laplace hR₂ hd₂T hD hs, hconv₁_lap]
  refine ⟨?_, ?_⟩
  · rw [hN₁_lap, hN₂_lap, hlap₁]
    field_simp [hs.ne']
  · rw [hN₂_lap, hN₁_lap, hlap₂]
    field_simp [hs.ne']

/-- Equivalence between Eq. (7) (`\label{eq:SITO_S}`) and Eq. (8) (`\label{eq:1*2Mat}`). -/
theorem sitoLaplaceMatrix_mulVec_iff {N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s Nhat₁ Nhat₂ : ℝ} :
    sitoLaplaceMatrix d₁B₂ d₂B₁ R₁ R₂ D s *ᵥ ![Nhat₁, Nhat₂] =
        sitoLaplaceRhs N_T d₁T d₂T R₁ R₂ D s ↔
      SitoLaplaceSystem N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s Nhat₁ Nhat₂ := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [sitoLaplaceMatrix, sitoLaplaceRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, sitoLaplaceMatrix, sitoLaplaceRhs, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith

/-- Determinant `1 - f̂_{(C₁, B₂)}(s) f̂_{(C₂, B₁)}(s)` of `sitoLaplaceMatrix`. -/
def sitoLaplaceDet (d₁B₂ d₂B₁ R₁ R₂ D s : ℝ) : ℝ :=
  1 - laplaceHittingRate d₁B₂ R₁ D s * laplaceHittingRate d₂B₁ R₂ D s

/-- Determinant formula for `sitoLaplaceMatrix`. -/
theorem sitoLaplaceMatrix_det (d₁B₂ d₂B₁ R₁ R₂ D s : ℝ) :
    (sitoLaplaceMatrix d₁B₂ d₂B₁ R₁ R₂ D s).det = sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s := by
  simp [sitoLaplaceMatrix, sitoLaplaceDet, Matrix.det_fin_two]

/-- Strict positivity of `sitoLaplaceDet` whenever `0 < R₁ < d₁B₂`, `0 < R₂ < d₂B₁`, `0 < D`,
and `0 < s`. -/
theorem sitoLaplaceDet_pos {d₁B₂ d₂B₁ R₁ R₂ D s : ℝ}
    (hR₁ : 0 < R₁) (hd₁ : R₁ < d₁B₂) (hR₂ : 0 < R₂) (hd₂ : R₂ < d₂B₁) (hD : 0 < D) (hs : 0 < s) :
    0 < sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s := by
  rw [sitoLaplaceDet]
  have h1_pos := laplaceHittingRate_pos (s := s) (D := D) hR₁ (lt_trans hR₁ hd₁)
  have h1_lt := laplaceHittingRate_lt_one hR₁ hd₁ hD hs
  have h2_lt := laplaceHittingRate_lt_one hR₂ hd₂ hD hs
  nlinarith

/-- Closed-form Laplace-domain cumulative absorption `N̂₁(s)` for receiver `R₁` from Eq. (9). -/
def sitoLaplaceSol₁ (N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s : ℝ) : ℝ :=
  (N_T / s) *
    (laplaceHittingRate d₁T R₁ D s -
      laplaceHittingRate d₁B₂ R₁ D s * laplaceHittingRate d₂T R₂ D s) /
    sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s

/-- Closed-form Laplace-domain cumulative absorption `N̂₂(s)` for receiver `R₂` from Eq. (9). -/
def sitoLaplaceSol₂ (N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s : ℝ) : ℝ :=
  (N_T / s) *
    (laplaceHittingRate d₂T R₂ D s -
      laplaceHittingRate d₂B₁ R₂ D s * laplaceHittingRate d₁T R₁ D s) /
    sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s

/-- Verification that `![sitoLaplaceSol₁, sitoLaplaceSol₂]` solves Eqs. (7)–(9) whenever
`sitoLaplaceDet ≠ 0`. -/
theorem sitoLaplaceMatrix_mulVec_sol {N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s : ℝ}
    (hdet : sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s ≠ 0) :
    sitoLaplaceMatrix d₁B₂ d₂B₁ R₁ R₂ D s *ᵥ
        ![sitoLaplaceSol₁ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s,
          sitoLaplaceSol₂ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s] =
      sitoLaplaceRhs N_T d₁T d₂T R₁ R₂ D s := by
  by_cases hs0 : s = 0
  · subst hs0
    ext i
    fin_cases i <;>
    · simp [Fin.zero_eta, Fin.mk_one, sitoLaplaceMatrix, sitoLaplaceRhs, sitoLaplaceSol₁,
        sitoLaplaceSol₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, sitoLaplaceMatrix, sitoLaplaceRhs, sitoLaplaceSol₁,
        sitoLaplaceSol₂, sitoLaplaceDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        at hdet ⊢
      have hdet' : 1 - laplaceHittingRate d₂B₁ R₂ D s * laplaceHittingRate d₁B₂ R₁ D s ≠ 0 := by
        rwa [mul_comm]
      field_simp [hdet, hdet', hs0]
      ring

/-- Explicit `2 × 2` matrix-inverse solution `M(s)⁻¹ b(s) = ![N̂₁(s), N̂₂(s)]`
(Eq. 9, `\label{eq:1*2Mat_Inv}`). -/
theorem sitoLaplaceMatrix_inv_mulVec {N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s : ℝ}
    (hdet : sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s ≠ 0) :
    (sitoLaplaceMatrix d₁B₂ d₂B₁ R₁ R₂ D s)⁻¹ *ᵥ sitoLaplaceRhs N_T d₁T d₂T R₁ R₂ D s =
      ![sitoLaplaceSol₁ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s,
        sitoLaplaceSol₂ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s] := by
  have hunit : IsUnit (sitoLaplaceMatrix d₁B₂ d₂B₁ R₁ R₂ D s).det := by
    rw [sitoLaplaceMatrix_det, isUnit_iff_ne_zero]
    exact hdet
  rw [← sitoLaplaceMatrix_mulVec_sol hdet, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec]

/-! ### Closed-form time-domain series expansion for `N₁(t)` in SITO (Eq. 10) -/

/-- Round-trip geometric attenuation ratio `ρ = (R₁ R₂) / (d_{(C₁, B₂)} d_{(C₂, B₁)})`
in Eq. (10). -/
def sitoLoopGain (R₁ R₂ d₁B₂ d₂B₁ : ℝ) : ℝ :=
  (R₁ * R₂) / (d₁B₂ * d₂B₁)

/-- Round-trip excess path length `Δ = d_{(C₁, B₂)} + d_{(C₂, B₁)} - R₁ - R₂` in Eq. (10). -/
def sitoLoopExcessDist (R₁ R₂ d₁B₂ d₂B₁ : ℝ) : ℝ :=
  d₁B₂ + d₂B₁ - R₁ - R₂

/-- `n`-th direct-path term in the infinite series for `N₁(t)`
(Eq. 10, `\label{eq:SITO_N1_detD}`). -/
def sitoDirectTerm (d₁T d₁B₂ d₂B₁ R₁ R₂ D t : ℝ) (n : ℕ) : ℝ :=
  (sitoLoopGain R₁ R₂ d₁B₂ d₂B₁) ^ n *
    TauCeti.Real.erfc (((d₁T - R₁) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁) /
      (2 * Real.sqrt (D * t)))

/-- `n`-th cross-receiver reflected term in the infinite series for `N₁(t)` (Eq. 10). -/
def sitoCrossTerm (d₂T d₁B₂ d₂B₁ R₁ R₂ D t : ℝ) (n : ℕ) : ℝ :=
  (sitoLoopGain R₁ R₂ d₁B₂ d₂B₁) ^ n *
    TauCeti.Real.erfc (((d₁B₂ + d₂T - R₁ - R₂) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁) /
      (2 * Real.sqrt (D * t)))

/-- Closed-form expected cumulative number of molecules `N₁(t)` absorbed by receiver `R₁` up to
time `t > 0` in a SITO channel (Eq. 10, `\label{eq:SITO_N1_detD}` of `arXiv:2304.13640v1`). -/
def sitoCumulativeAbsorbed₁ (N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D t : ℝ) : ℝ :=
  if 0 < t then
    (N_T * R₁ / d₁T) * ∑' n : ℕ, sitoDirectTerm d₁T d₁B₂ d₂B₁ R₁ R₂ D t n -
      (N_T * R₁ * R₂ / (d₁B₂ * d₂T)) * ∑' n : ℕ, sitoCrossTerm d₂T d₁B₂ d₂B₁ R₁ R₂ D t n
  else 0

/-- Strict sub-unity bound `0 < ρ < 1` for `sitoLoopGain` when `0 < R₁ < d₁B₂` and
`0 < R₂ < d₂B₁`. -/
theorem sitoLoopGain_pos_and_lt_one {R₁ R₂ d₁B₂ d₂B₁ : ℝ}
    (hR₁ : 0 < R₁) (hd₁ : R₁ < d₁B₂) (hR₂ : 0 < R₂) (hd₂ : R₂ < d₂B₁) :
    0 < sitoLoopGain R₁ R₂ d₁B₂ d₂B₁ ∧ sitoLoopGain R₁ R₂ d₁B₂ d₂B₁ < 1 := by
  have hd₁_pos : 0 < d₁B₂ := lt_trans hR₁ hd₁
  have hd₂_pos : 0 < d₂B₁ := lt_trans hR₂ hd₂
  rw [sitoLoopGain]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (mul_pos hd₁_pos hd₂_pos)]
  nlinarith

private theorem erfc_nonneg_and_le_one {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ TauCeti.Real.erfc x ∧ TauCeti.Real.erfc x ≤ 1 := by
  rw [TauCeti.Real.erfc_eq_two_mul_gaussianQ]
  refine ⟨mul_nonneg zero_le_two (ProbabilityTheory.gaussianQ_nonneg _), ?_⟩
  have hle : ProbabilityTheory.gaussianQ (Real.sqrt 2 * x) ≤ ProbabilityTheory.gaussianQ 0 :=
    ProbabilityTheory.antitone_gaussianQ (mul_nonneg (Real.sqrt_nonneg 2) hx)
  rw [ProbabilityTheory.gaussianQ_zero] at hle
  linarith

/-- Summability of the direct-path infinite series in Eq. (10). -/
theorem summable_sitoDirectTerm {d₁T d₁B₂ d₂B₁ R₁ R₂ D t : ℝ}
    (hR₁ : 0 < R₁) (hd₁ : R₁ < d₁B₂) (hR₂ : 0 < R₂) (hd₂ : R₂ < d₂B₁)
    (hd₁T : R₁ ≤ d₁T) (hD : 0 < D) (ht : 0 < t) :
    Summable (sitoDirectTerm d₁T d₁B₂ d₂B₁ R₁ R₂ D t) := by
  obtain ⟨hρ_pos, hρ_lt⟩ := sitoLoopGain_pos_and_lt_one hR₁ hd₁ hR₂ hd₂
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hρ_pos.le hρ_lt)
  · have harg : 0 ≤ ((d₁T - R₁) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁) /
        (2 * Real.sqrt (D * t)) := by
      have hex : 0 ≤ sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ := by
        unfold sitoLoopExcessDist; linarith
      have hnum : 0 ≤ (d₁T - R₁) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ :=
        add_nonneg (sub_nonneg.mpr hd₁T) (mul_nonneg (Nat.cast_nonneg n) hex)
      exact div_nonneg hnum (by positivity)
    exact mul_nonneg (pow_nonneg hρ_pos.le n) (erfc_nonneg_and_le_one harg).1
  · have harg : 0 ≤ ((d₁T - R₁) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁) /
        (2 * Real.sqrt (D * t)) := by
      have hex : 0 ≤ sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ := by
        unfold sitoLoopExcessDist; linarith
      have hnum : 0 ≤ (d₁T - R₁) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ :=
        add_nonneg (sub_nonneg.mpr hd₁T) (mul_nonneg (Nat.cast_nonneg n) hex)
      exact div_nonneg hnum (by positivity)
    calc
      sitoDirectTerm d₁T d₁B₂ d₂B₁ R₁ R₂ D t n
          ≤ (sitoLoopGain R₁ R₂ d₁B₂ d₂B₁) ^ n * 1 :=
            mul_le_mul_of_nonneg_left (erfc_nonneg_and_le_one harg).2 (pow_nonneg hρ_pos.le n)
      _ = (sitoLoopGain R₁ R₂ d₁B₂ d₂B₁) ^ n := mul_one _

/-- Summability of the cross-receiver infinite series in Eq. (10). -/
theorem summable_sitoCrossTerm {d₂T d₁B₂ d₂B₁ R₁ R₂ D t : ℝ}
    (hR₁ : 0 < R₁) (hd₁ : R₁ < d₁B₂) (hR₂ : 0 < R₂) (hd₂ : R₂ < d₂B₁)
    (hd₂T : R₂ ≤ d₂T) (hD : 0 < D) (ht : 0 < t) :
    Summable (sitoCrossTerm d₂T d₁B₂ d₂B₁ R₁ R₂ D t) := by
  obtain ⟨hρ_pos, hρ_lt⟩ := sitoLoopGain_pos_and_lt_one hR₁ hd₁ hR₂ hd₂
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hρ_pos.le hρ_lt)
  · have harg : 0 ≤ ((d₁B₂ + d₂T - R₁ - R₂) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁) /
        (2 * Real.sqrt (D * t)) := by
      have hex : 0 ≤ sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ := by
        unfold sitoLoopExcessDist; linarith
      have hnum : 0 ≤ (d₁B₂ + d₂T - R₁ - R₂) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ :=
        add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg n) hex)
      exact div_nonneg hnum (by positivity)
    exact mul_nonneg (pow_nonneg hρ_pos.le n) (erfc_nonneg_and_le_one harg).1
  · have harg : 0 ≤ ((d₁B₂ + d₂T - R₁ - R₂) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁) /
        (2 * Real.sqrt (D * t)) := by
      have hex : 0 ≤ sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ := by
        unfold sitoLoopExcessDist; linarith
      have hnum : 0 ≤ (d₁B₂ + d₂T - R₁ - R₂) + (n : ℝ) * sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ :=
        add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg n) hex)
      exact div_nonneg hnum (by positivity)
    calc
      sitoCrossTerm d₂T d₁B₂ d₂B₁ R₁ R₂ D t n
          ≤ (sitoLoopGain R₁ R₂ d₁B₂ d₂B₁) ^ n * 1 :=
            mul_le_mul_of_nonneg_left (erfc_nonneg_and_le_one harg).2 (pow_nonneg hρ_pos.le n)
      _ = (sitoLoopGain R₁ R₂ d₁B₂ d₂B₁) ^ n := mul_one _

/-- Laplace transform of a shifted `erfc` step `t ↦ erfc (L / (2 √(D t)))` on `(0, ∞)`
for `L > 0`. -/
private theorem laplace_erfc_shift {L D s : ℝ} (hL : 0 < L) (hD : 0 < D) (hs : 0 < s) :
    ∫ t in Set.Ioi 0, Real.exp (-s * t) *
        (if 0 < t then TauCeti.Real.erfc (L / (2 * Real.sqrt (D * t))) else 0) =
      (1 / s) * Real.exp (-(L * Real.sqrt (s / D))) := by
  have h := sisoCumulativeAbsorbed_laplace (N_T := 1) (d := L + 1) (R := 1) (D := D) (s := s)
    zero_lt_one (by linarith) hD hs
  have hL1 : L + 1 ≠ 0 := by linarith
  have heq_f : (fun t ↦ Real.exp (-s * t) * sisoCumulativeAbsorbed 1 (L + 1) 1 D t) =
      fun t ↦ (1 / (L + 1)) * (Real.exp (-s * t) *
        (if 0 < t then TauCeti.Real.erfc (L / (2 * Real.sqrt (D * t))) else 0)) := by
    ext t
    by_cases ht : 0 < t
    · simp only [sisoCumulativeAbsorbed_of_pos ht, ht, ↓reduceIte, add_sub_cancel_right]
      ring
    · simp [sisoCumulativeAbsorbed_of_nonpos (not_lt.mp ht), ht]
  rw [heq_f, integral_const_mul] at h
  rw [laplaceHittingRate_def, add_sub_cancel_right] at h
  have hcancel : (1 / (L + 1)) ≠ 0 := one_div_ne_zero hL1
  apply mul_left_cancel₀ hcancel
  calc
    (1 / (L + 1)) * ∫ t in Set.Ioi 0, Real.exp (-s * t) *
        (if 0 < t then TauCeti.Real.erfc (L / (2 * Real.sqrt (D * t))) else 0)
      = (1 / s) * ((1 / (L + 1)) * Real.exp (-(L * Real.sqrt (s / D)))) := h
    _ = (1 / (L + 1)) * ((1 / s) * Real.exp (-(L * Real.sqrt (s / D)))) := by ring

/-- Exact Laplace-domain equivalence between the closed-form SITO infinite series `N₁(t)`
in Eq. (10) and the `2 × 2` inverse matrix solution `N̂₁(s)` in Eq. (9). -/
theorem sitoCumulativeAbsorbed₁_laplace_eq_sol₁ {N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s : ℝ}
    (hR₁ : 0 < R₁) (hd₁T : R₁ < d₁T) (hd₁B : R₁ < d₁B₂)
    (hR₂ : 0 < R₂) (hd₂T : R₂ < d₂T) (hd₂B : R₂ < d₂B₁)
    (hD : 0 < D) (hs : 0 < s) :
    ∫ t in Set.Ioi 0, Real.exp (-s * t) *
        sitoCumulativeAbsorbed₁ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D t =
      sitoLaplaceSol₁ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s := by
  obtain ⟨hρ_pos, hρ_lt⟩ := sitoLoopGain_pos_and_lt_one hR₁ hd₁B hR₂ hd₂B
  have hΔ_pos : 0 < sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁ := by
    unfold sitoLoopExcessDist; linarith
  let ρ := sitoLoopGain R₁ R₂ d₁B₂ d₂B₁
  let Δ := sitoLoopExcessDist R₁ R₂ d₁B₂ d₂B₁
  let q := ρ * Real.exp (-(Δ * Real.sqrt (s / D)))
  have hρ_pos' : 0 < ρ := hρ_pos
  have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt_one : q < 1 := by
    have hexp_le : Real.exp (-(Δ * Real.sqrt (s / D))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Δ * Real.sqrt (s / D) := mul_nonneg hΔ_pos.le (Real.sqrt_nonneg _)
      linarith
    calc
      q = ρ * Real.exp (-(Δ * Real.sqrt (s / D))) := rfl
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hexp_le hρ_pos.le
      _ = ρ := mul_one _
      _ < 1 := hρ_lt
  have h_series_laplace : ∀ L₀ : ℝ, 0 < L₀ →
      (∫ t in Set.Ioi 0, Real.exp (-s * t) *
        (if 0 < t then ∑' n : ℕ, ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0)) =
      (1 / s) * Real.exp (-(L₀ * Real.sqrt (s / D))) / (1 - q) := by
    intro L₀ hL₀
    let g : ℕ → ℝ → ℝ := fun n t ↦
      Real.exp (-s * t) * (if 0 < t then ρ ^ n *
        TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0)
    have h_eq_tsum : ∀ t : ℝ,
        Real.exp (-s * t) * (if 0 < t then ∑' n : ℕ, ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0) =
        ∑' n : ℕ, g n t := by
      intro t
      by_cases ht : 0 < t
      · simp only [g, ht, ↓reduceIte, ← tsum_mul_left]
      · simp [g, ht]
    have hg_meas : ∀ n : ℕ, AEMeasurable (g n) (volume.restrict (Set.Ioi 0)) := by
      intro n
      have hm1 : Measurable (fun t : ℝ ↦ Real.exp (-s * t)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      have hm2 : Measurable (fun t : ℝ ↦ if 0 < t then ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0) := by
        refine Measurable.ite measurableSet_Ioi ?_ measurable_const
        have harg : Measurable (fun t : ℝ ↦ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) :=
          measurable_const.div
            (measurable_const.mul (Real.continuous_sqrt.comp
              (continuous_const.mul continuous_id)).measurable)
        exact ((TauCeti.Real.continuous_erfc.measurable.comp harg).const_mul (ρ ^ n))
      exact (hm1.mul hm2).aemeasurable
    have hg_nonneg : ∀ n : ℕ, 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g n := by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simp only [g, ht', ↓reduceIte]
      have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
        div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le)) (by positivity)
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (pow_nonneg hρ_pos.le n) (erfc_nonneg_and_le_one harg).1)
    have hg_int : ∀ n : ℕ,
        ∫ t in Set.Ioi 0, g n t = (1 / s) * Real.exp (-(L₀ * Real.sqrt (s / D))) * q ^ n := by
      intro n
      have hLn : 0 < L₀ + (n : ℝ) * Δ :=
        add_pos_of_pos_of_nonneg hL₀ (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le)
      have heq_n : (fun t ↦ g n t) = fun t ↦ ρ ^ n * (Real.exp (-s * t) *
          (if 0 < t then
            TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))
          else 0)) := by
        ext t
        by_cases ht : 0 < t <;> simp [g, ht]; ring
      rw [heq_n, integral_const_mul, laplace_erfc_shift hLn hD hs]
      dsimp [q]
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_sum : Real.exp (-(L₀ * Real.sqrt (s / D))) *
          Real.exp ((n : ℝ) * -(Δ * Real.sqrt (s / D))) =
          Real.exp (-((L₀ + (n : ℝ) * Δ) * Real.sqrt (s / D))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        ρ ^ n * ((1 / s) * Real.exp (-((L₀ + (n : ℝ) * Δ) * Real.sqrt (s / D))))
            = (1 / s) * (ρ ^ n * (Real.exp (-(L₀ * Real.sqrt (s / D))) *
                Real.exp ((n : ℝ) * -(Δ * Real.sqrt (s / D))))) := by
              rw [hexp_sum]; ring
        _ = (1 / s) * Real.exp (-(L₀ * Real.sqrt (s / D))) *
              (ρ ^ n * Real.exp ((n : ℝ) * -(Δ * Real.sqrt (s / D)))) := by ring
    have hg_summable : ∀ n : ℕ, IntegrableOn (g n) (Set.Ioi 0) := by
      intro n
      have hdom : IntegrableOn (fun t ↦ ρ ^ n * Real.exp (-s * t)) (Set.Ioi 0) := by
        have hexp_int : IntegrableOn (fun t ↦ Real.exp (-s * t)) (Set.Ioi 0) := by
          simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
        exact hexp_int.const_mul (ρ ^ n)
      refine hdom.mono' (hg_meas n).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simp only [g, ht', ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_pow, abs_of_pos hρ_pos']
      have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
        div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le)) (by positivity)
      rw [abs_of_nonneg (erfc_nonneg_and_le_one harg).1]
      calc
        Real.exp (-s * t) * (ρ ^ n *
            TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))))
          ≤ Real.exp (-s * t) * (ρ ^ n * 1) := by
            gcongr; exact (erfc_nonneg_and_le_one harg).2
        _ = ρ ^ n * Real.exp (-s * t) := by ring
    have hsum_norm : Summable (fun n ↦ ∫ t in Set.Ioi 0, ‖g n t‖) := by
      have hnorm_eq : ∀ n, (∫ t in Set.Ioi 0, ‖g n t‖) = ∫ t in Set.Ioi 0, g n t := by
        intro n
        refine integral_congr_ae ?_
        filter_upwards [hg_nonneg n] with t ht_nn
        exact Real.norm_of_nonneg ht_nn
      simp_rw [hnorm_eq, hg_int]
      exact (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left _
    have htonelli := (integral_tsum_of_summable_integral_norm hg_summable hsum_norm).symm
    have h_lhs_eq : (fun t ↦ Real.exp (-s * t) * (if 0 < t then ∑' n : ℕ, ρ ^ n *
        TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0)) =
        fun t ↦ ∑' n : ℕ, g n t := funext h_eq_tsum
    rw [h_lhs_eq, htonelli]
    simp_rw [hg_int]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one, ← div_eq_mul_inv]
  have h1 := h_series_laplace (d₁T - R₁) (sub_pos.mpr hd₁T)
  have h2 := h_series_laplace (d₁B₂ + d₂T - R₁ - R₂) (by linarith)
  let F₁ : ℝ → ℝ := fun t ↦ Real.exp (-s * t) *
    (if 0 < t then ∑' n : ℕ, sitoDirectTerm d₁T d₁B₂ d₂B₁ R₁ R₂ D t n else 0)
  let F₂ : ℝ → ℝ := fun t ↦ Real.exp (-s * t) *
    (if 0 < t then ∑' n : ℕ, sitoCrossTerm d₂T d₁B₂ d₂B₁ R₁ R₂ D t n else 0)
  have hF_eq : (fun t ↦ Real.exp (-s * t) *
      sitoCumulativeAbsorbed₁ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D t) =
      fun t ↦ (N_T * R₁ / d₁T) * F₁ t - (N_T * R₁ * R₂ / (d₁B₂ * d₂T)) * F₂ t := by
    ext t
    by_cases ht : 0 < t
    · simp only [sitoCumulativeAbsorbed₁, F₁, F₂, ht, ↓reduceIte]
      ring
    · simp [sitoCumulativeAbsorbed₁, F₁, F₂, ht]
  have hint_F : ∀ L₀ : ℝ, 0 < L₀ →
      IntegrableOn (fun t ↦ Real.exp (-s * t) *
        (if 0 < t then ∑' n : ℕ, ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0))
        (Set.Ioi 0) := by
    intro L₀ hL₀
    have hdom : IntegrableOn (fun t ↦ (1 - ρ)⁻¹ * Real.exp (-s * t)) (Set.Ioi 0) := by
      have hexp_int : IntegrableOn (fun t ↦ Real.exp (-s * t)) (Set.Ioi 0) := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
      exact hexp_int.const_mul (1 - ρ)⁻¹
    refine hdom.mono' ?_ ?_
    · have hm1 : Measurable (fun t : ℝ ↦ Real.exp (-s * t)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      have hm2 : Measurable (fun t : ℝ ↦ if 0 < t then ∑' n : ℕ, ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0) := by
        refine Measurable.ite measurableSet_Ioi ?_ measurable_const
        refine measurable_of_tendsto_metrizable (f := fun N t ↦ ∑ n ∈ Finset.range N, ρ ^ n *
            TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))) (fun N ↦ ?_) ?_
        · refine Finset.measurable_sum _ fun n _ ↦ ?_
          have harg : Measurable (fun t : ℝ ↦ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) :=
            measurable_const.div
              (measurable_const.mul (Real.continuous_sqrt.comp
                (continuous_const.mul continuous_id)).measurable)
          exact ((TauCeti.Real.continuous_erfc.measurable.comp harg).const_mul (ρ ^ n))
        · rw [tendsto_pi_nhds]
          intro t
          by_cases ht : 0 < t
          · have hsum : Summable (fun n : ℕ ↦ ρ ^ n *
                TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))) := by
              have hgeom : Summable (fun n : ℕ ↦ ρ ^ n) :=
                summable_geometric_of_lt_one hρ_pos.le hρ_lt
              refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
              · have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
                  div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le))
                    (by positivity)
                exact mul_nonneg (pow_nonneg hρ_pos.le n) (erfc_nonneg_and_le_one harg).1
              · have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
                  div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le))
                    (by positivity)
                calc
                  ρ ^ n * TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))
                      ≤ ρ ^ n * 1 := mul_le_mul_of_nonneg_left
                        (erfc_nonneg_and_le_one harg).2 (pow_nonneg hρ_pos.le n)
                  _ = ρ ^ n := mul_one _
            exact hsum.hasSum.tendsto_sum_nat
          · have hdt : D * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le (not_lt.mp ht)
            have h0 : TauCeti.Real.erfc 0 = 1 := by
              rw [TauCeti.Real.erfc_eq_two_mul_gaussianQ, mul_zero,
                ProbabilityTheory.gaussianQ_zero]
              norm_num
            simp only [Real.sqrt_eq_zero_of_nonpos hdt, mul_zero, div_zero, h0, mul_one]
            exact (summable_geometric_of_lt_one hρ_pos.le hρ_lt).hasSum.tendsto_sum_nat
      exact (hm1.mul hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simp only [ht', ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsum : Summable (fun n : ℕ ↦ ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))) := by
        have hgeom : Summable (fun n : ℕ ↦ ρ ^ n) := summable_geometric_of_lt_one hρ_pos.le hρ_lt
        refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
        · have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
            div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le))
              (by positivity)
          exact mul_nonneg (pow_nonneg hρ_pos.le n) (erfc_nonneg_and_le_one harg).1
        · have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
            div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le))
              (by positivity)
          calc
            ρ ^ n * TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))
                ≤ ρ ^ n * 1 := mul_le_mul_of_nonneg_left
                  (erfc_nonneg_and_le_one harg).2 (pow_nonneg hρ_pos.le n)
            _ = ρ ^ n := mul_one _
      have htsum_nonneg : 0 ≤ ∑' n : ℕ, ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) :=
        tsum_nonneg fun n ↦ by
          have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
            div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le))
              (by positivity)
          exact mul_nonneg (pow_nonneg hρ_pos.le n) (erfc_nonneg_and_le_one harg).1
      rw [abs_of_nonneg htsum_nonneg]
      have htsum_le : (∑' n : ℕ, ρ ^ n *
          TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))) ≤ (1 - ρ)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hρ_pos.le hρ_lt]
        refine hsum.tsum_le_tsum (fun n ↦ ?_) (summable_geometric_of_lt_one hρ_pos.le hρ_lt)
        have harg : 0 ≤ (L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)) :=
          div_nonneg (add_nonneg hL₀.le (mul_nonneg (Nat.cast_nonneg n) hΔ_pos.le)) (by positivity)
        calc
          ρ ^ n * TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t)))
              ≤ ρ ^ n * 1 := mul_le_mul_of_nonneg_left
                (erfc_nonneg_and_le_one harg).2 (pow_nonneg hρ_pos.le n)
          _ = ρ ^ n := mul_one _
      calc
        Real.exp (-s * t) * (∑' n : ℕ, ρ ^ n *
            TauCeti.Real.erfc ((L₀ + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))))
          ≤ Real.exp (-s * t) * (1 - ρ)⁻¹ := by gcongr
        _ = (1 - ρ)⁻¹ * Real.exp (-s * t) := by ring
  have hint1 : IntegrableOn F₁ (Set.Ioi 0) := hint_F (d₁T - R₁) (sub_pos.mpr hd₁T)
  have hint2 : IntegrableOn F₂ (Set.Ioi 0) := hint_F (d₁B₂ + d₂T - R₁ - R₂) (by linarith)
  rw [hF_eq, integral_sub (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul]
  change (N_T * R₁ / d₁T) * (∫ t in Set.Ioi 0, Real.exp (-s * t) *
      (if 0 < t then ∑' n : ℕ, ρ ^ n *
        TauCeti.Real.erfc (((d₁T - R₁) + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0)) -
    (N_T * R₁ * R₂ / (d₁B₂ * d₂T)) * (∫ t in Set.Ioi 0, Real.exp (-s * t) *
      (if 0 < t then ∑' n : ℕ, ρ ^ n *
        TauCeti.Real.erfc
          (((d₁B₂ + d₂T - R₁ - R₂) + (n : ℝ) * Δ) / (2 * Real.sqrt (D * t))) else 0)) =
    sitoLaplaceSol₁ N_T d₁T d₂T d₁B₂ d₂B₁ R₁ R₂ D s
  rw [h1, h2]
  have hq_eq : 1 - q = sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s := by
    dsimp [q, ρ, Δ]
    rw [sitoLaplaceDet, sitoLoopGain, sitoLoopExcessDist, laplaceHittingRate_def,
      laplaceHittingRate_def]
    have hexp : Real.exp (-((d₁B₂ - R₁) * Real.sqrt (s / D))) *
        Real.exp (-((d₂B₁ - R₂) * Real.sqrt (s / D))) =
        Real.exp (-((d₁B₂ + d₂B₁ - R₁ - R₂) * Real.sqrt (s / D))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hexp]
    ring
  rw [hq_eq]
  have hdet_ne : sitoLaplaceDet d₁B₂ d₂B₁ R₁ R₂ D s ≠ 0 :=
    (sitoLaplaceDet_pos hR₁ hd₁B hR₂ hd₂B hD hs).ne'
  have hd₁T_pos : 0 < d₁T := lt_trans hR₁ hd₁T
  have hd₂T_pos : 0 < d₂T := lt_trans hR₂ hd₂T
  have hd₁B_pos : 0 < d₁B₂ := lt_trans hR₁ hd₁B
  rw [sitoLaplaceSol₁, laplaceHittingRate_def, laplaceHittingRate_def, laplaceHittingRate_def]
  have hexp_cross : Real.exp (-((d₁B₂ - R₁) * Real.sqrt (s / D))) *
       Real.exp (-((d₂T - R₂) * Real.sqrt (s / D))) =
      Real.exp (-((d₁B₂ + d₂T - R₁ - R₂) * Real.sqrt (s / D))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hexp_cross]
  field_simp [hdet_ne, hs.ne', hd₁T_pos.ne', hd₂T_pos.ne', hd₁B_pos.ne']

/-! ### SIMO `p`-receiver Laplace-domain linear system (Eqs. 11–12) -/

/-- `p × p` Laplace-domain coupling matrix `M(s)` for a `p`-receiver SIMO channel
(Eq. 12, `\label{eq:1*pMat}` of `arXiv:2304.13640v1`). -/
def simoLaplaceMatrix {p : ℕ} (dB : Fin p → Fin p → ℝ) (R : Fin p → ℝ) (D s : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ if i = j then 1 else laplaceHittingRate (dB i j) (R i) D s

/-- Right-hand side vector `[N_T f̂_{(C₁, T)}(s) / s, …, N_T f̂_{(C_p, T)}(s) / s]` in Eq. (12). -/
def simoLaplaceRhs {p : ℕ} (N_T : ℝ) (dT R : Fin p → ℝ) (D s : ℝ) : Fin p → ℝ :=
  fun i ↦ N_T * laplaceHittingRate (dT i) (R i) D s / s

/-- Equivalence between the SIMO matrix equation `M(s) N̂(s) = b(s)` (Eq. 12) and the componentwise
Laplace-domain system (Eq. 11, `\label{eq:SIMO_S}`). -/
theorem simoLaplaceMatrix_mulVec_iff {p : ℕ} (dB : Fin p → Fin p → ℝ) (R : Fin p → ℝ)
    (N_T : ℝ) (dT : Fin p → ℝ) (D s : ℝ) (Nhat : Fin p → ℝ) :
    simoLaplaceMatrix dB R D s *ᵥ Nhat = simoLaplaceRhs N_T dT R D s ↔
      ∀ i : Fin p,
        Nhat i + ∑ j ∈ Finset.univ.erase i,
          laplaceHittingRate (dB i j) (R i) D s * Nhat j =
          N_T * laplaceHittingRate (dT i) (R i) D s / s := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hsplit : ∑ j : Fin p, simoLaplaceMatrix dB R D s i j * Nhat j =
      Nhat i + ∑ j ∈ Finset.univ.erase i,
        laplaceHittingRate (dB i j) (R i) D s * Nhat j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [simoLaplaceMatrix, ↓reduceIte, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hji]
  simp only [Matrix.mulVec, dotProduct, simoLaplaceRhs, hsplit]

/-- Strict row diagonal dominance implies nonsingularity (`IsUnit det`) of `simoLaplaceMatrix`
(justifying the matrix inverse in Eq. 12, `\label{eq:1*pMat}`). -/
theorem simoLaplaceMatrix_isUnit_det {p : ℕ} {dB : Fin p → Fin p → ℝ} {R : Fin p → ℝ} {D s : ℝ}
    (hR : ∀ i, 0 < R i) (hdB : ∀ i j, j ≠ i → 0 < dB i j)
    (hdom : ∀ i : Fin p,
      ∑ j ∈ Finset.univ.erase i, laplaceHittingRate (dB i j) (R i) D s < 1) :
    IsUnit (simoLaplaceMatrix dB R D s).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|)
    (by
      rcases Function.ne_iff.mp hv_ne with ⟨k, hk⟩
      exact ⟨k, Finset.mem_univ k⟩)
  have hvi₀_pos : 0 < |v i₀| := by
    rcases Function.ne_iff.mp hv_ne with ⟨k, hk⟩
    have hk_pos : 0 < |v k| := abs_pos.mpr hk
    exact lt_of_lt_of_le hk_pos (hi₀_max k (Finset.mem_univ k))
  have hrow := congr_fun hv_ker i₀
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hrow
  simp only [simoLaplaceMatrix, ↓reduceIte, one_mul] at hrow
  have hvi₀_eq : v i₀ = -∑ j ∈ Finset.univ.erase i₀,
      laplaceHittingRate (dB i₀ j) (R i₀) D s * v j := by
    have : v i₀ + ∑ j ∈ Finset.univ.erase i₀,
        (if i₀ = j then 1 else laplaceHittingRate (dB i₀ j) (R i₀) D s) * v j = 0 := hrow
    have hsum_eq : ∑ j ∈ Finset.univ.erase i₀,
        (if i₀ = j then 1 else laplaceHittingRate (dB i₀ j) (R i₀) D s) * v j =
        ∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s * v j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hji]
    linarith
  have habs_sum : |∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s * v j| ≤
      (∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s) * |v i₀| := by
    calc
      |∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s * v j|
          ≤ ∑ j ∈ Finset.univ.erase i₀, |laplaceHittingRate (dB i₀ j) (R i₀) D s * v j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s * |v j| := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
            rw [abs_mul, abs_of_pos (laplaceHittingRate_pos (hR i₀) (hdB i₀ j hji))]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s * |v i₀| := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
            exact mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j))
              (laplaceHittingRate_pos (hR i₀) (hdB i₀ j hji)).le
      _ = (∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s) * |v i₀| := by
            rw [Finset.sum_mul]
  have habs_eq : |v i₀| =
      |∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s * v j| := by
    rw [hvi₀_eq, abs_neg]
  have habs_le : |v i₀| ≤
      (∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s) * |v i₀| :=
    habs_eq.trans_le habs_sum
  have hlt : (∑ j ∈ Finset.univ.erase i₀, laplaceHittingRate (dB i₀ j) (R i₀) D s) * |v i₀| <
      1 * |v i₀| := mul_lt_mul_of_pos_right (hdom i₀) hvi₀_pos
  linarith

/-- Unique matrix-inverse solution of Eq. (12) (`\label{eq:1*pMat}`): whenever
`IsUnit (simoLaplaceMatrix dB R D s).det`, `M(s) N̂(s) = b(s)` iff `N̂(s) = M(s)⁻¹ b(s)`. -/
theorem simoLaplaceMatrix_mulVec_eq_iff_inv {p : ℕ} {dB : Fin p → Fin p → ℝ} {R : Fin p → ℝ}
    {N_T : ℝ} {dT : Fin p → ℝ} {D s : ℝ} {Nhat : Fin p → ℝ}
    (hunit : IsUnit (simoLaplaceMatrix dB R D s).det) :
    simoLaplaceMatrix dB R D s *ᵥ Nhat = simoLaplaceRhs N_T dT R D s ↔
      Nhat = (simoLaplaceMatrix dB R D s)⁻¹ *ᵥ simoLaplaceRhs N_T dT R D s := by
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Unconditional high-frequency (`s → ∞`) nonsingularity of `simoLaplaceMatrix` for any separated
`p`-receiver SIMO geometry (`R_i < dB i j` for `j ≠ i`), showing that strict row diagonal dominance
holds automatically on an unbounded Laplace half-line `(s₀, ∞)`. -/
theorem eventually_simoLaplaceMatrix_isUnit_det_atTop {p : ℕ} {dB : Fin p → Fin p → ℝ}
    {R : Fin p → ℝ} {D : ℝ} (hR : ∀ i, 0 < R i) (hdB : ∀ i j, j ≠ i → R i < dB i j)
    (hD : 0 < D) :
    ∀ᶠ s : ℝ in atTop, IsUnit (simoLaplaceMatrix dB R D s).det := by
  have hfin_sum : ∀ (S : Finset (Fin p)) (i : Fin p),
      (∀ j ∈ S, Tendsto (fun s : ℝ ↦ laplaceHittingRate (dB i j) (R i) D s) atTop (𝓝 0)) →
      Tendsto (fun s : ℝ ↦ ∑ j ∈ S, laplaceHittingRate (dB i j) (R i) D s) atTop (𝓝 0) := by
    intro S i
    refine Finset.induction_on S (by simp) fun a s ha ih hs ↦ ?_
    simp only [Finset.sum_insert ha]
    simpa using (hs a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  have hrow_lim : ∀ i : Fin p, Tendsto (fun s : ℝ ↦
      ∑ j ∈ Finset.univ.erase i, laplaceHittingRate (dB i j) (R i) D s) atTop (𝓝 0) := by
    intro i
    refine hfin_sum (Finset.univ.erase i) i fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hpos_sub : 0 < dB i j - R i := sub_pos.mpr (hdB i j hji)
    have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt (s / D)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_div_const hD tendsto_id)
    have harg : Tendsto (fun s : ℝ ↦ -((dB i j - R i) * Real.sqrt (s / D))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hpos_sub hsqrt)
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-((dB i j - R i) * Real.sqrt (s / D))))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp harg
    simpa [laplaceHittingRate_def] using hexp.const_mul (R i / dB i j)
  have hev_all : ∀ᶠ s : ℝ in atTop, ∀ i : Fin p,
      ∑ j ∈ Finset.univ.erase i, laplaceHittingRate (dB i j) (R i) D s < 1 := by
    rw [eventually_all]
    intro i
    exact (hrow_lim i).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev_all] with s hs_dom
  exact simoLaplaceMatrix_isUnit_det hR (fun i j hji ↦ lt_trans (hR i) (hdB i j hji)) hs_dom

/-- Specialization of `simoLaplaceMatrix` at `p = 2` to `sitoLaplaceMatrix`. -/
theorem simoLaplaceMatrix_two_eq_sito (d₁B₂ d₂B₁ R₁ R₂ D s : ℝ) :
    simoLaplaceMatrix ![![0, d₁B₂], ![d₂B₁, 0]] ![R₁, R₂] D s =
      sitoLaplaceMatrix d₁B₂ d₂B₁ R₁ R₂ D s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [simoLaplaceMatrix, sitoLaplaceMatrix]

end Papers.arxiv_2304_13640
