module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12909.Basic
public import Papers.arxiv_2301_12909.TransferMatrix

import PaperLib.Analysis.SpecialFunctions.HyperbolicRatioKernels
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancies and Genuine-Carrier Counterexamples (1D Sub-Diffusion)

Formalizes concrete counterexamples on canonical `SymParams`, `realLaplace`, and `linftyNorm`
carriers for the first two mathematical statement discrepancies in `arXiv:2301.12909v1`,
proved under standard Lean axioms (`erratum3`--`erratum4` live in `ErrataWave1D` and
`erratum5` lives in `ErrataSub2D`).

## Main declarations

* `erratum1_subdiffusion_min_a_counterexample`: refutes the printed definition
  $h = \min_j a_j$ in the 1D sub-diffusion convergence theorem on a 3-subdomain configuration
  with $a_j = 10$, $\kappa_j = 100$ ($h_j = 1$), $\nu = 1/2$, $T = 1$, and $k = 1$, and proves
  high-frequency blow-up of $\cosh(a_{\min} s^\nu) \hat{\rho}_{2,1}(s^\nu)$.
* `erratum2_subdiffusion_ci_counterexample`: refutes both the intermediate step bound on
  $\|\mathcal{L}^{-1}\{\gamma \hat{\rho}_{m,m}\}\|_{L^1(0,T)}$ and the 1D sub-diffusion
  convergence bound with the printed row-sum constant $c_i$ on a 3-subdomain configuration
  with $a = (10, 1, 10)$, $\kappa = (1, 1, 1)$, and $\nu = 1/2$.

## Source correspondence

* `Proof_DNWR.tex`:
  - `Proof_DNWR.tex:151-164`: `erratum1_subdiffusion_min_a_counterexample`.
  - `Proof_DNWR.tex:192,205-208,217-218`: `erratum2_subdiffusion_ci_counterexample`.

## Formalization Notes

Documents and establishes genuine-carrier counterexamples for discrepancies 1--2 in
`arXiv:2301.12909v1`; see `ErrataWave1D` and `ErrataSub2D` for discrepancies 3--5,
`Papers/arxiv_2301_12909/README.md` (`## Formalization Notes`) for full details, and
`Convergence1DSub`, `Convergence1DWave`, and `Convergence2D` for the repaired theorems.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2301_12909

/-! ### Shared Analytic and Transfer-Matrix Helpers -/

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ x - 1)
    (by ring)
  have h2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  rw [Real.Gamma_one, h2] at hconv
  simpa only [smul_eq_mul, show (2 - x) * 1 + (x - 1) * 2 = x by ring,
    show (2 - x) * 1 + (x - 1) * 1 = 1 by ring] using hconv

/-- Exact value of `Finset.univ.inf'` on `Fin (n + 1)` from a lower bound and an achieved index. -/
lemma fin_inf'_eq_of_forall {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (c : ℝ)
    (hk : f k ≤ c) (hle : ∀ j, c ≤ f j) :
    Finset.univ.inf' Finset.univ_nonempty f = c :=
  le_antisymm ((Finset.inf'_le f (Finset.mem_univ k)).trans hk)
    (Finset.le_inf' Finset.univ_nonempty f fun j _ ↦ hle j)

/-- Exact value of `Finset.univ.sup'` on `Fin (n + 1)` from an upper bound and an achieved index. -/
lemma fin_sup'_eq_of_forall {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (c : ℝ)
    (hle : ∀ j, f j ≤ c) (hk : c ≤ f k) :
    Finset.univ.sup' Finset.univ_nonempty f = c :=
  le_antisymm (Finset.sup'_le Finset.univ_nonempty f fun j _ ↦ hle j)
    (hk.trans (Finset.le_sup' f (Finset.mem_univ k)))

/-- Non-triviality of `volume.restrict (Ioc 0 T)` when `0 < T`. -/
lemma ae_Ioc_neBot {T : ℝ} (hT : 0 < T) :
    Filter.NeBot (ae (volume.restrict (Ioc (0 : ℝ) T))) := by
  refine ae_neBot.mpr fun hzero ↦ ?_
  have huniv := congrArg (fun μ : Measure ℝ ↦ μ univ) hzero
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, FunLike.coe_zero,
    Pi.zero_apply, ENNReal.ofReal_eq_zero] at huniv
  linarith

/-- Riemann--Lebesgue vanishing of `realLaplace K s` as `s → +∞` for `K ∈ L¹(0, ∞)`. -/
lemma tendsto_realLaplace_atTop_zero {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) :
    Tendsto (realLaplace K) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖K t‖)
    (Eventually.of_forall fun s ↦ ((Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t))).mul hK.aestronglyMeasurable))
    ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_) hK.norm ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun s : ℝ ↦ (-t) * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id
      exact (Real.tendsto_exp_atBot.comp hlin).congr fun s ↦ by simp [mul_comm]
    simpa using hexp.mul_const (K t)

/-- Continuity of `realLaplace K s` as `s → 0⁺` for `K ∈ L¹(0, ∞)`. -/
lemma tendsto_realLaplace_nhdsWithin_zero {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) :
    Tendsto (realLaplace K) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), K t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖K t‖)
    (Eventually.of_forall fun s ↦ ((Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t))).mul hK.aestronglyMeasurable))
    (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_) hK.norm ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hcont : Continuous fun s : ℝ ↦ Real.exp (-s * t) * K t := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- Convergence of truncated integrals `∫ τ in Ioc 0 T, K τ` as `T → +∞` for `K ∈ L¹(0, ∞)`. -/
lemma tendsto_setIntegral_Ioc_atTop {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) :
    Tendsto (fun T : ℝ ↦ ∫ τ in Ioc 0 T, K τ) atTop (𝓝 (∫ τ in Ioi (0 : ℝ), K τ)) := by
  have heq : ∀ᶠ T : ℝ in atTop,
      (∫ τ in Ioc 0 T, K τ) = ∫ τ in Ioi (0 : ℝ), (Ioc 0 T).indicator K τ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  refine (tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖K τ‖)
    (Eventually.of_forall fun _ ↦ hK.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun T ↦ ae_of_all _ fun τ ↦ norm_indicator_le_norm_self K τ)
    hK.norm ?_).congr' (heq.mono fun _ h ↦ h.symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop τ).mono fun T hT ↦ ?_)
  exact (Set.indicator_of_mem (⟨hτ, hT⟩ : τ ∈ Ioc 0 T) K).symm

/-- Continuity of the cumulative integral `t ↦ ∫ τ in Ioc 0 t, K τ` for `K ∈ L¹(0, ∞)`. -/
lemma continuous_setIntegral_Ioc {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) :
    Continuous fun t : ℝ ↦ ∫ τ in Ioc 0 t, K τ := by
  have hint : Integrable ((Ioi (0 : ℝ)).indicator K) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hK
  have hprim : Continuous fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, (Ioi (0 : ℝ)).indicator K τ :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0
  refine hprim.congr fun t ↦ ?_
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le ht,
      setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ioc t 0) ↦
        indicator_of_notMem (not_lt.mpr hτ.2) K,
      neg_zero]
  · rw [intervalIntegral.integral_of_le ht.le, setIntegral_indicator measurableSet_Ioi,
      inter_eq_left.mpr Ioc_subset_Ioi_self]

/-- `L^∞(0, T)` membership of `t ↦ ∫ τ in Ioc 0 t, K τ` for `K ∈ L¹(0, ∞)`. -/
lemma memLp_top_setIntegral_Ioc {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) (T : ℝ) :
    MemLp (fun t ↦ ∫ τ in Ioc 0 t, K τ) ⊤ (volume.restrict (Ioc 0 T)) := by
  refine memLp_top_of_bound (continuous_setIntegral_Ioc hK).aestronglyMeasurable
    (∫ τ in Ioi (0 : ℝ), ‖K τ‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hK.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      Ioc_subset_Ioi_self.eventuallySubset)

/-- Exponential-weight integrability of `t ↦ ∫ τ in Ioc 0 t, K τ` for `K ∈ L¹(0, ∞)` and `s > 0`. -/
lemma integrableOn_exp_neg_mul_setIntegral_Ioc {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * ∫ τ in Ioc 0 t, K τ) (Ioi 0) volume := by
  refine ((integrableOn_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0).const_mul
    (∫ τ in Ioi (0 : ℝ), ‖K τ‖)).mono' ((Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t))).mul
        (continuous_setIntegral_Ioc hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hK.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      Ioc_subset_Ioi_self.eventuallySubset)) (Real.exp_pos _).le

/-- Exponential-weight integrability on `(0, ∞)` inherited from `L¹(0, ∞)` when `0 ≤ s`. -/
lemma integrableOn_exp_neg_mul_of_integrableOn {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * K t) (Ioi 0) volume := by
  refine hK.norm.mono' ((Continuous.aestronglyMeasurable
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t))).mul hK.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))

/-- Explicit integral `∫ t in Ioi 0, exp (-s * t) = 1 / s` for `s > 0`. -/
lemma integral_exp_neg_mul_Ioi_zero {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) = 1 / s := by
  rw [integral_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0, mul_zero, Real.exp_zero]
  ring

/-- Laplace transform of `t ↦ ∫ τ in Ioc 0 t, K τ` equals `(1 / s) * realLaplace K s`. -/
lemma realLaplace_setIntegral_Ioc {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioi 0) volume) {s : ℝ} (hs : 0 < s) :
    realLaplace (fun t ↦ ∫ τ in Ioc 0 t, K τ) s = (1 / s) * realLaplace K s := by
  let K₁ := MeasureTheory.CausalKernelMeasure.ofDensity K
  let K₂ := MeasureTheory.CausalKernelMeasure.ofDensity (fun _ ↦ (1 : ℝ))
  have h₁ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₁.density τ) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_of_integrableOn hK hs.le).congr_fun
      (fun τ _ ↦ by simp [K₁, neg_mul]) measurableSet_Ioi
  have h₂ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₂.density τ) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0).congr_fun
      (fun τ _ ↦ by simp [K₂, neg_mul]) measurableSet_Ioi
  have hmul := MeasureTheory.CausalKernelMeasure.laplace_mul K₁ K₂ h₁ h₂
  have hK₁_lap : K₁.laplace s = realLaplace K s := by
    rw [MeasureTheory.CausalKernelMeasure.laplace_ofDensity, realLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [neg_mul]
  have hK₂_lap : K₂.laplace s = 1 / s := by
    rw [MeasureTheory.CausalKernelMeasure.laplace_ofDensity]
    have hcongr : (∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * 1) =
        ∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp [neg_mul]
    rw [hcongr, integral_exp_neg_mul_Ioi_zero hs]
  have hprod_lap : (K₁.mul K₂).laplace s = realLaplace (fun t ↦ ∫ τ in Ioc 0 t, K τ) s := by
    rw [MeasureTheory.CausalKernelMeasure.laplace_def,
      MeasureTheory.CausalKernelMeasure.atom_mul,
      MeasureTheory.CausalKernelMeasure.atom_ofDensity, zero_mul, zero_add, realLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hd1 : K₁.density = K := rfl
    have hd2 : K₂.density = fun _ ↦ (1 : ℝ) := rfl
    rw [MeasureTheory.CausalKernelMeasure.density_mul,
      MeasureTheory.CausalKernelMeasure.atom_ofDensity,
      MeasureTheory.CausalKernelMeasure.atom_ofDensity, zero_mul, zero_mul, add_zero, zero_add,
      hd1, hd2, TauCeti.causalConv_comm_real, TauCeti.causalConv_def,
      intervalIntegral.integral_of_le (mem_Ioi.mp ht).le]
    simp [neg_mul]
  rw [hprod_lap, hK₁_lap, hK₂_lap] at hmul
  linarith

/-- Lower bound on `linftyNorm T f` from `realLaplace f s` minus a bound on `∫_T^∞`. -/
lemma linftyNorm_ge_of_laplace_tail {f : ℝ → ℝ} {T s B : ℝ} (hT : 0 < T) (hs : 0 < s)
    (hf_mem : MemLp f ⊤ (volume.restrict (Ioc 0 T)))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (htail : |∫ t in Ioi T, Real.exp (-s * t) * f t| ≤ B) :
    s * (realLaplace f s - B) ≤ linftyNorm T f := by
  have hsplit : realLaplace f s =
      (∫ t in Ioc 0 T, Real.exp (-s * t) * f t) + ∫ t in Ioi T, Real.exp (-s * t) * f t := by
    rw [realLaplace_def, ← Ioc_union_Ioi_eq_Ioi hT.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hT.le))]
  have hIoc_le : |∫ t in Ioc 0 T, Real.exp (-s * t) * f t| ≤ (1 / s) * linftyNorm T f := by
    have hexp_int : IntegrableOn (fun t ↦ Real.exp (-s * t)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0
    have hexp_Ioc : IntegrableOn (fun t ↦ Real.exp (-s * t)) (Ioc 0 T) volume :=
      hexp_int.mono_set Ioc_subset_Ioi_self
    calc |∫ t in Ioc 0 T, Real.exp (-s * t) * f t|
        ≤ ∫ t in Ioc 0 T, |Real.exp (-s * t) * f t| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 T))
              (fun t ↦ Real.exp (-s * t) * f t)
      _ ≤ ∫ t in Ioc 0 T, Real.exp (-s * t) * linftyNorm T f := by
          refine setIntegral_mono_ae_restrict (hf_int.mono_set Ioc_subset_Ioi_self).abs
            (hexp_Ioc.mul_const _) ?_
          filter_upwards [ae_abs_le_linftyNorm hf_mem] with t ht
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      _ = (∫ t in Ioc 0 T, Real.exp (-s * t)) * linftyNorm T f := integral_mul_const _ _
      _ ≤ (∫ t in Ioi (0 : ℝ), Real.exp (-s * t)) * linftyNorm T f :=
          mul_le_mul_of_nonneg_right
            (setIntegral_mono_set hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
              Ioc_subset_Ioi_self.eventuallySubset)
            (linftyNorm_nonneg T f)
      _ = (1 / s) * linftyNorm T f := by rw [integral_exp_neg_mul_Ioi_zero hs]
  have h1 : realLaplace f s - B ≤ (1 / s) * linftyNorm T f := by
    have h2 : realLaplace f s - ∫ t in Ioi T, Real.exp (-s * t) * f t ≤
        |∫ t in Ioc 0 T, Real.exp (-s * t) * f t| := by
      rw [hsplit, add_sub_cancel_right]
      exact le_abs_self _
    have h3 : -B ≤ -(∫ t in Ioi T, Real.exp (-s * t) * f t) :=
      neg_le_neg ((le_abs_self _).trans htail)
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hs.le
  rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at hmul

/-- Non-existence of an `L^1(0, ∞)` inverse Laplace kernel when the symbol diverges to `+∞`. -/
lemma not_exists_integrableOn_realLaplace_of_atTop {F : ℝ → ℝ}
    (hF : Tendsto F atTop atTop) :
    ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧ ∀ s > 0, realLaplace K s = F s := by
  rintro ⟨K, hK, heq⟩
  have h0 := tendsto_realLaplace_atTop_zero hK
  have h1 : ∀ᶠ s : ℝ in atTop, realLaplace K s < 1 :=
    h0.eventually (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ s : ℝ in atTop, 1 ≤ F s := hF.eventually_ge_atTop 1
  obtain ⟨s, ⟨hs_pos, hs_lt⟩, hs_ge⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and h1 |>.and h2).exists
  linarith [heq s hs_pos]

/-- Non-existence of an `L^1(0, ∞)` inverse Laplace kernel when the `s → +∞` limit is nonzero. -/
lemma not_exists_integrableOn_realLaplace_of_tendsto_ne_zero {F : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hF : Tendsto F atTop (𝓝 c)) :
    ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧ ∀ s > 0, realLaplace K s = F s := by
  rintro ⟨K, hK, heq⟩
  have h0 := tendsto_realLaplace_atTop_zero hK
  have hlim : Tendsto (realLaplace K) atTop (𝓝 c) :=
    hF.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ (heq s hs).symm)
  exact hc (tendsto_nhds_unique hlim h0)

/-- Unit step input `t ↦ if 0 < t then 1 else 0` has `linftyNorm T = 1`, `laplace = 1/s`. -/
lemma step_one_linftyNorm {T : ℝ} (hT : 0 < T) :
    let u : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
    MemLp u ⊤ (volume.restrict (Ioc 0 T)) ∧ linftyNorm T u = 1 ∧
      ∀ s > 0, realLaplace u s = 1 / s := by
  intro u
  have hmeas : Measurable u := measurable_const.ite measurableSet_Ioi measurable_const
  have hmem : MemLp u ⊤ (volume.restrict (Ioc 0 T)) := by
    refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [u, ht.1]
  have hle : linftyNorm T u ≤ 1 := by
    refine linftyNorm_le_of_ae_le zero_le_one ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [u, ht.1]
  have hge : 1 ≤ linftyNorm T u := by
    have _ := ae_Ioc_neBot hT
    obtain ⟨t, ht_Ioc, ht_le⟩ :=
      ((ae_restrict_mem measurableSet_Ioc).and (ae_abs_le_linftyNorm hmem)).exists
    simpa [u, ht_Ioc.1] using ht_le
  refine ⟨hmem, le_antisymm hle hge, fun s hs ↦ ?_⟩
  rw [realLaplace_def]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * u t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [u, mem_Ioi.mp ht]
  rw [hcongr, integral_exp_neg_mul_Ioi_zero hs]

/-- Definitional unfolding of `SplitParams.h`. -/
lemma split_h_eq {mL mR : ℕ} (p : SplitParams mL mR) (j : Fin (mL + 1 + mR)) :
    p.h j = p.a j / Real.sqrt (p.κ j) := rfl

/-- Definitional unfolding of `SplitParams.σ`. -/
lemma split_σ_eq {mL mR : ℕ} (p : SplitParams mL mR) (j : Fin (mL + 1 + mR)) (z : ℂ) :
    p.σ j z = Complex.sinh ((p.h j : ℂ) * z) := rfl

/-- Definitional unfolding of `SplitParams.γ`. -/
lemma split_γ_eq {mL mR : ℕ} (p : SplitParams mL mR) (j : Fin (mL + 1 + mR)) (z : ℂ) :
    p.γ j z = Complex.cosh ((p.h j : ℂ) * z) := rfl

/-- Definitional unfolding of `SplitParams.θStar`. -/
lemma split_θStar_eq {mL mR : ℕ} (p : SplitParams mL mR) (i : Fin (mL + mR)) :
    p.θStar i = if i.1 < mL then
      1 / (1 + Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩))
    else
      1 / (1 + Real.sqrt (p.κ ⟨i.1, by omega⟩ / p.κ ⟨i.1 + 1, by omega⟩)) := rfl

/-- Definitional unfolding of `SplitParams.ifaceL`. -/
lemma split_ifaceL_eq (mL mR : ℕ) (i : Fin mL) :
    SplitParams.ifaceL mL mR i = ⟨i.1, by omega⟩ := rfl

/-- Definitional unfolding of `SplitParams.subMid`. -/
lemma split_subMid_eq (mL mR : ℕ) :
    SplitParams.subMid mL mR = ⟨mL, by omega⟩ := rfl

/-- Explicit `ρHatOpt` entries for any homogeneous 3-subdomain `SymParams 1` configuration. -/
lemma symParams1_uniform_ρHatOpt {p : SymParams 1} {h₀ κ₀ : ℝ}
    (hh : ∀ j : Fin 3, p.h j = h₀) (hκ : ∀ j : Fin 3, p.κ j = κ₀)
    {z : ℂ} (hz : 0 < z.re) :
    p.θStar 0 = 1 / 2 ∧
    p.ρHatOpt z 0 0 = 0 ∧
    p.ρHatOpt z 0 1 = 1 / (2 * Complex.cosh ((h₀ : ℂ) * z)) ∧
    p.ρHatOpt z 1 0 = 1 / (2 * Complex.cosh ((h₀ : ℂ) * z)) ∧
    p.ρHatOpt z 1 1 = 0 := by
  have hκ0_pos : 0 < κ₀ := hκ 0 ▸ p.hκ_pos 0
  have hθ0 : p.θStar 0 = 1 / 2 := by
    have h0lt : (0 : Fin 2).1 < 1 := by decide
    simp only [split_θStar_eq, h0lt, ↓reduceIte, hκ, div_self hκ0_pos.ne', Real.sqrt_one]
    norm_num
  have hσ_eq : ∀ j : Fin 3, p.σ j z = Complex.sinh ((h₀ : ℂ) * z) := fun j ↦ by
    simp [split_σ_eq, hh j]
  have hγ_eq : ∀ j : Fin 3, p.γ j z = Complex.cosh ((h₀ : ℂ) * z) := fun j ↦ by
    simp [split_γ_eq, hh j]
  have hσ_ne : Complex.sinh ((h₀ : ℂ) * z) ≠ 0 := hσ_eq 0 ▸ p.σ_ne_zero_of_re_pos hz
  have hγ_ne : Complex.cosh ((h₀ : ℂ) * z) ≠ 0 := hγ_eq 0 ▸ p.γ_ne_zero_of_re_pos hz
  have hpg : p.prodGamma z 0 1 = Complex.cosh ((h₀ : ℂ) * z) := by
    change (∏ k ∈ Finset.Ico 0 1, if hk : k < 3 then p.γ ⟨k, hk⟩ z else 1) = _
    simp [hγ_eq 0]
  have hmk0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 1) = 0 := rfl
  have h0v : (0 : Fin 1).1 = 0 := rfl
  have h20v : (0 : Fin 2).1 = 0 := rfl
  have h21v : (1 : Fin 2).1 = 1 := rfl
  have hf30 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have hf31 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have hf20 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h00 : p.ρHatOpt z 0 0 = 0 := by
    rw [p.ρHatOpt_apply_of_lt z (by decide : (0 : Fin 2).1 < 1) 0, hmk0, p.ρHatOpt_left_apply,
      split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h20v, hf30, hf31, hf20, ↓reduceIte, hσ_eq 0, hσ_eq 1, hγ_eq 0, hγ_eq 1]
    have hnot : ¬(0 + 1 < 1) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
      mul_comm (Complex.sinh _), div_self (mul_ne_zero hγ_ne hσ_ne), sub_self, mul_zero]
  have h01 : p.ρHatOpt z 0 1 = 1 / (2 * Complex.cosh ((h₀ : ℂ) * z)) := by
    rw [p.ρHatOpt_apply_of_lt z (by decide : (0 : Fin 2).1 < 1) 1, hmk0, p.ρHatOpt_left_apply,
      split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h21v, hf30, hf31, hf20]
    have h10' : ¬((1 : ℕ) = 0) := by decide
    have h01' : ¬((0 : ℕ) = 1 + 1) := by decide
    have hc1' : ¬((0 : ℕ) < 1 ∧ 1 + 1 < 1) := by decide
    have hc2' : ¬((0 : ℕ) < 1 ∧ (1 : ℕ) = 1 - 1) := by decide
    rw [ite_eq_right h10', ite_eq_right h01', ite_eq_right hc1', ite_eq_right hc2',
      ite_true, hθ0, hκ 1, hκ 0, div_self hκ0_pos.ne',
      Real.sqrt_one, Complex.ofReal_one, mul_one, hσ_eq 0, hσ_eq 1, hpg]
    push_cast
    field_simp [hσ_ne, hγ_ne]
  have hθr : p.reflect.θStar 0 = 1 / 2 := by
    rw [p.reflect_θStar]
    simp only [split_θStar_eq, hκ, div_self hκ0_pos.ne', Real.sqrt_one]
    norm_num
  have hσr : ∀ j : Fin 3, p.reflect.σ j z = Complex.sinh ((h₀ : ℂ) * z) := fun j ↦ by
    rw [p.reflect_σ, hσ_eq]
  have hγr : ∀ j : Fin 3, p.reflect.γ j z = Complex.cosh ((h₀ : ℂ) * z) := fun j ↦ by
    rw [p.reflect_γ, hγ_eq]
  have hpgr : p.reflect.prodGamma z 0 1 = Complex.cosh ((h₀ : ℂ) * z) := by
    change (∏ k ∈ Finset.Ico 0 1, if hk : k < 3 then p.reflect.γ ⟨k, hk⟩ z else 1) = _
    simp [hγ_eq]
  have h10 : p.ρHatOpt z 1 0 = 1 / (2 * Complex.cosh ((h₀ : ℂ) * z)) := by
    rw [p.ρHatOpt_reflect_symm z 1 0]
    have hidx1 : (⟨1 + 1 - 1 - (1 : Fin 2).1, by omega⟩ : Fin 2) = 0 := by decide
    have hidx0 : (⟨1 + 1 - 1 - (0 : Fin 2).1, by omega⟩ : Fin 2) = 1 := by decide
    rw [hidx1, hidx0, p.reflect.ρHatOpt_apply_of_lt z (by decide : (0 : Fin 2).1 < 1) 1,
      show (⟨(0 : Fin 2).1, by decide⟩ : Fin 1) = 0 from rfl,
      p.reflect.ρHatOpt_left_apply, split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h21v, hf30, hf31, hf20]
    have h10' : ¬((1 : ℕ) = 0) := by decide
    have h01' : ¬((0 : ℕ) = 1 + 1) := by decide
    have hc1' : ¬((0 : ℕ) < 1 ∧ 1 + 1 < 1) := by decide
    have hc2' : ¬((0 : ℕ) < 1 ∧ (1 : ℕ) = 1 - 1) := by decide
    rw [ite_eq_right h10', ite_eq_right h01', ite_eq_right hc1', ite_eq_right hc2',
      ite_true, hθr, show p.reflect.κ 1 = κ₀ from hκ _,
      show p.reflect.κ 0 = κ₀ from hκ _, div_self hκ0_pos.ne', Real.sqrt_one, Complex.ofReal_one,
      mul_one, hσr 0, hσr 1, hpgr]
    push_cast
    field_simp [hσ_ne, hγ_ne]
  have h11 : p.ρHatOpt z 1 1 = 0 := by
    rw [p.ρHatOpt_reflect_symm z 1 1]
    have hidx1 : (⟨1 + 1 - 1 - (1 : Fin 2).1, by omega⟩ : Fin 2) = 0 := by decide
    rw [hidx1, p.reflect.ρHatOpt_apply_of_lt z (by decide : (0 : Fin 2).1 < 1) 0,
      show (⟨(0 : Fin 2).1, by decide⟩ : Fin 1) = 0 from rfl,
      p.reflect.ρHatOpt_left_apply, split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h20v, hf30, hf31, hf20, ↓reduceIte, hσr 0, hσr 1, hγr 0, hγr 1]
    have hnot : ¬(0 + 1 < 1) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
      mul_comm (Complex.sinh _), div_self (mul_ne_zero hγ_ne hσ_ne), sub_self, mul_zero]
  exact ⟨hθ0, h00, h01, h10, h11⟩

/-! ### 1. Sub-Diffusion Minimum Length Discrepancy (`Proof_DNWR.tex:156` vs `L164`) -/

/-- Counterexample on a genuine 3-subdomain `SymParams 1` configuration (`a = ![10, 10, 10]`,
`κ = ![100, 100, 100]`, so `h_j = 1` while `min_j a_j = 10`) at `ν = 1 / 2`, `T = 1`, and
`k = 1`, demonstrating that:
1. the exact `k = 1` DNWR error `w₁` strictly violates the printed convergence estimate when
   `A` is evaluated with `h = min_j a_j` (under both `h = min_j h_j` and `h = min_j a_j` in
   `c_i`), and
2. the rescaled symbol `cosh((min_j a_j) * s^ν) * (p.ρHatOpt (s^ν) 1 0).re` diverges to `+∞`
   as `s → +∞` and admits no `L^1(0, ∞)` inverse Laplace kernel. -/
theorem erratum1_subdiffusion_min_a_counterexample :
    let ν : ℝ := 1 / 2
    let T : ℝ := 1
    ∃ (p : SymParams 1) (w₀ w₁ : Fin 2 → ℝ → ℝ),
      p.a = ![10, 10, 10] ∧
      p.κ = ![100, 100, 100] ∧
      (∀ j : Fin 3, p.h j = 1) ∧
      (∀ j : Fin 2, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) ∧
      (∀ i : Fin 2, MemLp (w₁ i) ⊤ (volume.restrict (Ioc 0 T))) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm T (w₀ j)) = 1 ∧
      (∀ s : ℝ, 0 < s → ∀ i : Fin 2,
        (realLaplace (w₁ i) s : ℂ) =
          ((p.ρHatOpt ((s : ℂ) ^ (ν : ℂ))).mulVec
            (fun j ↦ (realLaplace (w₀ j) s : ℂ))) i) ∧
      (let h_lit : ℝ := Finset.univ.inf' Finset.univ_nonempty p.a
       let h_min : ℝ := Finset.univ.inf' Finset.univ_nonempty p.h
       let A_lit : ℝ := (1 - ν) * ν ^ (ν / (1 - ν)) * (h_lit / T ^ ν) ^ (1 / (1 - ν))
       let c_lit_h : ℝ := p.θStar 0 * (Real.sqrt (p.κ 1 / p.κ 0) +
         Real.sqrt (p.κ 1 / p.κ 0) * (2 * h_min / p.h 1))
       let c_lit_a : ℝ := p.θStar 0 * (Real.sqrt (p.κ 1 / p.κ 0) +
         Real.sqrt (p.κ 1 / p.κ 0) * (2 * h_lit / p.h 1))
       (2 * c_lit_h) * Real.exp (-A_lit) *
           Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm T (w₀ j)) <
         Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyNorm T (w₁ i)) ∧
       (2 * c_lit_a) * Real.exp (-A_lit) *
           Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm T (w₀ j)) <
         Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyNorm T (w₁ i)) ∧
       Tendsto (fun s : ℝ ↦ Real.cosh (h_lit * s ^ ν) *
         (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) atTop atTop ∧
       ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
         ∀ s > 0, realLaplace K s =
           Real.cosh (h_lit * s ^ ν) * (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) := by
  dsimp only
  let p : SymParams 1 :=
    { hmL := Nat.one_pos
      hmR := Nat.one_pos
      a := ![10, 10, 10]
      κ := ![100, 100, 100]
      ha_pos := fun j ↦ by fin_cases j <;> norm_num
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num
      x := ![0, 10, 20, 30]
      hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp_h : ∀ j : Fin 3, p.h j = 1 := fun j ↦ by
    fin_cases j <;> simp [p, split_h_eq, show (100 : ℝ) = 10 ^ 2 by norm_num]
  have hp_κ : ∀ j : Fin 3, p.κ j = 100 := fun j ↦ by fin_cases j <;> rfl
  let uStep : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  obtain ⟨hu_mem, hu_norm, hu_lap⟩ := step_one_linftyNorm (T := 1) one_pos
  let K₀ : ℝ → ℝ := fun τ ↦ (1 / 2) * Real.coshRatioKernel (1 / 2) 0 1 τ
  have hK₀_int : IntegrableOn K₀ (Ioi 0) volume :=
    (Real.integrableOn_coshRatioKernel_Ioi (by norm_num) (by norm_num) le_rfl one_pos).const_mul _
  let w₁₀ : ℝ → ℝ := fun t ↦ ∫ τ in Ioc 0 t, K₀ τ
  let w₀ : Fin 2 → ℝ → ℝ := ![0, uStep]
  let w₁ : Fin 2 → ℝ → ℝ := ![w₁₀, 0]
  have hw₀_mem : ∀ j : Fin 2, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 1)) := fun j ↦ by
    fin_cases j
    · simp [w₀]
    · exact hu_mem
  have hw₁_mem : ∀ i : Fin 2, MemLp (w₁ i) ⊤ (volume.restrict (Ioc 0 1)) := fun i ↦ by
    fin_cases i
    · exact memLp_top_setIntegral_Ioc hK₀_int 1
    · simp [w₁]
  have hw₀_sup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm 1 (w₀ j)) = 1 := by
    have h0 : linftyNorm 1 (w₀ 0) = 0 := by
      refine (linftyNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ ?_)).antisymm
        (linftyNorm_nonneg _ _)
      simp [w₀]
    have h1 : linftyNorm 1 (w₀ 1) = 1 := hu_norm
    exact fin_sup'_eq_of_forall _ 1 1
      (fun j ↦ by fin_cases j <;> simp [h0, h1]) (by simp [h1])
  have hK₀_lap : ∀ s > 0, realLaplace K₀ s = 1 / (2 * Real.cosh (s ^ (1 / 2 : ℝ))) :=
    fun s hs ↦ by
      rw [realLaplace_def]
      have hpull : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * K₀ t) =
          (1 / 2) * ∫ t in Ioi (0 : ℝ),
            Real.exp (-(s * t)) * Real.coshRatioKernel (1 / 2) 0 1 t := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [K₀]; rw [neg_mul]; ring
      rw [hpull, Real.laplace_coshRatioKernel (by norm_num) (by norm_num) le_rfl one_pos hs.le,
        zero_mul, Real.cosh_zero, one_mul]
      ring
  have hw₁₀_lap : ∀ s > 0, realLaplace w₁₀ s =
      1 / (2 * s * Real.cosh (s ^ (1 / 2 : ℝ))) := fun s hs ↦ by
    rw [realLaplace_setIntegral_Ioc hK₀_int hs, hK₀_lap s hs]
    ring
  have hrec : ∀ s : ℝ, 0 < s → ∀ i : Fin 2,
      (realLaplace (w₁ i) s : ℂ) =
        ((p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ))).mulVec
          (fun j ↦ (realLaplace (w₀ j) s : ℂ))) i := by
    intro s hs i
    have hpow : (s : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((s ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow hs.le (1 / 2)).symm
    have hz_pos : 0 < (((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ))).re := by
      rw [hpow, Complex.ofReal_re]
      exact Real.rpow_pos_of_pos hs _
    obtain ⟨_, h00, h01, h10, h11⟩ := symParams1_uniform_ρHatOpt hp_h hp_κ hz_pos
    have hw00 : realLaplace (w₀ 0) s = 0 := by simp [w₀, realLaplace_def]
    have hw01 : realLaplace (w₀ 1) s = 1 / s := hu_lap s hs
    fin_cases i
    · have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      rw [hi0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, hw00, hw01]
      change (realLaplace w₁₀ s : ℂ) = _
      rw [hw₁₀_lap s hs, hpow, Complex.ofReal_one, one_mul, ← Complex.ofReal_cosh]
      push_cast
      ring
    · have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [hi1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11, hw00]
      change (realLaplace 0 s : ℂ) = _
      simp [realLaplace_def]
  have hw₁₀_bd : ∀ t ≥ (1 : ℝ), |w₁₀ t| ≤ 2 * Real.exp (t - 1) := fun t ht1 ↦ by
    have ht0 : 0 < t := by linarith
    have heq_w : w₁₀ t = ∫ τ in Ioc 0 t,
        ProbabilityTheory.stretchedExpGeomKernel (1 / 2) 1 2 (-1) τ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      dsimp only [K₀]
      rw [Real.coshRatioKernel_def, sub_zero, add_zero, show (2 : ℝ) * 1 = 2 by norm_num]
      ring
    have hbd := ProbabilityTheory.integral_abs_stretchedExpGeomKernel_le (α := 1 / 2)
      (l₁ := 1) (l₂ := 2) (σ := -1) (t := t) (by norm_num) (by norm_num) one_pos two_pos
      (by norm_num) ht0
    have hden : (2 : ℝ) * ((1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^
        ((1 / 2 : ℝ) / (1 - 1 / 2))) ^ (1 - (1 / 2 : ℝ)) = 1 := by
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub, div_self (by norm_num), Real.rpow_one,
        show (1 / 2 : ℝ) * (1 / 2) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hgam : Real.Gamma (2 - 1 / 2) ≤ 1 :=
      gamma_le_one_of_mem_Icc (by norm_num) (by norm_num)
    have hexp_le1 : Real.exp (-((1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^
        ((1 / 2 : ℝ) / (1 - 1 / 2))) * (1 / t ^ (1 / 2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ)))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hpos : 0 ≤ ((1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^
          ((1 / 2 : ℝ) / (1 - 1 / 2))) *
          (1 / t ^ (1 / 2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) := by positivity
      linarith
    have hrpow_le : t ^ (1 / 2 : ℝ) ≤ t := by
      calc t ^ (1 / 2 : ℝ) ≤ t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
        _ = t := Real.rpow_one t
    have h1 : |w₁₀ t| ≤ 1 + t ^ (1 / 2 : ℝ) * Real.Gamma (2 - 1 / 2) := by
      calc |w₁₀ t|
          ≤ ∫ τ in Ioc 0 t, |ProbabilityTheory.stretchedExpGeomKernel (1 / 2) 1 2 (-1) τ| := by
            rw [heq_w]
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict (Ioc 0 t))
              (ProbabilityTheory.stretchedExpGeomKernel (1 / 2) 1 2 (-1))
        _ ≤ (1 + t ^ (1 / 2 : ℝ) * Real.Gamma (2 - 1 / 2)) * 1 := by
            rw [hden, div_one] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_left hexp_le1 (by positivity))
        _ = 1 + t ^ (1 / 2 : ℝ) * Real.Gamma (2 - 1 / 2) := mul_one _
    have h2 : t ^ (1 / 2 : ℝ) * Real.Gamma (2 - 1 / 2) ≤ t :=
      (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hgam).trans hrpow_le
    have h3 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    linarith
  have hw₁₀_norm_ge : (1 / 8 : ℝ) * Real.exp (-3) ≤ linftyNorm 1 w₁₀ := by
    have hs9 : (0 : ℝ) < 9 := by norm_num
    have hw₁₀_int9 := integrableOn_exp_neg_mul_setIntegral_Ioc hK₀_int hs9
    have htail : |∫ t in Ioi (1 : ℝ), Real.exp (-9 * t) * w₁₀ t| ≤
        (1 / 4) * Real.exp (-8) := by
      have hexp8 : IntegrableOn (fun t ↦ 2 * Real.exp (-8 * t)) (Ioi 1) volume :=
        (integrableOn_exp_mul_Ioi (a := -8) (by norm_num) 1).const_mul 2
      calc |∫ t in Ioi (1 : ℝ), Real.exp (-9 * t) * w₁₀ t|
          ≤ ∫ t in Ioi (1 : ℝ), |Real.exp (-9 * t) * w₁₀ t| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict (Ioi 1)) (fun t ↦ Real.exp (-9 * t) * w₁₀ t)
        _ ≤ ∫ t in Ioi (1 : ℝ), 2 * Real.exp (-8 * t) := by
            refine setIntegral_mono_on (hw₁₀_int9.mono_set (Ioi_subset_Ioi zero_le_one)).abs
              hexp8 measurableSet_Ioi fun t ht ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            calc Real.exp (-9 * t) * |w₁₀ t|
                ≤ Real.exp (-9 * t) * (2 * Real.exp (t - 1)) :=
                  mul_le_mul_of_nonneg_left (hw₁₀_bd t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
              _ = 2 * Real.exp (-8 * t - 1) := by
                  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
              _ ≤ 2 * Real.exp (-8 * t) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        _ = (1 / 4) * Real.exp (-8) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (a := -8) (by norm_num) 1, mul_one]
            ring
    have hlap9 : (1 / 18 : ℝ) * Real.exp (-3) ≤ realLaplace w₁₀ 9 := by
      rw [hw₁₀_lap 9 hs9]
      have hr9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hr9, Real.exp_neg, show (1 / 18 : ℝ) * (Real.exp 3)⁻¹ = 1 / (18 * Real.exp 3) by ring,
        show (2 : ℝ) * 9 * Real.cosh 3 = 18 * Real.cosh 3 by ring]
      refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [Real.cosh_eq]
      have h1 : Real.exp (-3) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hexp5 : Real.exp (-8) ≤ (1 / 6) * Real.exp (-3) := by
      have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-8)).le
      rw [← Real.exp_add, show (5 : ℝ) + -8 = -3 by norm_num] at hmul
      linarith
    have hlb := linftyNorm_ge_of_laplace_tail one_pos hs9
      (memLp_top_setIntegral_Ioc hK₀_int 1) hw₁₀_int9 htail
    linarith
  refine ⟨p, w₀, w₁, rfl, rfl, hp_h, hw₀_mem, hw₁_mem, hw₀_sup, hrec, ?_⟩
  have hh_lit : Finset.univ.inf' Finset.univ_nonempty p.a = 10 :=
    fin_inf'_eq_of_forall p.a 0 10 (by simp [p]) (fun j ↦ by fin_cases j <;> simp [p])
  have hh_min : Finset.univ.inf' Finset.univ_nonempty p.h = 1 :=
    fin_inf'_eq_of_forall p.h 0 1 (by simp [hp_h 0]) (fun j ↦ by simp [hp_h j])
  have hθ0 : p.θStar 0 = 1 / 2 :=
    (symParams1_uniform_ρHatOpt hp_h hp_κ (z := 1) (by simp)).1
  have hA_lit : (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) *
      ((Finset.univ.inf' Finset.univ_nonempty p.a) / (1 : ℝ) ^ (1 / 2 : ℝ)) ^
        (1 / (1 - (1 / 2 : ℝ))) = 25 := by
    rw [hh_lit]
    norm_num
  have hc_h : p.θStar 0 * (Real.sqrt (p.κ 1 / p.κ 0) +
      Real.sqrt (p.κ 1 / p.κ 0) * (2 * Finset.univ.inf' Finset.univ_nonempty p.h / p.h 1)) =
      3 / 2 := by
    rw [hθ0, hp_κ 1, hp_κ 0, hh_min, hp_h 1]
    norm_num
  have hc_a : p.θStar 0 * (Real.sqrt (p.κ 1 / p.κ 0) +
      Real.sqrt (p.κ 1 / p.κ 0) * (2 * Finset.univ.inf' Finset.univ_nonempty p.a / p.h 1)) =
      21 / 2 := by
    rw [hθ0, hp_κ 1, hp_κ 0, hh_lit, hp_h 1]
    norm_num
  have hw₁_sup_ge : linftyNorm 1 w₁₀ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyNorm 1 (w₁ i)) :=
    Finset.le_sup' (fun i ↦ linftyNorm 1 (w₁ i)) (Finset.mem_univ (0 : Fin 2))
  have hexp22 : (21 : ℝ) * Real.exp (-25) < (1 / 8) * Real.exp (-3) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (168 : ℝ) < Real.exp 22 := by
      calc (168 : ℝ) < 2 ^ 22 := by norm_num
        _ ≤ (Real.exp 1) ^ 22 := pow_le_pow_left₀ zero_le_two h2 22
        _ = Real.exp 22 := by rw [← Real.exp_nat_mul]; norm_num
    have hmul := mul_lt_mul_of_pos_right hpow (Real.exp_pos (-25))
    rw [← Real.exp_add, show (22 : ℝ) + -25 = -3 by norm_num] at hmul
    linarith
  have hexp22_h : (3 : ℝ) * Real.exp (-25) < (21 : ℝ) * Real.exp (-25) :=
    mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos _)
  have htend_blowup : Tendsto (fun s : ℝ ↦
      Real.cosh (Finset.univ.inf' Finset.univ_nonempty p.a * s ^ (1 / 2 : ℝ)) *
        (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 0).re) atTop atTop := by
    rw [hh_lit]
    have hdom : Tendsto (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (9 * s ^ (1 / 2 : ℝ)))
        atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num) (tendsto_rpow_atTop (by norm_num))))
    refine tendsto_atTop_mono' atTop ?_ hdom
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hpow : (s : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((s ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow hs.le (1 / 2)).symm
    have hz_pos : 0 < (((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ))).re := by
      rw [hpow, Complex.ofReal_re]; exact Real.rpow_pos_of_pos hs _
    obtain ⟨_, _, _, h10, _⟩ := symParams1_uniform_ρHatOpt hp_h hp_κ hz_pos
    rw [h10, hpow, Complex.ofReal_one, one_mul, ← Complex.ofReal_cosh,
      show (2 : ℂ) * (Real.cosh (s ^ (1 / 2 : ℝ)) : ℂ) =
        ((2 * Real.cosh (s ^ (1 / 2 : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    set y := s ^ (1 / 2 : ℝ)
    have hnum : (1 / 2 : ℝ) * Real.exp (10 * y) ≤ Real.cosh (10 * y) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(10 * y))]
    have hden : Real.cosh y ≤ Real.exp y := by
      rw [Real.cosh_eq]
      have : Real.exp (-y) ≤ Real.exp y :=
        Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hs.le (1 / 2 : ℝ)])
      linarith
    have halg : (1 / 4 : ℝ) * Real.exp (9 * y) =
        ((1 / 2) * Real.exp (10 * y)) / (2 * Real.exp y) := by
      rw [show (9 : ℝ) * y = 10 * y - y by ring, Real.exp_sub]
      have hene : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
      field_simp [hene]
      ring
    calc (1 / 4 : ℝ) * Real.exp (9 * y)
        = ((1 / 2) * Real.exp (10 * y)) / (2 * Real.exp y) := halg
      _ ≤ Real.cosh (10 * y) / (2 * Real.cosh y) :=
          div_le_div₀ (Real.cosh_pos _).le hnum (mul_pos two_pos (Real.cosh_pos y))
            (mul_le_mul_of_nonneg_left hden zero_le_two)
      _ = Real.cosh (10 * y) * (1 / (2 * Real.cosh y)) := by ring
  refine ⟨?_, ?_, htend_blowup, not_exists_integrableOn_realLaplace_of_atTop htend_blowup⟩
  · rw [hc_h, hA_lit, hw₀_sup]
    linarith
  · rw [hc_a, hA_lit, hw₀_sup]
    linarith

/-! ### 2. Sub-Diffusion Row-Sum Constant Discrepancy (`Proof_DNWR.tex:192,205-208,217-218`) -/

private lemma erratum2_hyperbolic_identities {y : ℝ} (hy : 0 < y) :
    (1 - Real.sinh (10 * y) * Real.cosh y / (Real.cosh (10 * y) * Real.sinh y) =
      -(Real.cosh (0 * y) / Real.cosh (10 * y) +
        2 * (Real.cosh (2 * y) / Real.cosh (10 * y)) +
        2 * (Real.cosh (4 * y) / Real.cosh (10 * y)) +
        2 * (Real.cosh (6 * y) / Real.cosh (10 * y)) +
        2 * (Real.cosh (8 * y) / Real.cosh (10 * y)))) ∧
    (Real.sinh (10 * y) / (Real.cosh (10 * y) * Real.sinh y) =
      2 * (Real.cosh (1 * y) / Real.cosh (10 * y)) +
      2 * (Real.cosh (3 * y) / Real.cosh (10 * y)) +
      2 * (Real.cosh (5 * y) / Real.cosh (10 * y)) +
      2 * (Real.cosh (7 * y) / Real.cosh (10 * y)) +
      2 * (Real.cosh (9 * y) / Real.cosh (10 * y))) ∧
    (Real.cosh y *
        ((1 / 2) * (1 - Real.sinh (10 * y) * Real.cosh y /
          (Real.cosh (10 * y) * Real.sinh y))) =
      -(1 / 2) * (2 * (Real.cosh (1 * y) / Real.cosh (10 * y)) +
        2 * (Real.cosh (3 * y) / Real.cosh (10 * y)) +
        2 * (Real.cosh (5 * y) / Real.cosh (10 * y)) +
        2 * (Real.cosh (7 * y) / Real.cosh (10 * y)) +
        Real.cosh (9 * y) / Real.cosh (10 * y))) := by
  set u : ℝ := Real.exp y
  have hu1 : 1 < u := Real.one_lt_exp_iff.mpr hy
  have hu : u ≠ 0 := (Real.exp_pos y).ne'
  have hu2 : (-1 : ℝ) + u ^ 2 ≠ 0 := by nlinarith
  have hu2' : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hcos_nat : ∀ k : ℕ, Real.cosh ((k : ℝ) * y) = (u ^ k + (u ^ k)⁻¹) / 2 := fun k ↦ by
    rw [Real.cosh_eq, Real.exp_neg, ← Real.exp_nat_mul]
  have hsin_nat : ∀ k : ℕ, Real.sinh ((k : ℝ) * y) = (u ^ k - (u ^ k)⁻¹) / 2 := fun k ↦ by
    rw [Real.sinh_eq, Real.exp_neg, ← Real.exp_nat_mul]
  have hc0 : Real.cosh (0 * y) = 1 := by simp
  have hcy : Real.cosh y = (u ^ 2 + 1) / (2 * u) := by
    rw [show y = (1 : ℕ) * y by simp, hcos_nat 1, pow_one]; field_simp [hu]
  have hsy : Real.sinh y = (u ^ 2 - 1) / (2 * u) := by
    rw [show y = (1 : ℕ) * y by simp, hsin_nat 1, pow_one]; field_simp [hu]
  have hc1 : Real.cosh (1 * y) = (u ^ 2 + 1) / (2 * u) := by simpa using hcy
  have hcos_val : ∀ k m : ℕ, 2 * k = m →
      Real.cosh ((k : ℝ) * y) = (u ^ m + 1) / (2 * u ^ k) := by
    intro k m hk
    subst hk
    rw [hcos_nat k]
    have hpow : u ^ k ≠ 0 := pow_ne_zero k hu
    field_simp [hpow]
    ring
  have hc2 : Real.cosh (2 * y) = (u ^ 4 + 1) / (2 * u ^ 2) := by
    simpa [Nat.cast_ofNat] using hcos_val 2 4 rfl
  have hc3 : Real.cosh (3 * y) = (u ^ 6 + 1) / (2 * u ^ 3) := by
    simpa [Nat.cast_ofNat] using hcos_val 3 6 rfl
  have hc4 : Real.cosh (4 * y) = (u ^ 8 + 1) / (2 * u ^ 4) := by
    simpa [Nat.cast_ofNat] using hcos_val 4 8 rfl
  have hc5 : Real.cosh (5 * y) = (u ^ 10 + 1) / (2 * u ^ 5) := by
    simpa [Nat.cast_ofNat] using hcos_val 5 10 rfl
  have hc6 : Real.cosh (6 * y) = (u ^ 12 + 1) / (2 * u ^ 6) := by
    simpa [Nat.cast_ofNat] using hcos_val 6 12 rfl
  have hc7 : Real.cosh (7 * y) = (u ^ 14 + 1) / (2 * u ^ 7) := by
    simpa [Nat.cast_ofNat] using hcos_val 7 14 rfl
  have hc8 : Real.cosh (8 * y) = (u ^ 16 + 1) / (2 * u ^ 8) := by
    simpa [Nat.cast_ofNat] using hcos_val 8 16 rfl
  have hc9 : Real.cosh (9 * y) = (u ^ 18 + 1) / (2 * u ^ 9) := by
    simpa [Nat.cast_ofNat] using hcos_val 9 18 rfl
  have hc10 : Real.cosh (10 * y) = (u ^ 20 + 1) / (2 * u ^ 10) := by
    simpa [Nat.cast_ofNat] using hcos_val 10 20 rfl
  have hs10 : Real.sinh (10 * y) = (u ^ 20 - 1) / (2 * u ^ 10) := by
    have h := hsin_nat 10
    simp only [Nat.cast_ofNat] at h
    rw [h]
    have hpow : u ^ 10 ≠ 0 := pow_ne_zero 10 hu
    field_simp [hpow]
  have hden20 : u ^ 20 + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hc0, hcy, hsy, hc2, hc4, hc6, hc8, hc10, hs10]
    field_simp [hu, hu2, hu2', hden20]
    ring
  · rw [hsy, hc1, hc3, hc5, hc7, hc9, hc10, hs10]
    field_simp [hu, hu2, hu2', hden20]
    ring
  · rw [hcy, hsy, hc1, hc3, hc5, hc7, hc9, hc10, hs10]
    field_simp [hu, hu2, hu2', hden20]
    ring

private lemma erratum2_symParams1_rhoHatOpt {p : SymParams 1}
    (hp_a : p.a = ![10, 1, 10]) (hp_κ : p.κ = ![1, 1, 1]) {s : ℝ} (hs : 0 < s) :
    let y : ℝ := s ^ (1 / 2 : ℝ)
    p.θStar 0 = 1 / 2 ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re =
      (1 / 2) * (1 - Real.sinh (10 * y) * Real.cosh y /
        (Real.cosh (10 * y) * Real.sinh y)) ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 1).re =
      (1 / 2) * (Real.sinh (10 * y) / (Real.cosh (10 * y) * Real.sinh y)) ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 0).re =
      (1 / 2) * (Real.sinh (10 * y) / (Real.cosh (10 * y) * Real.sinh y)) ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 1).re =
      (1 / 2) * (1 - Real.sinh (10 * y) * Real.cosh y /
        (Real.cosh (10 * y) * Real.sinh y)) ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).im = 0 ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 1).im = 0 ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 0).im = 0 ∧
    (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 1).im = 0 := by
  dsimp only
  set y : ℝ := s ^ (1 / 2 : ℝ)
  have hpow : (s : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (y : ℂ) := (Complex.ofReal_cpow hs.le (1 / 2)).symm
  have hκ_all : ∀ j : Fin 3, p.κ j = 1 := fun j ↦ by
    fin_cases j <;> simp [hp_κ]
  have hrκ_all : ∀ j : Fin 3, p.reflect.κ j = 1 := fun j ↦ hκ_all _
  have hh0 : p.h 0 = 10 := by simp [split_h_eq, hp_a, hκ_all 0]
  have hh1 : p.h 1 = 1 := by simp [split_h_eq, hp_a, hκ_all 1]
  have hh2 : p.h 2 = 10 := by simp [split_h_eq, hp_a, hκ_all 2]
  have hθ0 : p.θStar 0 = 1 / 2 := by
    simp only [split_θStar_eq, hκ_all, div_self one_ne_zero, Real.sqrt_one]
    norm_num
  have hθr : p.reflect.θStar 0 = 1 / 2 := by
    rw [p.reflect_θStar]
    simp only [split_θStar_eq, hκ_all, div_self one_ne_zero, Real.sqrt_one]
    norm_num
  have hσ0 : p.σ 0 (y : ℂ) = ((Real.sinh (10 * y) : ℝ) : ℂ) := by
    simp [split_σ_eq, hh0, Complex.ofReal_sinh]
  have hσ1 : p.σ 1 (y : ℂ) = ((Real.sinh y : ℝ) : ℂ) := by
    simp [split_σ_eq, hh1, Complex.ofReal_sinh]
  have hγ0 : p.γ 0 (y : ℂ) = ((Real.cosh (10 * y) : ℝ) : ℂ) := by
    simp [split_γ_eq, hh0, Complex.ofReal_cosh]
  have hγ1 : p.γ 1 (y : ℂ) = ((Real.cosh y : ℝ) : ℂ) := by
    simp [split_γ_eq, hh1, Complex.ofReal_cosh]
  have hpg : p.prodGamma (y : ℂ) 0 1 = ((Real.cosh (10 * y) : ℝ) : ℂ) := by
    change (∏ k ∈ Finset.Ico 0 1, if hk : k < 3 then p.γ ⟨k, hk⟩ (y : ℂ) else 1) = _
    rw [Finset.prod_Ico_succ_top (Nat.zero_le 0), Finset.Ico_self, Finset.prod_empty, one_mul,
      dite_eq_left (by decide : 0 < 3), show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hγ0]
  have hrσ0 : p.reflect.σ 0 (y : ℂ) = ((Real.sinh (10 * y) : ℝ) : ℂ) := by
    rw [p.reflect_σ]
    simp [split_σ_eq, hh2, Complex.ofReal_sinh]
  have hrσ1 : p.reflect.σ 1 (y : ℂ) = ((Real.sinh y : ℝ) : ℂ) := by
    rw [p.reflect_σ]
    exact hσ1
  have hrγ0 : p.reflect.γ 0 (y : ℂ) = ((Real.cosh (10 * y) : ℝ) : ℂ) := by
    rw [p.reflect_γ]
    simp [split_γ_eq, hh2, Complex.ofReal_cosh]
  have hrγ1 : p.reflect.γ 1 (y : ℂ) = ((Real.cosh y : ℝ) : ℂ) := by
    rw [p.reflect_γ]
    exact hγ1
  have hrpg : p.reflect.prodGamma (y : ℂ) 0 1 = ((Real.cosh (10 * y) : ℝ) : ℂ) := by
    change (∏ k ∈ Finset.Ico 0 1, if hk : k < 3 then p.reflect.γ ⟨k, hk⟩ (y : ℂ) else 1) = _
    rw [Finset.prod_Ico_succ_top (Nat.zero_le 0), Finset.Ico_self, Finset.prod_empty, one_mul,
      dite_eq_left (by decide : 0 < 3), show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hrγ0]
  have hmk0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 1) = 0 := rfl
  have h0v : (0 : Fin 1).1 = 0 := rfl
  have h20v : (0 : Fin 2).1 = 0 := rfl
  have h21v : (1 : Fin 2).1 = 1 := rfl
  have hf30 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have hf31 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have hf20 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h00 : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0 =
      (((1 / 2) * (1 - Real.sinh (10 * y) * Real.cosh y /
        (Real.cosh (10 * y) * Real.sinh y)) : ℝ) : ℂ) := by
    rw [hpow, p.ρHatOpt_apply_of_lt (y : ℂ) (by decide : (0 : Fin 2).1 < 1) 0,
      hmk0, p.ρHatOpt_left_apply, split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h20v, hf30, hf31, hf20, ↓reduceIte]
    rw [ite_eq_right (by decide : ¬(0 + 1 < 1)),
      hθ0, hκ_all, hκ_all, div_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
      hσ0, hσ1, hγ0, hγ1]
    push_cast
    rfl
  have h01 : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 1 =
      (((1 / 2) * (Real.sinh (10 * y) / (Real.cosh (10 * y) * Real.sinh y)) : ℝ) : ℂ) := by
    rw [hpow, p.ρHatOpt_apply_of_lt (y : ℂ) (by decide : (0 : Fin 2).1 < 1) 1,
      hmk0, p.ρHatOpt_left_apply, split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h21v, hf30, hf31, hf20]
    rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0)),
      ite_eq_right (by decide : ¬((0 : ℕ) = 1 + 1)),
      ite_eq_right (by decide : ¬((0 : ℕ) < 1 ∧ 1 + 1 < 1)),
      ite_eq_right (by decide : ¬((0 : ℕ) < 1 ∧ (1 : ℕ) = 1 - 1)),
      ite_true, hθ0, hκ_all, hκ_all, div_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
      hσ0, hσ1, hpg]
    push_cast
    rfl
  have h10 : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 0 =
      (((1 / 2) * (Real.sinh (10 * y) / (Real.cosh (10 * y) * Real.sinh y)) : ℝ) : ℂ) := by
    rw [hpow, p.ρHatOpt_reflect_symm (y : ℂ) 1 0]
    have hidx1 : (⟨1 + 1 - 1 - (1 : Fin 2).1, by omega⟩ : Fin 2) = 0 := by decide
    have hidx0 : (⟨1 + 1 - 1 - (0 : Fin 2).1, by omega⟩ : Fin 2) = 1 := by decide
    rw [hidx1, hidx0, p.reflect.ρHatOpt_apply_of_lt (y : ℂ) (by decide : (0 : Fin 2).1 < 1) 1,
      show (⟨(0 : Fin 2).1, by decide⟩ : Fin 1) = 0 from rfl,
      p.reflect.ρHatOpt_left_apply, split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h21v, hf30, hf31, hf20]
    rw [ite_eq_right (by decide : ¬((1 : ℕ) = 0)),
      ite_eq_right (by decide : ¬((0 : ℕ) = 1 + 1)),
      ite_eq_right (by decide : ¬((0 : ℕ) < 1 ∧ 1 + 1 < 1)),
      ite_eq_right (by decide : ¬((0 : ℕ) < 1 ∧ (1 : ℕ) = 1 - 1)),
      ite_true, hθr, hrκ_all, hrκ_all, div_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
      hrσ0, hrσ1, hrpg]
    push_cast
    rfl
  have h11 : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 1 =
      (((1 / 2) * (1 - Real.sinh (10 * y) * Real.cosh y /
        (Real.cosh (10 * y) * Real.sinh y)) : ℝ) : ℂ) := by
    rw [hpow, p.ρHatOpt_reflect_symm (y : ℂ) 1 1]
    have hidx1 : (⟨1 + 1 - 1 - (1 : Fin 2).1, by omega⟩ : Fin 2) = 0 := by decide
    rw [hidx1, p.reflect.ρHatOpt_apply_of_lt (y : ℂ) (by decide : (0 : Fin 2).1 < 1) 0,
      show (⟨(0 : Fin 2).1, by decide⟩ : Fin 1) = 0 from rfl,
      p.reflect.ρHatOpt_left_apply, split_ifaceL_eq, split_subMid_eq]
    dsimp only
    simp only [h0v, h20v, hf30, hf31, hf20, ↓reduceIte]
    rw [ite_eq_right (by decide : ¬(0 + 1 < 1)),
      hθr, hrκ_all, hrκ_all, div_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
      hrσ0, hrσ1, hrγ0, hrγ1]
    push_cast
    rfl
  rw [h00, h01, h10, h11]
  exact ⟨hθ0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma setIntegral_Ioi_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : IntegrableOn g (Ioi 0) volume) :
    (∫ t in Ioi (0 : ℝ), f t + g t) = (∫ t in Ioi (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), g t :=
  integral_add hf hg

private lemma setIntegral_Ioi_add5 {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ}
    (h₁ : IntegrableOn f₁ (Ioi 0) volume) (h₂ : IntegrableOn f₂ (Ioi 0) volume)
    (h₃ : IntegrableOn f₃ (Ioi 0) volume) (h₄ : IntegrableOn f₄ (Ioi 0) volume)
    (h₅ : IntegrableOn f₅ (Ioi 0) volume) :
    (∫ t in Ioi (0 : ℝ), f₁ t + f₂ t + f₃ t + f₄ t + f₅ t) =
      (∫ t in Ioi (0 : ℝ), f₁ t) + (∫ t in Ioi (0 : ℝ), f₂ t) +
      (∫ t in Ioi (0 : ℝ), f₃ t) + (∫ t in Ioi (0 : ℝ), f₄ t) +
      (∫ t in Ioi (0 : ℝ), f₅ t) := by
  have h12 : IntegrableOn (fun t ↦ f₁ t + f₂ t) (Ioi 0) volume := h₁.add h₂
  have h123 : IntegrableOn (fun t ↦ f₁ t + f₂ t + f₃ t) (Ioi 0) volume := h12.add h₃
  have h1234 : IntegrableOn (fun t ↦ f₁ t + f₂ t + f₃ t + f₄ t) (Ioi 0) volume := h123.add h₄
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma setIntegral_Ioi_neg (f : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), -f t) = -∫ t in Ioi (0 : ℝ), f t :=
  integral_neg f

private lemma setIntegral_Ioi_const_mul (c : ℝ) (f : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), c * f t) = c * ∫ t in Ioi (0 : ℝ), f t :=
  integral_const_mul c f

/-- Counterexample on a genuine 3-subdomain `SymParams 1` configuration (`a = ![10, 1, 10]`,
`κ = ![1, 1, 1]`, so `h_0 = h_2 = 10` and `h_1 = min_j h_j = 1`) at `ν = 1 / 2`, refuting both:
1. the intermediate step bound `‖L⁻¹{γ ρ̂_{m,m}}‖_{L^1(0, T)} ≤ θ_m^* √(κ_{m+1}/κ_m)` (showing
   an explicit `L^1(0, ∞)` inverse exists and every `L^1(0, ∞)` inverse has signed integral
   `-9 / 2`, hence `L^1(0, T)` norm exceeding `θ_m^* √(κ_{m+1}/κ_m) = 1 / 2` for large `T`),
   and
2. the headline 1D sub-diffusion convergence inequality at `k = 1` when `c_i` uses the printed
   factor `2 h / h_{m+1}` (`2 * c_lit = 3`, whereas `max_i linftyNorm T (w₁ i) > 9`). -/
theorem erratum2_subdiffusion_ci_counterexample :
    let ν : ℝ := 1 / 2
    ∃ p : SymParams 1,
      p.a = ![10, 1, 10] ∧
      p.κ = ![1, 1, 1] ∧
      (let h_min : ℝ := Finset.univ.inf' Finset.univ_nonempty p.h
       let c_lit : ℝ := p.θStar 0 * (Real.sqrt (p.κ 1 / p.κ 0) +
         Real.sqrt (p.κ 1 / p.κ 0) * (2 * h_min / p.h 1))
       c_lit = 3 / 2 ∧
       (∃ K₀ : ℝ → ℝ, IntegrableOn K₀ (Ioi 0) volume ∧
         ∀ s > 0, realLaplace K₀ s =
           Real.cosh (h_min * s ^ ν) * (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 0 0).re) ∧
       (∀ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume →
         (∀ s > 0, realLaplace K s =
           Real.cosh (h_min * s ^ ν) * (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 0 0).re) →
         ∫ τ in Ioi (0 : ℝ), K τ = -9 / 2 ∧
         ∃ T > 0, p.θStar 0 * Real.sqrt (p.κ 1 / p.κ 0) < ∫ τ in Ioc 0 T, |K τ|) ∧
       ∃ (T : ℝ) (w₀ w₁ : Fin 2 → ℝ → ℝ),
         0 < T ∧
         (∀ j : Fin 2, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T))) ∧
         (∀ i : Fin 2, MemLp (w₁ i) ⊤ (volume.restrict (Ioc 0 T))) ∧
         Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm T (w₀ j)) = 1 ∧
         (∀ s : ℝ, 0 < s → ∀ i : Fin 2,
           (realLaplace (w₁ i) s : ℂ) =
             ((p.ρHatOpt ((s : ℂ) ^ (ν : ℂ))).mulVec
               (fun j ↦ (realLaplace (w₀ j) s : ℂ))) i) ∧
         let A : ℝ := (1 - ν) * ν ^ (ν / (1 - ν)) * (h_min / T ^ ν) ^ (1 / (1 - ν))
         (2 * c_lit) * Real.exp (-A) *
             Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm T (w₀ j)) <
           Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyNorm T (w₁ i))) := by
  dsimp only
  let p : SymParams 1 :=
    { hmL := Nat.one_pos
      hmR := Nat.one_pos
      a := ![10, 1, 10]
      κ := ![1, 1, 1]
      ha_pos := fun j ↦ by fin_cases j <;> norm_num
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num
      x := ![0, 10, 11, 21]
      hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp_a : p.a = ![10, 1, 10] := rfl
  have hp_κ : p.κ = ![1, 1, 1] := rfl
  have hp_h0 : p.h 0 = 10 := by simp [p, split_h_eq]
  have hp_h1 : p.h 1 = 1 := by simp [p, split_h_eq]
  have hp_h2 : p.h 2 = 10 := by simp [p, split_h_eq]
  have hh_min : Finset.univ.inf' Finset.univ_nonempty p.h = 1 :=
    fin_inf'_eq_of_forall p.h 1 1 hp_h1.le fun j ↦ by
      fin_cases j
      · exact (hp_h0 ▸ by norm_num : (1 : ℝ) ≤ p.h 0)
      · exact hp_h1.ge
      · exact (hp_h2 ▸ by norm_num : (1 : ℝ) ≤ p.h 2)
  have hθ0 : p.θStar 0 = 1 / 2 := (erratum2_symParams1_rhoHatOpt hp_a hp_κ one_pos).1
  have hc_lit : p.θStar 0 * (Real.sqrt (p.κ 1 / p.κ 0) +
      Real.sqrt (p.κ 1 / p.κ 0) *
        (2 * Finset.univ.inf' Finset.univ_nonempty p.h / p.h 1)) = 3 / 2 := by
    rw [hθ0, hh_min, hp_h1]
    simp [hp_κ]
    norm_num
  let cker : ℝ → ℝ → ℝ := fun l τ ↦ Real.coshRatioKernel (1 / 2) l 10 τ
  have hcker_int : ∀ l : ℝ, 0 ≤ l → l < 10 → IntegrableOn (cker l) (Ioi 0) volume :=
    fun l hl hl10 ↦ Real.integrableOn_coshRatioKernel_Ioi (by norm_num) (by norm_num) hl hl10
  have hcker_lap : ∀ l : ℝ, 0 ≤ l → l < 10 → ∀ s > 0,
      realLaplace (cker l) s =
        Real.cosh (l * s ^ (1 / 2 : ℝ)) / Real.cosh (10 * s ^ (1 / 2 : ℝ)) :=
    fun l hl hl10 s hs ↦ by
      rw [realLaplace_def]
      have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * cker l t) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * Real.coshRatioKernel (1 / 2) l 10 t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [cker]; rw [neg_mul]
      rw [hcongr]
      exact Real.laplace_coshRatioKernel (α := 1 / 2) (by norm_num) (by norm_num) hl hl10 hs.le
  let K₀ : ℝ → ℝ := fun τ ↦ -(1 / 2) * (2 * cker 1 τ + 2 * cker 3 τ + 2 * cker 5 τ +
    2 * cker 7 τ + cker 9 τ)
  have hK₀_int : IntegrableOn K₀ (Ioi 0) volume := by
    have hi1 := (hcker_int 1 (by norm_num) (by norm_num)).const_mul 2
    have hi3 := (hcker_int 3 (by norm_num) (by norm_num)).const_mul 2
    have hi5 := (hcker_int 5 (by norm_num) (by norm_num)).const_mul 2
    have hi7 := (hcker_int 7 (by norm_num) (by norm_num)).const_mul 2
    have hi9 := hcker_int 9 (by norm_num) (by norm_num)
    exact ((((hi1.add hi3).add hi5).add hi7).add hi9).const_mul (-(1 / 2))
  have hK₀_lap : ∀ s > 0, realLaplace K₀ s =
      Real.cosh (Finset.univ.inf' Finset.univ_nonempty p.h * s ^ (1 / 2 : ℝ)) *
        (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re := by
    intro s hs
    have hi1 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 1 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 1 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi3 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 3 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 3 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi5 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 5 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 5 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi7 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 7 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 7 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi9 : IntegrableOn (fun t ↦ Real.exp (-s * t) * cker 9 t) (Ioi 0) volume :=
      integrableOn_exp_neg_mul_of_integrableOn (hcker_int 9 (by norm_num) (by norm_num)) hs.le
    have hsplit : realLaplace K₀ s = -(1 / 2) * (2 * realLaplace (cker 1) s +
        2 * realLaplace (cker 3) s + 2 * realLaplace (cker 5) s +
        2 * realLaplace (cker 7) s + realLaplace (cker 9) s) := by
      have heq : (fun t ↦ Real.exp (-s * t) * K₀ t) = fun t ↦ -(1 / 2) *
          (2 * (Real.exp (-s * t) * cker 1 t) + 2 * (Real.exp (-s * t) * cker 3 t) +
           2 * (Real.exp (-s * t) * cker 5 t) + 2 * (Real.exp (-s * t) * cker 7 t) +
           Real.exp (-s * t) * cker 9 t) := by
        ext t; dsimp only [K₀]; ring
      rw [realLaplace_def, heq, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_add5 hi1 hi3 hi5 hi7 hi9,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_const_mul]
      simp only [realLaplace_def]
    have h00_re := (erratum2_symParams1_rhoHatOpt hp_a hp_κ hs).2.1
    rw [hsplit, hcker_lap 1 (by norm_num) (by norm_num) s hs,
      hcker_lap 3 (by norm_num) (by norm_num) s hs,
      hcker_lap 5 (by norm_num) (by norm_num) s hs,
      hcker_lap 7 (by norm_num) (by norm_num) s hs,
      hcker_lap 9 (by norm_num) (by norm_num) s hs, hh_min, one_mul, h00_re]
    simpa only [one_mul] using
      (erratum2_hyperbolic_identities (Real.rpow_pos_of_pos hs (1 / 2))).2.2.symm
  have hK₀_zero : Tendsto (fun s : ℝ ↦ Real.cosh (s ^ (1 / 2 : ℝ)) *
      (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re) (𝓝[>] 0) (𝓝 (-9 / 2)) := by
    have h00_lim : Tendsto (fun s : ℝ ↦ Real.cosh (s ^ (1 / 2 : ℝ)) *
        (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re) (𝓝[>] 0)
        (𝓝 (∫ τ in Ioi (0 : ℝ), K₀ τ)) :=
      (tendsto_realLaplace_nhdsWithin_zero hK₀_int).congr'
        (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
          dsimp only; rw [hK₀_lap s hs, hh_min, one_mul])
    have hK₀_val : ∫ τ in Ioi (0 : ℝ), K₀ τ = -9 / 2 := by
      have hi1 : IntegrableOn (fun τ ↦ 2 * cker 1 τ) (Ioi 0) volume :=
        (hcker_int 1 (by norm_num) (by norm_num)).const_mul 2
      have hi3 : IntegrableOn (fun τ ↦ 2 * cker 3 τ) (Ioi 0) volume :=
        (hcker_int 3 (by norm_num) (by norm_num)).const_mul 2
      have hi5 : IntegrableOn (fun τ ↦ 2 * cker 5 τ) (Ioi 0) volume :=
        (hcker_int 5 (by norm_num) (by norm_num)).const_mul 2
      have hi7 : IntegrableOn (fun τ ↦ 2 * cker 7 τ) (Ioi 0) volume :=
        (hcker_int 7 (by norm_num) (by norm_num)).const_mul 2
      have hi9 := hcker_int 9 (by norm_num) (by norm_num)
      have hv : ∀ l : ℝ, 0 ≤ l → l < 10 → ∫ τ in Ioi (0 : ℝ), cker l τ = 1 :=
        fun l hl hl10 ↦ Real.integral_coshRatioKernel_Ioi (by norm_num) (by norm_num) hl hl10
      dsimp only [K₀]
      rw [setIntegral_Ioi_const_mul, setIntegral_Ioi_add5 hi1 hi3 hi5 hi7 hi9,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_const_mul, hv 1 (by norm_num) (by norm_num),
        hv 3 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
        hv 7 (by norm_num) (by norm_num), hv 9 (by norm_num) (by norm_num)]
      norm_num
    rwa [hK₀_val] at h00_lim
  have hstep_all : ∀ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume →
      (∀ s > 0, realLaplace K s =
        Real.cosh (Finset.univ.inf' Finset.univ_nonempty p.h * s ^ (1 / 2 : ℝ)) *
          (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re) →
      ∫ τ in Ioi (0 : ℝ), K τ = -9 / 2 ∧
      ∃ T > 0, p.θStar 0 * Real.sqrt (p.κ 1 / p.κ 0) < ∫ τ in Ioc 0 T, |K τ| := by
    intro K hK heq
    have hK_lim : Tendsto (fun s : ℝ ↦ Real.cosh (s ^ (1 / 2 : ℝ)) *
        (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re) (𝓝[>] 0)
        (𝓝 (∫ τ in Ioi (0 : ℝ), K τ)) :=
      (tendsto_realLaplace_nhdsWithin_zero hK).congr'
        (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
          rw [heq s hs, hh_min, one_mul])
    have hI : ∫ τ in Ioi (0 : ℝ), K τ = -9 / 2 :=
      tendsto_nhds_unique hK_lim hK₀_zero
    refine ⟨hI, ?_⟩
    have h_abs_int : 1 < |∫ τ in Ioi (0 : ℝ), K τ| := by
      rw [hI]; norm_num
    have h_tend_Ioc : Tendsto (fun T : ℝ ↦ ∫ τ in Ioc 0 T, K τ) atTop (𝓝 (-9 / 2)) :=
      hI ▸ tendsto_setIntegral_Ioc_atTop hK
    have h_ev : ∀ᶠ T : ℝ in atTop, ∫ τ in Ioc 0 T, K τ < -4 :=
      h_tend_Ioc.eventually (gt_mem_nhds (by norm_num : (-9 / 2 : ℝ) < -4))
    obtain ⟨T, hT_pos, hT_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and h_ev).exists
    have h_abs_Ioc : 4 < ∫ τ in Ioc 0 T, |K τ| := by
      have h1 : 4 < |∫ τ in Ioc 0 T, K τ| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact h1.trans_le (by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (Ioc 0 T)) K)
    refine ⟨T, hT_pos, ?_⟩
    rw [hθ0, hp_κ]
    norm_num
    linarith
  let K_diag : ℝ → ℝ := fun τ ↦ (1 / 2) * (-(cker 0 τ + 2 * cker 2 τ + 2 * cker 4 τ +
    2 * cker 6 τ + 2 * cker 8 τ))
  let K_off : ℝ → ℝ := fun τ ↦ (1 / 2) * (2 * cker 1 τ + 2 * cker 3 τ + 2 * cker 5 τ +
    2 * cker 7 τ + 2 * cker 9 τ)
  let K_row : ℝ → ℝ := fun τ ↦ -K_diag τ + K_off τ
  have hK_diag_int : IntegrableOn K_diag (Ioi 0) volume := by
    have hi0 := hcker_int 0 le_rfl (by norm_num)
    have hi2 := (hcker_int 2 (by norm_num) (by norm_num)).const_mul 2
    have hi4 := (hcker_int 4 (by norm_num) (by norm_num)).const_mul 2
    have hi6 := (hcker_int 6 (by norm_num) (by norm_num)).const_mul 2
    have hi8 := (hcker_int 8 (by norm_num) (by norm_num)).const_mul 2
    exact ((((hi0.add hi2).add hi4).add hi6).add hi8).neg.const_mul (1 / 2)
  have hK_off_int : IntegrableOn K_off (Ioi 0) volume := by
    have hi1 := (hcker_int 1 (by norm_num) (by norm_num)).const_mul 2
    have hi3 := (hcker_int 3 (by norm_num) (by norm_num)).const_mul 2
    have hi5 := (hcker_int 5 (by norm_num) (by norm_num)).const_mul 2
    have hi7 := (hcker_int 7 (by norm_num) (by norm_num)).const_mul 2
    have hi9 := (hcker_int 9 (by norm_num) (by norm_num)).const_mul 2
    exact ((((hi1.add hi3).add hi5).add hi7).add hi9).const_mul (1 / 2)
  have hK_row_int : IntegrableOn K_row (Ioi 0) volume := hK_diag_int.neg.add hK_off_int
  have hK_diag_lap : ∀ s > 0, realLaplace K_diag s =
      (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re := fun s hs ↦ by
    have hi0 := integrableOn_exp_neg_mul_of_integrableOn (hcker_int 0 le_rfl (by norm_num)) hs.le
    have hi2 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 2 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 2 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi4 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 4 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 4 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi6 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 6 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 6 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi8 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 8 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 8 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hsplit : realLaplace K_diag s = (1 / 2) * (-(realLaplace (cker 0) s +
        2 * realLaplace (cker 2) s + 2 * realLaplace (cker 4) s +
        2 * realLaplace (cker 6) s + 2 * realLaplace (cker 8) s)) := by
      have heq : (fun t ↦ Real.exp (-s * t) * K_diag t) = fun t ↦ (1 / 2) * -(
          Real.exp (-s * t) * cker 0 t + 2 * (Real.exp (-s * t) * cker 2 t) +
          2 * (Real.exp (-s * t) * cker 4 t) + 2 * (Real.exp (-s * t) * cker 6 t) +
          2 * (Real.exp (-s * t) * cker 8 t)) := by
        ext t; dsimp only [K_diag]; ring
      rw [realLaplace_def, heq, setIntegral_Ioi_const_mul, setIntegral_Ioi_neg,
        setIntegral_Ioi_add5 hi0 hi2 hi4 hi6 hi8,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_const_mul]
      simp only [realLaplace_def]
    have h00_re := (erratum2_symParams1_rhoHatOpt hp_a hp_κ hs).2.1
    rw [hsplit, hcker_lap 0 le_rfl (by norm_num) s hs, hcker_lap 2 (by norm_num) (by norm_num) s hs,
      hcker_lap 4 (by norm_num) (by norm_num) s hs, hcker_lap 6 (by norm_num) (by norm_num) s hs,
      hcker_lap 8 (by norm_num) (by norm_num) s hs, h00_re]
    exact congrArg (fun x ↦ (1 / 2 : ℝ) * x)
      (erratum2_hyperbolic_identities (Real.rpow_pos_of_pos hs (1 / 2))).1.symm
  have hK_off_lap : ∀ s > 0, realLaplace K_off s =
      (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 1).re := fun s hs ↦ by
    have hi1 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 1 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 1 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi3 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 3 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 3 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi5 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 5 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 5 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi7 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 7 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 7 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hi9 : IntegrableOn (fun t ↦ 2 * (Real.exp (-s * t) * cker 9 t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_of_integrableOn
        (hcker_int 9 (by norm_num) (by norm_num)) hs.le).const_mul 2
    have hsplit : realLaplace K_off s = (1 / 2) * (2 * realLaplace (cker 1) s +
        2 * realLaplace (cker 3) s + 2 * realLaplace (cker 5) s +
        2 * realLaplace (cker 7) s + 2 * realLaplace (cker 9) s) := by
      have heq : (fun t ↦ Real.exp (-s * t) * K_off t) = fun t ↦ (1 / 2) * (
          2 * (Real.exp (-s * t) * cker 1 t) + 2 * (Real.exp (-s * t) * cker 3 t) +
          2 * (Real.exp (-s * t) * cker 5 t) + 2 * (Real.exp (-s * t) * cker 7 t) +
          2 * (Real.exp (-s * t) * cker 9 t)) := by
        ext t; dsimp only [K_off]; ring
      rw [realLaplace_def, heq, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_add5 hi1 hi3 hi5 hi7 hi9,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul]
      simp only [realLaplace_def]
    have h01_re := (erratum2_symParams1_rhoHatOpt hp_a hp_κ hs).2.2.1
    rw [hsplit, hcker_lap 1 (by norm_num) (by norm_num) s hs,
      hcker_lap 3 (by norm_num) (by norm_num) s hs,
      hcker_lap 5 (by norm_num) (by norm_num) s hs,
      hcker_lap 7 (by norm_num) (by norm_num) s hs,
      hcker_lap 9 (by norm_num) (by norm_num) s hs, h01_re]
    exact congrArg (fun x ↦ (1 / 2 : ℝ) * x)
      (erratum2_hyperbolic_identities (Real.rpow_pos_of_pos hs (1 / 2))).2.1.symm
  have hK_row_int_val : ∫ τ in Ioi (0 : ℝ), K_row τ = 19 / 2 := by
    have hv : ∀ l : ℝ, 0 ≤ l → l < 10 → ∫ τ in Ioi (0 : ℝ), cker l τ = 1 :=
      fun l hl hl10 ↦ Real.integral_coshRatioKernel_Ioi (by norm_num) (by norm_num) hl hl10
    have hdiag_val : ∫ τ in Ioi (0 : ℝ), K_diag τ = -9 / 2 := by
      have hi0 := hcker_int 0 le_rfl (by norm_num)
      have hi2 : IntegrableOn (fun τ ↦ 2 * cker 2 τ) (Ioi 0) volume :=
        (hcker_int 2 (by norm_num) (by norm_num)).const_mul 2
      have hi4 : IntegrableOn (fun τ ↦ 2 * cker 4 τ) (Ioi 0) volume :=
        (hcker_int 4 (by norm_num) (by norm_num)).const_mul 2
      have hi6 : IntegrableOn (fun τ ↦ 2 * cker 6 τ) (Ioi 0) volume :=
        (hcker_int 6 (by norm_num) (by norm_num)).const_mul 2
      have hi8 : IntegrableOn (fun τ ↦ 2 * cker 8 τ) (Ioi 0) volume :=
        (hcker_int 8 (by norm_num) (by norm_num)).const_mul 2
      dsimp only [K_diag]
      rw [setIntegral_Ioi_const_mul, setIntegral_Ioi_neg,
        setIntegral_Ioi_add5 hi0 hi2 hi4 hi6 hi8,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_const_mul, hv 0 le_rfl (by norm_num), hv 2 (by norm_num) (by norm_num),
        hv 4 (by norm_num) (by norm_num), hv 6 (by norm_num) (by norm_num),
        hv 8 (by norm_num) (by norm_num)]
      norm_num
    have hoff_val : ∫ τ in Ioi (0 : ℝ), K_off τ = 5 := by
      have hi1 : IntegrableOn (fun τ ↦ 2 * cker 1 τ) (Ioi 0) volume :=
        (hcker_int 1 (by norm_num) (by norm_num)).const_mul 2
      have hi3 : IntegrableOn (fun τ ↦ 2 * cker 3 τ) (Ioi 0) volume :=
        (hcker_int 3 (by norm_num) (by norm_num)).const_mul 2
      have hi5 : IntegrableOn (fun τ ↦ 2 * cker 5 τ) (Ioi 0) volume :=
        (hcker_int 5 (by norm_num) (by norm_num)).const_mul 2
      have hi7 : IntegrableOn (fun τ ↦ 2 * cker 7 τ) (Ioi 0) volume :=
        (hcker_int 7 (by norm_num) (by norm_num)).const_mul 2
      have hi9 : IntegrableOn (fun τ ↦ 2 * cker 9 τ) (Ioi 0) volume :=
        (hcker_int 9 (by norm_num) (by norm_num)).const_mul 2
      dsimp only [K_off]
      rw [setIntegral_Ioi_const_mul, setIntegral_Ioi_add5 hi1 hi3 hi5 hi7 hi9,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul,
        setIntegral_Ioi_const_mul, setIntegral_Ioi_const_mul, hv 1 (by norm_num) (by norm_num),
        hv 3 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
        hv 7 (by norm_num) (by norm_num), hv 9 (by norm_num) (by norm_num)]
      norm_num
    have hsub_int : ∫ τ in Ioi (0 : ℝ), K_row τ =
        -(∫ τ in Ioi (0 : ℝ), K_diag τ) + ∫ τ in Ioi (0 : ℝ), K_off τ := by
      dsimp only [K_row]
      rw [setIntegral_Ioi_add (f := fun τ ↦ -K_diag τ) hK_diag_int.neg hK_off_int,
        setIntegral_Ioi_neg]
    rw [hsub_int, hdiag_val, hoff_val]
    norm_num
  have htend_Ioc_row : Tendsto (fun t : ℝ ↦ ∫ τ in Ioc 0 t, K_row τ) atTop (𝓝 (19 / 2)) :=
    hK_row_int_val ▸ tendsto_setIntegral_Ioc_atTop hK_row_int
  obtain ⟨T, hT_pos, hT_gt9⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (htend_Ioc_row.eventually (lt_mem_nhds (by norm_num : (9 : ℝ) < 19 / 2)))).exists
  let uStep : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  obtain ⟨hu_mem, hu_norm, hu_lap⟩ := step_one_linftyNorm hT_pos
  let w₀ : Fin 2 → ℝ → ℝ := ![-uStep, uStep]
  let w₁_fn : ℝ → ℝ := fun t ↦ ∫ τ in Ioc 0 t, K_row τ
  let w₁ : Fin 2 → ℝ → ℝ := ![w₁_fn, fun t ↦ -w₁_fn t]
  have hw₀_mem : ∀ j : Fin 2, MemLp (w₀ j) ⊤ (volume.restrict (Ioc 0 T)) := fun j ↦ by
    fin_cases j
    · simpa [w₀] using hu_mem.neg
    · exact hu_mem
  have hw₁_mem : ∀ i : Fin 2, MemLp (w₁ i) ⊤ (volume.restrict (Ioc 0 T)) := fun i ↦ by
    fin_cases i
    · exact memLp_top_setIntegral_Ioc hK_row_int T
    · exact (memLp_top_setIntegral_Ioc hK_row_int T).neg
  have hw₀_sup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ linftyNorm T (w₀ j)) = 1 := by
    have h0 : linftyNorm T (w₀ 0) = 1 := by
      have heq0 : w₀ 0 = fun t ↦ (-1 : ℝ) * uStep t := by ext t; simp [w₀]
      rw [heq0, linftyNorm_const_mul, abs_neg, abs_one, one_mul, hu_norm]
    have h1 : linftyNorm T (w₀ 1) = 1 := hu_norm
    exact fin_sup'_eq_of_forall _ 1 1
      (fun j ↦ by fin_cases j <;> simp [h0, h1]) (by simp [h1])
  have hw₁_fn_lap : ∀ s > 0, realLaplace w₁_fn s =
      (1 / s) * (-(p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re +
        (p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 1).re) := fun s hs ↦ by
    rw [realLaplace_setIntegral_Ioc hK_row_int hs]
    have hi_d := integrableOn_exp_neg_mul_of_integrableOn hK_diag_int hs.le
    have hi_o := integrableOn_exp_neg_mul_of_integrableOn hK_off_int hs.le
    have hK_row_lap : realLaplace K_row s = -realLaplace K_diag s + realLaplace K_off s := by
      simp only [realLaplace_def, K_row, mul_add, mul_neg]
      rw [setIntegral_Ioi_add (f := fun t ↦ -(Real.exp (-s * t) * K_diag t)) hi_d.neg hi_o,
        setIntegral_Ioi_neg (fun t ↦ Real.exp (-s * t) * K_diag t)]
    rw [hK_row_lap, hK_diag_lap s hs, hK_off_lap s hs]
  have hrec : ∀ s : ℝ, 0 < s → ∀ i : Fin 2,
      (realLaplace (w₁ i) s : ℂ) =
        ((p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ))).mulVec
          (fun j ↦ (realLaplace (w₀ j) s : ℂ))) i := by
    intro s hs i
    obtain ⟨_, h00_r, h01_r, h10_r, h11_r, h00_i, h01_i, h10_i, h11_i⟩ :=
      erratum2_symParams1_rhoHatOpt hp_a hp_κ hs
    have h00_c : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0 =
        ((p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 0).re : ℂ) :=
      Complex.ext rfl h00_i
    have h01_c : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 1 =
        ((p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 0 1).re : ℂ) :=
      Complex.ext rfl h01_i
    have h10_c : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 0 =
        ((p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 0).re : ℂ) :=
      Complex.ext rfl h10_i
    have h11_c : p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 1 =
        ((p.ρHatOpt ((s : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) 1 1).re : ℂ) :=
      Complex.ext rfl h11_i
    have hw00 : realLaplace (w₀ 0) s = -(1 / s) := by
      have heq0 : (fun t ↦ Real.exp (-s * t) * w₀ 0 t) =
          fun t ↦ -(Real.exp (-s * t) * uStep t) := by ext t; simp [w₀]
      rw [realLaplace_def, heq0, integral_neg, ← realLaplace_def, hu_lap s hs]
    have hw01 : realLaplace (w₀ 1) s = 1 / s := hu_lap s hs
    fin_cases i
    · have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      rw [hi0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00_c, h01_c, hw00, hw01]
      change (realLaplace w₁_fn s : ℂ) = _
      rw [hw₁_fn_lap s hs]
      push_cast
      ring
    · have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      rw [hi1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10_c, h11_c, hw00, hw01]
      have hw11_lap : realLaplace (w₁ 1) s = -realLaplace w₁_fn s := by
        change realLaplace (fun t ↦ -w₁_fn t) s = _
        have heq1 : (fun t ↦ Real.exp (-s * t) * (-w₁_fn t)) =
            fun t ↦ -(Real.exp (-s * t) * w₁_fn t) := by ext t; ring
        rw [realLaplace_def, heq1, integral_neg, ← realLaplace_def]
      rw [hw11_lap, hw₁_fn_lap s hs, h10_r, h11_r, h00_r, h01_r]
      push_cast
      ring
  have hw₁_fn_norm : 9 ≤ linftyNorm T w₁_fn := by
    have hw₁_cont : Continuous w₁_fn := continuous_setIntegral_Ioc hK_row_int
    have hmem0 := memLp_top_setIntegral_Ioc hK_row_int T
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_between (by linarith : (0 : ℝ) < T)
    have hcont_at : ContinuousWithinAt w₁_fn (Ioc 0 T) T := hw₁_cont.continuousAt.continuousWithinAt
    obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousWithinAt_iff.mp hcont_at (w₁_fn T - 9) (by linarith)
    let a₀ : ℝ := max 0 (T - ε)
    have ha₀_lt : a₀ < T := max_lt hT_pos (by linarith)
    have hsub : Ioo a₀ T ⊆ Ioc 0 T := fun t ht ↦
      ⟨(le_max_left 0 (T - ε)).trans_lt ht.1, ht.2.le⟩
    have hpos_vol : 0 < (volume.restrict (Ioc 0 T)) (Ioo a₀ T) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo,
        ENNReal.ofReal_pos]
      exact sub_pos.mpr ha₀_lt
    have hne : ∃ t ∈ Ioo a₀ T, |w₁_fn t| ≤ linftyNorm T w₁_fn := by
      by_contra hnone
      push Not at hnone
      have hnull : (volume.restrict (Ioc 0 T)) (Ioo a₀ T) = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) (ae_abs_le_linftyNorm hmem0)
        simp only [mem_compl_iff, mem_ofPred_eq, not_le]
        exact hnone t ht
      exact hpos_vol.ne' hnull
    obtain ⟨t, ht_Ioo, ht_bd⟩ := hne
    have hdist : dist t T < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_Ioo.2), neg_sub]
      linarith [(le_max_right 0 (T - ε)).trans_lt ht_Ioo.1]
    have hdiff := hε (hsub ht_Ioo) hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith [le_abs_self (w₁_fn t)]
  refine ⟨p, hp_a, hp_κ, hc_lit, ⟨K₀, hK₀_int, hK₀_lap⟩, hstep_all,
    T, w₀, w₁, hT_pos, hw₀_mem, hw₁_mem, hw₀_sup, hrec, ?_⟩
  have hexp_le1 : Real.exp (-((1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^
      ((1 / 2 : ℝ) / (1 - 1 / 2)) *
      (Finset.univ.inf' Finset.univ_nonempty p.h / T ^ (1 / 2 : ℝ)) ^
        (1 / (1 - (1 / 2 : ℝ))))) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hpos : 0 ≤ (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^
        ((1 / 2 : ℝ) / (1 - 1 / 2)) *
        (Finset.univ.inf' Finset.univ_nonempty p.h / T ^ (1 / 2 : ℝ)) ^
          (1 / (1 - (1 / 2 : ℝ))) := by positivity
    linarith
  have hw₁_sup_ge : linftyNorm T w₁_fn ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ linftyNorm T (w₁ i)) :=
    Finset.le_sup' (fun i ↦ linftyNorm T (w₁ i)) (Finset.mem_univ (0 : Fin 2))
  rw [hc_lit, hw₀_sup, mul_one]
  linarith

end Papers.arxiv_2301_12909

