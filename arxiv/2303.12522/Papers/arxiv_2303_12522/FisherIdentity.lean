module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Energy Conservation, CFHS Inequality, and Fisher Dissipation Identity (`arXiv:2303.12522`)

This module formalizes the foundational identities and inequalities for classical regular solutions
of the 1D minimal thermoelasticity system (1) from Sections 1 and 3 of Bies and Cieślak
(`arXiv:2303.12522`):

* `Papers.«arxiv-2303.12522».cfhs_ineq_1d`: Lemma 1.3 (`\label{cfhslem}`), 1D CFHS logarithmic
  Hessian inequality.
* `Papers.«arxiv-2303.12522».energy_conservation`: Proposition 1.1 (`\label{energy_cons}`),
  conservation of total mechanical and thermal energy `E(t) = E(0)`.
* `Papers.«arxiv-2303.12522».fisher_energy_identity`: Lemma 3.1 (`\label{estlem}`), exact time
  derivative identity for the Fisher-information energy functional `F(t)`.

## Source correspondence

* `main.tex`:
  * Proposition `\label{energy_cons}`: `energy_conservation`.
  * Lemma `\label{cfhslem}`: `cfhs_ineq_1d`.
  * Lemma `\label{estlem}`: `fisher_energy_identity`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Private Calculus and Parametric Integral Helpers -/

section Helpers

private lemma hasDerivAt_integral_param_loc {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {F F' : ℝ × ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b))
    (hF'_cont : ContinuousOn F' (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b))
    (hder : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc a b,
      HasDerivAt (fun r ↦ F (r, x)) (F' (s, x)) s) :
    HasDerivAt (fun t ↦ ∫ x in a..b, F (t, x)) (∫ x in a..b, F' (t₀, x)) t₀ := by
  have hconv : ∀ t, ∫ x in a..b, F (t, x) = ∫ x in Ioc a b, F (t, x) := fun t ↦
    intervalIntegral.integral_of_le hab
  have hconv' : ∫ x in a..b, F' (t₀, x) = ∫ x in Ioc a b, F' (t₀, x) :=
    intervalIntegral.integral_of_le hab
  simp_rw [hconv]
  rw [hconv']
  have hcomp : IsCompact (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hball_sub : Metric.ball t₀ δ ⊆ Ioo (t₀ - δ) (t₀ + δ) := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have hF_slice : ∀ t ∈ Metric.ball t₀ δ, ContinuousOn (fun x ↦ F (t, x)) (Icc a b) :=
    fun t ht ↦ hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨Ioo_subset_Icc_self (hball_sub ht), hx⟩)
  have hF'_slice : ContinuousOn (fun x ↦ F' (t₀, x)) (Icc a b) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨⟨by linarith, by linarith⟩, hx⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ M)
    (Metric.ball_mem_nhds t₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hδ) fun t ht ↦
      ((hF_slice t ht).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
    (((hF_slice t₀ (Metric.mem_ball_self hδ)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_slice.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t ht ↦
      hM (t, x) ⟨Ioo_subset_Icc_self (hball_sub ht), Ioc_subset_Icc_self hx⟩)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t ht ↦
      hder t (hball_sub ht) x (Ioc_subset_Icc_self hx))).2

private lemma hasDerivAt_integral_param {a b : ℝ} (hab : a ≤ b) {F F' : ℝ × ℝ → ℝ}
    (hF_cont : Continuous F) (hF'_cont : Continuous F')
    (hder : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (F' (t, x)) t) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in a..b, F (t, x)) (∫ x in a..b, F' (t₀, x)) t₀ :=
  hasDerivAt_integral_param_loc hab zero_lt_one hF_cont.continuousOn hF'_cont.continuousOn
    (fun s _ x _ ↦ hder s x)

private lemma differentiableAt_time_section {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ g (s, x)) t :=
  (hg.differentiable (by norm_num) (t, x)).comp t
    (differentiableAt_id.prodMk (differentiableAt_const x))

private lemma differentiableAt_space_section {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ g (t, y)) x :=
  (hg.differentiable (by norm_num) (t, x)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)

private lemma deriv_time_section {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t x : ℝ) :
    deriv (fun s ↦ g (s, x)) t = fderiv ℝ g (t, x) (1, 0) := by
  have h1 := ((hg.differentiable (by norm_num) (t, x)).hasFDerivAt.comp t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).hasDerivAt
  have h2 : (fderiv ℝ g (t, x) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
      (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = fderiv ℝ g (t, x) (1, 0) := by simp
  rw [← h2]
  exact h1.deriv

private lemma deriv_space_section {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t x : ℝ) :
    deriv (fun y ↦ g (t, y)) x = fderiv ℝ g (t, x) (0, 1) := by
  have h1 := ((hg.differentiable (by norm_num) (t, x)).hasFDerivAt.comp x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).hasDerivAt
  have h2 : (fderiv ℝ g (t, x) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 0).prod
      (ContinuousLinearMap.toSpanSingleton ℝ 1)) 1 = fderiv ℝ g (t, x) (0, 1) := by simp
  rw [← h2]
  exact h1.deriv

private lemma contDiff_time_deriv {g : ℝ × ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (s, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ g (s, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0) := by
    ext p
    exact deriv_time_section (hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)) p.1 p.2
  rw [heq]
  exact (hg.fderiv_right (le_refl _)).clm_apply contDiff_const

private lemma contDiff_space_deriv {g : ℝ × ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (p.1, y)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1) := by
    ext p
    exact deriv_space_section (hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)) p.1 p.2
  rw [heq]
  exact (hg.fderiv_right (le_refl _)).clm_apply contDiff_const

private lemma deriv_time_space_comm_prod {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ g (s, y)) x) t =
      deriv (fun y ↦ deriv (fun s ↦ g (s, y)) t) x := by
  have h1 : (fun s ↦ deriv (fun y ↦ g (s, y)) x) = fun s ↦ fderiv ℝ g (s, x) (0, 1) := by
    ext s; exact deriv_space_section (hg.of_le (by norm_num)) s x
  have h2 : (fun y ↦ deriv (fun s ↦ g (s, y)) t) = fun y ↦ fderiv ℝ g (t, y) (1, 0) := by
    ext y; exact deriv_time_section (hg.of_le (by norm_num)) t y
  rw [h1, h2]
  have hd1 : HasDerivAt (fun s ↦ fderiv ℝ g (s, x) (0, 1))
      (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, 1)) t := by
    have hcomp :=
      ((hg.fderiv_right (m := 1) le_rfl).differentiable (by norm_num) (t, x)).hasFDerivAt.comp t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have happ := (hcomp.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))).hasDerivAt
    exact happ.congr_deriv (by simp)
  have hd2 : HasDerivAt (fun y ↦ fderiv ℝ g (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ g) (t, x) (0, 1) (1, 0)) x := by
    have hcomp :=
      ((hg.fderiv_right (m := 1) le_rfl).differentiable (by norm_num) (t, x)).hasFDerivAt.comp x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    have happ := (hcomp.clm_apply (hasDerivAt_const x ((1, 0) : ℝ × ℝ))).hasDerivAt
    exact happ.congr_deriv (by simp)
  rw [hd1.deriv, hd2.deriv]
  exact ((hg.contDiffAt : ContDiffAt ℝ 2 g (t, x)).isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

private lemma eq_zero_on_Icc_of_eq_zero_on_Ioo {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : Continuous f) (hf_ioo : ∀ t ∈ Ioo 0 T, f t = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t = 0 := by
  have hcl : closure (Ioo 0 T) ⊆ {x | f x = 0} :=
    (isClosed_eq hf_cont continuous_const).closure_subset_iff.mpr hf_ioo
  rw [closure_Ioo hT.ne] at hcl
  exact hcl ht

private lemma is_const_Icc_of_deriv_zero_Ioo {f : ℝ → ℝ} {T : ℝ}
    (hf_cont : Continuous f) (hf_der : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t = f 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht0
      hf_cont.continuousOn (fun x hx ↦ hf_der x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
    rw [eq_comm, div_eq_iff (sub_ne_zero.mpr ht0.ne'), zero_mul, sub_eq_zero] at hslope
    exact hslope

private lemma deriv_time_zero_on_Icc_of_vanish {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g)
    {T : ℝ} (hT : 0 < T) {x₀ : ℝ} (hvanish : ∀ t ∈ Icc 0 T, g (t, x₀) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun s ↦ g (s, x₀)) t = 0 := by
  have hc : Continuous (fun s ↦ deriv (fun r ↦ g (r, x₀)) s) :=
    ((contDiff_time_deriv (n := 0) hg).continuous).comp
      (continuous_id.prodMk continuous_const)
  refine eq_zero_on_Icc_of_eq_zero_on_Ioo hT hc (fun s hs ↦ ?_) ht
  have hev : (fun r ↦ g (r, x₀)) =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hvanish r (Ioo_subset_Icc_self hr)
  rw [hev.deriv_eq]
  simp

private lemma ibp_zero_boundary_on {a b : ℝ} (hab : a ≤ b) {f g f' g' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hf'_cont : ContinuousOn f' (Icc a b)) (hg'_cont : ContinuousOn g' (Icc a b))
    (hbc : f b * g b = f a * g a) :
    (∫ x in a..b, f x * g' x) = -∫ x in a..b, f' x * g x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (uIcc_of_le hab ▸ hf_cont) (uIcc_of_le hab ▸ hg_cont)
    (fun x hx ↦ hf x (Ioo_subset_Icc_self (uIoo_of_le hab ▸ hx)))
    (fun x hx ↦ hg x (Ioo_subset_Icc_self (uIoo_of_le hab ▸ hx)))
    (hf'_cont.intervalIntegrable_of_Icc hab) (hg'_cont.intervalIntegrable_of_Icc hab)
  linarith

private lemma hasDerivAt_integral_sq_prod {a b : ℝ} (hab : a ≤ b) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ x in a..b, g (r, x) ^ 2)
      (∫ x in a..b, 2 * g (s, x) * deriv (fun τ ↦ g (τ, x)) s) s := by
  have hgt : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ g (τ, p.2)) p.1) :=
    contDiff_time_deriv (n := 0) hg
  have hf_cont : Continuous (fun p : ℝ × ℝ ↦ g p ^ 2) := hg.continuous.pow 2
  have hf'_cont : Continuous (fun p : ℝ × ℝ ↦ 2 * g p * deriv (fun τ ↦ g (τ, p.2)) p.1) :=
    (hg.continuous.const_mul 2).mul hgt.continuous
  refine hasDerivAt_integral_param hab hf_cont hf'_cont (fun r x ↦ ?_) s
  have hd : HasDerivAt (fun τ ↦ g (τ, x)) (deriv (fun τ ↦ g (τ, x)) r) r :=
    (differentiableAt_time_section hg r x).hasDerivAt
  convert hd.pow 2 using 1
  ring

end Helpers

/-! ### Section 1: CFHS Inequality (Lemma 1.3) and Energy Conservation (Proposition 1.1) -/

/-- **Lemma 1.3 (`\label{cfhslem}`):** One-dimensional Cieślak--Fuest--Hajduk--Sierżęga
logarithmic Hessian inequality for positive `C²([a, b])` functions satisfying homogeneous
Neumann boundary conditions `ψ'(a) = ψ'(b) = 0`. -/
theorem cfhs_ineq_1d {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < ψ x)
    (ha : derivWithin ψ (Icc a b) a = 0) (hb : derivWithin ψ (Icc a b) b = 0) :
    (∫ x in a..b, iteratedDeriv 2 (fun y ↦ Real.sqrt (ψ y)) x ^ 2) ≤
      (13 / 8 : ℝ) * ∫ x in a..b, ψ x * iteratedDeriv 2 (fun y ↦ Real.log (ψ y)) x ^ 2 :=
  MeasureTheory.logHessian_cfhs_ineq_Icc hab hψ hpos ha hb

/-- **Proposition 1.1 (`\label{energy_cons}`):** Conservation of total energy along regular
solutions of the 1D minimal thermoelasticity system (1). -/
theorem energy_conservation {a b T μ : ℝ} (hab : a < b) (hT : 0 < T) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) t)
        (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ θ t x) =
      totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) 0)
        (fun x ↦ deriv (fun y ↦ u 0 y) x) (fun x ↦ θ 0 x) := by
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  let Θ : ℝ × ℝ → ℝ := Function.uncurry θ
  have hu3 : ContDiff ℝ 3 U := hsol.1
  have hθ2 : ContDiff ℝ 2 Θ := hsol.2.1
  have hmom := hsol.2.2.2.1
  have hent := hsol.2.2.2.2.1
  have hbc_u := hsol.2.2.2.2.2.1
  have hbc_θ := hsol.2.2.2.2.2.2
  let ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ U (s, p.2)) p.1
  let ux : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ U (p.1, y)) p.2
  let utt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ ut (s, p.2)) p.1
  let utx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ ut (p.1, y)) p.2
  let uxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ ux (p.1, y)) p.2
  let θt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ Θ (s, p.2)) p.1
  let θx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ Θ (p.1, y)) p.2
  let θxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ θx (p.1, y)) p.2
  have hut_c2 : ContDiff ℝ 2 ut := contDiff_time_deriv (n := 2) hu3
  have hux_c2 : ContDiff ℝ 2 ux := contDiff_space_deriv (n := 2) hu3
  have hutt_c1 : ContDiff ℝ 1 utt := contDiff_time_deriv (n := 1) hut_c2
  have hutx_c1 : ContDiff ℝ 1 utx := contDiff_space_deriv (n := 1) hut_c2
  have huxx_c1 : ContDiff ℝ 1 uxx := contDiff_space_deriv (n := 1) hux_c2
  have hθt_c1 : ContDiff ℝ 1 θt := contDiff_time_deriv (n := 1) hθ2
  have hθx_c1 : ContDiff ℝ 1 θx := contDiff_space_deriv (n := 1) hθ2
  have hθxx_c0 : ContDiff ℝ 0 θxx := contDiff_space_deriv (n := 0) hθx_c1
  have hE_cont : Continuous (fun s ↦
      totalEnergy1D a b (fun x ↦ ut (s, x)) (fun x ↦ ux (s, x)) (fun x ↦ Θ (s, x))) := by
    simp_rw [totalEnergy1D_def]
    refine ((continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hut_c2.continuous.pow 2) a b)).add
      (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hux_c2.continuous.pow 2) a b))).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hθ2.continuous a b)
  refine is_const_Icc_of_deriv_zero_Ioo hE_cont (fun s hs_ioo ↦ ?_) ht
  have hs : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_ioo
  have h_ut_sq := hasDerivAt_integral_sq_prod hab.le (hut_c2.of_le (by norm_num)) s
  have h_ux_sq := hasDerivAt_integral_sq_prod hab.le (hux_c2.of_le (by norm_num)) s
  have h_θ : HasDerivAt (fun r ↦ ∫ x in a..b, Θ (r, x)) (∫ x in a..b, θt (s, x)) s :=
    hasDerivAt_integral_param hab.le hθ2.continuous hθt_c1.continuous
      (fun r x ↦ (differentiableAt_time_section (hθ2.of_le (by norm_num)) r x).hasDerivAt) s
  have hut_a : ut (s, a) = 0 :=
    deriv_time_zero_on_Icc_of_vanish (hu3.of_le (by norm_num)) hT (fun r hr ↦ (hbc_u r hr).1) hs
  have hut_b : ut (s, b) = 0 :=
    deriv_time_zero_on_Icc_of_vanish (hu3.of_le (by norm_num)) hT (fun r hr ↦ (hbc_u r hr).2) hs
  have h_ux_ibp : (∫ x in a..b, ux (s, x) * utx (s, x)) = -∫ x in a..b, uxx (s, x) * ut (s, x) :=
    ibp_zero_boundary_on hab.le
      (hux_c2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hut_c2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun x _ ↦ (differentiableAt_space_section (hux_c2.of_le (by norm_num)) s x).hasDerivAt)
      (fun x _ ↦ (differentiableAt_space_section (hut_c2.of_le (by norm_num)) s x).hasDerivAt)
      (huxx_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hutx_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (by simp [hut_a, hut_b])
  have h_θ_ibp : (∫ x in a..b, Θ (s, x) * utx (s, x)) = -∫ x in a..b, θx (s, x) * ut (s, x) :=
    ibp_zero_boundary_on hab.le
      (hθ2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hut_c2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun x _ ↦ (differentiableAt_space_section (hθ2.of_le (by norm_num)) s x).hasDerivAt)
      (fun x _ ↦ (differentiableAt_space_section (hut_c2.of_le (by norm_num)) s x).hasDerivAt)
      (hθx_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hutx_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (by simp [hut_a, hut_b])
  have h_θxx_zero : (∫ x in a..b, θxx (s, x)) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ θx (s, y)) (f' := fun y ↦ θxx (s, y))
      (fun x _ ↦ (differentiableAt_space_section hθx_c1 s x).hasDerivAt)
      ((hθxx_c0.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    rw [hftc]
    change deriv (fun y ↦ θ s y) b - deriv (fun y ↦ θ s y) a = 0
    rw [(hbc_θ s hs).1, (hbc_θ s hs).2, sub_self]
  have h_half_comb : (1 / 2 : ℝ) * (∫ x in a..b, 2 * ut (s, x) * utt (s, x)) +
      (1 / 2 : ℝ) * (∫ x in a..b, 2 * ux (s, x) * deriv (fun τ ↦ ux (τ, x)) s) =
      μ * ∫ x in a..b, θx (s, x) * ut (s, x) := by
    have h1 : (1 / 2 : ℝ) * (∫ x in a..b, 2 * ut (s, x) * utt (s, x)) =
        ∫ x in a..b, ut (s, x) * utt (s, x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have h2 : (1 / 2 : ℝ) * (∫ x in a..b, 2 * ux (s, x) * deriv (fun τ ↦ ux (τ, x)) s) =
        ∫ x in a..b, ux (s, x) * utx (s, x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [deriv_time_space_comm_prod (hu3.of_le (by norm_num)) s x]; ring
    rw [h1, h2, h_ux_ibp, ← intervalIntegral.integral_const_mul]
    have hsub : (∫ x in a..b, ut (s, x) * utt (s, x)) +
        -∫ x in a..b, uxx (s, x) * ut (s, x) =
        ∫ x in a..b, (ut (s, x) * utt (s, x) - uxx (s, x) * ut (s, x)) := by
      rw [← sub_eq_add_neg]
      exact (intervalIntegral.integral_sub
        (((hut_c2.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hutt_c1.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable a b)
        (((huxx_c1.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hut_c2.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
            (μ := volume) a b)).symm
    rw [hsub]
    refine intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ fun x hx ↦ ?_)
    have hm := hmom s hs x hx
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at hm
    change utt (s, x) - uxx (s, x) = μ * θx (s, x) at hm
    calc ut (s, x) * utt (s, x) - uxx (s, x) * ut (s, x)
        = (utt (s, x) - uxx (s, x)) * ut (s, x) := by ring
      _ = (μ * θx (s, x)) * ut (s, x) := by rw [hm]
      _ = μ * (θx (s, x) * ut (s, x)) := by ring
  have h_θ_comb : (∫ x in a..b, θt (s, x)) = -μ * ∫ x in a..b, θx (s, x) * ut (s, x) := by
    have heq : EqOn (fun x ↦ θt (s, x)) (fun x ↦ θxx (s, x) + μ * (Θ (s, x) * utx (s, x)))
        (Icc a b) := by
      intro x hx
      have he := hent s hs x hx
      rw [iteratedDeriv_succ, iteratedDeriv_one] at he
      change θt (s, x) - θxx (s, x) = μ * Θ (s, x) * utx (s, x) at he
      linarith
    have h_add := intervalIntegral.integral_add
      (f := fun x ↦ θxx (s, x)) (g := fun x ↦ μ * (Θ (s, x) * utx (s, x)))
      ((hθxx_c0.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (μ := volume) a b)
      ((continuous_const.mul ((hθ2.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hutx_c1.continuous.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable
        (μ := volume) a b)
    rw [intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ heq), h_add,
      h_θxx_zero, zero_add, intervalIntegral.integral_const_mul, h_θ_ibp]
    ring
  have htot := ((h_ut_sq.const_mul (1 / 2 : ℝ)).add (h_ux_sq.const_mul (1 / 2 : ℝ))).add h_θ
  exact htot.congr_deriv (by rw [h_half_comb, h_θ_comb]; ring)

/-! ### Section 3: Fisher-Information Dissipation Identity (Lemma 3.1) -/

/-- **Lemma 3.1 (`\label{estlem}`):** Exact time-derivative identity for the Fisher-information
energy functional `F(t) = ∫_a^b (θ_x^2 / θ + u_{tx}^2 + u_{xx}^2) dx` along regular solutions
of the 1D minimal thermoelasticity system (1). -/
theorem fisher_energy_identity {a b T μ : ℝ} (hab : a < b) (hT : 0 < T) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s ↦ fisherEnergy1D a b (fun x ↦ θ s x)
      (fun x ↦ deriv (fun y ↦ deriv (fun r ↦ u r y) s) x)
      (fun x ↦ iteratedDeriv 2 (fun y ↦ u s y) x))
      (2 * (-(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
        (μ / 2 : ℝ) * ∫ x in a..b,
          (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
            deriv (fun y ↦ deriv (fun s ↦ u s y) t) x)) t := by
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  let Θ : ℝ × ℝ → ℝ := Function.uncurry θ
  have hu3 : ContDiff ℝ 3 U := hsol.1
  have hθ2 : ContDiff ℝ 2 Θ := hsol.2.1
  have hpos := hsol.2.2.1
  have hmom := hsol.2.2.2.1
  have hent := hsol.2.2.2.2.1
  have hbc_u := hsol.2.2.2.2.2.1
  have hbc_θ := hsol.2.2.2.2.2.2
  let ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ U (s, p.2)) p.1
  let ux : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ U (p.1, y)) p.2
  let utt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ ut (s, p.2)) p.1
  let utx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ ut (p.1, y)) p.2
  let uxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ ux (p.1, y)) p.2
  let utxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ utx (p.1, y)) p.2
  let θt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ Θ (s, p.2)) p.1
  let θx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ Θ (p.1, y)) p.2
  let θxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ θx (p.1, y)) p.2
  let θxt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ θx (s, p.2)) p.1
  let θtx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ θt (p.1, y)) p.2
  have hut_c2 : ContDiff ℝ 2 ut := contDiff_time_deriv (n := 2) hu3
  have hux_c2 : ContDiff ℝ 2 ux := contDiff_space_deriv (n := 2) hu3
  have hutt_c1 : ContDiff ℝ 1 utt := contDiff_time_deriv (n := 1) hut_c2
  have hutx_c1 : ContDiff ℝ 1 utx := contDiff_space_deriv (n := 1) hut_c2
  have huxx_c1 : ContDiff ℝ 1 uxx := contDiff_space_deriv (n := 1) hux_c2
  have hutxx_c0 : ContDiff ℝ 0 utxx := contDiff_space_deriv (n := 0) hutx_c1
  have hθt_c1 : ContDiff ℝ 1 θt := contDiff_time_deriv (n := 1) hθ2
  have hθx_c1 : ContDiff ℝ 1 θx := contDiff_space_deriv (n := 1) hθ2
  have hθxx_c0 : ContDiff ℝ 0 θxx := contDiff_space_deriv (n := 0) hθx_c1
  have hθxt_c0 : ContDiff ℝ 0 θxt := contDiff_time_deriv (n := 0) hθx_c1
  have hθtx_c0 : ContDiff ℝ 0 θtx := contDiff_space_deriv (n := 0) hθt_c1
  -- Tube neighborhood around `{t} ×ˢ [a, b]` where `Θ > 0`
  obtain ⟨U_open, V_open, hU_open, _, ht_U, hab_V, hUV_pos⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := t)) isCompact_Icc
      (isOpen_lt continuous_const hθ2.continuous)
      (by
        rintro ⟨s, x⟩ ⟨hs_mem, hx_mem⟩
        rw [mem_singleton_iff] at hs_mem
        subst hs_mem
        exact hpos s ht x hx_mem)
  obtain ⟨δ₀, hδ₀, hball_U⟩ := Metric.isOpen_iff.mp hU_open t (ht_U (mem_singleton t))
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hbox_pos : ∀ p ∈ Icc (t - δ) (t + δ) ×ˢ Icc a b, 0 < Θ p := by
    intro p hp
    have h1 : p.1 ∈ Metric.ball t δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδ_le : δ ≤ δ₀ / 2 := le_rfl
      exact ⟨by linarith [hp.1.1, hδ_le], by linarith [hp.1.2, hδ_le]⟩
    exact hUV_pos ⟨hball_U h1, hab_V hp.2⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ θx p ^ 2 / Θ p
  let G' : ℝ × ℝ → ℝ := fun p ↦
    (2 * θx p * θxt p * Θ p - θx p ^ 2 * θt p) / Θ p ^ 2
  have hG_cont : ContinuousOn G (Icc (t - δ) (t + δ) ×ˢ Icc a b) :=
    (hθx_c1.continuous.pow 2).continuousOn.div hθ2.continuous.continuousOn
      (fun p hp ↦ (hbox_pos p hp).ne')
  have hG'_cont : ContinuousOn G' (Icc (t - δ) (t + δ) ×ˢ Icc a b) := by
    have hnum : Continuous (fun p : ℝ × ℝ ↦
        2 * θx p * θxt p * Θ p - θx p ^ 2 * θt p) :=
      (((hθx_c1.continuous.const_mul 2).mul hθxt_c0.continuous).mul hθ2.continuous).sub
        ((hθx_c1.continuous.pow 2).mul hθt_c1.continuous)
    exact hnum.continuousOn.div (hθ2.continuous.pow 2).continuousOn
      (fun p hp ↦ pow_ne_zero 2 (hbox_pos p hp).ne')
  have hI1 : HasDerivAt (fun s ↦ ∫ x in a..b, θx (s, x) ^ 2 / Θ (s, x))
      (∫ x in a..b, G' (t, x)) t := by
    refine hasDerivAt_integral_param_loc hab.le hδ hG_cont hG'_cont (fun s hs x hx ↦ ?_)
    have hΘ_pos : 0 < Θ (s, x) := hbox_pos (s, x) ⟨Ioo_subset_Icc_self hs, hx⟩
    have hd1 : HasDerivAt (fun r ↦ θx (r, x) ^ 2) (2 * θx (s, x) * θxt (s, x)) s := by
      have h0 := (differentiableAt_time_section hθx_c1 s x).hasDerivAt.pow 2
      convert h0 using 1; ring
    have hd2 : HasDerivAt (fun r ↦ Θ (r, x)) (θt (s, x)) s :=
      (differentiableAt_time_section (hθ2.of_le (by norm_num)) s x).hasDerivAt
    convert hd1.div hd2 hΘ_pos.ne' using 1
  have hI2 := hasDerivAt_integral_sq_prod hab.le hutx_c1 t
  have hI3 := hasDerivAt_integral_sq_prod hab.le huxx_c1 t
  have hθ_pos_t : ∀ x ∈ Icc a b, 0 < Θ (t, x) := fun x hx ↦ hpos t ht x hx
  have hΘ_t_cont : Continuous (fun y ↦ Θ (t, y)) :=
    hθ2.continuous.comp (continuous_const.prodMk continuous_id)
  have hθx_t_cont : Continuous (fun y ↦ θx (t, y)) :=
    hθx_c1.continuous.comp (continuous_const.prodMk continuous_id)
  have hθxx_t_cont : Continuous (fun y ↦ θxx (t, y)) :=
    hθxx_c0.continuous.comp (continuous_const.prodMk continuous_id)
  have hθt_t_cont : Continuous (fun y ↦ θt (t, y)) :=
    hθt_c1.continuous.comp (continuous_const.prodMk continuous_id)
  have hθtx_t_cont : Continuous (fun y ↦ θtx (t, y)) :=
    hθtx_c0.continuous.comp (continuous_const.prodMk continuous_id)
  have hI1_ibp : (∫ x in a..b, (2 * θx (t, x) / Θ (t, x)) * θtx (t, x)) =
      -∫ x in a..b,
        ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x) := by
    refine ibp_zero_boundary_on hab.le
      ((continuous_const.mul hθx_t_cont).continuousOn.div hΘ_t_cont.continuousOn
        (fun x hx ↦ (hθ_pos_t x hx).ne'))
      hθt_t_cont.continuousOn
      (fun x hx ↦ ?_)
      (fun x _ ↦ (differentiableAt_space_section hθt_c1 t x).hasDerivAt)
      ((((hθxx_t_cont.const_mul 2).mul hΘ_t_cont).sub
        ((hθx_t_cont.pow 2).const_mul 2)).continuousOn.div
        (hΘ_t_cont.pow 2).continuousOn (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne'))
      hθtx_t_cont.continuousOn
      (by
        change 2 * deriv (fun y ↦ θ t y) b / Θ (t, b) * θt (t, b) =
          2 * deriv (fun y ↦ θ t y) a / Θ (t, a) * θt (t, a)
        simp [(hbc_θ t ht).1, (hbc_θ t ht).2])
    have hd1 : HasDerivAt (fun y ↦ 2 * θx (t, y)) (2 * θxx (t, x)) x :=
      ((differentiableAt_space_section hθx_c1 t x).hasDerivAt).const_mul 2
    have hd2 : HasDerivAt (fun y ↦ Θ (t, y)) (θx (t, x)) x :=
      (differentiableAt_space_section (hθ2.of_le (by norm_num)) t x).hasDerivAt
    convert hd1.div hd2 (hθ_pos_t x hx).ne' using 1
    ring
  have hflux_zero : (∫ x in a..b,
      (3 * θxx (t, x) * θx (t, x) ^ 2 / Θ (t, x) ^ 2 -
        2 * θx (t, x) ^ 4 / Θ (t, x) ^ 3)) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (f := fun y ↦ Θ (t, y) * (θx (t, y) / Θ (t, y)) ^ 3)
      (f' := fun y ↦ 3 * θxx (t, y) * θx (t, y) ^ 2 / Θ (t, y) ^ 2 -
        2 * θx (t, y) ^ 4 / Θ (t, y) ^ 3)
      (hΘ_t_cont.continuousOn.mul ((hθx_t_cont.continuousOn.div hΘ_t_cont.continuousOn
        (fun x hx ↦ (hθ_pos_t x hx).ne')).pow 3))
      (fun x hx ↦ ?_)
      ((((((hθxx_t_cont.const_mul 3).mul (hθx_t_cont.pow 2)).continuousOn.div
        (hΘ_t_cont.pow 2).continuousOn (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).sub
        (((hθx_t_cont.pow 4).const_mul 2).continuousOn.div
          (hΘ_t_cont.pow 3).continuousOn
          (fun x hx ↦ pow_ne_zero 3 (hθ_pos_t x hx).ne')))).intervalIntegrable_of_Icc hab.le)
    · rw [hftc]
      change Θ (t, b) * (deriv (fun y ↦ θ t y) b / Θ (t, b)) ^ 3 -
        Θ (t, a) * (deriv (fun y ↦ θ t y) a / Θ (t, a)) ^ 3 = 0
      simp [(hbc_θ t ht).1, (hbc_θ t ht).2]
    · have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x (Ioo_subset_Icc_self hx)).ne'
      have hd_Θ : HasDerivAt (fun y ↦ Θ (t, y)) (θx (t, x)) x :=
        (differentiableAt_space_section (hθ2.of_le (by norm_num)) t x).hasDerivAt
      have hd_θx : HasDerivAt (fun y ↦ θx (t, y)) (θxx (t, x)) x :=
        (differentiableAt_space_section hθx_c1 t x).hasDerivAt
      have hd_q : HasDerivAt (fun y ↦ θx (t, y) / Θ (t, y))
          ((θxx (t, x) * Θ (t, x) - θx (t, x) * θx (t, x)) / Θ (t, x) ^ 2) x :=
        hd_θx.div hd_Θ hne
      convert hd_Θ.mul (hd_q.pow 3) using 1
      simp only [Pi.pow_apply]
      norm_num
      field_simp
      ring
  have hI1_val : (∫ x in a..b, G' (t, x)) =
      -(2 * ∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) -
        2 * μ * (∫ x in a..b, θxx (t, x) * utx (t, x)) +
        μ * (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)) := by
    have hsplit1 : (∫ x in a..b, G' (t, x)) =
        (∫ x in a..b, (2 * θx (t, x) / Θ (t, x)) * θtx (t, x)) -
          ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x) := by
      have hcongr : EqOn (fun x ↦ G' (t, x))
          (fun x ↦ (2 * θx (t, x) / Θ (t, x)) * θtx (t, x) -
            (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) (Icc a b) := by
        intro x hx
        have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x hx).ne'
        dsimp only [G', θxt, θtx, θt, θx]
        rw [deriv_time_space_comm_prod (hθ2.of_le (by norm_num)) t x]
        field_simp
      rw [intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr)]
      exact intervalIntegral.integral_sub
        ((((continuous_const.mul hθx_t_cont).continuousOn.div hΘ_t_cont.continuousOn
          (fun x hx ↦ (hθ_pos_t x hx).ne')).mul
          hθtx_t_cont.continuousOn).intervalIntegrable_of_Icc hab.le)
        ((((hθx_t_cont.pow 2).continuousOn.div (hΘ_t_cont.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθt_t_cont.continuousOn).intervalIntegrable_of_Icc hab.le)
    have hutx_t_cont : Continuous (fun y ↦ utx (t, y)) :=
      hutx_c1.continuous.comp (continuous_const.prodMk continuous_id)
    have hcomb_θt : -(∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x)) -
        (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) =
        -(∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x)) -
        2 * μ * (∫ x in a..b, θxx (t, x) * utx (t, x)) +
        μ * (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)) := by
      have hi_a : IntervalIntegrable (fun x ↦
          ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x))
          volume a b :=
        ((((((hθxx_t_cont.const_mul 2).mul hΘ_t_cont).sub
          ((hθx_t_cont.pow 2).const_mul 2)).continuousOn.div
          (hΘ_t_cont.pow 2).continuousOn (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθt_t_cont.continuousOn).intervalIntegrable_of_Icc hab.le)
      have hi_b : IntervalIntegrable (fun x ↦
          (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) volume a b :=
        ((((hθx_t_cont.pow 2).continuousOn.div (hΘ_t_cont.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθt_t_cont.continuousOn).intervalIntegrable_of_Icc hab.le)
      have hjoin : -(∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x)) -
          (∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x)) =
          -∫ x in a..b,
            (((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x) +
              (2 * μ * (θxx (t, x) * utx (t, x)) -
                μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)))) := by
        have hadd1 := intervalIntegral.integral_add hi_a hi_b
        have hcongr2 : EqOn (fun x ↦
            ((2 * θxx (t, x) * Θ (t, x) - 2 * θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θt (t, x) +
              (θx (t, x) ^ 2 / Θ (t, x) ^ 2) * θt (t, x))
            (fun x ↦
              ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x) +
                (2 * μ * (θxx (t, x) * utx (t, x)) -
                  μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)))) (Icc a b) := by
          intro x hx
          have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x hx).ne'
          have he := hent t ht x hx
          rw [iteratedDeriv_succ, iteratedDeriv_one] at he
          change θt (t, x) - θxx (t, x) = μ * Θ (t, x) * utx (t, x) at he
          have hθt_eq : θt (t, x) = θxx (t, x) + μ * Θ (t, x) * utx (t, x) := by linarith
          dsimp only
          rw [hθt_eq]
          field_simp
          ring
        rw [sub_eq_add_neg, ← neg_add, ← hadd1,
          intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr2)]
      have hi1 : IntervalIntegrable (fun x ↦
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x)) volume a b :=
        ((((((hθxx_t_cont.const_mul 2).mul hΘ_t_cont).sub
          (hθx_t_cont.pow 2)).continuousOn.div
          (hΘ_t_cont.pow 2).continuousOn (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).mul
          hθxx_t_cont.continuousOn).intervalIntegrable_of_Icc hab.le)
      have hi2 : IntervalIntegrable (fun x ↦ 2 * μ * (θxx (t, x) * utx (t, x))) volume a b :=
        ((continuous_const.mul (hθxx_t_cont.mul hutx_t_cont)).intervalIntegrable a b)
      have hi3 : IntervalIntegrable (fun x ↦
          μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x))) volume a b :=
        ((continuousOn_const.mul (((hθx_t_cont.pow 2).continuousOn.div hΘ_t_cont.continuousOn
          (fun x hx ↦ (hθ_pos_t x hx).ne')).mul
          hutx_t_cont.continuousOn)).intervalIntegrable_of_Icc hab.le)
      have hconst2 : (∫ x in a..b, 2 * μ * (θxx (t, x) * utx (t, x))) =
          2 * μ * ∫ x in a..b, θxx (t, x) * utx (t, x) :=
        intervalIntegral.integral_const_mul _ _
      have hconst3 : (∫ x in a..b, μ * ((θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x))) =
          μ * ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x) :=
        intervalIntegral.integral_const_mul _ _
      rw [hjoin, intervalIntegral.integral_add hi1 (hi2.sub hi3),
        intervalIntegral.integral_sub hi2 hi3, hconst2, hconst3]
      abel
    have hlog_eq : (∫ x in a..b,
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x)) =
        2 * ∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2 := by
      have hΘ_slice_c2 : ContDiff ℝ 2 (fun y ↦ Θ (t, y)) :=
        hθ2.comp (contDiff_const.prodMk contDiff_id)
      have hcongr3 : EqOn (fun x ↦
          ((2 * θxx (t, x) * Θ (t, x) - θx (t, x) ^ 2) / Θ (t, x) ^ 2) * θxx (t, x))
          (fun x ↦
            2 * (Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) +
              (3 * θxx (t, x) * θx (t, x) ^ 2 / Θ (t, x) ^ 2 -
                2 * θx (t, x) ^ 4 / Θ (t, x) ^ 3)) (Icc a b) := by
        intro x hx
        have hne : Θ (t, x) ≠ 0 := (hθ_pos_t x hx).ne'
        have hlog2 := MeasureTheory.iteratedDeriv_two_log_of_contDiffAt
          (hΘ_slice_c2.contDiffAt : ContDiffAt ℝ 2 (fun y ↦ Θ (t, y)) x) (hθ_pos_t x hx)
        have hθ2_eq : iteratedDeriv 2 (fun y ↦ Θ (t, y)) x = θxx (t, x) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        dsimp only at hlog2 ⊢
        rw [hlog2, hθ2_eq]
        field_simp
        ring
      have hlog_contOn : ContinuousOn
          (fun x ↦ 2 * (Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2))
          (Icc a b) := by
        have hsq_cont : ContinuousOn
            (fun x ↦ (θxx (t, x) / Θ (t, x) - θx (t, x) ^ 2 / Θ (t, x) ^ 2) ^ 2) (Icc a b) :=
          (((hθxx_t_cont.continuousOn.div hΘ_t_cont.continuousOn
            (fun x hx ↦ (hθ_pos_t x hx).ne')).sub
            ((hθx_t_cont.pow 2).continuousOn.div (hΘ_t_cont.pow 2).continuousOn
              (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne'))).pow 2)
        refine ((continuousOn_const (c := (2 : ℝ))).mul (hΘ_t_cont.continuousOn.mul hsq_cont)).congr
          (fun x hx ↦ ?_)
        · have hlog2 := MeasureTheory.iteratedDeriv_two_log_of_contDiffAt
            (hΘ_slice_c2.contDiffAt : ContDiffAt ℝ 2 (fun y ↦ Θ (t, y)) x) (hθ_pos_t x hx)
          have hθ2_eq : iteratedDeriv 2 (fun y ↦ Θ (t, y)) x = θxx (t, x) := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          simp only [hlog2, hθ2_eq, div_pow]
          rfl
      have hflux_contOn : ContinuousOn
          (fun x ↦ 3 * θxx (t, x) * θx (t, x) ^ 2 / Θ (t, x) ^ 2 -
            2 * θx (t, x) ^ 4 / Θ (t, x) ^ 3) (Icc a b) :=
        ((((hθxx_t_cont.const_mul 3).mul (hθx_t_cont.pow 2)).continuousOn.div
          (hΘ_t_cont.pow 2).continuousOn (fun x hx ↦ pow_ne_zero 2 (hθ_pos_t x hx).ne')).sub
          (((hθx_t_cont.pow 4).const_mul 2).continuousOn.div
            (hΘ_t_cont.pow 3).continuousOn (fun x hx ↦ pow_ne_zero 3 (hθ_pos_t x hx).ne')))
      rw [intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr3),
        intervalIntegral.integral_add
          (hlog_contOn.intervalIntegrable_of_Icc hab.le)
          (hflux_contOn.intervalIntegrable_of_Icc hab.le),
        hflux_zero, add_zero, intervalIntegral.integral_const_mul]
    rw [hsplit1, hI1_ibp, hcomb_θt, hlog_eq]
  -- Simplify `hI2.deriv + hI3.deriv` via spatial integration by parts and the wave PDE
  have hutt_a : utt (t, a) = 0 := by
    refine deriv_time_zero_on_Icc_of_vanish (hut_c2.of_le (by norm_num)) hT (fun r hr ↦ ?_) ht
    exact deriv_time_zero_on_Icc_of_vanish (hu3.of_le (by norm_num)) hT
      (fun s hs ↦ (hbc_u s hs).1) hr
  have hutt_b : utt (t, b) = 0 := by
    refine deriv_time_zero_on_Icc_of_vanish (hut_c2.of_le (by norm_num)) hT (fun r hr ↦ ?_) ht
    exact deriv_time_zero_on_Icc_of_vanish (hu3.of_le (by norm_num)) hT
      (fun s hs ↦ (hbc_u s hs).2) hr
  have hI23_val : (∫ x in a..b, 2 * utx (t, x) * deriv (fun τ ↦ utx (τ, x)) t) +
      (∫ x in a..b, 2 * uxx (t, x) * deriv (fun τ ↦ uxx (τ, x)) t) =
      2 * μ * ∫ x in a..b, θxx (t, x) * utx (t, x) := by
    have h1 : (∫ x in a..b, 2 * utx (t, x) * deriv (fun τ ↦ utx (τ, x)) t) =
        2 * ∫ x in a..b, utx (t, x) * deriv (fun y ↦ utt (t, y)) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [deriv_time_space_comm_prod (hut_c2.of_le (by norm_num)) t x]; ring
    have h2 : (∫ x in a..b, 2 * uxx (t, x) * deriv (fun τ ↦ uxx (τ, x)) t) =
        2 * ∫ x in a..b, uxx (t, x) * utxx (t, x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hcomm : deriv (fun τ ↦ uxx (τ, x)) t = utxx (t, x) := by
        calc deriv (fun τ ↦ deriv (fun y ↦ ux (τ, y)) x) t
            = deriv (fun y ↦ deriv (fun τ ↦ ux (τ, y)) t) x :=
              deriv_time_space_comm_prod (hux_c2.of_le (by norm_num)) t x
          _ = deriv (fun y ↦ utx (t, y)) x := by
              congr 1; ext y; exact deriv_time_space_comm_prod (hu3.of_le (by norm_num)) t y
      rw [hcomm]; ring
    have hibp_utt : (∫ x in a..b, utx (t, x) * deriv (fun y ↦ utt (t, y)) x) =
        -∫ x in a..b, utxx (t, x) * utt (t, x) :=
      ibp_zero_boundary_on hab.le
        (hutx_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (hutt_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun x _ ↦ (differentiableAt_space_section hutx_c1 t x).hasDerivAt)
        (fun x _ ↦ (differentiableAt_space_section hutt_c1 t x).hasDerivAt)
        (hutxx_c0.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        ((contDiff_space_deriv (n := 0) hutt_c1).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn
        (by simp [hutt_a, hutt_b])
    have hibp_θx : (∫ x in a..b, θx (t, x) * utxx (t, x)) =
        -∫ x in a..b, θxx (t, x) * utx (t, x) :=
      ibp_zero_boundary_on hab.le
        hθx_t_cont.continuousOn
        (hutx_c1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun x _ ↦ (differentiableAt_space_section hθx_c1 t x).hasDerivAt)
        (fun x _ ↦ (differentiableAt_space_section hutx_c1 t x).hasDerivAt)
        hθxx_t_cont.continuousOn
        (hutxx_c0.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (by
          change deriv (fun y ↦ θ t y) b * utx (t, b) = deriv (fun y ↦ θ t y) a * utx (t, a)
          simp [(hbc_θ t ht).1, (hbc_θ t ht).2])
    have hwave_comb : -(∫ x in a..b, utxx (t, x) * utt (t, x)) +
        (∫ x in a..b, uxx (t, x) * utxx (t, x)) =
        -μ * ∫ x in a..b, θx (t, x) * utxx (t, x) := by
      have hi_a : IntervalIntegrable (fun x ↦ utxx (t, x) * utt (t, x)) volume a b :=
        ((hutxx_c0.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hutt_c1.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable a b
      have hi_b : IntervalIntegrable (fun x ↦ uxx (t, x) * utxx (t, x)) volume a b :=
        ((huxx_c1.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hutxx_c0.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable a b
      have hsub : -(∫ x in a..b, utxx (t, x) * utt (t, x)) +
          (∫ x in a..b, uxx (t, x) * utxx (t, x)) =
          -∫ x in a..b, (utt (t, x) - uxx (t, x)) * utxx (t, x) := by
        have hs := intervalIntegral.integral_sub hi_a hi_b
        have hcongr : EqOn (fun x ↦ utxx (t, x) * utt (t, x) - uxx (t, x) * utxx (t, x))
            (fun x ↦ (utt (t, x) - uxx (t, x)) * utxx (t, x)) (Icc a b) := fun _ _ ↦ by ring
        rw [neg_add_eq_sub, ← neg_sub, ← hs,
          intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr)]
      have hcongr_w : EqOn (fun x ↦ (utt (t, x) - uxx (t, x)) * utxx (t, x))
          (fun x ↦ μ * (θx (t, x) * utxx (t, x))) (Icc a b) := by
        intro x hx
        have hm := hmom t ht x hx
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at hm
        change utt (t, x) - uxx (t, x) = μ * θx (t, x) at hm
        dsimp only
        rw [hm]; ring
      rw [hsub, intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr_w),
        intervalIntegral.integral_const_mul]
      ring
    rw [h1, h2, hibp_utt, ← mul_add, hwave_comb, hibp_θx]
    ring
  have hI3_congr : (fun s ↦ ∫ x in a..b, uxx (s, x) ^ 2) =
      fun s ↦ ∫ x in a..b, iteratedDeriv 2 (fun y ↦ u s y) x ^ 2 := by
    ext s; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
  rw [hI3_congr] at hI3
  have htot := (hI1.add hI2).add hI3
  refine htot.congr_deriv ?_
  change ((∫ x in a..b, G' (t, x)) +
      (∫ x in a..b, 2 * utx (t, x) * deriv (fun τ ↦ utx (τ, x)) t)) +
      (∫ x in a..b, 2 * uxx (t, x) * deriv (fun τ ↦ uxx (τ, x)) t) =
    2 * (-(∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) +
      (μ / 2 : ℝ) * ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x))
  have hsc1 : -(2 * ∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) =
      2 * -(∫ x in a..b, Θ (t, x) * iteratedDeriv 2 (fun y ↦ Real.log (Θ (t, y))) x ^ 2) := by ring
  have hsc2 : μ * ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x) =
      2 * ((μ / 2 : ℝ) * ∫ x in a..b, (θx (t, x) ^ 2 / Θ (t, x)) * utx (t, x)) := by ring
  rw [hI1_val, add_assoc, hI23_val, mul_add, hsc1, hsc2]
  abel

end Papers.arxiv_2303_12522
