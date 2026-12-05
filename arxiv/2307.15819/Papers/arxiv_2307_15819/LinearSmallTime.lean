module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.ControlPropagator

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.ODE.Gronwall

/-!
# Small-Time Limits of Conjugated Propagators in the Linear Case

This module formalizes Section 3 (`sec:small-time`, lines 316–440) of `arXiv:2307.15819`:
small-time asymptotic limits for conjugated unitary propagators and high-amplitude short-time
evolutions of the linear Schrödinger equation on `H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`).

## Main declarations

* `Papers.«arxiv-2307.15819».linearPotentialPropagator`: global-in-time linear propagator
  `\exp(-i t (-\Delta + u_0 h_{\vec{0}}))` on `H^s(\mathbb{R}^N, \mathbb{C})` (`t \ge 0`), solving
  `\psi(t) = e^{it\Delta}\psi_0 - i u_0 \int_0^t e^{i(t-\tau)\Delta} h_{\vec{0}} \psi(\tau)\,d\tau`.
* `Papers.«arxiv-2307.15819».tendsto_conj_momentumPropagator`: Proposition 3.1 (`lemma:main-tool`),
  proving `\lim_{\tau \to 0^+} e^{i \varphi / \tau} e^{-i \tau P_j} e^{-i \varphi / \tau} \psi_0
  = e^{-P_j \varphi} \psi_0` in `H^s(\mathbb{R}^N, \mathbb{C})`.
* `Papers.«arxiv-2307.15819».tendsto_linearSmallTimeLimit_momentum`,
  `Papers.«arxiv-2307.15819».tendsto_linearSmallTimeLimit_potential`: Lemma 3.2
  (`coro:main-tool-bis`), proving small-time convergence of
  `\exp(-i \delta_n (-\Delta + (u_n / \delta_n) Q_j)) \psi_0` to `\exp(-i u_n Q_j) \psi_0` for
  both `Q_j = P_j` (`j \ge 1`) and `Q_0 = h_{\vec{0}}`.
* `Papers.«arxiv-2307.15819».tendsto_sup_linearPotentialSmallTimeLimit`: Corollary 3.3 (`nuovo1`),
  uniform-in-`t \in (0, 1)` small-time convergence of
  `\exp(-i \tau t (-\Delta + (u / \tau) h_{\vec{0}})) \psi_0` to `\exp(-i t u h_{\vec{0}}) \psi_0`.

## Source correspondence

* Section 3 (`sec:small-time`, lines 316–440): Proposition 3.1 (`\label{lemma:main-tool}`, eq.
  (3.1)): `tendsto_conj_momentumPropagator`; Lemma 3.2 (`\label{coro:main-tool-bis}`):
  `tendsto_linearSmallTimeLimit_momentum`, `tendsto_linearSmallTimeLimit_potential`; Corollary 3.3
  (`\label{nuovo1}`, eq. (3.11)): `tendsto_sup_linearPotentialSmallTimeLimit`.

## Formalization notes

* In the proof of Proposition 3.1 (eq. (3.10), line 366 of `revised_ale_2.tex`), the initial-error
  term inside the Grönwall bound is written `\|\psi_0 - \psi_0^\tau\|_{H^s}` rather than
  `\|\psi_0 - \psi_0^\tau\|_{H^s}^2` (since the LHS is `\|v(t)\|_{H^s}^2`), and line 358 omits
  an `(N, s)`-dependent algebra constant in front of `\|\varphi\|_{H^{s+1}} \|v\|_{H^s}^2`.
* In the proof of Lemma 3.2 (line 397 of `revised_ale_2.tex`), the Plancherel integrand for
  `\| \cdot \|_{H^s}^2` omits the exponent `2` on the modulus
  `|(e^{-i \delta_n |\xi|^2} - 1) e^{-i u_n \xi_j} \widehat{\psi_0}(\xi)|`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal NNReal Topology

namespace Papers.arxiv_2307_15819

/-! ### 1. Global Linear Potential Propagator `\exp(-i t (-\Delta + u_0 h_{\vec{0}}))` -/

private theorem continuous_freePropagator_drift (N : ℕ) (s : ℝ) :
    Continuous (fun p : ℝ × StateSpace N s ↦ freePropagator N s p.1 0 p.2) := by
  rw [continuous_iff_continuousAt]; intro p₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hU : Tendsto (fun p : ℝ × StateSpace N s ↦ freePropagator N s p.1 0 p₀.2)
      (𝓝 p₀) (𝓝 (freePropagator N s p₀.1 0 p₀.2)) :=
    tendsto_freePropagator_apply N s continuous_fst.continuousAt.tendsto
      (tendsto_const_nhds (x := (0 : Fin N → ℝ))) p₀.2
  have hlim : Tendsto (fun p : ℝ × StateSpace N s ↦
      ‖p.2 - p₀.2‖ + ‖freePropagator N s p.1 0 p₀.2 - freePropagator N s p₀.1 0 p₀.2‖)
      (𝓝 p₀) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp continuous_snd.continuousAt.tendsto).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hU)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hlim
  rw [show freePropagator N s p.1 0 p.2 - freePropagator N s p₀.1 0 p₀.2 =
    freePropagator N s p.1 0 (p.2 - p₀.2) +
      (freePropagator N s p.1 0 p₀.2 - freePropagator N s p₀.1 0 p₀.2) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_eq (by rw [norm_freePropagator_apply])

private def linStepTime (N : ℕ) (s u₀ : ℝ) : ℝ := 1 / (2 * (|u₀| * ‖potentialMulOp N s‖ + 1))

private theorem linStepTime_pos (N : ℕ) (s u₀ : ℝ) : 0 < linStepTime N s u₀ := by
  dsimp only [linStepTime]; positivity

private theorem linStepTime_mul_le_half (N : ℕ) (s u₀ : ℝ) :
    |u₀| * ‖potentialMulOp N s‖ * linStepTime N s u₀ ≤ 1 / 2 := by
  have ha : 0 ≤ |u₀| * ‖potentialMulOp N s‖ := by positivity
  dsimp only [linStepTime]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith

private def linClamp {T : ℝ} (hT : 0 < T) (r : ℝ) : Icc 0 T :=
  ⟨max 0 (min T r), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩

private theorem continuous_linClamp {T : ℝ} (hT : 0 < T) : Continuous (linClamp hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem linClamp_of_mem {T r : ℝ} (hT : 0 < T) (hr : r ∈ Icc 0 T) :
    linClamp hT r = ⟨r, hr⟩ := by ext; simp [linClamp, min_eq_right hr.2, max_eq_right hr.1]

private def linDuhamelIntegrand (N : ℕ) (s : ℝ) (u₀ t τ : ℝ) (ψ : StateSpace N s) :
    StateSpace N s := (-Complex.I) • freePropagator N s (t - τ) 0 ((u₀ : ℂ) • potentialMulOp N s ψ)

private theorem norm_linDuhamelIntegrand_le (N : ℕ) (s : ℝ) (u₀ t τ : ℝ) (ψ : StateSpace N s) :
    ‖linDuhamelIntegrand N s u₀ t τ ψ‖ ≤ |u₀| * ‖potentialMulOp N s‖ * ‖ψ‖ := by
  rw [linDuhamelIntegrand, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_freePropagator_apply,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  gcongr; exact (potentialMulOp N s).le_opNorm ψ

private theorem intervalIntegrable_linDuhamelIntegrand_on (N : ℕ) (s u₀ : ℝ) {T : ℝ}
    {ψ : ℝ → StateSpace N s} (hψ : ContinuousOn ψ (Icc 0 T)) (t b : ℝ) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ linDuhamelIntegrand N s u₀ t τ (ψ τ)) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1]
  have hcomp_cont : ContinuousOn (fun τ ↦
      freePropagator N s (t - τ) 0 (potentialMulOp N s (ψ τ))) (Icc 0 T) :=
    (continuous_freePropagator_drift N s).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((potentialMulOp N s).continuous.comp_continuousOn hψ))
  have hint_comp := ((hcomp_cont.mono (Icc_subset_Icc_right hb.2)).integrableOn_Icc
    (μ := volume)).mono_set Ioc_subset_Icc_self
  rw [show (fun τ ↦ linDuhamelIntegrand N s u₀ t τ (ψ τ)) = fun τ ↦ ((-Complex.I) * (u₀ : ℂ)) •
      freePropagator N s (t - τ) 0 (potentialMulOp N s (ψ τ)) by
    funext τ; simp only [linDuhamelIntegrand, map_smul, smul_smul]]
  exact hint_comp.smul ((-Complex.I) * (u₀ : ℂ))

private theorem intervalIntegrable_linDuhamelIntegrand (N : ℕ) (s u₀ : ℝ) {T : ℝ}
    {ψ : ℝ → StateSpace N s} (hψ : ContinuousOn ψ (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ linDuhamelIntegrand N s u₀ t τ (ψ τ)) volume 0 t :=
  intervalIntegrable_linDuhamelIntegrand_on N s u₀ hψ t t ht

private def linPicardRaw (N : ℕ) (s u₀ : ℝ) {T : ℝ} (hT : 0 < T) (ψ₀ : StateSpace N s)
    (f : C(Icc 0 T, StateSpace N s)) (t : ℝ) : StateSpace N s :=
  freePropagator N s t 0 ψ₀ + ∫ τ in (0 : ℝ)..t, linDuhamelIntegrand N s u₀ t τ (f (linClamp hT τ))

private theorem continuousOn_linPicardRaw (N : ℕ) (s u₀ : ℝ) {T : ℝ} (hT : 0 < T)
    (ψ₀ : StateSpace N s) (f : C(Icc 0 T, StateSpace N s)) :
    ContinuousOn (linPicardRaw N s u₀ hT ψ₀ f) (Icc 0 T) := by
  have hext_cont : ContinuousOn (fun r ↦ f (linClamp hT r)) (Icc 0 T) :=
    (f.continuous.comp (continuous_linClamp hT)).continuousOn
  have hU0 : ContinuousOn (fun t ↦ freePropagator N s t 0 ψ₀) (Icc 0 T) :=
    ((continuous_freePropagator_drift N s).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  refine hU0.add fun t₀ ht₀ ↦ ?_
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let K : ℝ := |u₀| * ‖potentialMulOp N s‖ * ‖f‖ + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let I₀ := ∫ τ in (0 : ℝ)..t₀, linDuhamelIntegrand N s u₀ t₀ τ (f (linClamp hT τ))
  have hsub : Continuous (fun t : ℝ ↦ t - t₀) := by fun_prop
  have hU_lim : Tendsto (fun t ↦ freePropagator N s (t - t₀) 0 I₀) (𝓝[Icc 0 T] t₀) (𝓝 I₀) := by
    have h1 := ((continuous_freePropagator_drift N s).comp
      (hsub.prodMk (continuous_const (y := I₀)))).tendsto t₀
    dsimp only [Function.comp_apply] at h1
    rw [sub_self, freePropagator_zero, ContinuousLinearMap.id_apply] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hnh2 : ∀ᶠ t in 𝓝[Icc 0 T] t₀, |t - t₀| < ε / (2 * K) := by
    have hc : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝 t₀) (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero] using (continuous_abs.comp hsub).tendsto t₀
    exact (tendsto_order.mp (hc.mono_left nhdsWithin_le_nhds)).2 (ε / (2 * K)) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hU_lim (ε / 2) (half_pos hε), hnh2, self_mem_nhdsWithin]
    with t h1 h2 ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hint_T := intervalIntegrable_linDuhamelIntegrand_on N s u₀ hext_cont t T ⟨hT.le, le_rfl⟩
  have hint_t0 := intervalIntegrable_linDuhamelIntegrand N s u₀ hext_cont ht₀
  have hcomm : freePropagator N s (t - t₀) 0 I₀ =
      ∫ τ in (0 : ℝ)..t₀, linDuhamelIntegrand N s u₀ t τ (f (linClamp hT τ)) := by
    dsimp only [I₀]; rw [← (freePropagator N s (t - t₀) 0).intervalIntegral_comp_comm hint_t0]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [linDuhamelIntegrand, linDuhamelIntegrand, map_smul, ← ContinuousLinearMap.comp_apply,
      freePropagator_comp, add_zero]; congr 3; ring
  have h0T : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩
  have ht0_u : t₀ ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ht₀
  have hint_t_t0 := hint_T.mono_set (uIcc_subset_uIcc ht0_u (by rw [uIcc_of_le hT.le]; exact ht))
  have hsplit : (∫ τ in (0 : ℝ)..t, linDuhamelIntegrand N s u₀ t τ (f (linClamp hT τ))) - I₀ =
      (freePropagator N s (t - t₀) 0 I₀ - I₀) +
        ∫ τ in t₀..t, linDuhamelIntegrand N s u₀ t τ (f (linClamp hT τ)) := by
    rw [hcomm, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_T.mono_set (uIcc_subset_uIcc h0T ht0_u)) hint_t_t0]; abel
  rw [hsplit]
  have hbd_rhs : ∀ τ : ℝ, ‖linDuhamelIntegrand N s u₀ t τ (f (linClamp hT τ))‖ ≤ K := fun τ ↦ by
    refine (norm_linDuhamelIntegrand_le N s u₀ t τ (f (linClamp hT τ))).trans ?_
    have hfn := ContinuousMap.norm_coe_le_norm f (linClamp hT τ)
    have h0 : 0 ≤ |u₀| * ‖potentialMulOp N s‖ := by positivity
    dsimp only [K]; nlinarith [mul_le_mul_of_nonneg_left hfn h0]
  have hint_tail : ‖∫ τ in t₀..t, linDuhamelIntegrand N s u₀ t τ (f (linClamp hT τ))‖ ≤
      K * |t - t₀| := by
    rcases le_total t₀ t with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (intervalIntegral.norm_integral_le_integral_norm hle).trans
        ((intervalIntegral.integral_mono_on hle hint_t_t0.norm intervalIntegrable_const
          fun τ _ ↦ hbd_rhs τ).trans_eq (by simp [mul_comm]))
    · rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub, intervalIntegral.integral_symm, norm_neg]
      exact (intervalIntegral.norm_integral_le_integral_norm hge).trans
        ((intervalIntegral.integral_mono_on hge hint_t_t0.symm.norm intervalIntegrable_const
          fun τ _ ↦ hbd_rhs τ).trans_eq (by simp [mul_comm]))
  rw [dist_eq_norm] at h1
  calc _ ≤ ‖freePropagator N s (t - t₀) 0 I₀ - I₀‖ +
        ‖∫ τ in t₀..t, linDuhamelIntegrand N s u₀ t τ (f (linClamp hT τ))‖ := norm_add_le _ _
    _ < ε / 2 + K * |t - t₀| := add_lt_add_of_lt_of_le h1 hint_tail
    _ < ε / 2 + K * (ε / (2 * K)) := by gcongr
    _ = ε := by field_simp; ring

private def linPicardMap (N : ℕ) (s u₀ : ℝ) {T : ℝ} (hT : 0 < T) (ψ₀ : StateSpace N s)
    (f : C(Icc 0 T, StateSpace N s)) : C(Icc 0 T, StateSpace N s) :=
  ⟨fun t ↦ linPicardRaw N s u₀ hT ψ₀ f t.1,
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_linPicardRaw N s u₀ hT ψ₀ f)⟩

private theorem contractingWith_linPicardMap (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s) :
    ContractingWith (1 / 2 : ℝ≥0)
      (linPicardMap N s u₀ (linStepTime_pos N s u₀) ψ₀) := by
  let T₀ := linStepTime N s u₀
  have hT₀ := linStepTime_pos N s u₀
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro t
  rw [dist_eq_norm]
  change ‖linPicardRaw N s u₀ hT₀ ψ₀ f t.1 - linPicardRaw N s u₀ hT₀ ψ₀ g t.1‖ ≤ _
  dsimp only [linPicardRaw]
  have hf := intervalIntegrable_linDuhamelIntegrand N s u₀
    ((f.continuous.comp (continuous_linClamp hT₀)).continuousOn) t.2
  have hg := intervalIntegrable_linDuhamelIntegrand N s u₀
    ((g.continuous.comp (continuous_linClamp hT₀)).continuousOn) t.2
  dsimp only [Function.comp_apply] at hf hg
  rw [add_sub_add_comm, sub_self, zero_add, ← intervalIntegral.integral_sub hf hg]
  have h0 : 0 ≤ |u₀| * ‖potentialMulOp N s‖ := by positivity
  have hd : 0 ≤ dist f g := dist_nonneg
  have ht2 : t.1 ≤ T₀ := t.2.2
  calc ‖∫ τ in (0 : ℝ)..t.1, (linDuhamelIntegrand N s u₀ t.1 τ (f (linClamp hT₀ τ)) -
          linDuhamelIntegrand N s u₀ t.1 τ (g (linClamp hT₀ τ)))‖
      ≤ ∫ τ in (0 : ℝ)..t.1, ‖linDuhamelIntegrand N s u₀ t.1 τ (f (linClamp hT₀ τ)) -
          linDuhamelIntegrand N s u₀ t.1 τ (g (linClamp hT₀ τ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.2.1
    _ ≤ ∫ _ in (0 : ℝ)..t.1, (|u₀| * ‖potentialMulOp N s‖ * dist f g) := by
        refine intervalIntegral.integral_mono_on t.2.1 (hf.sub hg).norm intervalIntegrable_const
          fun τ _ ↦ ?_
        have hlin : linDuhamelIntegrand N s u₀ t.1 τ (f (linClamp hT₀ τ)) -
            linDuhamelIntegrand N s u₀ t.1 τ (g (linClamp hT₀ τ)) =
            linDuhamelIntegrand N s u₀ t.1 τ (f (linClamp hT₀ τ) - g (linClamp hT₀ τ)) := by
          simp only [linDuhamelIntegrand, map_sub, smul_sub]
        rw [hlin]
        refine (norm_linDuhamelIntegrand_le N s u₀ t.1 τ _).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((dist_eq_norm _ _).symm.trans_le (ContinuousMap.dist_apply_le_dist _)) h0
    _ = |u₀| * ‖potentialMulOp N s‖ * t.1 * dist f g := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    _ ≤ |u₀| * ‖potentialMulOp N s‖ * T₀ * dist f g := by gcongr
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist f g :=
        mul_le_mul_of_nonneg_right (linStepTime_mul_le_half N s u₀) hd

private def IsLinMildSolution (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s) (T : ℝ)
    (φ : ℝ → StateSpace N s) : Prop :=
  0 ≤ T ∧ ContinuousOn φ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      φ t = freePropagator N s t 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t, linDuhamelIntegrand N s u₀ t τ (φ τ)

private theorem isLinMildSolution_unique {N : ℕ} {s u₀ : ℝ} {ψ₀ : StateSpace N s} {T : ℝ}
    {ψ φ : ℝ → StateSpace N s}
    (hψ : IsLinMildSolution N s u₀ ψ₀ T ψ) (hφ : IsLinMildSolution N s u₀ ψ₀ T φ) :
    ∀ t ∈ Icc 0 T, ψ t = φ t := by
  let K : ℝ := |u₀| * ‖potentialMulOp N s‖
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hdiff_cont : ContinuousOn (fun t ↦ ‖ψ t - φ t‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hψ.2.1.sub hφ.2.1)
  have hint_bound : ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ ≤ 0 + K * ∫ τ in (0 : ℝ)..t, ‖ψ τ - φ τ‖ := by
    intro t ht
    rw [hψ.2.2 t ht, hφ.2.2 t ht]
    have h1 := intervalIntegrable_linDuhamelIntegrand N s u₀ hψ.2.1 ht
    have h2 := intervalIntegrable_linDuhamelIntegrand N s u₀ hφ.2.1 ht
    rw [add_sub_add_comm, sub_self, zero_add, ← intervalIntegral.integral_sub h1 h2, zero_add]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans <|
      (intervalIntegral.integral_mono_on ht.1 (h1.sub h2).norm
        (((hdiff_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
          ht.1).const_mul K) fun τ _ ↦ by
        have hlin : linDuhamelIntegrand N s u₀ t τ (ψ τ) -
            linDuhamelIntegrand N s u₀ t τ (φ τ) =
            linDuhamelIntegrand N s u₀ t τ (ψ τ - φ τ) := by
          simp only [linDuhamelIntegrand, map_sub, smul_sub]
        rw [hlin]; exact norm_linDuhamelIntegrand_le N s u₀ t τ (ψ τ - φ τ)).trans_eq
        (intervalIntegral.integral_const_mul _ _)
  intro t ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hdiff_cont hK0 hint_bound t ht

private def linStepSol (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s) :
    C(Icc 0 (linStepTime N s u₀), StateSpace N s) :=
  ((contractingWith_linPicardMap N s u₀ ψ₀).exists_fixedPoint
    (ContinuousMap.const _ ψ₀) (edist_ne_top _ _)).choose

private def linStepFn (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s) (t : ℝ) : StateSpace N s :=
  linStepSol N s u₀ ψ₀ (linClamp (linStepTime_pos N s u₀) t)

private theorem isLinMildSolution_linStepFn (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s) :
    IsLinMildSolution N s u₀ ψ₀ (linStepTime N s u₀) (linStepFn N s u₀ ψ₀) := by
  have hT₀ := linStepTime_pos N s u₀
  have hfix := ((contractingWith_linPicardMap N s u₀ ψ₀).exists_fixedPoint
    (ContinuousMap.const _ ψ₀) (edist_ne_top _ _)).choose_spec.1
  refine ⟨hT₀.le, ((linStepSol N s u₀ ψ₀).continuous.comp (continuous_linClamp hT₀)).continuousOn,
    fun t ht ↦ ?_⟩
  have hpt := congrArg (fun g : C(Icc 0 (linStepTime N s u₀), StateSpace N s) ↦ g ⟨t, ht⟩) hfix
  change linPicardRaw N s u₀ hT₀ ψ₀ (linStepSol N s u₀ ψ₀) t =
    linStepSol N s u₀ ψ₀ ⟨t, ht⟩ at hpt
  dsimp only [linStepFn]; rw [linClamp_of_mem hT₀ ht, ← hpt]; rfl

private theorem norm_isLinMildSolution_le {N : ℕ} {s u₀ : ℝ} {ψ₀ : StateSpace N s} {T : ℝ}
    {φ : ℝ → StateSpace N s} (hφ : IsLinMildSolution N s u₀ ψ₀ T φ) :
    ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ Real.exp (|u₀| * ‖potentialMulOp N s‖ * t) * ‖ψ₀‖ := by
  let K : ℝ := |u₀| * ‖potentialMulOp N s‖
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hnorm_cont : ContinuousOn (fun t ↦ ‖φ t‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn hφ.2.1
  have hint_bound : ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ ‖ψ₀‖ + K * ∫ τ in (0 : ℝ)..t, ‖φ τ‖ := by
    intro t ht
    rw [hφ.2.2 t ht]
    have hi := intervalIntegrable_linDuhamelIntegrand N s u₀ hφ.2.1 ht
    calc ‖freePropagator N s t 0 ψ₀ + ∫ τ in (0 : ℝ)..t, linDuhamelIntegrand N s u₀ t τ (φ τ)‖
        ≤ ‖freePropagator N s t 0 ψ₀‖ +
          ‖∫ τ in (0 : ℝ)..t, linDuhamelIntegrand N s u₀ t τ (φ τ)‖ := norm_add_le _ _
      _ ≤ ‖ψ₀‖ + ∫ τ in (0 : ℝ)..t, ‖linDuhamelIntegrand N s u₀ t τ (φ τ)‖ := by
          rw [norm_freePropagator_apply]; gcongr
          exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ‖ψ₀‖ + ∫ τ in (0 : ℝ)..t, K * ‖φ τ‖ := by
          gcongr
          refine intervalIntegral.integral_mono_on ht.1 hi.norm
            (((hnorm_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
              ht.1).const_mul K) fun τ _ ↦ norm_linDuhamelIntegrand_le N s u₀ t τ (φ τ)
      _ = ‖ψ₀‖ + K * ∫ τ in (0 : ℝ)..t, ‖φ τ‖ := by rw [intervalIntegral.integral_const_mul]
  intro t ht
  simpa only [sub_zero, mul_comm ‖ψ₀‖] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hnorm_cont hK0 hint_bound t ht

private def linStepCLM (N : ℕ) (s u₀ t : ℝ) : StateSpace N s →L[ℂ] StateSpace N s :=
  let T₀ := linStepTime N s u₀
  have hT₀ := linStepTime_pos N s u₀
  let cl := linClamp hT₀ t
  LinearMap.mkContinuous
    { toFun := fun ψ₀ ↦ linStepFn N s u₀ ψ₀ cl.1
      map_add' := fun ψ₁ ψ₂ ↦ by
        have h1 := isLinMildSolution_linStepFn N s u₀ ψ₁
        have h2 := isLinMildSolution_linStepFn N s u₀ ψ₂
        refine isLinMildSolution_unique (isLinMildSolution_linStepFn N s u₀ (ψ₁ + ψ₂))
          ⟨hT₀.le, h1.2.1.add h2.2.1, fun r hr ↦ ?_⟩ cl.1 cl.2
        simp_rw [Pi.add_apply]
        rw [h1.2.2 r hr, h2.2.2 r hr, map_add, add_add_add_comm, ← intervalIntegral.integral_add
          (intervalIntegrable_linDuhamelIntegrand N s u₀ h1.2.1 hr)
          (intervalIntegrable_linDuhamelIntegrand N s u₀ h2.2.1 hr)]
        congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by
          simp only [linDuhamelIntegrand, map_add, smul_add]
      map_smul' := fun c ψ₀ ↦ by
        have h1 := isLinMildSolution_linStepFn N s u₀ ψ₀
        refine isLinMildSolution_unique (isLinMildSolution_linStepFn N s u₀ (c • ψ₀))
          ⟨hT₀.le, (continuousOn_const (c := c)).smul h1.2.1, fun r hr ↦ ?_⟩ cl.1 cl.2
        change c • linStepFn N s u₀ ψ₀ r = (freePropagator N s r 0) (c • ψ₀) +
          ∫ τ in (0 : ℝ)..r, linDuhamelIntegrand N s u₀ r τ (c • linStepFn N s u₀ ψ₀ τ)
        rw [h1.2.2 r hr, map_smul, smul_add, ← intervalIntegral.integral_smul]
        congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by
          simp only [linDuhamelIntegrand, map_smul, smul_comm c] }
    (Real.exp (|u₀| * ‖potentialMulOp N s‖ * cl.1))
    fun ψ₀ ↦ norm_isLinMildSolution_le (isLinMildSolution_linStepFn N s u₀ ψ₀) cl.1 cl.2

private theorem linStepCLM_apply_of_mem (N : ℕ) (s u₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (linStepTime N s u₀)) (ψ₀ : StateSpace N s) :
    linStepCLM N s u₀ t ψ₀ = linStepFn N s u₀ ψ₀ t := by
  change linStepFn N s u₀ ψ₀ (linClamp (linStepTime_pos N s u₀) t).1 = _
  rw [linClamp_of_mem (linStepTime_pos N s u₀) ht]

private theorem linStepCLM_zero (N : ℕ) (s u₀ : ℝ) :
    linStepCLM N s u₀ 0 = ContinuousLinearMap.id ℂ (StateSpace N s) := by
  refine ContinuousLinearMap.ext fun ψ₀ ↦ ?_
  have hT₀ := linStepTime_pos N s u₀
  rw [linStepCLM_apply_of_mem N s u₀ ⟨le_rfl, hT₀.le⟩,
    (isLinMildSolution_linStepFn N s u₀ ψ₀).2.2 0 ⟨le_rfl, hT₀.le⟩]; simp

private def linIterCLM (N : ℕ) (s u₀ : ℝ) : ℕ → (StateSpace N s →L[ℂ] StateSpace N s)
  | 0 => ContinuousLinearMap.id ℂ (StateSpace N s)
  | k + 1 => linStepCLM N s u₀ (linStepTime N s u₀) ∘L linIterCLM N s u₀ k

/-- Global-in-time linear propagator `\exp(-i t (-\Delta + u_0 h_{\vec{0}}))` on
`H^s(\mathbb{R}^N, \mathbb{C})` for `t \ge 0`, solving the Duhamel equation
`\psi(t) = e^{it\Delta}\psi_0 - i u_0 \int_0^t e^{i(t-\tau)\Delta} h_{\vec{0}} \psi(\tau)\,d\tau`.
-/
def linearPotentialPropagator (N : ℕ) (s u₀ t : ℝ) :
    StateSpace N s →L[ℂ] StateSpace N s :=
  let T₀ := linStepTime N s u₀
  if t ≤ 0 then ContinuousLinearMap.id ℂ (StateSpace N s)
  else linStepCLM N s u₀ (t - (⌊t / T₀⌋₊ : ℝ) * T₀) ∘L linIterCLM N s u₀ ⌊t / T₀⌋₊

@[simp]
theorem linearPotentialPropagator_zero (N : ℕ) (s u₀ : ℝ) :
    linearPotentialPropagator N s u₀ 0 = ContinuousLinearMap.id ℂ (StateSpace N s) := by
  simp [linearPotentialPropagator]

private theorem linearPotentialPropagator_mul_stepTime (N : ℕ) (s u₀ : ℝ) (k : ℕ) :
    linearPotentialPropagator N s u₀ ((k : ℝ) * linStepTime N s u₀) =
      linIterCLM N s u₀ k := by
  let T₀ := linStepTime N s u₀
  have hT₀ := linStepTime_pos N s u₀
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [linIterCLM]
  · have hpos : 0 < (k : ℝ) * T₀ := mul_pos (Nat.cast_pos.mpr hk) hT₀
    have hfl : ⌊((k : ℝ) * T₀) / T₀⌋₊ = k := by
      rw [mul_div_cancel_right₀ _ hT₀.ne']; exact Nat.floor_natCast k
    dsimp only [linearPotentialPropagator]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpos))]
    change linStepCLM N s u₀ ((k : ℝ) * T₀ - (⌊((k : ℝ) * T₀) / T₀⌋₊ : ℝ) * T₀) ∘L
      linIterCLM N s u₀ ⌊((k : ℝ) * T₀) / T₀⌋₊ = _
    rw [hfl, sub_self, linStepCLM_zero, ContinuousLinearMap.id_comp]

private theorem isLinMildSolution_concat_const {N : ℕ} {s u₀ T₁ T₂ : ℝ} {ψ₀ : StateSpace N s}
    {ψ₁ ψ₂ : ℝ → StateSpace N s}
    (hψ₁ : IsLinMildSolution N s u₀ ψ₀ T₁ ψ₁)
    (hψ₂ : IsLinMildSolution N s u₀ (ψ₁ T₁) T₂ ψ₂) :
    IsLinMildSolution N s u₀ ψ₀ (T₁ + T₂) (fun t ↦ if t ≤ T₁ then ψ₁ t else ψ₂ (t - T₁)) := by
  have hT₁ := hψ₁.1; have hT₂ := hψ₂.1
  let ψ : ℝ → StateSpace N s := fun t ↦ if t ≤ T₁ then ψ₁ t else ψ₂ (t - T₁)
  have hψ₂0 : ψ₂ 0 = ψ₁ T₁ := by simpa using hψ₂.2.2 0 ⟨le_rfl, hT₂⟩
  have hψ_cont : ContinuousOn ψ (Icc 0 (T₁ + T₂)) := by
    have h1 : ContinuousOn ψ (Icc 0 T₁) :=
      hψ₁.2.1.congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    have hmaps : Set.MapsTo (fun t : ℝ ↦ t - T₁) (Icc T₁ (T₁ + T₂)) (Icc 0 T₂) :=
      fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
    have h2 : ContinuousOn ψ (Icc T₁ (T₁ + T₂)) :=
      (hψ₂.2.1.comp (continuous_id.sub (continuous_const (y := T₁))).continuousOn
        hmaps).congr fun t (ht : t ∈ Icc T₁ (T₁ + T₂)) ↦ by
        rcases eq_or_lt_of_le ht.1 with h_eq | hgt
        · subst h_eq; simp [ψ, hψ₂0]
        · simp [ψ, not_le.mpr hgt]
    rw [← Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)]
    exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
  refine ⟨add_nonneg hT₁ hT₂, hψ_cont, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ T₁
  · dsimp only [ψ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h), hψ₁.2.2 t ⟨ht.1, ht1⟩]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hτ.2.trans ht1) h]
  · push Not at ht1
    let r := t - T₁
    have hr_mem : r ∈ Icc 0 T₂ := ⟨sub_nonneg.mpr ht1.le, sub_le_iff_le_add'.mpr ht.2⟩
    dsimp only [ψ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht1))]
    change ψ₂ r = _
    rw [hψ₂.2.2 r hr_mem, hψ₁.2.2 T₁ ⟨hT₁, le_rfl⟩]
    have hint_1 := intervalIntegrable_linDuhamelIntegrand N s u₀ hψ₁.2.1 ⟨hT₁, le_rfl⟩
    have hint_w := intervalIntegrable_linDuhamelIntegrand N s u₀ hψ_cont ht
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_w.mono_set (by rw [uIcc_of_le hT₁, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht1.le))
      (hint_w.mono_set (by rw [uIcc_of_le ht1.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hT₁))]
    have hU0 : freePropagator N s r 0 (freePropagator N s T₁ 0 ψ₀) =
        freePropagator N s t 0 ψ₀ := by
      rw [← ContinuousLinearMap.comp_apply, freePropagator_comp, add_zero,
        (add_sub_cancel T₁ t).symm, add_comm T₁ r]
    have hI1 : freePropagator N s r 0
        (∫ τ in (0 : ℝ)..T₁, linDuhamelIntegrand N s u₀ T₁ τ (ψ₁ τ)) =
        ∫ τ in (0 : ℝ)..T₁, linDuhamelIntegrand N s u₀ t τ (ψ τ) := by
      rw [← (freePropagator N s r 0).intervalIntegral_comp_comm hint_1]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hT₁] at hτ
      simp only [linDuhamelIntegrand, ψ, ite_eq_left_iff.mpr (fun h ↦ absurd hτ.2 h), map_smul]
      congr 2; rw [← ContinuousLinearMap.comp_apply, freePropagator_comp, add_zero]
      congr 2; dsimp only [r]; ring
    have hI2 : (∫ σ in (0 : ℝ)..r, linDuhamelIntegrand N s u₀ r σ (ψ₂ σ)) =
        ∫ τ in T₁..t, linDuhamelIntegrand N s u₀ t τ (ψ τ) := by
      have hshift := intervalIntegral.integral_comp_sub_right
        (fun σ ↦ linDuhamelIntegrand N s u₀ r σ (ψ₂ σ)) T₁ (a := T₁) (b := t)
      simp only [sub_self] at hshift
      rw [← hshift, intervalIntegral.integral_of_le ht1.le, intervalIntegral.integral_of_le ht1.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      simp only [linDuhamelIntegrand, ψ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ.1))]
      congr 3; dsimp only [r]; ring
    rw [map_add, hU0, hI1, hI2]; abel

private theorem isLinMildSolution_linearPotentialPropagator_nat (N : ℕ) (s u₀ : ℝ)
    (ψ₀ : StateSpace N s) (m : ℕ) :
    IsLinMildSolution N s u₀ ψ₀ ((m : ℝ) * linStepTime N s u₀)
      (fun t ↦ linearPotentialPropagator N s u₀ t ψ₀) := by
  let T₀ := linStepTime N s u₀
  have hT₀ := linStepTime_pos N s u₀
  induction m with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      refine ⟨le_rfl, (continuousOn_const (c := ψ₀)).congr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
      · have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
  | succ m ih =>
      have hm_nn : 0 ≤ (m : ℝ) * T₀ := by positivity
      let ψ₁ := linearPotentialPropagator N s u₀ ((m : ℝ) * T₀) ψ₀
      have hcat := isLinMildSolution_concat_const ih (isLinMildSolution_linStepFn N s u₀ ψ₁)
      rw [show (m : ℝ) * T₀ + T₀ = ((m + 1 : ℕ) : ℝ) * T₀ by push_cast; ring] at hcat
      have heq_fn : ∀ r ∈ Icc 0 (((m + 1 : ℕ) : ℝ) * T₀),
          (if r ≤ (m : ℝ) * T₀ then linearPotentialPropagator N s u₀ r ψ₀
           else linStepFn N s u₀ ψ₁ (r - (m : ℝ) * T₀)) =
            linearPotentialPropagator N s u₀ r ψ₀ := by
        intro r hr
        by_cases hle : r ≤ (m : ℝ) * T₀
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
        · push Not at hle
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hle)]
          have hr_pos : 0 < r := hm_nn.trans_lt hle
          rcases lt_or_eq_of_le hr.2 with hlt | rfl
          · have hlt' : r < ((m : ℝ) + 1) * T₀ := by simpa [Nat.cast_add, Nat.cast_one] using hlt
            have hfl : ⌊r / T₀⌋₊ = m := by
              rw [Nat.floor_eq_iff (div_nonneg hr_pos.le hT₀.le)]
              exact ⟨(le_div_iff₀ hT₀).mpr hle.le, (div_lt_iff₀ hT₀).mpr (by linarith [hlt'])⟩
            dsimp only [linearPotentialPropagator]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr_pos)]
            simp only [ContinuousLinearMap.comp_apply]
            rw [hfl, linStepCLM_apply_of_mem N s u₀ ⟨sub_nonneg.mpr hle.le, by linarith [hlt']⟩]
            dsimp only [ψ₁]; rw [linearPotentialPropagator_mul_stepTime]
          · rw [linearPotentialPropagator_mul_stepTime,
              show ((m + 1 : ℕ) : ℝ) * T₀ - (m : ℝ) * T₀ = T₀ by push_cast; ring,
              ← linStepCLM_apply_of_mem N s u₀ (t := T₀) ⟨hT₀.le, le_rfl⟩]
            dsimp only [ψ₁, linIterCLM]
            rw [linearPotentialPropagator_mul_stepTime, ContinuousLinearMap.comp_apply]
      refine ⟨hcat.1, hcat.2.1.congr fun r hr ↦ (heq_fn r hr).symm, fun t ht ↦ ?_⟩
      dsimp only
      have hpt := hcat.2.2 t ht; dsimp only at hpt
      rw [heq_fn t ht] at hpt; rw [hpt]; congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ; rw [heq_fn τ ⟨hτ.1, hτ.2.trans ht.2⟩]

/-- Duhamel mild equation for `linearPotentialPropagator`: for all `t \ge 0` and `\psi_0 \in
H^s(\mathbb{R}^N, \mathbb{C})`,
`\psi(t) = e^{it\Delta}\psi_0 - i u_0 \int_0^t e^{i(t-\tau)\Delta} h_{\vec{0}} \psi(\tau)\,d\tau`.
-/
theorem linearPotentialPropagator_duhamel (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s)
    {t : ℝ} (ht : 0 ≤ t) :
    linearPotentialPropagator N s u₀ t ψ₀ =
      freePropagator N s t 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t, (-Complex.I) • freePropagator N s (t - τ) 0
          (u₀ • potentialMulOp N s (linearPotentialPropagator N s u₀ τ ψ₀)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (t / linStepTime N s u₀)
  exact (isLinMildSolution_linearPotentialPropagator_nat N s u₀ ψ₀ m).2.2 t
    ⟨ht, (div_le_iff₀ (linStepTime_pos N s u₀)).mp hm⟩

/-- Continuity in time of `t \mapsto linearPotentialPropagator N s u₀ t ψ₀` on `[0, \infty)`. -/
theorem continuousOn_linearPotentialPropagator_apply (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s) :
    ContinuousOn (fun t ↦ linearPotentialPropagator N s u₀ t ψ₀) (Ici 0) := by
  intro t₀ ht₀
  have hT₀ := linStepTime_pos N s u₀
  obtain ⟨m, hm⟩ := exists_nat_ge ((t₀ + 1) / linStepTime N s u₀)
  have h1 := ((isLinMildSolution_linearPotentialPropagator_nat N s u₀ ψ₀ m).2.1.mono
    (Icc_subset_Icc_right ((div_le_iff₀ hT₀).mp hm))) t₀ ⟨ht₀, by linarith⟩
  refine h1.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
  rw [mem_nhdsWithin]
  exact ⟨Iio (t₀ + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩

/-- Exponential Grönwall norm bound for `linearPotentialPropagator`:
`\|linearPotentialPropagator N s u₀ t \psi_0\|_{H^s} \le e^{|u_0| \|h_{\vec{0}}\| t}
\|\psi_0\|_{H^s}` for all `t \ge 0`. -/
theorem norm_linearPotentialPropagator_apply_le (N : ℕ) (s u₀ : ℝ) (ψ₀ : StateSpace N s)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖linearPotentialPropagator N s u₀ t ψ₀‖ ≤
      Real.exp (|u₀| * ‖potentialMulOp N s‖ * t) * ‖ψ₀‖ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (t / linStepTime N s u₀)
  exact norm_isLinMildSolution_le (isLinMildSolution_linearPotentialPropagator_nat N s u₀ ψ₀ m) t
    ⟨ht, (div_le_iff₀ (linStepTime_pos N s u₀)).mp hm⟩

/-! ### 2. Conjugation of Momentum Propagators (Proposition 3.1 / `lemma:main-tool`) -/

private theorem real_smul_eq_ofReal_smul {N : ℕ} {s : ℝ} (r : ℝ) (ψ : StateSpace N s) :
    r • ψ = (r : ℂ) • ψ :=
  BesselPotentialSpace.ext (DFunLike.ext _ _ fun g ↦ by
    rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul]
    simp [Complex.real_smul])

private theorem norm_bessel_sub_sq_eq_integral_fourier {N : ℕ} {s : ℝ} (u v : StateSpace N s) :
    ‖u - v‖ ^ 2 =
      ∫ ξ : Space N, ‖(𝓕 u.toLp : Lp ℂ 2 volume) ξ - (𝓕 v.toLp : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  have h1 : ‖u - v‖ = ‖(𝓕 u.toLp : Lp ℂ 2 volume) - (𝓕 v.toLp : Lp ℂ 2 volume)‖ := by
    have hft := (Lp.fourierTransformₗᵢ (Space N) ℂ).norm_map (u.toLp - v.toLp)
    rw [map_sub, ← BesselPotentialSpace.toLp_sub, BesselPotentialSpace.norm_toLp_eq] at hft
    exact hft.symm
  let d := (𝓕 u.toLp : Lp ℂ 2 volume) - (𝓕 v.toLp : Lp ℂ 2 volume)
  have hd : ‖d‖ ^ 2 = ∫ ξ : Space N, ‖(d : Lp ℂ 2 volume) ξ‖ ^ 2 := by
    have hre : ‖d‖ ^ 2 = Complex.re (inner ℂ d d) := by
      simp only [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hre, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner d d)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast)
  rw [h1]; refine hd.trans (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (𝓕 u.toLp) (𝓕 v.toLp)] with ξ hsub
  dsimp only [d]; rw [hsub, Pi.sub_apply]

private def shiftL2CLM {N : ℕ} (vb : Space N) :
    Lp ℂ 2 (volume : Measure (Space N)) →L[ℂ] Lp ℂ 2 (volume : Measure (Space N)) :=
  let mp := MeasureTheory.measurePreserving_add_right volume vb
  LinearMap.mkContinuous
    { toFun := fun g ↦ Lp.compMeasurePreserving (fun x : Space N ↦ x + vb) mp g
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_compMeasurePreserving (g₁ + g₂) mp,
          Lp.coeFn_add (Lp.compMeasurePreserving _ mp g₁) (Lp.compMeasurePreserving _ mp g₂),
          Lp.coeFn_compMeasurePreserving g₁ mp, Lp.coeFn_compMeasurePreserving g₂ mp,
          mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g₁ g₂)] with x h12 hadd h1 h2 hg
        dsimp only [Function.comp_apply, Pi.add_apply] at h12 hadd h1 h2 hg
        rw [h12, hadd, h1, h2, hg]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) mp,
          Lp.coeFn_smul c (Lp.compMeasurePreserving _ mp g),
          Lp.coeFn_compMeasurePreserving g mp,
          mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g)] with x hcg hsm hg hsg
        dsimp only [Function.comp_apply, Pi.smul_apply] at hcg hsm hg hsg
        rw [RingHom.id_apply, hcg, hsm, hg, hsg] }
    1 fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_compMeasurePreserving, le_rfl]

private theorem phasePropagator_driftZero_eq_shiftL2CLM (N : ℕ) (b : Fin N → ℝ) :
    TauCeti.phasePropagator ℂ (driftTransportSymbol N 0 b) 1 =
      shiftL2CLM (WithLp.toLp 2 b) := by
  let vb : Space N := WithLp.toLp 2 b
  refine ContinuousLinearMap.ext fun g ↦ ?_
  dsimp only [vb]
  have hclosed : IsClosed {f : Lp ℂ 2 (volume : Measure (Space N)) |
      TauCeti.phasePropagator ℂ (driftTransportSymbol N 0 b) 1 f = shiftL2CLM vb f} :=
    isClosed_eq (TauCeti.phasePropagator ℂ (driftTransportSymbol N 0 b) 1).continuous
      (shiftL2CLM vb).continuous
  have hdense := SchwartzMap.denseRange_toLpCLM (E := Space N) (F := ℂ) (p := 2)
    (μ := (volume : Measure (Space N))) ENNReal.ofNat_ne_top
  refine hclosed.closure_subset_iff.mpr ?_ (hdense.closure_range ▸ Set.mem_univ g)
  rintro _ ⟨φ, rfl⟩
  refine (Lp.fourierTransformₗᵢ (Space N) ℂ).injective (Lp.ext ?_)
  let mp := MeasureTheory.measurePreserving_add_right volume vb
  let φ_shift : Lp ℂ 2 (volume : Measure (Space N)) := shiftL2CLM vb (φ.toLp 2 volume)
  have hshift_ae : (φ_shift : Space N → ℂ) =ᵐ[volume] fun x : Space N ↦ φ (x + vb) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) mp,
      mp.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume)] with x h1 h2
    exact h1.trans h2
  have hint_shift : Integrable (fun x : Space N ↦ φ (x + vb)) volume :=
    (mp.integrable_comp_emb (Homeomorph.addRight vb).measurableEmbedding).mpr φ.integrable
  have hmem_shift : MemLp (fun x : Space N ↦ φ (x + vb)) 2 volume :=
    (Lp.memLp φ_shift).ae_eq hshift_ae
  have hft_shift : (𝓕 φ_shift : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ : Space N ↦ ∫ x : Space N, Real.fourierChar (-inner ℝ x ξ) • φ (x + vb) := by
    rw [Lp.ext (hshift_ae.trans hmem_shift.coeFn_toLp.symm)]
    filter_upwards [hint_shift.coeFn_fourier_toLp hmem_shift] with ξ hξ
    rw [hξ, Real.fourier_eq]
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
      (driftTransportSymbol N 0 b) 1 (φ.toLp 2 volume),
    hft_shift, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2 h3
  change (𝓕 (TauCeti.phasePropagator ℂ (driftTransportSymbol N 0 b) 1 (φ.toLp 2 volume)) :
      Lp ℂ 2 volume) ξ = (𝓕 φ_shift : Lp ℂ 2 volume) ξ
  rw [h1, h2, SchwartzMap.toLp_fourier_eq, h3]
  have hchange : (∫ x : Space N, Real.fourierChar (-inner ℝ x ξ) • φ (x + vb)) =
      ∫ y : Space N, Real.fourierChar (-inner ℝ (y - vb) ξ) • φ y := by
    simpa only [add_sub_cancel_right] using integral_add_right_eq_self (μ := volume)
      (fun y : Space N ↦ Real.fourierChar (-inner ℝ (y - vb) ξ) • φ y) vb
  rw [hchange, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hphase : ∀ y : Space N,
      Real.fourierChar (-inner ℝ (y - vb) ξ) • φ y =
        Complex.exp (((2 * Real.pi * ∑ j : Fin N, b j * ξ j : ℝ) : ℂ) * Complex.I) *
          (Real.fourierChar (-inner ℝ y ξ) • φ y) := by
    intro y
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      Real.fourierChar_apply, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hinner : inner ℝ vb ξ = ∑ j : Fin N, b j * ξ j := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [vb, mul_comm]
    rw [inner_sub_left, neg_sub, hinner]; push_cast; ring
  simp_rw [hphase]
  rw [integral_const_mul, TauCeti.phaseSymbol_apply, one_mul, driftTransportSymbol_apply,
    smul_eq_mul]
  congr 2; push_cast; ring

private theorem freePropagator_zero_left_toL2_ae_eq {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (b : Fin N → ℝ) (ψ : StateSpace N s) :
    (toL2 hs0 (freePropagator N s 0 b ψ) : Space N → ℂ) =ᵐ[volume]
      fun x : Space N ↦ (toL2 hs0 ψ : Space N → ℂ) (x + WithLp.toLp 2 b) := by
  have hfp : BesselPotentialSpace.phasePropagator s (driftTransportSymbol N 0 b) 1 =
      freePropagator N s 0 b := rfl
  rw [show toL2 hs0 (freePropagator N s 0 b ψ) =
      shiftL2CLM (WithLp.toLp 2 b) (toL2 hs0 ψ) by
    rw [toL2_apply, toL2_apply, ← hfp, BesselPotentialSpace.inclusion_phasePropagator,
      BesselPotentialSpace.toLp_phasePropagator, phasePropagator_driftZero_eq_shiftL2CLM]]
  exact Lp.coeFn_compMeasurePreserving (toL2 hs0 ψ)
    (MeasureTheory.measurePreserving_add_right volume (WithLp.toLp 2 b))

private theorem freePropagator_zero_left_expMulCLM {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (b : Fin N → ℝ) (η ψ : StateSpace N s) :
    freePropagator N s 0 b (expMulCLM N hs η ψ) =
      expMulCLM N hs (freePropagator N s 0 b η) (freePropagator N s 0 b ψ) := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine toL2_injective hs0 (Lp.ext ?_)
  filter_upwards [freePropagator_zero_left_toL2_ae_eq hs0 b (expMulCLM N hs η ψ),
    (MeasureTheory.measurePreserving_add_right volume
      (WithLp.toLp 2 b)).quasiMeasurePreserving.ae_eq_comp (toL2_expMulCLM_ae_eq hs η ψ),
    toL2_expMulCLM_ae_eq hs (freePropagator N s 0 b η) (freePropagator N s 0 b ψ),
    freePropagator_zero_left_toL2_ae_eq hs0 b η,
    freePropagator_zero_left_toL2_ae_eq hs0 b ψ] with x h1 h2 h3 hη hψ
  dsimp only [Function.comp_apply] at h2; rw [h1, h2, h3, hη, hψ]

private theorem conj_freePropagator_zero_left_expMulCLM {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (b : Fin N → ℝ) (η ψ : StateSpace N s) :
    expMulCLM N hs η (freePropagator N s 0 b (expMulCLM N hs (-η) ψ)) =
      expMulCLM N hs (η - freePropagator N s 0 b η) (freePropagator N s 0 b ψ) := by
  rw [freePropagator_zero_left_expMulCLM, ← ContinuousLinearMap.comp_apply, ← expMulCLM_add,
    map_neg, ← sub_eq_add_neg]

private theorem tendsto_diffQuot_freePropagator_lineDerivCLM (N : ℕ) (s : ℝ)
    (Φ : StateSpace N (s + 1)) (j : Fin N) :
    Tendsto
      (fun τ : ℝ ↦
        (1 / τ) • (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) Φ -
          freePropagator N s 0 (Pi.single j τ)
            (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) Φ)))
      (𝓝[>] 0)
      (𝓝 (-BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
        (BesselPotentialSpace.lineDerivCLM (s + 1) (EuclideanSpace.single j (1 : ℝ)) Φ))) := by
  let v : Space N := EuclideanSpace.single j (1 : ℝ)
  let rhs : StateSpace N s := -BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
    (BesselPotentialSpace.lineDerivCLM (s + 1) v Φ)
  let lhs : ℝ → StateSpace N s := fun τ ↦
    (1 / τ) • (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) Φ -
      freePropagator N s 0 (Pi.single j τ)
        (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) Φ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun τ : ℝ ↦ ‖lhs τ - rhs‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    let g : ℝ → Space N → ℂ := fun τ ξ ↦
      ((1 / τ : ℂ) * (1 - Complex.exp (((2 * Real.pi * τ * ξ j : ℝ) : ℂ) * Complex.I)) +
        (2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
        (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
    have hdom_int : Integrable
        (fun ξ : Space N ↦ (4 * Real.pi) ^ 2 * ‖(𝓕 Φ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2) volume :=
      (((Lp.memLp (𝓕 Φ.toLp)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).const_mul
        ((4 * Real.pi) ^ 2) |>.congr (.of_forall fun ξ ↦ by
          change (4 * Real.pi) ^ 2 * ‖(𝓕 Φ.toLp : Lp ℂ 2 volume) ξ‖ ^ (2 : ℝ) = _
          rw [Real.rpow_two]))
    have hconv : Tendsto (fun τ : ℝ ↦
        ∫ ξ : Space N, ‖g τ ξ • (𝓕 Φ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun τ : ℝ ↦
          ∫ ξ : Space N, ‖g τ ξ • (𝓕 Φ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2)
          (𝓝[>] 0) (𝓝 (∫ _ : Space N, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := 𝓝[>] 0)
          (fun ξ ↦ (4 * Real.pi) ^ 2 * ‖(𝓕 Φ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2)
          (.of_forall fun τ ↦ ?_) (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
          hdom_int (.of_forall fun ξ ↦ ?_)
        · have hg_cont : Continuous (g τ) :=
            Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp
              (Continuous.rpow_const (by fun_prop) fun ξ ↦ Or.inl (by positivity)))
          exact (hg_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 Φ.toLp))).norm.pow 2
        · filter_upwards with ξ
          rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow]
          have hτ_pos : 0 < τ := hτ
          have hexp_le : ‖(1 / τ : ℂ) *
              (1 - Complex.exp (((2 * Real.pi * τ * ξ j : ℝ) : ℂ) * Complex.I))‖ ≤
              2 * Real.pi * |ξ j| := by
            rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le,
              norm_sub_rev]
            have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * τ * ξ j)
            rw [Real.norm_eq_abs, mul_comm Complex.I] at h1
            calc 1 / τ * ‖Complex.exp (((2 * Real.pi * τ * ξ j : ℝ) : ℂ) * Complex.I) - 1‖
                ≤ 1 / τ * |2 * Real.pi * τ * ξ j| := by gcongr
              _ = 2 * Real.pi * |ξ j| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
                    abs_of_pos hτ_pos]; field_simp
          have hlin_le : ‖(2 * Real.pi * Complex.I) * (ξ j : ℂ)‖ ≤ 2 * Real.pi * |ξ j| := by
            rw [show (2 * Real.pi * Complex.I) * (ξ j : ℂ) =
              ((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
              abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hbr_le : ‖(1 / τ : ℂ) *
              (1 - Complex.exp (((2 * Real.pi * τ * ξ j : ℝ) : ℂ) * Complex.I)) +
              (2 * Real.pi * Complex.I) * (ξ j : ℂ)‖ ≤ 4 * Real.pi * |ξ j| :=
            (norm_add_le _ _).trans (by linarith)
          have hwt_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by positivity
          have hwt_le : |ξ j| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
            have hcoord : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
            refine (mul_le_mul_of_nonneg_right hcoord hwt_nn).trans ?_
            rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
              ← div_eq_mul_inv, div_le_one (by positivity), ← Real.sqrt_eq_rpow]
            exact Real.le_sqrt_of_sq_le (by linarith)
          have hg_le : ‖g τ ξ‖ ≤ 4 * Real.pi := by
            dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt_nn]
            exact (mul_le_mul_of_nonneg_right hbr_le hwt_nn).trans <|
              (mul_assoc (4 * Real.pi) |ξ j| _).trans_le <|
              (mul_le_mul_of_nonneg_left hwt_le (by positivity : 0 ≤ 4 * Real.pi)).trans_eq
                (mul_one (4 * Real.pi))
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq' (by linarith [norm_nonneg (g τ ξ), Real.pi_pos]) hg_le).trans_eq (by ring))
            (sq_nonneg _)
        · let c : ℂ := ((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I
          have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) c 0 := by
            have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c 0 := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
            simpa only [Function.comp_def, mul_zero, Complex.exp_zero, one_mul] using
              (Complex.hasDerivAt_exp (c * (0 : ℂ))).comp (0 : ℝ) h1
          have hslope_nhds := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
            (nhdsWithin_mono _ fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
          have hlim1 : Tendsto (fun τ : ℝ ↦
              (1 / τ : ℂ) * (1 - Complex.exp (((2 * Real.pi * τ * ξ j : ℝ) : ℂ) * Complex.I)))
              (𝓝[>] 0) (𝓝 (-c)) := by
            refine hslope_nhds.neg.congr' (eventually_mem_nhdsWithin.mono fun τ _ ↦ ?_)
            have hceq : c * (τ : ℂ) = ((2 * Real.pi * τ * ξ j : ℝ) : ℂ) * Complex.I := by
              dsimp only [c]; push_cast; ring
            rw [slope_def_module, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
              Complex.real_smul, Complex.ofReal_inv, hceq]; field_simp; ring
          have hlim2 : Tendsto (fun τ : ℝ ↦ g τ ξ) (𝓝[>] 0) (𝓝 0) := by
            have hadd := hlim1.add_const ((2 * Real.pi * Complex.I) * (ξ j : ℂ))
            rw [show -c + (2 * Real.pi * Complex.I) * (ξ j : ℂ) = 0 by
              dsimp only [c]; push_cast; ring] at hadd
            simpa [g] using hadd.mul_const (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
          simpa using (hlim2.smul_const ((𝓕 Φ.toLp : Lp ℂ 2 volume) ξ)).norm.pow 2
      simpa only [integral_zero] using hdom
    refine hconv.congr' (eventually_mem_nhdsWithin.mono fun τ _ ↦ ?_)
    dsimp only; rw [norm_bessel_sub_sq_eq_integral_fourier]; refine integral_congr_ae ?_
    let incΦ := BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) Φ
    let incDer := BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
      (BesselPotentialSpace.lineDerivCLM (s + 1) v Φ)
    filter_upwards [BesselPotentialSpace.fourier_toLp_inclusion (by linarith : s ≤ s + 1) Φ,
      TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
        (driftTransportSymbol N 0 (Pi.single j τ)) 1 incΦ.toLp,
      BesselPotentialSpace.fourier_toLp_lineDerivCLM (s + 1) v Φ,
      BesselPotentialSpace.fourier_toLp_inclusion (by linarith : s ≤ s + 1 - 1)
        (BesselPotentialSpace.lineDerivCLM (s + 1) v Φ),
      Lp.coeFn_smul (1 / τ : ℂ)
        (𝓕 incΦ.toLp - 𝓕 (freePropagator N s 0 (Pi.single j τ) incΦ).toLp),
      Lp.coeFn_sub (𝓕 incΦ.toLp) (𝓕 (freePropagator N s 0 (Pi.single j τ) incΦ).toLp),
      Lp.coeFn_neg (𝓕 incDer.toLp)] with ξ hinc hprop hder hinc_der hsm_f hsub_f hneg_f
    have hsym_j : driftTransportSymbol N 0 (Pi.single j τ) ξ = 2 * Real.pi * τ * ξ j := by
      simp only [driftTransportSymbol_apply, zero_mul, mul_zero, neg_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp [mul_assoc]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hfp : freePropagator N s 0 (Pi.single j τ) incΦ =
        BesselPotentialSpace.phasePropagator s
          (driftTransportSymbol N 0 (Pi.single j τ)) 1 incΦ := rfl
    have hlhs_ft : (𝓕 (lhs τ).toLp : Lp ℂ 2 volume) ξ =
        ((1 / τ : ℂ) * (1 - Complex.exp (((2 * Real.pi * τ * ξ j : ℝ) : ℂ) * Complex.I)) *
          (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) • (𝓕 Φ.toLp : Lp ℂ 2 volume) ξ := by
      have heq1 : (lhs τ).toLp =
          ((1 / τ : ℂ)) • (incΦ.toLp - (freePropagator N s 0 (Pi.single j τ) incΦ).toLp) := by
        change ((1 / τ : ℝ) • (incΦ - freePropagator N s 0 (Pi.single j τ) incΦ)).toLp = _
        rw [BesselPotentialSpace.toLp_smul, BesselPotentialSpace.toLp_sub,
          ← algebraMap_smul ℂ (1 / τ)]; simp
      rw [heq1]
      change ((Lp.fourierTransformₗᵢ (Space N) ℂ).toLinearEquiv
        (((1 / τ : ℂ)) • (incΦ.toLp - (freePropagator N s 0 (Pi.single j τ) incΦ).toLp))) ξ = _
      rw [map_smul ((Lp.fourierTransformₗᵢ (Space N) ℂ).toLinearEquiv),
        map_sub ((Lp.fourierTransformₗᵢ (Space N) ℂ).toLinearEquiv)]
      change (((1 / τ : ℂ)) • ((𝓕 incΦ.toLp : Lp ℂ 2 volume) -
        (𝓕 (freePropagator N s 0 (Pi.single j τ) incΦ).toLp : Lp ℂ 2 volume))) ξ = _
      rw [hsm_f, Pi.smul_apply, hsub_f, Pi.sub_apply, hfp,
        BesselPotentialSpace.toLp_phasePropagator,
        hprop, TauCeti.phaseSymbol_apply, one_mul, hsym_j, hinc,
        show s - (s + 1) = -1 by ring, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    have hrhs_ft : (𝓕 rhs.toLp : Lp ℂ 2 volume) ξ =
        (-((2 * Real.pi * Complex.I) * (((ξ j * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)))) •
          (𝓕 Φ.toLp : Lp ℂ 2 volume) ξ := by
      have hrhs1 : rhs.toLp = -incDer.toLp := by
        dsimp only [rhs, incDer]; rw [BesselPotentialSpace.toLp_neg]
      rw [hrhs1]
      change ((Lp.fourierTransformₗᵢ (Space N) ℂ).toLinearEquiv (-incDer.toLp)) ξ = _
      rw [map_neg ((Lp.fourierTransformₗᵢ (Space N) ℂ).toLinearEquiv)]
      change (-((𝓕 incDer.toLp : Lp ℂ 2 volume))) ξ = _
      rw [hneg_f, Pi.neg_apply]; dsimp only [incDer]
      rw [hinc_der, show s - (s + 1 - 1) = 0 by ring, zero_div, Real.rpow_zero,
        Complex.ofReal_one, one_smul, hder,
        show inner ℝ ξ v = ξ j by simp [v, EuclideanSpace.inner_single_right], neg_smul]
    rw [hlhs_ft, hrhs_ft, ← sub_smul]; congr 2; dsimp only [g]; push_cast; ring
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun τ ↦ Real.sqrt_sq (norm_nonneg _)

private theorem tendsto_expMulCLM_apply_apply {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {ι : Type*} {l : Filter ι}
    {η : ι → StateSpace N s} {η₀ : StateSpace N s} (hη : Tendsto η l (𝓝 η₀))
    {w : ι → StateSpace N s} {w₀ : StateSpace N s} (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i ↦ expMulCLM N hs (η i) (w i)) l (𝓝 (expMulCLM N hs η₀ w₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc0 : 0 ≤ algebraConst N hs := (pos_algebraConst N hs).le
  have hη_bd : ∀ᶠ i in l, ‖η i‖ ≤ ‖η₀‖ + 1 :=
    ((tendsto_order.mp (continuous_norm.continuousAt.tendsto.comp hη)).2 (‖η₀‖ + 1)
      (by linarith)).mono fun _ hi ↦ le_of_lt hi
  let B : ℝ := 1 + algebraConst N hs * (‖η₀‖ + 1) * Real.exp (|expSeriesConst N hs| * (‖η₀‖ + 1))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hbound : ∀ᶠ i in l,
      ‖expMulCLM N hs (η i) (w i) - expMulCLM N hs η₀ w₀‖ ≤
        B * ‖w i - w₀‖ + ‖expMulCLM N hs (η i) w₀ - expMulCLM N hs η₀ w₀‖ := by
    filter_upwards [hη_bd] with i hi
    rw [show expMulCLM N hs (η i) (w i) - expMulCLM N hs η₀ w₀ =
      expMulCLM N hs (η i) (w i - w₀) +
        (expMulCLM N hs (η i) w₀ - expMulCLM N hs η₀ w₀) by rw [map_sub]; abel]
    calc _ ≤ ‖expMulCLM N hs (η i) (w i - w₀)‖ +
            ‖expMulCLM N hs (η i) w₀ - expMulCLM N hs η₀ w₀‖ := norm_add_le _ _
      _ ≤ (1 + algebraConst N hs * ‖η i‖ * Real.exp (expSeriesConst N hs * ‖η i‖)) *
            ‖w i - w₀‖ + ‖expMulCLM N hs (η i) w₀ - expMulCLM N hs η₀ w₀‖ := by
          gcongr; exact norm_expMulCLM_apply_le hs _ _
      _ ≤ B * ‖w i - w₀‖ + ‖expMulCLM N hs (η i) w₀ - expMulCLM N hs η₀ w₀‖ := by
          dsimp only [B]
          have hexp_le := mul_le_mul (le_abs_self (expSeriesConst N hs)) hi
            (norm_nonneg _) (abs_nonneg _)
          gcongr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul B).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_expMulCLM_apply hs hη w₀))

/-- **Proposition 3.1 (`lemma:main-tool`, eq. (3.1)).**
For `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`),
`\varphi \in H^{2s+1}(\mathbb{R}^N, \mathbb{R})`, and `j \in \{1, \dots, N\}`,
`\lim_{\tau \to 0^+} e^{i \varphi / \tau} e^{-i \tau P_j} e^{-i \varphi / \tau} \psi_0 =
e^{-P_j \varphi} \psi_0` in `H^s(\mathbb{R}^N, \mathbb{C})`. -/
theorem tendsto_conj_momentumPropagator (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (ψ₀ : StateSpace N s) (φ : RealStateSpace N (2 * s + 1)) (j : Fin N) :
    Tendsto
      (fun τ : ℝ ↦
        expMulCLM N hs
          ((1 / τ) • (Complex.I • BesselPotentialSpace.inclusion
            (by linarith [nonneg_of_half_dim_lt hs]) φ.1))
          (freePropagator N s 0 (Pi.single j τ)
            (expMulCLM N hs
              ((-1 / τ) • (Complex.I • BesselPotentialSpace.inclusion
                (by linarith [nonneg_of_half_dim_lt hs]) φ.1))
              ψ₀)))
      (𝓝[>] 0)
      (𝓝 (expMulCLM N hs
        (-BesselPotentialSpace.inclusion (by linarith [nonneg_of_half_dim_lt hs])
          (momentumOp N (2 * s + 1) j φ.1))
        ψ₀)) := by
  have hs0 := nonneg_of_half_dim_lt hs
  let φ_s : StateSpace N s := BesselPotentialSpace.inclusion (by linarith : s ≤ 2 * s + 1) φ.1
  let Φ : StateSpace N (s + 1) :=
    BesselPotentialSpace.inclusion (by linarith : s + 1 ≤ 2 * s + 1) φ.1
  let η : ℝ → StateSpace N s := fun τ ↦
    (1 / τ) • (Complex.I • φ_s) - freePropagator N s 0 (Pi.single j τ) ((1 / τ) • (Complex.I • φ_s))
  let η₀ : StateSpace N s :=
    -BesselPotentialSpace.inclusion (by linarith : s ≤ 2 * s + 1 - 1)
      (momentumOp N (2 * s + 1) j φ.1)
  have hη_lim : Tendsto η (𝓝[>] 0) (𝓝 η₀) := by
    have hI := (tendsto_diffQuot_freePropagator_lineDerivCLM N s Φ j).const_smul Complex.I
    rw [show Complex.I • (-BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
        (BesselPotentialSpace.lineDerivCLM (s + 1) (EuclideanSpace.single j (1 : ℝ)) Φ)) = η₀ by
      dsimp only [η₀, Φ]
      rw [momentumOp_apply, map_smul, smul_neg,
        ← BesselPotentialSpace.inclusion_lineDerivCLM (by linarith : s + 1 ≤ 2 * s + 1)
          (EuclideanSpace.single j (1 : ℝ)) φ.1, BesselPotentialSpace.inclusion_inclusion]] at hI
    refine hI.congr fun τ ↦ ?_; dsimp only [η, φ_s, Φ]
    rw [BesselPotentialSpace.inclusion_inclusion, real_smul_eq_ofReal_smul,
      real_smul_eq_ofReal_smul, smul_sub, smul_sub, smul_smul, smul_smul, mul_comm Complex.I,
      ← smul_smul, ← smul_smul, ← map_smul (freePropagator N s 0 (Pi.single j τ)) Complex.I,
      ← map_smul (freePropagator N s 0 (Pi.single j τ)) ((1 / τ : ℝ) : ℂ)]
  have hw_lim : Tendsto (fun τ : ℝ ↦ freePropagator N s 0 (Pi.single j τ) ψ₀) (𝓝[>] 0) (𝓝 ψ₀) := by
    have hb : Tendsto (fun τ : ℝ ↦ (Pi.single j τ : Fin N → ℝ)) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro k; by_cases hkj : k = j
      · subst hkj
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hid : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0) :=
          (continuous_id (X := ℝ)).continuousAt.tendsto
        simpa only [Pi.single_eq_same, Pi.zero_apply] using hid
      · simp [Pi.single_eq_of_ne hkj]
    have h1 := tendsto_freePropagator_apply N s (tendsto_const_nhds (x := (0 : ℝ))) hb ψ₀
    rwa [freePropagator_zero, ContinuousLinearMap.id_apply] at h1
  refine (tendsto_expMulCLM_apply_apply hs hη_lim hw_lim).congr fun τ ↦ ?_
  change expMulCLM N hs (η τ) (freePropagator N s 0 (Pi.single j τ) ψ₀) =
    expMulCLM N hs ((1 / τ) • (Complex.I • φ_s))
      (freePropagator N s 0 (Pi.single j τ) (expMulCLM N hs ((-1 / τ) • (Complex.I • φ_s)) ψ₀))
  rw [show (-1 / τ) • (Complex.I • φ_s) = -((1 / τ) • (Complex.I • φ_s)) by
    rw [neg_div]; exact neg_smul (1 / τ) (Complex.I • φ_s),
    conj_freePropagator_zero_left_expMulCLM]

/-! ### 3. High-Amplitude Small-Time Limits (Lemma 3.2 & Corollary 3.3) -/

/-- **Lemma 3.2 (`coro:main-tool-bis`, momentum case `j \ge 1`).**
For `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})`, `(\delta_n)_{n \in \mathbb{N}}` with `\delta_n > 0`
and `\delta_n \to 0`, and `(u_n)_{n \in \mathbb{N}} \in \ell^\infty(\mathbb{N}, \mathbb{R})`,
`\lim_{n \to \infty} \|\exp(-i \delta_n (-\Delta + (u_n / \delta_n) P_j))\psi_0 -
\exp(-i u_n P_j)\psi_0\|_{H^s} = 0`. -/
theorem tendsto_linearSmallTimeLimit_momentum (N : ℕ) (s : ℝ) (ψ₀ : StateSpace N s)
    (j : Fin N) {δ u : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hu_bdd : ∃ M : ℝ, ∀ n, |u n| ≤ M) :
    Tendsto (fun n ↦
      ‖freePropagator N s (δ n) (Pi.single j (u n)) ψ₀ -
        freePropagator N s 0 (Pi.single j (u n)) ψ₀‖) atTop (𝓝 0) := by
  have _ := hδ_pos; have _ := hu_bdd
  have hsq : Tendsto (fun n ↦
      ‖freePropagator N s (δ n) (Pi.single j (u n)) ψ₀ -
        freePropagator N s 0 (Pi.single j (u n)) ψ₀‖ ^ 2) atTop (𝓝 0) := by
    let diffSym : ℕ → Space N → ℂ := fun n ξ ↦
      TauCeti.phaseSymbol (driftTransportSymbol N (δ n) (Pi.single j (u n))) 1 ξ -
        TauCeti.phaseSymbol (driftTransportSymbol N 0 (Pi.single j (u n))) 1 ξ
    have hdom_int : Integrable
        (fun ξ : Space N ↦ 4 * ‖(𝓕 ψ₀.toLp : Lp ℂ 2 volume) ξ‖ ^ 2) volume :=
      (((Lp.memLp (𝓕 ψ₀.toLp)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).const_mul 4
        |>.congr (.of_forall fun ξ ↦ by
          change 4 * ‖(𝓕 ψ₀.toLp : Lp ℂ 2 volume) ξ‖ ^ (2 : ℝ) = _; rw [Real.rpow_two]))
    have hconv : Tendsto (fun n ↦
        ∫ ξ : Space N, ‖diffSym n ξ • (𝓕 ψ₀.toLp : Lp ℂ 2 volume) ξ‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n ↦
          ∫ ξ : Space N, ‖diffSym n ξ • (𝓕 ψ₀.toLp : Lp ℂ 2 volume) ξ‖ ^ 2)
          atTop (𝓝 (∫ _ : Space N, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := atTop)
          (fun ξ ↦ 4 * ‖(𝓕 ψ₀.toLp : Lp ℂ 2 volume) ξ‖ ^ 2)
          (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_) hdom_int (.of_forall fun ξ ↦ ?_)
        · exact (((TauCeti.continuous_phaseSymbol
              (driftTransportSymbol N (δ n) (Pi.single j (u n))) 1).sub
            (TauCeti.continuous_phaseSymbol
              (driftTransportSymbol N 0 (Pi.single j (u n))) 1)).aestronglyMeasurable.smul
            (Lp.aestronglyMeasurable (𝓕 ψ₀.toLp))).norm.pow 2
        · filter_upwards with ξ
          rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow]
          have hph : ‖diffSym n ξ‖ ≤ 2 := (norm_sub_le _ _).trans (by
            simp only [TauCeti.phaseSymbol_apply, Complex.norm_exp_ofReal_mul_I]; norm_num)
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq' (by linarith [norm_nonneg (diffSym n ξ)]) hph).trans_eq (by norm_num))
            (sq_nonneg _)
        · have hnorm_eq : ∀ n : ℕ, ‖diffSym n ξ‖ =
              ‖Complex.exp (((-(4 * Real.pi ^ 2 * δ n * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) -
                1‖ := fun n ↦ by
            dsimp only [diffSym]
            rw [TauCeti.phaseSymbol_apply, TauCeti.phaseSymbol_apply, one_mul, one_mul,
              show driftTransportSymbol N (δ n) (Pi.single j (u n)) ξ =
                -(4 * Real.pi ^ 2 * δ n * ‖ξ‖ ^ 2) +
                  driftTransportSymbol N 0 (Pi.single j (u n)) ξ by
                simp only [driftTransportSymbol_apply, zero_mul, mul_zero, neg_zero, zero_add],
              Complex.ofReal_add, add_mul, Complex.exp_add, ← sub_one_mul, norm_mul,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hlim_exp : Tendsto (fun n : ℕ ↦
              ‖Complex.exp (((-(4 * Real.pi ^ 2 * δ n * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) - 1‖)
              atTop (𝓝 0) := by
            simpa only [Function.comp_def, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul,
              Complex.exp_zero, sub_self, norm_zero] using
              ((by fun_prop : Continuous fun r : ℝ ↦
                ‖Complex.exp (((-(4 * Real.pi ^ 2 * r * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) -
                  1‖).tendsto 0).comp hδ_lim
          simp_rw [norm_smul, hnorm_eq]; simpa using ((hlim_exp.mul tendsto_const_nhds).pow 2)
      simpa only [integral_zero] using hdom
    refine hconv.congr fun n ↦ ?_
    rw [norm_bessel_sub_sq_eq_integral_fourier]; refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
        (driftTransportSymbol N (δ n) (Pi.single j (u n))) 1 ψ₀.toLp,
      TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
        (driftTransportSymbol N 0 (Pi.single j (u n))) 1 ψ₀.toLp] with ξ h1 h0
    dsimp only [diffSym]
    rw [show freePropagator N s (δ n) (Pi.single j (u n)) ψ₀ =
        BesselPotentialSpace.phasePropagator s
          (driftTransportSymbol N (δ n) (Pi.single j (u n))) 1 ψ₀ from rfl,
      show freePropagator N s 0 (Pi.single j (u n)) ψ₀ =
        BesselPotentialSpace.phasePropagator s
          (driftTransportSymbol N 0 (Pi.single j (u n))) 1 ψ₀ from rfl,
      BesselPotentialSpace.toLp_phasePropagator,
      BesselPotentialSpace.toLp_phasePropagator, h1, h0, sub_smul]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private theorem eventually_zero_norm_freePropagator_sub_lt
    {N : ℕ} {s : ℝ} {α : Type*} [PseudoMetricSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → StateSpace N s} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ a ∈ K, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖freePropagator N s (δ * τ) 0 (f a) - f a‖ < ε := by
  let g : ℝ × (α × ℝ) → ℝ := fun q ↦ ‖freePropagator N s (q.1 * q.2.2) 0 (f q.2.1) - f q.2.1‖
  have hg : Continuous g :=
    continuous_norm.comp (((continuous_freePropagator_drift N s).comp
      ((continuous_fst.mul (continuous_snd.comp continuous_snd)).prodMk
        (hf.comp (continuous_fst.comp continuous_snd)))).sub
      (hf.comp (continuous_fst.comp continuous_snd)))
  have hcomp :
      IsCompact ((Icc (-1 : ℝ) 1) ×ˢ (K ×ˢ Icc (0 : ℝ) 1) : Set (ℝ × (α × ℝ))) :=
    isCompact_Icc.prod (hK.prod isCompact_Icc)
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hg.continuousOn) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hδ₀)] with δ hδ a ha τ hτ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
  have h1 := hunif (δ, a, τ)
    ⟨⟨by linarith [(lt_min_iff.mp hδ).1, abs_le.mp (lt_min_iff.mp hδ).1.le],
      by linarith [(abs_le.mp (lt_min_iff.mp hδ).1.le).2]⟩, ha, hτ⟩
    (0, a, τ) ⟨⟨by norm_num, by norm_num⟩, ha, hτ⟩
  have hdist : dist (δ, a, τ) (0, a, τ) < δ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, Prod.dist_eq, dist_self, dist_self, max_self,
      max_eq_left (abs_nonneg δ)]
    exact (lt_min_iff.mp hδ).2
  have h0 : g (0, a, τ) = 0 := by
    dsimp only [g]; rw [zero_mul, freePropagator_zero, ContinuousLinearMap.id_apply, sub_self,
      norm_zero]
  have hres := h1 hdist
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hres
  exact hres

private theorem mulState_hermiteMultiSobolev_zero {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (w : StateSpace N s) : mulState N hs (hermiteMultiSobolev N s 0) w = potentialMulOp N s w := by
  have hs0 := nonneg_of_half_dim_lt hs
  have hL2_h : toL2 hs0 (hermiteMultiSobolev N s 0) = (hermiteMultiSchwartz N 0).toLp 2 volume := by
    rw [toL2_apply hs0]
    change ((BesselPotentialSpace.inclusion hs0)
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 (hermiteMultiSchwartz N 0))).toLp = _
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hs0 (hermiteMultiSchwartz N 0),
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  have hrhs (φ) : (potentialMulOp N s w).toDistr φ =
      w.toDistr (SchwartzMap.smulLeftCLM ℂ (hermiteMultiSchwartz N 0) φ) :=
    DFunLike.congr_fun (BesselPotentialSpace.toDistr_smulLeftCLM s (hermiteMultiSchwartz N 0) w) φ
  refine BesselPotentialSpace.ext (DFunLike.ext _ _ fun φ ↦ ?_)
  rw [hrhs, ← toDistr_toL2 hs0 (mulState N hs (hermiteMultiSobolev N s 0) w),
    ← toDistr_toL2 hs0 w, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [toL2_mulState_ae_eq hs (hermiteMultiSobolev N s 0) w,
    (hermiteMultiSchwartz N 0).coeFn_toLp 2 volume] with x hmul hh
  rw [hmul, hL2_h, hh, SchwartzMap.smulLeftCLM_apply_apply
    (hermiteMultiSchwartz N 0).hasTemperateGrowth, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

private theorem norm_expMulCLM_sub_id_sub_mulState_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (φ ψ : StateSpace N s) :
    ‖expMulCLM N hs φ ψ - ψ - mulState N hs φ ψ‖ ≤
      algebraConst N hs ^ 2 * ‖φ‖ ^ 2 *
        Real.exp (max 1 (TemperedDistribution.exists_hasSum_mul_pow
          (E := Space N) (two_mul_gt_finrank hs)).choose * ‖φ‖) * ‖ψ‖ := by
  have hs0 := nonneg_of_half_dim_lt hs
  have hc0 : 0 ≤ algebraConst N hs := (pos_algebraConst N hs).le
  let hex := TemperedDistribution.exists_hasSum_mul_pow (E := Space N) (two_mul_gt_finrank hs)
  let C_ser : ℝ := max 1 hex.choose
  let R := hex.choose * ‖(memSobolev_toL2 hs0 φ).toBesselPotentialSpace‖
  have hR0 : 0 ≤ R := mul_nonneg hex.choose_spec.1 (norm_nonneg _)
  have hsum : Summable fun n : ℕ ↦ ‖((Nat.factorial (n + 2) : ℂ))⁻¹‖ * R ^ n := by
    refine (Real.summable_pow_div_factorial R).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]; gcongr; exact Nat.le_add_right n 2
  obtain ⟨v, hv, hvs, hnorm⟩ := hex.choose_spec.2 (memSobolev_toL2 hs0 φ) hsum
  let rem : StateSpace N s := mulState N hs φ hvs.toBesselPotentialSpace
  have hrem_eq : expMulCLM N hs φ ψ - ψ - mulState N hs φ ψ = mulState N hs rem ψ := by
    refine toL2_injective hs0 (Lp.ext ?_)
    rw [map_sub, map_sub]
    filter_upwards [Lp.coeFn_sub (toL2 hs0 (expMulCLM N hs φ ψ) - toL2 hs0 ψ)
        (toL2 hs0 (mulState N hs φ ψ)),
      Lp.coeFn_sub (toL2 hs0 (expMulCLM N hs φ ψ)) (toL2 hs0 ψ),
      toL2_expMulCLM_ae_eq hs φ ψ, toL2_mulState_ae_eq hs φ ψ,
      toL2_mulState_ae_eq hs rem ψ,
      toL2_mulState_ae_eq hs φ hvs.toBesselPotentialSpace, hv] with x hs1 hs2 hexp hm1 hm2 hm3 hvx
    have hv_bsp : toL2 hs0 hvs.toBesselPotentialSpace = v := by
      refine LinearMap.ker_eq_bot.mp
        (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [toDistr_toL2 hs0 hvs.toBesselPotentialSpace,
        TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hexp, hm1, hm2, hm3, hv_bsp]
    have hseries := (hasSum_nat_add_iff' 2).2
      (NormedSpace.expSeries_div_hasSum_exp ((toL2 hs0 φ : Space N → ℂ) x))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
      ← Complex.exp_eq_exp_ℂ] at hseries
    have hmul_v := hvx.mul_left ((toL2 hs0 φ : Space N → ℂ) x)
    have hterm : (fun n : ℕ ↦ ((toL2 hs0 φ : Space N → ℂ) x) *
        (((Nat.factorial (n + 2) : ℂ))⁻¹ * ((toL2 hs0 φ : Space N → ℂ) x) ^ (n + 1))) =
        fun n : ℕ ↦ ((toL2 hs0 φ : Space N → ℂ) x) ^ (n + 2) / (Nat.factorial (n + 2) : ℂ) := by
      funext n; rw [pow_succ', div_eq_inv_mul]; ring
    rw [hterm] at hmul_v; rw [hmul_v.unique hseries]; ring
  rw [hrem_eq]
  have hR_eq : R = hex.choose * ‖φ‖ := by
    dsimp only [R]; rw [toBesselPotentialSpace_memSobolev_toL2]
  have hR : R ≤ C_ser * ‖φ‖ :=
    hR_eq ▸ mul_le_mul_of_nonneg_right (le_max_right 1 hex.choose) (norm_nonneg φ)
  have hser : (∑' n : ℕ, ‖((Nat.factorial (n + 2) : ℂ))⁻¹‖ * R ^ n) ≤
      Real.exp (C_ser * ‖φ‖) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine hsum.tsum_le_tsum (fun n ↦ ?_) (Real.summable_pow_div_factorial (C_ser * ‖φ‖))
    rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right
      (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n 2)))) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hR n) (by positivity))
  rw [toBesselPotentialSpace_memSobolev_toL2, ← hR_eq] at hnorm
  have hrem_le : ‖rem‖ ≤ algebraConst N hs * ‖φ‖ ^ 2 * Real.exp (C_ser * ‖φ‖) :=
    (norm_mulState_apply_le hs _ _).trans
      ((mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hser (norm_nonneg φ)))
        (by positivity)).trans_eq (by ring))
  exact (norm_mulState_apply_le hs _ _).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem_le hc0) (norm_nonneg _)).trans_eq
      (by ring))

private def expMulPotentialCurve {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (ψ₀ : StateSpace N s) (u t : ℝ) : StateSpace N s :=
  expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀

private theorem continuous_expMulPotentialCurve {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (ψ₀ : StateSpace N s) :
    Continuous (fun p : ℝ × ℝ ↦ expMulPotentialCurve hs ψ₀ p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_expMulCLM_apply hs
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -(((p.2 * p.1 : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))).continuousAt.tendsto ψ₀

private theorem expMulPotentialCurve_volterra {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (ψ₀ : StateSpace N s) (u t : ℝ) :
    expMulPotentialCurve hs ψ₀ u t =
      ψ₀ + ∫ r in (0 : ℝ)..t, (-Complex.I) • ((u : ℂ) •
        potentialMulOp N s (expMulPotentialCurve hs ψ₀ u r)) := by
  let η : StateSpace N s := -((u : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))
  let C_ser : ℝ := max 1 (TemperedDistribution.exists_hasSum_mul_pow
    (E := Space N) (two_mul_gt_finrank hs)).choose
  have hcurve : ∀ r : ℝ, expMulPotentialCurve hs ψ₀ u r = expMulCLM N hs (r • η) ψ₀ := by
    intro r; dsimp only [expMulPotentialCurve, η]
    rw [real_smul_eq_ofReal_smul, smul_neg, smul_smul, smul_smul, Complex.ofReal_mul]
    congr 2; rw [smul_smul]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) t,
      HasDerivAt (expMulPotentialCurve hs ψ₀ u)
        ((-Complex.I) • ((u : ℂ) • potentialMulOp N s (expMulPotentialCurve hs ψ₀ u r))) r := by
    intro r _
    rw [hasDerivAt_iff_tendsto_slope]
    have hval : (-Complex.I) • ((u : ℂ) • potentialMulOp N s (expMulPotentialCurve hs ψ₀ u r)) =
        mulState N hs η (expMulPotentialCurve hs ψ₀ u r) := by
      dsimp only [η]
      rw [map_neg, neg_apply, map_smul, smul_apply, map_smul, smul_apply,
        mulState_hermiteMultiSobolev_zero hs, ← neg_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [hval, tendsto_iff_norm_sub_tendsto_zero]
    let B : ℝ := algebraConst N hs ^ 2 * ‖η‖ ^ 2 *
      Real.exp (|C_ser| * ‖η‖) * ‖expMulPotentialCurve hs ψ₀ u r‖
    have hsub : Continuous (fun x : ℝ ↦ x - r) := by fun_prop
    have hbd : ∀ᶠ x : ℝ in 𝓝[≠] r,
        ‖slope (expMulPotentialCurve hs ψ₀ u) r x -
          mulState N hs η (expMulPotentialCurve hs ψ₀ u r)‖ ≤ B * |x - r| := by
      have hnh : ∀ᶠ x : ℝ in 𝓝[≠] r, |x - r| ≤ 1 := by
        have hc : Tendsto (fun x : ℝ ↦ |x - r|) (𝓝 r) (𝓝 0) := by
          simpa only [Function.comp_def, sub_self, abs_zero] using
            (continuous_abs.comp hsub).tendsto r
        exact ((tendsto_order.mp (hc.mono_left nhdsWithin_le_nhds)).2 1 zero_lt_one).mono
          fun _ hh ↦ hh.le
      filter_upwards [hnh, self_mem_nhdsWithin] with x _ (hxr : x ≠ r)
      let h := x - r
      have hh0 : h ≠ 0 := sub_ne_zero.mpr hxr
      have hstep : expMulPotentialCurve hs ψ₀ u x =
          expMulCLM N hs (h • η) (expMulPotentialCurve hs ψ₀ u r) := by
        rw [(add_sub_cancel r x).symm, hcurve, hcurve, real_smul_eq_ofReal_smul, Complex.ofReal_add,
          add_smul, add_comm ((r : ℂ) • η), expMulCLM_add, ContinuousLinearMap.comp_apply,
          ← real_smul_eq_ofReal_smul, ← real_smul_eq_ofReal_smul]
      have hsl : slope (expMulPotentialCurve hs ψ₀ u) r x -
          mulState N hs η (expMulPotentialCurve hs ψ₀ u r) =
          h⁻¹ • (expMulCLM N hs (h • η) (expMulPotentialCurve hs ψ₀ u r) -
            expMulPotentialCurve hs ψ₀ u r -
            mulState N hs (h • η) (expMulPotentialCurve hs ψ₀ u r)) := by
        change (x - r)⁻¹ • (expMulPotentialCurve hs ψ₀ u x - expMulPotentialCurve hs ψ₀ u r) -
          mulState N hs η (expMulPotentialCurve hs ψ₀ u r) = _
        have hinv : mulState N hs η (expMulPotentialCurve hs ψ₀ u r) =
            (x - r)⁻¹ • ((x - r) • mulState N hs η (expMulPotentialCurve hs ψ₀ u r)) :=
          (inv_smul_smul₀ hh0 _).symm
        dsimp only [h] at hstep ⊢
        rw [hstep, hinv, real_smul_eq_ofReal_smul (x - r)⁻¹ _,
          real_smul_eq_ofReal_smul (x - r)⁻¹ _, ← smul_sub (Complex.ofReal (x - r)⁻¹)]
        congr 2; rw [real_smul_eq_ofReal_smul (x - r) η, real_smul_eq_ofReal_smul, map_smul,
          smul_apply]
      rw [hsl, real_smul_eq_ofReal_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      have hrem := norm_expMulCLM_sub_id_sub_mulState_le hs (h • η) (expMulPotentialCurve hs ψ₀ u r)
      have hexp_le : C_ser * (|h| * ‖η‖) ≤ |C_ser| * ‖η‖ :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg η]) (abs_nonneg _))
      have hc0 : 0 ≤ algebraConst N hs := (pos_algebraConst N hs).le
      calc |h|⁻¹ * ‖expMulCLM N hs (h • η) (expMulPotentialCurve hs ψ₀ u r) -
              expMulPotentialCurve hs ψ₀ u r -
              mulState N hs (h • η) (expMulPotentialCurve hs ψ₀ u r)‖
          ≤ |h|⁻¹ * (algebraConst N hs ^ 2 * ‖h • η‖ ^ 2 * Real.exp (C_ser * ‖h • η‖) *
              ‖expMulPotentialCurve hs ψ₀ u r‖) := mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = |h|⁻¹ * (algebraConst N hs ^ 2 * (|h| * ‖η‖) ^ 2 * Real.exp (C_ser * (|h| * ‖η‖)) *
              ‖expMulPotentialCurve hs ψ₀ u r‖) := by
            rw [real_smul_eq_ofReal_smul (r := h), norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |h|⁻¹ * (algebraConst N hs ^ 2 * (|h| * ‖η‖) ^ 2 * Real.exp (|C_ser| * ‖η‖) *
              ‖expMulPotentialCurve hs ψ₀ u r‖) := by gcongr
        _ = B * |x - r| := by
            dsimp only [B, h]; have habs : |x - r| ≠ 0 := abs_ne_zero.mpr hh0; field_simp
    have hlim0 : Tendsto (fun x : ℝ ↦ B * |x - r|) (𝓝[≠] r) (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ ↦ B * |x - r|) (𝓝 r) (𝓝 (B * |r - r|)) :=
        (continuous_const.mul (continuous_abs.comp hsub)).tendsto r
      rw [sub_self, abs_zero, mul_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbd hlim0
  have hint : IntervalIntegrable
      (fun r ↦ (-Complex.I) • ((u : ℂ) • potentialMulOp N s (expMulPotentialCurve hs ψ₀ u r)))
      volume 0 t :=
    ((((potentialMulOp N s).continuous.comp ((continuous_expMulPotentialCurve hs ψ₀).comp
      (continuous_const.prodMk continuous_id))).const_smul (u : ℂ)).const_smul
      (-Complex.I)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [expMulPotentialCurve]

private theorem linearPotentialPropagator_rescaled_duhamel (N : ℕ) (s : ℝ)
    (ψ₀ : StateSpace N s) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ =
      freePropagator N s (δ * t) 0 ψ₀ +
        ∫ r in (0 : ℝ)..t, (-Complex.I) • freePropagator N s (δ * (t - r)) 0
          ((u : ℂ) • potentialMulOp N s
            (linearPotentialPropagator N s (u / δ) (δ * r) ψ₀)) := by
  rw [linearPotentialPropagator_duhamel N s (u / δ) ψ₀ (mul_nonneg hδ.le ht)]
  congr 1
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun τ ↦ (-Complex.I) • freePropagator N s (δ * t - τ) 0
      ((u / δ) • potentialMulOp N s (linearPotentialPropagator N s (u / δ) τ ψ₀)))
    δ (a := 0) (b := t)
  rw [mul_zero] at hsub; rw [← hsub, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [real_smul_eq_ofReal_smul (u / δ), ← IsScalarTower.algebraMap_smul ℂ δ, map_smul, map_smul,
    show δ * t - δ * r = δ * (t - r) by ring]
  refine BesselPotentialSpace.ext (DFunLike.ext _ _ fun g ↦ ?_)
  simp only [BesselPotentialSpace.toDistr_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; congr 1
  change (δ : ℂ) * (-Complex.I) * ((u / δ : ℝ) : ℂ) = (-Complex.I) * (u : ℂ)
  rw [Complex.ofReal_div, mul_comm (δ : ℂ) (-Complex.I), mul_assoc,
    mul_div_cancel₀ (u : ℂ) (Complex.ofReal_ne_zero.mpr hδ.ne')]

private theorem norm_linearPotentialPropagator_sub_expMul_le {N : ℕ} {s : ℝ}
    (hs : (N : ℝ) / 2 < s) (ψ₀ : StateSpace N s) {M δ u η : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hu : |u| ≤ M) (hη : 0 ≤ η)
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ‖freePropagator N s (δ * τ) 0 ψ₀ - ψ₀‖ ≤ η)
    (h1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖freePropagator N s (δ * τ) 0
          ((u : ℂ) • potentialMulOp N s (expMulPotentialCurve hs ψ₀ u r)) -
        (u : ℂ) • potentialMulOp N s (expMulPotentialCurve hs ψ₀ u r)‖ ≤ η)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ -
      expMulPotentialCurve hs ψ₀ u t‖ ≤
      2 * η * Real.exp (M * ‖potentialMulOp N s‖) := by
  let φ : ℝ → StateSpace N s := fun r ↦ linearPotentialPropagator N s (u / δ) (δ * r) ψ₀
  let w : ℝ → StateSpace N s := fun r ↦ expMulPotentialCurve hs ψ₀ u r
  let L : ℝ := M * ‖potentialMulOp N s‖
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_linearPotentialPropagator_apply N s (u / δ) ψ₀).comp
      (continuous_const.mul continuous_id).continuousOn fun r hr ↦ mul_nonneg hδ.le hr.1
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    ((continuous_expMulPotentialCurve hs ψ₀).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hdiff_cont : ContinuousOn (fun r ↦ ‖φ r - w r‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn (hφ_cont.sub hw_cont)
  have hgron : ∀ r ∈ Icc (0 : ℝ) 1, ‖φ r - w r‖ ≤ 2 * η + L * ∫ τ in (0 : ℝ)..r, ‖φ τ - w τ‖ := by
    intro r hr
    have hprop_cont : ∀ {ψ : ℝ → StateSpace N s}, ContinuousOn ψ (Icc 0 1) →
        ContinuousOn (fun τ ↦
          freePropagator N s (δ * (r - τ)) 0 ((u : ℂ) • potentialMulOp N s (ψ τ))) (Icc 0 r) :=
      fun hψ ↦ (continuous_freePropagator_drift N s).comp_continuousOn
        ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.prodMk
          (((potentialMulOp N s).continuous.const_smul (u : ℂ)).comp_continuousOn
            (hψ.mono (Icc_subset_Icc_right hr.2))))
    dsimp only [φ, w]
    rw [linearPotentialPropagator_rescaled_duhamel N s ψ₀ hδ u hr.1,
      expMulPotentialCurve_volterra hs ψ₀ u r]
    let f1 : ℝ → StateSpace N s := fun τ ↦
      (-Complex.I) • freePropagator N s (δ * (r - τ)) 0 ((u : ℂ) • potentialMulOp N s (φ τ))
    let f2 : ℝ → StateSpace N s := fun τ ↦ (-Complex.I) • ((u : ℂ) • potentialMulOp N s (w τ))
    let g1 : ℝ → StateSpace N s := fun τ ↦
      (-Complex.I) • (freePropagator N s (δ * (r - τ)) 0 ((u : ℂ) • potentialMulOp N s (w τ)) -
        (u : ℂ) • potentialMulOp N s (w τ))
    let g2 : ℝ → StateSpace N s := fun τ ↦
      (-Complex.I) • freePropagator N s (δ * (r - τ)) 0
        ((u : ℂ) • potentialMulOp N s (φ τ - w τ))
    have hw_mul_cont : Continuous fun τ : ℝ ↦ (u : ℂ) • potentialMulOp N s (w τ) :=
      ((potentialMulOp N s).continuous.comp ((continuous_expMulPotentialCurve hs ψ₀).comp
        (continuous_const.prodMk continuous_id))).const_smul (u : ℂ)
    have hf1 : IntervalIntegrable f1 volume 0 r :=
      ((hprop_cont hφ_cont).const_smul (-Complex.I)).intervalIntegrable_of_Icc hr.1
    have hf2 : IntervalIntegrable f2 volume 0 r :=
      (hw_mul_cont.const_smul (-Complex.I)).intervalIntegrable 0 r
    have hg1 : IntervalIntegrable g1 volume 0 r :=
      (((hprop_cont hw_cont).sub hw_mul_cont.continuousOn).const_smul
        (-Complex.I)).intervalIntegrable_of_Icc hr.1
    have hg2 : IntervalIntegrable g2 volume 0 r :=
      ((hprop_cont (hφ_cont.sub hw_cont)).const_smul (-Complex.I)).intervalIntegrable_of_Icc hr.1
    have hsplit : (freePropagator N s (δ * r) 0 ψ₀ + ∫ τ in (0 : ℝ)..r, f1 τ) -
        (ψ₀ + ∫ τ in (0 : ℝ)..r, f2 τ) =
        (freePropagator N s (δ * r) 0 ψ₀ - ψ₀) +
          (∫ τ in (0 : ℝ)..r, g1 τ) + (∫ τ in (0 : ℝ)..r, g2 τ) := by
      have hpt : ∀ τ : ℝ, f1 τ - f2 τ = g1 τ + g2 τ := fun τ ↦ by
        dsimp only [f1, f2, g1, g2]; rw [← smul_sub, ← smul_add]; congr 1
        rw [map_sub (potentialMulOp N s), smul_sub, map_sub (freePropagator N s (δ * (r - τ)) 0)]
        abel
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub hf1 hf2,
        intervalIntegral.integral_congr fun τ _ ↦ hpt τ,
        intervalIntegral.integral_add hg1 hg2, add_assoc]
    rw [hsplit]
    have hg1_bd : ‖∫ τ in (0 : ℝ)..r, g1 τ‖ ≤ η :=
      (intervalIntegral.norm_integral_le_integral_norm hr.1).trans <|
        (intervalIntegral.integral_mono_on hr.1 hg1.norm
          (intervalIntegrable_const (μ := volume)) fun τ hτ ↦ by
          dsimp only [g1]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
          exact h1 τ ⟨hτ.1, hτ.2.trans hr.2⟩ (r - τ)
            ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, hr.2]⟩).trans_eq (by simp) |>.trans
          ((mul_le_mul_of_nonneg_right hr.2 hη).trans_eq (one_mul η))
    have hg2_bd : ‖∫ τ in (0 : ℝ)..r, g2 τ‖ ≤ L * ∫ τ in (0 : ℝ)..r, ‖φ τ - w τ‖ :=
      (intervalIntegral.norm_integral_le_integral_norm hr.1).trans <|
        (intervalIntegral.integral_mono_on hr.1 hg2.norm
          (((hdiff_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
            hr.1).const_mul L) fun τ _ ↦ by
          dsimp only [g2, L]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
            norm_freePropagator_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
          gcongr; exact (potentialMulOp N s).le_opNorm _).trans_eq
          (intervalIntegral.integral_const_mul _ _)
    calc _ ≤ ‖freePropagator N s (δ * r) 0 ψ₀ - ψ₀‖ + ‖∫ τ in (0 : ℝ)..r, g1 τ‖ +
            ‖∫ τ in (0 : ℝ)..r, g2 τ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ η + η + L * ∫ τ in (0 : ℝ)..r, ‖φ τ - w τ‖ :=
          add_le_add (add_le_add (h0 r hr) hg1_bd) hg2_bd
      _ = 2 * η + L * ∫ τ in (0 : ℝ)..r, ‖φ τ - w τ‖ := by ring
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hdiff_cont hL0 hgron t ht
  rw [sub_zero] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hL0 ht.2)) (by positivity))

private theorem eventually_zero_norm_linearPotentialPropagator_sub_expMul_lt
    {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (ψ₀ : StateSpace N s)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0, 0 < δ → ∀ u : ℝ, |u| ≤ M → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖linearPotentialPropagator N s (u / δ) (δ * t) ψ₀ -
        expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖ <
        ε := by
  let C : ℝ := 2 * Real.exp (M * ‖potentialMulOp N s‖) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hev0 := eventually_zero_norm_freePropagator_sub_lt (N := N) (s := s)
    (isCompact_univ : IsCompact (Set.univ : Set Unit))
    (continuous_const : Continuous (fun _ : Unit ↦ ψ₀)) (div_pos hε hC)
  have hev1 := eventually_zero_norm_freePropagator_sub_lt (N := N) (s := s)
    (K := Icc (-M) M ×ˢ Icc (0 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc)
    ((Complex.continuous_ofReal.comp continuous_fst).smul
      ((potentialMulOp N s).continuous.comp (continuous_expMulPotentialCurve hs ψ₀)))
    (div_pos hε hC)
  filter_upwards [hev0, hev1] with δ hδ0 hδ1 hδ_pos u hu t ht
  refine (norm_linearPotentialPropagator_sub_expMul_le hs ψ₀ hM hδ_pos hu (div_pos hε hC).le
    (fun τ hτ ↦ (hδ0 () (mem_univ ()) τ hτ).le)
    (fun r hr τ hτ ↦ (hδ1 (u, r) ⟨abs_le.mp hu, hr⟩ τ hτ).le) ht).trans_lt ?_
  dsimp only [C]; rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (M * ‖potentialMulOp N s‖)]

/-- **Lemma 3.2 (`coro:main-tool-bis`, potential case `j = 0`).**
For `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`), `\delta_n > 0` with `\delta_n \to 0`,
and `(u_n) \in \ell^\infty(\mathbb{N}, \mathbb{R})`,
`\lim_{n \to \infty} \|\exp(-i \delta_n (-\Delta + (u_n / \delta_n) h_{\vec{0}}))\psi_0 -
\exp(-i u_n h_{\vec{0}})\psi_0\|_{H^s} = 0`. -/
theorem tendsto_linearSmallTimeLimit_potential (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (ψ₀ : StateSpace N s) {δ u : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) (hu_bdd : ∃ M : ℝ, ∀ n, |u n| ≤ M) :
    Tendsto (fun n ↦ ‖linearPotentialPropagator N s (u n / δ n) (δ n) ψ₀ -
      expMulCLM N hs (-((u n : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖)
      atTop (𝓝 0) := by
  obtain ⟨M₀, hu_bdd'⟩ := hu_bdd; rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hδ_lim.eventually (eventually_zero_norm_linearPotentialPropagator_sub_expMul_lt
    hs ψ₀ (le_max_left 0 M₀) hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  simpa only [mul_one, one_mul] using
    hn (hδ_pos n) (u n) ((hu_bdd' n).trans (le_max_right 0 M₀)) 1 ⟨zero_le_one, le_rfl⟩

/-- **Corollary 3.3 (`nuovo1`, unsquared norm).** For `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})`
(`s > N/2`) and `u \in \mathbb{R}`, `\lim_{\tau \to 0^+} \sup_{t \in (0, 1)} \|\exp(-i \tau t
(-\Delta + (u / \tau) h_{\vec{0}}))\psi_0 - \exp(-i t u h_{\vec{0}})\psi_0\|_{H^s} = 0`. -/
theorem tendsto_sup_norm_linearPotentialSmallTimeLimit (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (ψ₀ : StateSpace N s) (u : ℝ) :
    Tendsto (fun τ : ℝ ↦ sSup ((fun t : ℝ ↦ ‖linearPotentialPropagator N s (u / τ) (τ * t) ψ₀ -
      expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖) ''
      Ioo (0 : ℝ) 1)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
    (eventually_zero_norm_linearPotentialPropagator_sub_expMul_lt hs ψ₀ (abs_nonneg u)
      (half_pos hε)), self_mem_nhdsWithin] with τ hτ (hτ_pos : 0 < τ)
  let d : ℝ → ℝ := fun t ↦ ‖linearPotentialPropagator N s (u / τ) (τ * t) ψ₀ -
    expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; positivity))]
  have hle : sSup (d '' Ioo (0 : ℝ) 1) ≤ ε / 2 :=
    csSup_le ⟨d (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩ <|
      Set.forall_mem_image.mpr fun t ht ↦ (hτ hτ_pos u le_rfl t ⟨ht.1.le, ht.2.le⟩).le
  linarith

/-- **Corollary 3.3 (`nuovo1`, eq. (3.11)).** For `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})`
(`s > N/2`) and `u \in \mathbb{R}`, `\lim_{\tau \to 0^+} \sup_{t \in (0, 1)} \|\exp(-i \tau t
(-\Delta + (u / \tau) h_{\vec{0}}))\psi_0 - \exp(-i t u h_{\vec{0}})\psi_0\|_{H^s}^2 = 0`. -/
theorem tendsto_sup_linearPotentialSmallTimeLimit (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (ψ₀ : StateSpace N s) (u : ℝ) :
    Tendsto (fun τ : ℝ ↦ sSup ((fun t : ℝ ↦ ‖linearPotentialPropagator N s (u / τ) (τ * t) ψ₀ -
      expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖ ^ 2) ''
      Ioo (0 : ℝ) 1)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun τ ↦ Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; positivity))
    ?_ (by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
      (tendsto_sup_norm_linearPotentialSmallTimeLimit N hs ψ₀ u).pow 2)
  filter_upwards [self_mem_nhdsWithin] with τ (hτ_pos : 0 < τ)
  let d : ℝ → ℝ := fun t ↦ ‖linearPotentialPropagator N s (u / τ) (τ * t) ψ₀ -
    expMulCLM N hs (-(((t * u : ℝ) : ℂ) • (Complex.I • hermiteMultiSobolev N s 0))) ψ₀‖
  have hcont_on : ContinuousOn d (Icc 0 1) := continuous_norm.comp_continuousOn <|
    ((continuousOn_linearPotentialPropagator_apply N s (u / τ) ψ₀).comp
      ((continuous_const (y := τ)).mul continuous_id).continuousOn
      (fun (_ : ℝ) (ht : _ ∈ Icc 0 1) ↦ mul_nonneg hτ_pos.le ht.1)).sub
      (((continuous_expMulPotentialCurve hs ψ₀).comp
        (continuous_const.prodMk continuous_id)).continuousOn)
  have hbdd : BddAbove (d '' Ioo (0 : ℝ) 1) :=
    (isCompact_Icc.bddAbove_image hcont_on).mono (Set.image_mono Ioo_subset_Icc_self)
  refine csSup_le ⟨d (1 / 2) ^ 2, ⟨1 / 2, by norm_num, rfl⟩⟩ <| Set.forall_mem_image.mpr
    fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (le_csSup hbdd ⟨t, ht, rfl⟩) 2

end Papers.arxiv_2307_15819
