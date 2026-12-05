module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2305_09902.Smoothing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Smoothing Limits, Crossover Thresholds, and Airy–Bairy SNB Comparison

Formalization of Section 5.2, Lemma 7, `α₀`/`α₁` crossover
regimes, quadratic SNB comparison, and Section 1.3 of Budd and
Kuske (`arXiv:2305.09902v1`), proving the `α → 0⁺` and `α → ∞` tipping limits, the strict
sandwich `μ_TP(∞) < μ_TP(α) < μ_TP(0)`, and the exact Airy–Bairy Riccati blow-up comparison.

## Main declarations

* `Papers.arxiv_2305_09902.tendsto_tippingTime_zero_unforced`,
  `Papers.arxiv_2305_09902.tendsto_tippingMu_zero_unforced`,
  `Papers.arxiv_2305_09902.nonSmoothTippingMu_lt_apr1_bound`,
  `Papers.arxiv_2305_09902.apr1_limit_counterexample`: repaired Lemma 7(i)
  continuity limit `μ_TP(α) → nonSmoothTippingMu` as `α → 0⁺` and counterexample to the
  asymptotic equality `μ_TP(0) = -ε log(2K/ε)/2`.
* `Papers.arxiv_2305_09902.tendsto_tippingMu_atTop`,
  `Papers.arxiv_2305_09902.tippingMu_mem_Ioo`: Lemma 7(ii)–(iii) large-smoothing
  limit `-√(1 + 2 ε K)` and strict sandwich `μ_TP(∞) < μ_TP(α) < μ_TP(0)`.
* `Papers.arxiv_2305_09902.snb_lt_apr1_iff`,
  `Papers.arxiv_2305_09902.alpha0_threshold_counterexample`: Section 5.2 crossover equivalence
  and `α₀` threshold counterexample (`c₀ > 1`).
* `Papers.arxiv_2305_09902.snbAirySol`, `Papers.arxiv_2305_09902.snbAiryBlowupTime`,
  `Papers.arxiv_2305_09902.snbExactSol`, `Papers.arxiv_2305_09902.snbExactBlowupTime`,
  `Papers.arxiv_2305_09902.smoothedSol_lt_snbExactSol`,
  `Papers.arxiv_2305_09902.exists_snbExact_tipping_lt_tippingTime`: exact Airy and Airy–Bairy
  Riccati solutions to the SNB equation `\label{SNBS2}`, finite-time blow-up at
  `μ = -c₀ α^{1/3} ε^{2/3}`, and delayed tipping `x(t) < y(t)`.

## Source correspondence

* `final1D.tex`, Section 5.2, Lemma 7, `α₀`/`α₁` crossover
  regimes, quadratic comparison `\label{SNBS2}`, and Section 1.3.

## Formalization notes

* `final1D.tex`, Lemma 7(i): `μ_TP(α)` converges as `α → 0⁺` to the exact
  non-smooth tipping value `nonSmoothTippingMu 1 ε 0 0 0 K`, which satisfies
  `nonSmoothTippingMu 1 ε 0 0 0 K < -(ε / 2) * Real.log (2 * K / ε)` for all `ε > 0, K > 0`
  (`apr1_limit_counterexample`).
* `final1D.tex`, Section 5.2 (`α₀` crossover): `c₀ α^{1/3} ε^{2/3} < ε log(2K/ε)/2` holds iff
  `α < ε (log(2K/ε)/2)^3 / c₀^3`, missing the `1 / c₀^3` factor
  (`alpha0_threshold_counterexample`).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

private lemma continuous_driftParam' (μ₀ ε : ℝ) : Continuous (driftParam μ₀ ε) := by
  rw [driftParam_def]; fun_prop

private lemma hasDerivAt_exp_shift (c x₀ s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * (r - x₀))) (c * Real.exp (c * (s - x₀))) s := by
  have hlin : HasDerivAt (fun r ↦ c * (r - x₀)) c s :=
    (((hasDerivAt_id s).sub_const x₀).const_mul c).congr_deriv (by ring)
  exact hlin.exp.congr_deriv (by ring)

private lemma hasDerivAt_exp_mul (c s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s := by
  simpa using hasDerivAt_exp_shift c 0 s

private lemma deriv_eq_zero_of_eq_on_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hz : ∀ s ∈ Ioo a b, f s = 0) :
    ∀ s ∈ Ioo a b, f' s = 0 := fun s hs ↦ by
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 s] f := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr; exact (hz r hr).symm
  exact ((hd s hs).congr_of_eventuallyEq hev).unique (hasDerivAt_const s (0 : ℝ))

private lemma eq_zero_of_sub_hasDerivAt_ge {t : ℝ} (ht : 0 ≤ t) {φ₁ φ₂ φ₁' φ₂' : ℝ → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 t)) (hφ₂ : ContinuousOn φ₂ (Icc 0 t))
    (hφ₁' : ∀ s ∈ Ioo 0 t, HasDerivAt φ₁ (φ₁' s) s)
    (hφ₂' : ∀ s ∈ Ioo 0 t, HasDerivAt φ₂ (φ₂' s) s)
    (hle : ∀ s ∈ Icc 0 t, φ₁ s ≤ φ₂ s)
    (hdiff : ∀ s ∈ Ioo 0 t, -2 * (φ₂ s - φ₁ s) ≤ φ₂' s - φ₁' s)
    (ht_eq : φ₁ t = φ₂ t) :
    ∀ s ∈ Ioo 0 t, φ₁ s = φ₂ s ∧ φ₂' s - φ₁' s = 0 := by
  let g : ℝ → ℝ := fun s ↦ φ₂ s - φ₁ s
  let h : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * g s
  have hh_cont : ContinuousOn h (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul (hφ₂.sub hφ₁)
  have hh_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt h
      (Real.exp (2 * s) * (2 * g s + (φ₂' s - φ₁' s))) s := fun s hs ↦ by
    have hg := (hφ₂' s hs).sub (hφ₁' s hs)
    exact ((hasDerivAt_exp_mul 2 s).mul hg).congr_deriv (by simp only [g, Pi.sub_apply]; ring)
  have hh_mono : MonotoneOn h (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hh_cont
      (fun s hs ↦ (hh_deriv s (by simpa [interior_Icc] using hs)).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Ioo 0 t := by simpa [interior_Icc] using hs
        rw [(hh_deriv s hs').deriv]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hdiff s hs']))
  have hg_zero : ∀ s ∈ Ioo 0 t, g s = 0 := fun s hs ↦ by
    have hle_t : h s ≤ h t := hh_mono (Ioo_subset_Icc_self hs) ⟨ht, le_rfl⟩ hs.2.le
    have hht : h t = 0 := by simp [h, g, ht_eq]
    have hnn : 0 ≤ h s :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hle s (Ioo_subset_Icc_self hs)))
    have hhs : h s = 0 := le_antisymm (hht ▸ hle_t) hnn
    exact (mul_eq_zero.mp hhs).resolve_left (Real.exp_ne_zero _)
  intro s hs
  refine ⟨(sub_eq_zero.mp (hg_zero s hs)).symm, ?_⟩
  exact deriv_eq_zero_of_eq_on_Ioo (fun r hr ↦ (hφ₂' r hr).sub (hφ₁' r hr)) hg_zero s hs

private lemma hasDerivAt_oscForcing (A ω t : ℝ) :
    HasDerivAt (oscForcing A ω) (-A * ω * Real.sin (ω * t)) t := by
  rw [oscForcing_def]
  have hlin : HasDerivAt (fun r ↦ ω * r) ω t :=
    ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)
  exact (((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul A).congr_deriv (by ring)

private lemma not_forall_Ioo_driftParam_eq_oscForcing {μ₀ ε A ω t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ¬ ∀ s ∈ Ioo 0 t, driftParam μ₀ ε s = oscForcing A ω s := by
  intro h
  have h1 : ∀ s ∈ Ioo 0 t, -ε = -A * ω * Real.sin (ω * s) := fun s hs ↦ by
    have h0 := deriv_eq_zero_of_eq_on_Ioo
      (fun r _ ↦ (hasDerivAt_driftParam μ₀ ε r).sub (hasDerivAt_oscForcing A ω r))
      (fun r hr ↦ sub_eq_zero.mpr (h r hr)) s hs
    linarith
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr ht
  by_cases hω : ω = 0
  · have hs1 := h1 s hs; simp [hω] at hs1; linarith
  · have h2 : ∀ r ∈ Ioo 0 t, A * Real.cos (ω * r) = 0 := fun r hr ↦ by
      have h0 := deriv_eq_zero_of_eq_on_Ioo (f := fun u ↦ -ε - (-A * ω * Real.sin (ω * u)))
        (f' := fun u ↦ A * ω ^ 2 * Real.cos (ω * u))
        (fun u _ ↦ by
          have hlin : HasDerivAt (fun v ↦ ω * v) ω u := by simpa using (hasDerivAt_id u).const_mul ω
          have hsin := ((Real.hasDerivAt_sin (ω * u)).comp u hlin).const_mul (-A * ω)
          exact ((hasDerivAt_const u (-ε)).sub hsin).congr_deriv (by ring))
        (fun u hu ↦ sub_eq_zero.mpr (h1 u hu)) r hr
      rw [show A * ω ^ 2 * Real.cos (ω * r) = ω ^ 2 * (A * Real.cos (ω * r)) by ring,
        mul_eq_zero] at h0
      exact h0.resolve_left (pow_ne_zero 2 hω)
    have h0 := deriv_eq_zero_of_eq_on_Ioo (fun r _ ↦ hasDerivAt_driftParam μ₀ ε r)
      (fun r hr ↦ by rw [h r hr, oscForcing_apply, h2 r hr]) s hs
    linarith

/-! ### 3. Lemma 7: Unforced Slow Drift Limits and Sandwich -/

/-- **Repaired Lemma 7(i) (`\label{apr1}`, `final1D.tex:991`)**: for unforced slow drift (`A = 0`,
`ε > 0`, `x₀ < K`), `tippingTime` converges as `α → 0⁺` to `nonSmoothTippingTime`. -/
theorem tendsto_tippingTime_zero_unforced (μ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (ω x₀ : ℝ)
    {K : ℝ} (hK : 0 < K) (hx₀ : x₀ < K) :
    Tendsto (fun α ↦ tippingTime α μ₀ ε 0 ω x₀ K) (𝓝[>] 0)
      (𝓝 (nonSmoothTippingTime μ₀ ε 0 ω x₀ K)) := by
  rw [nonSmoothTippingTime_def]
  exact (tendsto_tippingTime_nhdsWithin le_rfl hε hx₀
    (isTippingAt_tippingTime_unforced (μ₀ := μ₀) (ω := ω)
      (le_rfl : (0 : ℝ) ≤ 0) hε hK hx₀).1).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).le)

/-- **Repaired Lemma 7(i) (`\label{apr1}`, `final1D.tex:991`)**: `tippingMu` converges as
`α → 0⁺` to `nonSmoothTippingMu`. -/
theorem tendsto_tippingMu_zero_unforced (μ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (ω x₀ : ℝ)
    {K : ℝ} (hK : 0 < K) (hx₀ : x₀ < K) :
    Tendsto (fun α ↦ tippingMu α μ₀ ε 0 ω x₀ K) (𝓝[>] 0)
      (𝓝 (nonSmoothTippingMu μ₀ ε 0 ω x₀ K)) := by
  have ht := tendsto_tippingTime_zero_unforced μ₀ hε ω x₀ hK hx₀
  have hfn : (fun α ↦ tippingMu α μ₀ ε 0 ω x₀ K) =
      fun α ↦ μ₀ - ε * tippingTime α μ₀ ε 0 ω x₀ K := by ext α; rw [tippingMu_def]
  rw [hfn, nonSmoothTippingMu_def]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)

/-- **Exact bound for `\label{apr1}`**: for EVERY `ε > 0` and `K > 0`, the unforced non-smooth
tipping parameter from `μ₀ = 1, x₀ = 0` satisfies
`nonSmoothTippingMu 1 ε 0 0 0 K < -(ε / 2) * Real.log (2 * K / ε)`. -/
theorem nonSmoothTippingMu_lt_apr1_bound {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) :
    nonSmoothTippingMu 1 ε 0 0 0 K < -(ε / 2) * Real.log (2 * K / ε) := by
  let x := nonSmoothSol 1 ε 0 0 0
  let xneg : ℝ → ℝ := fun t ↦ (1 / 2 + ε / 4) * Real.exp (-2 * t) - (1 - ε * t) / 2 - ε / 4
  have hxneg_0 : xneg 0 = 0 := by simp [xneg]
  have hxneg_d : ∀ t : ℝ, HasDerivAt xneg (-2 * xneg t - (1 - ε * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun r ↦ (1 - ε * r) / 2) (-ε / 2) t := by
      simpa using (((hasDerivAt_id t).const_mul ε).const_sub 1).div_const 2
    refine (((hasDerivAt_exp_mul (-2) t).const_mul (1 / 2 + ε / 4)).sub hlin).sub_const
      (ε / 4) |>.congr_deriv ?_
    simp only [xneg]; ring
  have hxneg_deriv_inc : StrictMono (deriv xneg) := by
    have hd_eq : ∀ r, deriv xneg r = -(1 + ε / 2) * Real.exp (-2 * r) + ε / 2 := fun r ↦ by
      rw [(hxneg_d r).deriv]; simp only [xneg]; ring
    intro a b hab; rw [hd_eq a, hd_eq b]
    have hexp : Real.exp (-2 * b) < Real.exp (-2 * a) := Real.exp_lt_exp.mpr (by linarith)
    nlinarith
  have hxneg_convex_lt : ∀ a b t : ℝ, a < t → t < b → xneg a ≤ 0 → xneg b ≤ 0 → xneg t < 0 := by
    intro a b t hat htb ha hb; by_contra! hnn
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_deriv_eq_slope xneg hat
      (fun r _ ↦ (hxneg_d r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hxneg_d r).differentiableAt.differentiableWithinAt)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_deriv_eq_slope xneg htb
      (fun r _ ↦ (hxneg_d r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hxneg_d r).differentiableAt.differentiableWithinAt)
    have h1 : 0 ≤ deriv xneg c₁ := by rw [hc₁_eq]; exact div_nonneg (by linarith) (by linarith)
    have h2 : deriv xneg c₂ ≤ 0 := by
      rw [hc₂_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith [hxneg_deriv_inc (hc₁.2.trans hc₂.1)]
  have hxneg_invε : xneg (1 / ε) < 0 := by
    have hev : xneg (1 / ε) = (ε / 4) * ((2 / ε + 1) * Real.exp (-(2 / ε)) - 1) := by
      simp only [xneg]; field_simp [hε.ne']; ring
    rw [hev]
    have hexp_lt : 2 / ε + 1 < Real.exp (2 / ε) :=
      Real.add_one_lt_exp (by positivity : (2 / ε : ℝ) ≠ 0)
    have hmul : (2 / ε + 1) * Real.exp (-(2 / ε)) < 1 := by
      rw [Real.exp_neg]
      calc (2 / ε + 1) * (Real.exp (2 / ε))⁻¹ < Real.exp (2 / ε) * (Real.exp (2 / ε))⁻¹ := by
            gcongr
        _ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
    nlinarith
  have hxneg_half : 0 < xneg (1 / ε + 1 / 2) := by
    have hev : xneg (1 / ε + 1 / 2) = (1 / 2 + ε / 4) * Real.exp (-2 * (1 / ε + 1 / 2)) := by
      simp only [xneg]; field_simp [hε.ne']; ring
    rw [hev]; positivity
  obtain ⟨t_c, ht_c_mem, hxneg_tc⟩ := intermediate_value_Icc
    (by linarith : 1 / ε ≤ 1 / ε + 1 / 2)
    (fun r _ ↦ (hxneg_d r).continuousAt.continuousWithinAt) ⟨hxneg_invε.le, hxneg_half.le⟩
  have ht_c_gt : 1 / ε < t_c :=
    lt_of_le_of_ne ht_c_mem.1 fun heq ↦ hxneg_invε.ne (heq ▸ hxneg_tc)
  have ht_c_nn : 0 ≤ t_c := (one_div_pos.mpr hε).le.trans ht_c_mem.1
  set s_c : ℝ := t_c - 1 / ε
  have hs_c_pos : 0 < s_c := sub_pos.mpr ht_c_gt
  have hxneg_np : ∀ s ∈ Icc 0 t_c, xneg s ≤ 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hxneg_0.le
    · rcases eq_or_lt_of_le hs.2 with rfl | hst
      · exact hxneg_tc.le
      · exact (hxneg_convex_lt 0 t_c s hs0 hst hxneg_0.le hxneg_tc.le).le
  have hx_tc : ∀ t ∈ Icc 0 t_c, x t = xneg t := fun t ht ↦
    (eqOn_nonSmoothSol_of_hasDerivWithinAt ht_c_nn
      (fun r _ ↦ (hxneg_d r).continuousAt.continuousWithinAt) hxneg_0 (fun r hr ↦ by
        refine (hxneg_d r).hasDerivWithinAt.congr_deriv ?_
        simp only [nonSmoothVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero,
          abs_of_nonpos (hxneg_np r hr)]; ring) ht).symm
  have ht_c_tip : t_c < nonSmoothTippingTime 1 ε 0 0 0 K := by
    rw [nonSmoothTippingTime_def]
    exact lt_tippingTime_of_forall_lt (μ₀ := 1) (A := 0) (ω := 0) (x₀ := 0) le_rfl hε ht_c_nn
      fun s hs ↦ by
        rw [smoothedSol_zero_alpha]; change x s < K; rw [hx_tc s hs]
        exact (hxneg_np s hs).trans_lt hK
  set T : ℝ := 1 / ε + (1 / 2) * Real.log (2 * K / ε)
  have hT_lt : T < nonSmoothTippingTime 1 ε 0 0 0 K := by
    rcases le_or_gt T t_c with hTt | htT
    · exact hTt.trans_lt ht_c_tip
    · have hT_pos : 0 < T := ht_c_nn.trans_lt htT
      have hlog_pos : 0 < Real.log (2 * K / ε) := by dsimp only [T] at htT; linarith
      set y_c : ℝ := (ε / 2) * s_c + ε / 4
      have hy_c_lt : y_c < ε / 2 := by
        have h2 : (1 / 2 + ε / 4) * Real.exp (-2 * t_c) + y_c - ε / 2 = 0 := by
          have h1 : xneg t_c = 0 := hxneg_tc
          simp only [xneg, y_c, s_c] at h1 ⊢
          rw [← h1]; field_simp [hε.ne']; ring
        have hpos_exp : 0 < (1 / 2 + ε / 4) * Real.exp (-2 * t_c) := by positivity
        linarith
      let xpos : ℝ → ℝ := fun t ↦ y_c * Real.exp (2 * (t - t_c)) + (1 - ε * t) / 2 - ε / 4
      have hxpos_tc : xpos t_c = 0 := by
        simp only [xpos, sub_self, mul_zero, Real.exp_zero, mul_one, y_c, s_c]
        field_simp [hε.ne']; ring
      have hxpos_d : ∀ t : ℝ, HasDerivAt xpos (2 * xpos t - (1 - ε * t)) t := fun t ↦ by
        have hlin : HasDerivAt (fun r ↦ (1 - ε * r) / 2) (-ε / 2) t := by
          simpa using (((hasDerivAt_id t).const_mul ε).const_sub 1).div_const 2
        exact (((hasDerivAt_exp_shift 2 t_c t).const_mul y_c).add hlin).sub_const
          (ε / 4) |>.congr_deriv (by simp only [xpos]; ring)
      have hxpos_mono : MonotoneOn xpos (Ici t_c) :=
        monotoneOn_of_deriv_nonneg (convex_Ici t_c)
          (fun r _ ↦ (hxpos_d r).continuousAt.continuousWithinAt)
          (fun r _ ↦ (hxpos_d r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
            rw [interior_Ici] at hr; rw [(hxpos_d r).deriv]; simp only [xpos]
            have h1 : 1 ≤ Real.exp (2 * (r - t_c)) := Real.one_le_exp (by linarith [mem_Ioi.mp hr])
            have hy_c_pos : 0 < y_c := by positivity
            nlinarith [show 2 * y_c - ε / 2 = ε * s_c by simp only [y_c]; ring]
      have hxpos_nn : ∀ t ≥ t_c, 0 ≤ xpos t := fun t ht ↦
        hxpos_tc ▸ hxpos_mono le_rfl ht ht
      have hx_pos_eq : ∀ t ∈ Icc t_c T, x t = xpos t := fun t ht ↦ by
        have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun r ↦ x r - xpos r)
          (f' := fun r ↦ nonSmoothVF (driftParam 1 ε) (oscForcing 0 0) r (x r) -
            nonSmoothVF (driftParam 1 ε) (oscForcing 0 0) r (xpos r))
          (a := t_c) (b := T) (t₀ := t_c) (δ := 0) (K := 2) (ε := 0) ⟨le_rfl, htT.le⟩
          ((continuous_nonSmoothSol 1 ε 0 0 0).continuousOn.sub
            (fun r _ ↦ (hxpos_d r).continuousAt.continuousWithinAt))
          (fun r hr ↦ (hasDerivAt_nonSmoothSol 1 ε 0 0 0 r).sub
            ((hxpos_d r).congr_deriv (by
              simp only [nonSmoothVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero,
                abs_of_nonneg (hxpos_nn r hr.1.le)])))
          (by rw [hx_tc t_c ⟨ht_c_nn, le_rfl⟩, hxneg_tc, hxpos_tc, sub_self, norm_zero])
          (fun r _ ↦ by
            simpa only [Real.norm_eq_abs, add_zero] using
              norm_nonSmoothVF_sub_le (driftParam 1 ε) (oscForcing 0 0) r (x r) (xpos r))
          t ht
        rw [gronwallBound_ε0_δ0, Real.norm_eq_abs] at hgr
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hgr)
      have hxpos_T : xpos T < K := by
        have hexp_eq : Real.exp (2 * (T - t_c)) = (2 * K / ε) * Real.exp (-2 * s_c) := by
          rw [show 2 * (T - t_c) = Real.log (2 * K / ε) + (-2 * s_c) by simp only [T, s_c]; ring,
            Real.exp_add, Real.exp_log (by positivity)]
        have hexp_lt1 : Real.exp (-2 * s_c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hy_prod : y_c * Real.exp (2 * (T - t_c)) < K := by
          rw [hexp_eq]
          calc y_c * ((2 * K / ε) * Real.exp (-2 * s_c))
            _ < (ε / 2) * ((2 * K / ε) * 1) := by gcongr
            _ = K := by field_simp [hε.ne']
        have hlin_neg : (1 - ε * T) / 2 - ε / 4 < 0 := by
          simp only [T]; field_simp [hε.ne']; nlinarith
        simp only [xpos]; linarith
      rw [nonSmoothTippingTime_def]
      refine lt_tippingTime_of_forall_lt (μ₀ := 1) (A := 0) (ω := 0) (x₀ := 0) le_rfl hε
        hT_pos.le fun s hs ↦ ?_
      rw [smoothedSol_zero_alpha]; change x s < K
      rcases le_or_gt s t_c with hst | hts
      · rw [hx_tc s ⟨hs.1, hst⟩]; exact (hxneg_np s ⟨hs.1, hst⟩).trans_lt hK
      · rw [hx_pos_eq s ⟨hts.le, hs.2⟩]
        exact (hxpos_mono hts.le (hts.le.trans hs.2) hs.2).trans_lt hxpos_T
  rw [nonSmoothTippingMu_def]
  have hT_mu : 1 - ε * T = -(ε / 2) * Real.log (2 * K / ε) := by
    simp only [T]; field_simp [hε.ne']; ring
  nlinarith

/-- **Source discrepancy counterexample (`final1D.tex:991`)**: for
`ε = 1 / 10, K = 10`, `tippingMu α 1 (1 / 10) 0 0 0 10` converges as `α → 0⁺` to
`nonSmoothTippingMu 1 (1 / 10) 0 0 0 10`, which is strictly smaller than
`-((1 / 10) / 2) * log(2 * 10 / (1 / 10))`. -/
theorem apr1_limit_counterexample :
    Tendsto (fun α ↦ tippingMu α 1 (1 / 10) 0 0 0 10) (𝓝[>] 0)
      (𝓝 (nonSmoothTippingMu 1 (1 / 10) 0 0 0 10)) ∧
    nonSmoothTippingMu 1 (1 / 10) 0 0 0 10 <
      -((1 / 10 : ℝ) / 2) * Real.log (2 * 10 / (1 / 10)) :=
  ⟨tendsto_tippingMu_zero_unforced 1 (by norm_num) 0 0 (by norm_num) (by norm_num),
    nonSmoothTippingMu_lt_apr1_bound (by norm_num) (by norm_num)⟩

private lemma hasDerivAt_quadSol (ε t : ℝ) :
    HasDerivAt (fun r ↦ ε * r ^ 2 / 2 - r) (-(1 - ε * t)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ ε * r ^ 2 / 2) (ε * t) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul ε).div_const 2).congr_deriv (by ring)
  exact (h1.sub (hasDerivAt_id t)).congr_deriv (by ring)

private lemma quadSol_eval_tinf {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) :
    ε * ((1 + Real.sqrt (1 + 2 * ε * K)) / ε) ^ 2 / 2 -
      (1 + Real.sqrt (1 + 2 * ε * K)) / ε = K := by
  have hsq : Real.sqrt (1 + ε * 2 * K) ^ 2 = 1 + ε * 2 * K := Real.sq_sqrt (by positivity)
  field_simp [hε.ne']; nlinarith [hsq]

private lemma quadSol_le_smoothedSol {α : ℝ} (hα : 0 ≤ α) (ε ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ε * t ^ 2 / 2 - t ≤ smoothedSol α 1 ε 0 ω 0 t :=
  ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 2)
    (F := smoothedVF α (driftParam 1 ε) (oscForcing 0 ω)) (by norm_num)
    (by fun_prop : ContinuousOn (fun r ↦ ε * r ^ 2 / 2 - r) (Icc 0 t))
    (continuous_smoothedSol α 1 ε 0 ω 0).continuousOn
    (fun s _ ↦ hasDerivAt_quadSol ε s) (fun s _ ↦ hasDerivAt_smoothedSol α 1 ε 0 ω 0 s)
    (fun _ _ y₁ y₂ hy ↦ by
      have h := abs_smoothedNonlin_sub_le α y₁ y₂
      rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
      simp only [smoothedVF_apply]; linarith [(le_abs_self _).trans h])
    (fun s _ ↦ by
      simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero]
      linarith [smoothedNonlin_nonneg hα (ε * s ^ 2 / 2 - s)])
    (fun _ _ ↦ le_rfl) (by simp) t ⟨ht, le_rfl⟩

/-- **Lemma 7(ii) (`\label{c41}`, `final1D.tex:997-1001`)**: convergence of `tippingTime` as
`α → ∞` to `(1 + √(1 + 2 ε K)) / ε`. -/
theorem tendsto_tippingTime_atTop {ε : ℝ} (hε : 0 < ε) (ω : ℝ) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun α ↦ tippingTime α 1 ε 0 ω 0 K) atTop
      (𝓝 ((1 + Real.sqrt (1 + 2 * ε * K)) / ε)) := by
  let xinf : ℝ → ℝ := fun t ↦ ε * t ^ 2 / 2 - t
  set tinf : ℝ := (1 + Real.sqrt (1 + 2 * ε * K)) / ε
  have htinf_pos : 0 < tinf := by positivity
  have hxinf_tinf : xinf tinf = K := quadSol_eval_tinf hε hK
  have hxinf_lt : ∀ t ∈ Ico 0 tinf, xinf t < K := fun t ht ↦ by
    have hrt : (1 : ℝ) < Real.sqrt (1 + 2 * ε * K) := by
      rw [Real.lt_sqrt zero_le_one]; nlinarith
    have hεt1 : -Real.sqrt (1 + 2 * ε * K) < ε * t - 1 := by linarith [mul_nonneg hε.le ht.1]
    have hεt2 : ε * t - 1 < Real.sqrt (1 + 2 * ε * K) := by
      have h1 : ε * t < ε * tinf := mul_lt_mul_of_pos_left ht.2 hε
      have h2 : ε * tinf = 1 + Real.sqrt (1 + 2 * ε * K) := by
        simp only [tinf]; field_simp [hε.ne']
      linarith
    have hsq_lt : (ε * t - 1) ^ 2 < 1 + 2 * ε * K := by
      have habs : |ε * t - 1| < Real.sqrt (1 + 2 * ε * K) := abs_lt.mpr ⟨hεt1, hεt2⟩
      have hsq : Real.sqrt (1 + 2 * ε * K) ^ 2 = 1 + 2 * ε * K := Real.sq_sqrt (by positivity)
      nlinarith [sq_abs (ε * t - 1)]
    have hdiff : xinf t - K = ((ε * t - 1) ^ 2 - (1 + 2 * ε * K)) / (2 * ε) := by
      simp only [xinf]; field_simp [hε.ne']; ring
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hsq_lt) (by positivity : 0 < 2 * ε)]
  have htip_le : ∀ {α : ℝ}, 0 ≤ α → tippingTime α 1 ε 0 ω 0 K ≤ tinf := fun {α} hα ↦
    tippingTime_le_of_ge htinf_pos.le (hxinf_tinf ▸ quadSol_le_smoothedSol hα ε ω htinf_pos.le)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, htinf_pos.le⟩
    (continuous_nonSmoothSol 1 ε 0 ω 0).continuousOn
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, htinf_pos.le⟩
    (by fun_prop : ContinuousOn xinf (Icc 0 tinf))
  set M : ℝ := max |nonSmoothSol 1 ε 0 ω 0 t_max| |xinf t_min|
  have hM_bound : ∀ {α : ℝ}, 0 ≤ α → ∀ t ∈ Icc 0 tinf, |smoothedSol α 1 ε 0 ω 0 t| ≤ M :=
    fun {α} hα t ht ↦ by
      have h1 : xinf t_min ≤ smoothedSol α 1 ε 0 ω 0 t :=
        (ht_min ht).trans (quadSol_le_smoothedSol hα ε ω ht.1)
      have h2 : smoothedSol α 1 ε 0 ω 0 t ≤ nonSmoothSol 1 ε 0 ω 0 t_max :=
        (smoothedSol_le_of_le le_rfl hα 1 ε 0 ω 0 ht.1).trans
          (by rw [smoothedSol_zero_alpha]; exact ht_max ht)
      have hmin : -M ≤ xinf t_min :=
        neg_le_of_abs_le (le_max_right |nonSmoothSol 1 ε 0 ω 0 t_max| |xinf t_min|)
      have hmax : nonSmoothSol 1 ε 0 ω 0 t_max ≤ M :=
        (le_abs_self _).trans (le_max_left |nonSmoothSol 1 ε 0 ω 0 t_max| |xinf t_min|)
      exact abs_le.mpr ⟨hmin.trans h1, h2.trans hmax⟩
  have hdiff_bound : ∀ {α : ℝ}, 0 < α → ∀ t ∈ Icc 0 tinf,
      smoothedSol α 1 ε 0 ω 0 t - xinf t ≤ tinf * M ^ 2 / α := fun {α} hα t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [smoothedSol_zero_time, show xinf 0 = 0 by dsimp only [xinf]; ring, sub_zero]
      positivity
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun r ↦ smoothedSol α 1 ε 0 ω 0 r - xinf r)
        ht0 ((continuous_smoothedSol α 1 ε 0 ω 0).sub (by fun_prop)).continuousOn
        (fun r _ ↦ ((hasDerivAt_smoothedSol α 1 ε 0 ω 0 r).sub
          (hasDerivAt_quadSol ε r)).differentiableAt.differentiableWithinAt)
      have hc_mem : c ∈ Icc 0 tinf := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have hd_c : deriv (fun r ↦ smoothedSol α 1 ε 0 ω 0 r - xinf r) c =
          smoothedNonlin α (smoothedSol α 1 ε 0 ω 0 c) := by
        have hd_fn : deriv (fun r ↦ smoothedSol α 1 ε 0 ω 0 r - xinf r) c =
            smoothedVF α (driftParam 1 ε) (oscForcing 0 ω) c (smoothedSol α 1 ε 0 ω 0 c) -
              -(1 - ε * c) :=
          ((hasDerivAt_smoothedSol α 1 ε 0 ω 0 c).sub (hasDerivAt_quadSol ε c)).deriv
        rw [hd_fn]
        simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero]; ring
      rw [hd_c, show xinf 0 = 0 by simp [xinf], smoothedSol_zero_time, sub_self, sub_zero,
        sub_zero, eq_div_iff ht0.ne'] at hslope
      have hsq : smoothedNonlin α (smoothedSol α 1 ε 0 ω 0 c) ≤ M ^ 2 / α :=
        (smoothedNonlin_le_sq_div hα _).trans
          (div_le_div_of_nonneg_right (sq_le_sq.mpr (by
            rw [abs_of_nonneg (le_trans (abs_nonneg _) (hM_bound hα.le c hc_mem))]
            exact hM_bound hα.le c hc_mem)) hα.le)
      calc smoothedSol α 1 ε 0 ω 0 t - xinf t
        _ = smoothedNonlin α (smoothedSol α 1 ε 0 ω 0 c) * t := hslope.symm
        _ ≤ (M ^ 2 / α) * tinf := mul_le_mul hsq ht.2 ht0.le (by positivity)
        _ = tinf * M ^ 2 / α := by ring
  rw [Metric.tendsto_atTop]
  intro η hη
  let s_lo := max 0 (tinf - η / 2)
  have hs_lo_nn : 0 ≤ s_lo := le_max_left _ _
  have hs_lo_lt : s_lo < tinf := max_lt htinf_pos (by linarith)
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs_lo_nn⟩
    (by fun_prop : ContinuousOn xinf (Icc 0 s_lo))
  have hm_ltK : xinf s_max < K := hxinf_lt s_max ⟨hs_max_mem.1, hs_max_mem.2.trans_lt hs_lo_lt⟩
  set gap : ℝ := K - xinf s_max
  have hgap : 0 < gap := sub_pos.mpr hm_ltK
  refine ⟨tinf * M ^ 2 / gap + 1, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hlo : s_lo < tippingTime α 1 ε 0 ω 0 K := lt_tippingTime_of_forall_lt hα_pos.le hε hs_lo_nn
    fun s hs ↦ by
      have hdiff := hdiff_bound hα_pos s ⟨hs.1, hs.2.trans hs_lo_lt.le⟩
      have herr : tinf * M ^ 2 / α < gap := by
        have h1 : tinf * M ^ 2 / gap < α := by linarith
        rw [div_lt_iff₀ hgap] at h1
        rw [div_lt_iff₀ hα_pos]
        linarith
      have hx_le : xinf s ≤ xinf s_max := hs_max hs
      linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right 0 (tinf - η / 2)], by linarith [htip_le hα_pos.le]⟩

/-- **Lemma 7(ii) (`\label{c41}`, `final1D.tex:997-1001`)**: `tippingMu α 1 ε 0 ω 0 K` converges
to `-√(1 + 2 ε K)` as `α → ∞`. -/
theorem tendsto_tippingMu_atTop {ε : ℝ} (hε : 0 < ε) (ω : ℝ) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun α ↦ tippingMu α 1 ε 0 ω 0 K) atTop (𝓝 (-Real.sqrt (1 + 2 * ε * K))) := by
  have ht := tendsto_tippingTime_atTop hε ω hK
  have hfn : (fun α ↦ tippingMu α 1 ε 0 ω 0 K) =
      fun α ↦ 1 - ε * tippingTime α 1 ε 0 ω 0 K := by ext α; rw [tippingMu_def]
  have hlim : 1 - ε * ((1 + Real.sqrt (1 + 2 * ε * K)) / ε) = -Real.sqrt (1 + 2 * ε * K) := by
    field_simp [hε.ne']; ring
  rw [hfn, ← hlim]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)

/-- **Lemma 7(iii) (`final1D.tex:1005`)**: strict sandwich
`-√(1 + 2 ε K) < tippingMu α 1 ε 0 ω 0 K < nonSmoothTippingMu 1 ε 0 ω 0 K` for all `α > 0`. -/
theorem tippingMu_mem_Ioo {α ε K : ℝ} (hα : 0 < α) (hε : 0 < ε) (hK : 0 < K) (ω : ℝ) :
    -Real.sqrt (1 + 2 * ε * K) < tippingMu α 1 ε 0 ω 0 K ∧
      tippingMu α 1 ε 0 ω 0 K < nonSmoothTippingMu 1 ε 0 ω 0 K := by
  refine ⟨?_, ?_⟩
  · let xinf : ℝ → ℝ := fun t ↦ ε * t ^ 2 / 2 - t
    set tinf : ℝ := (1 + Real.sqrt (1 + 2 * ε * K)) / ε
    have htinf_pos : 0 < tinf := by positivity
    have hxinf_tinf : xinf tinf = K := quadSol_eval_tinf hε hK
    have hle : ∀ t ≥ 0, xinf t ≤ smoothedSol α 1 ε 0 ω 0 t :=
      fun t ht ↦ quadSol_le_smoothedSol hα.le ε ω ht
    have hK_lt : K < smoothedSol α 1 ε 0 ω 0 tinf := by
      refine lt_of_le_of_ne (hxinf_tinf ▸ hle tinf htinf_pos.le) fun heq ↦ ?_
      have heq_Ioo := eq_zero_of_sub_hasDerivAt_ge htinf_pos.le
        (by fun_prop : ContinuousOn xinf (Icc 0 tinf))
        (continuous_smoothedSol α 1 ε 0 ω 0).continuousOn
        (fun s _ ↦ hasDerivAt_quadSol ε s)
        (fun s _ ↦ hasDerivAt_smoothedSol α 1 ε 0 ω 0 s)
        (fun s hs ↦ hle s hs.1)
        (fun s hs ↦ by
          simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero]
          linarith [hle s hs.1.le, smoothedNonlin_nonneg hα.le (smoothedSol α 1 ε 0 ω 0 s)])
        (by rw [hxinf_tinf, heq])
      have hsol_eq : ∀ t ∈ Ioo 0 tinf, smoothedSol α 1 ε 0 ω 0 t = 0 := fun t ht ↦ by
        obtain ⟨_, hd⟩ := heq_Ioo t ht
        simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero] at hd
        by_contra hnz
        exact (smoothedNonlin_pos hα.le hnz).ne' (by linarith)
      apply not_forall_Ioo_driftParam_eq_oscForcing (μ₀ := 1) (A := 0) (ω := ω) hε htinf_pos
      intro t ht
      have h0 := deriv_eq_zero_of_eq_on_Ioo (fun r _ ↦ hasDerivAt_smoothedSol α 1 ε 0 ω 0 r)
        hsol_eq t ht
      rw [smoothedVF_apply, hsol_eq t ht, smoothedNonlin_zero_right hα.le, zero_sub] at h0
      linarith
    obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_smoothedSol α 1 ε 0 ω 0).continuousAt.eventually (lt_mem_nhds hK_lt))
    let s := max 0 (tinf - δ / 2)
    have hs_lt : s < tinf := max_lt htinf_pos (by linarith)
    have hK_s : K < smoothedSol α 1 ε 0 ω 0 s :=
      hball (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        linarith [le_max_right 0 (tinf - δ / 2)])
    have htip_lt : tippingTime α 1 ε 0 ω 0 K < tinf :=
      (tippingTime_le_of_ge (le_max_left _ _) hK_s.le).trans_lt hs_lt
    rw [tippingMu_def]
    have hlim : 1 - ε * tinf = -Real.sqrt (1 + 2 * ε * K) := by
      simp only [tinf]; field_simp [hε.ne']; ring
    have hmul : ε * tippingTime α 1 ε 0 ω 0 K < ε * tinf := mul_lt_mul_of_pos_left htip_lt hε
    linarith
  · rw [← tippingMu_zero_alpha]; exact tippingMu_lt_of_lt le_rfl hα 1 hε 0 ω 0 K hK

/-! ### 4. Section 5.2 Regimes, `α₀` Crossover, SNB Comparison, and Exact Airy Solutions -/

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one]

/-- **Repaired Section 5.2 crossover equivalence (`final1D.tex:1041`)**:
`c₀ α^{1/3} ε^{2/3} < ε log(2K/ε)/2` if and only if `α < ε (log(2K/ε)/2)³ / c₀³`. -/
theorem snb_lt_apr1_iff {α ε K : ℝ} (hα : 0 < α) (hε : 0 < ε) (hK : 1 < 2 * K / ε) :
    airyFirstZero * α ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) < ε * Real.log (2 * K / ε) / 2 ↔
      α < ε * (Real.log (2 * K / ε) / 2) ^ 3 / airyFirstZero ^ 3 := by
  set L : ℝ := Real.log (2 * K / ε) / 2
  have hL : 0 < L := half_pos (Real.log_pos hK)
  have hc₀ : 0 < airyFirstZero := airyFirstZero_pos
  have hε_split : ε = ε ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hε, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hε23 : 0 < ε ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hε _
  have hL_eq : ε * Real.log (2 * K / ε) / 2 = (ε ^ (1 / 3 : ℝ) * L) * ε ^ (2 / 3 : ℝ) := by
    calc ε * Real.log (2 * K / ε) / 2 = ε * L := by simp only [L]; ring
      _ = (ε ^ (1 / 3 : ℝ) * L) * ε ^ (2 / 3 : ℝ) := by
          nth_rw 1 [hε_split]; ring
  rw [hL_eq, mul_lt_mul_iff_left₀ hε23]
  have hp3 : (airyFirstZero * α ^ (1 / 3 : ℝ)) ^ 3 < (ε ^ (1 / 3 : ℝ) * L) ^ 3 ↔
      airyFirstZero * α ^ (1 / 3 : ℝ) < ε ^ (1 / 3 : ℝ) * L :=
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)
  rw [← hp3, mul_pow, mul_pow, rpow_one_third_cube hα.le, rpow_one_third_cube hε.le]
  constructor <;> intro h <;> rw [lt_div_iff₀ (pow_pos hc₀ 3)] at * <;> linarith

/-- **Source discrepancy counterexample (`final1D.tex:1041`)**: for every `ε > 0, K > 0` with
`1 < 2 K / ε`, writing `α₀ = ε (log(2K/ε)/2)³`, there exists `α ∈ (α₀ / c₀³, α₀)` such that
`α < α₀` yet `ε log(2K/ε)/2 < c₀ α^{1/3} ε^{2/3}` (reversing the claimed inequality because
`c₀ > 1`). -/
theorem alpha0_threshold_counterexample {ε K : ℝ} (hε : 0 < ε) (hK : 1 < 2 * K / ε) :
    let α₀ : ℝ := ε * (Real.log (2 * K / ε) / 2) ^ 3
    ∃ α : ℝ, 0 < α ∧ α < α₀ ∧
      ε * Real.log (2 * K / ε) / 2 < airyFirstZero * α ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) := by
  intro α₀
  have hL : 0 < Real.log (2 * K / ε) / 2 := half_pos (Real.log_pos hK)
  have hα₀ : 0 < α₀ := by positivity
  have hc₀3 : 1 < airyFirstZero ^ 3 := one_lt_pow₀ one_lt_airyFirstZero (by norm_num)
  set α : ℝ := (α₀ / airyFirstZero ^ 3 + α₀) / 2
  have hlt : α₀ / airyFirstZero ^ 3 < α₀ := div_lt_self hα₀ hc₀3
  have hα_pos : 0 < α := by positivity
  have hα_gt : α₀ / airyFirstZero ^ 3 < α := by simp only [α]; linarith
  have hα_lt : α < α₀ := by simp only [α]; linarith
  refine ⟨α, hα_pos, hα_lt, ?_⟩
  have hL_eq : ε * Real.log (2 * K / ε) / 2 =
      airyFirstZero * (α₀ / airyFirstZero ^ 3) ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) := by
    have hid : (ε ^ (1 / 3 : ℝ) * (Real.log (2 * K / ε) / 2) / airyFirstZero) ^ 3 =
        α₀ / airyFirstZero ^ 3 := by
      rw [div_pow, mul_pow, rpow_one_third_cube hε.le]
    have hc₀_pos : 0 < airyFirstZero := airyFirstZero_pos
    have hbase_nn :
        0 ≤ ε ^ (1 / 3 : ℝ) * (Real.log (2 * K / ε) / 2) / airyFirstZero := by positivity
    have hdiv : (α₀ / airyFirstZero ^ 3) ^ (1 / 3 : ℝ) =
        ε ^ (1 / 3 : ℝ) * (Real.log (2 * K / ε) / 2) / airyFirstZero := by
      rw [← hid, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hε_split : ε ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) = ε := by
      rw [← Real.rpow_add hε, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    rw [hdiv]
    calc ε * Real.log (2 * K / ε) / 2
      _ = (ε ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ)) * Real.log (2 * K / ε) / 2 := by rw [hε_split]
      _ = airyFirstZero * (ε ^ (1 / 3 : ℝ) * (Real.log (2 * K / ε) / 2) / airyFirstZero) *
            ε ^ (2 / 3 : ℝ) := by field_simp [airyFirstZero_pos.ne']
  rw [hL_eq]
  have hrpow : (α₀ / airyFirstZero ^ 3) ^ (1 / 3 : ℝ) < α ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hα_gt (by norm_num)
  have hc₀_pos : 0 < airyFirstZero := airyFirstZero_pos
  have hε23_pos : 0 < ε ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hε _
  gcongr

/-- **Upper-crossover regime equivalence (`final1D.tex:1065`, `α₁`)**:
`α^{2/3} ε^{1/3} < K` if and only if `α < K^{3/2} ε^{-1/2}` (`α < α₁`). -/
theorem snb_lt_K_iff {α ε K : ℝ} (hα : 0 < α) (hε : 0 < ε) (hK : 0 < K) :
    α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) < K ↔ α < K ^ (3 / 2 : ℝ) * ε ^ (-1 / 2 : ℝ) := by
  have hpow : (α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) < K ^ (3 / 2 : ℝ) ↔
      α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) < K :=
    Real.rpow_lt_rpow_iff (by positivity) hK.le (by norm_num : (0 : ℝ) < 3 / 2)
  rw [← hpow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hα.le, ← Real.rpow_mul hε.le,
    show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one,
    show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num]
  have hε12 : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  rw [← lt_div_iff₀ hε12, div_eq_mul_inv, ← Real.rpow_neg hε.le,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num]

/-- Rescaled Airy similarity coordinate `z(t) = α^{-1/3} ε^{-2/3} (1 - ε t)` (`final1D.tex:1062`).
-/
noncomputable def airyRescaledArg (α ε t : ℝ) : ℝ :=
  α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * driftParam 1 ε t

theorem airyRescaledArg_def (α ε t : ℝ) :
    airyRescaledArg α ε t = α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * driftParam 1 ε t := by rfl

private lemma continuous_airyRescaledArg (α ε : ℝ) : Continuous (airyRescaledArg α ε) := by
  have hfn : airyRescaledArg α ε = fun t ↦ α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * driftParam 1 ε t :=
    funext fun t ↦ airyRescaledArg_def α ε t
  rw [hfn]; exact continuous_const.mul (continuous_driftParam' 1 ε)

private lemma hasDerivAt_airyRescaledArg (α ε t : ℝ) :
    HasDerivAt (airyRescaledArg α ε) (-(α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * ε)) t := by
  have hfn : airyRescaledArg α ε = fun r ↦ α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * driftParam 1 ε r :=
    funext fun r ↦ airyRescaledArg_def α ε r
  rw [hfn]
  exact ((hasDerivAt_driftParam 1 ε t).const_mul (α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ))).congr_deriv
    (by ring)

/-- General Airy–Bairy Riccati quotient
`y(t) = α^{2/3} ε^{1/3} (c₁ Ai'(z) + c₂ Bi'(z)) / (c₁ Ai(z) + c₂ Bi(z))`. -/
noncomputable def riccatiAiryCombo (c₁ c₂ α ε t : ℝ) : ℝ :=
  α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) *
    ((c₁ * deriv Real.airyAi (airyRescaledArg α ε t) +
        c₂ * deriv Real.airyBi (airyRescaledArg α ε t)) /
      (c₁ * Real.airyAi (airyRescaledArg α ε t) +
        c₂ * Real.airyBi (airyRescaledArg α ε t)))

theorem riccatiAiryCombo_def (c₁ c₂ α ε t : ℝ) :
    riccatiAiryCombo c₁ c₂ α ε t = α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) *
      ((c₁ * deriv Real.airyAi (airyRescaledArg α ε t) +
          c₂ * deriv Real.airyBi (airyRescaledArg α ε t)) /
        (c₁ * Real.airyAi (airyRescaledArg α ε t) +
          c₂ * Real.airyBi (airyRescaledArg α ε t))) := by rfl

/-- Any nonvanishing linear combination `c₁ Ai + c₂ Bi` turns `riccatiAiryCombo c₁ c₂ α ε` into
an exact solution of the SNB Riccati ODE `(5.4)`: `y' = y² / α - (1 - ε t)`. -/
theorem hasDerivAt_riccatiAiryCombo (c₁ c₂ : ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {t : ℝ}
    (hne : c₁ * Real.airyAi (airyRescaledArg α ε t) +
      c₂ * Real.airyBi (airyRescaledArg α ε t) ≠ 0) :
    HasDerivAt (riccatiAiryCombo c₁ c₂ α ε)
      ((riccatiAiryCombo c₁ c₂ α ε t) ^ 2 / α - driftParam 1 ε t) t := by
  let w : ℝ → ℝ := fun s ↦ c₁ * Real.airyAi s + c₂ * Real.airyBi s
  let wp : ℝ → ℝ := fun s ↦ c₁ * deriv Real.airyAi s + c₂ * deriv Real.airyBi s
  have hwp_d (s : ℝ) : HasDerivAt wp (s * w s) s := by
    have hd_ai := ContDiff.differentiable_deriv_two (Real.contDiff_airyAi.of_le (by simp)) s
    have hd_bi := ContDiff.differentiable_deriv_two (Real.contDiff_airyBi.of_le (by simp)) s
    refine ((hd_ai.hasDerivAt.const_mul c₁).add (hd_bi.hasDerivAt.const_mul c₂)).congr_deriv ?_
    rw [Real.deriv_deriv_airyAi, Real.deriv_deriv_airyBi]; simp only [w]; ring
  set z := airyRescaledArg α ε t
  set A := α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ)
  set B := α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ)
  have hq : HasDerivAt (fun s ↦ wp s / w s) ((z * w z * w z - wp z * wp z) / (w z) ^ 2) z :=
    (hwp_d z).div (((Real.differentiable_airyAi z).hasDerivAt.const_mul c₁).add
      ((Real.differentiable_airyBi z).hasDerivAt.const_mul c₂)) hne
  have hcomp := (hq.comp t (hasDerivAt_airyRescaledArg α ε t)).const_mul A
  have hfn : (fun τ ↦ A * ((fun s ↦ wp s / w s) ∘ airyRescaledArg α ε) τ) =
      riccatiAiryCombo c₁ c₂ α ε := by
    ext τ; rw [riccatiAiryCombo_def]; rfl
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  have hA_ne : A ≠ 0 := by positivity
  have h1 : A * (B * ε) * B = 1 := by
    have ha : α ^ (2 / 3 : ℝ) * α ^ (-1 / 3 : ℝ) * α ^ (-1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hα, ← Real.rpow_add hα,
        show (2 / 3 : ℝ) + -1 / 3 + -1 / 3 = 0 by norm_num, Real.rpow_zero]
    have he : ε ^ (1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * ε * ε ^ (-2 / 3 : ℝ) = 1 := by
      conv_lhs => lhs; rhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε,
        show (1 / 3 : ℝ) + -2 / 3 + 1 + -2 / 3 = 0 by norm_num, Real.rpow_zero]
    calc A * (B * ε) * B
      _ = (α ^ (2 / 3 : ℝ) * α ^ (-1 / 3 : ℝ) * α ^ (-1 / 3 : ℝ)) *
            (ε ^ (1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * ε * ε ^ (-2 / 3 : ℝ)) := by simp only [A, B]; ring
      _ = 1 := by rw [ha, he, mul_one]
  have h2 : B * ε / A = α⁻¹ := by
    have ha : α ^ (-1 / 3 : ℝ) / α ^ (2 / 3 : ℝ) = α⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hα.le, ← Real.rpow_add hα,
        show (-1 / 3 : ℝ) + -(2 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have he : ε ^ (-2 / 3 : ℝ) * ε / ε ^ (1 / 3 : ℝ) = 1 := by
      conv_lhs => lhs; rhs; rw [← Real.rpow_one ε]
      rw [div_eq_mul_inv, ← Real.rpow_neg hε.le, ← Real.rpow_add hε, ← Real.rpow_add hε,
        show (-2 / 3 : ℝ) + 1 + -(1 / 3 : ℝ) = 0 by norm_num, Real.rpow_zero]
    calc B * ε / A
      _ = (α ^ (-1 / 3 : ℝ) / α ^ (2 / 3 : ℝ)) * (ε ^ (-2 / 3 : ℝ) * ε / ε ^ (1 / 3 : ℝ)) := by
          simp only [A, B]; ring
      _ = α⁻¹ := by rw [ha, he, mul_one]
  rw [riccatiAiryCombo_def]
  change A * ((z * w z * w z - wp z * wp z) / (w z) ^ 2 * -(B * ε)) =
    (A * (wp z / w z)) ^ 2 / α - driftParam 1 ε t
  have hz_eq : z = B * driftParam 1 ε t := airyRescaledArg_def α ε t
  have hwz : w z ≠ 0 := hne
  have halg : A * ((z * w z * w z - wp z * wp z) / (w z) ^ 2 * -(B * ε)) =
      (B * ε / A) * (A * (wp z / w z)) ^ 2 - (A * (B * ε) * B) * driftParam 1 ε t := by
    rw [show z * w z * w z = (B * driftParam 1 ε t) * w z * w z by rw [← hz_eq]]
    field_simp [hwz, hA_ne]; ring
  rw [halg, h1, h2]; ring

/-- Canonical Airy-quotient solution `snbAirySol α ε t = α^{2/3} ε^{1/3} Ai'(z) / Ai(z)`
(`final1D.tex:1062`). -/
noncomputable def snbAirySol (α ε t : ℝ) : ℝ :=
  riccatiAiryCombo 1 0 α ε t

theorem snbAirySol_def (α ε t : ℝ) :
    snbAirySol α ε t = α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) *
      (deriv Real.airyAi (airyRescaledArg α ε t) / Real.airyAi (airyRescaledArg α ε t)) := by
  simp [snbAirySol, riccatiAiryCombo_def]

/-- Finite blow-up time `t_airy = (1 + c₀ α^{1/3} ε^{2/3}) / ε` of `snbAirySol`
(`final1D.tex`). -/
noncomputable def snbAiryBlowupTime (α ε : ℝ) : ℝ :=
  (1 + airyFirstZero * α ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ)) / ε

theorem snbAiryBlowupTime_def (α ε : ℝ) :
    snbAiryBlowupTime α ε = (1 + airyFirstZero * α ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ)) / ε := by rfl

/-- At `t = snbAiryBlowupTime α ε`, the drift parameter equals `-c₀ α^{1/3} ε^{2/3}`
(`final1D.tex`). -/
theorem driftParam_snbAiryBlowupTime (α : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    driftParam 1 ε (snbAiryBlowupTime α ε) =
      -airyFirstZero * α ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) := by
  rw [driftParam_apply, snbAiryBlowupTime_def]; field_simp [hε]; ring

private lemma airyRescaledArg_snbAiryBlowupTime {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    airyRescaledArg α ε (snbAiryBlowupTime α ε) = -airyFirstZero := by
  rw [airyRescaledArg_def, driftParam_snbAiryBlowupTime α hε.ne']
  have ha : α ^ (-1 / 3 : ℝ) * α ^ (1 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hα]; norm_num
  have he : ε ^ (-2 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hε]; norm_num
  calc α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * (-airyFirstZero * α ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ))
    _ = -airyFirstZero * ((α ^ (-1 / 3 : ℝ) * α ^ (1 / 3 : ℝ)) *
          (ε ^ (-2 / 3 : ℝ) * ε ^ (2 / 3 : ℝ))) := by ring
    _ = -airyFirstZero := by rw [ha, he, mul_one, mul_one]

private lemma airyRescaledArg_lt_airyFirstZero_pos {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (ht : t < snbAiryBlowupTime α ε) :
    0 < Real.airyAi (airyRescaledArg α ε t) := by
  have hz : -airyFirstZero < airyRescaledArg α ε t := by
    rw [← airyRescaledArg_snbAiryBlowupTime hα hε, airyRescaledArg_def, airyRescaledArg_def]
    refine mul_lt_mul_of_pos_left (by simp only [driftParam_apply]; nlinarith)
      (mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hε _))
  simpa using airyAi_neg_pos_of_lt_airyFirstZero (s := -airyRescaledArg α ε t) (by linarith)

/-- `snbAirySol` satisfies the exact SNB ODE `(5.4)` for all
`t < snbAiryBlowupTime α ε`. -/
theorem hasDerivAt_snbAirySol {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {t : ℝ}
    (ht : t < snbAiryBlowupTime α ε) :
    HasDerivAt (snbAirySol α ε) ((snbAirySol α ε t) ^ 2 / α - driftParam 1 ε t) t := by
  have hne : 1 * Real.airyAi (airyRescaledArg α ε t) +
      0 * Real.airyBi (airyRescaledArg α ε t) ≠ 0 := by
    simpa using (airyRescaledArg_lt_airyFirstZero_pos hα hε ht).ne'
  change HasDerivAt (riccatiAiryCombo 1 0 α ε) _ t
  exact hasDerivAt_riccatiAiryCombo 1 0 hα hε hne

/-- Finite-time blow-up `snbAirySol α ε t → +∞` as `t → snbAiryBlowupTime α ε⁻`, i.e., at
`μ = -c₀ α^{1/3} ε^{2/3}`. -/
theorem tendsto_snbAirySol_blowup {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (snbAirySol α ε) (𝓝[<] snbAiryBlowupTime α ε) atTop := by
  set t_b := snbAiryBlowupTime α ε
  have hz_tb := airyRescaledArg_snbAiryBlowupTime hα hε
  have hnum_tend : Tendsto
      (fun t ↦ α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) * deriv Real.airyAi (airyRescaledArg α ε t))
      (𝓝[<] t_b) (𝓝 (α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) * deriv Real.airyAi (-airyFirstZero))) := by
    have hd_cont : Continuous (deriv Real.airyAi) :=
      (ContDiff.differentiable_deriv_two (Real.contDiff_airyAi.of_le (by simp))).continuous
    refine tendsto_const_nhds.mul ?_
    rw [← hz_tb]
    exact (hd_cont.continuousAt.tendsto.comp
      (continuous_airyRescaledArg α ε).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hden_tend : Tendsto (fun t ↦ Real.airyAi (airyRescaledArg α ε t)) (𝓝[<] t_b) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hlim : Real.airyAi (airyRescaledArg α ε t_b) = 0 := by
        rw [hz_tb, airyAi_neg_airyFirstZero]
      rw [← hlim]
      exact (Real.continuous_airyAi.continuousAt.tendsto.comp
        (continuous_airyRescaledArg α ε).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht
         exact airyRescaledArg_lt_airyFirstZero_pos hα hε ht⟩
  have hfn : snbAirySol α ε = fun t ↦
      (α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) * deriv Real.airyAi (airyRescaledArg α ε t)) *
        (Real.airyAi (airyRescaledArg α ε t))⁻¹ := by
    ext t; rw [snbAirySol_def, div_eq_mul_inv (deriv Real.airyAi _)]; ring
  rw [hfn]
  exact hnum_tend.pos_mul_atTop (mul_pos (mul_pos (Real.rpow_pos_of_pos hα _)
    (Real.rpow_pos_of_pos hε _)) deriv_airyAi_neg_airyFirstZero_pos)
    (tendsto_inv_nhdsGT_zero.comp hden_tend)

/-- Exact Airy–Bairy solution `snbExactSol` to the SNB equation `(5.4)`
satisfying the initial condition `y(0) = 0`. -/
noncomputable def snbExactSol (α ε t : ℝ) : ℝ :=
  riccatiAiryCombo (deriv Real.airyBi (airyRescaledArg α ε 0))
    (-deriv Real.airyAi (airyRescaledArg α ε 0)) α ε t

theorem snbExactSol_def (α ε t : ℝ) :
    snbExactSol α ε t =
      riccatiAiryCombo (deriv Real.airyBi (airyRescaledArg α ε 0))
        (-deriv Real.airyAi (airyRescaledArg α ε 0)) α ε t := by rfl

/-- Exact initial condition `snbExactSol α ε 0 = 0`. -/
@[simp, grind =]
theorem snbExactSol_zero_time (α ε : ℝ) : snbExactSol α ε 0 = 0 := by
  rw [snbExactSol_def, riccatiAiryCombo_def]
  have hnum :
      deriv Real.airyBi (airyRescaledArg α ε 0) * deriv Real.airyAi (airyRescaledArg α ε 0) +
        -deriv Real.airyAi (airyRescaledArg α ε 0) *
          deriv Real.airyBi (airyRescaledArg α ε 0) = 0 := by
    ring
  rw [hnum, zero_div, mul_zero]

private noncomputable def snbDenom (α ε t : ℝ) : ℝ :=
  deriv Real.airyBi (airyRescaledArg α ε 0) * Real.airyAi (airyRescaledArg α ε t) +
    (-deriv Real.airyAi (airyRescaledArg α ε 0)) * Real.airyBi (airyRescaledArg α ε t)

private lemma continuous_snbDenom (α ε : ℝ) : Continuous (snbDenom α ε) :=
  (continuous_const.mul (Real.continuous_airyAi.comp (continuous_airyRescaledArg α ε))).add
    (continuous_const.mul (Real.continuous_airyBi.comp (continuous_airyRescaledArg α ε)))

/-- Canonical first finite blow-up time of `snbExactSol α ε`. -/
noncomputable def snbExactBlowupTime (α ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧
    deriv Real.airyBi (airyRescaledArg α ε 0) * Real.airyAi (airyRescaledArg α ε t) +
      (-deriv Real.airyAi (airyRescaledArg α ε 0)) * Real.airyBi (airyRescaledArg α ε t) = 0}

theorem snbExactBlowupTime_def (α ε : ℝ) :
    snbExactBlowupTime α ε = sInf {t : ℝ | 0 ≤ t ∧
      deriv Real.airyBi (airyRescaledArg α ε 0) * Real.airyAi (airyRescaledArg α ε t) +
        (-deriv Real.airyAi (airyRescaledArg α ε 0)) *
          Real.airyBi (airyRescaledArg α ε t) = 0} := by rfl

private lemma snbExactDenom_pos_zero (α ε : ℝ) : snbDenom α ε 0 = (Real.pi)⁻¹ := by
  simp only [snbDenom]; linarith [Real.wronskian_airyAi_airyBi (airyRescaledArg α ε 0)]

private lemma snbExactDenom_neg_blowup {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    snbDenom α ε (snbAiryBlowupTime α ε) < 0 := by
  have hz0 : 0 ≤ airyRescaledArg α ε 0 := by
    rw [airyRescaledArg_def, driftParam_apply, mul_zero, sub_zero, mul_one]; positivity
  simp only [snbDenom, airyRescaledArg_snbAiryBlowupTime hα hε, airyAi_neg_airyFirstZero,
    mul_zero, zero_add]
  have hBi_neg : Real.airyBi (-airyFirstZero) < 0 := by
    have hW := Real.wronskian_airyAi_airyBi (-airyFirstZero)
    rw [airyAi_neg_airyFirstZero, zero_mul, zero_sub] at hW
    nlinarith [deriv_airyAi_neg_airyFirstZero_pos, inv_pos.mpr Real.pi_pos]
  exact mul_neg_of_pos_of_neg (neg_pos.mpr (Real.deriv_airyAi_neg_of_nonneg hz0)) hBi_neg

/-- The blow-up time of `snbExactSol` satisfies
`0 < snbExactBlowupTime α ε < snbAiryBlowupTime α ε`. -/
theorem snbExactBlowupTime_mem_Ioo {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    0 < snbExactBlowupTime α ε ∧ snbExactBlowupTime α ε < snbAiryBlowupTime α ε := by
  have h0 : 0 < snbDenom α ε 0 := by rw [snbExactDenom_pos_zero]; positivity
  have htb : snbDenom α ε (snbAiryBlowupTime α ε) < 0 := snbExactDenom_neg_blowup hα hε
  have htb_pos : 0 < snbAiryBlowupTime α ε := by
    rw [snbAiryBlowupTime_def]
    have h1 : 0 < airyFirstZero * α ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) :=
      mul_pos (mul_pos airyFirstZero_pos (Real.rpow_pos_of_pos hα _)) (Real.rpow_pos_of_pos hε _)
    exact div_pos (by linarith) hε
  obtain ⟨t_star, ht_mem, ht_eq⟩ := intermediate_value_Icc' htb_pos.le
    (continuous_snbDenom α ε).continuousOn ⟨htb.le, h0.le⟩
  have ht_lt : t_star < snbAiryBlowupTime α ε :=
    lt_of_le_of_ne ht_mem.2 fun heq ↦ htb.ne (heq ▸ ht_eq)
  have hS_closed : IsClosed {t : ℝ | 0 ≤ t ∧ snbDenom α ε t = 0} :=
    isClosed_Ici.inter (isClosed_eq (continuous_snbDenom α ε) continuous_const)
  have hmem : snbExactBlowupTime α ε ∈ {t : ℝ | 0 ≤ t ∧ snbDenom α ε t = 0} := by
    rw [snbExactBlowupTime_def]
    exact hS_closed.csInf_mem ⟨t_star, ht_mem.1, ht_eq⟩ ⟨0, fun _ h ↦ h.1⟩
  have hpos : 0 < snbExactBlowupTime α ε :=
    lt_of_le_of_ne hmem.1 fun heq ↦ h0.ne' (heq ▸ hmem.2)
  have hle : snbExactBlowupTime α ε ≤ t_star := by
    rw [snbExactBlowupTime_def]; exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht_mem.1, ht_eq⟩
  exact ⟨hpos, hle.trans_lt ht_lt⟩

private lemma snbExactDenom_pos_of_mem {α ε t : ℝ} (ht0 : 0 ≤ t) (ht : t < snbExactBlowupTime α ε) :
    0 < snbDenom α ε t := by
  by_contra! hnonpos
  have h0 : 0 < snbDenom α ε 0 := by rw [snbExactDenom_pos_zero]; positivity
  obtain ⟨t_star, ht_mem, ht_eq⟩ := intermediate_value_Icc' ht0
    (continuous_snbDenom α ε).continuousOn ⟨hnonpos, h0.le⟩
  have hle : snbExactBlowupTime α ε ≤ t_star := by
    rw [snbExactBlowupTime_def]; exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht_mem.1, ht_eq⟩
  linarith [ht_mem.2]

/-- `snbExactSol` satisfies the exact SNB ODE `(5.4)` on
`[0, snbExactBlowupTime α ε)`. -/
theorem hasDerivAt_snbExactSol {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < snbExactBlowupTime α ε) :
    HasDerivAt (snbExactSol α ε) ((snbExactSol α ε t) ^ 2 / α - driftParam 1 ε t) t := by
  change HasDerivAt (riccatiAiryCombo _ _ α ε) _ t
  exact hasDerivAt_riccatiAiryCombo (deriv Real.airyBi (airyRescaledArg α ε 0))
    (-deriv Real.airyAi (airyRescaledArg α ε 0)) hα hε (snbExactDenom_pos_of_mem ht0 ht).ne'

/-- Finite-time blow-up `snbExactSol α ε t → +∞` as `t → snbExactBlowupTime α ε⁻`. -/
theorem tendsto_snbExactSol_blowup {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (snbExactSol α ε) (𝓝[<] snbExactBlowupTime α ε) atTop := by
  set t_snb := snbExactBlowupTime α ε
  have ht_pos : 0 < t_snb := (snbExactBlowupTime_mem_Ioo hα hε).1
  let c₁ := deriv Real.airyBi (airyRescaledArg α ε 0)
  let c₂ := -deriv Real.airyAi (airyRescaledArg α ε 0)
  let nump : ℝ → ℝ := fun t ↦ c₁ * deriv Real.airyAi (airyRescaledArg α ε t) +
    c₂ * deriv Real.airyBi (airyRescaledArg α ε t)
  have hS_closed : IsClosed {t : ℝ | 0 ≤ t ∧ snbDenom α ε t = 0} :=
    isClosed_Ici.inter (isClosed_eq (continuous_snbDenom α ε) continuous_const)
  have hdenom_zero : snbDenom α ε t_snb = 0 := by
    refine (hS_closed.csInf_mem ?_ ⟨0, fun _ h ↦ h.1⟩).2
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : snbExactBlowupTime α ε = 0 := by
      rw [snbExactBlowupTime_def]
      change sInf {t : ℝ | 0 ≤ t ∧ snbDenom α ε t = 0} = 0
      rw [hemp, Real.sInf_empty]
    linarith
  have hnump_ne : nump t_snb ≠ 0 := fun h0 ↦ by
    set z := airyRescaledArg α ε t_snb
    have hkill : c₂ * (Real.airyAi z * deriv Real.airyBi z - deriv Real.airyAi z * Real.airyBi z) =
        Real.airyAi z * nump t_snb - deriv Real.airyAi z * snbDenom α ε t_snb := by
      simp only [nump, snbDenom, z]; ring
    rw [h0, hdenom_zero, mul_zero, mul_zero, sub_self, Real.wronskian_airyAi_airyBi z] at hkill
    have hz0 : 0 ≤ airyRescaledArg α ε 0 := by
      rw [airyRescaledArg_def, driftParam_apply, mul_zero, sub_zero, mul_one]; positivity
    exact (mul_pos (neg_pos.mpr (Real.deriv_airyAi_neg_of_nonneg hz0))
      (inv_pos.mpr Real.pi_pos)).ne' hkill
  have hdenom_d : HasDerivAt (snbDenom α ε)
      (nump t_snb * -(α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * ε)) t_snb :=
    (((Real.differentiable_airyAi _).hasDerivAt.const_mul c₁).add
      ((Real.differentiable_airyBi _).hasDerivAt.const_mul c₂)).comp t_snb
      (hasDerivAt_airyRescaledArg α ε t_snb)
  have hdenom_d_nonpos : nump t_snb * -(α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * ε) ≤ 0 := by
    by_contra! hpos
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hdenom_d).mono_left
      (nhdsWithin_mono (s := Iio t_snb) t_snb fun _ hs ↦ (Set.mem_Iio.mp hs).ne)
    obtain ⟨s, hs_slope, hs_mem⟩ := ((hslope.eventually (lt_mem_nhds hpos)).and
      (Ioo_mem_nhdsLT ht_pos)).frequently.exists
    rw [slope_def_field, hdenom_zero, sub_zero] at hs_slope
    have hs_pos : 0 < snbDenom α ε s := snbExactDenom_pos_of_mem hs_mem.1.le hs_mem.2
    linarith [div_neg_of_pos_of_neg hs_pos (sub_neg.mpr hs_mem.2)]
  have hnump_pos : 0 < nump t_snb := lt_of_le_of_ne (by
    have hfac : 0 < α ^ (-1 / 3 : ℝ) * ε ^ (-2 / 3 : ℝ) * ε :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hε _)) hε
    nlinarith) hnump_ne.symm
  have hnum_tend : Tendsto (fun t ↦ α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) * nump t) (𝓝[<] t_snb)
      (𝓝 (α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) * nump t_snb)) := by
    have hd_ai : Continuous (deriv Real.airyAi) :=
      (ContDiff.differentiable_deriv_two (Real.contDiff_airyAi.of_le (by simp))).continuous
    have hd_bi : Continuous (deriv Real.airyBi) :=
      (ContDiff.differentiable_deriv_two (Real.contDiff_airyBi.of_le (by simp))).continuous
    have hcont_nump : Continuous nump :=
      (continuous_const.mul (hd_ai.comp (continuous_airyRescaledArg α ε))).add
        (continuous_const.mul (hd_bi.comp (continuous_airyRescaledArg α ε)))
    exact (tendsto_const_nhds.mul hcont_nump.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hden_tend : Tendsto (snbDenom α ε) (𝓝[<] t_snb) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hdenom_zero ▸ (continuous_snbDenom α ε).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT ht_pos] with t ht
         exact snbExactDenom_pos_of_mem ht.1.le ht.2⟩
  have hfn : snbExactSol α ε = fun t ↦ (α ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) * nump t) *
      (snbDenom α ε t)⁻¹ := by
    ext t; rw [snbExactSol_def, riccatiAiryCombo_def]
    simp only [nump, snbDenom, c₁, c₂]; ring
  rw [hfn]
  exact hnum_tend.pos_mul_atTop (mul_pos (mul_pos (Real.rpow_pos_of_pos hα _)
    (Real.rpow_pos_of_pos hε _)) hnump_pos) (tendsto_inv_nhdsGT_zero.comp hden_tend)

/-- Strict comparison `smoothedSol α 1 ε 0 ω 0 t < snbExactSol α ε t` before SNB blow-up
(`final1D.tex:1056`). -/
theorem smoothedSol_lt_snbExactSol {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (ω : ℝ)
    {t : ℝ} (ht0 : 0 < t) (ht : t < snbExactBlowupTime α ε) :
    smoothedSol α 1 ε 0 ω 0 t < snbExactSol α ε t := by
  have hy_cont : ContinuousOn (snbExactSol α ε) (Icc 0 t) := fun s hs ↦
    (hasDerivAt_snbExactSol hα hε hs.1 (hs.2.trans_lt ht)).continuousAt.continuousWithinAt
  have hle : ∀ s ∈ Icc 0 t, smoothedSol α 1 ε 0 ω 0 s ≤ snbExactSol α ε s :=
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 2)
      (F := smoothedVF α (driftParam 1 ε) (oscForcing 0 ω)) (by norm_num)
      (continuous_smoothedSol α 1 ε 0 ω 0).continuousOn hy_cont
      (fun s _ ↦ hasDerivAt_smoothedSol α 1 ε 0 ω 0 s)
      (fun s hs ↦ hasDerivAt_snbExactSol hα hε hs.1.le (hs.2.le.trans_lt ht))
      (fun _ _ y₁ y₂ hy ↦ by
        have h := abs_smoothedNonlin_sub_le α y₁ y₂; rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
        simp only [smoothedVF_apply]; linarith [(le_abs_self _).trans h])
      (fun _ _ ↦ le_rfl)
      (fun s _ ↦ by
        simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero]
        linarith [smoothedNonlin_le_sq_div hα (snbExactSol α ε s)])
      (by simp)
  refine lt_of_le_of_ne (hle t ⟨ht0.le, le_rfl⟩) fun heq ↦ ?_
  have heq_Ioo := eq_zero_of_sub_hasDerivAt_ge ht0.le
    (continuous_smoothedSol α 1 ε 0 ω 0).continuousOn hy_cont
    (fun s _ ↦ hasDerivAt_smoothedSol α 1 ε 0 ω 0 s)
    (fun s hs ↦ hasDerivAt_snbExactSol hα hε hs.1.le (hs.2.trans ht))
    hle
    (fun s hs ↦ by
      have h := abs_smoothedNonlin_sub_le α (smoothedSol α 1 ε 0 ω 0 s) (snbExactSol α ε s)
      rw [abs_sub_comm (smoothedSol α 1 ε 0 ω 0 s),
        abs_of_nonneg (sub_nonneg.mpr (hle s (Ioo_subset_Icc_self hs)))] at h
      simp only [smoothedVF_apply, oscForcing_apply, zero_mul, add_zero]
      linarith [(le_abs_self _).trans h, smoothedNonlin_le_sq_div hα (snbExactSol α ε s)])
    heq
  have hxs_zero : ∀ s ∈ Ioo 0 t, snbExactSol α ε s = 0 := fun s hs ↦ by
    obtain ⟨hxy, hd⟩ := heq_Ioo s hs
    simp only [smoothedVF_apply, oscForcing_apply, zero_mul, add_zero, ← hxy] at hd
    by_contra hnz; rw [← hxy] at hnz; linarith [smoothedNonlin_lt_sq_div hα hnz]
  apply not_forall_Ioo_driftParam_eq_oscForcing (μ₀ := 1) (A := 0) (ω := ω) hε ht0
  intro s hs
  have hd := deriv_eq_zero_of_eq_on_Ioo
    (fun r hr ↦ hasDerivAt_snbExactSol hα hε hr.1.le (hr.2.le.trans_lt ht)) hxs_zero s hs
  rw [hxs_zero s hs, zero_pow (by norm_num), zero_div, zero_sub] at hd
  simp only [oscForcing_apply, zero_mul]; linarith

/-- Strict comparison `snbAirySol α ε t < snbExactSol α ε t` on `[0, snbExactBlowupTime α ε)`. -/
theorem snbAirySol_lt_snbExactSol {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < snbExactBlowupTime α ε) :
    snbAirySol α ε t < snbExactSol α ε t := by
  have hAi_pos := airyRescaledArg_lt_airyFirstZero_pos hα hε
    (ht.trans (snbExactBlowupTime_mem_Ioo hα hε).2)
  have hW_pos := snbExactDenom_pos_of_mem ht0 ht
  have hz0 : 0 ≤ airyRescaledArg α ε 0 := by
    rw [airyRescaledArg_def, driftParam_apply, mul_zero, sub_zero, mul_one]; positivity
  rw [snbAirySol_def, snbExactSol_def, riccatiAiryCombo_def]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hε _))
  rw [← sub_pos]
  set z := airyRescaledArg α ε t
  set c₁ := deriv Real.airyBi (airyRescaledArg α ε 0)
  set c₂ := -deriv Real.airyAi (airyRescaledArg α ε 0)
  have hid : (c₁ * deriv Real.airyAi z + c₂ * deriv Real.airyBi z) /
        (c₁ * Real.airyAi z + c₂ * Real.airyBi z) - deriv Real.airyAi z / Real.airyAi z =
      c₂ * (Real.airyAi z * deriv Real.airyBi z - deriv Real.airyAi z * Real.airyBi z) /
        ((c₁ * Real.airyAi z + c₂ * Real.airyBi z) * Real.airyAi z) := by
    have hW_ne : c₁ * Real.airyAi z + c₂ * Real.airyBi z ≠ 0 := hW_pos.ne'
    field_simp [hAi_pos.ne', hW_ne]; ring
  rw [hid, Real.wronskian_airyAi_airyBi z]
  exact div_pos (mul_pos (neg_pos.mpr (Real.deriv_airyAi_neg_of_nonneg hz0))
    (inv_pos.mpr Real.pi_pos)) (mul_pos hW_pos hAi_pos)

/-- Delayed tipping relative to SNB (`final1D.tex:1056`): for any `α > 0, ε > 0, K > 0`, the exact
SNB solution `snbExactSol α ε` tips at a unique first time `t_y ∈ (0, snbExactBlowupTime α ε)`
satisfying `IsTippingAt K (snbExactSol α ε) t_y`, `t_y < tippingTime α 1 ε 0 ω 0 K`, and
`tippingMu α 1 ε 0 ω 0 K < driftParam 1 ε t_y`. -/
theorem exists_snbExact_tipping_lt_tippingTime {α ε K : ℝ} (hα : 0 < α) (hε : 0 < ε) (hK : 0 < K)
    (ω : ℝ) :
    ∃ t_y ∈ Ioo 0 (snbExactBlowupTime α ε),
      IsTippingAt K (snbExactSol α ε) t_y ∧
      t_y < tippingTime α 1 ε 0 ω 0 K ∧
      tippingMu α 1 ε 0 ω 0 K < driftParam 1 ε t_y := by
  set t_snb := snbExactBlowupTime α ε
  have ht_pos : 0 < t_snb := (snbExactBlowupTime_mem_Ioo hα hε).1
  obtain ⟨t_hi, ht_hi_K, ht_hi_mem⟩ :=
    ((tendsto_snbExactSol_blowup hα hε).eventually (eventually_gt_atTop K)).and
      (Ioo_mem_nhdsLT ht_pos) |>.frequently.exists
  let S := {t : ℝ | t ∈ Icc 0 t_hi ∧ K ≤ snbExactSol α ε t}
  have hy_cont : ContinuousOn (snbExactSol α ε) (Icc 0 t_hi) := fun s hs ↦
    (hasDerivAt_snbExactSol hα hε hs.1 (hs.2.trans_lt ht_hi_mem.2)).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S :=
    hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set t_y := sInf S
  have ht_y_mem : t_y ∈ S :=
    hS_closed.csInf_mem ⟨t_hi, ⟨ht_hi_mem.1.le, le_rfl⟩, ht_hi_K.le⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have ht_y_pos : 0 < t_y :=
    lt_of_le_of_ne ht_y_mem.1.1 fun heq ↦ by
      have := ht_y_mem.2; rw [← heq, snbExactSol_zero_time] at this; linarith
  have ht_y_lt_snb : t_y < t_snb := ht_y_mem.1.2.trans_lt ht_hi_mem.2
  have hy_ty : snbExactSol α ε t_y = K := by
    refine le_antisymm ?_ ht_y_mem.2
    by_contra! hgt
    obtain ⟨δ, _, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hy_cont t_y ht_y_mem.1) (snbExactSol α ε t_y - K) (by linarith)
    let t' := max 0 (t_y - δ / 2)
    have ht'_lt : t' < t_y := max_lt ht_y_pos (by linarith)
    have ht'_mem : t' ∈ Icc 0 t_hi := ⟨le_max_left _ _, ht'_lt.le.trans ht_y_mem.1.2⟩
    have hK_t' : K ≤ snbExactSol α ε t' := by
      have hdist : dist t' t_y < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
        linarith [le_max_right 0 (t_y - δ / 2)]
      have hb := hball ht'_mem hdist
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    exact ht'_lt.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨ht'_mem, hK_t'⟩)
  have hy_lt_before : ∀ s ∈ Ico 0 t_y, snbExactSol α ε s < K := fun s hs ↦ by
    by_contra! hge
    exact hs.2.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht_y_mem.1.2⟩, hge⟩)
  have hd_nn : 0 ≤ deriv (snbExactSol α ε) t_y := by
    by_contra! hneg
    rw [(hasDerivAt_snbExactSol hα hε ht_y_mem.1.1 ht_y_lt_snb).deriv] at hneg
    have hslope := (hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_snbExactSol hα hε ht_y_mem.1.1 ht_y_lt_snb)).mono_left
      (nhdsWithin_mono (s := Iio t_y) t_y fun _ hs ↦ (Set.mem_Iio.mp hs).ne)
    obtain ⟨s, hs_slope, hs_mem⟩ :=
      ((hslope.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT ht_y_pos)).frequently.exists
    rw [slope_def_field, hy_ty] at hs_slope
    linarith [div_pos_of_neg_of_neg (sub_neg.mpr (hy_lt_before s ⟨hs_mem.1.le, hs_mem.2⟩))
      (sub_neg.mpr hs_mem.2)]
  have hd_pos : 0 < deriv (snbExactSol α ε) t_y := by
    refine lt_of_le_of_ne hd_nn fun h0 ↦ ?_
    have hode_ty : K ^ 2 / α - driftParam 1 ε t_y = 0 := by
      have h := (hasDerivAt_snbExactSol hα hε ht_y_mem.1.1 ht_y_lt_snb).deriv
      rw [hy_ty, ← h0] at h; exact h.symm
    obtain ⟨δ, _, hball⟩ := Metric.continuousWithinAt_iff.mp (hy_cont t_y ht_y_mem.1) K hK
    let s₀ := max (t_y / 2) (t_y - δ / 2)
    have hs₀_lt : s₀ < t_y := max_lt (by linarith) (by linarith)
    have hs₀_nn : 0 ≤ s₀ := by linarith [le_max_left (t_y / 2) (t_y - δ / 2)]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (snbExactSol α ε) hs₀_lt
      (hy_cont.mono (Icc_subset_Icc hs₀_nn ht_y_mem.1.2))
      (fun s hs ↦ (hasDerivAt_snbExactSol hα hε (hs₀_nn.trans hs.1.le)
        (hs.2.trans ht_y_lt_snb)).differentiableAt.differentiableWithinAt)
    have hc_mem : c ∈ Icc 0 t_hi := ⟨hs₀_nn.trans hc.1.le, hc.2.le.trans ht_y_mem.1.2⟩
    have hc_dist : dist c t_y < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      linarith [le_max_right (t_y / 2) (t_y - δ / 2), hc.1]
    have hc_pos : 0 < snbExactSol α ε c := by
      have hb := hball hc_mem hc_dist; rw [Real.dist_eq, hy_ty] at hb
      linarith [(abs_lt.mp hb).1]
    have hc_ltK : snbExactSol α ε c < K := hy_lt_before c ⟨hs₀_nn.trans hc.1.le, hc.2⟩
    have hdc_neg : deriv (snbExactSol α ε) c < 0 := by
      rw [(hasDerivAt_snbExactSol hα hε hc_mem.1 (hc.2.trans ht_y_lt_snb)).deriv]
      have hsq : (snbExactSol α ε c) ^ 2 / α < K ^ 2 / α := by gcongr
      have hμ : driftParam 1 ε t_y < driftParam 1 ε c := by
        simp only [driftParam_apply]; nlinarith [hc.2]
      linarith
    rw [hslope, hy_ty, div_lt_iff₀ (sub_pos.mpr hs₀_lt), zero_mul] at hdc_neg
    linarith [hy_lt_before s₀ ⟨hs₀_nn, hs₀_lt⟩]
  have htip_lt : t_y < tippingTime α 1 ε 0 ω 0 K :=
    lt_tippingTime_of_forall_lt hα.le hε ht_y_pos.le fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa using hK
      · rcases eq_or_lt_of_le hs.2 with rfl | hst
        · exact (smoothedSol_lt_snbExactSol hα hε ω hs0 ht_y_lt_snb).trans_eq hy_ty
        · exact (smoothedSol_lt_snbExactSol hα hε ω hs0 (hst.trans ht_y_lt_snb)).trans
            (hy_lt_before s ⟨hs.1, hst⟩)
  refine ⟨t_y, ⟨ht_y_pos, ht_y_lt_snb⟩, isTippingAt_iff.mpr ⟨hK, hy_ty, hd_pos⟩, htip_lt, ?_⟩
  rw [tippingMu_def, driftParam_apply]
  nlinarith

end Papers.arxiv_2305_09902
