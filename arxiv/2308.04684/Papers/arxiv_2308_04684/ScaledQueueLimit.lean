module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2308_04684.ErlangASpace
public import Papers.arxiv_2308_04684.FluidLimit
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.PointProcess.ArrivalTimeChange
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Almost-Sure and $L^1$/$L^2$ Fluid Limit for the Halfin–Whitt Erlang-A Queue

Establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
functional strong law of large numbers and $L^1$/$L^2$ convergence $Q^\eta(t) / \eta \to q(t)$ for
the Halfin–Whitt scaled Erlang-A queue (`mainArxiv0809.tex` lines 168–185).

## Main declarations

- `Papers.arxiv_2308_04684.tendsto_erlangAPathCount_div_uniform_of_fslln`
- `Papers.arxiv_2308_04684.ae_tendsto_scaledQueueLength_div_uniform`
- `Papers.arxiv_2308_04684.ae_tendsto_scaledQueueLength_div`
- `Papers.arxiv_2308_04684.memLp_scaledQueueLength_two`
- `Papers.arxiv_2308_04684.tendsto_integral_scaledQueueLength_div`

## Source correspondence

- Halfin–Whitt functional strong law of large numbers and fluid queue limit (`arXiv:2308.04684v1`,
  `mainArxiv0809.tex:168-185`, citing Mandelbaum–Massey–Reiman 1998)

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04684

/-! ### 3. Almost-sure and $L^1$/$L^2$ fluid queue limit (`mainArxiv0809.tex:168-185`) -/

/-- Positivity and capacity lower bound `1 ≤ η.toNNReal * c` for `max 1 (1 / c) ≤ η`. -/
theorem one_le_toNNReal_mul_of_ge {c : ℝ≥0} (hc : 0 < c) {η : ℝ}
    (hη : max 1 (1 / (c : ℝ)) ≤ η) : 0 < η ∧ (1 : ℝ≥0) ≤ η.toNNReal * c := by
  have hη_pos : 0 < η := zero_lt_one.trans_le ((le_max_left _ _).trans hη)
  refine ⟨hη_pos, ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal η hη_pos.le]
  exact (div_le_iff₀ (show (0 : ℝ) < (c : ℝ) by exact_mod_cast hc)).mp ((le_max_right _ _).trans hη)

/-- Upper bound `a₂(v) ≤ a₂₀ + mu * C * v` on the cumulative service clock. -/
theorem erlangAPathClock₂_le_add_mul {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (lam mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (v : ℝ≥0) :
    (erlangAPathClock₂ π₁ π₂ π₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ v : ℝ) ≤
      (a₂₀ : ℝ) + (mu : ℝ) * (C : ℝ) * (v : ℝ) := by
  rw [erlangAPathClock₂_eq_add_integral hπ₁ hπ₂ hπ₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ hC v]
  have hint := intervalIntegral.integral_mono_on v.coe_nonneg
    (intervalIntegrable_comp_erlangAPathCount hπ₁ hπ₂ hπ₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ hC
      (fun k ↦ (depRate mu C k : ℝ)) v)
    intervalIntegrable_const fun _ _ ↦ by
      simp only [depRate_apply, NNReal.coe_mul, NNReal.coe_min]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) mu.coe_nonneg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint; linarith

/-- Upper bound `a₃(v) ≤ a₃₀ + theta * B * v` on the cumulative abandonment clock. -/
theorem erlangAPathClock₃_le_add_mul {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (lam mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) {B : ℝ} (v : ℝ≥0)
    (hB : ∀ s : ℝ≥0, s ≤ v →
      (erlangAPathCount π₁ π₂ π₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ s : ℝ) ≤ B) :
    (erlangAPathClock₃ π₁ π₂ π₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ v : ℝ) ≤
      (a₃₀ : ℝ) + (theta : ℝ) * B * (v : ℝ) := by
  rw [erlangAPathClock₃_eq_add_integral hπ₁ hπ₂ hπ₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ hC v]
  have hint := intervalIntegral.integral_mono_on v.coe_nonneg
    (intervalIntegrable_comp_erlangAPathCount hπ₁ hπ₂ hπ₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ hC
      (fun k ↦ (abRate theta C k : ℝ)) v)
    intervalIntegrable_const fun s hs ↦ by
      have hsv : s.toNNReal ≤ v := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
      simp only [abRate_apply, NNReal.coe_mul]
      have hsub : (((erlangAPathCount π₁ π₂ π₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ s.toNNReal : ℝ≥0) -
          C : ℝ≥0) : ℝ) ≤
          (erlangAPathCount π₁ π₂ π₃ q₀ lam mu theta C a₁₀ a₂₀ a₃₀ s.toNNReal : ℝ) := by
        exact_mod_cast tsub_le_self
      exact mul_le_mul_of_nonneg_left (hsub.trans (hB s.toNNReal hsv)) theta.coe_nonneg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint; linarith

private theorem uniform_fslln_on_Iic {N : ℝ≥0 → ℝ} (hmono : Monotone N) (h0 : N 0 = 0)
    (hlim : Tendsto (fun u : ℝ≥0 ↦ N u / (u : ℝ)) atTop (𝓝 1))
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ η : ℝ in atTop, ∀ x : ℝ≥0, (x : ℝ) ≤ η * M → |N x - (x : ℝ)| ≤ ε * η := by
  let δ : ℝ := ε / (2 * (M + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim δ hδ).mono fun u hu ↦ by rwa [Real.dist_eq] at hu)
  let U : ℝ≥0 := max U₀ 1; have hNU_nn : 0 ≤ N U := h0 ▸ hmono bot_le
  filter_upwards [eventually_ge_atTop (max 1 ((N U + (U : ℝ) + 1) / ε))] with η hη x hx
  have hηU : N U + (U : ℝ) + 1 ≤ ε * η := by
    have := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hη); linarith
  rcases le_or_gt x U with hxU | hxU
  · have hNx0 : 0 ≤ N x := h0 ▸ hmono bot_le; have hNxU : N x ≤ N U := hmono hxU
    have hxU' : (x : ℝ) ≤ (U : ℝ) := by exact_mod_cast hxU
    rw [abs_le]; constructor <;> linarith [x.coe_nonneg]
  · have hx_pos : (0 : ℝ) < (x : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ((le_max_right U₀ 1).trans hxU.le)
    have hdiv := (hU₀ x ((le_max_left U₀ 1).trans hxU.le)).le
    have hsub : |N x - (x : ℝ)| = |N x / (x : ℝ) - 1| * (x : ℝ) := by
      calc |N x - (x : ℝ)| = |(N x / (x : ℝ) - 1) * (x : ℝ)| := by
            rw [sub_mul, div_mul_cancel₀ _ hx_pos.ne', one_mul]
        _ = |N x / (x : ℝ) - 1| * (x : ℝ) := by rw [abs_mul, abs_of_pos hx_pos]
    have hδM : δ * M ≤ ε := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    calc |N x - (x : ℝ)| = |N x / (x : ℝ) - 1| * (x : ℝ) := hsub
      _ ≤ δ * (η * M) := mul_le_mul hdiv hx x.coe_nonneg hδ.le
      _ = (δ * M) * η := by ring
      _ ≤ ε * η := by nlinarith [(le_max_left _ _).trans hη]

private theorem simpleCounting_fslln_floor_Iic {π : Measure ℝ≥0} (hπ : IsSimpleCountingMeasure π)
    (hlim : Tendsto (fun u : ℝ≥0 ↦ ((π (Ioc 0 u)).toNNReal : ℝ) / (u : ℝ)) atTop (𝓝 1)) :
    Monotone (fun x : ℝ≥0 ↦ (⌊(π (Iic x)).toNNReal⌋₊ : ℝ)) ∧
      (⌊(π (Iic (0 : ℝ≥0))).toNNReal⌋₊ : ℝ) = 0 ∧
      Tendsto (fun u : ℝ≥0 ↦ (⌊(π (Iic u)).toNNReal⌋₊ : ℝ) / (u : ℝ)) atTop (𝓝 1) := by
  refine ⟨fun a b hab ↦ Nat.cast_le.mpr (Nat.floor_mono
      (ENNReal.toNNReal_mono (hπ.measure_Iic_lt_top b).ne (measure_mono (Iic_subset_Iic.mpr hab)))),
    by rw [show Iic (0 : ℝ≥0) = {0} from by ext y; simp, hπ.apply_singleton_zero]; simp,
    hlim.congr fun u ↦ ?_⟩
  have hu : ((π (Ioc 0 u)).toNNReal : ℝ) = (⌊(π (Iic u)).toNNReal⌋₊ : ℝ) := by
    rw [hπ.measure_Ioc_zero_eq_Iic]
    exact_mod_cast (congr_arg ENNReal.toNNReal (hπ.natCast_floor_toNNReal_Iic u).symm).trans
      (ENNReal.toNNReal_natCast _)
  rw [hu]

private theorem gronwall_step_bound {T δ B L : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hL : 0 ≤ L) {e : ℝ → ℝ} (hbdd : ∀ u ∈ Icc 0 T, 0 ≤ e u ∧ e u ≤ B)
    (hint : ∀ u ∈ Icc 0 T, IntervalIntegrable e volume 0 u)
    (hineq : ∀ u ∈ Icc 0 T, e u ≤ δ + L * ∫ s in (0 : ℝ)..u, e s) :
    ∀ u ∈ Icc 0 T, e u ≤ δ * Real.exp (L * T) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · intro u hu; simpa using hineq u hu
  have hpicard : ∀ (k : ℕ) (u : ℝ), u ∈ Icc 0 T →
      e u ≤ δ * Real.exp (L * u) + B * ((L * u) ^ k / (k.factorial : ℝ)) := by
    intro k; induction k with
    | zero =>
      intro u hu
      simpa using (hbdd u hu).2.trans (le_add_of_nonneg_left (by positivity : 0 ≤ δ * Real.exp _))
    | succ k ih =>
      intro u hu
      let rhs : ℝ → ℝ := fun s ↦ δ * Real.exp (L * s) + B * ((L * s) ^ k / (k.factorial : ℝ))
      have hmono := intervalIntegral.integral_mono_on hu.1 (hint u hu)
        ((by fun_prop : Continuous rhs).intervalIntegrable 0 u)
        fun s hs ↦ ih s ⟨hs.1, hs.2.trans hu.2⟩
      have hexp_int : L * ∫ s in (0 : ℝ)..u, Real.exp (L * s) = Real.exp (L * u) - 1 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ Real.exp (L * s) / L) (f' := fun s ↦ Real.exp (L * s))
          (fun s _ ↦ by
            simpa [mul_one, mul_div_cancel_right₀ _ hL_pos.ne'] using
              ((hasDerivAt_id s).const_mul L).exp.div_const L)
          ((by fun_prop : Continuous fun s ↦ Real.exp (L * s)).intervalIntegrable 0 u)
        rw [hftc, mul_zero, Real.exp_zero]; field_simp [hL_pos.ne']
      have hpow_int : L * ∫ s in (0 : ℝ)..u, (L * s) ^ k / (k.factorial : ℝ) =
          (L * u) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hrew : (fun s : ℝ ↦ (L * s) ^ k / (k.factorial : ℝ)) =
            fun s ↦ (L ^ k / (k.factorial : ℝ)) * s ^ k := by ext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_pow]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]; field_simp; ring
      have hrhs_int : L * ∫ s in (0 : ℝ)..u, rhs s =
          δ * (Real.exp (L * u) - 1) + B * ((L * u) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        have hadd := intervalIntegral.integral_add (μ := volume)
          ((by fun_prop : Continuous fun s ↦ δ * Real.exp (L * s)).intervalIntegrable 0 u)
          ((by fun_prop : Continuous fun s ↦
            B * ((L * s) ^ k / (k.factorial : ℝ))).intervalIntegrable 0 u)
        change L * (∫ s in (0 : ℝ)..u,
          (δ * Real.exp (L * s) + B * ((L * s) ^ k / (k.factorial : ℝ)))) = _
        rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        linear_combination δ * hexp_int + B * hpow_int
      calc e u ≤ δ + L * ∫ s in (0 : ℝ)..u, e s := hineq u hu
        _ ≤ δ + L * ∫ s in (0 : ℝ)..u, rhs s := by gcongr
        _ = δ * Real.exp (L * u) + B * ((L * u) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          rw [hrhs_int]; ring
  intro u hu; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let k : ℕ := ⌈B * Real.exp (2 * (L * T)) / ε⌉₊
  have h2pow : (2 * (L * T)) ^ k / (k.factorial : ℝ) ≤ Real.exp (2 * (L * T)) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (k + 1))
  have hk_lt : (k : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast k.lt_two_pow_self
  have hk_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have htail_u : B * ((L * u) ^ k / (k.factorial : ℝ)) ≤ ε := by
    have htail_T : (L * T) ^ k / (k.factorial : ℝ) ≤ Real.exp (2 * (L * T)) / (2 ^ k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      calc ((L * T) ^ k / (k.factorial : ℝ)) * (2 ^ k : ℝ) =
            (2 * (L * T)) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ Real.exp (2 * (L * T)) := h2pow
    have huT : (L * u) ^ k / (k.factorial : ℝ) ≤ (L * T) ^ k / (k.factorial : ℝ) := by
      gcongr
      · exact mul_nonneg hL hu.1
      · exact hu.2
    have h2ge : B * Real.exp (2 * (L * T)) ≤ ε * (2 ^ k : ℝ) := by
      have := (div_le_iff₀ hε).mp ((Nat.le_ceil _ : _ ≤ (k : ℝ)).trans hk_lt.le); linarith
    calc B * ((L * u) ^ k / (k.factorial : ℝ)) ≤ B * (Real.exp (2 * (L * T)) / (2 ^ k : ℝ)) :=
          mul_le_mul_of_nonneg_left (huT.trans htail_T) hB
      _ = (B * Real.exp (2 * (L * T))) / (2 ^ k : ℝ) := by ring
      _ ≤ (ε * (2 ^ k : ℝ)) / (2 ^ k : ℝ) := by gcongr
      _ = ε := mul_div_cancel_right₀ ε hk_pos.ne'
  have hexp_u : Real.exp (L * u) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hL)
  calc e u ≤ δ * Real.exp (L * u) + B * ((L * u) ^ k / (k.factorial : ℝ)) := hpicard k u hu
    _ ≤ δ * Real.exp (L * T) + ε := add_le_add (mul_le_mul_of_nonneg_left hexp_u hδ) htail_u

private theorem scaled_drift_eq (lam mu theta c : ℝ≥0) {η : ℝ} (hη : 0 < η) (q : ℕ) :
    (η * (lam : ℝ) - (depRate mu (η.toNNReal * c) q : ℝ) -
        (abRate theta (η.toNNReal * c) q : ℝ)) / η =
      erlangAFluidDrift lam mu theta c ((q : ℝ) / η) := by
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  simp only [erlangAFluidDrift_apply, depRate_apply, abRate_apply, NNReal.coe_mul,
    NNReal.coe_min, NNReal.coe_natCast, hη_coe]
  have hmin_div : min (q : ℝ) (η * (c : ℝ)) / η = min ((q : ℝ) / η) (c : ℝ) := by
    rcases le_total (q : ℝ) (η * (c : ℝ)) with hle | hge
    · rw [min_eq_left hle, min_eq_left ((div_le_iff₀ hη).mpr (by linarith))]
    · rw [min_eq_right hge, min_eq_right ((le_div_iff₀ hη).mpr (by linarith)),
        mul_div_cancel_left₀ _ hη.ne']
  have htsub_coe : (((q : ℝ≥0) - η.toNNReal * c : ℝ≥0) : ℝ) = max ((q : ℝ) - η * (c : ℝ)) 0 := by
    rcases le_total (η.toNNReal * c) (q : ℝ≥0) with hle | hge
    · rw [NNReal.coe_sub hle, NNReal.coe_natCast, NNReal.coe_mul, hη_coe,
        max_eq_left (sub_nonneg.mpr (by rw [← hη_coe]; exact_mod_cast hle))]
    · rw [tsub_eq_zero_of_le hge, NNReal.coe_zero,
        max_eq_right (sub_nonpos.mpr (by rw [← hη_coe]; exact_mod_cast hge))]
  have hmax_div : max ((q : ℝ) - η * (c : ℝ)) 0 / η = max ((q : ℝ) / η - (c : ℝ)) 0 := by
    rcases le_total (η * (c : ℝ)) (q : ℝ) with hle | hge
    · rw [max_eq_left (sub_nonneg.mpr hle),
        max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hη).mpr (by linarith))),
        sub_div, mul_div_cancel_left₀ _ hη.ne']
    · rw [max_eq_right (sub_nonpos.mpr hge),
        max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hη).mpr (by linarith))), zero_div]
  rw [htsub_coe, sub_div, sub_div, mul_div_cancel_left₀ _ hη.ne', mul_div_assoc, mul_div_assoc,
    hmin_div, hmax_div]

private theorem fluidQueueLength_integral_eq {q₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) {s : ℝ} (hs : 0 ≤ s) :
    fluidQueueLength q₀ lam mu theta c s =
      q₀ + ∫ r in (0 : ℝ)..s, erlangAFluidDrift lam mu theta c
        (fluidQueueLength q₀ lam mu theta c r) := by
  have hq_cont := continuous_fluidQueueLength (q₀ := q₀) (lam := lam) (c := c) hmu hθ
  have hint_d : IntervalIntegrable
      (fun r ↦ erlangAFluidDrift lam mu theta c (fluidQueueLength q₀ lam mu theta c r))
      volume 0 s :=
    ((lipschitzWith_erlangAFluidDrift lam mu theta c).continuous.comp hq_cont).intervalIntegrable
      0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hq_cont.continuousOn
    (fun r hr ↦ by
      rw [min_eq_left hs] at hr
      exact (hasDerivWithinAt_fluidQueueLength hmu hθ hr.1.le).mono
        fun y (hy : r < y) ↦ (hr.1.trans hy).le)
    hint_d
  rw [hftc, fluidQueueLength_zero hmu hθ]; ring

private theorem step_residual_bound {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃)
    {q₀Nat : ℕ} {q₀_lim η δ M₁ M₂ M₃ Q_max : ℝ} (hη : 0 < η)
    {lam mu theta c a₁₀ a₂₀ a₃₀ T : ℝ≥0} (hC : 1 ≤ η.toNNReal * c)
    (ha₁ : (a₁₀ : ℝ) ≤ η * M₁) (ha₂ : (a₂₀ : ℝ) ≤ η * M₂) (ha₃ : (a₃₀ : ℝ) ≤ η * M₃)
    (hc₁_ub : (a₁₀ : ℝ) + η * (lam : ℝ) * (T : ℝ) ≤ η * M₁)
    (hc₂_ub : (a₂₀ : ℝ) + (mu : ℝ) * η * (c : ℝ) * (T : ℝ) ≤ η * M₂)
    (hc₃_ub : (a₃₀ : ℝ) + (theta : ℝ) * η * Q_max * (T : ℝ) ≤ η * M₃)
    (hq₀_δ : |(q₀Nat : ℝ) / η - q₀_lim| ≤ δ / 7)
    (hQ_ub : ∀ v : ℝ≥0, v ≤ T →
      (erlangAPathCount π₁ π₂ π₃ q₀Nat (η.toNNReal * lam) mu theta (η.toNNReal * c)
        a₁₀ a₂₀ a₃₀ v : ℝ) / η ≤ Q_max)
    (hfs₁ : ∀ x : ℝ≥0, (x : ℝ) ≤ η * M₁ →
      |((⌊(π₁ (Iic x)).toNNReal⌋₊ : ℝ)) - (x : ℝ)| ≤ (δ / 7) * η)
    (hfs₂ : ∀ x : ℝ≥0, (x : ℝ) ≤ η * M₂ →
      |((⌊(π₂ (Iic x)).toNNReal⌋₊ : ℝ)) - (x : ℝ)| ≤ (δ / 7) * η)
    (hfs₃ : ∀ x : ℝ≥0, (x : ℝ) ≤ η * M₃ →
      |((⌊(π₃ (Iic x)).toNNReal⌋₊ : ℝ)) - (x : ℝ)| ≤ (δ / 7) * η)
    {v : ℝ≥0} (hv : v ≤ T) :
    |(erlangAPathCount π₁ π₂ π₃ q₀Nat (η.toNNReal * lam) mu theta (η.toNNReal * c)
          a₁₀ a₂₀ a₃₀ v : ℝ) / η -
        (q₀_lim + ∫ s in (0 : ℝ)..(v : ℝ), erlangAFluidDrift lam mu theta c
          ((erlangAPathCount π₁ π₂ π₃ q₀Nat (η.toNNReal * lam) mu theta (η.toNNReal * c)
            a₁₀ a₂₀ a₃₀ s.toNNReal : ℝ) / η))| ≤ δ := by
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  have hv' : (v : ℝ) ≤ (T : ℝ) := by exact_mod_cast hv
  set Qnat := erlangAPathCount π₁ π₂ π₃ q₀Nat (η.toNNReal * lam) mu theta (η.toNNReal * c)
    a₁₀ a₂₀ a₃₀
  set c₁ : ℝ≥0 := a₁₀ + (η.toNNReal * lam) * v
  set c₂ : ℝ≥0 := erlangAPathClock₂ π₁ π₂ π₃ q₀Nat (η.toNNReal * lam) mu theta (η.toNNReal * c)
    a₁₀ a₂₀ a₃₀ v
  set c₃ : ℝ≥0 := erlangAPathClock₃ π₁ π₂ π₃ q₀Nat (η.toNNReal * lam) mu theta (η.toNNReal * c)
    a₁₀ a₂₀ a₃₀ v
  obtain ⟨⟨hm_a1, hm_a2, hm_a3⟩, hcons⟩ := erlangAPath_poisson_eq_nat_offset hπ₁ hπ₂ hπ₃ q₀Nat
    (η.toNNReal * lam) mu theta (η.toNNReal * c) a₁₀ a₂₀ a₃₀ hC v
  have hcons_real : (Qnat v : ℝ) = (q₀Nat : ℝ) +
      ((⌊(π₁ (Iic c₁)).toNNReal⌋₊ : ℝ) - (⌊(π₁ (Iic a₁₀)).toNNReal⌋₊ : ℝ)) -
      ((⌊(π₂ (Iic c₂)).toNNReal⌋₊ : ℝ) - (⌊(π₂ (Iic a₂₀)).toNNReal⌋₊ : ℝ)) -
      ((⌊(π₃ (Iic c₃)).toNNReal⌋₊ : ℝ) - (⌊(π₃ (Iic a₃₀)).toNNReal⌋₊ : ℝ)) := by
    have hcast := congr_arg (Nat.cast : ℕ → ℝ) hcons
    push_cast [Nat.cast_sub hm_a1, Nat.cast_sub hm_a2, Nat.cast_sub hm_a3] at hcast
    dsimp only [Qnat, c₁, c₂, c₃] at hcast ⊢; linarith
  have hc₁_le : (c₁ : ℝ) ≤ η * M₁ := by
    dsimp only [c₁]; push_cast; rw [hη_coe]
    linarith [mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ η * (lam : ℝ))]
  have hc₂_le : (c₂ : ℝ) ≤ η * M₂ := by
    have h1 := erlangAPathClock₂_le_add_mul hπ₁ hπ₂ hπ₃ q₀Nat (η.toNNReal * lam) mu theta
      (η.toNNReal * c) a₁₀ a₂₀ a₃₀ hC v
    rw [NNReal.coe_mul, hη_coe] at h1
    linarith [mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ (mu : ℝ) * η * (c : ℝ))]
  have hc₃_le : (c₃ : ℝ) ≤ η * M₃ := by
    have h1 := erlangAPathClock₃_le_add_mul hπ₁ hπ₂ hπ₃ q₀Nat (η.toNNReal * lam) mu theta
      (η.toNNReal * c) a₁₀ a₂₀ a₃₀ hC (B := η * Q_max) v fun s hs ↦ by
        have := (div_le_iff₀ hη).mp (hQ_ub s (hs.trans hv)); linarith
    have hQ0 : 0 ≤ Q_max := le_trans (by positivity) (hQ_ub 0 bot_le)
    linarith [mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ (theta : ℝ) * η * Q_max)]
  have hdrift_int : ((c₁ : ℝ) - (a₁₀ : ℝ) - ((c₂ : ℝ) - (a₂₀ : ℝ)) - ((c₃ : ℝ) - (a₃₀ : ℝ))) / η =
      ∫ s in (0 : ℝ)..(v : ℝ), erlangAFluidDrift lam mu theta c ((Qnat s.toNNReal : ℝ) / η) := by
    have hc₁_d : (c₁ : ℝ) - (a₁₀ : ℝ) = ∫ _ in (0 : ℝ)..(v : ℝ), η * (lam : ℝ) := by
      dsimp only [c₁]; push_cast; rw [hη_coe, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hc₂_d : (c₂ : ℝ) - (a₂₀ : ℝ) = ∫ s in (0 : ℝ)..(v : ℝ),
        (depRate mu (η.toNNReal * c) (Qnat s.toNNReal) : ℝ) := by
      dsimp only [c₂]
      linarith [erlangAPathClock₂_eq_add_integral hπ₁ hπ₂ hπ₃ q₀Nat (η.toNNReal * lam) mu theta
        (η.toNNReal * c) a₁₀ a₂₀ a₃₀ hC v]
    have hc₃_d : (c₃ : ℝ) - (a₃₀ : ℝ) = ∫ s in (0 : ℝ)..(v : ℝ),
        (abRate theta (η.toNNReal * c) (Qnat s.toNNReal) : ℝ) := by
      dsimp only [c₃]
      linarith [erlangAPathClock₃_eq_add_integral hπ₁ hπ₂ hπ₃ q₀Nat (η.toNNReal * lam) mu theta
        (η.toNNReal * c) a₁₀ a₂₀ a₃₀ hC v]
    have hi₁ : IntervalIntegrable (fun _ : ℝ ↦ η * (lam : ℝ)) volume 0 (v : ℝ) :=
      intervalIntegrable_const
    have hi₂ := intervalIntegrable_comp_erlangAPathCount hπ₁ hπ₂ hπ₃ q₀Nat (η.toNNReal * lam)
      mu theta (η.toNNReal * c) a₁₀ a₂₀ a₃₀ hC (fun k ↦ (depRate mu (η.toNNReal * c) k : ℝ)) v
    have hi₃ := intervalIntegrable_comp_erlangAPathCount hπ₁ hπ₂ hπ₃ q₀Nat (η.toNNReal * lam)
      mu theta (η.toNNReal * c) a₁₀ a₂₀ a₃₀ hC (fun k ↦ (abRate theta (η.toNNReal * c) k : ℝ)) v
    rw [hc₁_d, hc₂_d, hc₃_d, ← intervalIntegral.integral_sub hi₁ hi₂,
      ← intervalIntegral.integral_sub (hi₁.sub hi₂) hi₃, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun s _ ↦
      scaled_drift_eq lam mu theta c hη (Qnat s.toNNReal)
  have hb1a := hfs₁ _ hc₁_le; have hb1b := hfs₁ _ ha₁
  have hb2a := hfs₂ _ hc₂_le; have hb2b := hfs₂ _ ha₂
  have hb3a := hfs₃ _ hc₃_le; have hb3b := hfs₃ _ ha₃
  rw [← hdrift_int, hcons_real]
  set E : ℝ := ((⌊(π₁ (Iic c₁)).toNNReal⌋₊ : ℝ) - (c₁ : ℝ)) -
    ((⌊(π₁ (Iic a₁₀)).toNNReal⌋₊ : ℝ) - (a₁₀ : ℝ)) -
    (((⌊(π₂ (Iic c₂)).toNNReal⌋₊ : ℝ) - (c₂ : ℝ)) -
      ((⌊(π₂ (Iic a₂₀)).toNNReal⌋₊ : ℝ) - (a₂₀ : ℝ))) -
    (((⌊(π₃ (Iic c₃)).toNNReal⌋₊ : ℝ) - (c₃ : ℝ)) -
      ((⌊(π₃ (Iic a₃₀)).toNNReal⌋₊ : ℝ) - (a₃₀ : ℝ)))
  rw [show ((q₀Nat : ℝ) +
        ((⌊(π₁ (Iic c₁)).toNNReal⌋₊ : ℝ) - (⌊(π₁ (Iic a₁₀)).toNNReal⌋₊ : ℝ)) -
        ((⌊(π₂ (Iic c₂)).toNNReal⌋₊ : ℝ) - (⌊(π₂ (Iic a₂₀)).toNNReal⌋₊ : ℝ)) -
        ((⌊(π₃ (Iic c₃)).toNNReal⌋₊ : ℝ) - (⌊(π₃ (Iic a₃₀)).toNNReal⌋₊ : ℝ))) / η -
      (q₀_lim + ((c₁ : ℝ) - (a₁₀ : ℝ) - ((c₂ : ℝ) - (a₂₀ : ℝ)) -
        ((c₃ : ℝ) - (a₃₀ : ℝ))) / η) = ((q₀Nat : ℝ) / η - q₀_lim) + E / η by dsimp only [E]; ring]
  have hE : |E| ≤ 6 * (δ / 7) * η := by
    dsimp only [E]; rw [abs_le] at hb1a hb1b hb2a hb2b hb3a hb3b ⊢; constructor <;> linarith
  have hEdiv : |E / η| ≤ 6 * (δ / 7) := by
    rw [abs_div, abs_of_pos hη, div_le_iff₀ hη]; exact hE
  exact (abs_add_le _ _).trans (by linarith)

/-- General deterministic Halfin–Whitt pathwise fluid convergence on `[0, T]` with arbitrary
`O(η)` initial clock offsets `(a₁₀, a₂₀, a₃₀)` and scaled initial queue `q₀_η / η → q₀_lim`. -/
theorem tendsto_erlangAPathCount_div_uniform_of_fslln {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃)
    (hslln₁ : Tendsto (fun u : ℝ≥0 ↦ ((π₁ (Ioc 0 u)).toNNReal : ℝ) / (u : ℝ)) atTop (𝓝 1))
    (hslln₂ : Tendsto (fun u : ℝ≥0 ↦ ((π₂ (Ioc 0 u)).toNNReal : ℝ) / (u : ℝ)) atTop (𝓝 1))
    (hslln₃ : Tendsto (fun u : ℝ≥0 ↦ ((π₃ (Ioc 0 u)).toNNReal : ℝ) / (u : ℝ)) atTop (𝓝 1))
    {q₀_η : ℝ → ℕ} {q₀_lim : ℝ} (hq₀ : Tendsto (fun η : ℝ ↦ (q₀_η η : ℝ) / η) atTop (𝓝 q₀_lim))
    (lam : ℝ≥0) {mu theta c : ℝ≥0} (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c)
    {a₁₀ a₂₀ a₃₀ : ℝ → ℝ≥0} {A_max : ℝ} (hA_nonneg : 0 ≤ A_max)
    (ha : ∀ᶠ η : ℝ in atTop, (a₁₀ η : ℝ) ≤ η * A_max ∧ (a₂₀ η : ℝ) ≤ η * A_max ∧
      (a₃₀ η : ℝ) ≤ η * A_max)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : ℝ in atTop, ∀ u : ℝ≥0, u ≤ T →
      |(erlangAPathCount π₁ π₂ π₃ (q₀_η η) (η.toNNReal * lam) mu theta (η.toNNReal * c)
          (a₁₀ η) (a₂₀ η) (a₃₀ η) u : ℝ) / η -
        fluidQueueLength q₀_lim lam mu theta c u| ≤ ε := by
  obtain ⟨hm₁, h0₁, hl₁⟩ := simpleCounting_fslln_floor_Iic hπ₁ hslln₁
  obtain ⟨hm₂, h0₂, hl₂⟩ := simpleCounting_fslln_floor_Iic hπ₂ hslln₂
  obtain ⟨hm₃, h0₃, hl₃⟩ := simpleCounting_fslln_floor_Iic hπ₃ hslln₃
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have hθ' : (0 : ℝ) < (theta : ℝ) := by exact_mod_cast hθ
  let L : ℝ := max |(mu : ℝ)| |(theta : ℝ)|; have hL : 0 ≤ L := by positivity
  let δ : ℝ := ε / (2 * Real.exp (L * (T : ℝ))); have hδ : 0 < δ := by positivity
  let M₁ : ℝ := A_max + (lam : ℝ) * (T : ℝ); let Q_max : ℝ := |q₀_lim| + M₁ + 2
  let M₂ : ℝ := A_max + (mu : ℝ) * (c : ℝ) * (T : ℝ)
  let M₃ : ℝ := A_max + (theta : ℝ) * Q_max * (T : ℝ)
  have hq_cont := continuous_fluidQueueLength (q₀ := q₀_lim) (lam := lam) (c := c) hmu' hθ'
  obtain ⟨Bq, hBq⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
    hq_cont.continuousOn
  have hq₀_ev : ∀ᶠ η : ℝ in atTop, |(q₀_η η : ℝ) / η - q₀_lim| ≤ δ / 7 ∧
      |(q₀_η η : ℝ) / η - q₀_lim| ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hq₀ (min (δ / 7) 1) (by positivity))] with η hη
    rw [Real.dist_eq] at hη; exact ⟨hη.le.trans (min_le_left _ _), hη.le.trans (min_le_right _ _)⟩
  filter_upwards [eventually_ge_atTop (max 1 (1 / (c : ℝ))), ha, hq₀_ev,
    uniform_fslln_on_Iic hm₁ h0₁ hl₁ (by positivity : 0 ≤ M₁) (by positivity : 0 < min (δ / 7) 1),
    uniform_fslln_on_Iic hm₂ h0₂ hl₂ (by positivity : 0 ≤ M₂) (by positivity : 0 < δ / 7),
    uniform_fslln_on_Iic hm₃ h0₃ hl₃ (by positivity : 0 ≤ M₃) (by positivity : 0 < δ / 7)]
    with η hη_ge ⟨ha₁, ha₂, ha₃⟩ ⟨hq₀_δ, hq₀_1⟩ hfs₁ hfs₂ hfs₃
  obtain ⟨hη_pos, hC⟩ := one_le_toNNReal_mul_of_ge hc hη_ge
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
  set Qnat : ℝ≥0 → ℕ := erlangAPathCount π₁ π₂ π₃ (q₀_η η) (η.toNNReal * lam) mu theta
    (η.toNNReal * c) (a₁₀ η) (a₂₀ η) (a₃₀ η)
  let q : ℝ → ℝ := fluidQueueLength q₀_lim lam mu theta c
  have hQ_ub : ∀ v : ℝ≥0, v ≤ T → (Qnat v : ℝ) / η ≤ Q_max := fun v hv ↦ by
    have hv' : (v : ℝ) ≤ (T : ℝ) := by exact_mod_cast hv
    have hc1_le : ((a₁₀ η + (η.toNNReal * lam) * v : ℝ≥0) : ℝ) ≤ η * M₁ := by
      push_cast; rw [hη_coe]; dsimp only [M₁]
      linarith [mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ η * (lam : ℝ))]
    have hpoiss := (erlangAPath_poisson_eq_nat_offset hπ₁ hπ₂ hπ₃ (q₀_η η) (η.toNNReal * lam)
      mu theta (η.toNNReal * c) (a₁₀ η) (a₂₀ η) (a₃₀ η) hC v).2
    have hle_nat : Qnat v ≤ q₀_η η + ⌊(π₁ (Iic (a₁₀ η + (η.toNNReal * lam) * v))).toNNReal⌋₊ := by
      dsimp only [Qnat]; omega
    have hN1 := (abs_le.mp (hfs₁ _ hc1_le)).2
    have hmin1 : min (δ / 7) 1 ≤ 1 := min_le_right _ _
    have hq₀_mul : (q₀_η η : ℝ) ≤ (|q₀_lim| + 1) * η := (div_le_iff₀ hη_pos).mp
      (by have := (abs_le.mp hq₀_1).2; linarith [le_abs_self q₀_lim])
    have hcast_le : (Qnat v : ℝ) ≤ (q₀_η η : ℝ) +
        (⌊(π₁ (Iic (a₁₀ η + (η.toNNReal * lam) * v))).toNNReal⌋₊ : ℝ) := by exact_mod_cast hle_nat
    rw [div_le_iff₀ hη_pos]; dsimp only [Q_max]; nlinarith
  have hstep_eq : ∀ v : ℝ≥0, v ≤ T →
      |(Qnat v : ℝ) / η - (q₀_lim + ∫ s in (0 : ℝ)..(v : ℝ),
          erlangAFluidDrift lam mu theta c ((Qnat s.toNNReal : ℝ) / η))| ≤ δ := fun v hv ↦
    step_residual_bound hπ₁ hπ₂ hπ₃ hη_pos hC
      (ha₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hη_pos.le))
      (ha₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hη_pos.le))
      (ha₃.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hη_pos.le))
      (show _ ≤ η * (A_max + (lam : ℝ) * (T : ℝ)) by linarith)
      (show _ ≤ η * (A_max + (mu : ℝ) * (c : ℝ) * (T : ℝ)) by linarith)
      (show _ ≤ η * (A_max + (theta : ℝ) * Q_max * (T : ℝ)) by linarith)
      hq₀_δ hQ_ub
      (fun x hx ↦ (hfs₁ x hx).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hη_pos.le))
      hfs₂ hfs₃ hv
  let e : ℝ → ℝ := fun s ↦ |(Qnat s.toNNReal : ℝ) / η - q s|
  have he_bdd : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), 0 ≤ e s ∧ e s ≤ Q_max + max Bq 0 := fun s hs ↦ by
    refine ⟨abs_nonneg _, (abs_sub _ _).trans ?_⟩
    have hs_v : s.toNNReal ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
    have h1 : |(Qnat s.toNNReal : ℝ) / η| ≤ Q_max := by
      rw [abs_of_nonneg (by positivity)]; exact hQ_ub s.toNNReal hs_v
    have h2 : |q s| ≤ max Bq 0 := (Real.norm_eq_abs (q s) ▸ hBq s hs).trans (le_max_left _ _)
    linarith
  have he_int : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), IntervalIntegrable e volume 0 s := fun s hs ↦ by
    have hQi := intervalIntegrable_comp_erlangAPathCount hπ₁ hπ₂ hπ₃ (q₀_η η)
      (η.toNNReal * lam) mu theta (η.toNNReal * c) (a₁₀ η) (a₂₀ η) (a₃₀ η) hC
      (fun k ↦ (k : ℝ) / η) s.toNNReal
    rw [Real.coe_toNNReal s hs.1] at hQi; exact (hQi.sub (hq_cont.intervalIntegrable 0 s)).norm
  have he_ineq : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), e s ≤ δ + L * ∫ r in (0 : ℝ)..s, e r := fun s hs ↦ by
    have hs_v : s.toNNReal ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
    have hst := hstep_eq s.toNNReal hs_v; rw [Real.coe_toNNReal s hs.1] at hst
    have hiQ := intervalIntegrable_comp_erlangAPathCount hπ₁ hπ₂ hπ₃ (q₀_η η)
      (η.toNNReal * lam) mu theta (η.toNNReal * c) (a₁₀ η) (a₂₀ η) (a₃₀ η) hC
      (fun k ↦ erlangAFluidDrift lam mu theta c ((k : ℝ) / η)) s.toNNReal
    rw [Real.coe_toNNReal s hs.1] at hiQ
    have hiq : IntervalIntegrable (fun r ↦ erlangAFluidDrift lam mu theta c (q r)) volume 0 s :=
      ((lipschitzWith_erlangAFluidDrift lam mu theta c).continuous.comp hq_cont).intervalIntegrable
        0 s
    have hdiff_int : |(∫ r in (0 : ℝ)..s, erlangAFluidDrift lam mu theta c
          ((Qnat r.toNNReal : ℝ) / η)) -
        ∫ r in (0 : ℝ)..s, erlangAFluidDrift lam mu theta c (q r)| ≤
        L * ∫ r in (0 : ℝ)..s, e r := by
      rw [← intervalIntegral.integral_sub hiQ hiq, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hs.1 (hiQ.sub hiq).norm
        ((he_int s hs).const_mul L) fun r _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_erlangAFluidDrift_sub_le lam mu theta c _ _
    set I₁ := ∫ r in (0 : ℝ)..s, erlangAFluidDrift lam mu theta c ((Qnat r.toNNReal : ℝ) / η)
    set I₂ := ∫ r in (0 : ℝ)..s, erlangAFluidDrift lam mu theta c (q r)
    have htri : e s ≤ |(Qnat s.toNNReal : ℝ) / η - (q₀_lim + I₁)| + |I₁ - I₂| := by
      dsimp only [e]; rw [show q s = q₀_lim + I₂ from fluidQueueLength_integral_eq hmu' hθ' hs.1]
      calc |(Qnat s.toNNReal : ℝ) / η - (q₀_lim + I₂)|
          = |((Qnat s.toNNReal : ℝ) / η - (q₀_lim + I₁)) + (I₁ - I₂)| := by ring_nf
        _ ≤ |(Qnat s.toNNReal : ℝ) / η - (q₀_lim + I₁)| + |I₁ - I₂| := abs_add_le _ _
    linarith
  have hgron := gronwall_step_bound T.coe_nonneg hδ.le (by positivity) hL he_bdd he_int he_ineq
  intro u hu
  have h1 := hgron (u : ℝ) ⟨u.coe_nonneg, by exact_mod_cast hu⟩
  dsimp only [e] at h1; rw [Real.toNNReal_coe] at h1
  have hδexp : δ * Real.exp (L * (T : ℝ)) = ε / 2 := by
    dsimp only [δ]; have hexp_ne : Real.exp (L * (T : ℝ)) ≠ 0 := (Real.exp_pos _).ne'; field_simp
  linarith

/-- Scaling limit `⌊η * q₀⌋₊ / η → q₀` as `η → ∞`. -/
theorem tendsto_natFloor_mul_div (q₀ : ℝ≥0) :
    Tendsto (fun η : ℝ ↦ (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) / η) atTop (𝓝 (q₀ : ℝ)) := by
  by_cases hq0 : q₀ = 0
  · subst hq0; simp
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop (max 1 (1 / ε))] with η hη
  have hη_pos : 0 < η := zero_lt_one.trans ((le_max_left _ _).trans_lt hη)
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
  have hle : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) ≤ (q₀ : ℝ) * η := by
    have h2 : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) ≤ ((η.toNNReal * q₀ : ℝ≥0) : ℝ) := by
      exact_mod_cast (Nat.floor_le bot_le : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ≥0) ≤ _)
    rw [NNReal.coe_mul, hη_coe] at h2; linarith
  have hlt : η * (q₀ : ℝ) < (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) + 1 := by
    have h2 : ((η.toNNReal * q₀ : ℝ≥0) : ℝ) < (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) + 1 := by
      exact_mod_cast (Nat.lt_floor_add_one (η.toNNReal * q₀))
    rwa [NNReal.coe_mul, hη_coe] at h2
  have h1ε : 1 / η < ε := (div_lt_iff₀ hη_pos).mpr
    (((div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hη)).trans_eq (mul_comm _ _))
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith [(div_le_iff₀ hη_pos).mpr hle]⟩
  have : (q₀ : ℝ) - 1 / η < (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) / η := by
    rw [lt_div_iff₀ hη_pos, sub_mul, div_mul_cancel₀ _ hη_pos.ne']; linarith
  linarith

/-- Almost-sure uniform fluid queue convergence on compact time horizons `[0, T]`. -/
theorem ae_tendsto_scaledQueueLength_div_uniform {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (T : ℝ≥0) :
    ∀ᵐ ω ∂erlangAMeasure mu, ∀ ε > 0, ∀ᶠ η : ℝ in atTop, ∀ u : ℝ≥0, u ≤ T →
      |(scaledQueueLength q₀ lam mu theta c η.toNNReal u ω : ℝ) / η -
        fluidQueueLength q₀ lam mu theta c u| ≤ ε := by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have := isProbabilityMeasure_erlangAMeasure hmu'
  filter_upwards [ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_arrivalPRM hmu'),
    ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_servicePRM hmu'),
    ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_abandonPRM hmu')] with ω ⟨hπ₁, hs₁⟩ ⟨hπ₂, hs₂⟩ ⟨hπ₃, hs₃⟩ ε hε
  refine (tendsto_erlangAPathCount_div_uniform_of_fslln hπ₁ hπ₂ hπ₃ hs₁ hs₂ hs₃
    (tendsto_natFloor_mul_div q₀) lam hmu hθ hc (a₁₀ := fun _ ↦ 0) (a₂₀ := fun _ ↦ 0)
    (a₃₀ := fun _ ↦ 0) le_rfl (Eventually.of_forall fun _ ↦ by simp) T hε).mono fun η hη u hu ↦ ?_
  simpa only [scaledQueueLength_apply, scaledQueueLengthWithInit_apply, hπ₁.cleanLocallyFinite_eq,
    hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq] using hη u hu

/-- Almost-sure fluid limit for the Halfin–Whitt scaled Erlang-A queue: $Q^\eta(t) / \eta \to
q(t)$ almost surely as $\eta \to \infty$. -/
theorem ae_tendsto_scaledQueueLength_div {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    ∀ᵐ ω ∂erlangAMeasure mu,
      Tendsto (fun η : ℝ ↦ (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η)
        atTop (𝓝 (fluidQueueLength q₀ lam mu theta c t)) := by
  filter_upwards [ae_tendsto_scaledQueueLength_div_uniform (q₀ := q₀) (lam := lam) hmu hθ hc t]
    with ω hω
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ (hω (ε / 2) (half_pos hε)).mono fun η hη ↦ ?_
  rw [Real.dist_eq]; exact (hη t le_rfl).trans_lt (half_lt_self hε)

private theorem memLp_div_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (a : ℝ) : MemLp (fun ω ↦ f ω / a) p P := by
  simpa only [div_eq_inv_mul] using hf.const_mul a⁻¹

/-- Real-cast Poisson law `Po(ℝ, t - s)` of unit-rate PRM counts on `(s, t]`. -/
theorem hasLaw_prm_Ioc_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} (hN : IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • nnvolume))
    (s t : ℝ≥0) :
    HasLaw (fun ω ↦ (⌊(N ω (Ioc s t)).toNNReal⌋₊ : ℝ)) Po(ℝ, t - s) P := by
  have hlaw := hN.hasLaw_nat_count_Ioc_smul_nnvolume s t
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  refine ⟨hm.comp_aemeasurable hlaw.aemeasurable, ?_⟩
  rw [show (fun ω ↦ (⌊(N ω (Ioc s t)).toNNReal⌋₊ : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ⌊(N ω (Ioc s t)).toNNReal⌋₊ from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hlaw.aemeasurable, hlaw.map_eq, one_mul]

/-- $L^2$ integrability of `scaledQueueLengthWithInit` on `(ErlangASpace, erlangAMeasure mu)`
whenever `0 < mu` and `1 ≤ η * c`. -/
theorem memLp_scaledQueueLengthWithInit_two {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) (hC : 1 ≤ η * c) :
    MemLp (fun ω ↦ (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)) 2
      (erlangAMeasure mu) := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  let r : ℝ≥0 := η * lam * t
  have hlaw_real := hasLaw_prm_Ioc_real (isPoissonRandomMeasure_arrivalPRM hmu) 0 r
  rw [tsub_zero] at hlaw_real
  have hmem_arr : MemLp (fun ω ↦ (⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ)) 2
      (erlangAMeasure mu) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hlaw_real.aemeasurable).mp
      (by rw [hlaw_real.map_eq]; exact memLp_id_map_cast_poissonMeasure r 2)
  refine ((memLp_const (q₀Nat : ℝ)).add hmem_arr).of_le
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t)).aestronglyMeasurable ?_
  filter_upwards [ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_arrivalPRM hmu),
    ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_servicePRM hmu),
    ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_abandonPRM hmu)]
    with ω hπ₁ hπ₂ hπ₃
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
    scaledQueueLengthWithInit_apply, hπ₁.cleanLocallyFinite_eq, hπ₂.cleanLocallyFinite_eq,
    hπ₃.cleanLocallyFinite_eq]
  exact_mod_cast erlangAPathCount_le hπ₁ hπ₂ hπ₃ q₀Nat (η * lam) mu_nn theta (η * c) hC t

/-- $L^2$ integrability of `scaledQueueLength` on `(ErlangASpace, erlangAMeasure mu)` whenever
`0 < mu` and `1 ≤ η * c`. -/
theorem memLp_scaledQueueLength_two {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) (hC : 1 ≤ η * c) :
    MemLp (fun ω ↦ (scaledQueueLength q₀ lam mu_nn theta c η t ω : ℝ)) 2 (erlangAMeasure mu) := by
  simp_rw [scaledQueueLength_apply]
  exact memLp_scaledQueueLengthWithInit_two hmu ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t hC

/-- $L^1$ and expectation convergence from a.s. convergence and uniform $L^2$ boundedness. -/
theorem tendsto_integral_abs_sub_of_ae_tendsto_of_memLp_sq_bdd {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    {c_lim M : ℝ} (hc_lim : 0 ≤ c_lim)
    (hnonneg : ∀ᶠ η : ℝ in atTop, ∀ᵐ ω ∂P, 0 ≤ X η ω)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun η : ℝ ↦ X η ω) atTop (𝓝 c_lim))
    (hl2 : ∀ᶠ η : ℝ in atTop, MemLp (X η) 2 P ∧ ∫ ω, (X η ω) ^ 2 ∂P ≤ M) :
    Tendsto (fun η : ℝ ↦ ∫ ω, |X η ω - c_lim| ∂P) atTop (𝓝 0) ∧
      Tendsto (fun η : ℝ ↦ ∫ ω, X η ω ∂P) atTop (𝓝 c_lim) := by
  have hl1 : Tendsto (fun η : ℝ ↦ ∫ ω, |X η ω - c_lim| ∂P) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let K : ℝ := max (c_lim + 1) (2 * max M 0 / ε + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < c_lim + 1) (le_max_left _ _)
    have hcK : c_lim ≤ K := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    have hMK : M / K < ε / 2 := by
      rw [div_lt_iff₀ hK_pos]
      have h2 := (div_lt_iff₀ hε).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _) :
        2 * max M 0 / ε < K)
      linarith [le_max_left M 0]
    let F : ℝ → Ω → ℝ := fun η ω ↦ |min (X η ω) K - c_lim|
    have hF_meas : ∀ η, MemLp (X η) 2 P → AEStronglyMeasurable (F η) P := fun η hmem ↦
      ((by fun_prop : Continuous fun x : ℝ ↦ |min x K - c_lim|).comp_aestronglyMeasurable
        hmem.aestronglyMeasurable)
    have hF_dct : Tendsto (fun η : ℝ ↦ ∫ ω, F η ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ K + c_lim) ?_ ?_
        (integrable_const _) ?_
      · filter_upwards [hl2] with η ⟨hmem, _⟩ using hF_meas η hmem
      · filter_upwards [hnonneg] with η hnn
        filter_upwards [hnn] with ω hω
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        constructor <;> linarith [le_min hω hK_pos.le, min_le_right (X η ω) K]
      · filter_upwards [hae] with ω hω
        have hmin : Tendsto (fun η : ℝ ↦ min (X η ω) K) atTop (𝓝 (min c_lim K)) :=
          hω.min tendsto_const_nhds
        rw [min_eq_left hcK] at hmin
        simpa [F] using (hmin.sub (tendsto_const_nhds (x := c_lim))).abs
    rw [integral_const, probReal_univ, one_smul] at hF_dct
    have hF_ev : ∀ᶠ η : ℝ in atTop, ∫ ω, F η ω ∂P < ε / 2 := by
      filter_upwards [Metric.tendsto_nhds.mp hF_dct (ε / 2) (half_pos hε)] with η hη
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hη
    filter_upwards [hnonneg, hl2, hF_ev] with η hnn ⟨hmem, hsq_le⟩ hF_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hint_F : Integrable (F η) P := (integrable_const (K + c_lim)).mono' (hF_meas η hmem)
      (hnn.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        constructor <;> linarith [le_min hω hK_pos.le, min_le_right (X η ω) K])
    have hint_sq : Integrable (fun ω ↦ (X η ω) ^ 2 / K) P := hmem.integrable_sq.div_const K
    have hpwise : ∀ᵐ ω ∂P, |X η ω - c_lim| ≤ F η ω + (X η ω) ^ 2 / K := by
      filter_upwards [hnn] with ω hω; dsimp only [F]
      have htri : |X η ω - c_lim| ≤ |min (X η ω) K - c_lim| + (X η ω - min (X η ω) K) := by
        have hsub : 0 ≤ X η ω - min (X η ω) K := sub_nonneg.mpr (min_le_left _ _)
        calc |X η ω - c_lim| = |(min (X η ω) K - c_lim) + (X η ω - min (X η ω) K)| := by ring_nf
          _ ≤ |min (X η ω) K - c_lim| + |X η ω - min (X η ω) K| := abs_add_le _ _
          _ = |min (X η ω) K - c_lim| + (X η ω - min (X η ω) K) := by rw [abs_of_nonneg hsub]
      have htail : X η ω - min (X η ω) K ≤ (X η ω) ^ 2 / K := by
        rw [le_div_iff₀ hK_pos]
        rcases le_or_gt (X η ω) K with hle | hgt
        · rw [min_eq_left hle, sub_self, zero_mul]; positivity
        · rw [min_eq_right hgt.le]; nlinarith
      linarith
    have hle_int := integral_mono_ae (((hmem.integrable one_le_two).sub (integrable_const _)).norm)
      (hint_F.add hint_sq) hpwise
    change ∫ ω, |X η ω - c_lim| ∂P ≤ ∫ ω, (F η ω + (X η ω) ^ 2 / K) ∂P at hle_int
    rw [integral_add hint_F hint_sq, integral_div] at hle_int
    linarith [div_le_div_of_nonneg_right hsq_le hK_pos.le]
  refine ⟨hl1, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [hl2, Metric.tendsto_nhds.mp hl1 ε hε] with η ⟨hmem, _⟩ hη
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hη
  rw [Real.dist_eq]
  have hc_int : c_lim = ∫ _ : Ω, c_lim ∂P := by rw [integral_const, probReal_univ, one_smul]
  calc |∫ ω, X η ω ∂P - c_lim| = |∫ ω, (X η ω - c_lim) ∂P| := by
        rw [integral_sub (hmem.integrable one_le_two) (integrable_const c_lim), ← hc_int]
    _ ≤ ∫ ω, |X η ω - c_lim| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ X η ω - c_lim)
    _ < ε := hη

/-- Uniform $L^2$ bound for $(Q^\eta(t) / \eta)$ over $\eta \ge \max(1, 1 / c)$. -/
theorem integral_sq_scaledQueueLength_div_le {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hc : 0 < c) (t : ℝ≥0) {η : ℝ} (hη : max 1 (1 / (c : ℝ)) ≤ η) :
    ∫ ω, ((scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η) ^ 2
        ∂erlangAMeasure mu ≤
      2 * (q₀ : ℝ) ^ 2 + 2 * (((lam : ℝ) * (t : ℝ)) ^ 2 + (lam : ℝ) * (t : ℝ)) := by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have := isProbabilityMeasure_erlangAMeasure hmu'
  have hη1 : 1 ≤ η := (le_max_left _ _).trans hη
  obtain ⟨hη_pos, hC⟩ := one_le_toNNReal_mul_of_ge hc hη
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
  have hmemQ := memLp_div_const
    (memLp_scaledQueueLength_two hmu' q₀ lam mu theta c η.toNNReal t hC) η
  let r : ℝ≥0 := η.toNNReal * lam * t
  have hr_coe : (r : ℝ) = η * (lam : ℝ) * (t : ℝ) := by dsimp only [r]; push_cast; rw [hη_coe]
  have hlaw_real := hasLaw_prm_Ioc_real (isPoissonRandomMeasure_arrivalPRM hmu') 0 r
  rw [tsub_zero] at hlaw_real
  have hmem_arr : MemLp (fun ω ↦ (⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) / η) 2
      (erlangAMeasure mu) :=
    memLp_div_const ((memLp_map_measure_iff aestronglyMeasurable_id hlaw_real.aemeasurable).mp
      (by rw [hlaw_real.map_eq]; exact memLp_id_map_cast_poissonMeasure r 2)) η
  have hsq_arr : ∫ ω, ((⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) / η) ^ 2 ∂erlangAMeasure mu =
      ((lam : ℝ) * (t : ℝ)) ^ 2 + (lam : ℝ) * (t : ℝ) / η := by
    have hrew : (fun ω ↦ ((⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) / η) ^ 2) =
        fun ω ↦ ((⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) ^ 2) / η ^ 2 := by
      ext ω; rw [div_pow]
    have hint_eq : ∫ ω, (⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) ^ 2 ∂erlangAMeasure mu =
        ∫ x : ℝ, x ^ 2 ∂Po(ℝ, r) := by
      rw [← hlaw_real.map_eq, integral_map hlaw_real.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
    rw [hrew, integral_div, hint_eq, integral_sq_map_cast_poissonMeasure, hr_coe]; field_simp
  have hpwise : ∀ᵐ ω ∂erlangAMeasure mu,
      ((scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η) ^ 2 ≤
        2 * (q₀ : ℝ) ^ 2 + 2 * ((⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) / η) ^ 2 := by
    filter_upwards [ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure
        (isPoissonRandomMeasure_arrivalPRM hmu'),
      ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_servicePRM hmu'),
      ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_abandonPRM hmu')]
      with ω hπ₁ hπ₂ hπ₃
    have hle_nat : scaledQueueLength q₀ lam mu theta c η.toNNReal t ω ≤
        ⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ + ⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ := by
      rw [scaledQueueLength_apply, scaledQueueLengthWithInit_apply, hπ₁.cleanLocallyFinite_eq,
        hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq]
      exact erlangAPathCount_le hπ₁ hπ₂ hπ₃ _ (η.toNNReal * lam) mu theta (η.toNNReal * c) hC t
    have hq₀_le : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) / η ≤ (q₀ : ℝ) := by
      rw [div_le_iff₀ hη_pos]
      have h1 : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) ≤ ((η.toNNReal * q₀ : ℝ≥0) : ℝ) := by
        exact_mod_cast (Nat.floor_le bot_le : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ≥0) ≤ _)
      rw [NNReal.coe_mul, hη_coe] at h1; linarith
    have hsum_le : (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η ≤
        (q₀ : ℝ) + (⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) / η := by
      have hcast : (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) ≤
          (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) + (⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) := by
        exact_mod_cast hle_nat
      have := div_le_div_of_nonneg_right hcast hη_pos.le; rw [add_div] at this; linarith
    have hnn : 0 ≤ (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η := by positivity
    nlinarith [sq_nonneg ((q₀ : ℝ) - (⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) / η)]
  have hle_int := integral_mono_ae hmemQ.integrable_sq
    ((integrable_const (2 * (q₀ : ℝ) ^ 2)).add (hmem_arr.integrable_sq.const_mul 2)) hpwise
  change ∫ ω, ((scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η) ^ 2
      ∂erlangAMeasure mu ≤
    ∫ ω, (2 * (q₀ : ℝ) ^ 2 + 2 * ((⌊(arrivalPRM ω (Ioc 0 r)).toNNReal⌋₊ : ℝ) / η) ^ 2)
      ∂erlangAMeasure mu at hle_int
  rw [integral_add (integrable_const _) (hmem_arr.integrable_sq.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul, hsq_arr] at hle_int
  linarith [div_le_self (by positivity : 0 ≤ (lam : ℝ) * (t : ℝ)) hη1]

private theorem tendsto_scaledQueueLength_l1_and_expect {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun η : ℝ ↦ ∫ ω,
        |(scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η -
          fluidQueueLength q₀ lam mu theta c t| ∂erlangAMeasure mu) atTop (𝓝 0) ∧
      Tendsto (fun η : ℝ ↦
          ∫ ω, (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η ∂erlangAMeasure mu)
        atTop (𝓝 (fluidQueueLength q₀ lam mu theta c t)) := by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have hθ' : (0 : ℝ) < (theta : ℝ) := by exact_mod_cast hθ
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have := isProbabilityMeasure_erlangAMeasure hmu'
  refine tendsto_integral_abs_sub_of_ae_tendsto_of_memLp_sq_bdd
    (M := 2 * (q₀ : ℝ) ^ 2 + 2 * (((lam : ℝ) * (t : ℝ)) ^ 2 + (lam : ℝ) * (t : ℝ)))
    (fluidQueueLength_nonneg q₀.coe_nonneg lam.coe_nonneg hmu' hθ' hc' t.coe_nonneg)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
        exact Eventually.of_forall fun _ ↦ by positivity)
    (ae_tendsto_scaledQueueLength_div hmu hθ hc t) ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 / (c : ℝ)))] with η hη
  obtain ⟨_, hC⟩ := one_le_toNNReal_mul_of_ge hc hη
  exact ⟨memLp_div_const (memLp_scaledQueueLength_two hmu' q₀ lam mu theta c η.toNNReal t hC) η,
    integral_sq_scaledQueueLength_div_le hmu hc t hη⟩

/-- $L^1$ convergence of $(Q^\eta(t) / \eta)$ to `fluidQueueLength q₀ lam mu theta c t`. -/
theorem tendsto_integral_abs_scaledQueueLength_div_sub {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun η : ℝ ↦ ∫ ω,
        |(scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η -
          fluidQueueLength q₀ lam mu theta c t| ∂erlangAMeasure mu) atTop (𝓝 0) :=
  (tendsto_scaledQueueLength_l1_and_expect hmu hθ hc t).1

/-- Expectation fluid limit: $\mathbb{E}[Q^\eta(t)] / \eta \to q(t)$ as $\eta \to \infty$. -/
theorem tendsto_integral_scaledQueueLength_div {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun η : ℝ ↦
        (∫ ω, (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) ∂erlangAMeasure mu) / η)
      atTop (𝓝 (fluidQueueLength q₀ lam mu theta c t)) :=
  (tendsto_scaledQueueLength_l1_and_expect hmu hθ hc t).2.congr fun η ↦ integral_div η _


end Papers.arxiv_2308_04684
