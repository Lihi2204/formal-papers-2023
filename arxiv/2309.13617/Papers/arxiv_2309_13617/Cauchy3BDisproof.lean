module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3BProfile

import PaperLib.Analysis.Sobolev.FractionalC2Extension
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Problem 3b: Boundary Regularity Obstruction and Small-`α` Asymptotics (`arXiv:2309.13617v1`)

Formalizes:
1. `erratum_fracCauchy_1211_holdAllSobolev_regularity_obstruction`: the reversed fractional modal
   profile `revModeProfile α (√λ_k) lbar` has vertical derivative blowing up to `+∞` as
   `y → lbar⁻`, so no nonzero multiple belongs to `HoldAllSobolev L lbar s` (`s > 3`), explaining
   why Theorem 3.2 operates on strict substrips `(0, L) × (0, l_hi)` with `0 < l_hi < lbar`.
2. `revModeProfile_uniform_small_alpha`: uniform small-`α` asymptotics on `[1/2, 3/2]`
   (`revModeProfile α μ 2 y → 1` and `deriv (revModeProfile α μ 2) y → 0` as `α → 0⁺`),
   confirming that `α(δ) → 1⁻` is the intended limit in `thm:convfrozenNewtonplus regbyalpha`
   (`fracCauchy.tex:1262–1272`, correcting the literal `α → 0⁺` typo at `fracCauchy.tex:1263`).
3. `wronskian_zero_at_left_of_homogeneous_lateral_robin`: homogeneous lateral Robin/Dirichlet/
   Neumann conditions force the boundary Wronskian to vanish at `x = 0`, so nonvanishing boundary
   Wronskian hypotheses require inhomogeneous lateral boundary traces.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter Metric Set
open scoped Topology

/-! ### 1. Boundary Regularity Obstruction on `HoldAllSobolev` (`fracCauchy.tex:1211`) -/

/-- Boundary regularity obstruction (`fracCauchy.tex:1211, 1221–1223`): for `0 < α < 1`, the
reversed modal profile `revModeProfile α (√λ_k) lbar` has `y`-derivative blowing up to `+∞` as
`y → lbar⁻`, so no nonzero multiple `c * revModeProfile α (√λ_k) lbar y * dirSineL L k x` can
belong to `HoldAllSobolev L lbar s` (`s > 3`) on `stripRect L 0 lbar` (explaining why Theorem 3.2
operates on strict substrips `(0, L) × (0, l_hi)` with `0 < l_hi < lbar`). -/
theorem erratum_fracCauchy_1211_holdAllSobolev_regularity_obstruction
    {L lbar s α : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (hα0 : 0 < α) (hα1 : α < 1) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (deriv (revModeProfile α (√(dirEigVal L k)) lbar))
      (nhdsWithin lbar (Iio lbar)) atTop ∧
    ∀ u : HoldAllSobolev L lbar s,
      ¬ (∀ p ∈ stripRect L 0 lbar,
          FractionalSobolev.c2Ext (stripRect L 0 lbar) u p =
            c * revModeProfile α (√(dirEigVal L k)) lbar (p 1) * dirSineL L k (p 0)) := by
  let μ : ℝ := √(dirEigVal L k)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (dirEigVal_pos hL k)
  have hden_pos : 0 < Real.mittagLefflerOne α (-μ * lbar ^ α) :=
    mittagLefflerOne_neg_mul_rpow_pos hα0 hα1.le hμ.le hl.le
  have hsub_pos : Tendsto (fun y : ℝ ↦ lbar - y) (nhdsWithin lbar (Iio lbar))
      (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun y : ℝ ↦ lbar - y) lbar :=
        (continuous_const.sub continuous_id).continuousAt
      simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y < lbar)
      exact sub_pos.mpr hy
  have hnum_lim : Tendsto (fun y : ℝ ↦ μ * Real.mittagLeffler α α (-μ * (lbar - y) ^ α) /
        Real.mittagLefflerOne α (-μ * lbar ^ α))
      (nhdsWithin lbar (Iio lbar))
      (𝓝 (μ * (Real.Gamma α)⁻¹ / Real.mittagLefflerOne α (-μ * lbar ^ α))) := by
    have hrpow : Continuous (fun t : ℝ ↦ t ^ α) :=
      Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα0.le
    have hcont : ContinuousAt (fun y : ℝ ↦
        μ * Real.mittagLeffler α α (-μ * (lbar - y) ^ α) /
          Real.mittagLefflerOne α (-μ * lbar ^ α)) lbar :=
      ((continuous_const.mul ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
        (continuous_const.mul (hrpow.comp (continuous_const.sub continuous_id))))).div_const
        _).continuousAt
    have h0 : μ * Real.mittagLeffler α α (-μ * (lbar - lbar) ^ α) /
          Real.mittagLefflerOne α (-μ * lbar ^ α) =
        μ * (Real.Gamma α)⁻¹ / Real.mittagLefflerOne α (-μ * lbar ^ α) := by
      rw [sub_self, Real.zero_rpow hα0.ne', mul_zero, Real.mittagLeffler_zero]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpow_top : Tendsto (fun y : ℝ ↦ (lbar - y) ^ (α - 1))
      (nhdsWithin lbar (Iio lbar)) atTop := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hinv : Tendsto (fun t : ℝ ↦ (t ^ (1 - α))⁻¹) (nhdsWithin 0 (Ioi 0)) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦
        Real.rpow_pos_of_pos ht (1 - α)⟩
      have hc0 : ContinuousAt (fun t : ℝ ↦ t ^ (1 - α)) 0 :=
        (Continuous.rpow_const continuous_id fun _ ↦ Or.inr h1α.le).continuousAt
      simpa only [Real.zero_rpow h1α.ne'] using hc0.tendsto.mono_left nhdsWithin_le_nhds
    refine (hinv.comp hsub_pos).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < lbar)
    dsimp only [Function.comp_def]
    rw [← Real.rpow_neg (sub_pos.mpr hy).le, neg_sub]
  have htop : Tendsto (deriv (revModeProfile α μ lbar)) (nhdsWithin lbar (Iio lbar)) atTop := by
    have hcpos : 0 < μ * (Real.Gamma α)⁻¹ / Real.mittagLefflerOne α (-μ * lbar ^ α) :=
      div_pos (mul_pos hμ (inv_pos.mpr (Real.Gamma_pos_of_pos hα0))) hden_pos
    refine (Tendsto.pos_mul_atTop hcpos hnum_lim hpow_top).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < lbar)
    rw [(hasDerivAt_revModeProfile hα0 hy).deriv]
    ring
  refine ⟨htop, fun u hu ↦ ?_⟩
  let x₀ : ℝ := L / (2 * ((k : ℝ) + 1))
  have hx₀_mem : x₀ ∈ Ioo 0 L := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨div_pos hL (by linarith), (div_lt_self hL (by linarith))⟩
  have hsin_x₀ : dirSineL L k x₀ = √(2 / L) := by
    rw [dirSineL_eq_sin hL]
    have harg : ((k : ℝ) + 1) * Real.pi / L * x₀ = Real.pi / 2 := by
      dsimp only [x₀]
      field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    rw [harg, Real.sin_pi_div_two, mul_one]
  have hA_ne : c * dirSineL L k x₀ ≠ 0 :=
    mul_ne_zero hc (hsin_x₀ ▸ (Real.sqrt_pos.mpr (div_pos two_pos hL)).ne')
  have hderiv_eq : ∀ y ∈ Ioo 0 lbar,
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x₀ y) e2Plane =
        (c * dirSineL L k x₀) * deriv (revModeProfile α μ lbar) y := fun y hy ↦ by
    have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
      (stripRect L 0 lbar) u
    have hpt : HasDerivAt (fun τ : ℝ ↦ pt2 x₀ τ) e2Plane y :=
      (((hasDerivAt_id y).smul_const e2Plane).const_add (x₀ • e1Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ pt2_eq_add_smul x₀ τ) |>.congr_deriv (one_smul ℝ e2Plane)
    have hd_ext : HasDerivAt
        (fun τ : ℝ ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x₀ τ))
        (fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x₀ y) e2Plane) y :=
      (hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt y hpt
    have hd_rhs : HasDerivAt (fun τ : ℝ ↦ (c * dirSineL L k x₀) * revModeProfile α μ lbar τ)
        ((c * dirSineL L k x₀) * deriv (revModeProfile α μ lbar) y) y :=
      ((hasDerivAt_revModeProfile hα0 hy.2).const_mul (c * dirSineL L k x₀)).congr_deriv
        (by rw [(hasDerivAt_revModeProfile hα0 hy.2).deriv])
    have hev : (fun τ : ℝ ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x₀ τ)) =ᶠ[𝓝 y]
        fun τ : ℝ ↦ (c * dirSineL L k x₀) * revModeProfile α μ lbar τ := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with τ hτ
      have hmem : pt2 x₀ τ ∈ stripRect L 0 lbar := by
        rw [mem_stripRect_iff, pt2_zero, pt2_one]; exact ⟨hx₀_mem, hτ⟩
      rw [hu _ hmem, pt2_zero, pt2_one]; ring
    exact hd_ext.unique (hd_rhs.congr_of_eventuallyEq hev)
  have hbd : ∃ B : ℝ, ∀ y ∈ Ioo 0 lbar, |deriv (revModeProfile α μ lbar) y| ≤ B := by
    refine ⟨(c2ExtSobolevConst hs * ‖u‖) / |c * dirSineL L k x₀|, fun y hy ↦ ?_⟩
    have h1 := (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 x₀ y) e2Plane e2Plane).2.1
    rw [norm_e2Plane, mul_one, hderiv_eq y hy, abs_mul] at h1
    exact (le_div_iff₀' (abs_pos.mpr hA_ne)).mpr h1
  obtain ⟨B, hB⟩ := hbd
  have hev_le : ∀ᶠ y in nhdsWithin lbar (Iio lbar), deriv (revModeProfile α μ lbar) y ≤ B := by
    have hmem : Ioo 0 lbar ∈ nhdsWithin lbar (Iio lbar) :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hl, fun y ⟨hy0, hyl⟩ ↦ ⟨hy0, hyl⟩⟩
    filter_upwards [hmem] with y hy
    exact (le_abs_self _).trans (hB y hy)
  obtain ⟨y, hy1, hy2⟩ := ((htop.eventually (eventually_gt_atTop B)).and hev_le).exists
  linarith

/-! ### 2. Small-`α` Uniform Limit of `revModeProfile` (`fracCauchy.tex:1263`) -/

private lemma exists_gamma_ge_one_pos_lower :
    ∃ g₀ > 0, ∀ x : ℝ, 1 ≤ x → g₀ ≤ Real.Gamma x := by
  have hcont : ContinuousOn Real.Gamma (Icc 1 2) := fun x hx ↦
    (Real.differentiableAt_Gamma fun m h ↦ by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num, by norm_num⟩ hcont
  refine ⟨Real.Gamma x₀, Real.Gamma_pos_of_pos (by linarith [hx₀.1]), fun x hx ↦ ?_⟩
  have h_ind : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ (n : ℝ) + 2 → Real.Gamma x₀ ≤ Real.Gamma t := by
    intro n
    induction n with
    | zero => exact fun t ht1 ht2 ↦ hmin ⟨ht1, by simpa only [Nat.cast_zero, zero_add] using ht2⟩
    | succ m ih =>
      intro t ht1 ht2
      by_cases hle : t ≤ (m : ℝ) + 2
      · exact ih t ht1 hle
      · have hm1 : 1 ≤ t - 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hm2 : t - 1 ≤ (m : ℝ) + 2 := by push_cast at ht2; linarith
        have hrec : Real.Gamma t = (t - 1) * Real.Gamma (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by ring]
          exact Real.Gamma_add_one (by linarith)
        rw [hrec]
        calc Real.Gamma x₀ = 1 * Real.Gamma x₀ := (one_mul _).symm
          _ ≤ (t - 1) * Real.Gamma (t - 1) :=
              mul_le_mul hm1 (ih (t - 1) hm1 hm2)
                (Real.Gamma_pos_of_pos (by linarith [hx₀.1])).le (by linarith)
  exact h_ind ⌈x⌉₊ x hx (by linarith [Nat.le_ceil x])

private lemma abs_pow_sub_pow_le {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hr : 0 ≤ r) :
    ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * r ^ (k - 1) * |a - b|
  | 0 => by simp
  | k + 1 => by
    have ih := abs_pow_sub_pow_le ha hb hr k
    have hdecomp : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    have ha_k : |a ^ k| ≤ r ^ k := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha k
    have hk_pow : (k : ℝ) * (r * r ^ (k - 1)) ≤ (k : ℝ) * r ^ k := by
      cases k with
      | zero => simp
      | succ m => simp [pow_succ']
    calc |a ^ (k + 1) - b ^ (k + 1)|
        ≤ |(a - b) * a ^ k| + |b * (a ^ k - b ^ k)| := hdecomp ▸ abs_add_le _ _
      _ = |a ^ k| * |a - b| + |b| * |a ^ k - b ^ k| := by rw [abs_mul, abs_mul, mul_comm |a - b|]
      _ ≤ r ^ k * |a - b| + r * ((k : ℝ) * r ^ (k - 1) * |a - b|) :=
          add_le_add (mul_le_mul_of_nonneg_right ha_k (abs_nonneg _))
            (mul_le_mul hb ih (abs_nonneg _) hr)
      _ = r ^ k * |a - b| + (k : ℝ) * (r * r ^ (k - 1)) * |a - b| := by ring
      _ ≤ r ^ k * |a - b| + (k : ℝ) * r ^ k * |a - b| := by
          nlinarith [hk_pow, abs_nonneg (a - b)]
      _ = ((k + 1 : ℕ) : ℝ) * r ^ ((k + 1) - 1) * |a - b| := by push_cast; ring

private lemma mittagLefflerOne_uniform_tendsto_inv_one_add {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : 2 * μ < 1) :
    ∀ ε > 0, ∃ α₀ ∈ Ioo (0 : ℝ) 1, ∀ ⦃α : ℝ⦄, α ∈ Ioo 0 α₀ → ∀ t ∈ Icc (1 / 2 : ℝ) 2,
      |Real.mittagLefflerOne α (-μ * t ^ α) - 1 / (1 + μ)| < ε := by
  obtain ⟨g₀, hg₀, hGam_ge⟩ := exists_gamma_ge_one_pos_lower
  let r : ℝ := 2 * μ
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := hμ1
  have hμ_lt1 : μ < 1 := by linarith
  have hsum_r : Summable (fun k : ℕ ↦ r ^ k / g₀) :=
    (summable_geometric_of_lt_one hr0.le hr1).div_const g₀
  have hsum_μ : Summable (fun k : ℕ ↦ μ ^ k) := summable_geometric_of_lt_one hμ0.le hμ_lt1
  have hinv_sum : ∑' k : ℕ, (-μ) ^ k = 1 / (1 + μ) := by
    have hnorm : ‖-μ‖ < 1 := by rw [Real.norm_eq_abs, abs_neg, abs_of_pos hμ0]; exact hμ_lt1
    rw [(hasSum_geometric_of_norm_lt_one hnorm).tsum_eq]; ring
  intro ε hε
  have htail_r : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, r ^ (m + N) / g₀) atTop (𝓝 0) := by
    have heq : (fun N ↦ ∑' m : ℕ, r ^ (m + N) / g₀) =
        fun N ↦ (∑' k : ℕ, r ^ k / g₀) - ∑ k ∈ Finset.range N, r ^ k / g₀ := funext fun N ↦
      eq_sub_of_add_eq' (hsum_r.sum_add_tsum_nat_add N)
    rw [heq, ← sub_self (∑' k : ℕ, r ^ k / g₀)]
    exact tendsto_const_nhds.sub hsum_r.hasSum.tendsto_sum_nat
  have htail_μ : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, μ ^ (m + N)) atTop (𝓝 0) := by
    have heq : (fun N ↦ ∑' m : ℕ, μ ^ (m + N)) =
        fun N ↦ (∑' k : ℕ, μ ^ k) - ∑ k ∈ Finset.range N, μ ^ k := funext fun N ↦
      eq_sub_of_add_eq' (hsum_μ.sum_add_tsum_nat_add N)
    rw [heq, ← sub_self (∑' k : ℕ, μ ^ k)]
    exact tendsto_const_nhds.sub hsum_μ.hasSum.tendsto_sum_nat
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (htail_r.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (htail_μ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
  let N : ℕ := max N₁ N₂
  have htr : ∑' m : ℕ, r ^ (m + N) / g₀ < ε / 4 := hN₁ N (le_max_left _ _)
  have htμ : ∑' m : ℕ, μ ^ (m + N) < ε / 4 := hN₂ N (le_max_right _ _)
  let δ_pow : ℝ → ℝ := fun α ↦ max ((2 : ℝ) ^ α - 1) (1 - (1 / 2 : ℝ) ^ α)
  have hδ_lim : Tendsto δ_pow (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have h2 : ContinuousAt (fun α : ℝ ↦ (2 : ℝ) ^ α - 1) 0 :=
      ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).sub continuousAt_const)
    have h12 : ContinuousAt (fun α : ℝ ↦ 1 - (1 / 2 : ℝ) ^ α) 0 :=
      (continuousAt_const.sub (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)))
    have hmax := (h2.tendsto.max h12.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [δ_pow, Real.rpow_zero, sub_self, max_self] using hmax
  let E_fin : ℝ → ℝ := fun α ↦ ∑ k ∈ Finset.range N,
    (((k : ℝ) * r ^ (k - 1) * μ * δ_pow α) / g₀ +
      μ ^ k * |(Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1|)
  have hE_lim : Tendsto E_fin (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hterm : ∀ k : ℕ, Tendsto (fun α : ℝ ↦
        ((k : ℝ) * r ^ (k - 1) * μ * δ_pow α) / g₀ +
          μ ^ k * |(Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1|)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := fun k ↦ by
      have hp1 : Tendsto (fun α : ℝ ↦ ((k : ℝ) * r ^ (k - 1) * μ * δ_pow α) / g₀)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa only [mul_zero, zero_div] using
          (hδ_lim.const_mul ((k : ℝ) * r ^ (k - 1) * μ)).div_const g₀
      have hgam : ContinuousAt (fun α : ℝ ↦ (Real.Gamma (α * (k : ℝ) + 1))⁻¹) 0 := by
        have hg0 : ContinuousAt Real.Gamma ((0 : ℝ) * (k : ℝ) + 1) :=
          (Real.differentiableAt_Gamma fun m h ↦ by
            linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
        have hg : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α * (k : ℝ) + 1)) 0 :=
          hg0.comp (f := fun α : ℝ ↦ α * (k : ℝ) + 1)
            ((continuousAt_id.mul continuousAt_const).add continuousAt_const)
        exact hg.inv₀ (by simp [Real.Gamma_one])
      have hp2 : Tendsto (fun α : ℝ ↦ μ ^ k * |(Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        have hc0 : Tendsto (fun α : ℝ ↦ μ ^ k * |(Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1|)
            (nhdsWithin 0 (Ioi 0))
            (𝓝 (μ ^ k * |(Real.Gamma ((0 : ℝ) * (k : ℝ) + 1))⁻¹ - 1|)) :=
          ((hgam.sub continuousAt_const).abs.const_mul (μ ^ k)).tendsto.mono_left
            nhdsWithin_le_nhds
        simpa only [zero_mul, zero_add, Real.Gamma_one, inv_one, sub_self, abs_zero,
          mul_zero] using hc0
      simpa only [add_zero] using hp1.add hp2
    have hsum_lim : ∀ S : Finset ℕ, Tendsto (fun α : ℝ ↦ ∑ k ∈ S,
        (((k : ℝ) * r ^ (k - 1) * μ * δ_pow α) / g₀ +
          μ ^ k * |(Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1|))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := fun S ↦ by
      classical
      induction S using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert a s has ih =>
        simp only [Finset.sum_insert has]
        simpa only [add_zero] using (hterm a).add ih
    exact hsum_lim (Finset.range N)
  obtain ⟨d, hd, hE_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hE_lim (ε / 2) (half_pos hε)
  let α₀ : ℝ := min (1 / 2) d
  refine ⟨α₀, ⟨lt_min (by norm_num) hd, (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun {α} hα t ht ↦ ?_⟩
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2.trans ((min_le_left _ _).trans_lt (by norm_num))
  have hαd : dist α 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα0]
    exact hα.2.trans_le (min_le_right _ _)
  have hδ_nn : 0 ≤ δ_pow α :=
    (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) hα0.le)).trans
      (le_max_right _ _)
  have hE_lt : E_fin α < ε / 2 := by
    have hlt := hE_bd hα0 hαd
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)] at hlt
  have ht_pow_le : t ^ α ≤ 2 :=
    (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hα0.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le).trans_eq
        (Real.rpow_one 2))
  have ht_pow_diff : |t ^ α - 1| ≤ δ_pow α := by
    have hlo : (1 / 2 : ℝ) ^ α ≤ t ^ α := Real.rpow_le_rpow (by norm_num) ht.1 hα0.le
    have hhi : t ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hα0.le
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [le_max_right ((2 : ℝ) ^ α - 1) (1 - (1 / 2 : ℝ) ^ α)]
    · linarith [le_max_left ((2 : ℝ) ^ α - 1) (1 - (1 / 2 : ℝ) ^ α)]
  have hprod_bd : |-μ * t ^ α| ≤ r := by
    rw [abs_mul, abs_neg, abs_of_pos hμ0, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
    exact (mul_le_mul_of_nonneg_left ht_pow_le hμ0.le).trans_eq (by dsimp only [r]; ring)
  let f : ℕ → ℝ := fun k ↦ (-μ * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)
  have hml_sum : Summable f := by
    simpa only [f] using (Real.hasSum_mittagLeffler hα0 1 (-μ * t ^ α)).summable
  have hml_eq : Real.mittagLefflerOne α (-μ * t ^ α) = ∑' k : ℕ, f k := by
    rw [Real.mittagLefflerOne_def, (Real.hasSum_mittagLeffler hα0 1 (-μ * t ^ α)).tsum_eq]
  have hf_bd : ∀ k : ℕ, |f k| ≤ r ^ k / g₀ := fun k ↦ by
    have hGk : g₀ ≤ Real.Gamma (α * (k : ℝ) + 1) :=
      hGam_ge _ (by linarith [mul_nonneg hα0.le (Nat.cast_nonneg (α := ℝ) k)])
    rw [show f k = (-μ * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1) from rfl, abs_div, abs_pow,
      abs_of_pos (hg₀.trans_le hGk)]
    exact div_le_div₀ (pow_nonneg hr0.le k) (pow_le_pow_left₀ (abs_nonneg _) hprod_bd k) hg₀ hGk
  have hhead : ∑ k ∈ Finset.range N, |f k - (-μ) ^ k| ≤ E_fin α := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hGk : g₀ ≤ Real.Gamma (α * (k : ℝ) + 1) :=
      hGam_ge _ (by linarith [mul_nonneg hα0.le (Nat.cast_nonneg (α := ℝ) k)])
    have hGk_pos : 0 < Real.Gamma (α * (k : ℝ) + 1) := hg₀.trans_le hGk
    have hdecomp : f k - (-μ) ^ k =
        ((-μ * t ^ α) ^ k - (-μ) ^ k) / Real.Gamma (α * (k : ℝ) + 1) +
        (-μ) ^ k * ((Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1) := by dsimp only [f]; ring
    have h1 : |((-μ * t ^ α) ^ k - (-μ) ^ k) / Real.Gamma (α * (k : ℝ) + 1)| ≤
        ((k : ℝ) * r ^ (k - 1) * μ * δ_pow α) / g₀ := by
      rw [abs_div, abs_of_pos hGk_pos]
      have hnum := abs_pow_sub_pow_le hprod_bd
        (by rw [abs_neg, abs_of_pos hμ0]; dsimp only [r]; linarith) hr0.le k
      have hdiff : |-μ * t ^ α - -μ| ≤ μ * δ_pow α := by
        rw [show -μ * t ^ α - -μ = -μ * (t ^ α - 1) by ring, abs_mul, abs_neg, abs_of_pos hμ0]
        exact mul_le_mul_of_nonneg_left ht_pow_diff hμ0.le
      have h1' : |(-μ * t ^ α) ^ k - (-μ) ^ k| ≤ (k : ℝ) * r ^ (k - 1) * μ * δ_pow α :=
        hnum.trans ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring))
      exact div_le_div₀ (by positivity) h1' hg₀ hGk
    have h2 : |(-μ) ^ k * ((Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1)| =
        μ ^ k * |(Real.Gamma (α * (k : ℝ) + 1))⁻¹ - 1| := by
      rw [abs_mul, abs_pow, abs_neg, abs_of_pos hμ0]
    exact hdecomp ▸ (abs_add_le _ _).trans (add_le_add h1 h2.le)
  have hsum_negμ : Summable (fun k : ℕ ↦ (-μ) ^ k) :=
    summable_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos hμ0]; exact hμ_lt1)
  rw [hml_eq, ← hinv_sum, ← hml_sum.sum_add_tsum_nat_add N, ← hsum_negμ.sum_add_tsum_nat_add N]
  have hsplit : (∑ k ∈ Finset.range N, f k + ∑' m : ℕ, f (m + N)) -
      (∑ k ∈ Finset.range N, (-μ) ^ k + ∑' m : ℕ, (-μ) ^ (m + N)) =
      ∑ k ∈ Finset.range N, (f k - (-μ) ^ k) +
        (∑' m : ℕ, f (m + N) - ∑' m : ℕ, (-μ) ^ (m + N)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have htail1 : |∑' m : ℕ, f (m + N)| ≤ ∑' m : ℕ, r ^ (m + N) / g₀ := by
    have hf_sh : Summable (fun m ↦ f (m + N)) := hml_sum.comp_injective (add_left_injective N)
    calc |∑' m : ℕ, f (m + N)| ≤ ∑' m : ℕ, |f (m + N)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_sh.norm
      _ ≤ ∑' m : ℕ, r ^ (m + N) / g₀ :=
          Summable.tsum_le_tsum (fun m ↦ hf_bd (m + N)) hf_sh.abs
            (hsum_r.comp_injective (add_left_injective N))
  have htail2 : |∑' m : ℕ, (-μ) ^ (m + N)| ≤ ∑' m : ℕ, μ ^ (m + N) := by
    have hμ_sh : Summable (fun m ↦ (-μ) ^ (m + N)) :=
      hsum_negμ.comp_injective (add_left_injective N)
    calc |∑' m : ℕ, (-μ) ^ (m + N)| ≤ ∑' m : ℕ, |(-μ) ^ (m + N)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hμ_sh.norm
      _ = ∑' m : ℕ, μ ^ (m + N) := tsum_congr fun m ↦ by
          rw [abs_pow, abs_neg, abs_of_pos hμ0]
  have ha2 := (Finset.abs_sum_le_sum_abs (fun k ↦ f k - (-μ) ^ k) (Finset.range N)).trans hhead
  calc |∑ k ∈ Finset.range N, (f k - (-μ) ^ k) +
          (∑' m : ℕ, f (m + N) - ∑' m : ℕ, (-μ) ^ (m + N))|
      ≤ |∑ k ∈ Finset.range N, (f k - (-μ) ^ k)| +
          |∑' m : ℕ, f (m + N) - ∑' m : ℕ, (-μ) ^ (m + N)| := abs_add_le _ _
    _ ≤ E_fin α + (|∑' m : ℕ, f (m + N)| + |∑' m : ℕ, (-μ) ^ (m + N)|) :=
        add_le_add ha2 (abs_sub _ _)
    _ < ε / 2 + (ε / 4 + ε / 4) :=
        add_lt_add hE_lt (add_lt_add (htail1.trans_lt htr) (htail2.trans_lt htμ))
    _ = ε := by ring

/-- Uniform small-`α` asymptotics for the reversed modal profile on `[1/2, 3/2]`: for
`0 < μ < 1/2`, as `α → 0⁺`, `revModeProfile α μ 2 → 1` and `deriv (revModeProfile α μ 2) → 0`
uniformly for `y ∈ [1/2, 3/2]`. Under the literal typo `α → 0⁺` in `fracCauchy.tex:1263`, the
fractional modes flatten to constants in `y`, confirming that `α(δ) → 1⁻` is the intended limit
in `thm:convfrozenNewtonplus regbyalpha`. -/
theorem revModeProfile_uniform_small_alpha {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : 2 * μ < 1) :
    ∀ ε > 0, ∃ α₀ ∈ Ioo (0 : ℝ) 1, ∀ ⦃α : ℝ⦄, α ∈ Ioo 0 α₀ →
      ∀ y ∈ Icc (1 / 2 : ℝ) (3 / 2),
        |revModeProfile α μ 2 y - 1| < ε ∧ |deriv (revModeProfile α μ 2) y| < ε := by
  have hunif := mittagLefflerOne_uniform_tendsto_inv_one_add hμ0 hμ1
  let L₀ : ℝ := 1 / (1 + μ)
  have hL₀_pos : 0 < L₀ := div_pos one_pos (by linarith)
  intro ε hε
  let η : ℝ := min (L₀ / 2) (L₀ * ε / 4)
  have hη : 0 < η := lt_min (half_pos hL₀_pos) (by positivity)
  obtain ⟨α₁, hα₁_mem, hml⟩ := hunif η hη
  have hgam_lim : Tendsto (fun α : ℝ ↦ α / Real.Gamma (α + 1)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun α : ℝ ↦ α / Real.Gamma (α + 1)) 0 := by
      refine continuousAt_id.div ?_ (by simp [Real.Gamma_one])
      have hg0 : ContinuousAt Real.Gamma ((0 : ℝ) + 1) :=
        (Real.differentiableAt_Gamma fun m h ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      exact hg0.comp (f := fun α : ℝ ↦ α + 1) (continuousAt_id.add continuousAt_const)
    simpa only [zero_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨d, hd, hgam_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hgam_lim
    ((L₀ / 2) * ε / (2 * μ + 1)) (by positivity)
  let α₀ : ℝ := min α₁ d
  refine ⟨α₀, ⟨lt_min hα₁_mem.1 hd, (min_le_left _ _).trans_lt hα₁_mem.2⟩,
    fun {α} hα y hy ↦ ?_⟩
  have hα0 : 0 < α := hα.1
  have hα_mem1 : α ∈ Ioo 0 α₁ := ⟨hα0, hα.2.trans_le (min_le_left _ _)⟩
  have hα1 : α < 1 := hα_mem1.2.trans hα₁_mem.2
  have hαd : dist α 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα0]
    exact hα.2.trans_le (min_le_right _ _)
  have hden_est := hml hα_mem1 2 ⟨by norm_num, le_rfl⟩
  have hden_lb : L₀ / 2 ≤ Real.mittagLefflerOne α (-μ * (2 : ℝ) ^ α) := by
    have hη_le : η ≤ L₀ / 2 := min_le_left _ _
    linarith [abs_lt.mp hden_est]
  have hden_pos : 0 < Real.mittagLefflerOne α (-μ * (2 : ℝ) ^ α) :=
    (half_pos hL₀_pos).trans_le hden_lb
  have h2y_mem : 2 - y ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hnum_est := hml hα_mem1 (2 - y) h2y_mem
  have h_diff1 : |revModeProfile α μ 2 y - 1| < ε := by
    rw [revModeProfile_def, div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos]
    have hnum_sub : |Real.mittagLefflerOne α (-μ * (2 - y) ^ α) -
          Real.mittagLefflerOne α (-μ * (2 : ℝ) ^ α)| < 2 * η := by
      have htri : |Real.mittagLefflerOne α (-μ * (2 - y) ^ α) -
            Real.mittagLefflerOne α (-μ * (2 : ℝ) ^ α)| ≤
          |Real.mittagLefflerOne α (-μ * (2 - y) ^ α) - L₀| +
            |Real.mittagLefflerOne α (-μ * (2 : ℝ) ^ α) - L₀| := by
        simpa only [abs_sub_comm L₀ _] using
          abs_sub_le (Real.mittagLefflerOne α (-μ * (2 - y) ^ α)) L₀
            (Real.mittagLefflerOne α (-μ * (2 : ℝ) ^ α))
      linarith
    have hnum_lt : |Real.mittagLefflerOne α (-μ * (2 - y) ^ α) -
          Real.mittagLefflerOne α (-μ * (2 : ℝ) ^ α)| < (L₀ / 2) * ε := by
      have hη_le : η ≤ L₀ * ε / 4 := min_le_right _ _
      linarith
    exact (div_lt_div₀ hnum_lt hden_lb (by positivity : 0 ≤ (L₀ / 2) * ε)
      (half_pos hL₀_pos)).trans_eq (mul_div_cancel_left₀ _ (half_pos hL₀_pos).ne')
  have h_deriv : |deriv (revModeProfile α μ 2) y| < ε := by
    have hy2 : y < 2 := by linarith [hy.2]
    rw [(hasDerivAt_revModeProfile hα0 hy2).deriv, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
      abs_of_pos hμ0]
    have h2y_pos : 0 < 2 - y := sub_pos.mpr hy2
    have hpow_le : |(2 - y) ^ (α - 1)| ≤ 2 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos h2y_pos _)]
      calc (2 - y) ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h2y_mem.1 (by linarith)
        _ = (2 : ℝ) ^ (1 - α) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hml_bd : |Real.mittagLeffler α α (-μ * (2 - y) ^ α)| ≤ α / Real.Gamma (α + 1) := by
      have h1 := Real.abs_mittagLeffler_self_neg_le_inv_Gamma hα0 hα1.le
        (mul_nonneg hμ0.le (Real.rpow_nonneg h2y_pos.le α))
      rw [show -(μ * (2 - y) ^ α) = -μ * (2 - y) ^ α by ring] at h1
      rwa [Real.Gamma_add_one hα0.ne', div_mul_eq_div_div, div_self hα0.ne', one_div]
    have hgam_pos : 0 < α / Real.Gamma (α + 1) :=
      div_pos hα0 (Real.Gamma_pos_of_pos (by linarith))
    have hgam_lt : α / Real.Gamma (α + 1) < (L₀ / 2) * ε / (2 * μ + 1) := by
      have hlt := hgam_bd hα0 hαd
      rwa [Real.dist_eq, sub_zero, abs_of_pos hgam_pos] at hlt
    have hnum_lt : μ * |(2 - y) ^ (α - 1)| * |Real.mittagLeffler α α (-μ * (2 - y) ^ α)| <
        (L₀ / 2) * ε := by
      calc μ * |(2 - y) ^ (α - 1)| * |Real.mittagLeffler α α (-μ * (2 - y) ^ α)|
          ≤ (μ * 2) * (α / Real.Gamma (α + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hμ0.le) hml_bd (abs_nonneg _)
              (by positivity)
        _ = (2 * μ) * (α / Real.Gamma (α + 1)) := by ring
        _ < (2 * μ + 1) * ((L₀ / 2) * ε / (2 * μ + 1)) := by
            refine mul_lt_mul' (by linarith) hgam_lt hgam_pos.le (by positivity)
        _ = (L₀ / 2) * ε := mul_div_cancel₀ _ (by positivity)
    exact (div_lt_div₀ hnum_lt hden_lb (by positivity) (half_pos hL₀_pos)).trans_eq
      (mul_div_cancel_left₀ _ (half_pos hL₀_pos).ne')
  exact ⟨h_diff1, h_deriv⟩

/-! ### 3. Homogeneous Lateral Boundary Wronskian Obstruction -/

/-- Auxiliary obstruction under identical homogeneous lateral Robin/Dirichlet/Neumann BCs:
if `u₁, u₂ : ℝ × ℝ → ℝ` satisfy the same homogeneous pointwise lateral condition
`α₀ * u_j (0, y₀) + β₀ * ux_j (0, y₀) = 0` with `α₀ ≠ 0 ∨ β₀ ≠ 0`, then the boundary
Wronskian `ux₁ (0, y₀) * u₂ (0, y₀) - ux₂ (0, y₀) * u₁ (0, y₀)` vanishes identically at `x = 0`.
Consequently, any ground truth satisfying `thm:convfrozenNewtonplus regbyalpha` with `W` bounded
away from zero on `[0, L]` must carry inhomogeneous lateral boundary traces (matching `ftilAlphaOp`
in `Cauchy3Alpha.lean`). -/
theorem wronskian_zero_at_left_of_homogeneous_lateral_robin
    {u₁ u₂ ux₁ ux₂ : ℝ × ℝ → ℝ} {α₀ β₀ y₀ : ℝ} (hne : α₀ ≠ 0 ∨ β₀ ≠ 0)
    (h1 : α₀ * u₁ (0, y₀) + β₀ * ux₁ (0, y₀) = 0)
    (h2 : α₀ * u₂ (0, y₀) + β₀ * ux₂ (0, y₀) = 0) :
    ux₁ (0, y₀) * u₂ (0, y₀) - ux₂ (0, y₀) * u₁ (0, y₀) = 0 := by
  rcases hne with hα | hβ
  · have hu1 : u₁ (0, y₀) = -(β₀ / α₀) * ux₁ (0, y₀) := by
      field_simp [hα]; linarith
    have hu2 : u₂ (0, y₀) = -(β₀ / α₀) * ux₂ (0, y₀) := by
      field_simp [hα]; linarith
    rw [hu1, hu2]; ring
  · have hux1 : ux₁ (0, y₀) = -(α₀ / β₀) * u₁ (0, y₀) := by
      field_simp [hβ]; linarith
    have hux2 : ux₂ (0, y₀) = -(α₀ / β₀) * u₂ (0, y₀) := by
      field_simp [hβ]; linarith
    rw [hux1, hux2]; ring

end Papers.arxiv_2309_13617
