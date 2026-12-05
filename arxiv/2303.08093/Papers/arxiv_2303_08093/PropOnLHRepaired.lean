module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08093.Defs

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2303_08093.D2Convexity
import Papers.arxiv_2303_08093.PropOnLHCritical
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Sharp Repaired Proposition 1 on the Lindelöf Hypothesis (`arXiv:2303.08093`, Section 5)

This module proves the sharp repaired Proposition 1 of
David Nguyen, *A note on $\theta_2$* (`arXiv:2303.08093v1`) on the range $1 \le N_1 < N \le p$
under the prime-modulus Lindelöf hypothesis `conjectureLHPrime`. The unconditional refutation of
the literal unbounded-$N$ statement is in `Papers.arxiv_2303_08093.PropOnLH`.

## Proof outline

For $0 < \varepsilon \le 1/40$, prime $p$, $a \in \mathbb{Z}$ with $p \nmid a$, $t \in \mathbb{R}$,
$s = 1 + \varepsilon + it$, and half-integers $x = k + \frac{1}{2}$ with $1 \le k < p$, we apply
the truncated Perron formula (`TauCeti.norm_truncatedPerron_LSeries_sub_sum_le`) at abscissa
$c = \varepsilon$ and height $T = p^{3/2 + 6\varepsilon}(2 + |t|)^2$. Shifting the contour to
$\mathrm{Re}(w) = -\frac{1}{2} - \varepsilon$ via the rectangular residue theorem cancels the
$x$-independent residue $D_2(s; p, a)$ at $w = 0$ upon taking differences $x_2 - x_1$. The
double-pole residue at $w = 1 - s$ is controlled via `lemma_seven_D2_tendsto_sub_one_sq` and
`lemma_seven_D2_residue`; the horizontal segments are bounded via
`lemma_nine_D2_convexity_half_to_right`; and the critical-line integral is bounded via
`exists_norm_D2_critical_line_onLH` in `Papers.arxiv_2303_08093.PropOnLHCritical`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex DirichletCharacter Filter Finset MeasureTheory Real Set Topology

/-! ## 3. Truncated Perron Formula and Rectangular Contour Shift -/

private lemma perron_height_gt {p : ℕ} [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |t| + 1 < (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp32 : (2 : ℝ) ≤ (p : ℝ) ^ (3 / 2 + 6 * ε) :=
    (show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by simp).trans_le
      ((Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
  nlinarith [abs_nonneg t]

private lemma abs_log_half_int_div_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (3 * ((k : ℝ) + 1 / 2))⁻¹ ≤ |Real.log (((k : ℝ) + 1 / 2) / (n : ℝ))| := by
  set x : ℝ := (k : ℝ) + 1 / 2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : 3 / 2 ≤ x := by dsimp [x]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 (u : ℝ) (hu : 1 < u) : (u - 1) / u ≤ Real.log u := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < u))
    rw [Real.log_inv] at h; field_simp [show u ≠ 0 by linarith] at h ⊢; linarith
  rcases le_or_gt n k with hle | hgt
  · have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    have hu : 1 < x / (n : ℝ) := by rw [one_lt_div hn_pos]; dsimp [x]; linarith
    rw [abs_of_pos (Real.log_pos hu)]
    refine le_trans ?_ (h1 (x / (n : ℝ)) hu)
    rw [show (x / (n : ℝ) - 1) / (x / (n : ℝ)) = (x - (n : ℝ)) / x by field_simp [hn_pos.ne'],
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [x]; nlinarith
  · have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
    have hu : 1 < (n : ℝ) / x := by rw [one_lt_div (by linarith)]; dsimp [x]; linarith
    rw [← abs_neg, ← Real.log_inv, inv_div, abs_of_pos (Real.log_pos hu)]
    refine le_trans ?_ (h1 ((n : ℝ) / x) hu)
    rw [show ((n : ℝ) / x - 1) / ((n : ℝ) / x) = ((n : ℝ) - x) / (n : ℝ) by
      field_simp [show x ≠ 0 by linarith],
      inv_eq_one_div, div_le_div_iff₀ (by positivity) hn_pos]
    dsimp [x]; nlinarith

private lemma perron_truncation_error_le {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40) :
    ∃ C > 0, ∀ (p : ℕ) [Fact p.Prime] (a : ℤ) (t : ℝ) (k : ℕ), 1 ≤ k → k < p →
      let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
      let x : ℝ := (k : ℝ) + 1 / 2
      let T : ℝ := (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y in (-T)..T, D2 p (a : ZMod p) (s + ((ε : ℂ) + (y : ℂ) * I)) *
            TauCeti.perronIntegrand x ε y) -
        ∑ n ∈ Finset.Ico 1 (k + 1),
          (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s‖ ≤
        C * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
  set B : ℝ := (1 + 1 / (2 * ε)) ^ 2; set C : ℝ := 12 * B / Real.pi
  refine ⟨C, by positivity, fun p _ a t k hk hkp ↦ ?_⟩
  intro s x T
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hx_lo : 3 / 2 ≤ x := by dsimp [x]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hx_hi : x ≤ (p : ℝ) := by
    have hk1 : (k : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hkp
    dsimp [x]; linarith
  have hT_pos : 0 < T := by positivity
  set f : ℕ → ℂ := fun n ↦
    (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s
  have hf_norm (n : ℕ) (hn : n ≠ 0) :
      ‖f n‖ ≤ 2 * Real.sqrt p * (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) := by
    dsimp [f]; rw [norm_div, norm_mul, Complex.norm_natCast, norm_natCast_cpow hn,
      show s.re = 1 + ε by simp [s]]
    have hK := norm_kloostermanSum_prime_le p (a * (n : ℤ))
    calc _ ≤ (n.divisors.card : ℝ) * (2 * Real.sqrt p) / (n : ℝ) ^ (1 + ε) := by gcongr
      _ = _ := by ring
  have hf_summ : LSeriesSummable f (ε : ℂ) := by
    refine Summable.of_norm_bounded ((summable_divisors_card_div_rpow
      (by linarith : (1 : ℝ) < 1 + 2 * ε)).mul_left (2 * Real.sqrt p)) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow hn, ofReal_re]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc ‖f n‖ / (n : ℝ) ^ ε
          ≤ (2 * Real.sqrt p * (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) / (n : ℝ) ^ ε := by
            gcongr; exact hf_norm n hn
        _ = 2 * Real.sqrt p * ((n.divisors.card : ℝ) / ((n : ℝ) ^ (1 + ε) * (n : ℝ) ^ ε)) := by
            ring
        _ = _ := by rw [← Real.rpow_add hn_pos, show 1 + ε + ε = 1 + 2 * ε by ring]
  have hoff (n : ℕ) (_ : f n ≠ 0) : x ≠ (n : ℝ) := fun h ↦ by
    have h2 : (2 * k + 1 : ℤ) = (2 * n : ℤ) := by
      have : (2 * k + 1 : ℝ) = (2 * n : ℝ) := by dsimp [x] at h; linarith
      exact_mod_cast this
    omega
  have hceil : ⌈x⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)]; dsimp [x]; push_cast; constructor <;> linarith
  have hL_eq (y : ℝ) : LSeries f ((ε : ℂ) + (y : ℂ) * I) =
      D2 p (a : ZMod p) (s + ((ε : ℂ) + (y : ℂ) * I)) := by
    rw [D2_eq_LSeries a (by simp [s]; linarith), LSeries, LSeries]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, f, mul_comm (n : ℤ) a, div_div,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  have hperr := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (f := f) (x := x) (c := ε) (T := T)
    (by linarith) hε hT_pos hoff hf_summ
  rw [hceil] at hperr
  rw [show (∫ y in (-T)..T, D2 p (a : ZMod p) (s + ((ε : ℂ) + (y : ℂ) * I)) *
      TauCeti.perronIntegrand x ε y) =
      ∫ y in (-T)..T, LSeries f ((ε : ℂ) + (y : ℂ) * I) * TauCeti.perronIntegrand x ε y from
    intervalIntegral.integral_congr fun y _ ↦ by rw [hL_eq y]]
  refine hperr.trans ?_
  have hterm_le (n : ℕ) :
      ‖f n‖ * ((x / (n : ℝ)) ^ ε / (Real.pi * T * |Real.log (x / (n : ℝ))|)) ≤
        (6 * Real.sqrt p * x ^ (1 + ε) / (Real.pi * T)) *
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + 2 * ε)) := by
    by_cases hn : n = 0
    · subst hn; simp [f, Real.zero_rpow (by linarith : (1 + 2 * ε : ℝ) ≠ 0)]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hlog := abs_log_half_int_div_ge hk (Nat.pos_of_ne_zero hn)
      have hlog_pos : 0 < |Real.log (x / (n : ℝ))| := lt_of_lt_of_le (by positivity) hlog
      have hinv_log : |Real.log (x / (n : ℝ))|⁻¹ ≤ 3 * x := by
        rw [inv_le_comm₀ hlog_pos (by positivity)]; exact hlog
      have hdiv_rpow : (x / (n : ℝ)) ^ ε = x ^ ε / (n : ℝ) ^ ε :=
        Real.div_rpow (by linarith : 0 ≤ x) hn_pos.le ε
      calc ‖f n‖ * ((x / (n : ℝ)) ^ ε / (Real.pi * T * |Real.log (x / (n : ℝ))|))
          ≤ (2 * Real.sqrt p * (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
              (x ^ ε / (n : ℝ) ^ ε / (Real.pi * T) * (3 * x)) := by
            rw [hdiv_rpow, show x ^ ε / (n : ℝ) ^ ε / (Real.pi * T * |Real.log (x / (n : ℝ))|) =
              x ^ ε / (n : ℝ) ^ ε / (Real.pi * T) * |Real.log (x / (n : ℝ))|⁻¹ by
              simp only [div_eq_mul_inv, mul_inv]; ring]
            gcongr; exact hf_norm n hn
        _ = (6 * Real.sqrt p * (x * x ^ ε) / (Real.pi * T)) *
              ((n.divisors.card : ℝ) / ((n : ℝ) ^ (1 + ε) * (n : ℝ) ^ ε)) := by ring
        _ = (6 * Real.sqrt p * x ^ (1 + ε) / (Real.pi * T)) *
              ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + 2 * ε)) := by
            rw [← Real.rpow_add hn_pos, show 1 + ε + ε = 1 + 2 * ε by ring,
              show x * x ^ ε = x ^ (1 + ε) by rw [Real.rpow_add (by linarith), Real.rpow_one]]
  have htsum_le : ∑' n : ℕ, ‖f n‖ * ((x / (n : ℝ)) ^ ε / (Real.pi * T * |Real.log (x / (n : ℝ))|)) ≤
      (6 * Real.sqrt p * x ^ (1 + ε) / (Real.pi * T)) * B := by
    have hsb := (summable_divisors_card_div_rpow (by linarith : (1 : ℝ) < 1 + 2 * ε)).mul_left
      (6 * Real.sqrt p * x ^ (1 + ε) / (Real.pi * T))
    have hsf := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsb
    refine (hsf.tsum_le_tsum hterm_le hsb).trans ?_
    rw [tsum_mul_left]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [B] using tsum_divisors_card_div_rpow_le (by linarith : (1 : ℝ) < 1 + 2 * ε)
  refine htsum_le.trans ?_
  have hT_ge : (p : ℝ) ^ (3 / 2 + 6 * ε) ≤ T := by
    dsimp [T]; have : (1 : ℝ) ≤ (2 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    nlinarith [Real.rpow_pos_of_pos hp_pos (3 / 2 + 6 * ε)]
  have hx_pow : x ^ (1 + ε) * x ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (3 / 2 + ε) := by
    rw [← Real.rpow_add (by linarith), show 1 + ε + 1 / 2 = 3 / 2 + ε by ring]
    exact Real.rpow_le_rpow (by linarith) hx_hi (by linarith)
  have hxp_le : (p : ℝ) ^ (3 / 2 + ε) ≤ (p : ℝ) ^ (3 / 2 + 6 * ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsqrt_le : Real.sqrt p ≤ (p : ℝ) ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hx_inv : x ^ (1 + ε) / T ≤ x ^ (-(1 / 2 : ℝ)) := by
    rw [div_le_iff₀ hT_pos, Real.rpow_neg (by linarith), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact (hx_pow.trans hxp_le).trans hT_ge
  calc (6 * Real.sqrt p * x ^ (1 + ε) / (Real.pi * T)) * B
      = (6 * B / Real.pi) * Real.sqrt p * (x ^ (1 + ε) / T) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ (6 * B / Real.pi) * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by gcongr
    _ ≤ C * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
        dsimp [C]; gcongr; linarith [show 0 < B / Real.pi by positivity]

private lemma perron_res_w1_le {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    {ε t x : ℝ} (hε : 0 < ε) (hx_lo : 3 / 2 ≤ x) (hx_hi : x ≤ (p : ℝ)) :
    let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
    let F : ℂ → ℂ := fun w ↦ D2 p (a : ZMod p) (s + w) * (x : ℂ) ^ w / w
    MeromorphicAt F (1 - s) ∧
      ‖TauCeti.Contour.residue F (1 - s)‖ ≤
        (1 + 2 * (|Real.eulerMascheroniConstant| + 1)) * (1 + ε⁻¹) ^ 2 *
          (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
  intro s F
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hA_unit : IsUnit (a : ZMod p) :=
    IsUnit.mk0 (a : ZMod p) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
  set w₁ : ℂ := 1 - s
  have hw1_ne0 : w₁ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [w₁, s] at hre; linarith
  set H : ℂ → ℂ := Function.update (fun u : ℂ ↦ (u - 1) ^ 2 * D2 p (a : ZMod p) u) 1
    ((ArithmeticFunction.moebius p : ℂ) / (p : ℂ))
  have hH_diff : Differentiable ℂ H := by
    rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
      (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ)), continuousAt_iff_punctured_nhds,
      ← Set.compl_eq_univ_sdiff]
    refine ⟨DifferentiableOn.congr (f := fun u : ℂ ↦ (u - 1) ^ 2 * D2 p (a : ZMod p) u)
        (fun u hu ↦ (((differentiableAt_id.sub_const 1).pow 2).mul
          (differentiableAt_D2 (a : ZMod p) hu)).differentiableWithinAt)
        (fun u hu ↦ by simp only [H, mem_compl_iff, mem_singleton_iff] at hu ⊢; simp [hu]), ?_⟩
    rw [show H 1 = (ArithmeticFunction.moebius p : ℂ) / (p : ℂ) by simp [H]]
    refine (lemma_seven_D2_tendsto_sub_one_sq hA_unit).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [mem_compl_iff, mem_singleton_iff] at hu; simp [H, hu]
  have hH1 : H 1 = -((p : ℂ)⁻¹) := by
    simp [H, ArithmeticFunction.moebius_apply_prime hp, div_eq_mul_inv]
  have hH'_1 : deriv H 1 =
      2 * (-(1 : ℂ)) * (p : ℂ)⁻¹ * ((Real.eulerMascheroniConstant : ℂ) - Complex.log (p : ℂ)) := by
    have hD2_res := lemma_seven_D2_residue hA_unit
    rw [ArithmeticFunction.moebius_apply_prime hp] at hD2_res
    have h1 := TauCeti.Contour.residue_div_sub_pow_of_analyticAt
      (g := H) (z₀ := 1) (hH_diff.analyticAt 1) 1
    have hcongr : TauCeti.Contour.residue (D2 p (a : ZMod p)) 1 =
        TauCeti.Contour.residue (fun u : ℂ ↦ H u / (u - 1) ^ 2) 1 := by
      refine TauCeti.Contour.residue_congr_nhdsNE ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
      simp only [H, Function.update_of_ne hu]; field_simp [hne]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at h1
    rw [← h1, ← hcongr]; simpa using hD2_res
  set G : ℂ → ℂ := fun w ↦ H (s + w) * ((x : ℂ) ^ w / w)
  have hG_an : AnalyticAt ℂ G w₁ :=
    ((hH_diff.comp ((differentiable_const s).add differentiable_id)).analyticAt w₁).mul
      (((differentiable_id.const_cpow (Or.inl hx0)).analyticAt w₁).div
        (differentiable_id.analyticAt w₁) hw1_ne0)
  have hF_eq1 : F =ᶠ[𝓝[≠] w₁] fun w ↦ G w / (w - w₁) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w - w₁ ≠ 0 := sub_ne_zero.mpr hw
    have hsw1 : s + w ≠ 1 := fun h ↦ hne (by dsimp [w₁]; linear_combination h)
    have hsw_eq : s + w - 1 = w - w₁ := by dsimp [w₁]; ring
    simp only [F, G, H, Function.update_of_ne hsw1, hsw_eq]; field_simp [hne]
  refine ⟨(hG_an.meromorphicAt.div
    (((analyticAt_id.sub analyticAt_const).pow 2).meromorphicAt)).congr hF_eq1.symm, ?_⟩
  have hres1 : TauCeti.Contour.residue F w₁ = deriv G w₁ := by
    rw [TauCeti.Contour.residue_congr_nhdsNE hF_eq1,
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt hG_an 1]; simp [iteratedDeriv_one]
  have hd_H : HasDerivAt (fun w : ℂ ↦ H (s + w)) (deriv H 1) w₁ := by
    have h := (hH_diff (s + w₁)).hasDerivAt.comp w₁ ((hasDerivAt_id w₁).const_add s)
    rw [show s + w₁ = 1 by dsimp [w₁]; ring, mul_one] at h; exact h
  have hd_q : HasDerivAt (fun w : ℂ ↦ (x : ℂ) ^ w / w)
      (((x : ℂ) ^ w₁ * Complex.log (x : ℂ) * w₁ - (x : ℂ) ^ w₁) / w₁ ^ 2) w₁ := by
    have hdiv := ((hasDerivAt_id w₁).const_cpow (Or.inl hx0)).div (hasDerivAt_id w₁) hw1_ne0
    simpa only [Pi.div_def, id_eq, mul_one] using hdiv
  have hdG : deriv G w₁ =
      deriv H 1 * ((x : ℂ) ^ w₁ / w₁) +
        H 1 * (((x : ℂ) ^ w₁ * Complex.log (x : ℂ) * w₁ - (x : ℂ) ^ w₁) / w₁ ^ 2) := by
    have h := hd_H.mul hd_q
    rw [show s + w₁ = 1 by dsimp [w₁]; ring] at h; exact h.deriv
  have hw1_ge : ε ≤ ‖w₁‖ := by
    have := Complex.abs_re_le_norm w₁
    rw [show w₁.re = -ε by simp [w₁, s], abs_neg, abs_of_pos hε] at this; exact this
  have hw1_inv : ‖w₁‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hw1_ge
  have hxw1 : ‖(x : ℂ) ^ w₁‖ = x ^ (-ε) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show w₁.re = -ε by simp [w₁, s]]
  have hlogp : ‖Complex.log (p : ℂ)‖ = Real.log (p : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  have hlogx : ‖Complex.log (x : ℂ)‖ = Real.log x := by
    rw [← Complex.ofReal_log hx_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  have hH1_norm : ‖H 1‖ = (p : ℝ)⁻¹ := by rw [hH1, norm_neg, norm_inv, Complex.norm_natCast]
  have hH'1_norm : ‖deriv H 1‖ ≤ 2 * (p : ℝ)⁻¹ * (|Real.eulerMascheroniConstant| + Real.log p) := by
    rw [hH'_1, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_neg, norm_one, mul_one,
      norm_inv, Complex.norm_natCast]
    gcongr
    calc ‖(Real.eulerMascheroniConstant : ℂ) - Complex.log (p : ℂ)‖
        ≤ ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖Complex.log (p : ℂ)‖ := norm_sub_le _ _
      _ = |Real.eulerMascheroniConstant| + Real.log p := by
          rw [Complex.norm_real, Real.norm_eq_abs, hlogp]
  have hlog_le_p : Real.log (p : ℝ) ≤ (p : ℝ) :=
    (Real.log_le_sub_one_of_pos hp_pos).trans (by linarith)
  have hlogx_le_p : Real.log x ≤ (p : ℝ) := (Real.log_le_log hx_pos hx_hi).trans hlog_le_p
  have hterm1 : ‖deriv H 1 * ((x : ℂ) ^ w₁ / w₁)‖ ≤
      2 * (|Real.eulerMascheroniConstant| + 1) * ε⁻¹ * x ^ (-ε) := by
    rw [norm_mul, norm_div, hxw1, div_eq_mul_inv]
    have h1 : (p : ℝ)⁻¹ * (|Real.eulerMascheroniConstant| + Real.log p) ≤
        |Real.eulerMascheroniConstant| + 1 := by
      rw [inv_mul_le_iff₀ hp_pos]; nlinarith [abs_nonneg Real.eulerMascheroniConstant]
    have h2 : ‖deriv H 1‖ ≤ 2 * ((p : ℝ)⁻¹ * (|Real.eulerMascheroniConstant| + Real.log p)) := by
      linarith [hH'1_norm]
    calc ‖deriv H 1‖ * (x ^ (-ε) * ‖w₁‖⁻¹)
        ≤ (2 * ((p : ℝ)⁻¹ * (|Real.eulerMascheroniConstant| + Real.log p))) *
            (x ^ (-ε) * ε⁻¹) := by gcongr
      _ ≤ (2 * (|Real.eulerMascheroniConstant| + 1)) * (x ^ (-ε) * ε⁻¹) := by gcongr
      _ = _ := by ring
  have hterm2 : ‖H 1 * (((x : ℂ) ^ w₁ * Complex.log (x : ℂ) * w₁ - (x : ℂ) ^ w₁) / w₁ ^ 2)‖ ≤
      (ε⁻¹ + ε⁻¹ ^ 2) * x ^ (-ε) := by
    rw [norm_mul, hH1_norm, norm_div, norm_pow]
    have hnum : ‖(x : ℂ) ^ w₁ * Complex.log (x : ℂ) * w₁ - (x : ℂ) ^ w₁‖ ≤
        x ^ (-ε) * (Real.log x * ‖w₁‖ + 1) := by
      calc _ ≤ ‖(x : ℂ) ^ w₁ * Complex.log (x : ℂ) * w₁‖ + ‖(x : ℂ) ^ w₁‖ := norm_sub_le _ _
        _ = x ^ (-ε) * (Real.log x * ‖w₁‖ + 1) := by
            rw [norm_mul, norm_mul, hxw1, hlogx]; ring
    have hw1_pos : 0 < ‖w₁‖ := by linarith
    have hpl : (p : ℝ)⁻¹ * Real.log x ≤ 1 := by rw [inv_mul_le_iff₀ hp_pos]; linarith
    have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc (p : ℝ)⁻¹ * (‖(x : ℂ) ^ w₁ * Complex.log (x : ℂ) * w₁ - (x : ℂ) ^ w₁‖ / ‖w₁‖ ^ 2)
        ≤ (p : ℝ)⁻¹ * (x ^ (-ε) * (Real.log x * ‖w₁‖ + 1) / ‖w₁‖ ^ 2) := by gcongr
      _ = ((p : ℝ)⁻¹ * Real.log x * ‖w₁‖⁻¹ + (p : ℝ)⁻¹ * ‖w₁‖⁻¹ ^ 2) * x ^ (-ε) := by
          field_simp [hw1_pos.ne']
      _ ≤ (1 * ε⁻¹ + 1 * ε⁻¹ ^ 2) * x ^ (-ε) := by gcongr
      _ = _ := by ring
  have hx_cmp : x ^ (-ε) ≤ (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
    have hx_half : x ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 + ε) :=
      (Real.rpow_le_rpow hx_pos.le hx_hi (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hx_neg : x ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    rw [Real.rpow_neg hx_pos.le (1 / 2 : ℝ), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc x ^ (-ε) * x ^ (1 / 2 : ℝ) ≤ 1 * (p : ℝ) ^ (1 / 2 + ε) := by gcongr
      _ = _ := one_mul _
  rw [hres1, hdG]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (2 * (|Real.eulerMascheroniConstant| + 1) * ε⁻¹ + (ε⁻¹ + ε⁻¹ ^ 2)) * x ^ (-ε) := by linarith
    _ ≤ ((1 + 2 * (|Real.eulerMascheroniConstant| + 1)) * (1 + ε⁻¹) ^ 2) * x ^ (-ε) := by
        gcongr; nlinarith [inv_pos.mpr hε, abs_nonneg Real.eulerMascheroniConstant]
    _ ≤ ((1 + 2 * (|Real.eulerMascheroniConstant| + 1)) * (1 + ε⁻¹) ^ 2) *
          ((p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

private lemma perron_hor_seg_le {p : ℕ} [Fact p.Prime] {a : ℤ}
    {ε t x Ch : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40) (hCh : 0 < Ch)
    (hx_lo : 3 / 2 ≤ x) (hx_hi : x ≤ (p : ℝ))
    (hhor_bd : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 + 2 * ε → 1 ≤ |s.im| →
      ‖D2 p (a : ZMod p) s‖ ≤
        Ch * ((p : ℝ) ^ (5 / 4 + ε) * (1 + |s.im|) ^ (1 / 2 + ε)) ^
            ((1 + 2 * ε - s.re) / (1 / 2 + 2 * ε)) *
          ((p : ℝ) ^ (1 / 2 + 2 * ε)) ^ ((s.re - 1 / 2) / (1 / 2 + 2 * ε)))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
    let T : ℝ := (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2
    let σL : ℝ := -(1 / 2) - ε
    let F : ℂ → ℂ := fun w ↦ D2 p (a : ZMod p) (s + w) * (x : ℂ) ^ w / w
    ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ u in σL..ε, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
      (2 * Ch / Real.pi) * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
  intro s T σL F
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  have hT_gt : |t| + 1 < T := perron_height_gt (p := p) hε t
  have hT_pos : 0 < T := by linarith [abs_nonneg t]
  have h2piI_n : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [norm_mul, h2piI_n]
  have hA_le : (p : ℝ) ^ (5 / 4 + ε) * (2 * T) ^ (1 / 2 + ε) * x ^ (-(1 / 2) - ε) / T ≤
      4 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
    have h2T : (2 * T) ^ (1 / 2 + ε) ≤ 2 * T ^ (1 / 2 + ε) := by
      rw [Real.mul_rpow (by norm_num) hT_pos.le]
      have : (2 : ℝ) ^ (1 / 2 + ε) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one _)
      gcongr
    have hx_neg : x ^ (-(1 / 2) - ε) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hT_pow : T ^ (1 / 2 + ε) / T = T ^ (-(1 / 2) + ε) := by
      rw [← Real.rpow_sub_one hT_pos.ne']; congr 1; ring
    have hT_neg : T ^ (-(1 / 2) + ε) ≤ (p : ℝ) ^ (-(3 / 4) - (3 / 2) * ε + 6 * ε ^ 2) := by
      dsimp [T]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp_pos.le]
      have h1 : ((2 + |t|) ^ 2) ^ (-(1 / 2) + ε) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [abs_nonneg t]) (by linarith)
      calc _ ≤ (p : ℝ) ^ ((3 / 2 + 6 * ε) * (-(1 / 2) + ε)) * 1 := by gcongr
        _ = _ := by rw [mul_one]; congr 1; ring
    have hp_comb : (p : ℝ) ^ (5 / 4 + ε) * (p : ℝ) ^ (-(3 / 4) - (3 / 2) * ε + 6 * ε ^ 2) ≤
        (p : ℝ) ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    calc (p : ℝ) ^ (5 / 4 + ε) * (2 * T) ^ (1 / 2 + ε) * x ^ (-(1 / 2) - ε) / T
        ≤ (p : ℝ) ^ (5 / 4 + ε) * (2 * T ^ (1 / 2 + ε)) * x ^ (-(1 / 2 : ℝ)) / T := by gcongr
      _ = 2 * ((p : ℝ) ^ (5 / 4 + ε) * (T ^ (1 / 2 + ε) / T)) * x ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 2 * ((p : ℝ) ^ (5 / 4 + ε) * (p : ℝ) ^ (-(3 / 4) - (3 / 2) * ε + 6 * ε ^ 2)) *
            x ^ (-(1 / 2 : ℝ)) := by rw [hT_pow]; gcongr
      _ ≤ 2 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ 4 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
          linarith [show 0 ≤ (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) by positivity]
  have hB_le : (p : ℝ) ^ (1 / 2 + 2 * ε) * x ^ ε / T ≤
      4 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
    have hx_le : x ^ ε * x ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add hx_pos, show ε + 1 / 2 = 1 / 2 + ε by ring]
      exact Real.rpow_le_rpow hx_pos.le hx_hi (by linarith)
    have hT_ge2 : (p : ℝ) ^ (1 / 2 + 2 * ε) ≤ T := by
      have h1 : (p : ℝ) ^ (1 / 2 + 2 * ε) ≤ (p : ℝ) ^ (3 / 2 + 6 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (1 : ℝ) ≤ (2 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
      have h3 : (p : ℝ) ^ (3 / 2 + 6 * ε) ≤ T := by
        dsimp [T]; nlinarith [Real.rpow_pos_of_pos hp_pos (3 / 2 + 6 * ε)]
      linarith
    have hstep : (p : ℝ) ^ (1 / 2 + 2 * ε) * x ^ ε / T ≤
        (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
      rw [div_le_iff₀ hT_pos, Real.rpow_neg hx_pos.le,
        show (p : ℝ) ^ (1 / 2 + ε) * (x ^ (1 / 2 : ℝ))⁻¹ * T =
          ((p : ℝ) ^ (1 / 2 + ε) * T) / x ^ (1 / 2 : ℝ) by ring,
        le_div_iff₀ (by positivity : 0 < x ^ (1 / 2 : ℝ))]
      calc (p : ℝ) ^ (1 / 2 + 2 * ε) * x ^ ε * x ^ (1 / 2 : ℝ)
          = (p : ℝ) ^ (1 / 2 + 2 * ε) * (x ^ ε * x ^ (1 / 2 : ℝ)) := by ring
        _ ≤ T * (p : ℝ) ^ (1 / 2 + ε) := mul_le_mul hT_ge2 hx_le (by positivity) hT_pos.le
        _ = _ := by ring
    linarith [show 0 ≤ (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) by positivity]
  have hint_bd : ‖∫ u in σL..ε, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
      (ε - σL) * (Ch * (4 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)))) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Ch * (4 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)))) fun u hu ↦ ?_).trans_eq (by
        rw [abs_of_nonneg (by dsimp [σL]; linarith)]; ring)
    rw [Set.uIoc_of_le (by dsimp [σL]; linarith)] at hu
    set w : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
    have hw_re : w.re = u := by simp [w]
    have hw_im_abs : |w.im| = T := by simp [w, abs_mul, hsgn, abs_of_pos hT_pos]
    have hsw_re : (s + w).re = 1 + ε + u := by simp [s, w]
    have hsw_im : |(s + w).im| = |t + sgn * T| := by simp [s, w]
    have him_ge : 1 ≤ |(s + w).im| := by
      rw [hsw_im]; have h1 := abs_sub (t + sgn * T) t; simp only [add_sub_cancel_left] at h1
      rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos] at h1; linarith
    have him_ub : 1 + |(s + w).im| ≤ 2 * T := by
      rw [hsw_im]
      have h1 := (abs_add_le t (sgn * T)).trans (by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos])
      linarith
    have hD2 := hhor_bd (s + w) (by rw [hsw_re]; dsimp [σL] at hu; linarith [hu.1])
      (by rw [hsw_re]; linarith [hu.2]) him_ge
    set θ : ℝ := (1 / 2 + ε + u) / (1 / 2 + 2 * ε)
    have hθ_re : ((s + w).re - 1 / 2) / (1 / 2 + 2 * ε) = θ := by rw [hsw_re]; dsimp [θ]; ring
    have hθ_1m : (1 + 2 * ε - (s + w).re) / (1 / 2 + 2 * ε) = 1 - θ := by
      rw [hsw_re]; dsimp [θ]; have : (1 / 2 + 2 * ε : ℝ) ≠ 0 := by linarith
      field_simp [this]; ring
    have hθ0 : 0 ≤ θ := div_nonneg (by dsimp [σL] at hu; linarith [hu.1]) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu.2])
    have hxu_eq : x ^ u = (x ^ (-(1 / 2) - ε)) ^ (1 - θ) * (x ^ ε) ^ θ := by
      rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; dsimp [θ]
      have hden : (1 / 2 + 2 * ε : ℝ) ≠ 0 := by linarith
      field_simp [hden]; ring
    have hw_norm_ge : T ≤ ‖w‖ := by rw [← hw_im_abs]; exact Complex.abs_im_le_norm w
    set A₀ : ℝ := (p : ℝ) ^ (5 / 4 + ε) * (2 * T) ^ (1 / 2 + ε)
    set B₀ : ℝ := (p : ℝ) ^ (1 / 2 + 2 * ε)
    have hD2' : ‖D2 p (a : ZMod p) (s + w)‖ ≤ Ch * A₀ ^ (1 - θ) * B₀ ^ θ := by
      rw [hθ_1m, hθ_re] at hD2
      have h1 : (p : ℝ) ^ (5 / 4 + ε) * (1 + |(s + w).im|) ^ (1 / 2 + ε) ≤ A₀ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) him_ub (by linarith))
          (by positivity)
      exact hD2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by linarith)) hCh.le)
        (by positivity))
    dsimp [F]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hw_re]
    have halg : (Ch * A₀ ^ (1 - θ) * B₀ ^ θ) * ((x ^ (-(1 / 2) - ε)) ^ (1 - θ) * (x ^ ε) ^ θ) / T =
        Ch * ((A₀ * x ^ (-(1 / 2) - ε) / T) ^ (1 - θ) * (B₀ * x ^ ε / T) ^ θ) := by
      have hT1 : T ^ (1 - θ) * T ^ θ = T := by
        rw [← Real.rpow_add hT_pos, sub_add_cancel, Real.rpow_one]
      have hL : (A₀ * x ^ (-(1 / 2) - ε) / T) ^ (1 - θ) =
          A₀ ^ (1 - θ) * (x ^ (-(1 / 2) - ε)) ^ (1 - θ) / T ^ (1 - θ) := by
        rw [Real.div_rpow (by positivity) hT_pos.le,
          Real.mul_rpow (by positivity) (by positivity)]
      have hR : (B₀ * x ^ ε / T) ^ θ = B₀ ^ θ * (x ^ ε) ^ θ / T ^ θ := by
        rw [Real.div_rpow (by positivity) hT_pos.le,
          Real.mul_rpow (by positivity) (by positivity)]
      rw [hL, hR, div_mul_div_comm, hT1]; ring
    calc ‖D2 p (a : ZMod p) (s + w)‖ * x ^ u / ‖w‖
        ≤ (Ch * A₀ ^ (1 - θ) * B₀ ^ θ) * ((x ^ (-(1 / 2) - ε)) ^ (1 - θ) * (x ^ ε) ^ θ) / T := by
          rw [← hxu_eq]; gcongr
      _ = Ch * ((A₀ * x ^ (-(1 / 2) - ε) / T) ^ (1 - θ) * (B₀ * x ^ ε / T) ^ θ) := halg
      _ ≤ Ch * max (A₀ * x ^ (-(1 / 2) - ε) / T) (B₀ * x ^ ε / T) :=
          mul_le_mul_of_nonneg_left (rpow_convex_le_max (by positivity) (by positivity) hθ0 hθ1)
            hCh.le
      _ ≤ Ch * (4 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (max_le hA_le hB_le) hCh.le
  have hlen : ε - σL ≤ 1 := by dsimp [σL]; linarith
  calc (2 * Real.pi)⁻¹ * ‖∫ u in σL..ε, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * (1 * (Ch * (4 * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ))))) :=
        mul_le_mul_of_nonneg_left (hint_bd.trans (mul_le_mul_of_nonneg_right hlen (by positivity)))
          (by positivity)
    _ = _ := by ring

private lemma perron_left_vert_le {p : ℕ} [Fact p.Prime] {a : ℤ}
    {ε t x Cl : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40) (hCl : 0 < Cl) (hx_lo : 3 / 2 ≤ x)
    (hcrit_bd : ∀ τ : ℝ, ‖D2 p (a : ZMod p) ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤
      Cl * (p : ℝ) ^ (1 / 2 + ε / 4) * (1 + |τ|) ^ (ε / 4) +
        Cl * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) * (1 + |τ|) ^ (1 / 2 + ε / 4)) :
    let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
    let T : ℝ := (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2
    let σL : ℝ := -(1 / 2) - ε
    let F : ℂ → ℂ := fun w ↦ D2 p (a : ZMod p) (s + w) * (x : ℂ) ^ w / w
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y in (-T)..T, F ((σL : ℂ) + (y : ℂ) * I)‖ ≤
      (144 * Cl * (8 / ε) / Real.pi) * (p : ℝ) ^ (1 / 2 + ε) *
        x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
  intro s T σL F
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hT_gt : |t| + 1 < T := perron_height_gt (p := p) hε t
  have hT_pos : 0 < T := by linarith [abs_nonneg t]
  have h2pi_n : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, h2pi_n]
  have hM_def (y : ℝ) (hy : y ∈ Set.Icc (-T) T) :
      ‖F ((σL : ℂ) + (y : ℂ) * I)‖ ≤
        (4 * x ^ (-(1 / 2 : ℝ)) * (Cl * (p : ℝ) ^ (1 / 2 + ε / 4) * (2 * T) ^ (ε / 4) +
          Cl * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) * (2 * T) ^ (1 / 2 + ε / 4))) * (1 + |y|)⁻¹ := by
    have hy_abs : |y| ≤ T := abs_le.mpr hy
    set w : ℂ := (σL : ℂ) + (y : ℂ) * I
    have hsw : s + w = (1 / 2 : ℂ) + ((t + y : ℝ) : ℂ) * I := by
      dsimp [s, w, σL]; push_cast; ring
    have hw_norm : (1 + |y|) / 4 ≤ ‖w‖ := by
      have h1 : 1 / 2 ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w; rw [show w.re = σL by simp [w]] at this
        rw [abs_of_neg (by dsimp [σL]; linarith)] at this; dsimp [σL] at this; linarith
      have h2 : |y| ≤ ‖w‖ := by have := Complex.abs_im_le_norm w; simpa [w] using this
      linarith
    have h1ty : 1 + |t + y| ≤ 2 * T := by linarith [abs_add_le t y]
    have hx_le : x ^ σL ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [σL]; linarith)
    dsimp [F]; rw [norm_div, norm_mul, hsw, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      show w.re = σL by simp [w]]
    calc ‖D2 p (a : ZMod p) ((1 / 2 : ℂ) + ((t + y : ℝ) : ℂ) * I)‖ * x ^ σL / ‖w‖
        ≤ (Cl * (p : ℝ) ^ (1 / 2 + ε / 4) * (2 * T) ^ (ε / 4) +
            Cl * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) * (2 * T) ^ (1 / 2 + ε / 4)) *
            x ^ (-(1 / 2 : ℝ)) / ((1 + |y|) / 4) := by
          gcongr; exact (hcrit_bd (t + y)).trans (by gcongr)
      _ = _ := by rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
  have hcont_F : Continuous (fun y : ℝ ↦ ‖F ((σL : ℂ) + (y : ℂ) * I)‖) := by
    refine Continuous.norm ?_
    refine Continuous.div ?_ (continuous_const.add (continuous_ofReal.mul continuous_const))
      fun y ↦ by intro h; have hre := congrArg Complex.re h; simp [σL] at hre; linarith
    refine Continuous.mul ?_
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).const_cpow (Or.inl hx0))
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    exact (differentiableAt_D2 (a : ZMod p) (fun h ↦ by
      have hre := congrArg Complex.re h; simp [s, σL] at hre)).continuousAt.comp
      (f := fun u : ℝ ↦ s + ((σL : ℂ) + (u : ℂ) * I)) (by fun_prop)
  have hint_inv : IntervalIntegrable (fun y : ℝ ↦ (1 + |y|)⁻¹) volume (-T) T :=
    ((continuous_const.add continuous_abs).inv₀ fun y ↦ by
      change (1 : ℝ) + |y| ≠ 0; linarith [abs_nonneg y]).intervalIntegrable (-T) T
  have hint_le : ‖∫ y in (-T)..T, F ((σL : ℂ) + (y : ℂ) * I)‖ ≤
      (4 * x ^ (-(1 / 2 : ℝ)) * (Cl * (p : ℝ) ^ (1 / 2 + ε / 4) * (2 * T) ^ (ε / 4) +
        Cl * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) * (2 * T) ^ (1 / 2 + ε / 4))) *
        (2 * Real.log (1 + T)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    rw [← integral_inv_one_add_abs_eq hT_pos.le, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) (hcont_F.intervalIntegrable _ _)
      (hint_inv.const_mul _) hM_def
  have hlog_bd : Real.log (1 + T) ≤ (8 / ε) * (2 * T) ^ (ε / 8) := by
    have hT1 : (1 : ℝ) ≤ T := by linarith [abs_nonneg t]
    calc Real.log (1 + T) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
      _ ≤ (ε / 8)⁻¹ * (2 * T) ^ (ε / 8) := log_le_inv_mul_rpow (by linarith) (by linarith)
      _ = (8 / ε) * (2 * T) ^ (ε / 8) := by ring
  have h2t_le : (2 + |t|) ^ 2 ≤ 4 * (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have hterm1_bd : (2 * T) ^ (ε / 4) * (2 * T) ^ (ε / 8) ≤
      8 * (p : ℝ) ^ (3 * ε / 4) * (1 + |t|) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show ε / 4 + ε / 8 = 3 * ε / 8 by ring]
    dsimp [T]
    rw [show 2 * ((p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2) =
      2 * (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hp_pos.le]
    have h2_le : (2 : ℝ) ^ (3 * ε / 8) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one _)
    have hp_le : (p : ℝ) ^ ((3 / 2 + 6 * ε) * (3 * ε / 8)) ≤ (p : ℝ) ^ (3 * ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have ht_le : ((2 + |t|) ^ 2) ^ (3 * ε / 8) ≤ 4 * (1 + |t|) ^ 2 :=
      ((Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg t]) (by linarith)).trans_eq
        (Real.rpow_one _)).trans h2t_le
    calc _ ≤ 2 * (p : ℝ) ^ (3 * ε / 4) * (4 * (1 + |t|) ^ 2) := by gcongr
      _ = _ := by ring
  have hterm2_bd : (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) *
      ((2 * T) ^ (1 / 2 + ε / 4) * (2 * T) ^ (ε / 8)) ≤
      8 * (p : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show 1 / 2 + ε / 4 + ε / 8 = 1 / 2 + 3 * ε / 8 by ring]
    dsimp [T]
    rw [show 2 * ((p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2) =
      2 * (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hp_pos.le]
    have h2_le : (2 : ℝ) ^ (1 / 2 + 3 * ε / 8) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one _)
    have ht_le : ((2 + |t|) ^ 2) ^ (1 / 2 + 3 * ε / 8) ≤ 4 * (1 + |t|) ^ 2 :=
      ((Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg t]) (by linarith)).trans_eq
        (Real.rpow_one _)).trans h2t_le
    have hp_comb : (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) *
        (p : ℝ) ^ ((3 / 2 + 6 * ε) * (1 / 2 + 3 * ε / 8)) ≤ (p : ℝ) ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    calc _ = 2 ^ (1 / 2 + 3 * ε / 8) *
            ((p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) *
              (p : ℝ) ^ ((3 / 2 + 6 * ε) * (1 / 2 + 3 * ε / 8))) *
            ((2 + |t|) ^ 2) ^ (1 / 2 + 3 * ε / 8) := by ring
      _ ≤ 2 * (p : ℝ) ^ (1 / 2 + ε) * (4 * (1 + |t|) ^ 2) := by gcongr
      _ = _ := by ring
  have hp_v1 : (p : ℝ) ^ (1 / 2 + ε / 4) * (p : ℝ) ^ (3 * ε / 4) = (p : ℝ) ^ (1 / 2 + ε) := by
    rw [← Real.rpow_add hp_pos]; congr 1; ring
  calc (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T, F ((σL : ℂ) + (y : ℂ) * I)‖
      ≤ (2 * Real.pi)⁻¹ * ((4 * x ^ (-(1 / 2 : ℝ)) *
          (Cl * (p : ℝ) ^ (1 / 2 + ε / 4) * (2 * T) ^ (ε / 4) +
            Cl * (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) * (2 * T) ^ (1 / 2 + ε / 4))) *
          (2 * ((8 / ε) * (2 * T) ^ (ε / 8)))) := by gcongr; exact hint_le.trans (by gcongr)
    _ = (4 * Cl * (8 / ε) / Real.pi) * x ^ (-(1 / 2 : ℝ)) *
          ((p : ℝ) ^ (1 / 2 + ε / 4) * ((2 * T) ^ (ε / 4) * (2 * T) ^ (ε / 8)) +
            (p : ℝ) ^ (-(1 / 2 : ℝ) + ε / 4) *
              ((2 * T) ^ (1 / 2 + ε / 4) * (2 * T) ^ (ε / 8))) := by ring
    _ ≤ (4 * Cl * (8 / ε) / Real.pi) * x ^ (-(1 / 2 : ℝ)) *
          ((p : ℝ) ^ (1 / 2 + ε / 4) * (8 * (p : ℝ) ^ (3 * ε / 4) * (1 + |t|) ^ 2) +
            8 * (p : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ 2) := by gcongr
    _ = (64 * Cl * (8 / ε) / Real.pi) * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) *
          (1 + |t|) ^ 2 := by
        rw [show (p : ℝ) ^ (1 / 2 + ε / 4) * (8 * (p : ℝ) ^ (3 * ε / 4) * (1 + |t|) ^ 2) =
          8 * ((p : ℝ) ^ (1 / 2 + ε / 4) * (p : ℝ) ^ (3 * ε / 4)) * (1 + |t|) ^ 2 by ring,
          hp_v1]; ring
    _ ≤ (144 * Cl * (8 / ε) / Real.pi) * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) *
          (1 + |t|) ^ 2 := by
        gcongr; linarith [show 0 < Cl * (8 / ε) / Real.pi by positivity]

private lemma perron_rect_shift_le (hLH : conjectureLHPrime) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 40) :
    ∃ C > 0, ∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ (p : ℤ) ∣ a →
      ∀ (t : ℝ) (k : ℕ), 1 ≤ k → k < p →
        let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
        let x : ℝ := (k : ℝ) + 1 / 2
        let T : ℝ := (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ y in (-T)..T, D2 p (a : ZMod p) (s + ((ε : ℂ) + (y : ℂ) * I)) *
              TauCeti.perronIntegrand x ε y) -
          D2 p (a : ZMod p) s‖ ≤
          C * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
  obtain ⟨Ch, hCh, hhor_bd⟩ := lemma_nine_D2_convexity_half_to_right hε (by linarith)
  obtain ⟨Cl, hCl, hcrit_bd⟩ :=
    exists_norm_D2_critical_line_onLH hLH (η := ε / 4) (by linarith) (by linarith)
  set C_res : ℝ := (1 + 2 * (|Real.eulerMascheroniConstant| + 1)) * (1 + ε⁻¹) ^ 2
  set C_hor : ℝ := 4 * Ch / Real.pi; set C_v : ℝ := 144 * Cl * (8 / ε) / Real.pi
  set C : ℝ := C_res + C_hor + C_v
  refine ⟨C, by positivity, fun p _ a ha t k hk hkp ↦ ?_⟩
  intro s x T
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hA_unit : IsUnit (a : ZMod p) :=
    IsUnit.mk0 (a : ZMod p) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
  have hx_lo : 3 / 2 ≤ x := by dsimp [x]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hx_hi : x ≤ (p : ℝ) := by
    have hk1 : (k : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hkp
    dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hT_gt : |t| + 1 < T := perron_height_gt (p := p) hε t
  have hT_pos : 0 < T := by linarith [abs_nonneg t]
  set σL : ℝ := -(1 / 2) - ε
  set F : ℂ → ℂ := fun w ↦ D2 p (a : ZMod p) (s + w) * (x : ℂ) ^ w / w
  set w₀ : ℂ := 0; set w₁ : ℂ := 1 - s
  have hw01 : w₀ ≠ w₁ := fun h ↦ by
    have hre := congrArg Complex.re h; simp [w₀, w₁, s] at hre; linarith
  have hF_diff : DifferentiableOn ℂ F (Set.univ \ ({w₀, w₁} : Finset ℂ)) := fun w hw ↦ by
    have hne0 : w ≠ 0 := fun h ↦ hw.2 (by simp [w₀, h])
    have hne1 : s + w ≠ 1 := fun h ↦ hw.2 (by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (by dsimp [w₁]; linear_combination h))
    exact ((((differentiableAt_D2 (a : ZMod p) hne1).comp w
      ((differentiableAt_const s).add differentiableAt_id)).mul
      (differentiableAt_id.const_cpow (Or.inl hx0))).div
        differentiableAt_id hne0).differentiableWithinAt
  have hgx_an : AnalyticAt ℂ (fun w : ℂ ↦ D2 p (a : ZMod p) (s + w) * (x : ℂ) ^ w) w₀ :=
    (DifferentiableOn.analyticAt (s := (fun u : ℂ ↦ s + u) ⁻¹' {u : ℂ | u ≠ 1})
      (fun u hu ↦
        ((differentiableAt_D2 (a : ZMod p) hu).comp u
          ((differentiableAt_const s).add differentiableAt_id)).differentiableWithinAt)
      ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
        (show s + w₀ ≠ 1 from fun h ↦ hw01 (by dsimp [w₀, w₁]; linear_combination h)))).mul
      ((differentiable_id.const_cpow (Or.inl hx0)).analyticAt w₀)
  have hF_eq0 : F =ᶠ[𝓝[≠] w₀] fun w ↦ (w - w₀) ^ (-1 : ℤ) •
      (D2 p (a : ZMod p) (s + w) * (x : ℂ) ^ w) := by
    filter_upwards [self_mem_nhdsWithin] with w _
    simp [F, w₀, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hres0 : TauCeti.Contour.residue F w₀ = D2 p (a : ZMod p) s := by
    simpa [w₀] using
      TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hgx_an hF_eq0
  obtain ⟨hm1, hres1_bd⟩ := perron_res_w1_le ha hε hx_lo hx_hi (t := t)
  have hrect_res := integral_rectBoundary_two_poles isOpen_univ hw01
    (by dsimp [σL]; linarith : σL < ε) hT_pos (Set.subset_univ _)
    ⟨by simp [w₀, σL]; linarith, by simp [w₀, hε], by simp [w₀]; linarith, by simp [w₀, hT_pos]⟩
    ⟨by simp [w₁, s, σL]; linarith, by simp [w₁, s]; linarith,
     by simp [w₁, s]; linarith [le_abs_self t], by simp [w₁, s]; linarith [neg_abs_le t]⟩
    hF_diff
    (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv.mul hgx_an.meromorphicAt).congr
      (hF_eq0.symm.mono fun w hw ↦ by simpa [zpow_neg_one, smul_eq_mul] using hw))
    hm1
  rw [hres0] at hrect_res
  have hF_right : (∫ y in (-T)..T, D2 p (a : ZMod p) (s + ((ε : ℂ) + (y : ℂ) * I)) *
      TauCeti.perronIntegrand x ε y) = ∫ y in (-T)..T, F ((ε : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]
  rw [hF_right, contour_rect_rearrange hrect_res]
  have hbot_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ u in σL..ε, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      (2 * Ch / Real.pi) * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
    have h := perron_hor_seg_le hε hε_le hCh hx_lo hx_hi (hhor_bd p a hA_unit) (-1)
      (by norm_num) (t := t)
    simpa only [neg_mul, one_mul] using h
  have htop_bd : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ u in σL..ε, F ((u : ℂ) + (T : ℂ) * I)‖ ≤
      (2 * Ch / Real.pi) * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
    have h := perron_hor_seg_le hε hε_le hCh hx_lo hx_hi (hhor_bd p a hA_unit) 1
      (by norm_num) (t := t)
    simpa only [one_mul] using h
  have hleft_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y in (-T)..T, F ((σL : ℂ) + (y : ℂ) * I)‖ ≤
      C_v * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 :=
    perron_left_vert_le hε hε_le hCl hx_lo (hcrit_bd p a ha) (t := t)
  have hres1_bd' : ‖TauCeti.Contour.residue F w₁‖ ≤
      C_res * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := hres1_bd
  have h1t : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have htr1 := norm_sub_le
    (TauCeti.Contour.residue F w₁ +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T, F ((σL : ℂ) + (y : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in σL..ε, F ((u : ℂ) + (T : ℂ) * I)))
    ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in σL..ε, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)))
  have htr2 := norm_add_le
    (TauCeti.Contour.residue F w₁ +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T, F ((σL : ℂ) + (y : ℂ) * I)))
    ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ u in σL..ε, F ((u : ℂ) + (T : ℂ) * I)))
  have htr3 := norm_add_le (TauCeti.Contour.residue F w₁)
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T, F ((σL : ℂ) + (y : ℂ) * I)))
  have hres_t : C_res * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) ≤
      C_res * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h1t
  have hhor_t : C_hor * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) ≤
      C_hor * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 :=
    le_mul_of_one_le_right (by positivity) h1t
  have hsum_hor :
      ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ u in σL..ε, F ((u : ℂ) + (T : ℂ) * I)‖ +
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∫ u in σL..ε, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      C_hor * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := by
    refine (add_le_add htop_bd hbot_bd).trans_eq ?_
    dsimp [C_hor]; ring
  have hC_eq : C * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 =
      C_res * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 +
      C_hor * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 +
      C_v * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
    dsimp [C]; ring
  rw [hC_eq]; linarith

/-! ## 4. Main Theorems: Sharp Repaired Proposition 1 under `conjectureLHPrime` -/

/-- **Sharp Repaired Proposition 1 (`prop:onLH`, `eq:750h`) on the Lindelöf Hypothesis**:
assuming `conjectureLHPrime`, for every $0 < \varepsilon \le 1/40$ there exists a constant
$C = C(\varepsilon) > 0$ such that for all primes $p$, all $a \in \mathbb{Z}$ with $p \nmid a$,
all $t \in \mathbb{R}$, and all integers $1 \le N_1 < N \le p$, setting $s = 1 + \varepsilon + it$,
$$\left|\sum_{N_1 < n < N} \frac{\tau_2(n)\,S(1, a n; p)}{n^s}\right|
  \le C\,p^{1/2 + \varepsilon}\,N_1^{-1/2}\,(1 + |t|)^2.$$ -/
theorem prop_onLH_repaired (hLH : conjectureLHPrime) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 40) :
    ∃ C > 0, ∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ (p : ℤ) ∣ a →
      ∀ (t : ℝ) (N₁ N : ℕ), 1 ≤ N₁ → N₁ < N → N ≤ p →
        let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        ‖∑ n ∈ Finset.Ioo N₁ N,
          (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s‖ ≤
          C * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
  obtain ⟨Cp, hCp, hperr⟩ := perron_truncation_error_le hε hε_le
  obtain ⟨Cs, hCs, hshift⟩ := perron_rect_shift_le hLH hε hε_le
  refine ⟨2 * (Cp + Cs), by positivity, fun p _ a ha t N₁ N hN1 hlt hNp ↦ ?_⟩
  intro s
  by_cases hgap : N = N₁ + 1
  · subst hgap
    rw [show Finset.Ioo N₁ (N₁ + 1) = ∅ by ext n; simp, Finset.sum_empty, norm_zero]
    positivity
  · have hN1_lt : N₁ < p := lt_of_lt_of_le hlt hNp
    have hNsub_ge : 1 ≤ N - 1 := by omega
    have hNsub_lt : N - 1 < p := by omega
    set f : ℕ → ℂ := fun n ↦
      (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s
    have hsum_diff : ∑ n ∈ Finset.Ioo N₁ N, f n =
        (∑ n ∈ Finset.Ico 1 ((N - 1) + 1), f n) - ∑ n ∈ Finset.Ico 1 (N₁ + 1), f n := by
      have h1 : Finset.Ico 1 ((N - 1) + 1) = Finset.Ico 1 (N₁ + 1) ∪ Finset.Ioo N₁ N := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Ioo]; omega
      have hdisj : Disjoint (Finset.Ico 1 (N₁ + 1)) (Finset.Ioo N₁ N) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp at h1 h2; omega
      rw [h1, Finset.sum_union hdisj]; ring
    set T : ℝ := (p : ℝ) ^ (3 / 2 + 6 * ε) * (2 + |t|) ^ 2
    set P : ℝ → ℂ := fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in (-T)..T, D2 p (a : ZMod p) (s + ((ε : ℂ) + (y : ℂ) * I)) *
        TauCeti.perronIntegrand x ε y
    have hP_bd (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) (hkN1 : N₁ ≤ k) :
        ‖(∑ n ∈ Finset.Ico 1 (k + 1), f n) - D2 p (a : ZMod p) s‖ ≤
          (Cp + Cs) * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
      set x : ℝ := (k : ℝ) + 1 / 2
      have h1 := hperr p a t k hk1 hkp
      have h2 := hshift p a ha t k hk1 hkp
      dsimp only [] at h1 h2
      have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx_ge : (N₁ : ℝ) ≤ x := by
        dsimp [x]; linarith [show (N₁ : ℝ) ≤ (k : ℝ) by exact_mod_cast hkN1]
      have hx_rpow : x ^ (-(1 / 2 : ℝ)) ≤ (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hN1_pos hx_ge (by norm_num)
      have h1t : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
      have hsplit : (∑ n ∈ Finset.Ico 1 (k + 1), f n) - D2 p (a : ZMod p) s =
          (P x - D2 p (a : ZMod p) s) - (P x - ∑ n ∈ Finset.Ico 1 (k + 1), f n) := by ring
      rw [hsplit]
      have htri := norm_sub_le (P x - D2 p (a : ZMod p) s) (P x - ∑ n ∈ Finset.Ico 1 (k + 1), f n)
      have h1' : Cp * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) ≤
          Cp * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
        have hstep : Cp * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) ≤
            Cp * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
        have hnn : 0 ≤ Cp * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        nlinarith
      have h2' : Cs * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 ≤
          Cs * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by gcongr
      change ‖(P x - D2 p (a : ZMod p) s) - (P x - ∑ n ∈ Finset.Ico 1 (k + 1), f n)‖ ≤ _
      have h1_p : ‖P x - ∑ n ∈ Finset.Ico 1 (k + 1), f n‖ ≤
          Cp * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) := h1
      have h2_p : ‖P x - D2 p (a : ZMod p) s‖ ≤
          Cs * (p : ℝ) ^ (1 / 2 + ε) * x ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := h2
      linarith
    have hhi := hP_bd (N - 1) hNsub_ge hNsub_lt (by omega)
    have hlo := hP_bd N₁ hN1 hN1_lt le_rfl
    have hdiff : ∑ n ∈ Finset.Ioo N₁ N, f n =
        ((∑ n ∈ Finset.Ico 1 ((N - 1) + 1), f n) - D2 p (a : ZMod p) s) -
          ((∑ n ∈ Finset.Ico 1 (N₁ + 1), f n) - D2 p (a : ZMod p) s) := by
      rw [hsum_diff]; ring
    rw [show (∑ n ∈ Finset.Ioo N₁ N,
        (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s) =
      ∑ n ∈ Finset.Ioo N₁ N, f n from rfl, hdiff]
    linarith [norm_sub_le ((∑ n ∈ Finset.Ico 1 ((N - 1) + 1), f n) - D2 p (a : ZMod p) s)
      ((∑ n ∈ Finset.Ico 1 (N₁ + 1), f n) - D2 p (a : ZMod p) s)]

/-- Existential small-$\varepsilon$ wrapper for `prop_onLH_repaired`: assuming `conjectureLHPrime`,
for every $\delta > 0$ there exist $0 < \varepsilon < \delta$ and $C > 0$ for which the sharp
repaired Proposition 1 bound holds on $1 \le N_1 < N \le p$. -/
theorem prop_onLH_repaired_exists (hLH : conjectureLHPrime) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < δ ∧ ∃ C > 0, ∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ (p : ℤ) ∣ a →
      ∀ (t : ℝ) (N₁ N : ℕ), 1 ≤ N₁ → N₁ < N → N ≤ p →
        let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
        ‖∑ n ∈ Finset.Ioo N₁ N,
          (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s‖ ≤
          C * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
  set ε : ℝ := min (δ / 2) (1 / 40)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ⟨ε, hε, hε_lt, prop_onLH_repaired hLH hε (min_le_right _ _)⟩

end Papers.arxiv_2303_08093
