module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v2), https://arxiv.org/abs/2310.12680v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.GeneralizationAnalysis
public import Papers.arxiv_2310_12680.TokenizedMixtureNTK
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Good Initialization, General Bounds, and End-to-End DM1 Synthesis

Formalization of the good-initialization-to-realizability transition (`propo:init to real`),
repaired radius/norm constants and truncated realizability on $[\varepsilon_0, \infty)$ with a
counterexample to the unscaled radius, general training and generalization bounds under good
initialization (`cor:general with good`, `cor:general with good appendix`) and their unit-norm
separator refinement, tokenized-mixture margin comparisons, end-to-end DM1 convergence synthesis,
and joint non-vacuity of the main theorems under standard Lean axioms.

## Main declarations

* `propo_init_to_real_witness`, `propo_init_to_real_on_Ici`, `propo_init_to_real_unit_witness`,
  `propo_init_to_real_false`: Realizability from good initialization, truncated monotonicity,
  unit-separator refinement, and counterexample without the $\sqrt{2}$ radius factor.
* `propo_init_to_real_of_cor_head_cond`, `empiricalRisk_le_log_add_exp_of_goodInit`,
  `cor_general_with_good_train`, `cor_general_with_good`, `cor_general_with_good_unit`:
  General optimization and expected generalization gap bounds under `IsGoodInitialization`.
* `ntkMarginGammaStar_eq_linearMarginGamma_add`, `linearMarginGamma_lt_ntkMarginGammaStar`,
  `attnMarginGamma_sub_linearMarginGamma`, `linearMarginGamma_le_attnMarginGamma`,
  `ntkMarginGammaStar_le_attnMarginGamma`: Margin comparisons among $\gamma_{\mathrm{lin}}$,
  $\gamma_\star$, and $\gamma_{\mathrm{attn}}$.
* `tokenized_mixture_end_to_end`, `nonvacuity_good_init_and_dm1`: End-to-end DM1 synthesis and
  concrete non-degenerate joint non-vacuity witness.

## Source correspondence & errata

* `proofs_for_good_init.tex`: Proposition `propo:init to real`
  (`L4–52`) and Corollary `cor:general with good appendix` (`L57–114`).
* `general_train_gen_results.tex`: Corollary
  `cor:general with good` (`L152–178`).
* `specific_results.tex`: Section `5.1–5.3` margin comparisons
  (`L204`, `L293`) and DM1 synthesis.
* Because `def:good init` specifies $\|\widetilde{\boldsymbol{\theta}}_\star\| = \sqrt{2}$, the
  exact step $\widetilde{\boldsymbol{\theta}}^{(\varepsilon)} = \widetilde{\boldsymbol{\theta}}_0 +
  r \widetilde{\boldsymbol{\theta}}_\star$ has distance $\sqrt{2} r$ (`propo_init_to_real_false`
  refutes the unscaled $r$ radius), which still fits inside the Taylor constant $5$ and gives
  constants $5/2$ and $34$ (recovering $5/4$ and $17$ for unit-norm separators).
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

/-! ### 1. From Good Initialization to Realizability (`propo:init to real`) -/

private lemma maxHeadNorm_le_of_forall' {H T d : ℕ} {θ : MultiHeadSpace H T d} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k : Fin H, ‖headSlice θ k‖ ≤ C) : maxHeadNorm θ ≤ C := by
  rw [maxHeadNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun k _ ↦ by exact_mod_cast h k

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)

private lemma init_to_real_witness_core {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    (hH_pos : 0 < H) {R B₂ BΦ γ ε : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ}
    {θ₀ θStar : MultiHeadSpace H T d} (hS : IsBoundedSampleSet R S)
    (hB₂_ge : 1 ≤ B₂) (hP1 : ∀ h : Fin H, ‖headSlice θ₀ h‖ ≤ B₂)
    (hBΦ_ge : 1 ≤ BΦ) (hP2 : ∀ i : Fin n, |multiHeadAttn (S i).1 θ₀| ≤ BΦ)
    (hγ : 0 < γ) (hθStar_le : ‖θStar‖ ≤ Real.sqrt 2)
    (hP3 : ∀ i : Fin n, γ ≤ (S i).2 * ⟪gradient (multiHeadAttn (S i).1) θ₀, θStar⟫_ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hH : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * ((2 * BΦ + Real.log (1 / ε)) / γ) ^ 2 *
        max 1 ((2 * BΦ + Real.log (1 / ε)) / γ) ≤ Real.sqrt H) :
    let r : ℝ := (2 * BΦ + Real.log (1 / ε)) / γ
    ∃ θ : MultiHeadSpace H T d,
      (∀ i : Fin n, sampleLoss (S i).1 (S i).2 θ ≤ ε) ∧
      empiricalRisk S θ ≤ ε ∧ ‖θ - θ₀‖ = r * ‖θStar‖ ∧ maxHeadNorm θ ≤ B₂ + r * ‖θStar‖ := by
  dsimp only
  set r : ℝ := (2 * BΦ + Real.log (1 / ε)) / γ
  have hS' := isBoundedSampleSet_iff.mp hS
  have hR1 : 1 ≤ R := hS'.1
  have hB₂_pos : 0 < B₂ := by linarith
  have hBΦ_pos : 0 < BΦ := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hr_pos : 0 < r := div_pos (by linarith) hγ
  have hr_nn : 0 ≤ r := hr_pos.le
  have hH_sqrt_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hH_pos)
  set θ : MultiHeadSpace H T d := θ₀ + r • θStar
  have hdiff : θ - θ₀ = r • θStar := add_sub_cancel_left θ₀ (r • θStar)
  have hnorm_diff : ‖θ - θ₀‖ = r * ‖θStar‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hr_nn]
  have hhead_θ₀ : maxHeadNorm θ₀ ≤ B₂ := maxHeadNorm_le_of_forall' hB₂_pos.le hP1
  have hhead_θ : maxHeadNorm θ ≤ B₂ + r * ‖θStar‖ := by
    have hm := (maxHeadNorm_le_norm (r • θStar)).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg hr_nn])
    linarith [maxHeadNorm_add_le θ₀ (r • θStar)]
  have hnorm_sq : ‖θ - θ₀‖ ^ 2 ≤ 2 * r ^ 2 := by
    have hsq : ‖θStar‖ ^ 2 ≤ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hθStar_le 2).trans_eq (Real.sq_sqrt zero_le_two)
    rw [hnorm_diff, mul_pow]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg r)).trans_eq (by ring)
  have hhead_le_rt2 : B₂ + r * ‖θStar‖ ≤ B₂ + Real.sqrt 2 * r := by
    linarith [mul_le_mul_of_nonneg_left hθStar_le hr_nn]
  have hM_bound : B₂ + Real.sqrt 2 * r ≤ (1 + Real.sqrt 2) * B₂ * max 1 r := by
    have h1 : B₂ ≤ B₂ * max 1 r := le_mul_of_one_le_right hB₂_pos.le (le_max_left 1 r)
    have h2 : r ≤ B₂ * max 1 r := (le_max_right 1 r).trans
      (le_mul_of_one_le_left (le_trans zero_le_one (le_max_left 1 r)) hB₂_ge)
    nlinarith [Real.sqrt_nonneg 2]
  have hfive_const : 2 * (1 + Real.sqrt 2) ≤ 5 := by linarith [sqrt_two_lt_three_halves]
  have hrem_cap : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
      (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r / Real.sqrt H ≤ BΦ := by
    rw [div_le_iff₀ hH_sqrt_pos]
    have hm := mul_le_mul_of_nonneg_right hH hBΦ_pos.le
    have hid : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r * BΦ =
        5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r := by field_simp [hBΦ_pos.ne']
    linarith
  have hsample : ∀ i : Fin n, sampleLoss (S i).1 (S i).2 θ ≤ ε := by
    intro i
    set X := (S i).1
    set y := (S i).2
    have hXY := hS'.2 i
    have hy_abs : |y| = 1 := by
      rcases (isBoundedTokenPair_iff.mp hXY).1 with hy1 | hy1 <;> simp [y, hy1]
    rcases exists_taylor_segment_eq (contDiff_multiHeadAttn X) θ₀ θ with ⟨α, hα, htaylor⟩
    set θ' : MultiHeadSpace H T d := (1 - α) • θ₀ + α • θ
    have hm_θ' : maxHeadNorm θ' ≤ (1 + Real.sqrt 2) * B₂ * max 1 r :=
      le_trans (maxHeadNorm_convex_combo_le θ₀ θ hα.1.le hα.2.le)
        (max_le (le_trans hhead_θ₀ (by linarith [mul_nonneg (Real.sqrt_nonneg 2) hr_nn]))
          (le_trans hhead_θ hhead_le_rt2) |>.trans hM_bound)
    have hone_le : 1 ≤ (1 + Real.sqrt 2) * B₂ * max 1 r :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg 2]) hB₂_ge)
        (le_max_left 1 r)
    have hlin_b3 : 3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ' + 1 ≤
        (3 * Real.sqrt d * R ^ 2 + 1) * (1 + Real.sqrt 2) * B₂ * max 1 r := by
      have hR0 : 0 ≤ R := by linarith
      have h1 : 3 * Real.sqrt d * R ^ 2 * maxHeadNorm θ' ≤
          3 * Real.sqrt d * R ^ 2 * ((1 + Real.sqrt 2) * B₂ * max 1 r) := by gcongr
      linarith
    have hb3_bound : beta3 R θ' ≤ 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        ((3 * Real.sqrt d * R ^ 2 + 1) * (1 + Real.sqrt 2) * B₂ * max 1 r) := by
      have hR0 : 0 ≤ R := by linarith
      rw [beta3_def]; gcongr
    have hhess_norm : ‖TauCeti.hessianOperator (multiHeadAttn X) θ'‖ ≤ (Real.sqrt H)⁻¹ *
        (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
          ((3 * Real.sqrt d * R ^ 2 + 1) * (1 + Real.sqrt 2) * B₂ * max 1 r)) :=
      (norm_hessianOperator_multiHeadAttn_le_beta3 hXY θ').trans
        (mul_le_mul_of_nonneg_left hb3_bound (by positivity))
    have hquad_abs : |(1 / 2 : ℝ) * y *
        ⟪TauCeti.hessianOperator (multiHeadAttn X) θ' (θ - θ₀), θ - θ₀⟫_ℝ| ≤ BΦ := by
      have hinner_le : |⟪TauCeti.hessianOperator (multiHeadAttn X) θ' (θ - θ₀), θ - θ₀⟫_ℝ| ≤
          ‖TauCeti.hessianOperator (multiHeadAttn X) θ'‖ * ‖θ - θ₀‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hop := (TauCeti.hessianOperator (multiHeadAttn X) θ').le_opNorm (θ - θ₀)
        exact (mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (by ring)
      have hR0 : 0 ≤ R := by linarith
      have hprod_le : (1 / 2 : ℝ) * (‖TauCeti.hessianOperator (multiHeadAttn X) θ'‖ *
          ‖θ - θ₀‖ ^ 2) ≤ (1 / 2 : ℝ) * (((Real.sqrt H)⁻¹ *
          (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
            ((3 * Real.sqrt d * R ^ 2 + 1) * (1 + Real.sqrt 2) * B₂ * max 1 r))) *
          (2 * r ^ 2)) := by gcongr
      have hsimp : (1 / 2 : ℝ) * (((Real.sqrt H)⁻¹ *
          (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
            ((3 * Real.sqrt d * R ^ 2 + 1) * (1 + Real.sqrt 2) * B₂ * max 1 r))) *
          (2 * r ^ 2)) = (2 * (1 + Real.sqrt 2)) * ((d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) *
          R ^ 3 * B₂ * (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r / Real.sqrt H) := by ring
      have hnn : 0 ≤ (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r / Real.sqrt H := by positivity
      have hfive_le := (mul_le_mul_of_nonneg_right hfive_const hnn).trans_eq (show
        5 * ((d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r / Real.sqrt H) =
        5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r / Real.sqrt H by ring)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hy_abs, mul_one]
      exact (mul_le_mul_of_nonneg_left hinner_le (by norm_num)).trans
        (hprod_le.trans (hsimp ▸ hfive_le.trans hrem_cap))
    have hy_init : -BΦ ≤ y * multiHeadAttn X θ₀ :=
      (abs_le.mp (by rw [abs_mul, hy_abs, one_mul]; exact hP2 i)).1
    have hy_grad : 2 * BΦ + Real.log (1 / ε) ≤ y * ⟪gradient (multiHeadAttn X) θ₀, θ - θ₀⟫_ℝ := by
      rw [hdiff, inner_smul_right, show y * (r * ⟪gradient (multiHeadAttn X) θ₀, θStar⟫_ℝ) =
          r * (y * ⟪gradient (multiHeadAttn X) θ₀, θStar⟫_ℝ) by ring]
      have h1 := mul_le_mul_of_nonneg_left (hP3 i) hr_nn
      rwa [show r * γ = 2 * BΦ + Real.log (1 / ε) by dsimp only [r]; field_simp [hγ.ne']] at h1
    have hy_rem := (abs_le.mp hquad_abs).1
    have hy_eq : y * multiHeadAttn X θ = y * multiHeadAttn X θ₀ +
        y * ⟪gradient (multiHeadAttn X) θ₀, θ - θ₀⟫_ℝ + (1 / 2 : ℝ) * y *
        ⟪TauCeti.hessianOperator (multiHeadAttn X) θ' (θ - θ₀), θ - θ₀⟫_ℝ := by rw [htaylor]; ring
    have hmargin : Real.log (1 / ε) ≤ y * multiHeadAttn X θ := by linarith
    rw [sampleLoss_def]
    refine (logisticLoss_le_exp _).trans ?_
    calc Real.exp (-(y * multiHeadAttn X θ))
        ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε0), one_div, inv_inv]
  have hemp : empiricalRisk S θ ≤ ε := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [empiricalRisk_def]
    have hsum : ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ ≤ (n : ℝ) * ε :=
      (Finset.sum_le_sum fun i _ ↦ hsample i).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ε) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε := by field_simp [hn_pos.ne']
  exact ⟨θ, hsample, hemp, hnorm_diff, hhead_θ⟩

/-- Proposition `propo:init to real` (`proofs_for_good_init.tex:4-52`), with the corrected
distance factor $\sqrt{2}$ from $\|\widetilde{\boldsymbol{\theta}}_\star\| = \sqrt{2}$ in
`def:good init`: for any fixed $\varepsilon \in (0, 1]$ satisfying the head-count condition
`eq: realizability of NTK-separable head`, there exists a parameter witness $\theta$ achieving
sample-wise loss $\le \varepsilon$ and empirical risk $\le \varepsilon$ at distance
$g_0(\varepsilon) = \sqrt{2} (2 B_\Phi + \log(1/\varepsilon)) / \gamma$ and headwise norm
$\le B_2 + g_0(\varepsilon)$. -/
theorem propo_init_to_real_witness {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    (hH_pos : 0 < H) {R B₂ BΦ γ ε : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ}
    {θ₀ : MultiHeadSpace H T d} (hS : IsBoundedSampleSet R S)
    (hInit : IsGoodInitialization S θ₀ B₂ BΦ γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hH : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * ((2 * BΦ + Real.log (1 / ε)) / γ) ^ 2 *
        max 1 ((2 * BΦ + Real.log (1 / ε)) / γ) ≤ Real.sqrt H) :
    let r : ℝ := (2 * BΦ + Real.log (1 / ε)) / γ
    let g₀ε : ℝ := Real.sqrt 2 * r
    let gε : ℝ := B₂ + g₀ε
    ∃ θ : MultiHeadSpace H T d,
      (∀ i : Fin n, sampleLoss (S i).1 (S i).2 θ ≤ ε) ∧
      empiricalRisk S θ ≤ ε ∧ ‖θ - θ₀‖ = g₀ε ∧ maxHeadNorm θ ≤ gε := by
  dsimp only
  rcases isGoodInitialization_iff.mp hInit with
    ⟨⟨hB₂_ge, hP1⟩, ⟨hBΦ_ge, hP2⟩, ⟨hγ, θStar, hθStar, hP3⟩⟩
  obtain ⟨θ, hsamp, hemp, hdist, hhead⟩ :=
    init_to_real_witness_core hn hT hd hH_pos hS hB₂_ge hP1 hBΦ_ge hP2 hγ hθStar.le hP3
      hε0 hε1 hH
  rw [hθStar, mul_comm _ (Real.sqrt 2)] at hdist hhead
  exact ⟨θ, hsamp, hemp, hdist, hhead⟩

/-- Truncated realizability on $[\varepsilon_0, \infty)$ under `IsGoodInitialization`: for a
fixed threshold $\varepsilon_0 \in (0, 1]$ satisfying the head-count condition at $\varepsilon_0$,
the antitone envelopes $g_0(\varepsilon) = \sqrt{2}(2 B_\Phi + \log(1 / \min(1, \varepsilon))) /
\gamma$ and $g(\varepsilon) = B_2 + g_0(\varepsilon)$ witness realizability simultaneously for all
$\varepsilon \ge \varepsilon_0$. -/
theorem propo_init_to_real_on_Ici {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    (hH_pos : 0 < H) {R B₂ BΦ γ ε₀ : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ}
    {θ₀ : MultiHeadSpace H T d} (hS : IsBoundedSampleSet R S)
    (hInit : IsGoodInitialization S θ₀ B₂ BΦ γ) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hH : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * ((2 * BΦ + Real.log (1 / ε₀)) / γ) ^ 2 *
        max 1 ((2 * BΦ + Real.log (1 / ε₀)) / γ) ≤ Real.sqrt H) :
    let g₀ : ℝ → ℝ := fun ε ↦ Real.sqrt 2 * (2 * BΦ + Real.log (1 / min 1 ε)) / γ
    let g : ℝ → ℝ := fun ε ↦ B₂ + g₀ ε
    AntitoneOn g₀ (Set.Ici ε₀) ∧ AntitoneOn g (Set.Ici ε₀) ∧
      (∀ ε ∈ Set.Ici ε₀, 0 ≤ g₀ ε ∧ 0 ≤ g ε) ∧
      ∀ ε ∈ Set.Ici ε₀, ∃ θ : MultiHeadSpace H T d,
        empiricalRisk S θ ≤ ε ∧ ‖θ - θ₀‖ ≤ g₀ ε ∧ maxHeadNorm θ ≤ g ε := by
  dsimp only
  rcases isGoodInitialization_iff.mp hInit with ⟨⟨hB₂_ge, _⟩, ⟨hBΦ_ge, _⟩, ⟨hγ, _⟩⟩
  have hR0 : 0 ≤ R := by linarith [(isBoundedSampleSet_iff.mp hS).1]
  let g₀ : ℝ → ℝ := fun ε ↦ Real.sqrt 2 * (2 * BΦ + Real.log (1 / min 1 ε)) / γ
  let g : ℝ → ℝ := fun ε ↦ B₂ + g₀ ε
  have hg₀_anti : AntitoneOn g₀ (Set.Ioi 0) := fun ε₁ hε₁ ε₂ hε₂ hle ↦ by
    have hm_pos : 0 < min 1 ε₁ := lt_min zero_lt_one hε₁
    have hm_le : min 1 ε₁ ≤ min 1 ε₂ := min_le_min le_rfl hle
    have hlog_le := Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hm_pos hm_le))
      (one_div_le_one_div_of_le hm_pos hm_le)
    dsimp only [g₀]; gcongr
  have hIci_sub : Set.Ici ε₀ ⊆ Set.Ioi (0 : ℝ) := fun ε hε ↦ lt_of_lt_of_le hε₀0 hε
  refine ⟨hg₀_anti.mono hIci_sub, fun ε₁ hε₁ ε₂ hε₂ hle ↦ by
      dsimp only [g]; linarith [hg₀_anti (hIci_sub hε₁) (hIci_sub hε₂) hle], fun ε hε ↦ ?_, ?_⟩
  · have hm_pos : 0 < min 1 ε := lt_min zero_lt_one (hIci_sub hε)
    have hlog_nn := Real.log_nonneg ((one_le_div hm_pos).mpr (min_le_left 1 ε))
    have hg0_nn : 0 ≤ g₀ ε := by dsimp only [g₀]; positivity
    exact ⟨hg0_nn, add_nonneg (by linarith) hg0_nn⟩
  · intro ε hε
    set ε' : ℝ := min 1 ε
    have hε'_ge : ε₀ ≤ ε' := le_min hε₀1 hε
    have hε'_pos : 0 < ε' := lt_of_lt_of_le hε₀0 hε'_ge
    have hε'_le1 : ε' ≤ 1 := min_le_left 1 ε
    have hlog := Real.log_le_log (one_div_pos.mpr hε'_pos) (one_div_le_one_div_of_le hε₀0 hε'_ge)
    have hr_le : (2 * BΦ + Real.log (1 / ε')) / γ ≤ (2 * BΦ + Real.log (1 / ε₀)) / γ := by gcongr
    have hr_nn : 0 ≤ (2 * BΦ + Real.log (1 / ε')) / γ := by
      have := Real.log_nonneg ((one_le_div hε'_pos).mpr hε'_le1); positivity
    have hH' : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * ((2 * BΦ + Real.log (1 / ε')) / γ) ^ 2 *
        max 1 ((2 * BΦ + Real.log (1 / ε')) / γ) ≤ Real.sqrt H := by
      refine le_trans ?_ hH
      have hsq := pow_le_pow_left₀ hr_nn hr_le 2
      have hmax := max_le_max (le_refl (1 : ℝ)) hr_le
      have hpref : 0 ≤ 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
          (3 * Real.sqrt d * R ^ 2 + 1) := by positivity
      gcongr
    obtain ⟨θ, _, hemp, hdist, hhead⟩ :=
      propo_init_to_real_witness hn hT hd hH_pos hS hInit hε'_pos hε'_le1 hH'
    exact ⟨θ, hemp.trans (min_le_right 1 ε), by simpa [g₀, ε', mul_div_assoc] using hdist.le,
      by simpa [g, g₀, ε', mul_div_assoc] using hhead⟩

/-- Unit-norm separator refinement of `propo:init to real`: when
$\|\widetilde{\boldsymbol{\theta}}_\star\| = 1$, the exact radius
$g_0(\varepsilon) = (2 B_\Phi + \log(1/\varepsilon)) / \gamma$ holds without $\sqrt{2}$. -/
theorem propo_init_to_real_unit_witness {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    (hH_pos : 0 < H) {R B₂ BΦ γ ε : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ}
    {θ₀ θStar : MultiHeadSpace H T d} (hS : IsBoundedSampleSet R S)
    (hB₂_ge : 1 ≤ B₂) (hP1 : ∀ h : Fin H, ‖headSlice θ₀ h‖ ≤ B₂)
    (hBΦ_ge : 1 ≤ BΦ) (hP2 : ∀ i : Fin n, |multiHeadAttn (S i).1 θ₀| ≤ BΦ)
    (hγ : 0 < γ) (hθStar : ‖θStar‖ = 1)
    (hP3 : ∀ i : Fin n, γ ≤ (S i).2 * ⟪gradient (multiHeadAttn (S i).1) θ₀, θStar⟫_ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hH : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * ((2 * BΦ + Real.log (1 / ε)) / γ) ^ 2 *
        max 1 ((2 * BΦ + Real.log (1 / ε)) / γ) ≤ Real.sqrt H) :
    let g₀ε : ℝ := (2 * BΦ + Real.log (1 / ε)) / γ
    let gε : ℝ := B₂ + g₀ε
    ∃ θ : MultiHeadSpace H T d,
      (∀ i : Fin n, sampleLoss (S i).1 (S i).2 θ ≤ ε) ∧
      empiricalRisk S θ ≤ ε ∧ ‖θ - θ₀‖ = g₀ε ∧ maxHeadNorm θ ≤ gε := by
  dsimp only
  have hle : ‖θStar‖ ≤ Real.sqrt 2 := by rw [hθStar]; exact Real.one_le_sqrt.mpr (by norm_num)
  obtain ⟨θ, hsamp, hemp, hdist, hhead⟩ :=
    init_to_real_witness_core hn hT hd hH_pos hS hB₂_ge hP1 hBΦ_ge hP2 hγ hle hP3 hε0 hε1 hH
  rw [hθStar, mul_one] at hdist hhead
  exact ⟨θ, hsamp, hemp, hdist, hhead⟩

/-- Genuine counterexample showing the literal statement of `propo:init to real`
(`proofs_for_good_init.tex:12`) with $\|\widetilde{\boldsymbol{\theta}}_\star\| = \sqrt{2}$ and
$g_0(\varepsilon) = (2 B_\Phi + \log(1/\varepsilon)) / \gamma$ fails even at a single
$\varepsilon = e^{-10}$ ($T = d = n = R = B_2 = B_\Phi = 1$, $\gamma = \sqrt{2}$, $H = 1.5 \times
10^8$). -/
theorem propo_init_to_real_false :
    ∃ (H : ℕ) (S : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ × ℝ) (θ₀ : MultiHeadSpace H 1 1)
      (B₂ BΦ γ R ε : ℝ),
      0 < H ∧ IsBoundedSampleSet R S ∧ IsGoodInitialization S θ₀ B₂ BΦ γ ∧
      0 < ε ∧ ε ≤ 1 ∧
      5 * (1 : ℝ) * Real.sqrt ((1 : ℝ) * (1 : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt 1 * R ^ 2 + 1) * ((2 * BΦ + Real.log (1 / ε)) / γ) ^ 2 *
        max 1 ((2 * BΦ + Real.log (1 / ε)) / γ) ≤ Real.sqrt H ∧
      ¬ ∃ θ : MultiHeadSpace H 1 1,
        empiricalRisk S θ ≤ ε ∧ ‖θ - θ₀‖ ≤ (2 * BΦ + Real.log (1 / ε)) / γ := by
  let H : ℕ := 150000000
  have hH_pos : 0 < H := by norm_num [H]
  have hH_real : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let S : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ × ℝ := fun _ ↦ (X, 1)
  let g : MultiHeadSpace H 1 1 := WithLp.toLp 2 fun idx ↦ match idx.2 with
    | Sum.inl _ => (Real.sqrt H)⁻¹
    | Sum.inr _ => 0
  let θ₀ : MultiHeadSpace H 1 1 := -g
  let θStar : MultiHeadSpace H 1 1 := Real.sqrt 2 • g
  let ε : ℝ := Real.exp (-10)
  have hS : IsBoundedSampleSet 1 S := by
    refine isBoundedSampleSet_iff.mpr ⟨le_rfl, fun i ↦ isBoundedTokenPair_iff.mpr
      ⟨Or.inl rfl, le_rfl, fun t ↦ ?_⟩⟩
    fin_cases t
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, tokenRow_apply, Matrix.of_apply, S, X]
    norm_num
  have hslice_g_sq : ∀ h : Fin H, ‖headSlice g h‖ ^ 2 = (H : ℝ)⁻¹ := fun h ↦ by
    rw [← mkHeadParam_projU_projW (headSlice g h), norm_sq_mkHeadParam, matFrobNorm_sq,
      matFrobNorm_sq]
    simp [g, projU_apply, projW_apply, inv_pow, Real.sq_sqrt hH_real.le]
  have hg_norm_sq : ‖g‖ ^ 2 = 1 := by
    rw [norm_sq_multiHead_eq_sum]
    simp_rw [hslice_g_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hH_real.ne'
  have hg_norm : ‖g‖ = 1 := by nlinarith [norm_nonneg g]
  have hAttn_eq : ∀ θ : MultiHeadSpace H 1 1, multiHeadAttn X θ = ⟪g, θ⟫_ℝ := fun θ ↦ by
    rw [multiHeadAttn_def, inner_multiHead_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hsm1 : ∀ v : Fin 1 → ℝ, softmaxVec v 0 = 1 := fun v ↦ by
      rw [softmaxVec_apply, Fin.sum_univ_one, div_self (Real.exp_pos _).ne']
    have hsingle : singleHeadAttn X (headSlice θ h) = θ.ofLp (h, Sum.inl (0, 0)) := by
      rw [singleHeadAttn_def, matFrobInner_def, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [projU_apply, headSlice_apply, Matrix.mul_apply, Fin.sum_univ_one,
        rowSoftmax_apply, hsm1, X, Matrix.of_apply, mul_one]
    have hinner_h : ⟪headSlice g h, headSlice θ h⟫_ℝ =
        (Real.sqrt H)⁻¹ * θ.ofLp (h, Sum.inl (0, 0)) := by
      nth_rw 1 [← mkHeadParam_projU_projW (headSlice g h)]
      nth_rw 1 [← mkHeadParam_projU_projW (headSlice θ h)]
      rw [inner_mkHeadParam, matFrobInner_def, matFrobInner_def]
      simp [g, projU_apply, projW_apply]
    rw [hsingle, hinner_h]
  have hgrad_eq : gradient (multiHeadAttn X) θ₀ = g := by
    have hinner_fn : multiHeadAttn X =
        ⇑(InnerProductSpace.toDual ℝ (MultiHeadSpace H 1 1) g) := by
      ext θ; rw [hAttn_eq θ, InnerProductSpace.toDual_apply_apply]
    exact ((hasGradientAt_iff_hasFDerivAt.mpr (by rw [hinner_fn]; exact
      (InnerProductSpace.toDual ℝ (MultiHeadSpace H 1 1) g).hasFDerivAt))).gradient
  have hInit : IsGoodInitialization S θ₀ 1 1 (Real.sqrt 2) := by
    rw [isGoodInitialization_iff]
    refine ⟨⟨le_rfl, fun h ↦ ?_⟩, ⟨le_rfl, fun i ↦ ?_⟩,
      ⟨Real.sqrt_pos.mpr zero_lt_two, θStar, ?_, fun i ↦ ?_⟩⟩
    · have hs_neg : headSlice θ₀ h = -headSlice g h := by ext idx; simp [θ₀, headSlice_apply]
      have hsq : ‖headSlice θ₀ h‖ ^ 2 ≤ 1 := by
        rw [hs_neg, norm_neg, hslice_g_sq]; exact inv_le_one_of_one_le₀ (by norm_num [H])
      nlinarith [norm_nonneg (headSlice θ₀ h)]
    · fin_cases i
      change |multiHeadAttn X θ₀| ≤ 1
      rw [hAttn_eq θ₀, show θ₀ = -g from rfl, inner_neg_right, real_inner_self_eq_norm_sq,
        hg_norm_sq, abs_neg, abs_one]
    · dsimp only [θStar]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hg_norm, mul_one]
    · fin_cases i
      change Real.sqrt 2 ≤ (1 : ℝ) * ⟪gradient (multiHeadAttn X) θ₀, θStar⟫_ℝ
      rw [one_mul, hgrad_eq]; dsimp only [θStar]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hg_norm_sq, mul_one]
  have hε_pos : 0 < ε := Real.exp_pos (-10)
  have hε_le1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hr_val : (2 * (1 : ℝ) + Real.log (1 / ε)) / Real.sqrt 2 = 12 / Real.sqrt 2 := by
    dsimp only [ε]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]; norm_num
  have hH_cond :
      5 * (1 : ℝ) * Real.sqrt ((1 : ℝ) * (1 : ℝ)) * (1 : ℝ) ^ 3 * (1 : ℝ) / (1 : ℝ) *
          (3 * Real.sqrt 1 * (1 : ℝ) ^ 2 + 1) *
          ((2 * (1 : ℝ) + Real.log (1 / ε)) / Real.sqrt 2) ^ 2 *
          max 1 ((2 * (1 : ℝ) + Real.log (1 / ε)) / Real.sqrt 2) ≤ Real.sqrt H := by
    rw [hr_val]
    have h12_ge1 : 1 ≤ 12 / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), one_mul]
      linarith [sqrt_two_lt_three_halves]
    rw [max_eq_right h12_ge1]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [mul_one, one_pow, div_one, Real.sqrt_one]
    rw [show (5 * (3 + 1) * (12 / Real.sqrt 2) ^ 2 * (12 / Real.sqrt 2)) ^ 2 =
        20 ^ 2 * 12 ^ 6 / ((Real.sqrt 2) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [H]
  refine ⟨H, S, θ₀, 1, 1, Real.sqrt 2, 1, ε, hH_pos, hS, hInit, hε_pos, hε_le1, hH_cond, ?_⟩
  rintro ⟨θ, hemp, hdist⟩
  rw [hr_val] at hdist
  have h12_lt9 : 12 / Real.sqrt 2 < 9 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have hsq : (12 : ℝ) ^ 2 < (9 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hattn_lt8 : multiHeadAttn X θ < 8 := by
    have hdecomp : θ = -g + (θ - θ₀) := by dsimp only [θ₀]; abel
    have hdiff_eq : multiHeadAttn X θ = -1 + ⟪g, θ - θ₀⟫_ℝ := by
      conv_lhs => rw [hAttn_eq θ, hdecomp, inner_add_right, inner_neg_right,
        real_inner_self_eq_norm_sq, hg_norm_sq]
    have hcs : ⟪g, θ - θ₀⟫_ℝ ≤ 12 / Real.sqrt 2 := calc
      ⟪g, θ - θ₀⟫_ℝ ≤ ‖g‖ * ‖θ - θ₀‖ := real_inner_le_norm g (θ - θ₀)
      _ = ‖θ - θ₀‖ := by rw [hg_norm, one_mul]
      _ ≤ 12 / Real.sqrt 2 := hdist
    linarith
  have hloss_gt : ε < Real.log (1 + Real.exp (-8)) := by
    have h1x_pos : 0 < 1 - ε := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hexp_le : Real.exp ε ≤ (1 - ε)⁻¹ := by
      rw [← inv_inv (Real.exp ε)]
      exact inv_anti₀ h1x_pos (by
        rw [← Real.exp_neg]; exact Real.add_one_le_exp (-ε) |>.trans_eq' (by ring))
    have h2_lt_exp2 : 2 < Real.exp 2 := calc
      (2 : ℝ) < 2 ^ 2 := by norm_num
      _ < Real.exp 1 ^ 2 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h2x_lt : 2 * ε < Real.exp (-8) := calc
      2 * ε < Real.exp 2 * Real.exp (-10) := mul_lt_mul_of_pos_right h2_lt_exp2 hε_pos
      _ = Real.exp (-8) := by rw [← Real.exp_add]; norm_num
    have hexp8_lt1 : Real.exp (-8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hprod_gt : 1 < (1 + Real.exp (-8)) * (1 - ε) := by
      have : ε * (1 + Real.exp (-8)) < 2 * ε := by nlinarith
      nlinarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos ε)
      (lt_of_le_of_lt hexp_le ((inv_lt_iff_one_lt_mul₀ h1x_pos).mpr hprod_gt))
  have hemp_eq : empiricalRisk S θ = Real.log (1 + Real.exp (-multiHeadAttn X θ)) := by
    simp [empiricalRisk_def, sampleLoss_def, logisticLoss_def, S]
  have hlog_gt : Real.log (1 + Real.exp (-8)) < Real.log (1 + Real.exp (-multiHeadAttn X θ)) :=
    Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr (by linarith :
      (-8 : ℝ) < -multiHeadAttn X θ)])
  linarith

/-! ### 2. General Bounds under Good Initialization (`cor:general with good`) -/

private lemma head_conds_of_cor_head_cond {H T d : ℕ} (hd : 0 < d) {R B₂ BΦ r g₀K : ℝ}
    (hR : 1 ≤ R) (hB₂ : 1 ≤ B₂) (hBΦ : 1 ≤ BΦ) (hr_nn : 0 ≤ r) (hg₀_nn : 0 ≤ g₀K)
    (hr_le : r ≤ g₀K)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 ≤ Real.sqrt H) :
    (5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r ≤ Real.sqrt H) ∧
      (256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (3 * g₀K + (B₂ + g₀K)) + 1) * g₀K ^ 2 ≤ Real.sqrt H) ∧
      (36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (3 * g₀K + (B₂ + g₀K)) + 1) * g₀K ^ 2 ≤ Real.sqrt H) := by
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hR0 : 0 ≤ R := by linarith
  have hr2_le : r ^ 2 ≤ g₀K ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
  have h256_body_nn : 0 ≤ (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 := by positivity
  have h256_cond : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * g₀K + (B₂ + g₀K)) + 1) * g₀K ^ 2 ≤ Real.sqrt H := by
    rw [show 3 * g₀K + (B₂ + g₀K) = 4 * g₀K + B₂ by ring]
    exact (by have := le_mul_of_one_le_left h256_body_nn hB₂; nlinarith :
      256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 ≤
      256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2).trans hH
  have h36_cond : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * g₀K + (B₂ + g₀K)) + 1) * g₀K ^ 2 ≤ Real.sqrt H := by
    rw [show 3 * g₀K + (B₂ + g₀K) = 4 * g₀K + B₂ by ring]; linarith [h256_cond]
  refine ⟨?_, h256_cond, h36_cond⟩
  have hdiv_BΦ : 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r ≤
      5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r := by
    have hnn : 0 ≤ 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r := by positivity
    rw [show 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r =
        (5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r) / BΦ by ring]
    exact div_le_self hnn hBΦ
  refine hdiv_BΦ.trans (le_trans ?_ hH)
  have hpref : 0 ≤ (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ := by positivity
  rcases le_total r 1 with hr1 | hr1
  · rw [max_eq_left hr1, mul_one]
    have hfac1 : 3 * Real.sqrt d * R ^ 2 + 1 ≤ 3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1 := by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ 3 * Real.sqrt d * R ^ 2)
        (by linarith : 1 ≤ 4 * g₀K + B₂)
      linarith
    have hfac2 : 5 * r ^ 2 ≤ 256 * g₀K ^ 2 := by nlinarith
    calc 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2
        = ((d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂) *
            ((3 * Real.sqrt d * R ^ 2 + 1) * (5 * r ^ 2)) := by ring
      _ ≤ ((d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂) *
            ((3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * (256 * g₀K ^ 2)) := by gcongr
      _ = _ := by ring
  · rw [max_eq_right hr1]
    have h1_le_dR : 1 ≤ Real.sqrt d * R ^ 2 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hd_ge1) (one_le_pow₀ hR)
    have hr3_le : r ^ 3 ≤ g₀K ^ 3 := pow_le_pow_left₀ hr_nn hr_le 3
    have hcore : 5 * (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * r ≤
        256 * (3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 := by
      have h1 : 5 * (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * r ≤
          20 * Real.sqrt d * R ^ 2 * r ^ 3 := by
        have := mul_le_mul_of_nonneg_right (by linarith : 3 * Real.sqrt d * R ^ 2 + 1 ≤
          4 * Real.sqrt d * R ^ 2) (by positivity : 0 ≤ 5 * r ^ 2 * r)
        linarith [show r ^ 2 * r = r ^ 3 by ring]
      have h2 : 256 * (12 * Real.sqrt d * R ^ 2 * g₀K) * g₀K ^ 2 ≤
          256 * (3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 := by
        have : 12 * Real.sqrt d * R ^ 2 * g₀K ≤ 3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1 := by
          linarith [show 0 ≤ 3 * Real.sqrt d * R ^ 2 * B₂ by positivity]
        gcongr
      have h3 : 20 * Real.sqrt d * R ^ 2 * r ^ 3 ≤
          256 * (12 * Real.sqrt d * R ^ 2 * g₀K) * g₀K ^ 2 := by
        have h4 : 20 * Real.sqrt d * R ^ 2 * r ^ 3 ≤ 20 * Real.sqrt d * R ^ 2 * g₀K ^ 3 := by
          gcongr
        have hnn : 0 ≤ Real.sqrt d * R ^ 2 * g₀K ^ 3 := by positivity
        linarith [show 256 * (12 * Real.sqrt d * R ^ 2 * g₀K) * g₀K ^ 2 =
            3072 * (Real.sqrt d * R ^ 2 * g₀K ^ 3) by ring]
      exact h1.trans (h3.trans h2)
    calc 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
          (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * r
        = ((d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂) *
            (5 * (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * r) := by ring
      _ ≤ ((d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂) *
            (256 * (3 * Real.sqrt d * R ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2) :=
          mul_le_mul_of_nonneg_left hcore hpref
      _ = _ := by ring

/-- Head-count verification (`proofs_for_good_init.tex:93-108`): the corollary head condition
with $g_0(1/K) = \sqrt{2}(2 B_\Phi + \log K)/\gamma$ simultaneously implies the realizability
condition of `propo_init_to_real_witness` at $\varepsilon = 1/K$ and the $256$ / $36$ conditions
of `lem_gen_stab_of_bound` and `thm_train_of_bound`. -/
theorem propo_init_to_real_of_cor_head_cond {H T d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {R B₂ BΦ γ : ℝ} (hR : 1 ≤ R) (hB₂ : 1 ≤ B₂) (hBΦ : 1 ≤ BΦ) (hγ : 0 < γ)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 *
          (4 * (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) + B₂) + 1) *
        (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) ^ 2 ≤ Real.sqrt H) :
    let r : ℝ := (2 * BΦ + Real.log (1 / (1 / (K : ℝ)))) / γ
    let g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ
    (5 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ / BΦ *
        (3 * Real.sqrt d * R ^ 2 + 1) * r ^ 2 * max 1 r ≤ Real.sqrt H) ∧
      (256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (3 * g₀K + (B₂ + g₀K)) + 1) * g₀K ^ 2 ≤ Real.sqrt H) ∧
      (36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (3 * g₀K + (B₂ + g₀K)) + 1) * g₀K ^ 2 ≤ Real.sqrt H) := by
  dsimp only
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hK)
  let r : ℝ := (2 * BΦ + Real.log (K : ℝ)) / γ
  let g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ g₀K := by
    dsimp only [r, g₀K]; rw [mul_div_assoc]
    exact le_mul_of_one_le_left hr_nn (Real.one_le_sqrt.mpr (by norm_num))
  simpa only [one_div_one_div] using
    head_conds_of_cor_head_cond hd hR hB₂ hBΦ hr_nn (by positivity) hr_le hH

private lemma empiricalRisk_le_log_add_exp_of_bound {n H T d : ℕ} (hn : 0 < n) {R BΦ : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} {θ₀ : MultiHeadSpace H T d}
    (hS : IsBoundedSampleSet R S) (hP2 : ∀ i : Fin n, |multiHeadAttn (S i).1 θ₀| ≤ BΦ) :
    empiricalRisk S θ₀ ≤ Real.log (1 + Real.exp BΦ) := by
  have hS' := isBoundedSampleSet_iff.mp hS
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empiricalRisk_def]
  have hsum : ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ₀ ≤
      ∑ _i : Fin n, Real.log (1 + Real.exp BΦ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sampleLoss_def]
    refine (logisticLoss_le_log_add_exp_abs _).trans ?_
    have hy : |(S i).2| = 1 := by
      rcases (isBoundedTokenPair_iff.mp (hS'.2 i)).1 with hy1 | hy1 <;> simp [hy1]
    have harg : |(S i).2 * multiHeadAttn (S i).1 θ₀| ≤ BΦ := by
      rw [abs_mul, hy, one_mul]; exact hP2 i
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr harg])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 θ₀
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * Real.log (1 + Real.exp BΦ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.log (1 + Real.exp BΦ) := by field_simp [hn_pos.ne']

/-- Under `IsGoodInitialization`, the initial empirical risk satisfies
$\widehat{L}(\widetilde{\boldsymbol{\theta}}_0) \le \log(1 + e^{B_\Phi})$
(`proofs_for_good_init.tex:111`). -/
theorem empiricalRisk_le_log_add_exp_of_goodInit {n H T d : ℕ} (hn : 0 < n) {R B₂ BΦ γ : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} {θ₀ : MultiHeadSpace H T d}
    (hS : IsBoundedSampleSet R S) (hInit : IsGoodInitialization S θ₀ B₂ BΦ γ) :
    empiricalRisk S θ₀ ≤ Real.log (1 + Real.exp BΦ) :=
  empiricalRisk_le_log_add_exp_of_bound hn hS (isGoodInitialization_iff.mp hInit).2.1.2

private lemma step_size_bounds_of_goodInit {H T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {R B₂ BΦ γ η B : ℝ} (hR : 1 ≤ R) (hB₂ : 1 ≤ B₂) (hBΦ : 1 ≤ BΦ) (hγ : 0 < γ)
    (hB_ge : (2 * BΦ / γ) ^ 2 ≤ B ^ 2) (hB_nn : 0 ≤ B) (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R (4 * B + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ))))) :
    η ≤ 1 ∧ η * rhoFactor H T d R (3 * B + (B₂ + B)) ≤ 1 ∧
      η ≤ B ^ 2 ∧ η * Real.log (1 + Real.exp BΦ) ≤ B ^ 2 := by
  have hM0 : 0 ≤ 4 * B + B₂ := by positivity
  have hrho_pos : 0 < rhoFactor H T d R (4 * B + B₂) := rhoFactor_pos H hT hd hR hM0
  have hη1 : η ≤ 1 := le_trans hη (min_le_left _ _)
  have hη_rest := le_trans hη (min_le_right _ _)
  have hη_rho : η * rhoFactor H T d R (3 * B + (B₂ + B)) ≤ 1 := by
    rw [show 3 * B + (B₂ + B) = 4 * B + B₂ by ring]
    exact (le_div_iff₀ hrho_pos).mp (by rw [one_div]; exact le_trans hη_rest (min_le_left _ _))
  have hlog_gt1 : 1 < Real.log (1 + Real.exp BΦ) := by
    have h1 : Real.exp 1 < 1 + Real.exp BΦ := by linarith [Real.exp_le_exp.mpr hBΦ]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hη_init_log : η * Real.log (1 + Real.exp BΦ) ≤ B ^ 2 := by
    have h1 : η * (γ ^ 2 * Real.log (1 + Real.exp BΦ)) ≤ 4 * BΦ ^ 2 :=
      (le_div_iff₀ (mul_pos (sq_pos_of_pos hγ) (by linarith))).mp
        (le_trans hη_rest (min_le_right _ _))
    have h2 : η * Real.log (1 + Real.exp BΦ) ≤ 4 * BΦ ^ 2 / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ)]; linarith
    exact h2.trans (hB_ge.trans_eq' (by ring))
  exact ⟨hη1, hη_rho, (le_mul_of_one_le_right hη_pos.le hlog_gt1.le).trans hη_init_log, hη_init_log⟩

private lemma cor_general_with_good_train_core {n H T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {R B₂ BΦ γ η B : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} {θ₀ : MultiHeadSpace H T d}
    {K : ℕ} (hK : 0 < K) (hS : IsBoundedSampleSet R S)
    (hB₂ : 1 ≤ B₂) (hBΦ : 1 ≤ BΦ) (hγ : 0 < γ)
    (hB_ge : (2 * BΦ / γ) ^ 2 ≤ B ^ 2) (hB_nn : 0 ≤ B)
    (hH36 : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + (B₂ + B)) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R (4 * B + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ)))))
    (hInit_risk : empiricalRisk S θ₀ ≤ Real.log (1 + Real.exp BΦ))
    (hWit : ∃ θ : MultiHeadSpace H T d,
      empiricalRisk S θ ≤ 1 / (K : ℝ) ∧ ‖θ - θ₀‖ ≤ B ∧ maxHeadNorm θ ≤ B₂ + B) :
    empiricalRisk S (gdIterate S η θ₀ K) ≤ 2 / (K : ℝ) + 5 * B ^ 2 / (4 * η * (K : ℝ)) ∧
      ‖gdIterate S η θ₀ K - θ₀‖ ≤ 4 * B := by
  have hR1 : 1 ≤ R := (isBoundedSampleSet_iff.mp hS).1
  obtain ⟨hη1, hη_rho, hη_B2, hη_log⟩ :=
    step_size_bounds_of_goodInit hT hd hR1 hB₂ hBΦ hγ hB_ge hB_nn hη_pos hη
  rcases hWit with ⟨θ, hθ_loss, hθ_dist, hθ_head⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2 := by
    have hK_loss : (K : ℝ) * empiricalRisk S θ ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hθ_loss hKpos.le
      rwa [mul_one_div_cancel hKpos.ne'] at hm
    calc η * (K : ℝ) * empiricalRisk S θ = η * ((K : ℝ) * empiricalRisk S θ) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hK_loss hη_pos.le
      _ ≤ B ^ 2 := by linarith
  have hη_init : η * empiricalRisk S θ₀ ≤ B ^ 2 :=
    (mul_le_mul_of_nonneg_left hInit_risk hη_pos.le).trans hη_log
  have hres := thm_train_of_bound hT hd hS hK hθ_dist hθ_head hH36 hη_pos hη1 hη_rho
    hη_loss hη_init
  have hlast := le_trans hres.2.2.2.2.1 hres.2.2.2.2.2.2
  have h2_loss := (mul_le_mul_of_nonneg_left hθ_loss zero_le_two).trans_eq (show
    2 * (1 / (K : ℝ)) = 2 / (K : ℝ) by ring)
  exact ⟨by linarith, hres.2.2.1 K le_rfl⟩

/-- Deterministic training-loss and iterate-norm convergence under `IsGoodInitialization`
(`cor:general with good` / `cor:general with good appendix`). -/
theorem cor_general_with_good_train {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    (hH_pos : 0 < H) {R B₂ BΦ γ η : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ}
    {θ₀ : MultiHeadSpace H T d} {K : ℕ} (hK : 0 < K)
    (hS : IsBoundedSampleSet R S) (hInit : IsGoodInitialization S θ₀ B₂ BΦ γ)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 *
          (4 * (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) + B₂) + 1) *
        (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R
        (4 * (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ))))) :
    let g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ
    empiricalRisk S (gdIterate S η θ₀ K) ≤
        2 / (K : ℝ) + 5 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (2 * γ ^ 2 * η * (K : ℝ)) ∧
      ‖gdIterate S η θ₀ K - θ₀‖ ≤ 4 * g₀K := by
  dsimp only
  set g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ
  have hR1 : 1 ≤ R := (isBoundedSampleSet_iff.mp hS).1
  rcases isGoodInitialization_iff.mp hInit with ⟨⟨hB₂, _⟩, ⟨hBΦ, _⟩, ⟨hγ, _⟩⟩
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK_ge1
  have hg₀K_nn : 0 ≤ g₀K := by dsimp only [g₀K]; positivity
  have hB_ge : (2 * BΦ / γ) ^ 2 ≤ g₀K ^ 2 := pow_le_pow_left₀ (by positivity) (by
    dsimp only [g₀K]
    calc 2 * BΦ / γ ≤ (2 * BΦ + Real.log (K : ℝ)) / γ := by gcongr; linarith
      _ ≤ Real.sqrt 2 * ((2 * BΦ + Real.log (K : ℝ)) / γ) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (by norm_num))
      _ = _ := by ring) 2
  obtain ⟨hH_propo, _, hH36⟩ := propo_init_to_real_of_cor_head_cond hd hK hR1 hB₂ hBΦ hγ hH
  obtain ⟨θ, _, hemp_θ, hdist_θ, hhead_θ⟩ := propo_init_to_real_witness hn hT hd hH_pos hS hInit
    (by positivity) (div_le_one_of_le₀ hK_ge1 hK_pos.le) hH_propo
  rw [one_div_one_div, ← mul_div_assoc] at hdist_θ hhead_θ
  have hcore := cor_general_with_good_train_core hT hd hK hS hB₂ hBΦ hγ hB_ge hg₀K_nn hH36
    hη_pos hη (empiricalRisk_le_log_add_exp_of_goodInit hn hS hInit)
    ⟨θ, hemp_θ, hdist_θ.le, hhead_θ⟩
  have hsq_id : 5 * g₀K ^ 2 / (4 * η * (K : ℝ)) =
      5 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (2 * γ ^ 2 * η * (K : ℝ)) := by
    dsimp only [g₀K]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hγ.ne', hη_pos.ne', hK_pos.ne']; ring
  rwa [hsq_id] at hcore

private lemma integrable_sum_finset' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cor_general_with_good_core {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    {R B₂ BΦ γ η B : ℝ} (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) {θ₀ : MultiHeadSpace H T d} {K : ℕ} (hK : 0 < K)
    (hB₂ : 1 ≤ B₂) (hBΦ : 1 ≤ BΦ) (hγ : 0 < γ)
    (hB_ge : (2 * BΦ / γ) ^ 2 ≤ B ^ 2) (hB_nn : 0 ≤ B)
    (hH256 : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + (B₂ + B)) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R (4 * B + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ)))))
    (hInit_risk : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      empiricalRisk S θ₀ ≤ Real.log (1 + Real.exp BΦ))
    (hWit_ae : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), ∃ θ : MultiHeadSpace H T d,
      empiricalRisk S θ ≤ 1 / (K : ℝ) ∧ ‖θ - θ₀‖ ≤ B ∧ maxHeadNorm θ ≤ B₂ + B) :
    (∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      empiricalRisk S (gdIterate S η θ₀ K) ≤ 2 / (K : ℝ) + 5 * B ^ 2 / (4 * η * (K : ℝ)) ∧
      ‖gdIterate S η θ₀ K - θ₀‖ ≤ 4 * B) ∧
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤ 17 * B ^ 2 / (η * (n : ℝ)) := by
  let P : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hR1 : 1 ≤ R := (isBoundedDistribution_iff.mp hD).1
  have hR0 : 0 ≤ R := by linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM0 : 0 ≤ 3 * B + (B₂ + B) := by positivity
  have hH36 : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + (B₂ + B)) + 1) * B ^ 2 ≤ Real.sqrt H := by
    have hnn : 0 ≤ (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (3 * B + (B₂ + B)) + 1) * B ^ 2 := by positivity
    linarith [hH256]
  obtain ⟨hη1, hη_rho, hη_B2, hη_log⟩ :=
    step_size_bounds_of_goodInit hT hd hR1 hB₂ hBΦ hγ hB_ge hB_nn hη_pos hη
  have hS_bnd : ∀ᵐ S ∂P, IsBoundedSampleSet R S := ae_isBoundedSampleSet_pi D hD
  refine ⟨?_, ?_⟩
  · filter_upwards [hS_bnd, hInit_risk, hWit_ae] with S hSb hSinit hSwit
    exact cor_general_with_good_train_core hT hd hK hSb hB₂ hBΦ hγ hB_ge hB_nn hH36 hη_pos hη
      hSinit hSwit
  let M : ℝ := 3 * B + (B₂ + B)
  let b1M : ℝ := Real.sqrt T * R * (2 * R ^ 2 * M + 1)
  let C_const : ℝ := 17 * B ^ 2 / (4 * η)
  have hboth : ∀ᵐ S ∂P,
      (maxHeadNorm (gdIterate S η θ₀ K) ≤ M ∧
        ∀ i : Fin n, maxHeadNorm (looGdIterate S i η θ₀ K) ≤ M) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
        (2 * η * b1M / (n : ℝ)) * C_const := by
    filter_upwards [hS_bnd, hInit_risk, hWit_ae] with S hSb hSinit hSwit
    rcases hSwit with ⟨θ, hθ_loss, hθ_dist, hθ_head⟩
    have hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2 := by
      have hK_loss : (K : ℝ) * empiricalRisk S θ ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hθ_loss hKpos.le
        rwa [mul_one_div_cancel hKpos.ne'] at hm
      calc η * (K : ℝ) * empiricalRisk S θ = η * ((K : ℝ) * empiricalRisk S θ) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hK_loss hη_pos.le
        _ ≤ B ^ 2 := by linarith
    have hη_init : η * empiricalRisk S θ₀ ≤ B ^ 2 :=
      (mul_le_mul_of_nonneg_left hSinit hη_pos.le).trans hη_log
    refine ⟨⟨(thm_train_of_bound hT hd hSb hK hθ_dist hθ_head hH36 hη_pos hη1 hη_rho
      hη_loss hη_init).2.2.2.1 K le_rfl, fun i ↦ ?_⟩, ?_⟩
    · have hL1 : η * (K : ℝ) * looEmpiricalRisk S i θ ≤ B ^ 2 := le_trans (by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i θ)
          (mul_nonneg hη_pos.le (Nat.cast_nonneg K))) hη_loss
      have hL2 : η * looEmpiricalRisk S i θ₀ ≤ B ^ 2 := le_trans
        (mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i θ₀) hη_pos.le) hη_init
      exact (thm_train_loo_of_bound hT hd hSb i hK hθ_dist hθ_head hH36 hη_pos hη1 hη_rho
        hL1 hL2).2.2.2.1 K le_rfl
    · have hstab := lem_gen_stab_of_bound hn hT hd hSb hK hθ_dist hθ_head hH256 hη_pos hη1 hη_rho
        hη_loss hη_init
      have hKemp : (K : ℝ) * empiricalRisk S θ ≤ B ^ 2 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
      have hloss_le : 2 * (K : ℝ) * empiricalRisk S θ + 9 * B ^ 2 / (4 * η) ≤ C_const := by
        have hid : 2 * (B ^ 2 / η) + 9 * B ^ 2 / (4 * η) = C_const := by
          dsimp only [C_const]; field_simp [hη_pos.ne']; ring
        linarith
      exact le_trans hstab (mul_le_mul_of_nonneg_left hloss_le (by positivity))
  have hM_ae := hboth.mono fun _ h ↦ h.1
  have hon := lem_on_average_gd hn D hD η θ₀ K hM_ae
  have hdiff_int : ∀ i : Fin n, Integrable
      (fun S ↦ ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖) P := fun i ↦ by
    refine Integrable.of_bound (measurable_norm_gdIterate_sub_loo i η θ₀ K).aestronglyMeasurable
      (2 * Real.sqrt H * M) ?_
    filter_upwards [hM_ae] with S hSM
    have h1 := le_trans (norm_le_sqrt_mul_maxHeadNorm (gdIterate S η θ₀ K))
      (mul_le_mul_of_nonneg_left hSM.1 (Real.sqrt_nonneg H))
    have h2 := le_trans (norm_le_sqrt_mul_maxHeadNorm (looGdIterate S i η θ₀ K))
      (mul_le_mul_of_nonneg_left (hSM.2 i) (Real.sqrt_nonneg H))
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_trans (norm_sub_le _ _) (by linarith)
  have hstab_int := (integrable_sum_finset' Finset.univ fun i _ ↦ hdiff_int i).const_mul (n : ℝ)⁻¹
  have hint_mono := integral_mono_ae hstab_int
    (integrable_const ((2 * η * b1M / (n : ℝ)) * C_const)) (hboth.mono fun _ h ↦ h.2)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_mono
  have hb1M0 : 0 ≤ b1M := by positivity
  have hcomb : ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K)) ∂P ≤
      (4 / (n : ℝ)) * (η * b1M ^ 2) * C_const := by
    have hm := mul_le_mul_of_nonneg_left hint_mono (by positivity : 0 ≤ 2 * b1M)
    linarith [show 2 * b1M * ((2 * η * b1M / (n : ℝ)) * C_const) =
      (4 / (n : ℝ)) * (η * b1M ^ 2) * C_const by ring]
  have hηb1 : η * b1M ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (tildeBeta1_sq_le_rhoFactor hT hd hR1 hM0) hη_pos.le).trans hη_rho
  have hC0 : 0 ≤ (4 / (n : ℝ)) * C_const := by dsimp only [C_const]; positivity
  calc ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K)) ∂P
      ≤ (η * b1M ^ 2) * ((4 / (n : ℝ)) * C_const) := hcomb.trans_eq (by ring)
    _ ≤ 1 * ((4 / (n : ℝ)) * C_const) := mul_le_mul_of_nonneg_right hηb1 hC0
    _ = 17 * B ^ 2 / (η * (n : ℝ)) := by dsimp only [C_const]; field_simp [hη_pos.ne', hn_pos.ne']

/-- Main training and expected generalization gap corollary under `IsGoodInitialization`
(`cor:general with good` and `cor:general with good appendix`): proves both the a.e. training
loss / iterate-norm bound and the expected generalization gap bound $\le 34 (2 B_\Phi + \log K)^2
/ (\gamma^2 \eta n)$. -/
theorem cor_general_with_good {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    (hH_pos : 0 < H) {R B₂ BΦ γ η : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) {θ₀ : MultiHeadSpace H T d} {K : ℕ} (hK : 0 < K)
    (hInit : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), IsGoodInitialization S θ₀ B₂ BΦ γ)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 *
          (4 * (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) + B₂) + 1) *
        (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R
        (4 * (Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ) + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ))))) :
    let g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ
    (∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      empiricalRisk S (gdIterate S η θ₀ K) ≤
          2 / (K : ℝ) + 5 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (2 * γ ^ 2 * η * (K : ℝ)) ∧
        ‖gdIterate S η θ₀ K - θ₀‖ ≤ 4 * g₀K) ∧
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      34 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (γ ^ 2 * η * (n : ℝ)) := by
  dsimp only
  let P : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ D
  obtain ⟨S₀, hS₀⟩ := hInit.exists
  rcases isGoodInitialization_iff.mp hS₀ with ⟨⟨hB₂, _⟩, ⟨hBΦ, _⟩, ⟨hγ, _⟩⟩
  have hR1 : 1 ≤ R := (isBoundedDistribution_iff.mp hD).1
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK_ge1
  set g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ
  have hB_ge : (2 * BΦ / γ) ^ 2 ≤ g₀K ^ 2 := pow_le_pow_left₀ (by positivity) (by
    dsimp only [g₀K]
    calc 2 * BΦ / γ ≤ (2 * BΦ + Real.log (K : ℝ)) / γ := by gcongr; linarith
      _ ≤ Real.sqrt 2 * ((2 * BΦ + Real.log (K : ℝ)) / γ) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (by norm_num))
      _ = _ := by ring) 2
  obtain ⟨hH_propo, hH256, _⟩ := propo_init_to_real_of_cor_head_cond hd hK hR1 hB₂ hBΦ hγ hH
  have hS_bnd : ∀ᵐ S ∂P, IsBoundedSampleSet R S := ae_isBoundedSampleSet_pi D hD
  have hInit_risk : ∀ᵐ S ∂P, empiricalRisk S θ₀ ≤ Real.log (1 + Real.exp BΦ) := by
    filter_upwards [hS_bnd, hInit] with S hSb hSi
    exact empiricalRisk_le_log_add_exp_of_goodInit hn hSb hSi
  have hWit_ae : ∀ᵐ S ∂P, ∃ θ : MultiHeadSpace H T d,
      empiricalRisk S θ ≤ 1 / (K : ℝ) ∧ ‖θ - θ₀‖ ≤ g₀K ∧ maxHeadNorm θ ≤ B₂ + g₀K := by
    filter_upwards [hS_bnd, hInit] with S hSb hSi
    obtain ⟨θ, _, hemp_θ, hdist_θ, hhead_θ⟩ := propo_init_to_real_witness hn hT hd hH_pos hSb hSi
      (by positivity) (div_le_one_of_le₀ hK_ge1 hK_pos.le) hH_propo
    rw [one_div_one_div, ← mul_div_assoc] at hdist_θ hhead_θ
    exact ⟨θ, hemp_θ, hdist_θ.le, hhead_θ⟩
  have hcore := cor_general_with_good_core hn hT hd D hD hK hB₂ hBΦ hγ hB_ge (by positivity)
    hH256 hη_pos hη hInit_risk hWit_ae
  have hsq_train : 5 * g₀K ^ 2 / (4 * η * (K : ℝ)) =
      5 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (2 * γ ^ 2 * η * (K : ℝ)) := by
    dsimp only [g₀K]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hγ.ne', hη_pos.ne', hK_pos.ne']; ring
  have hsq_gen : 17 * g₀K ^ 2 / (η * (n : ℝ)) =
      34 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (γ ^ 2 * η * (n : ℝ)) := by
    dsimp only [g₀K]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hγ.ne', hη_pos.ne', hn_pos.ne']; ring
  exact ⟨hcore.1.mono fun S hS' ↦ by rwa [hsq_train] at hS', hcore.2.trans_eq hsq_gen⟩

/-- Unit-norm separator refinement of `cor_general_with_good`, recovering the literal constants
$5/4$ and $17$ from `general_train_gen_results.tex:175-176` when the NTK separator satisfies
$\|\widetilde{\boldsymbol{\theta}}_\star\| = 1$. -/
theorem cor_general_with_good_unit {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    (hH_pos : 0 < H) {R B₂ BΦ γ η : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) {θ₀ : MultiHeadSpace H T d} {K : ℕ} (hK : 0 < K)
    (hInit : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      (1 ≤ B₂ ∧ ∀ h : Fin H, ‖headSlice θ₀ h‖ ≤ B₂) ∧
      (1 ≤ BΦ ∧ ∀ i : Fin n, |multiHeadAttn (S i).1 θ₀| ≤ BΦ) ∧
      (0 < γ ∧ ∃ θStar : MultiHeadSpace H T d, ‖θStar‖ = 1 ∧
        ∀ i : Fin n, γ ≤ (S i).2 * ⟪gradient (multiHeadAttn (S i).1) θ₀, θStar⟫_ℝ))
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * B₂ *
        (3 * Real.sqrt d * R ^ 2 * (4 * ((2 * BΦ + Real.log (K : ℝ)) / γ) + B₂) + 1) *
        ((2 * BΦ + Real.log (K : ℝ)) / γ) ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R (4 * ((2 * BΦ + Real.log (K : ℝ)) / γ) + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ))))) :
    let g₀K : ℝ := (2 * BΦ + Real.log (K : ℝ)) / γ
    (∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      empiricalRisk S (gdIterate S η θ₀ K) ≤
          2 / (K : ℝ) + 5 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (4 * γ ^ 2 * η * (K : ℝ)) ∧
        ‖gdIterate S η θ₀ K - θ₀‖ ≤ 4 * g₀K) ∧
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      17 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (γ ^ 2 * η * (n : ℝ)) := by
  dsimp only
  let P : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ D
  obtain ⟨S₀, ⟨hB₂, _⟩, ⟨hBΦ, _⟩, ⟨hγ, _⟩⟩ := hInit.exists
  have hR1 : 1 ≤ R := (isBoundedDistribution_iff.mp hD).1
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK_ge1
  set g₀K : ℝ := (2 * BΦ + Real.log (K : ℝ)) / γ
  have hg₀K_nn : 0 ≤ g₀K := by dsimp only [g₀K]; positivity
  have hB_ge : (2 * BΦ / γ) ^ 2 ≤ g₀K ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by dsimp only [g₀K]; gcongr; linarith) 2
  obtain ⟨hH_propo, hH256, _⟩ :=
    head_conds_of_cor_head_cond hd hR1 hB₂ hBΦ hg₀K_nn hg₀K_nn le_rfl hH
  have hS_bnd : ∀ᵐ S ∂P, IsBoundedSampleSet R S := ae_isBoundedSampleSet_pi D hD
  have hInit_risk : ∀ᵐ S ∂P, empiricalRisk S θ₀ ≤ Real.log (1 + Real.exp BΦ) := by
    filter_upwards [hS_bnd, hInit] with S hSb ⟨_, ⟨_, hP2⟩, _⟩
    exact empiricalRisk_le_log_add_exp_of_bound hn hSb hP2
  have hWit_ae : ∀ᵐ S ∂P, ∃ θ : MultiHeadSpace H T d,
      empiricalRisk S θ ≤ 1 / (K : ℝ) ∧ ‖θ - θ₀‖ ≤ g₀K ∧ maxHeadNorm θ ≤ B₂ + g₀K := by
    filter_upwards [hS_bnd, hInit] with S hSb ⟨⟨hB₂', hP1⟩, ⟨hBΦ', hP2⟩, ⟨hγ', θStar, hθStar, hP3⟩⟩
    obtain ⟨θ, _, hemp_θ, hdist_θ, hhead_θ⟩ :=
      propo_init_to_real_unit_witness hn hT hd hH_pos hSb hB₂' hP1 hBΦ' hP2 hγ' hθStar hP3
        (by positivity) (div_le_one_of_le₀ hK_ge1 hK_pos.le)
        (by simpa [g₀K, one_div_one_div] using hH_propo)
    rw [one_div_one_div] at hdist_θ hhead_θ
    exact ⟨θ, hemp_θ, hdist_θ.le, hhead_θ⟩
  have hcore := cor_general_with_good_core hn hT hd D hD hK hB₂ hBΦ hγ hB_ge hg₀K_nn
    hH256 hη_pos hη hInit_risk hWit_ae
  have hsq_train : 5 * g₀K ^ 2 / (4 * η * (K : ℝ)) =
      5 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (4 * γ ^ 2 * η * (K : ℝ)) := by
    dsimp only [g₀K]; rw [div_pow]; field_simp [hγ.ne', hη_pos.ne', hK_pos.ne']
  have hsq_gen : 17 * g₀K ^ 2 / (η * (n : ℝ)) =
      17 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (γ ^ 2 * η * (n : ℝ)) := by
    dsimp only [g₀K]; rw [div_pow]; field_simp [hγ.ne', hη_pos.ne', hn_pos.ne']
  exact ⟨hcore.1.mono fun S hS' ↦ by rwa [hsq_train] at hS', hcore.2.trans_eq hsq_gen⟩

/-! ### 3. DM1 Margin Comparisons, End-to-End Synthesis, and Joint Non-Vacuity -/

/-- Exact decomposition $\gamma_\star = \gamma_{\mathrm{lin}} + \Delta_W$ relating the DM1 NTK
margin and the oracle linear baseline margin (`specific_results.tex:204`). -/
theorem ntkMarginGammaStar_eq_linearMarginGamma_add (T M : ℕ) (ζ S Z Zmu Znu P : ℝ) :
    ntkMarginGammaStar T M ζ S Z Zmu Znu P =
      linearMarginGamma T ζ S Zmu +
        ((T : ℝ) * (1 - ζ) * ζ *
            (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 - 12 * max Zmu Znu ^ 2 -
              16 * max Zmu Znu ^ 3 / S ^ 2) /
            (4 * Real.sqrt (2 * ((M : ℝ) + 1))) -
          P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3) := by
  rw [ntkMarginGammaStar_def, linearMarginGamma_def]; ring

/-- Strict margin improvement $\gamma_{\mathrm{lin}} < \gamma_\star$ whenever the
key-query residual contribution in `ntkMarginGammaStar` is strictly positive. -/
theorem linearMarginGamma_lt_ntkMarginGammaStar {T M : ℕ} {ζ S Z Zmu Znu P : ℝ}
    (hres : 0 <
      (T : ℝ) * (1 - ζ) * ζ *
          (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 - 12 * max Zmu Znu ^ 2 -
            16 * max Zmu Znu ^ 3 / S ^ 2) /
          (4 * Real.sqrt (2 * ((M : ℝ) + 1))) -
        P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3) :
    linearMarginGamma T ζ S Zmu < ntkMarginGammaStar T M ζ S Z Zmu Znu P := by
  rw [ntkMarginGammaStar_eq_linearMarginGamma_add]; linarith

/-- Exact difference identity between the saturated single-head margin
$\gamma_{\mathrm{attn}}(\varepsilon)$ and the linear baseline margin $\gamma_{\mathrm{lin}}$. -/
theorem attnMarginGamma_sub_linearMarginGamma (T : ℕ) {S : ℝ} (hS : S ≠ 0) (ζ Zmu ε : ℝ) :
    attnMarginGamma T S Zmu ε - linearMarginGamma T ζ S Zmu =
      Real.sqrt T / (Real.sqrt 2 * S) * ((1 - ζ - ε) * (S ^ 2 + 2 * Zmu)) := by
  rw [attnMarginGamma_def, linearMarginGamma_def]; field_simp [hS]; ring

/-- Comparison $\gamma_{\mathrm{lin}} \le \gamma_{\mathrm{attn}}(\varepsilon)$ for all
$\varepsilon \le 1 - \zeta$ (`specific_results.tex:293`). -/
theorem linearMarginGamma_le_attnMarginGamma (T : ℕ) {ζ S Zmu ε : ℝ} (hS : 0 < S)
    (hZmu : 0 ≤ Zmu) (hε : ε ≤ 1 - ζ) :
    linearMarginGamma T ζ S Zmu ≤ attnMarginGamma T S Zmu ε := by
  have hsub := attnMarginGamma_sub_linearMarginGamma T hS.ne' ζ Zmu ε
  have hnonneg : 0 ≤ Real.sqrt T / (Real.sqrt 2 * S) * ((1 - ζ - ε) * (S ^ 2 + 2 * Zmu)) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hε) (by positivity))
  linarith

/-- Comparison $\gamma_\star \le \gamma_{\mathrm{attn}}(\varepsilon)$ under small $\varepsilon$
and bounded key-query scaling $\sqrt{T} \zeta^2 S^3 (1 - \zeta) \le 4 \sqrt{M + 1}
(1 - \zeta - \varepsilon)$ (`specific_results.tex:293`). -/
theorem ntkMarginGammaStar_le_attnMarginGamma {T M : ℕ} (hT : 0 < T) {ζ S Z Zmu Znu P ε : ℝ}
    (hS : 0 < S) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hZmu : 0 ≤ Zmu)
    (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hε : ε ≤ 1 - ζ)
    (hScale : Real.sqrt T * ζ ^ 2 * S ^ 3 * (1 - ζ) ≤
      4 * Real.sqrt ((M : ℝ) + 1) * (1 - ζ - ε)) :
    ntkMarginGammaStar T M ζ S Z Zmu Znu P ≤ attnMarginGamma T S Zmu ε := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hM1 : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hZbar : 0 ≤ max Zmu Znu := le_max_of_le_left hZmu
  have hW_le :
      (T : ℝ) * (1 - ζ) * ζ *
          (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 - 12 * max Zmu Znu ^ 2 -
            16 * max Zmu Znu ^ 3 / S ^ 2) /
          (4 * Real.sqrt (2 * ((M : ℝ) + 1))) -
        P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3 ≤
      (T : ℝ) * (1 - ζ) * ζ ^ 2 * S ^ 4 / (4 * Real.sqrt (2 * ((M : ℝ) + 1))) := by
    have hpoly : ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 - 12 * max Zmu Znu ^ 2 -
        16 * max Zmu Znu ^ 3 / S ^ 2 ≤ ζ * S ^ 4 := by
      have h1 : 0 ≤ 7 * max Zmu Znu * S ^ 2 := by positivity
      have h2 : 0 ≤ 12 * max Zmu Znu ^ 2 := by positivity
      have h3 : 0 ≤ 16 * max Zmu Znu ^ 3 / S ^ 2 := by positivity
      linarith
    have hnum_le : (T : ℝ) * (1 - ζ) * ζ *
          (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 - 12 * max Zmu Znu ^ 2 -
            16 * max Zmu Znu ^ 3 / S ^ 2) ≤ (T : ℝ) * (1 - ζ) * ζ ^ 2 * S ^ 4 :=
      (mul_le_mul_of_nonneg_left hpoly (by positivity :
        0 ≤ (T : ℝ) * (1 - ζ) * ζ)).trans_eq (by ring)
    have hdiv_le := div_le_div_of_nonneg_right hnum_le
      (by positivity : 0 ≤ 4 * Real.sqrt (2 * ((M : ℝ) + 1)))
    have hP_nn : 0 ≤ P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3 := by positivity
    linarith
  have hgap : (T : ℝ) * (1 - ζ) * ζ ^ 2 * S ^ 4 / (4 * Real.sqrt (2 * ((M : ℝ) + 1))) ≤
      attnMarginGamma T S Zmu ε - linearMarginGamma T ζ S Zmu := by
    rw [attnMarginGamma_sub_linearMarginGamma T hS.ne' ζ Zmu ε]
    have hZ_term : Real.sqrt T / (Real.sqrt 2 * S) * ((1 - ζ - ε) * S ^ 2) ≤
        Real.sqrt T / (Real.sqrt 2 * S) * ((1 - ζ - ε) * (S ^ 2 + 2 * Zmu)) := by
      have h1 : 0 ≤ Real.sqrt T / (Real.sqrt 2 * S) * ((1 - ζ - ε) * (2 * Zmu)) :=
        mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hε) (by positivity))
      linarith
    refine le_trans ?_ hZ_term
    have hT_sq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hM_sq : Real.sqrt (2 * ((M : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((M : ℝ) + 1) :=
      Real.sqrt_mul (by norm_num) _
    have hlhs_eq : (T : ℝ) * (1 - ζ) * ζ ^ 2 * S ^ 4 / (4 * Real.sqrt (2 * ((M : ℝ) + 1))) =
        (Real.sqrt T * S) * (Real.sqrt T * ζ ^ 2 * S ^ 3 * (1 - ζ)) /
          (4 * Real.sqrt 2 * Real.sqrt ((M : ℝ) + 1)) := by
      conv_lhs => rw [hM_sq, ← hT_sq]
      ring
    have hrhs_eq : Real.sqrt T / (Real.sqrt 2 * S) * ((1 - ζ - ε) * S ^ 2) =
        (Real.sqrt T * S) * (4 * Real.sqrt ((M : ℝ) + 1) * (1 - ζ - ε)) /
          (4 * Real.sqrt 2 * Real.sqrt ((M : ℝ) + 1)) := by
      field_simp [hS.ne', (Real.sqrt_pos.mpr zero_lt_two).ne', hM1.ne']
    rw [hlhs_eq, hrhs_eq]; gcongr
  rw [ntkMarginGammaStar_eq_linearMarginGamma_add]; linarith

/-- End-to-end DM1 synthesis combining `propo_good_init_dm1` with `cor_general_with_good_train`:
on the high-probability good-initialization event of `rademacherProductMeasure (Fin H)` (with
probability at least $1 - 2\delta$), initializing phase 2 at `firstPhaseInitMultiHead H T dict
ζ α p` yields the explicit phase-2 convergence and iterate-norm bounds. -/
theorem tokenized_mixture_end_to_end {n H T d M : ℕ} (hn : 0 < n) (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    {ζ Zmu Znu Z P R : ℝ} (S_data : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (hS_data : ∀ i : Fin n, ∃ relSet : Finset (Fin T),
      IsTokenMixtureExample dict relSet ζ Zmu Znu Z (S_data i).1 (S_data i).2)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) (hR1 : 1 ≤ R)
    (hRS : Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) ≤ R)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hγ : 0 < ntkMarginGammaStar T M ζ S Z Zmu Znu P)
    (hH_ntk : 4 * ((2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) /
        ntkMarginGammaStar T M ζ S Z Zmu Znu P) * Real.sqrt (2 * Real.log ((n : ℝ) / δ)) ≤
      Real.sqrt H)
    {K : ℕ} (hK : 0 < K)
    (hH_train : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        max 1 (Real.sqrt T * (S + P)) *
        (3 * Real.sqrt d * R ^ 2 * (4 * (Real.sqrt 2 *
          (2 * max 1 ((T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ))) +
            Real.log (K : ℝ)) / (ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2)) +
          max 1 (Real.sqrt T * (S + P))) + 1) *
        (Real.sqrt 2 *
          (2 * max 1 ((T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ))) +
            Real.log (K : ℝ)) / (ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2)) ^ 2 ≤ Real.sqrt H)
    {η : ℝ} (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R (4 * (Real.sqrt 2 *
        (2 * max 1 ((T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ))) +
          Real.log (K : ℝ)) / (ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2)) +
        max 1 (Real.sqrt T * (S + P))))⁻¹
      (4 * (max 1 ((T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ)))) ^ 2 /
        ((ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2) ^ 2 *
          Real.log (1 + Real.exp (max 1 ((T : ℝ) * R * (S + P) *
            Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ))))))))) :
    let B₂ : ℝ := max 1 (Real.sqrt T * (S + P))
    let BΦ : ℝ := max 1 ((T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ)))
    let γ : ℝ := ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2
    let g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (K : ℝ)) / γ
    let θ₁ : (Fin H → Bool) → MultiHeadSpace H T d :=
      fun α ↦ firstPhaseInitMultiHead H T dict ζ α p
    let goodEvent : Set (Fin H → Bool) := {α | IsGoodInitialization S_data (θ₁ α) B₂ BΦ γ}
    ENNReal.ofReal (1 - 2 * δ) ≤ rademacherProductMeasure (Fin H) goodEvent ∧
    ∀ α ∈ goodEvent,
      empiricalRisk S_data (gdIterate S_data η (θ₁ α) K) ≤
        2 / (K : ℝ) + 5 * (2 * BΦ + Real.log (K : ℝ)) ^ 2 / (2 * γ ^ 2 * η * (K : ℝ)) ∧
      ‖gdIterate S_data η (θ₁ α) K - θ₁ α‖ ≤ 4 * g₀K := by
  dsimp only
  have hd : 0 < d := by
    by_contra! hd0
    have hd0' : d = 0 := by omega
    subst hd0'
    have hzero : dict.muPos = 0 := Subsingleton.elim _ _
    have hS0 : 0 < S := (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).1
    have hnorm := (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).2.1
    rw [hzero, norm_zero] at hnorm; linarith
  have hS_bnd : IsBoundedSampleSet R S_data := isBoundedSampleSet_iff.mpr ⟨hR1, fun i ↦
    isBoundedTokenPair_of_tokenMixture hdict (hS_data i).choose_spec hR1 hRS⟩
  have hgood :=
    (propo_good_init_dm1 hn hH hT hdict S_data hS_data hp hR1 hRS hδ hγ hH_ntk).2.2.2
  exact ⟨hgood, fun α hα ↦
    cor_general_with_good_train hn hT hd hH hK hS_bnd hα hH_train hη_pos hη⟩

private lemma log_two_bounds : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 : 1 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos 1)
      (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (4 : ℝ)))
    rwa [Real.log_exp, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  exact ⟨by linarith, by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.exp_one_gt_d9] : 2 < Real.exp 1)⟩

private lemma ae_pi_fin_one_eq_const {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (a : Ω) : ∀ᵐ S ∂(Measure.pi fun _ : Fin 1 ↦ Measure.dirac a), S = fun _ : Fin 1 ↦ a := by
  have hae0 :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ Measure.dirac a) 0).quasiMeasurePreserving.ae
      (ae_dirac_iff (MeasurableSet.singleton a) |>.mpr rfl)
  filter_upwards [hae0] with S hS0; ext i; fin_cases i; exact hS0

/-- Concrete non-degenerate joint non-vacuity witness ($d = 3, M = 1, T = 2, n = 1, K = 1,
S = 1, \zeta = 1/2, Z_\mu = Z_\nu = Z = P = 0, R = 1, \delta = 1/4$, $\mathcal{D} =
\delta_{(\mathbf{X}, 1)}$, $H = 10^{22}$, $\eta = 10^{-10}$, and $\alpha$ from the positive-measure
good-initialization event) establishing that all hypotheses of `propo_good_init_dm1`,
`thm_train`, `thm_gen`, `cor_general_with_good`, and `tokenized_mixture_end_to_end` hold
jointly. -/
theorem nonvacuity_good_init_and_dm1 :
    let H : ℕ := 10 ^ 22
    let η : ℝ := 1 / (10 ^ 10 : ℝ)
    let dict : TokenMixtureDictionary 3 1 :=
      ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, fun _ ↦ EuclideanSpace.single 2 1⟩
    let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun t j ↦
        if t ∈ ({0} : Finset (Fin 2)) then dict.muPos.ofLp j else (dict.nu 0).ofLp j
    let S_data : Fin 1 → Matrix (Fin 2) (Fin 3) ℝ × ℝ := fun _ ↦ (X, 1)
    let D : Measure (Matrix (Fin 2) (Fin 3) ℝ × ℝ) := Measure.dirac (X, 1)
    let B₂ : ℝ := Real.sqrt 2 * (1 + 0)
    let BΦ : ℝ := (2 : ℝ) * 1 * (1 + 0) * Real.sqrt (2 * Real.log (2 * (1 : ℝ) / (1 / 4)))
    let γ : ℝ := ntkMarginGammaStar 2 1 (1 / 2) 1 0 0 0 0 / 2
    let g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (1 : ℝ)) / γ
    0 < H ∧ 0 < η ∧
    dict.IsOrthogonalEqualEnergy 1 ∧
    (∀ i : Fin 1, ∃ relSet : Finset (Fin 2),
      IsTokenMixtureExample dict relSet (1 / 2) 0 0 0 (S_data i).1 (S_data i).2) ∧
    IsBoundedSampleSet 1 S_data ∧
    IsBoundedDistribution 1 D ∧
    Real.sqrt (1 ^ 2 + 0 ^ 2 + 2 * 0 / (1 : ℝ)) ≤ 1 ∧
    (1 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧
    1 ≤ B₂ ∧
    0 < ntkMarginGammaStar 2 1 (1 / 2) 1 0 0 0 0 ∧
    4 * ((2 * (1 : ℝ) ^ 3 * (2 : ℝ) * (1 + 0) + Real.sqrt 2 * 1) /
        ntkMarginGammaStar 2 1 (1 / 2) 1 0 0 0 0) *
      Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4))) ≤ Real.sqrt H ∧
    256 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 * B₂ *
      (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 ≤ Real.sqrt H ∧
    η ≤ min 1 (min (rhoFactor H 2 3 1 (4 * g₀K + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ)))) ∧
    ∃ (α : Fin H → Bool) (θ : MultiHeadSpace H 2 3),
      let θ₀ := firstPhaseInitMultiHead H 2 dict (1 / 2) α 0
      ENNReal.ofReal (1 - 2 * (1 / 4 : ℝ)) ≤ rademacherProductMeasure (Fin H)
        {α' | IsGoodInitialization S_data (firstPhaseInitMultiHead H 2 dict (1 / 2) α' 0) B₂ BΦ γ} ∧
      IsGoodInitialization S_data θ₀ B₂ BΦ γ ∧
      (∀ᵐ S ∂(Measure.pi fun _ : Fin 1 ↦ D), IsGoodInitialization S θ₀ B₂ BΦ γ) ∧
      0 < ‖θ - θ₀‖ ∧
      36 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 *
        (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) *
        ‖θ - θ₀‖ ^ 2 ≤ Real.sqrt H ∧
      256 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 *
        (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) *
        ‖θ - θ₀‖ ^ 2 ≤ Real.sqrt H ∧
      η ≤ min 1 (min (rhoSmooth 1 θ₀ θ)⁻¹
        (min (‖θ - θ₀‖ ^ 2 / ((1 : ℝ) * empiricalRisk S_data θ))
          (‖θ - θ₀‖ ^ 2 / empiricalRisk S_data θ₀))) ∧
      η ≤ min 1 (rhoSmooth 1 θ₀ θ)⁻¹ ∧
      ∀ᵐ S ∂(Measure.pi fun _ : Fin 1 ↦ D),
        η * (1 : ℝ) * empiricalRisk S θ ≤ ‖θ - θ₀‖ ^ 2 ∧
        η * empiricalRisk S θ₀ ≤ ‖θ - θ₀‖ ^ 2 := by
  dsimp only
  let H : ℕ := 10 ^ 22
  let η : ℝ := 1 / (10 ^ 10 : ℝ)
  let dict : TokenMixtureDictionary 3 1 :=
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, fun _ ↦ EuclideanSpace.single 2 1⟩
  let relSet : Finset (Fin 2) := {0}
  let X : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun t j ↦ if t ∈ relSet then dict.muPos.ofLp j else (dict.nu 0).ofLp j
  let S_data : Fin 1 → Matrix (Fin 2) (Fin 3) ℝ × ℝ := fun _ ↦ (X, 1)
  let D : Measure (Matrix (Fin 2) (Fin 3) ℝ × ℝ) := Measure.dirac (X, 1)
  have hH_pos : 0 < H := by positivity
  have hη_pos : 0 < η := by positivity
  have ho := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have hdict : dict.IsOrthogonalEqualEnergy 1 :=
    TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mpr ⟨zero_lt_one, ho.1 0, ho.1 1,
      fun _ ↦ ho.1 2, ho.2 (by decide), fun _ ↦ ho.2 (by decide), fun _ ↦ ho.2 (by decide),
      fun ℓ ℓ' hne ↦ absurd (Subsingleton.elim ℓ ℓ') hne⟩
  have hrow0 : tokenRow X 0 = dict.muPos := by ext j; simp [X, relSet]
  have hrow1 : tokenRow X 1 = dict.nu 0 + 0 := by ext j; simp [X, relSet]
  have hex : IsTokenMixtureExample dict relSet (1 / 2) 0 0 0 X 1 := by
    rw [isTokenMixtureExample_iff]
    refine ⟨Or.inl rfl, by norm_num, by norm_num,
      by rw [show relSet.card = 1 by decide]; norm_num, fun t ↦ ?_⟩
    fin_cases t
    · exact ⟨fun _ ↦ by simp [hrow0], fun h ↦ absurd (Finset.mem_singleton_self 0) h⟩
    · exact ⟨fun h ↦ absurd h (by simp [relSet]), fun _ ↦ ⟨0, 0,
        by rw [isBoundedMixtureNoise_iff]; simp, hrow1⟩⟩
  have hS_ex : ∀ i : Fin 1, ∃ rS : Finset (Fin 2),
      IsTokenMixtureExample dict rS (1 / 2) 0 0 0 (S_data i).1 (S_data i).2 := fun _ ↦ ⟨relSet, hex⟩
  have hRS : Real.sqrt (1 ^ 2 + 0 ^ 2 + 2 * 0 / (1 : ℝ)) ≤ 1 := by norm_num
  have hRS_cast : Real.sqrt (1 ^ 2 + 0 ^ 2 + 2 * 0 / ((1 : ℕ) : ℝ)) ≤ 1 := by norm_num
  have hS_bnd : IsBoundedSampleSet 1 S_data := isBoundedSampleSet_iff.mpr
    ⟨le_rfl, fun _ ↦ isBoundedTokenPair_of_tokenMixture hdict hex le_rfl hRS_cast⟩
  have hD_bnd : IsBoundedDistribution 1 D := isBoundedDistribution_iff.mpr ⟨le_rfl, by
    filter_upwards [ae_dirac_iff (MeasurableSet.singleton (X, 1)) |>.mpr rfl] with z hz
    rw [hz]; exact isBoundedTokenPair_of_tokenMixture hdict hex le_rfl hRS_cast⟩
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hB₂_ge1 : 1 ≤ Real.sqrt 2 * (1 + 0) := by
    rw [add_zero, mul_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  have hgammaStar_val : ntkMarginGammaStar 2 1 (1 / 2) 1 0 0 0 0 = 17 / 32 := by
    rw [ntkMarginGammaStar_def]
    have h4 : Real.sqrt (2 * ((1 : ℝ) + 1)) = 2 := by
      rw [show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    push_cast; rw [h4]; field_simp [h2]; norm_num
  have hgammaStar_pos : 0 < ntkMarginGammaStar 2 1 (1 / 2) 1 0 0 0 0 := by
    rw [hgammaStar_val]; norm_num
  have hsqrtH_val : Real.sqrt H = 10 ^ 11 := by
    rw [show (H : ℝ) = (10 ^ 11 : ℝ) ^ 2 by norm_num [H], Real.sqrt_sq (by positivity)]
  have hlog2 := log_two_bounds
  have hlog8_lt : Real.log 8 < 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith
  have hlog8_gt : 3 / 2 < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith
  let B₂ : ℝ := Real.sqrt 2 * (1 + 0)
  let BΦ : ℝ := (2 : ℝ) * 1 * (1 + 0) * Real.sqrt (2 * Real.log (2 * (1 : ℝ) / (1 / 4)))
  let γ : ℝ := ntkMarginGammaStar 2 1 (1 / 2) 1 0 0 0 0 / 2
  let g₀K : ℝ := Real.sqrt 2 * (2 * BΦ + Real.log (1 : ℝ)) / γ
  have hBΦ_eq : BΦ = 2 * Real.sqrt (2 * Real.log 8) := by dsimp only [BΦ]; norm_num
  have hBΦ_gt2 : 2 < BΦ := by
    rw [hBΦ_eq]; have : 1 < Real.sqrt (2 * Real.log 8) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have hBΦ_lt5 : BΦ < 5 := by
    rw [hBΦ_eq]; have : Real.sqrt (2 * Real.log 8) < 5 / 2 := by
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  have hγ_val : γ = 17 / 64 := by dsimp only [γ]; rw [hgammaStar_val]; norm_num
  have hB₂_lt : B₂ < 3 / 2 := by dsimp only [B₂]; linarith [sqrt_two_lt_three_halves]
  have hg₀K_lt : g₀K < 60 := by
    dsimp only [g₀K]; rw [Real.log_one, add_zero, hγ_val]
    have hm : Real.sqrt 2 * (2 * BΦ) < (3 / 2) * (2 * 5) :=
      (mul_le_mul_of_nonneg_right sqrt_two_lt_three_halves.le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) (by norm_num))
    linarith
  have hg₀K_pos : 0 < g₀K := by dsimp only [g₀K]; rw [Real.log_one, add_zero, hγ_val]; positivity
  have hM_lt : 4 * g₀K + B₂ < 245 := by linarith
  have hsq3 : Real.sqrt 3 < 2 := by
    conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq6 : Real.sqrt ((2 : ℝ) * (3 : ℝ)) < 3 := by
    conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hH_ntk : 4 * ((2 * (1 : ℝ) ^ 3 * (2 : ℝ) * (1 + 0) + Real.sqrt 2 * 1) /
      ntkMarginGammaStar 2 1 (1 / 2) 1 0 0 0 0) *
      Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4))) ≤ Real.sqrt H := by
    rw [hgammaStar_val, hsqrtH_val]
    have hlog4 : Real.log ((1 : ℝ) / (1 / 4)) < 2 := by
      rw [show (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith
    have hsq_log4 : Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4))) < 2 := by
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h1 : 4 * ((2 * (1 : ℝ) ^ 3 * (2 : ℝ) * (1 + 0) + Real.sqrt 2 * 1) / (17 / 32)) < 48 := by
      linarith [sqrt_two_lt_three_halves]
    exact (mul_le_mul h1.le hsq_log4.le (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  have hH_cor : 256 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 * B₂ *
      (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 ≤ Real.sqrt H := by
    rw [hsqrtH_val]
    have hsq6_sq2 : Real.sqrt ((2 : ℝ) * (3 : ℝ)) * B₂ < 4 := by
      dsimp only [B₂]; rw [add_zero, mul_one, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 * 3)]
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlin : 3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (4 * g₀K + B₂) + 1 < 1500 := by
      have : 3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (4 * g₀K + B₂) + 1 ≤
          3 * 2 * (1 : ℝ) ^ 2 * (4 * g₀K + B₂) + 1 := by gcongr
      linarith
    have hg_sq : g₀K ^ 2 < 3600 := (pow_lt_pow_left₀ hg₀K_lt hg₀K_pos.le (by decide)).trans_eq
      (by norm_num)
    calc 256 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 * B₂ *
          (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2
        = (256 * (3 : ℝ) * (Real.sqrt ((2 : ℝ) * (3 : ℝ)) * B₂) * (1 : ℝ) ^ 3) *
            (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (4 * g₀K + B₂) + 1) * g₀K ^ 2 := by ring
      _ ≤ (256 * (3 : ℝ) * 4 * (1 : ℝ) ^ 3) * 1500 * 3600 := by gcongr
      _ ≤ 10 ^ 11 := by norm_num
  have hη_cor : η ≤ min 1 (min (rhoFactor H 2 3 1 (4 * g₀K + B₂))⁻¹
      (4 * BΦ ^ 2 / (γ ^ 2 * Real.log (1 + Real.exp BΦ)))) := by
    refine le_min (by norm_num [η]) (le_min ?_ ?_)
    · have hrho_lt : rhoFactor H 2 3 1 (4 * g₀K + B₂) < 10 ^ 10 := by
        rw [rhoFactor_def, alphaFactor_def]
        have h1 : 3 * Real.sqrt 2 * (1 : ℝ) ^ 3 * (4 * g₀K + B₂) + 2 * Real.sqrt 2 * 1 ≤ 1110 := by
          have hsq2 := sqrt_two_lt_three_halves.le
          have := show 3 * Real.sqrt 2 * (1 : ℝ) ^ 3 * (4 * g₀K + B₂) + 2 * Real.sqrt 2 * 1 ≤
            3 * (3 / 2) * (1 : ℝ) ^ 3 * 245 + 2 * (3 / 2) * 1 by gcongr
          linarith
        have h2 : 3 * (3 : ℝ) * Real.sqrt 3 * (1 : ℝ) ^ 2 ≤ 18 := by linarith
        have ha_lt : 3 * (3 : ℝ) * Real.sqrt 3 * (1 : ℝ) ^ 2 *
            (3 * Real.sqrt 2 * (1 : ℝ) ^ 3 * (4 * g₀K + B₂) + 2 * Real.sqrt 2 * 1) < 20000 :=
          (mul_le_mul h2 h1 (by positivity) (by norm_num)).trans_lt (by norm_num)
        have hpref_lt : 2 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 / Real.sqrt H +
            (2 : ℝ) * (1 : ℝ) ^ 2 / 4 ≤ 1 := by
          rw [hsqrtH_val]
          have hdiv : 2 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 / 10 ^ 11 ≤
              2 * 3 * 3 * 1 ^ 3 / 10 ^ 11 := by gcongr
          linarith
        calc (2 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 / Real.sqrt H +
              (2 : ℝ) * (1 : ℝ) ^ 2 / 4) *
            (3 * (3 : ℝ) * Real.sqrt 3 * (1 : ℝ) ^ 2 *
              (3 * Real.sqrt 2 * (1 : ℝ) ^ 3 * (4 * g₀K + B₂) + 2 * Real.sqrt 2 * 1)) ^ 2
            ≤ 1 * 20000 ^ 2 := by gcongr
          _ < 10 ^ 10 := by norm_num
      have hrho_pos := rhoFactor_pos H (by decide : 0 < 2) (by decide : 0 < 3) le_rfl
        (show 0 ≤ 4 * g₀K + B₂ by linarith)
      rw [le_inv_comm₀ hη_pos hrho_pos, show η⁻¹ = 10 ^ 10 by dsimp only [η]; norm_num]
      exact hrho_lt.le
    · have hlog_lt6 : Real.log (1 + Real.exp BΦ) < 6 := by
        have h1 := Real.log_lt_log (by positivity) (by
          linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < BΦ)] :
          1 + Real.exp BΦ < 2 * Real.exp BΦ)
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
      have hlog_pos : 0 < Real.log (1 + Real.exp BΦ) := Real.log_pos (by linarith [Real.exp_pos BΦ])
      rw [le_div_iff₀ (by positivity), hγ_val]
      calc η * ((17 / 64 : ℝ) ^ 2 * Real.log (1 + Real.exp BΦ))
          ≤ (1 / 10 ^ 10 : ℝ) * ((17 / 64) ^ 2 * 6) := by dsimp only [η]; gcongr
        _ ≤ 4 * 2 ^ 2 := by norm_num
        _ ≤ 4 * BΦ ^ 2 := by gcongr
  have hBΦ_ge1 : 1 ≤ BΦ := by linarith
  have hgood : ENNReal.ofReal (1 - 2 * (1 / 4 : ℝ)) ≤ rademacherProductMeasure (Fin H)
      {α' | IsGoodInitialization S_data
        (firstPhaseInitMultiHead H 2 dict (1 / 2) α' 0) B₂ BΦ γ} := by
    have hpropo := (propo_good_init_dm1 (by decide : 0 < 1) hH_pos (by decide : 0 < 2) hdict S_data
      hS_ex (by simp : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ 0) le_rfl hRS_cast hδ
      hgammaStar_pos (by push_cast; exact hH_ntk)).2.2.2
    push_cast at hpropo
    rwa [max_eq_right hB₂_ge1, max_eq_right hBΦ_ge1] at hpropo
  have hpos_meas : 0 < rademacherProductMeasure (Fin H)
      {α' | IsGoodInitialization S_data
        (firstPhaseInitMultiHead H 2 dict (1 / 2) α' 0) B₂ BΦ γ} :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 2 * (1 / 4))) hgood
  obtain ⟨α, hα⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos_meas.ne'
  let θ₀ := firstPhaseInitMultiHead H 2 dict (1 / 2) α 0
  have hInit_ae : ∀ᵐ S ∂(Measure.pi fun _ : Fin 1 ↦ D), IsGoodInitialization S θ₀ B₂ BΦ γ := by
    filter_upwards [ae_pi_fin_one_eq_const (X, 1)] with S hS_eq
    have : S = S_data := hS_eq; rwa [this]
  have hγ_pos : 0 < γ := by rw [hγ_val]; norm_num
  have hH_cor' : 256 * ((3 : ℕ) : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) *
      1 ^ 3 * B₂ * (3 * Real.sqrt ((3 : ℕ) : ℝ) * 1 ^ 2 *
        (4 * (Real.sqrt 2 * (2 * BΦ + Real.log ((1 : ℕ) : ℝ)) / γ) + B₂) + 1) *
      (Real.sqrt 2 * (2 * BΦ + Real.log ((1 : ℕ) : ℝ)) / γ) ^ 2 ≤ Real.sqrt H := by
    dsimp only [g₀K] at hH_cor; push_cast; exact hH_cor
  obtain ⟨hH_propo, hH256_cor, _⟩ := propo_init_to_real_of_cor_head_cond (H := H) (T := 2)
    (by decide : 0 < 3) (by decide : 0 < 1) (le_refl (1 : ℝ)) hB₂_ge1 hBΦ_ge1 hγ_pos hH_cor'
  rw [Nat.cast_one, one_div_one] at hH_propo
  obtain ⟨θ, _, hemp_θ, hdist_θ, hhead_θ⟩ := propo_init_to_real_witness (by decide : 0 < 1)
    (by decide : 0 < 2) (by decide : 0 < 3) hH_pos hS_bnd hα zero_lt_one le_rfl hH_propo
  rw [one_div_one, Real.log_one, add_zero, ← mul_div_assoc] at hdist_θ hhead_θ
  have hdist_eq : ‖θ - θ₀‖ = g₀K := by dsimp only [g₀K]; rw [Real.log_one, add_zero]; exact hdist_θ
  have hhead_le : maxHeadNorm θ ≤ B₂ + g₀K := by
    dsimp only [g₀K]; rw [Real.log_one, add_zero]; exact hhead_θ
  have hnorm_pos : 0 < ‖θ - θ₀‖ := by rw [hdist_eq]; exact hg₀K_pos
  have h3B_G : 3 * ‖θ - θ₀‖ + maxHeadNorm θ ≤ 4 * g₀K + B₂ := by linarith
  have hH256_θ : 256 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 *
      (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) *
      ‖θ - θ₀‖ ^ 2 ≤ Real.sqrt H := by
    push_cast at hH256_cor; rw [Real.log_one, add_zero] at hH256_cor
    refine le_trans ?_ hH256_cor
    have hg₀K_eq : g₀K = Real.sqrt 2 * (2 * BΦ) / γ := by
      dsimp only [g₀K]; rw [Real.log_one, add_zero]
    gcongr
    · linarith
    · rw [hdist_eq, hg₀K_eq]
  have hH36_θ : 36 * (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 *
      (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) *
      ‖θ - θ₀‖ ^ 2 ≤ Real.sqrt H := by
    have : 0 ≤ (3 : ℝ) * Real.sqrt ((2 : ℝ) * (3 : ℝ)) * (1 : ℝ) ^ 3 *
        (3 * Real.sqrt 3 * (1 : ℝ) ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) * ‖θ - θ₀‖ ^ 2 := by
      have := maxHeadNorm_nonneg θ; positivity
    linarith [hH256_θ]
  have hBΦ2_nn : 0 ≤ 2 * BΦ / γ := div_nonneg (by linarith) hγ_pos.le
  have hg₀K_sq_ge : (2 * BΦ / γ) ^ 2 ≤ g₀K ^ 2 := by
    refine pow_le_pow_left₀ hBΦ2_nn ?_ 2
    dsimp only [g₀K]; rw [Real.log_one, add_zero]
    exact (le_mul_of_one_le_left hBΦ2_nn
      (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))).trans_eq (by ring)
  obtain ⟨hη1, _, _, hη_log⟩ := step_size_bounds_of_goodInit (by decide : 0 < 2)
    (by decide : 0 < 3) (le_refl (1 : ℝ)) hB₂_ge1 hBΦ_ge1 hγ_pos hg₀K_sq_ge hg₀K_pos.le
    hη_pos hη_cor
  have hη_rho_θ : η ≤ (rhoSmooth 1 θ₀ θ)⁻¹ := by
    rw [rhoSmooth_def]
    have hmθ : 0 ≤ 3 * ‖θ - θ₀‖ + maxHeadNorm θ := by
      have := maxHeadNorm_nonneg θ; positivity
    have hmono := rhoFactor_mono H 2 3 (R := 1) zero_le_one hmθ h3B_G
    have hrho_pos := rhoFactor_pos H (by decide : 0 < 2) (by decide : 0 < 3) (le_refl (1 : ℝ)) hmθ
    have hrho_pos2 := rhoFactor_pos H (by decide : 0 < 2) (by decide : 0 < 3) (le_refl (1 : ℝ))
      (by linarith : 0 ≤ 4 * g₀K + B₂)
    exact (le_inv_comm₀ hη_pos hrho_pos).mpr (hmono.trans ((le_inv_comm₀ hη_pos hrho_pos2).mp
      (le_trans (le_trans hη_cor (min_le_right _ _)) (min_le_left _ _))))
  have hη_loss_θ : η * (1 : ℝ) * empiricalRisk S_data θ ≤ ‖θ - θ₀‖ ^ 2 := by
    rw [hdist_eq]
    calc η * (1 : ℝ) * empiricalRisk S_data θ ≤ η * 1 * 1 := by gcongr
      _ ≤ g₀K ^ 2 := by linarith
  have hη_init_θ : η * empiricalRisk S_data θ₀ ≤ ‖θ - θ₀‖ ^ 2 := by
    rw [hdist_eq]
    exact (mul_le_mul_of_nonneg_left (empiricalRisk_le_log_add_exp_of_goodInit (by decide : 0 < 1)
      hS_bnd hα) hη_pos.le).trans hη_log
  have hη_train : η ≤ min 1 (min (rhoSmooth 1 θ₀ θ)⁻¹
      (min (‖θ - θ₀‖ ^ 2 / ((1 : ℝ) * empiricalRisk S_data θ))
        (‖θ - θ₀‖ ^ 2 / empiricalRisk S_data θ₀))) :=
    le_min hη1 (le_min hη_rho_θ (le_min
      ((le_div_iff₀ (mul_pos one_pos (empiricalRisk_pos (by decide : 0 < 1) S_data θ))).mpr
        (by linarith))
      ((le_div_iff₀ (empiricalRisk_pos (by decide : 0 < 1) S_data θ₀)).mpr hη_init_θ)))
  have hη_loss_ae : ∀ᵐ S ∂(Measure.pi fun _ : Fin 1 ↦ D),
      η * (1 : ℝ) * empiricalRisk S θ ≤ ‖θ - θ₀‖ ^ 2 ∧
      η * empiricalRisk S θ₀ ≤ ‖θ - θ₀‖ ^ 2 := by
    filter_upwards [ae_pi_fin_one_eq_const (X, 1)] with S hS_eq
    have : S = S_data := hS_eq; rw [this]; exact ⟨hη_loss_θ, hη_init_θ⟩
  refine ⟨hH_pos, hη_pos, hdict, hS_ex, hS_bnd, hD_bnd, hRS, hδ, hB₂_ge1, hgammaStar_pos,
    hH_ntk, hH_cor, hη_cor, α, θ, hgood, hα, hInit_ae, hnorm_pos, hH36_θ, hH256_θ, hη_train,
    le_min hη1 hη_rho_θ, hη_loss_ae⟩

end Papers.arxiv_2310_12680
