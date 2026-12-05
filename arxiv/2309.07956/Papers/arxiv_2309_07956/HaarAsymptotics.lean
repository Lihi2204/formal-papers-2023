module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2309_07956.HaarPurity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Thermodynamic Asymptotics of Haar-Averaged Twisted Purity

This module formalizes the thermodynamic asymptotic analysis of the Haar-averaged twisted purity
$\langle \omega_k \rangle$ from Appendix E (Eqs. (53)–(58), lines 674–697) of
*Classifying fermionic states via many-body correlation measures* (`arXiv:2309.07956v1`).
All results are proved under standard Lean axioms.

## Main declarations

* `stirlingLambda`, `binaryNegEntropy`, `strictAntiOn_binaryNegEntropy`:
  $\Lambda(x) = x \log x$ and $s(x) = \Lambda(x) + \Lambda(1 - x)$, with strict decrease on
  $(0, 1/2]$.
* `stirling_factorial_pair_div_isEquivalent`, `tendsto_inv_mul_log_factorial_pair_div`,
  `tendsto_factorial_pair_div_div_exp_atTop`, `tendsto_factorial_pair_ratio_mul_exp_zero`:
  Stirling asymptotic for $k!(l-k)! / (n!(l-n)!)$ and exponential suppression of the second
  contraction relative to the first (Eq. (53)).
* `haarPurityRate`, `haarKappaAux`, `haarKappaStar`, `haarGaussianA`, `haarGaussianB`,
  `haarGaussianC`: rate function, saddle point $\varkappa_* = \frac{1}{2}(1 - \kappa)$, and
  Gaussian parameters $a, b, c$ (Eqs. (54)–(58)), together with first- and second-derivative
  verification at $\varkappa_*$.
* `tendsto_log_haarAvgTwistedPurity_div`, `tendsto_haarAvgTwistedPurity_div_gaussian`:
  thermodynamic log-rate limit (Eq. (54)) and local Gaussian asymptotic around
  $\varkappa_* l$ (Eq. (55)).

The dilute small-$k$ Poisson limit and generating-function comparison (Eqs. (59)–(60)) are
formalized in `HaarDiluteAsymptotics`.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators Topology Asymptotics

/-! ### 1. Entropy rate and Stirling factorial-pair ratio (Eq. (53)) -/

section EntropyAndSuppression

/-- The Stirling entropy kernel $\Lambda(x) = x \log x$ (Eq. (53)). -/
noncomputable def stirlingLambda (x : ℝ) : ℝ := x * Real.log x

theorem stirlingLambda_def : stirlingLambda = fun x ↦ x * Real.log x := by rfl

@[simp] theorem stirlingLambda_apply (x : ℝ) : stirlingLambda x = x * Real.log x := by rfl

theorem stirlingLambda_zero : stirlingLambda 0 = 0 := by simp

theorem stirlingLambda_one : stirlingLambda 1 = 0 := by simp

theorem hasDerivAt_stirlingLambda {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt stirlingLambda (Real.log x + 1) x := by
  have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  simp only [id_eq, one_mul, mul_inv_cancel₀ hx] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Negative binary entropy $s(x) = \Lambda(x) + \Lambda(1 - x)$ (Eq. (53)). -/
noncomputable def binaryNegEntropy (x : ℝ) : ℝ :=
  stirlingLambda x + stirlingLambda (1 - x)

theorem binaryNegEntropy_def :
    binaryNegEntropy = fun x ↦ stirlingLambda x + stirlingLambda (1 - x) := by rfl

@[simp] theorem binaryNegEntropy_apply (x : ℝ) :
    binaryNegEntropy x = stirlingLambda x + stirlingLambda (1 - x) := by rfl

theorem binaryNegEntropy_eq_neg_binEntropy (x : ℝ) :
    binaryNegEntropy x = -Real.binEntropy x := by
  rw [binaryNegEntropy_apply, stirlingLambda_apply, stirlingLambda_apply,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]; ring

theorem binaryNegEntropy_one_sub (x : ℝ) :
    binaryNegEntropy (1 - x) = binaryNegEntropy x := by
  rw [binaryNegEntropy_apply, binaryNegEntropy_apply, sub_sub_cancel, add_comm]

theorem continuous_binaryNegEntropy : Continuous binaryNegEntropy := by
  simp_rw [funext binaryNegEntropy_eq_neg_binEntropy]
  exact Real.binEntropy_continuous.neg

/-- $s(x)$ is strictly decreasing on $(0, 1/2]$ (line 679). -/
theorem strictAntiOn_binaryNegEntropy :
    StrictAntiOn binaryNegEntropy (Set.Ioc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [binaryNegEntropy_eq_neg_binEntropy, binaryNegEntropy_eq_neg_binEntropy, neg_lt_neg_iff]
  exact Real.binEntropy_strictMonoOn ⟨hx.1.le, by simpa using hx.2⟩
    ⟨hy.1.le, by simpa using hy.2⟩ hxy

theorem binaryNegEntropy_lt_of_lt {κ ρ : ℝ} (hκ : 0 < κ) (hκρ : κ < ρ) (hρ : ρ ≤ 1 / 2) :
    binaryNegEntropy ρ < binaryNegEntropy κ :=
  strictAntiOn_binaryNegEntropy ⟨hκ, (hκρ.trans_le hρ).le⟩ ⟨hκ.trans hκρ, hρ⟩ hκρ

theorem binaryNegEntropy_lt_of_lt_min {κ ρ : ℝ} (hκ : 0 < κ) (hκρ : κ < ρ)
    (hκ1ρ : κ < 1 - ρ) : binaryNegEntropy ρ < binaryNegEntropy κ := by
  by_cases hρ : ρ ≤ 1 / 2
  · exact binaryNegEntropy_lt_of_lt hκ hκρ hρ
  · rw [← binaryNegEntropy_one_sub ρ]
    exact binaryNegEntropy_lt_of_lt hκ hκ1ρ (by linarith)

private lemma choose_cast_eq_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at h; field_simp; linarith

private lemma cast_sub_div {l a : ℕ} (hal : a ≤ l) (hl : 0 < l) :
    ((l - a : ℕ) : ℝ) / (l : ℝ) = 1 - (a : ℝ) / (l : ℝ) := by
  rw [Nat.cast_sub hal, sub_div, div_self (Nat.cast_pos.mpr hl).ne']

private lemma tendsto_nat_of_div_tendsto_pos {l a : ℕ → ℕ} {α : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (ha : Filter.Tendsto (fun m ↦ (a m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 α))
    (hα : 0 < α) : Filter.Tendsto a Filter.atTop Filter.atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine (Filter.Tendsto.pos_mul_atTop hα ha (tendsto_natCast_atTop_atTop.comp hl)).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with m hm
  exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'

private lemma eventually_lt_and_sub_tendsto {l a : ℕ → ℕ} {α : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (ha : Filter.Tendsto (fun m ↦ (a m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 α)) (hα1 : α < 1) :
    (∀ᶠ m in Filter.atTop, a m < l m) ∧
      Filter.Tendsto (fun m ↦ l m - a m) Filter.atTop Filter.atTop := by
  have hev : ∀ᶠ m in Filter.atTop, a m < l m := by
    filter_upwards [hl.eventually_gt_atTop 0, ha.eventually (Iio_mem_nhds hα1)] with m hm hlt
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hm)).mp hlt
  have hsub : Filter.Tendsto (fun m ↦ ((l m - a m : ℕ) : ℝ) / (l m : ℝ))
      Filter.atTop (𝓝 (1 - α)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0, hev] with m hm hal
    exact (cast_sub_div hal.le hm).symm
  exact ⟨hev, tendsto_nat_of_div_tendsto_pos hl hsub (sub_pos.mpr hα1)⟩

private lemma stirling_factorial_eq {j : ℕ} (hj : 0 < j) :
    (j.factorial : ℝ) =
      Stirling.stirlingSeq j * Real.sqrt (2 * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hpos_st : 0 < Stirling.stirlingSeq j := by
    cases j with | zero => omega | succ j' => exact Stirling.stirlingSeq'_pos j'
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j)))
    (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hpos_st.ne' (by positivity),
    Real.log_sqrt (by positivity), Real.log_pow, Stirling.log_stirlingSeq_formula j]
  ring

private lemma stirling_pair_exact {l k : ℕ} (hk : 0 < k) (hkl : k < l) :
    ((k.factorial * (l - k).factorial : ℕ) : ℝ) =
      (Stirling.stirlingSeq k * Stirling.stirlingSeq (l - k)) * (2 * (l : ℝ)) *
        Real.sqrt (((k : ℝ) / (l : ℝ)) * (1 - (k : ℝ) / (l : ℝ))) *
        ((l : ℝ) / Real.exp 1) ^ l *
        Real.exp ((l : ℝ) * binaryNegEntropy ((k : ℝ) / (l : ℝ))) := by
  have hl : 0 < l := hk.trans hkl
  have hlk : 0 < l - k := by omega
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlkR : (0 : ℝ) < ((l - k : ℕ) : ℝ) := Nat.cast_pos.mpr hlk
  have h1x : 1 - (k : ℝ) / (l : ℝ) = ((l - k : ℕ) : ℝ) / (l : ℝ) := (cast_sub_div hkl.le hl).symm
  have hsum : (k : ℝ) + ((l - k : ℕ) : ℝ) = (l : ℝ) := by rw [Nat.cast_sub hkl.le]; ring
  have hpow : ((k : ℝ) / Real.exp 1) ^ k * (((l - k : ℕ) : ℝ) / Real.exp 1) ^ (l - k) =
      ((l : ℝ) / Real.exp 1) ^ l *
        Real.exp ((l : ℝ) * binaryNegEntropy ((k : ℝ) / (l : ℝ))) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp,
      Real.log_div hkR.ne' (Real.exp_pos 1).ne',
      Real.log_div hlkR.ne' (Real.exp_pos 1).ne',
      Real.log_div hlR.ne' (Real.exp_pos 1).ne', Real.log_exp,
      binaryNegEntropy_apply, stirlingLambda_apply, stirlingLambda_apply, h1x,
      Real.log_div hkR.ne' hlR.ne', Real.log_div hlkR.ne' hlR.ne']
    have hmul1 : (l : ℝ) * ((k : ℝ) / (l : ℝ)) = (k : ℝ) := mul_div_cancel₀ _ hlR.ne'
    have hmul2 : (l : ℝ) * (((l - k : ℕ) : ℝ) / (l : ℝ)) = ((l - k : ℕ) : ℝ) :=
      mul_div_cancel₀ _ hlR.ne'
    linear_combination Real.log (l : ℝ) * hsum +
      (Real.log (k : ℝ) - Real.log (l : ℝ)) * hmul1.symm +
      (Real.log ((l - k : ℕ) : ℝ) - Real.log (l : ℝ)) * hmul2.symm - hsum
  have hsqrt : Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((l - k : ℕ) : ℝ)) =
      2 * (l : ℝ) * Real.sqrt (((k : ℝ) / (l : ℝ)) * (1 - (k : ℝ) / (l : ℝ))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [h1x, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [hlR.ne']
  push_cast; rw [stirling_factorial_eq hk, stirling_factorial_eq hlk]
  calc _ = (Stirling.stirlingSeq k * Stirling.stirlingSeq (l - k)) *
          (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((l - k : ℕ) : ℝ))) *
          (((k : ℝ) / Real.exp 1) ^ k * (((l - k : ℕ) : ℝ) / Real.exp 1) ^ (l - k)) := by ring
    _ = _ := by rw [hsqrt, hpow]; ring

/-- Exact Stirling asymptotic for the factorial ratio $k!(l-k)! / (n!(l-n)!)$ (Eq. (53)). -/
theorem stirling_factorial_pair_div_isEquivalent {l n k : ℕ → ℕ} {ρ κ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (fun m ↦ ((k m).factorial * (l m - k m).factorial : ℝ) /
        ((n m).factorial * (l m - n m).factorial : ℝ)) ~[Filter.atTop]
      fun m ↦ Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ))) *
        Real.exp ((l m : ℝ) * (binaryNegEntropy ((k m : ℝ) / (l m : ℝ)) -
          binaryNegEntropy ((n m : ℝ) / (l m : ℝ)))) := by
  have hk_top := tendsto_nat_of_div_tendsto_pos hl hk hκ0
  have hn_top := tendsto_nat_of_div_tendsto_pos hl hn hρ0
  obtain ⟨hkl_ev, hlk_top⟩ := eventually_lt_and_sub_tendsto hl hk hκ1
  obtain ⟨hnl_ev, hln_top⟩ := eventually_lt_and_sub_tendsto hl hn hρ1
  have hκp : 0 < κ * (1 - κ) := mul_pos hκ0 (sub_pos.mpr hκ1)
  have hρp : 0 < ρ * (1 - ρ) := mul_pos hρ0 (sub_pos.mpr hρ1)
  have hden_ne : ∀ m, Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ))) *
      Real.exp ((l m : ℝ) * (binaryNegEntropy ((k m : ℝ) / (l m : ℝ)) -
        binaryNegEntropy ((n m : ℝ) / (l m : ℝ)))) ≠ 0 :=
    fun m ↦ (mul_pos (Real.sqrt_pos.mpr (div_pos hκp hρp)) (Real.exp_pos _)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall hden_ne)]
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Filter.Tendsto
      (fun m ↦ Stirling.stirlingSeq (k m) * Stirling.stirlingSeq (l m - k m) /
        (Stirling.stirlingSeq (n m) * Stirling.stirlingSeq (l m - n m))) Filter.atTop (𝓝 1) := by
    have h := ((hs.comp hk_top).mul (hs.comp hlk_top)).div
      ((hs.comp hn_top).mul (hs.comp hln_top)) (mul_ne_zero hsqpi hsqpi)
    rwa [div_self (mul_ne_zero hsqpi hsqpi)] at h
  have hsq : Filter.Tendsto
      (fun m ↦ Real.sqrt (((k m : ℝ) / (l m : ℝ)) * (1 - (k m : ℝ) / (l m : ℝ))) /
        Real.sqrt (((n m : ℝ) / (l m : ℝ)) * (1 - (n m : ℝ) / (l m : ℝ))) /
        Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ)))) Filter.atTop (𝓝 1) := by
    have hlim := ((hk.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hk)).sqrt.div
      (hn.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hn)).sqrt
      (Real.sqrt_pos.mpr hρp).ne').div_const (Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ))))
    rw [Real.sqrt_div hκp.le, div_self (div_pos (Real.sqrt_pos.mpr hκp)
      (Real.sqrt_pos.mpr hρp)).ne'] at hlim
    exact hlim.congr fun m ↦ by change Real.sqrt _ / Real.sqrt _ / _ = _; rw [Real.sqrt_div hκp.le]
  have hprod := hst.mul hsq
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0, hk_top.eventually_gt_atTop 0,
    hn_top.eventually_gt_atTop 0, hkl_ev, hnl_ev] with m hm hkm hnm hkl hnl
  have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
  have hsn : Stirling.stirlingSeq (n m) ≠ 0 := by
    cases h : n m with | zero => omega | succ j => exact (Stirling.stirlingSeq'_pos j).ne'
  have hsln : Stirling.stirlingSeq (l m - n m) ≠ 0 := by
    cases h : l m - n m with | zero => omega | succ j => exact (Stirling.stirlingSeq'_pos j).ne'
  have hsqn : Real.sqrt (((n m : ℝ) / (l m : ℝ)) * (1 - (n m : ℝ) / (l m : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (div_pos (Nat.cast_pos.mpr hnm) hmR)
      (sub_pos.mpr ((div_lt_one hmR).mpr (Nat.cast_lt.mpr hnl))))).ne'
  dsimp only [Pi.div_apply]
  have h1c : ((k m).factorial : ℝ) * ((l m - k m).factorial : ℝ) =
      (((k m).factorial * (l m - k m).factorial : ℕ) : ℝ) := by push_cast; rfl
  have h2c : ((n m).factorial : ℝ) * ((l m - n m).factorial : ℝ) =
      (((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) := by push_cast; rfl
  rw [h1c, h2c, stirling_pair_exact hkm hkl, stirling_pair_exact hnm hnl,
    show Real.exp ((l m : ℝ) * (binaryNegEntropy ((k m : ℝ) / (l m : ℝ)) -
        binaryNegEntropy ((n m : ℝ) / (l m : ℝ)))) =
      Real.exp ((l m : ℝ) * binaryNegEntropy ((k m : ℝ) / (l m : ℝ))) /
        Real.exp ((l m : ℝ) * binaryNegEntropy ((n m : ℝ) / (l m : ℝ))) by
      rw [mul_sub, Real.exp_sub]]
  field_simp [hsn, hsln, hsqn, (Real.sqrt_pos.mpr (div_pos hκp hρp)).ne',
    (pow_pos (div_pos hmR (Real.exp_pos 1)) (l m)).ne', hmR.ne']

/-- Log-rate form of Eq. (53):
$\frac{1}{l} \log \frac{k!(l-k)!}{n!(l-n)!} \to s(\varkappa) - s(\rho)$. -/
theorem tendsto_inv_mul_log_factorial_pair_div {l n k : ℕ → ℕ} {ρ κ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ (1 / (l m : ℝ)) *
        Real.log (((k m).factorial * (l m - k m).factorial : ℝ) /
          ((n m).factorial * (l m - n m).factorial : ℝ)))
      Filter.atTop (𝓝 (binaryNegEntropy κ - binaryNegEntropy ρ)) := by
  have heq := stirling_factorial_pair_div_isEquivalent hl hk hn hκ0 hκ1 hρ0 hρ1
  have hsq_pos : 0 < Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hκ0 (sub_pos.mpr hκ1)) (mul_pos hρ0 (sub_pos.mpr hρ1)))
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall fun m ↦ (mul_pos hsq_pos (Real.exp_pos _)).ne')] at heq
  have hlog_div : Filter.Tendsto
      (fun m ↦ (1 / (l m : ℝ)) *
        Real.log ((((k m).factorial * (l m - k m).factorial : ℝ) /
            ((n m).factorial * (l m - n m).factorial : ℝ)) /
          (Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ))) *
            Real.exp ((l m : ℝ) * (binaryNegEntropy ((k m : ℝ) / (l m : ℝ)) -
              binaryNegEntropy ((n m : ℝ) / (l m : ℝ)))))))
      Filter.atTop (𝓝 0) := by
    simpa [Real.log_one, one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hl)).mul
        ((Real.continuousAt_log one_ne_zero).tendsto.comp heq)
  have hconst : Filter.Tendsto
      (fun m ↦ (1 / (l m : ℝ)) * Real.log (Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ)))))
      Filter.atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hl)).mul_const
        (Real.log (Real.sqrt (κ * (1 - κ) / (ρ * (1 - ρ)))))
  have hent := (continuous_binaryNegEntropy.continuousAt.tendsto.comp hk).sub
    (continuous_binaryNegEntropy.continuousAt.tendsto.comp hn)
  have hsum := (hlog_div.add hconst).add hent
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with m hm
  have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
  have hnum_pos : (0 : ℝ) < ((k m).factorial * (l m - k m).factorial : ℝ) /
      ((n m).factorial * (l m - n m).factorial : ℝ) := by positivity
  dsimp only [Function.comp_apply]
  rw [Real.log_div hnum_pos.ne' (mul_pos hsq_pos (Real.exp_pos _)).ne',
    Real.log_mul hsq_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hmR.ne']; ring

/-- Exponential dominance of Term 1 over Term 2 (Eq. (53)): for any
$\delta < s(\varkappa) - s(\rho)$, $(k!(l-k)! / (n!(l-n)!)) / e^{l \delta} \to \infty$. -/
theorem tendsto_factorial_pair_div_div_exp_atTop {l n k : ℕ → ℕ} {ρ κ δ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκρ : κ < ρ) (hκ1ρ : κ < 1 - ρ) (hρ1 : ρ < 1)
    (hδ : δ < binaryNegEntropy κ - binaryNegEntropy ρ) :
    Filter.Tendsto
      (fun m ↦ (((k m).factorial * (l m - k m).factorial : ℝ) /
        ((n m).factorial * (l m - n m).factorial : ℝ)) / Real.exp ((l m : ℝ) * δ))
      Filter.atTop Filter.atTop := by
  have hrate := tendsto_inv_mul_log_factorial_pair_div hl hk hn hκ0 (by linarith)
    (hκ0.trans hκρ) hρ1
  let ε : ℝ := (binaryNegEntropy κ - binaryNegEntropy ρ - δ) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hlt_ent : δ + ε < binaryNegEntropy κ - binaryNegEntropy ρ := by
    dsimp only [ε]; linarith
  refine Filter.tendsto_atTop_mono' _ ?_
    (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp hl).atTop_mul_const hε))
  filter_upwards [hl.eventually_gt_atTop 0,
    hrate.eventually (Ioi_mem_nhds hlt_ent)] with m hm hgt
  have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
  have hnum_pos : (0 : ℝ) < ((k m).factorial * (l m - k m).factorial : ℝ) /
      ((n m).factorial * (l m - n m).factorial : ℝ) := by positivity
  have hmul : (l m : ℝ) * (δ + ε) <
      Real.log (((k m).factorial * (l m - k m).factorial : ℝ) /
        ((n m).factorial * (l m - n m).factorial : ℝ)) := by
    have h := mul_lt_mul_of_pos_left hgt hmR
    rwa [← mul_assoc, mul_one_div_cancel hmR.ne', one_mul] at h
  have hexp_lt := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log hnum_pos] at hexp_lt
  dsimp only [Function.comp_apply]
  rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add,
    show (l m : ℝ) * ε + (l m : ℝ) * δ = (l m : ℝ) * (δ + ε) by ring]
  exact hexp_lt.le

/-- Exponential suppression of the second contraction relative to the first (Eq. (53)):
for any $\delta < s(\varkappa) - s(\rho)$, $(n!(l-n)! / (k!(l-k)!)) e^{l\delta} \to 0$. -/
theorem tendsto_factorial_pair_ratio_mul_exp_zero {l n k : ℕ → ℕ} {ρ κ δ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκρ : κ < ρ) (hκ1ρ : κ < 1 - ρ) (hρ1 : ρ < 1)
    (hδ : δ < binaryNegEntropy κ - binaryNegEntropy ρ) :
    Filter.Tendsto
      (fun m ↦ (((n m).factorial * (l m - n m).factorial : ℝ) /
        ((k m).factorial * (l m - k m).factorial : ℝ)) * Real.exp ((l m : ℝ) * δ))
      Filter.atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp
    (tendsto_factorial_pair_div_div_exp_atTop hl hk hn hκ0 hκρ hκ1ρ hρ1 hδ)).congr' ?_
  filter_upwards with m; dsimp only [Function.comp_apply]; field_simp

end EntropyAndSuppression

/-! ### 2. Saddle-point rate function and Gaussian parameters (Eqs. (54)–(58)) -/

section SaddlePointParameters

/-- Thermodynamic exponential rate function for $\langle \omega_k \rangle$ (Eq. (54)). -/
noncomputable def haarPurityRate (ρ κ : ℝ) : ℝ :=
  stirlingLambda ρ + stirlingLambda (1 - ρ) + stirlingLambda (1 - κ) -
    stirlingLambda (ρ - κ) - stirlingLambda κ - stirlingLambda (1 - ρ - κ)

theorem haarPurityRate_def : haarPurityRate = fun ρ κ ↦
    stirlingLambda ρ + stirlingLambda (1 - ρ) + stirlingLambda (1 - κ) -
      stirlingLambda (ρ - κ) - stirlingLambda κ - stirlingLambda (1 - ρ - κ) := by rfl

@[simp] theorem haarPurityRate_apply (ρ κ : ℝ) : haarPurityRate ρ κ =
    stirlingLambda ρ + stirlingLambda (1 - ρ) + stirlingLambda (1 - κ) -
      stirlingLambda (ρ - κ) - stirlingLambda κ - stirlingLambda (1 - ρ - κ) := by rfl

/-- Auxiliary saddle parameter $\kappa = \sqrt{1 - 2\rho(1-\rho)}$ (Eq. (56)). -/
noncomputable def haarKappaAux (ρ : ℝ) : ℝ := Real.sqrt (1 - 2 * ρ * (1 - ρ))

theorem haarKappaAux_def : haarKappaAux = fun ρ ↦ Real.sqrt (1 - 2 * ρ * (1 - ρ)) := by rfl

@[simp] theorem haarKappaAux_apply (ρ : ℝ) :
    haarKappaAux ρ = Real.sqrt (1 - 2 * ρ * (1 - ρ)) := by rfl

/-- Dominating saddle ratio $\varkappa_* = \frac{1}{2}(1 - \kappa)$ (Eq. (56)). -/
noncomputable def haarKappaStar (ρ : ℝ) : ℝ := (1 - haarKappaAux ρ) / 2

theorem haarKappaStar_def : haarKappaStar = fun ρ ↦ (1 - haarKappaAux ρ) / 2 := by rfl

@[simp] theorem haarKappaStar_apply (ρ : ℝ) :
    haarKappaStar ρ = (1 - haarKappaAux ρ) / 2 := by rfl

/-- Gaussian amplitude prefactor $a(\rho, l) = \frac{1}{\sqrt{\pi l}}
\sqrt{\frac{1+\kappa}{1-\kappa}}$ (Eq. (57)). -/
noncomputable def haarGaussianA (ρ : ℝ) (l : ℕ) : ℝ :=
  (1 / Real.sqrt (Real.pi * (l : ℝ))) *
    Real.sqrt ((1 + haarKappaAux ρ) / (1 - haarKappaAux ρ))

theorem haarGaussianA_def : haarGaussianA = fun (ρ : ℝ) (l : ℕ) ↦
    (1 / Real.sqrt (Real.pi * (l : ℝ))) *
      Real.sqrt ((1 + haarKappaAux ρ) / (1 - haarKappaAux ρ)) := by rfl

@[simp] theorem haarGaussianA_apply (ρ : ℝ) (l : ℕ) : haarGaussianA ρ l =
    (1 / Real.sqrt (Real.pi * (l : ℝ))) *
      Real.sqrt ((1 + haarKappaAux ρ) / (1 - haarKappaAux ρ)) := by rfl

/-- Gaussian peak rate $b(\rho)$ at $\varkappa_*$ (Eq. (58)). -/
noncomputable def haarGaussianB (ρ : ℝ) : ℝ :=
  stirlingLambda (1 - ρ) + stirlingLambda ρ + (1 / 2) * stirlingLambda (1 + haarKappaAux ρ) -
    (1 / 2) * stirlingLambda (1 - haarKappaAux ρ) -
    (1 / 2) * stirlingLambda (haarKappaAux ρ - 2 * ρ + 1) -
    (1 / 2) * stirlingLambda (haarKappaAux ρ + 2 * ρ - 1)

theorem haarGaussianB_def : haarGaussianB = fun ρ ↦
    stirlingLambda (1 - ρ) + stirlingLambda ρ + (1 / 2) * stirlingLambda (1 + haarKappaAux ρ) -
      (1 / 2) * stirlingLambda (1 - haarKappaAux ρ) -
      (1 / 2) * stirlingLambda (haarKappaAux ρ - 2 * ρ + 1) -
      (1 / 2) * stirlingLambda (haarKappaAux ρ + 2 * ρ - 1) := by rfl

@[simp] theorem haarGaussianB_apply (ρ : ℝ) : haarGaussianB ρ =
    stirlingLambda (1 - ρ) + stirlingLambda ρ + (1 / 2) * stirlingLambda (1 + haarKappaAux ρ) -
      (1 / 2) * stirlingLambda (1 - haarKappaAux ρ) -
      (1 / 2) * stirlingLambda (haarKappaAux ρ - 2 * ρ + 1) -
      (1 / 2) * stirlingLambda (haarKappaAux ρ + 2 * ρ - 1) := by rfl

/-- Gaussian curvature $c(\rho) = \frac{2\kappa}{\rho(1-\rho)}$ (Eq. (57)). -/
noncomputable def haarGaussianC (ρ : ℝ) : ℝ := 2 * haarKappaAux ρ / (ρ * (1 - ρ))

theorem haarGaussianC_def :
    haarGaussianC = fun ρ ↦ 2 * haarKappaAux ρ / (ρ * (1 - ρ)) := by rfl

@[simp] theorem haarGaussianC_apply (ρ : ℝ) :
    haarGaussianC ρ = 2 * haarKappaAux ρ / (ρ * (1 - ρ)) := by rfl

theorem haarKappaAux_sq (ρ : ℝ) : haarKappaAux ρ ^ 2 = ρ ^ 2 + (1 - ρ) ^ 2 := by
  rw [haarKappaAux_apply, Real.sq_sqrt (by nlinarith [sq_nonneg (1 - 2 * ρ)])]; ring

theorem haarKappaAux_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < haarKappaAux ρ :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ρ, sq_nonneg (1 - ρ)])

theorem haarKappaAux_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : haarKappaAux ρ < 1 := by
  have hsq : haarKappaAux ρ ^ 2 < 1 ^ 2 := by
    rw [haarKappaAux_sq]; nlinarith [mul_pos hρ0 (sub_pos.mpr hρ1)]
  nlinarith [haarKappaAux_pos hρ0 hρ1]

theorem abs_one_sub_two_mul_lt_haarKappaAux {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    |1 - 2 * ρ| < haarKappaAux ρ := by
  have hsq : (1 - 2 * ρ) ^ 2 < haarKappaAux ρ ^ 2 := by
    rw [haarKappaAux_sq]; nlinarith [mul_pos hρ0 (sub_pos.mpr hρ1)]
  rw [← sq_abs] at hsq; nlinarith [abs_nonneg (1 - 2 * ρ), haarKappaAux_pos hρ0 hρ1]

theorem haarKappaStar_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < haarKappaStar ρ := by
  rw [haarKappaStar_apply]; linarith [haarKappaAux_lt_one hρ0 hρ1]

theorem haarKappaStar_lt_self {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : haarKappaStar ρ < ρ := by
  have h := (abs_lt.mp (abs_one_sub_two_mul_lt_haarKappaAux hρ0 hρ1)).2
  rw [haarKappaStar_apply]; linarith

theorem haarKappaStar_lt_one_sub {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    haarKappaStar ρ < 1 - ρ := by
  have h := (abs_lt.mp (abs_one_sub_two_mul_lt_haarKappaAux hρ0 hρ1)).1
  rw [haarKappaStar_apply]; linarith

/-- Quadratic saddle-point equation $2 \varkappa_* (1 - \varkappa_*) = \rho(1 - \rho)$ (Eq. (56)).
-/
theorem haarKappaStar_eq_saddle (ρ : ℝ) :
    2 * haarKappaStar ρ * (1 - haarKappaStar ρ) = ρ * (1 - ρ) := by
  have hnn : 0 ≤ 1 - 2 * ρ * (1 - ρ) := by nlinarith [sq_nonneg ρ, sq_nonneg (1 - ρ)]
  rw [haarKappaStar_apply, haarKappaAux_apply,
    show 2 * ((1 - Real.sqrt (1 - 2 * ρ * (1 - ρ))) / 2) *
      (1 - (1 - Real.sqrt (1 - 2 * ρ * (1 - ρ))) / 2) =
      (1 - Real.sqrt (1 - 2 * ρ * (1 - ρ)) ^ 2) / 2 by ring, Real.sq_sqrt hnn]; ring

theorem haarKappaStar_sub_mul_one_sub (ρ : ℝ) :
    (ρ - haarKappaStar ρ) * (1 - ρ - haarKappaStar ρ) =
      haarKappaStar ρ * (1 - haarKappaStar ρ) := by
  linarith [haarKappaStar_eq_saddle ρ]

theorem haarGaussianA_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {l : ℕ} (hl : 0 < l) :
    0 < haarGaussianA ρ l := by
  have hk0 := haarKappaAux_pos hρ0 hρ1; have hk1 := haarKappaAux_lt_one hρ0 hρ1
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  rw [haarGaussianA_apply]; positivity

theorem haarGaussianC_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < haarGaussianC ρ := by
  have hk0 := haarKappaAux_pos hρ0 hρ1; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [haarGaussianC_apply]; positivity

private lemma hasDerivAt_const_sub (c x : ℝ) : HasDerivAt (fun y : ℝ ↦ c - y) (-1) x := by
  have h := (hasDerivAt_const x c).sub (hasDerivAt_id x); rw [zero_sub] at h; exact h

/-- First derivative of $\kappa \mapsto R(\rho, \kappa)$ on $(0, \min(\rho, 1-\rho))$. -/
theorem hasDerivAt_haarPurityRate {ρ κ : ℝ} (hκ0 : 0 < κ) (hκρ : κ < ρ) (hκ1ρ : κ < 1 - ρ) :
    HasDerivAt (haarPurityRate ρ)
      (Real.log ((ρ - κ) * (1 - ρ - κ) / (κ * (1 - κ)))) κ := by
  have h1κ : 0 < 1 - κ := by linarith
  have hρκ : 0 < ρ - κ := sub_pos.mpr hκρ
  have h1ρκ : 0 < 1 - ρ - κ := sub_pos.mpr hκ1ρ
  have hsum := (((((hasDerivAt_const κ (stirlingLambda ρ + stirlingLambda (1 - ρ))).add
    ((hasDerivAt_stirlingLambda h1κ.ne').comp κ (hasDerivAt_const_sub 1 κ))).sub
    ((hasDerivAt_stirlingLambda hρκ.ne').comp κ (hasDerivAt_const_sub ρ κ))).sub
    (hasDerivAt_stirlingLambda hκ0.ne')).sub
    ((hasDerivAt_stirlingLambda h1ρκ.ne').comp κ (hasDerivAt_const_sub (1 - ρ) κ)))
  rw [show 0 + (Real.log (1 - κ) + 1) * -1 - (Real.log (ρ - κ) + 1) * -1 -
      (Real.log κ + 1) - (Real.log (1 - ρ - κ) + 1) * -1 =
      Real.log ((ρ - κ) * (1 - ρ - κ) / (κ * (1 - κ))) by
    rw [Real.log_div (mul_pos hρκ h1ρκ).ne' (mul_pos hκ0 h1κ).ne',
      Real.log_mul hρκ.ne' h1ρκ.ne', Real.log_mul hκ0.ne' h1κ.ne']; ring] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Vanishing of the first derivative at the saddle point $\varkappa_*$. -/
theorem deriv_haarPurityRate_kappaStar {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (haarPurityRate ρ) (haarKappaStar ρ) = 0 := by
  rw [(hasDerivAt_haarPurityRate (haarKappaStar_pos hρ0 hρ1) (haarKappaStar_lt_self hρ0 hρ1)
    (haarKappaStar_lt_one_sub hρ0 hρ1)).deriv, haarKappaStar_sub_mul_one_sub ρ,
    div_self (mul_pos (haarKappaStar_pos hρ0 hρ1)
      (by linarith [haarKappaStar_lt_one_sub hρ0 hρ1])).ne', Real.log_one]

/-- Second derivative of $\kappa \mapsto R(\rho, \kappa)$ on $(0, \min(\rho, 1-\rho))$. -/
theorem hasDerivAt_deriv_haarPurityRate {ρ κ : ℝ} (hκ0 : 0 < κ) (hκρ : κ < ρ)
    (hκ1ρ : κ < 1 - ρ) :
    HasDerivAt (deriv (haarPurityRate ρ))
      (1 / (1 - κ) - 1 / κ - 1 / (ρ - κ) - 1 / (1 - ρ - κ)) κ := by
  have h1κ : 0 < 1 - κ := by linarith
  have hρκ : 0 < ρ - κ := sub_pos.mpr hκρ
  have h1ρκ : 0 < 1 - ρ - κ := sub_pos.mpr hκ1ρ
  have hev : ∀ᶠ y in 𝓝 κ, deriv (haarPurityRate ρ) y =
      Real.log (ρ - y) + Real.log (1 - ρ - y) - Real.log y - Real.log (1 - y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hκ0, lt_min hκρ hκ1ρ⟩] with y hy
    have hyρ : y < ρ := lt_of_lt_of_le hy.2 (min_le_left _ _)
    have hy1ρ : y < 1 - ρ := lt_of_lt_of_le hy.2 (min_le_right _ _)
    have h1y : 0 < 1 - y := by linarith
    rw [(hasDerivAt_haarPurityRate hy.1 hyρ hy1ρ).deriv,
      Real.log_div (mul_pos (sub_pos.mpr hyρ) (sub_pos.mpr hy1ρ)).ne' (mul_pos hy.1 h1y).ne',
      Real.log_mul (sub_pos.mpr hyρ).ne' (sub_pos.mpr hy1ρ).ne',
      Real.log_mul hy.1.ne' h1y.ne']; ring
  have hsum := (((Real.hasDerivAt_log hρκ.ne').comp κ (hasDerivAt_const_sub ρ κ)).add
    ((Real.hasDerivAt_log h1ρκ.ne').comp κ (hasDerivAt_const_sub (1 - ρ) κ))).sub
    (Real.hasDerivAt_log hκ0.ne') |>.sub
    ((Real.hasDerivAt_log h1κ.ne').comp κ (hasDerivAt_const_sub 1 κ))
  rw [show (ρ - κ)⁻¹ * -1 + (1 - ρ - κ)⁻¹ * -1 - κ⁻¹ - (1 - κ)⁻¹ * -1 =
      1 / (1 - κ) - 1 / κ - 1 / (ρ - κ) - 1 / (1 - ρ - κ) by simp only [one_div]; ring] at hsum
  exact hsum.congr_of_eventuallyEq hev

/-- Exact second derivative at $\varkappa_*$: $R''(\varkappa_*) = -2c$ (Eq. (57)). -/
theorem deriv_deriv_haarPurityRate_kappaStar {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (deriv (haarPurityRate ρ)) (haarKappaStar ρ) = -2 * haarGaussianC ρ := by
  have hk0 := haarKappaStar_pos hρ0 hρ1
  have hkρ := haarKappaStar_lt_self hρ0 hρ1; have hk1ρ := haarKappaStar_lt_one_sub hρ0 hρ1
  rw [(hasDerivAt_deriv_haarPurityRate hk0 hkρ hk1ρ).deriv, haarGaussianC_apply]
  have h1k : 1 - haarKappaStar ρ ≠ 0 := by linarith
  have hrk : ρ - haarKappaStar ρ ≠ 0 := (sub_pos.mpr hkρ).ne'
  have h1rk : 1 - ρ - haarKappaStar ρ ≠ 0 := (sub_pos.mpr hk1ρ).ne'
  have hp1 : haarKappaStar ρ * (1 - haarKappaStar ρ) = ρ * (1 - ρ) / 2 := by
    linarith [haarKappaStar_eq_saddle ρ]
  have hp2 : (ρ - haarKappaStar ρ) * (1 - ρ - haarKappaStar ρ) = ρ * (1 - ρ) / 2 := by
    rw [haarKappaStar_sub_mul_one_sub ρ, hp1]
  have h2k : 2 * haarKappaStar ρ - 1 = -haarKappaAux ρ := by rw [haarKappaStar_apply]; ring
  have h12k : 1 - 2 * haarKappaStar ρ = haarKappaAux ρ := by rw [haarKappaStar_apply]; ring
  calc 1 / (1 - haarKappaStar ρ) - 1 / haarKappaStar ρ -
        1 / (ρ - haarKappaStar ρ) - 1 / (1 - ρ - haarKappaStar ρ)
      = (2 * haarKappaStar ρ - 1) / (haarKappaStar ρ * (1 - haarKappaStar ρ)) -
          (1 - 2 * haarKappaStar ρ) / ((ρ - haarKappaStar ρ) * (1 - ρ - haarKappaStar ρ)) := by
        field_simp; ring
    _ = -haarKappaAux ρ / (ρ * (1 - ρ) / 2) - haarKappaAux ρ / (ρ * (1 - ρ) / 2) := by
        rw [hp1, hp2, h2k, h12k]
    _ = -2 * (2 * haarKappaAux ρ / (ρ * (1 - ρ))) := by
        field_simp [(mul_pos hρ0 (sub_pos.mpr hρ1)).ne']; ring

/-- Consistency of $R(\rho, \varkappa_*)$ with $b(\rho)$ (Eq. (58)). -/
theorem haarPurityRate_kappaStar_eq_haarGaussianB {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    haarPurityRate ρ (haarKappaStar ρ) = haarGaussianB ρ := by
  have hk0 := haarKappaAux_pos hρ0 hρ1; have hk1 := haarKappaAux_lt_one hρ0 hρ1
  have habs := abs_lt.mp (abs_one_sub_two_mul_lt_haarKappaAux hρ0 hρ1)
  have hdiv2 : ∀ u : ℝ, 0 < u →
      stirlingLambda (u / 2) = (1 / 2) * stirlingLambda u - (1 / 2) * Real.log 2 * u :=
    fun u hu ↦ by rw [stirlingLambda_apply, stirlingLambda_apply,
      Real.log_div hu.ne' two_ne_zero]; ring
  rw [haarPurityRate_apply, haarGaussianB_apply,
    show 1 - haarKappaStar ρ = (1 + haarKappaAux ρ) / 2 by rw [haarKappaStar_apply]; ring,
    show ρ - haarKappaStar ρ = (haarKappaAux ρ + 2 * ρ - 1) / 2 by
      rw [haarKappaStar_apply]; ring,
    show 1 - ρ - haarKappaStar ρ = (haarKappaAux ρ - 2 * ρ + 1) / 2 by
      rw [haarKappaStar_apply]; ring,
    haarKappaStar_apply,
    hdiv2 _ (by linarith), hdiv2 _ (by linarith), hdiv2 _ (by linarith), hdiv2 _ (by linarith)]
  ring

end SaddlePointParameters

/-! ### 3. Log-rate and local Gaussian Stirling limits (Eqs. (54)–(55)) -/

section GaussianAsymptotics

private lemma haarAvgTwistedPurity_factorized {l n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnkl : n + k ≤ l) :
    haarAvgTwistedPurity l n k =
      ((((l - k).factorial * n.factorial * (l - n).factorial : ℕ) : ℝ) /
        (((l.factorial * k.factorial * (n - k).factorial * (l - n - k).factorial : ℕ) : ℝ))) *
      (1 + (-1 : ℝ) ^ k * (((n.factorial * (l - n).factorial : ℕ) : ℝ) /
        ((k.factorial * (l - k).factorial : ℕ) : ℝ))) *
      (1 / (1 + 2 / (l.choose n : ℝ))) := by
  have hnl : n ≤ l := by omega
  have hd_pos : (0 : ℝ) < (l.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnl)
  rw [haarAvgTwistedPurity_eq_paper_factorial hk hkn hnkl]
  push_cast
  have hne : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m ↦ (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  rw [choose_cast_eq_factorial hnl]
  field_simp [hd_pos.ne', hne l, hne k, hne (l - k), hne n, hne (l - n), hne (n - k),
    hne (l - n - k)]

private noncomputable def stirlingSeqRatio (l n k : ℕ) : ℝ :=
  Stirling.stirlingSeq (l - k) * Stirling.stirlingSeq n * Stirling.stirlingSeq (l - n) /
    (Stirling.stirlingSeq l * Stirling.stirlingSeq k *
      Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (l - n - k))

private lemma term1_stirling_exact {l n k : ℕ} (hk : 0 < k) (hkn : k < n) (hnkl : n + k < l) :
    ((((l - k).factorial * n.factorial * (l - n).factorial : ℕ) : ℝ) /
      (((l.factorial * k.factorial * (n - k).factorial * (l - n - k).factorial : ℕ) : ℝ))) =
      stirlingSeqRatio l n k * (1 / Real.sqrt (2 * (l : ℝ))) *
        Real.sqrt ((1 - (k : ℝ) / (l : ℝ)) * ((n : ℝ) / (l : ℝ)) * (1 - (n : ℝ) / (l : ℝ)) /
          (((k : ℝ) / (l : ℝ)) * ((n : ℝ) / (l : ℝ) - (k : ℝ) / (l : ℝ)) *
            (1 - (n : ℝ) / (l : ℝ) - (k : ℝ) / (l : ℝ)))) *
        Real.exp ((l : ℝ) * haarPurityRate ((n : ℝ) / (l : ℝ)) ((k : ℝ) / (l : ℝ))) := by
  have hl : 0 < l := by omega
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlkR : (0 : ℝ) < ((l - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlnR : (0 : ℝ) < ((l - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnkR : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlnkR : (0 : ℝ) < ((l - n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (n : ℝ) / (l : ℝ); set x : ℝ := (k : ℝ) / (l : ℝ)
  have h1x : 1 - x = ((l - k : ℕ) : ℝ) / (l : ℝ) := (cast_sub_div (by omega) hl).symm
  have h1r : 1 - r = ((l - n : ℕ) : ℝ) / (l : ℝ) := (cast_sub_div (by omega) hl).symm
  have hr_x : r - x = ((n - k : ℕ) : ℝ) / (l : ℝ) := by rw [Nat.cast_sub hkn.le, sub_div]
  have h1rx : 1 - r - x = ((l - n - k : ℕ) : ℝ) / (l : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ l - n), Nat.cast_sub (by omega : n ≤ l)]
    simp only [r, x]; field_simp
  have hpow :
      (((l - k : ℕ) : ℝ) / Real.exp 1) ^ (l - k) * ((n : ℝ) / Real.exp 1) ^ n *
          (((l - n : ℕ) : ℝ) / Real.exp 1) ^ (l - n) /
        (((l : ℝ) / Real.exp 1) ^ l * ((k : ℝ) / Real.exp 1) ^ k *
          (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
          (((l - n - k : ℕ) : ℝ) / Real.exp 1) ^ (l - n - k)) =
      Real.exp ((l : ℝ) * haarPurityRate r x) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (Real.exp_pos _))
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_exp, Real.log_div hlkR.ne' (Real.exp_pos 1).ne',
      Real.log_div hnR.ne' (Real.exp_pos 1).ne', Real.log_div hlnR.ne' (Real.exp_pos 1).ne',
      Real.log_div hlR.ne' (Real.exp_pos 1).ne', Real.log_div hkR.ne' (Real.exp_pos 1).ne',
      Real.log_div hnkR.ne' (Real.exp_pos 1).ne', Real.log_div hlnkR.ne' (Real.exp_pos 1).ne',
      Real.log_exp, haarPurityRate_apply, h1rx, h1x, h1r, hr_x,
      stirlingLambda_apply, stirlingLambda_apply, stirlingLambda_apply, stirlingLambda_apply,
      stirlingLambda_apply, stirlingLambda_apply, Real.log_div hlkR.ne' hlR.ne',
      Real.log_div hnR.ne' hlR.ne', Real.log_div hlnR.ne' hlR.ne', Real.log_div hnkR.ne' hlR.ne',
      Real.log_div hkR.ne' hlR.ne', Real.log_div hlnkR.ne' hlR.ne',
      Nat.cast_sub (by omega : k ≤ l), Nat.cast_sub (by omega : n ≤ l), Nat.cast_sub hkn.le,
      Nat.cast_sub (by omega : k ≤ l - n), Nat.cast_sub (by omega : n ≤ l)]
    simp only [r, x]; field_simp [hlR.ne']; ring
  have hsqrt :
      Real.sqrt (2 * ((l - k : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ)) *
          Real.sqrt (2 * ((l - n : ℕ) : ℝ)) /
        (Real.sqrt (2 * (l : ℝ)) * Real.sqrt (2 * (k : ℝ)) *
          Real.sqrt (2 * ((n - k : ℕ) : ℝ)) * Real.sqrt (2 * ((l - n - k : ℕ) : ℝ))) =
      (1 / Real.sqrt (2 * (l : ℝ))) *
        Real.sqrt ((1 - x) * r * (1 - r) / (x * (r - x) * (1 - r - x))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [h1rx, h1x, h1r, hr_x]
    simp only [mul_pow, div_pow, one_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp only [r, x]
    field_simp [hlR.ne', hlkR.ne', hnR.ne', hlnR.ne', hkR.ne', hnkR.ne', hlnkR.ne']
  push_cast
  rw [stirling_factorial_eq (by omega : 0 < l - k), stirling_factorial_eq (by omega : 0 < n),
    stirling_factorial_eq (by omega : 0 < l - n), stirling_factorial_eq hl,
    stirling_factorial_eq hk, stirling_factorial_eq (by omega : 0 < n - k),
    stirling_factorial_eq (by omega : 0 < l - n - k)]
  calc _ = stirlingSeqRatio l n k *
          (Real.sqrt (2 * ((l - k : ℕ) : ℝ)) * Real.sqrt (2 * (n : ℝ)) *
            Real.sqrt (2 * ((l - n : ℕ) : ℝ)) /
            (Real.sqrt (2 * (l : ℝ)) * Real.sqrt (2 * (k : ℝ)) *
              Real.sqrt (2 * ((n - k : ℕ) : ℝ)) * Real.sqrt (2 * ((l - n - k : ℕ) : ℝ)))) *
          ((((l - k : ℕ) : ℝ) / Real.exp 1) ^ (l - k) * ((n : ℝ) / Real.exp 1) ^ n *
            (((l - n : ℕ) : ℝ) / Real.exp 1) ^ (l - n) /
            (((l : ℝ) / Real.exp 1) ^ l * ((k : ℝ) / Real.exp 1) ^ k *
              (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
              (((l - n - k : ℕ) : ℝ) / Real.exp 1) ^ (l - n - k))) := by
        simp only [stirlingSeqRatio]; ring
    _ = _ := by rw [hsqrt, hpow]; ring

private lemma tendsto_stirlingSeqRatio {l n k : ℕ → ℕ} {ρ κ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκρ : κ < ρ) (hκ1ρ : κ < 1 - ρ) :
    Filter.Tendsto (fun m ↦ stirlingSeqRatio (l m) (n m) (k m))
      Filter.atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hρ0 : 0 < ρ := hκ0.trans hκρ
  have hnk_lim : Filter.Tendsto (fun m ↦ ((n m - k m : ℕ) : ℝ) / (l m : ℝ))
      Filter.atTop (𝓝 (ρ - κ)) := by
    refine (hn.sub hk).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0, (hn.sub hk).eventually (Ioi_mem_nhds
      (sub_pos.mpr hκρ))] with m hm hlt
    have hkn : k m ≤ n m := by
      exact_mod_cast le_of_lt ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hm)).mp
        (sub_pos.mp hlt))
    rw [Nat.cast_sub hkn, sub_div]
  have hlnk_lim : Filter.Tendsto (fun m ↦ ((l m - n m - k m : ℕ) : ℝ) / (l m : ℝ))
      Filter.atTop (𝓝 (1 - ρ - κ)) := by
    refine (((tendsto_const_nhds (x := (1 : ℝ))).sub hn).sub hk).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0,
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hn).sub hk).eventually
        (Ioi_mem_nhds (sub_pos.mpr hκ1ρ))] with m hm hlt
    have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
    have hnkl : n m + k m ≤ l m := by
      have h1 : (n m : ℝ) + (k m : ℝ) < (l m : ℝ) := by rw [← div_lt_one hmR, add_div]; linarith
      exact_mod_cast h1.le
    rw [Nat.cast_sub (by omega : k m ≤ l m - n m), Nat.cast_sub (by omega : n m ≤ l m)]
    simp only [sub_div, div_self hmR.ne']
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hrat := (((hs.comp (eventually_lt_and_sub_tendsto hl hk (by linarith)).2).mul
    (hs.comp (tendsto_nat_of_div_tendsto_pos hl hn hρ0))).mul
    (hs.comp (eventually_lt_and_sub_tendsto hl hn (by linarith)).2)).div
    ((((hs.comp hl).mul (hs.comp (tendsto_nat_of_div_tendsto_pos hl hk hκ0))).mul
      (hs.comp (tendsto_nat_of_div_tendsto_pos hl hnk_lim (sub_pos.mpr hκρ)))).mul
      (hs.comp (tendsto_nat_of_div_tendsto_pos hl hlnk_lim (sub_pos.mpr hκ1ρ)))) (by positivity)
  rwa [show Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi /
      (Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi) =
      1 / Real.sqrt Real.pi by field_simp] at hrat

private lemma eventually_regime_indices {l n k : ℕ → ℕ} {ρ κ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκρ : κ < ρ) (hκ1ρ : κ < 1 - ρ) :
    ∀ᶠ m in Filter.atTop, 0 < k m ∧ k m < n m ∧ n m + k m < l m := by
  have hk_top := tendsto_nat_of_div_tendsto_pos hl hk hκ0
  filter_upwards [hl.eventually_gt_atTop 0, hk_top.eventually_gt_atTop 0,
    (hn.sub hk).eventually (Ioi_mem_nhds (sub_pos.mpr hκρ)),
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hn).sub hk).eventually
      (Ioi_mem_nhds (sub_pos.mpr hκ1ρ))] with m hm hkm hkn hkl
  have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
  have hsum : ((n m + k m : ℕ) : ℝ) / (l m : ℝ) < 1 := by push_cast; rw [add_div]; linarith
  exact ⟨hkm, by exact_mod_cast (div_lt_div_iff_of_pos_right hmR).mp (sub_pos.mp hkn),
    by exact_mod_cast (div_lt_one hmR).mp hsum⟩

private lemma tendsto_choose_atTop {l n : ℕ → ℕ} {ρ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun m ↦ ((l m).choose (n m) : ℝ)) Filter.atTop Filter.atTop := by
  have hchoose_ge : ∀ a b : ℕ, 1 ≤ b → b < a → a ≤ a.choose b := fun a b hb hba ↦ by
    induction a generalizing b with
    | zero => omega
    | succ a ih =>
      rcases (by omega : b = 1 ∨ b = a ∨ (2 ≤ b ∧ b < a)) with rfl | rfl | ⟨hb2, hba'⟩
      · simp
      · simp
      · cases b with | zero => omega | succ b' =>
          rw [Nat.choose_succ_succ]
          have h1 := ih b' (by omega) (by omega)
          have h2 := ih (b' + 1) (by omega) hba'
          rcases b' with _ | b''
          · omega
          · have : 1 ≤ a.choose (b'' + 1) := Nat.choose_pos (by omega); linarith
  have hn_top := tendsto_nat_of_div_tendsto_pos hl hn hρ0
  obtain ⟨hnl_ev, _⟩ := eventually_lt_and_sub_tendsto hl hn hρ1
  refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hl)
  filter_upwards [hn_top.eventually_ge_atTop 1, hnl_ev] with m hm1 hnl
  exact Nat.cast_le.mpr (hchoose_ge (l m) (n m) hm1 hnl)

private lemma tendsto_supp_and_denom {l n k : ℕ → ℕ} {ρ κ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκρ : κ < ρ) (hκ1ρ : κ < 1 - ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
        (fun m ↦ 1 + (-1 : ℝ) ^ (k m) * (((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) /
          ((k m).factorial * (l m - k m).factorial : ℝ)) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun m ↦ 1 / (1 + 2 / ((l m).choose (n m) : ℝ))) Filter.atTop (𝓝 1) := by
  have hrat := tendsto_factorial_pair_ratio_mul_exp_zero hl hk hn hκ0 hκρ hκ1ρ hρ1 (δ := 0)
    (sub_pos.mpr (binaryNegEntropy_lt_of_lt_min hκ0 hκρ hκ1ρ))
  simp only [mul_zero, Real.exp_zero, mul_one] at hrat
  have hsign : Filter.Tendsto
      (fun m ↦ (-1 : ℝ) ^ (k m) * (((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) /
        ((k m).factorial * (l m - k m).factorial : ℝ)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrat
    filter_upwards with m
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]; push_cast; rfl
  have hd := tendsto_choose_atTop hl hn (hκ0.trans hκρ) hρ1
  have hdiv : Filter.Tendsto (fun m ↦ 2 / ((l m).choose (n m) : ℝ)) Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hd)
  have hq := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [add_zero, div_one] at hq
  exact ⟨by simpa using tendsto_const_nhds.add hsign, hq⟩

/-- Thermodynamic log-rate limit for Haar-averaged twisted purity (Eq. (54)):
$\frac{1}{l} \log \langle \omega_k \rangle \to R(\rho, \varkappa)$. -/
theorem tendsto_log_haarAvgTwistedPurity_div {l n k : ℕ → ℕ} {ρ κ : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ))
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ))
    (hκ0 : 0 < κ) (hκρ : κ < ρ) (hκ1ρ : κ < 1 - ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ Real.log (haarAvgTwistedPurity (l m) (n m) (k m)) / (l m : ℝ))
      Filter.atTop (𝓝 (haarPurityRate ρ κ)) := by
  have hρ0 : 0 < ρ := hκ0.trans hκρ; have hκ1 : κ < 1 := by linarith
  have hs_lim := tendsto_stirlingSeqRatio hl hk hn hκ0 hκρ hκ1ρ
  obtain ⟨hsupp, hden⟩ := tendsto_supp_and_denom hl hk hn hκ0 hκρ hκ1ρ hρ1
  have hpref_lim : Filter.Tendsto
      (fun m ↦ (1 - (k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ)) *
          (1 - (n m : ℝ) / (l m : ℝ)) /
        (((k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)) *
          (1 - (n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ))))
      Filter.atTop (𝓝 ((1 - κ) * ρ * (1 - ρ) / (κ * (ρ - κ) * (1 - ρ - κ)))) :=
    ((((tendsto_const_nhds.sub hk).mul hn).mul (tendsto_const_nhds.sub hn))).div
      ((hk.mul (hn.sub hk)).mul ((tendsto_const_nhds.sub hn).sub hk))
      (mul_pos (mul_pos hκ0 (sub_pos.mpr hκρ)) (sub_pos.mpr hκ1ρ)).ne'
  let pref : ℕ → ℝ := fun m ↦ stirlingSeqRatio (l m) (n m) (k m) *
    Real.sqrt ((1 - (k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ)) *
      (1 - (n m : ℝ) / (l m : ℝ)) /
      (((k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)) *
        (1 - (n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)))) *
    (1 + (-1 : ℝ) ^ (k m) * (((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) /
      ((k m).factorial * (l m - k m).factorial : ℝ)) *
    (1 / (1 + 2 / ((l m).choose (n m) : ℝ)))
  have hprefC := ((hs_lim.mul hpref_lim.sqrt).mul hsupp).mul hden
  set L₀ : ℝ := 1 / Real.sqrt Real.pi *
      Real.sqrt ((1 - κ) * ρ * (1 - ρ) / (κ * (ρ - κ) * (1 - ρ - κ))) * 1 * 1
  have hc_pos : 0 < L₀ := by simp only [L₀]; positivity
  have hlog_const : Filter.Tendsto (fun m ↦ Real.log (pref m) / (l m : ℝ)) Filter.atTop (𝓝 0) :=
    ((Real.continuousAt_log hc_pos.ne').tendsto.comp hprefC).div_atTop
      (tendsto_natCast_atTop_atTop.comp hl)
  have hlog_l : Filter.Tendsto (fun m ↦ Real.log (Real.sqrt (2 * (l m : ℝ))) / (l m : ℝ))
      Filter.atTop (𝓝 0) := by
    have h3 := (((tendsto_const_nhds (x := Real.log 2)).div_atTop
      (tendsto_natCast_atTop_atTop.comp hl)).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp hl))).const_mul (1 / 2 : ℝ)
    rw [add_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with m hm
    have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
    simp only [Function.comp_apply, id_eq]
    rw [Real.log_sqrt (by positivity), Real.log_mul two_ne_zero hmR.ne']; ring
  have hcont : Continuous stirlingLambda := by
    have : stirlingLambda = fun x ↦ -Real.negMulLog x := funext fun x ↦ by
      simp [Real.negMulLog_def]
    rw [this]; exact Real.continuous_negMulLog.neg
  have hrate : Filter.Tendsto
      (fun m ↦ haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ)))
      Filter.atTop (𝓝 (haarPurityRate ρ κ)) := by
    simp only [haarPurityRate_apply]
    exact ((((((hcont.continuousAt.tendsto.comp hn).add
      (hcont.continuousAt.tendsto.comp (tendsto_const_nhds.sub hn))).add
      (hcont.continuousAt.tendsto.comp (tendsto_const_nhds.sub hk))).sub
      (hcont.continuousAt.tendsto.comp (hn.sub hk))).sub
      (hcont.continuousAt.tendsto.comp hk)).sub
      (hcont.continuousAt.tendsto.comp ((tendsto_const_nhds.sub hn).sub hk)))
  have hcomb := (hlog_const.sub hlog_l).add hrate
  rw [sub_self, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0, eventually_regime_indices hl hk hn hκ0 hκρ hκ1ρ,
    hprefC.eventually (Ioi_mem_nhds (by linarith : L₀ / 2 < L₀))] with
    m hm ⟨hkm, hkn, hnkl⟩ hcpos
  have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
  have hcpos' : 0 < pref m := lt_trans (half_pos hc_pos) hcpos
  rw [haarAvgTwistedPurity_factorized hkm hkn.le hnkl.le, term1_stirling_exact hkm hkn hnkl]
  have hfac : stirlingSeqRatio (l m) (n m) (k m) * (1 / Real.sqrt (2 * (l m : ℝ))) *
      Real.sqrt ((1 - (k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ)) *
        (1 - (n m : ℝ) / (l m : ℝ)) /
        (((k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)) *
          (1 - (n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)))) *
      Real.exp ((l m : ℝ) * haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ))) *
      (1 + (-1 : ℝ) ^ (k m) * ((((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) /
        (((k m).factorial * (l m - k m).factorial : ℕ) : ℝ))) *
      (1 / (1 + 2 / ((l m).choose (n m) : ℝ))) =
      pref m / Real.sqrt (2 * (l m : ℝ)) *
        Real.exp ((l m : ℝ) * haarPurityRate ((n m : ℝ) / (l m : ℝ))
          ((k m : ℝ) / (l m : ℝ))) := by
    simp only [pref]; push_cast; ring
  rw [hfac, Real.log_mul (div_pos hcpos' (Real.sqrt_pos.mpr (by positivity))).ne'
    (Real.exp_pos _).ne', Real.log_div hcpos'.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_exp]
  change Real.log (pref m) / (l m : ℝ) - Real.log (Real.sqrt (2 * (l m : ℝ))) / (l m : ℝ) + _ = _
  field_simp [hmR.ne']

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u)| ≤ 2 * |u| := by
  have h := Real.abs_log_sub_add_sum_range_le (by rw [abs_neg]; linarith : |-u| < 1) 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add] at h
  refine h.trans ?_; rw [pow_one, abs_neg, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - |u|)]
  nlinarith [abs_nonneg u]

private lemma abs_log_one_add_sub_quadratic_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (by rw [abs_neg]; linarith : |-u| < 1) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.cast_zero,
    Nat.cast_one, div_one, sub_neg_eq_add, abs_neg] at h
  rw [show -u + (-u) ^ 2 / (1 + 1) + Real.log (1 + u) =
      Real.log (1 + u) - (u - u ^ 2 / 2) by ring, show (2 : ℕ) + 1 = 3 by rfl] at h
  refine h.trans ?_; rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - |u|)]
  have : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3; nlinarith

private lemma abs_stirlingLambda_add_sub_le {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a / 2) :
    |stirlingLambda (a + t) - stirlingLambda a| ≤ (|Real.log a| + 3) * |t| := by
  set u := t / a
  have hu : |u| ≤ 1 / 2 := by rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith
  have h1u : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have heq : stirlingLambda (a + t) - stirlingLambda a =
      t * Real.log a + a * (1 + u) * Real.log (1 + u) := by
    rw [stirlingLambda_apply, stirlingLambda_apply,
      show a + t = a * (1 + u) by simp only [u]; field_simp, Real.log_mul ha.ne' h1u.ne']
    simp only [u]; field_simp [ha.ne']; ring
  rw [heq]
  have h1 : |a * (1 + u) * Real.log (1 + u)| ≤ 3 * |t| := by
    have h1ub : |1 + u| ≤ 3 / 2 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]
    rw [abs_mul, abs_mul, abs_of_pos ha]
    calc a * |1 + u| * |Real.log (1 + u)| ≤ a * (3 / 2) * (2 * |u|) := by
          gcongr; exact abs_log_one_add_le hu
      _ = 3 * |t| := by simp only [u, abs_div, abs_of_pos ha]; field_simp
  calc |t * Real.log a + a * (1 + u) * Real.log (1 + u)|
      ≤ |t * Real.log a| + |a * (1 + u) * Real.log (1 + u)| := abs_add_le _ _
    _ ≤ |t| * |Real.log a| + 3 * |t| := by rw [abs_mul]; gcongr
    _ = (|Real.log a| + 3) * |t| := by ring

private lemma abs_stirlingLambda_quad_err_le {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a / 2) :
    |stirlingLambda (a + t) - stirlingLambda a - (Real.log a + 1) * t - t ^ 2 / (2 * a)| ≤
      (7 / (2 * a ^ 2)) * |t| ^ 3 := by
  set u := t / a
  have hu : |u| ≤ 1 / 2 := by rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith
  have h1u : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have heq : stirlingLambda (a + t) - stirlingLambda a - (Real.log a + 1) * t - t ^ 2 / (2 * a) =
      a * ((1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2)) - u ^ 3 / 2) := by
    rw [stirlingLambda_apply, stirlingLambda_apply,
      show a + t = a * (1 + u) by simp only [u]; field_simp, Real.log_mul ha.ne' h1u.ne']
    simp only [u]; field_simp [ha.ne']; ring
  rw [heq, abs_mul, abs_of_pos ha]
  have h1ub : |1 + u| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]
  have hm1 : |(1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2))| ≤ 3 * |u| ^ 3 := by
    rw [abs_mul]
    calc |1 + u| * |Real.log (1 + u) - (u - u ^ 2 / 2)|
        ≤ (3 / 2) * (2 * |u| ^ 3) := by gcongr; exact abs_log_one_add_sub_quadratic_le hu
      _ = 3 * |u| ^ 3 := by ring
  have hm2 : |u ^ 3 / 2| = (1 / 2) * |u| ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have htri := abs_sub ((1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2))) (u ^ 3 / 2)
  calc a * |(1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2)) - u ^ 3 / 2|
      ≤ a * (3 * |u| ^ 3 + (1 / 2) * |u| ^ 3) := by gcongr; linarith
    _ = (7 / (2 * a ^ 2)) * |t| ^ 3 := by
        simp only [u, abs_div, abs_of_pos ha]; field_simp; ring

private lemma abs_haarPurityRate_sub_left_le {r₁ r₂ x δ : ℝ} (hδ : 0 < δ)
    (hr1 : δ ≤ r₁) (hr2 : δ ≤ 1 - r₁) (hx1 : δ ≤ r₁ - x) (hx2 : δ ≤ 1 - r₁ - x)
    (hr1_le : r₁ ≤ 1) (hx1_le : r₁ - x ≤ 1) (hx2_le : 1 - r₁ - x ≤ 1)
    (hdiff : |r₂ - r₁| ≤ δ / 2) :
    |haarPurityRate r₂ x - haarPurityRate r₁ x| ≤ 4 * (-Real.log δ + 3) * |r₂ - r₁| := by
  set s := r₂ - r₁
  have hterm : ∀ {a t : ℝ}, δ ≤ a → a ≤ 1 → |t| ≤ δ / 2 →
      |stirlingLambda (a + t) - stirlingLambda a| ≤ (-Real.log δ + 3) * |t| := by
    intro a t ha1 ha2 ht
    have hlog : |Real.log a| ≤ -Real.log δ := by
      rw [abs_of_nonpos (Real.log_nonpos (by linarith) ha2)]
      exact neg_le_neg (Real.log_le_log hδ (by linarith))
    calc |stirlingLambda (a + t) - stirlingLambda a|
        ≤ (|Real.log a| + 3) * |t| := abs_stirlingLambda_add_sub_le (by linarith) (by linarith)
      _ ≤ (-Real.log δ + 3) * |t| := by gcongr
  have h1 := hterm hr1 hr1_le hdiff
  have h2 := hterm hr2 (by linarith) (by rwa [abs_neg])
  have h3 := hterm hx1 hx1_le hdiff
  have h4 := hterm hx2 hx2_le (by rwa [abs_neg])
  rw [abs_neg] at h2 h4
  have heq : haarPurityRate r₂ x - haarPurityRate r₁ x =
      (stirlingLambda (r₁ + s) - stirlingLambda r₁) +
      (stirlingLambda ((1 - r₁) + (-s)) - stirlingLambda (1 - r₁)) -
      (stirlingLambda ((r₁ - x) + s) - stirlingLambda (r₁ - x)) -
      (stirlingLambda ((1 - r₁ - x) + (-s)) - stirlingLambda (1 - r₁ - x)) := by
    simp only [haarPurityRate_apply, s]; ring_nf
  rw [heq]
  have h_abs4 : ∀ a b c d : ℝ, |a + b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    have := abs_sub (a + b - c) d; have := abs_sub (a + b) c; have := abs_add_le a b; linarith
  exact (h_abs4 _ _ _ _).trans (by linarith)

private lemma abs_haarPurityRate_quad_err_le {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : |t| ≤ min (haarKappaStar ρ) (min (ρ - haarKappaStar ρ) (1 - ρ - haarKappaStar ρ)) / 2) :
    |haarPurityRate ρ (haarKappaStar ρ + t) - haarPurityRate ρ (haarKappaStar ρ) +
        haarGaussianC ρ * t ^ 2| ≤
      (7 / 2 * (1 / (1 - haarKappaStar ρ) ^ 2 + 1 / (ρ - haarKappaStar ρ) ^ 2 +
        1 / haarKappaStar ρ ^ 2 + 1 / (1 - ρ - haarKappaStar ρ) ^ 2)) * |t| ^ 3 := by
  set κ := haarKappaStar ρ
  have hκ0 := haarKappaStar_pos hρ0 hρ1
  have hκρ := haarKappaStar_lt_self hρ0 hρ1; have hκ1ρ := haarKappaStar_lt_one_sub hρ0 hρ1
  have hm1 : min (ρ - κ) (1 - ρ - κ) ≤ 1 - ρ - κ := min_le_right _ _
  have hm2 : min (ρ - κ) (1 - ρ - κ) ≤ ρ - κ := min_le_left _ _
  have hm3 : min κ (min (ρ - κ) (1 - ρ - κ)) ≤ κ := min_le_left _ _
  have hm4 : min κ (min (ρ - κ) (1 - ρ - κ)) ≤ min (ρ - κ) (1 - ρ - κ) := min_le_right _ _
  have h1 := abs_stirlingLambda_quad_err_le (a := 1 - κ) (t := -t) (by linarith)
    (by rw [abs_neg]; linarith [ht, hm3])
  have h2 := abs_stirlingLambda_quad_err_le (a := ρ - κ) (t := -t) (sub_pos.mpr hκρ)
    (by rw [abs_neg]; linarith [ht, hm2, hm4])
  have h3 := abs_stirlingLambda_quad_err_le (a := κ) (t := t) hκ0 (by linarith [ht, hm3])
  have h4 := abs_stirlingLambda_quad_err_le (a := 1 - ρ - κ) (t := -t) (sub_pos.mpr hκ1ρ)
    (by rw [abs_neg]; linarith [ht, hm1, hm4])
  simp only [abs_neg] at h1 h2 h4
  have hlin : (-(Real.log (1 - κ) + 1) + (Real.log (ρ - κ) + 1) - (Real.log κ + 1) +
      (Real.log (1 - ρ - κ) + 1)) * t = 0 := by
    have hd := (hasDerivAt_haarPurityRate hκ0 hκρ hκ1ρ).deriv
    rw [deriv_haarPurityRate_kappaStar hρ0 hρ1,
      Real.log_div (mul_pos (sub_pos.mpr hκρ) (sub_pos.mpr hκ1ρ)).ne'
        (mul_pos hκ0 (by linarith)).ne',
      Real.log_mul (sub_pos.mpr hκρ).ne' (sub_pos.mpr hκ1ρ).ne',
      Real.log_mul hκ0.ne' (by linarith : 1 - κ ≠ 0)] at hd
    linear_combination t * (by linarith : -Real.log (1 - κ) + Real.log (ρ - κ) - Real.log κ +
      Real.log (1 - ρ - κ) = 0)
  have hquad : (-t) ^ 2 / (2 * (1 - κ)) - (-t) ^ 2 / (2 * (ρ - κ)) - t ^ 2 / (2 * κ) -
      (-t) ^ 2 / (2 * (1 - ρ - κ)) = -haarGaussianC ρ * t ^ 2 := by
    have hc2 : 1 / (1 - κ) - 1 / κ - 1 / (ρ - κ) - 1 / (1 - ρ - κ) = -2 * haarGaussianC ρ := by
      rw [← (hasDerivAt_deriv_haarPurityRate hκ0 hκρ hκ1ρ).deriv,
        deriv_deriv_haarPurityRate_kappaStar hρ0 hρ1]
    have hq0 : (-t) ^ 2 / (2 * (1 - κ)) - (-t) ^ 2 / (2 * (ρ - κ)) - t ^ 2 / (2 * κ) -
        (-t) ^ 2 / (2 * (1 - ρ - κ)) =
        (t ^ 2 / 2) * (1 / (1 - κ) - 1 / κ - 1 / (ρ - κ) - 1 / (1 - ρ - κ)) := by
      field_simp [hκ0.ne', (by linarith : 1 - κ ≠ 0), (sub_pos.mpr hκρ).ne',
        (sub_pos.mpr hκ1ρ).ne']; ring
    rw [hq0, hc2]; ring
  have hdecomp : haarPurityRate ρ (κ + t) - haarPurityRate ρ κ + haarGaussianC ρ * t ^ 2 =
      (stirlingLambda ((1 - κ) + (-t)) - stirlingLambda (1 - κ) -
        (Real.log (1 - κ) + 1) * (-t) - (-t) ^ 2 / (2 * (1 - κ))) -
      (stirlingLambda ((ρ - κ) + (-t)) - stirlingLambda (ρ - κ) -
        (Real.log (ρ - κ) + 1) * (-t) - (-t) ^ 2 / (2 * (ρ - κ))) -
      (stirlingLambda (κ + t) - stirlingLambda κ - (Real.log κ + 1) * t - t ^ 2 / (2 * κ)) -
      (stirlingLambda ((1 - ρ - κ) + (-t)) - stirlingLambda (1 - ρ - κ) -
        (Real.log (1 - ρ - κ) + 1) * (-t) - (-t) ^ 2 / (2 * (1 - ρ - κ))) := by
    have h0 : haarPurityRate ρ (κ + t) - haarPurityRate ρ κ =
        (stirlingLambda ((1 - κ) + (-t)) - stirlingLambda (1 - κ)) -
        (stirlingLambda ((ρ - κ) + (-t)) - stirlingLambda (ρ - κ)) -
        (stirlingLambda (κ + t) - stirlingLambda κ) -
        (stirlingLambda ((1 - ρ - κ) + (-t)) - stirlingLambda (1 - ρ - κ)) := by
      simp only [haarPurityRate_apply]; ring_nf
    have hsum :
        (stirlingLambda ((1 - κ) + (-t)) - stirlingLambda (1 - κ) -
          (Real.log (1 - κ) + 1) * (-t) - (-t) ^ 2 / (2 * (1 - κ))) -
        (stirlingLambda ((ρ - κ) + (-t)) - stirlingLambda (ρ - κ) -
          (Real.log (ρ - κ) + 1) * (-t) - (-t) ^ 2 / (2 * (ρ - κ))) -
        (stirlingLambda (κ + t) - stirlingLambda κ - (Real.log κ + 1) * t - t ^ 2 / (2 * κ)) -
        (stirlingLambda ((1 - ρ - κ) + (-t)) - stirlingLambda (1 - ρ - κ) -
          (Real.log (1 - ρ - κ) + 1) * (-t) - (-t) ^ 2 / (2 * (1 - ρ - κ))) =
        ((stirlingLambda ((1 - κ) + (-t)) - stirlingLambda (1 - κ)) -
          (stirlingLambda ((ρ - κ) + (-t)) - stirlingLambda (ρ - κ)) -
          (stirlingLambda (κ + t) - stirlingLambda κ) -
          (stirlingLambda ((1 - ρ - κ) + (-t)) - stirlingLambda (1 - ρ - κ))) -
        (-(Real.log (1 - κ) + 1) + (Real.log (ρ - κ) + 1) - (Real.log κ + 1) +
          (Real.log (1 - ρ - κ) + 1)) * t -
        ((-t) ^ 2 / (2 * (1 - κ)) - (-t) ^ 2 / (2 * (ρ - κ)) - t ^ 2 / (2 * κ) -
          (-t) ^ 2 / (2 * (1 - ρ - κ))) := by ring
    rw [hsum, h0, hlin, hquad]; ring
  rw [hdecomp]
  have h_abs4 : ∀ a b c d : ℝ, |a - b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    have := abs_sub (a - b - c) d; have := abs_sub (a - b) c; have := abs_sub a b; linarith
  refine (h_abs4 _ _ _ _).trans ?_
  have hrhs : (7 / 2 * (1 / (1 - κ) ^ 2 + 1 / (ρ - κ) ^ 2 + 1 / κ ^ 2 +
      1 / (1 - ρ - κ) ^ 2)) * |t| ^ 3 =
      7 / (2 * (1 - κ) ^ 2) * |t| ^ 3 + 7 / (2 * (ρ - κ) ^ 2) * |t| ^ 3 +
        7 / (2 * κ ^ 2) * |t| ^ 3 + 7 / (2 * (1 - ρ - κ) ^ 2) * |t| ^ 3 := by
    field_simp [hκ0.ne', (by linarith : 1 - κ ≠ 0), (sub_pos.mpr hκρ).ne',
      (sub_pos.mpr hκ1ρ).ne']
  linarith

private lemma haarGaussianA_eq_prefactor {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {l : ℕ}
    (hl : 0 < l) :
    haarGaussianA ρ l =
      (1 / Real.sqrt Real.pi) * (1 / Real.sqrt (2 * (l : ℝ))) *
        Real.sqrt ((1 - haarKappaStar ρ) * ρ * (1 - ρ) /
          (haarKappaStar ρ * (ρ - haarKappaStar ρ) * (1 - ρ - haarKappaStar ρ))) := by
  set κ := haarKappaStar ρ
  have haux0 := haarKappaAux_pos hρ0 hρ1; have haux1 := haarKappaAux_lt_one hρ0 hρ1
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hratio : (1 - κ) * ρ * (1 - ρ) / (κ * (ρ - κ) * (1 - ρ - κ)) =
      2 * ((1 + haarKappaAux ρ) / (1 - haarKappaAux ρ)) := by
    have h1 : 1 - κ = (1 + haarKappaAux ρ) / 2 := by simp only [κ, haarKappaStar_apply]; ring
    have h2 : κ = (1 - haarKappaAux ρ) / 2 := rfl
    have hs1 : (ρ - κ) * (1 - ρ - κ) = κ * (1 - κ) := haarKappaStar_sub_mul_one_sub ρ
    have hs2 : 2 * κ * (1 - κ) = ρ * (1 - ρ) := haarKappaStar_eq_saddle ρ
    rw [show κ * (ρ - κ) * (1 - ρ - κ) = κ * ((ρ - κ) * (1 - ρ - κ)) by ring, hs1,
      mul_assoc (1 - κ) ρ (1 - ρ), ← hs2, h1, h2]
    field_simp [(by linarith : 0 < 1 - haarKappaAux ρ).ne',
      (by linarith : 0 < 1 + haarKappaAux ρ).ne']
  rw [haarGaussianA_apply, hratio, Real.sqrt_mul Real.pi_pos.le (l : ℝ),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((1 + haarKappaAux ρ) / (1 - haarKappaAux ρ)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (l : ℝ)]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hlR).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-- Local Gaussian asymptotic for $\langle \omega_k \rangle$ around the saddle point
$\varkappa_* l$ (Eq. (55), line 685). -/
theorem tendsto_haarAvgTwistedPurity_div_gaussian {l n k : ℕ → ℕ} {ρ z : ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ) - ρ * (l m : ℝ)) Filter.atTop (𝓝 0))
    (hk : Filter.Tendsto (fun m ↦ ((k m : ℝ) - haarKappaStar ρ * (l m : ℝ)) /
      Real.sqrt (l m : ℝ)) Filter.atTop (𝓝 z))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto
      (fun m ↦ haarAvgTwistedPurity (l m) (n m) (k m) /
        (haarGaussianA ρ (l m) *
          Real.exp ((l m : ℝ) * haarGaussianB ρ -
            (l m : ℝ) * haarGaussianC ρ *
              ((k m : ℝ) / (l m : ℝ) - haarKappaStar ρ) ^ 2)))
      Filter.atTop (𝓝 1) := by
  set κ := haarKappaStar ρ
  have hκ0 := haarKappaStar_pos hρ0 hρ1
  have hκρ := haarKappaStar_lt_self hρ0 hρ1; have hκ1ρ := haarKappaStar_lt_one_sub hρ0 hρ1
  have hlR : Filter.Tendsto (fun m ↦ (l m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hl
  have hsqrt_l : Filter.Tendsto (fun m ↦ Real.sqrt (l m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hlR
  have hn_ratio : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 ρ) := by
    have h0 := (hn.mul (tendsto_inv_atTop_zero.comp hlR)).const_add ρ
    rw [mul_zero, add_zero] at h0
    refine h0.congr' ?_; filter_upwards [hl.eventually_gt_atTop 0] with m hm
    dsimp only [Function.comp_apply]; field_simp [(Nat.cast_pos.mpr hm).ne']; ring
  have hk_ratio : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ)) Filter.atTop (𝓝 κ) := by
    have h0 := (hk.mul (tendsto_inv_atTop_zero.comp hsqrt_l)).const_add κ
    rw [mul_zero, add_zero] at h0
    refine h0.congr' ?_; filter_upwards [hl.eventually_gt_atTop 0] with m hm
    have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
    dsimp only [Function.comp_apply]
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hmR.le]
    field_simp [hmR.ne']; ring
  have hst := (tendsto_stirlingSeqRatio hl hk_ratio hn_ratio hκ0 hκρ hκ1ρ).mul_const
    (Real.sqrt Real.pi)
  rw [one_div_mul_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hst
  obtain ⟨hsupp, hden⟩ := tendsto_supp_and_denom hl hk_ratio hn_ratio hκ0 hκρ hκ1ρ hρ1
  set P₀ : ℝ := (1 - κ) * ρ * (1 - ρ) / (κ * (ρ - κ) * (1 - ρ - κ))
  have hP₀ : 0 < P₀ := div_pos (mul_pos (mul_pos (by linarith) hρ0) (sub_pos.mpr hρ1))
    (mul_pos (mul_pos hκ0 (sub_pos.mpr hκρ)) (sub_pos.mpr hκ1ρ))
  have hsqrt_lim : Filter.Tendsto
      (fun m ↦ Real.sqrt ((1 - (k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ)) *
          (1 - (n m : ℝ) / (l m : ℝ)) /
          (((k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)) *
            (1 - (n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)))) / Real.sqrt P₀)
      Filter.atTop (𝓝 1) := by
    have hlim := (((((tendsto_const_nhds (x := (1 : ℝ))).sub hk_ratio).mul hn_ratio).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hn_ratio)).div
      ((hk_ratio.mul (hn_ratio.sub hk_ratio)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hn_ratio).sub hk_ratio))
      (mul_pos (mul_pos hκ0 (sub_pos.mpr hκρ)) (sub_pos.mpr hκ1ρ)).ne').sqrt.div_const
      (Real.sqrt P₀)
    rwa [div_self (Real.sqrt_pos.mpr hP₀).ne'] at hlim
  set δ₀ : ℝ := min (min ρ (1 - ρ)) (min (ρ - κ) (1 - ρ - κ)) / 4
  have hδ₀ : 0 < δ₀ := by
    have : 0 < min (min ρ (1 - ρ)) (min (ρ - κ) (1 - ρ - κ)) :=
      lt_min (lt_min hρ0 (sub_pos.mpr hρ1)) (lt_min (sub_pos.mpr hκρ) (sub_pos.mpr hκ1ρ))
    simp only [δ₀]; positivity
  have hkr0 : Filter.Tendsto (fun m ↦ (k m : ℝ) / (l m : ℝ) - κ) Filter.atTop (𝓝 0) := by
    simpa using hk_ratio.sub (tendsto_const_nhds (x := κ))
  have hA_err : Filter.Tendsto
      (fun m ↦ (l m : ℝ) * (haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ)) -
        haarPurityRate ρ ((k m : ℝ) / (l m : ℝ)))) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa [mul_zero] using (hn.abs).const_mul (4 * (-Real.log δ₀ + 3)))
    have hnr0 : Filter.Tendsto (fun m ↦ (n m : ℝ) / (l m : ℝ) - ρ) Filter.atTop (𝓝 0) := by
      simpa using hn_ratio.sub (tendsto_const_nhds (x := ρ))
    filter_upwards [hl.eventually_gt_atTop 0,
      hnr0.eventually (Metric.ball_mem_nhds 0 (half_pos hδ₀)),
      hkr0.eventually (Metric.ball_mem_nhds 0 hδ₀),
      hk_ratio.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < κ))] with m hm hr hx hkpos
    rw [Real.dist_eq, sub_zero] at hr hx
    have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
    have hmin1 := min_le_left (min ρ (1 - ρ)) (min (ρ - κ) (1 - ρ - κ))
    have hmin2 := min_le_right (min ρ (1 - ρ)) (min (ρ - κ) (1 - ρ - κ))
    have h4δ1 : 4 * δ₀ ≤ ρ := by simp only [δ₀]; linarith [hmin1, min_le_left ρ (1 - ρ)]
    have h4δ2 : 4 * δ₀ ≤ 1 - ρ := by simp only [δ₀]; linarith [hmin1, min_le_right ρ (1 - ρ)]
    have h4δ3 : 4 * δ₀ ≤ ρ - κ := by
      simp only [δ₀]; linarith [hmin2, min_le_left (ρ - κ) (1 - ρ - κ)]
    have h4δ4 : 4 * δ₀ ≤ 1 - ρ - κ := by
      simp only [δ₀]; linarith [hmin2, min_le_right (ρ - κ) (1 - ρ - κ)]
    have hx_le : (k m : ℝ) / (l m : ℝ) - κ < δ₀ := (abs_lt.mp hx).2
    have hbound := abs_haarPurityRate_sub_left_le (r₁ := ρ) (r₂ := (n m : ℝ) / (l m : ℝ))
      (x := (k m : ℝ) / (l m : ℝ)) hδ₀ (by linarith) (by linarith) (by linarith) (by linarith)
      hρ1.le (by linarith) (by linarith) hr.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hmR]
    have hnr_eq : |(n m : ℝ) / (l m : ℝ) - ρ| = |(n m : ℝ) - ρ * (l m : ℝ)| / (l m : ℝ) := by
      rw [show (n m : ℝ) / (l m : ℝ) - ρ = ((n m : ℝ) - ρ * (l m : ℝ)) / (l m : ℝ) by
        field_simp [hmR.ne'], abs_div, abs_of_pos hmR]
    calc (l m : ℝ) * |haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ)) -
          haarPurityRate ρ ((k m : ℝ) / (l m : ℝ))|
        ≤ (l m : ℝ) * (4 * (-Real.log δ₀ + 3) * |(n m : ℝ) / (l m : ℝ) - ρ|) := by gcongr
      _ = (4 * (-Real.log δ₀ + 3)) * |(n m : ℝ) - ρ * (l m : ℝ)| := by
          rw [hnr_eq]; field_simp [hmR.ne']
  have hB_err : Filter.Tendsto
      (fun m ↦ (l m : ℝ) * (haarPurityRate ρ ((k m : ℝ) / (l m : ℝ)) -
        haarPurityRate ρ κ + haarGaussianC ρ * ((k m : ℝ) / (l m : ℝ) - κ) ^ 2))
      Filter.atTop (𝓝 0) := by
    set C : ℝ := 7 / 2 * (1 / (1 - κ) ^ 2 + 1 / (ρ - κ) ^ 2 + 1 / κ ^ 2 + 1 / (1 - ρ - κ) ^ 2)
    refine squeeze_zero_norm' ?_
      (by simpa using (((hk.abs).pow 3).div_atTop hsqrt_l).const_mul C)
    set δ₁ : ℝ := min κ (min (ρ - κ) (1 - ρ - κ)) / 2
    have hδ₁ : 0 < δ₁ := by
      have : 0 < min κ (min (ρ - κ) (1 - ρ - κ)) :=
        lt_min hκ0 (lt_min (sub_pos.mpr hκρ) (sub_pos.mpr hκ1ρ))
      simp only [δ₁]; positivity
    filter_upwards [hl.eventually_gt_atTop 0,
      hkr0.eventually (Metric.ball_mem_nhds 0 hδ₁)] with m hm hx
    rw [Real.dist_eq, sub_zero] at hx
    have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
    have hbound := abs_haarPurityRate_quad_err_le hρ0 hρ1 hx.le
    rw [show κ + ((k m : ℝ) / (l m : ℝ) - κ) = (k m : ℝ) / (l m : ℝ) by ring] at hbound
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hmR]
    calc (l m : ℝ) * |haarPurityRate ρ ((k m : ℝ) / (l m : ℝ)) - haarPurityRate ρ κ +
          haarGaussianC ρ * ((k m : ℝ) / (l m : ℝ) - κ) ^ 2|
        ≤ (l m : ℝ) * (C * |(k m : ℝ) / (l m : ℝ) - κ| ^ 3) := by gcongr
      _ = C * (|((k m : ℝ) - κ * (l m : ℝ)) / Real.sqrt (l m : ℝ)| ^ 3 /
            Real.sqrt (l m : ℝ)) := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hmR), div_pow, div_div,
            show Real.sqrt (l m : ℝ) ^ 3 * Real.sqrt (l m : ℝ) = (l m : ℝ) ^ 2 by
              calc _ = (Real.sqrt (l m : ℝ) ^ 2) ^ 2 := by ring
                _ = (l m : ℝ) ^ 2 := by rw [Real.sq_sqrt hmR.le],
            show (k m : ℝ) / (l m : ℝ) - κ = ((k m : ℝ) - κ * (l m : ℝ)) / (l m : ℝ) by
              field_simp [hmR.ne'], abs_div, abs_of_pos hmR]
          field_simp [hmR.ne']
  have hexp_lim : Filter.Tendsto
      (fun m ↦ Real.exp ((l m : ℝ) * (haarPurityRate ((n m : ℝ) / (l m : ℝ))
        ((k m : ℝ) / (l m : ℝ)) - haarPurityRate ρ κ +
        haarGaussianC ρ * ((k m : ℝ) / (l m : ℝ) - κ) ^ 2)))
      Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun m ↦ (l m : ℝ) *
        (haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ)) - haarPurityRate ρ κ +
          haarGaussianC ρ * ((k m : ℝ) / (l m : ℝ) - κ) ^ 2)) Filter.atTop (𝓝 0) := by
      have hadd := hA_err.add hB_err; rw [add_zero] at hadd
      exact hadd.congr fun m ↦ by ring
    have he := (Real.continuous_exp.tendsto 0).comp h0; rw [Real.exp_zero] at he
    exact he.congr fun _ ↦ rfl
  have hprod := (((hst.mul hsqrt_lim).mul hsupp).mul hden).mul hexp_lim
  rw [one_mul, one_mul, one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0,
    eventually_regime_indices hl hk_ratio hn_ratio hκ0 hκρ hκ1ρ] with m hm ⟨hkm, hkn, hnkl⟩
  have hmR : (0 : ℝ) < (l m : ℝ) := Nat.cast_pos.mpr hm
  rw [haarAvgTwistedPurity_factorized hkm hkn.le hnkl.le, term1_stirling_exact hkm hkn hnkl,
    haarGaussianA_eq_prefactor hρ0 hρ1 hm, ← haarPurityRate_kappaStar_eq_haarGaussianB hρ0 hρ1,
    show Real.exp ((l m : ℝ) * (haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ)) -
      haarPurityRate ρ κ + haarGaussianC ρ * ((k m : ℝ) / (l m : ℝ) - κ) ^ 2)) =
      Real.exp ((l m : ℝ) * haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ))) /
        Real.exp ((l m : ℝ) * haarPurityRate ρ κ -
          (l m : ℝ) * haarGaussianC ρ * ((k m : ℝ) / (l m : ℝ) - κ) ^ 2) by
      rw [← Real.exp_sub]; congr 1; ring]
  set A1 := stirlingSeqRatio (l m) (n m) (k m)
  set A2 := Real.sqrt ((1 - (k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ)) *
    (1 - (n m : ℝ) / (l m : ℝ)) /
    (((k m : ℝ) / (l m : ℝ)) * ((n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ)) *
      (1 - (n m : ℝ) / (l m : ℝ) - (k m : ℝ) / (l m : ℝ))))
  set A3 := 1 + (-1 : ℝ) ^ (k m) * (((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) /
    ((k m).factorial * (l m - k m).factorial : ℝ)
  set A4 := 1 / (1 + 2 / ((l m).choose (n m) : ℝ))
  set E1 := Real.exp ((l m : ℝ) * haarPurityRate ((n m : ℝ) / (l m : ℝ)) ((k m : ℝ) / (l m : ℝ)))
  set E2 := Real.exp ((l m : ℝ) * haarPurityRate ρ κ -
    (l m : ℝ) * haarGaussianC ρ * ((k m : ℝ) / (l m : ℝ) - κ) ^ 2)
  change A1 * Real.sqrt Real.pi * (A2 / Real.sqrt P₀) * A3 * A4 * (E1 / E2) =
    A1 * (1 / Real.sqrt (2 * (l m : ℝ))) * A2 * E1 *
      (1 + (-1 : ℝ) ^ (k m) * ((((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) /
        (((k m).factorial * (l m - k m).factorial : ℕ) : ℝ))) * A4 /
      (1 / Real.sqrt Real.pi * (1 / Real.sqrt (2 * (l m : ℝ))) * Real.sqrt P₀ * E2)
  rw [show 1 + (-1 : ℝ) ^ (k m) * ((((n m).factorial * (l m - n m).factorial : ℕ) : ℝ) /
      (((k m).factorial * (l m - k m).factorial : ℕ) : ℝ)) = A3 by simp only [A3]; push_cast; ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (l m : ℝ))).ne',
    (Real.sqrt_pos.mpr hP₀).ne', (Real.exp_pos _).ne']

end GaussianAsymptotics

end Papers.arxiv_2309_07956
