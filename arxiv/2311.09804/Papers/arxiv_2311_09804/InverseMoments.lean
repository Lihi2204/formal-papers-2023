module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Inverse Moment Asymptotics for Binomial Distributions

This file formalizes the binomial tail concentration bounds and inverse-moment asymptotic
estimates used in Qunqiang Feng, Shuai Guo, and Zhishui Hu, "Average Jaccard index of random
graphs" (`arXiv:2311.09804`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_09804.binomial_real_abs_sub_ge_le_exp` and
  `Papers.arxiv_2311_09804.measureReal_abs_sub_ge_le_exp_of_hasLaw_binomial`: two-sided
  exponential tail bounds for `Bin(n, p)`.
- `Papers.arxiv_2311_09804.lemma1_binomial_inverse_sq` (and `_binomial`, `_seq` variants):
  second-moment asymptotic `E [(((n + a) * p) / (b + X) - 1) ^ 2] = O(1 / (n * p))` for
  `a ≥ 0`, `b > 0`, as `n * p → ∞`.
- `Papers.arxiv_2311_09804.binomial_inv_moment_asymptotic` (and `_seq` variant): first inverse
  moment asymptotic `∑_{m=1}^n (1 / m) P(X = m) - 1 / (n * p) = O(1 / (n * p) ^ 2)`.
- `Papers.arxiv_2311_09804.lemma2_binomial_inverse_rpow` (and `_binomial`, `_seq`, `_isBigO`
  variants): `(n * p) ^ α * E [(b + X) ^ (-α)] → 1` for `b > 0`, `α > 0`, as `n * p → ∞`.

## Source correspondence

- `main.tex`:
  - Eq. `(7)`: `binomial_inv_moment_asymptotic`.
  - Lemma 1 (`\label{leminverse1}`, eq. `(16)`): `lemma1_binomial_inverse_sq`.
  - Lemma 2: `lemma2_binomial_inverse_rpow`.

## Formalization Notes

None for the formalized statements; in the source proof of `\label{leminverse1}`, the intermediate
bound `((n + a) * p / b) ^ 2 + 1 ≤ 2 * n ^ 2 * p ^ 2` relies implicitly on `b ≥ 1 / √2`, whereas
the formal proof bounds `((n + a) * p / b) ^ 2 + 1 = O((n * p) ^ 2)` directly for all `b > 0`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology unitInterval

namespace Papers.arxiv_2311_09804

/-! ### Exponential tail concentration for binomial laws -/

/-- Two-sided multiplicative Chernoff/Bernstein tail bound for the native binomial law `Bin(n, p)`:
for any `n : ℕ`, `p : unitInterval`, and `ε ≥ 0`,
`Bin(n, p).real {k | ε * (n * p) ≤ |k - n * p|} ≤`
`2 * exp (-ε ^ 2 * (n * p) / (2 * (1 + ε / 3)))`. -/
theorem binomial_real_abs_sub_ge_le_exp (n : ℕ) (p : unitInterval) {ε : ℝ} (hε : 0 ≤ ε) :
    Bin(n, p).real {k : ℕ | ε * ((n : ℝ) * (p : ℝ)) ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3))) := by
  let S : Set ℕ := {k : ℕ | ε * ((n : ℝ) * (p : ℝ)) ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|}
  let Sup : Set ℕ := {k : ℕ | (1 + ε) * ((p : ℝ) * n) ≤ (k : ℝ)}
  let Slow : Set ℕ := {k : ℕ | (k : ℝ) ≤ (1 - ε) * ((p : ℝ) * n)}
  have hsub : S ⊆ Sup ∪ Slow := by
    intro k hk
    simp only [S, mem_ofPred_eq] at hk
    rcases le_abs'.mp hk with h1 | h2
    · right
      simp only [Slow, mem_ofPred_eq]
      linarith
    · left
      simp only [Sup, mem_ofPred_eq]
      linarith
  have hup := ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp n p hε
  have hlow := ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp n p hε
  have hp0 : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hlow_le : Real.exp (-((p : ℝ) * n) * ε ^ 2 / 2) ≤
      Real.exp (-(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : ((p : ℝ) * n) * ε ^ 2 / (2 * (1 + ε / 3)) ≤ ((p : ℝ) * n) * ε ^ 2 / 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hp0 (sq_nonneg ε)) (by positivity) (by linarith)
    have h1 : -((p : ℝ) * n) * ε ^ 2 / 2 = -(((p : ℝ) * n) * ε ^ 2 / 2) := by ring
    have h2 : -(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3)) =
        -(((p : ℝ) * n) * ε ^ 2 / (2 * (1 + ε / 3))) := by ring
    linarith
  have hup_eq : Real.exp (-((p : ℝ) * n) * ε ^ 2 / (2 + 2 * ε / 3)) =
      Real.exp (-(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3))) := by
    congr 1
    ring
  calc
    Bin(n, p).real S ≤ Bin(n, p).real (Sup ∪ Slow) := measureReal_mono hsub
    _ ≤ Bin(n, p).real Sup + Bin(n, p).real Slow := measureReal_union_le _ _
    _ ≤ Real.exp (-((p : ℝ) * n) * ε ^ 2 / (2 + 2 * ε / 3)) +
          Real.exp (-((p : ℝ) * n) * ε ^ 2 / 2) := add_le_add hup hlow
    _ ≤ Real.exp (-(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3))) +
          Real.exp (-(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3))) := by
        rw [hup_eq]
        exact add_le_add le_rfl hlow_le
    _ = 2 * Real.exp (-(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3))) := by ring

/-- Two-sided multiplicative Chernoff/Bernstein tail bound for any `Bin(n, p)`-distributed random
variable `X`. -/
theorem measureReal_abs_sub_ge_le_exp_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε * ((n : ℝ) * (p : ℝ)) ≤ |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-(ε ^ 2) * ((n : ℝ) * (p : ℝ)) / (2 * (1 + ε / 3))) := by
  rw [hX.measureReal_eq
    (p := fun k : ℕ ↦ ε * ((n : ℝ) * (p : ℝ)) ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|) .of_discrete]
  exact binomial_real_abs_sub_ge_le_exp n p hε

/-- Exponential decay dominates arbitrary negative powers along a sequence diverging to `+∞`. -/
theorem isLittleO_exp_neg_one_div_rpow {μ : ℕ → ℝ} (hμ : Tendsto μ atTop atTop)
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (fun n : ℕ ↦ Real.exp (-c * μ n)) =o[atTop] (fun n : ℕ ↦ (μ n) ^ (-s)) := by
  have htend : Tendsto (fun n : ℕ ↦ (μ n) ^ s * Real.exp (-c * μ n)) atTop (𝓝 0) :=
    (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp hμ
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine htend.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with n hn
    rw [Real.rpow_neg hn.le, div_inv_eq_mul]
    ring
  · filter_upwards [hμ.eventually_gt_atTop 0] with n hn h0
    exfalso
    exact (Real.rpow_pos_of_pos hn (-s)).ne' h0

/-! ### Private binomial expectation and variance helpers -/

private lemma integral_natCast_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂Bin(n, p) = (n : ℝ) * (p : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [integral_of_hasLaw_binomial hcast, mul_comm]

private lemma integral_sq_sub_mean_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 ∂Bin(n, p) =
      (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hmeas : Measurable (fun x : ℝ ↦ (x - (n : ℝ) * (p : ℝ)) ^ 2) :=
    (measurable_id.sub measurable_const).pow_const 2
  have hmap : ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 ∂Bin(n, p) =
      ∫ x : ℝ, (x - (n : ℝ) * (p : ℝ)) ^ 2 ∂Bin(ℝ, n, p) := by
    change ∫ k : ℕ, (fun x : ℝ ↦ (x - (n : ℝ) * (p : ℝ)) ^ 2) ((Nat.cast : ℕ → ℝ) k) ∂Bin(n, p) =
      _
    exact hcast.integral_comp hmeas.stronglyMeasurable.aestronglyMeasurable
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) := by
    simpa only [id_eq, mul_comm] using integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))
  have hvar := variance_eq_integral (μ := Bin(ℝ, n, p)) aemeasurable_id
  simp only [id_eq, hmean] at hvar
  rw [hmap, ← hvar]
  exact TauCeti.Probability.variance_id_map_cast_binomial n p

private lemma integral_sq_sub_mean_binomial_le (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 ∂Bin(n, p) ≤ (n : ℝ) * (p : ℝ) := by
  rw [integral_sq_sub_mean_binomial]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 hp0
  calc
    (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) ≤ (p : ℝ) * 1 * (n : ℝ) := by
      gcongr
    _ = (n : ℝ) * (p : ℝ) := by ring

private lemma integral_binomial_eq_sum_measureReal (n : ℕ) (p : unitInterval) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂Bin(n, p) = ∑ k ∈ Finset.Iic n, (Bin(n, p)).real {k} * f k := by
  rw [integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomial_real_singleton, smul_eq_mul]

private lemma sum_Iic_binomial_real (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic n, (Bin(n, p)).real {k} = 1 := by
  have h1 := integral_binomial_eq_sum_measureReal n p (fun _ ↦ 1)
  simpa using h1.symm

private lemma sum_Iic_mul_natCast_binomial_real (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic n, (Bin(n, p)).real {k} * (k : ℝ) = (n : ℝ) * (p : ℝ) := by
  rw [← integral_binomial_eq_sum_measureReal]
  exact integral_natCast_binomial n p

private lemma sum_Iic_eq_zero_add_Icc (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Iic n, g k = g 0 + ∑ k ∈ Finset.Icc 1 n, g k := by
  have hset : Finset.Iic n = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert]
  simp

private lemma eventually_exp_neg_mul_le_inv_rpow {μ : ℕ → ℝ} (hμ : Tendsto μ atTop atTop)
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∀ᶠ n in atTop, Real.exp (-c * μ n) ≤ (μ n) ^ (-s) := by
  have htend : Tendsto (fun n : ℕ ↦ (μ n) ^ s * Real.exp (-c * μ n)) atTop (𝓝 0) :=
    (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp hμ
  filter_upwards [htend.eventually (gt_mem_nhds one_pos), hμ.eventually_gt_atTop 0] with n hn hpos
  rw [Real.rpow_neg hpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hpos s)]
  linarith [mul_comm ((μ n) ^ s) (Real.exp (-c * μ n))]

/-! ### Second-moment inverse asymptotic -/

/-- Second-moment inverse asymptotic directly on `Bin(m n, p n)` for any trial sequence
`m : ℕ → ℕ` with `m n * p n → ∞`. -/
theorem lemma1_binomial_inverse_sq_seq_binomial
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦
        ∫ k : ℕ, ((((m n : ℝ) + a) * (p n : ℝ)) / (b + (k : ℝ)) - 1) ^ 2 ∂Bin(m n, p n))
      =O[atTop] (fun n : ℕ ↦ 1 / ((m n : ℝ) * (p n : ℝ))) := by
  let μ : ℕ → ℝ := fun n ↦ (m n : ℝ) * (p n : ℝ)
  have hexp3 := eventually_exp_neg_mul_le_inv_rpow hp (c := (1 / 32 : ℝ)) (by norm_num) 3
  have hexp1 := eventually_exp_neg_mul_le_inv_rpow hp (c := (1 / 32 : ℝ)) (by norm_num) 1
  have hbound : ∀ᶠ n in atTop,
      ‖∫ k : ℕ, ((((m n : ℝ) + a) * (p n : ℝ)) / (b + (k : ℝ)) - 1) ^ 2 ∂Bin(m n, p n)‖ ≤
        (8 + 8 * (b + a) ^ 2 + (3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) * ‖1 / μ n‖ := by
    filter_upwards [hp.eventually_ge_atTop (max 1 (2 * a)), hexp3, hexp1] with n hn hexp3n hexp1n
    have hμ1 : 1 ≤ μ n := le_trans (le_max_left _ _) hn
    have hμa : 2 * a ≤ μ n := le_trans (le_max_right _ _) hn
    have hμpos : 0 < μ n := lt_of_lt_of_le zero_lt_one hμ1
    let M : ℝ := ((m n : ℝ) + a) * (p n : ℝ)
    have hM_ge : μ n ≤ M := by
      dsimp only [M, μ]
      nlinarith [unitInterval.nonneg (p n)]
    have hM_le : M ≤ μ n + a := by
      dsimp only [M, μ]
      nlinarith [unitInterval.le_one (p n)]
    have hMpos : 0 < M := lt_of_lt_of_le hμpos hM_ge
    let A : Set ℕ := {k : ℕ | (1 / 2 : ℝ) * M ≤ b + (k : ℝ)}
    have hAc_sub : Aᶜ ⊆ {k : ℕ | (k : ℝ) ≤ (1 - 1 / 4 : ℝ) * ((p n : ℝ) * m n)} := by
      intro k hk
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hk ⊢
      have h1 : (1 / 2 : ℝ) * M ≤ (1 / 2 : ℝ) * (μ n + a) := by linarith
      have h2 : (k : ℝ) < (1 / 2 : ℝ) * μ n + a / 2 - b := by linarith
      have h3 : (1 - 1 / 4 : ℝ) * ((p n : ℝ) * m n) = (3 / 4 : ℝ) * μ n := by
        dsimp only [μ]
        ring
      rw [h3]
      linarith
    have htail : Bin(m n, p n).real Aᶜ ≤ Real.exp (-(1 / 32 : ℝ) * μ n) := by
      have hch := ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp (m n) (p n)
        (δ := 1 / 4) (by norm_num)
      refine (measureReal_mono hAc_sub).trans (hch.trans_eq ?_)
      congr 1
      dsimp only [μ]
      ring
    have hpt : ∀ k : ℕ,
        (M / (b + (k : ℝ)) - 1) ^ 2 ≤
          4 * ((b + (k : ℝ)) / M - 1) ^ 2 +
            ((M / b) ^ 2 + 1) * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) k := by
      intro k
      have hbk : 0 < b + (k : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg k)
      by_cases hk : k ∈ A
      · have hk_le : M / (b + (k : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ hbk]
          have hk' : (1 / 2 : ℝ) * M ≤ b + (k : ℝ) := hk
          linarith
        have hsq : (M / (b + (k : ℝ))) ^ 2 ≤ 4 := by nlinarith [div_nonneg hMpos.le hbk.le]
        have hid : M / (b + (k : ℝ)) - 1 =
            -(M / (b + (k : ℝ))) * ((b + (k : ℝ)) / M - 1) := by
          field_simp [hbk.ne', hMpos.ne']
          ring
        have hnot : k ∉ Aᶜ := fun h ↦ h hk
        rw [indicator_of_notMem hnot, mul_zero, add_zero, hid, mul_pow, neg_sq]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · have hk' : k ∈ Aᶜ := hk
        rw [indicator_of_mem hk', mul_one]
        have h0 : 0 ≤ M / (b + (k : ℝ)) := div_nonneg hMpos.le hbk.le
        have hle : M / (b + (k : ℝ)) ≤ M / b :=
          div_le_div_of_nonneg_left hMpos.le hb (le_add_of_nonneg_right (Nat.cast_nonneg k))
        have hsq : (M / (b + (k : ℝ)) - 1) ^ 2 ≤ (M / b) ^ 2 + 1 := by
          have h1 : (M / (b + (k : ℝ)) - 1) ^ 2 ≤ (M / (b + (k : ℝ))) ^ 2 + 1 := by nlinarith
          have h2 : (M / (b + (k : ℝ))) ^ 2 ≤ (M / b) ^ 2 := by nlinarith
          linarith
        have h4 : 0 ≤ 4 * ((b + (k : ℝ)) / M - 1) ^ 2 := by positivity
        linarith
    have hint_lhs : Integrable (fun k : ℕ ↦ (M / (b + (k : ℝ)) - 1) ^ 2) Bin(m n, p n) :=
      integrable_binomial _
    have hint1 : Integrable (fun k : ℕ ↦ 4 * ((b + (k : ℝ)) / M - 1) ^ 2) Bin(m n, p n) :=
      integrable_binomial _
    have hint2 : Integrable (fun k : ℕ ↦ ((M / b) ^ 2 + 1) * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) k)
        Bin(m n, p n) := integrable_binomial _
    have hint_eq :
        ∫ k : ℕ, (((M / b) ^ 2 + 1) * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) k) ∂Bin(m n, p n) =
          ((M / b) ^ 2 + 1) * Bin(m n, p n).real Aᶜ := by
      rw [integral_const_mul, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul,
        mul_one]
    have hint_main :
        ∫ k : ℕ, (4 * ((b + (k : ℝ)) / M - 1) ^ 2) ∂Bin(m n, p n) ≤
          (8 + 8 * (b + a) ^ 2) / μ n := by
      have hba : (b - a * (p n : ℝ)) ^ 2 ≤ (b + a) ^ 2 := by
        have hp0 : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
        have hp1 : (p n : ℝ) ≤ 1 := unitInterval.le_one (p n)
        have h1 : -(b + a) ≤ b - a * (p n : ℝ) := by nlinarith
        have h2 : b - a * (p n : ℝ) ≤ b + a := by nlinarith
        nlinarith
      have hpt2 : ∀ k : ℕ,
          4 * ((b + (k : ℝ)) / M - 1) ^ 2 ≤
            (8 / (μ n) ^ 2) * (((k : ℝ) - μ n) ^ 2 + (b + a) ^ 2) := by
        intro k
        have hsub : (b + (k : ℝ)) / M - 1 =
            (((k : ℝ) - μ n) + (b - a * (p n : ℝ))) / M := by
          have hM_eq : M = μ n + a * (p n : ℝ) := by
            dsimp only [M, μ]
            ring
          field_simp [hMpos.ne']
          linarith
        rw [hsub, div_pow]
        have hsq : (((k : ℝ) - μ n) + (b - a * (p n : ℝ))) ^ 2 ≤
            2 * (((k : ℝ) - μ n) ^ 2 + (b - a * (p n : ℝ)) ^ 2) := by
          nlinarith [sq_nonneg (((k : ℝ) - μ n) - (b - a * (p n : ℝ)))]
        have hM2 : (μ n) ^ 2 ≤ M ^ 2 := by nlinarith
        calc
          4 * ((((k : ℝ) - μ n) + (b - a * (p n : ℝ))) ^ 2 / M ^ 2)
              ≤ 4 * (2 * (((k : ℝ) - μ n) ^ 2 + (b + a) ^ 2) / M ^ 2) := by
                gcongr
                linarith
          _ = 8 * (((k : ℝ) - μ n) ^ 2 + (b + a) ^ 2) / M ^ 2 := by ring
          _ ≤ 8 * (((k : ℝ) - μ n) ^ 2 + (b + a) ^ 2) / (μ n) ^ 2 := by
                gcongr
          _ = (8 / (μ n) ^ 2) * (((k : ℝ) - μ n) ^ 2 + (b + a) ^ 2) := by ring
      have hint_rhs :
          Integrable (fun k : ℕ ↦ (8 / (μ n) ^ 2) * (((k : ℝ) - μ n) ^ 2 + (b + a) ^ 2))
            Bin(m n, p n) := integrable_binomial _
      have hle1 := integral_mono hint1 hint_rhs hpt2
      have hrhs_eq :
          ∫ k : ℕ, (8 / (μ n) ^ 2) * (((k : ℝ) - μ n) ^ 2 + (b + a) ^ 2) ∂Bin(m n, p n) =
            (8 / (μ n) ^ 2) *
              ((∫ k : ℕ, ((k : ℝ) - μ n) ^ 2 ∂Bin(m n, p n)) + (b + a) ^ 2) := by
        rw [integral_const_mul, integral_add (integrable_binomial _) (integrable_const _),
          integral_const, probReal_univ, one_smul]
      rw [hrhs_eq] at hle1
      have hvar := integral_sq_sub_mean_binomial_le (m n) (p n)
      have hμ2 : 1 / (μ n) ^ 2 ≤ 1 / μ n := by
        rw [div_le_div_iff₀ (pow_pos hμpos 2) hμpos]
        nlinarith
      calc
        ∫ k : ℕ, 4 * ((b + (k : ℝ)) / M - 1) ^ 2 ∂Bin(m n, p n)
            ≤ (8 / (μ n) ^ 2) * (μ n + (b + a) ^ 2) :=
              hle1.trans (by gcongr)
        _ = 8 / μ n + 8 * (b + a) ^ 2 * (1 / (μ n) ^ 2) := by
              field_simp [hμpos.ne']
        _ ≤ 8 / μ n + 8 * (b + a) ^ 2 * (1 / μ n) := by
              gcongr
        _ = (8 + 8 * (b + a) ^ 2) / μ n := by ring
    have htail_bound :
        ((M / b) ^ 2 + 1) * Bin(m n, p n).real Aᶜ ≤
          ((3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) / μ n := by
      have hM_sq : M ^ 2 ≤ 2 * (μ n) ^ 2 + 2 * a ^ 2 := by
        nlinarith [sq_nonneg (μ n - a)]
      have hM_b : (M / b) ^ 2 + 1 ≤
          2 * (μ n) ^ 2 / b ^ 2 + (2 * a ^ 2 / b ^ 2 + 1) := by
        rw [div_pow]
        have hdiv_le : M ^ 2 / b ^ 2 ≤ (2 * (μ n) ^ 2 + 2 * a ^ 2) / b ^ 2 :=
          div_le_div_of_nonneg_right hM_sq (sq_nonneg b)
        rw [add_div] at hdiv_le
        linarith
      have hprod1 : (μ n) ^ 2 * Real.exp (-(1 / 32 : ℝ) * μ n) ≤ 1 / μ n := by
        have h1 : Real.exp (-(1 / 32 : ℝ) * μ n) ≤ (μ n) ^ (-3 : ℝ) := hexp3n
        rw [Real.rpow_neg hμpos.le,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have h2 : (μ n) ^ 2 * (μ n ^ 3)⁻¹ = 1 / μ n := by
          field_simp [hμpos.ne']
        calc
          (μ n) ^ 2 * Real.exp (-(1 / 32 : ℝ) * μ n) ≤ (μ n) ^ 2 * (μ n ^ 3)⁻¹ := by
            gcongr
          _ = 1 / μ n := h2
      have hprod2 : Real.exp (-(1 / 32 : ℝ) * μ n) ≤ 1 / μ n := by
        simpa [μ, Real.rpow_neg hμpos.le, one_div] using hexp1n
      have hnonneg : 0 ≤ (M / b) ^ 2 + 1 := by positivity
      calc
        ((M / b) ^ 2 + 1) * Bin(m n, p n).real Aᶜ
            ≤ (2 * (μ n) ^ 2 / b ^ 2 + (2 * a ^ 2 / b ^ 2 + 1)) *
                Real.exp (-(1 / 32 : ℝ) * μ n) := by
              exact mul_le_mul hM_b htail measureReal_nonneg (by positivity)
        _ = (2 / b ^ 2) * ((μ n) ^ 2 * Real.exp (-(1 / 32 : ℝ) * μ n)) +
              (2 * a ^ 2 / b ^ 2 + 1) * Real.exp (-(1 / 32 : ℝ) * μ n) := by ring
        _ ≤ (2 / b ^ 2) * (1 / μ n) + (2 * a ^ 2 / b ^ 2 + 1) * (1 / μ n) := by
              gcongr
        _ ≤ ((3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) / μ n := by
              have hle : 2 / b ^ 2 + (2 * a ^ 2 / b ^ 2 + 1) ≤
                  (3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1 := by
                have hnum : (2 : ℝ) + 2 * a ^ 2 ≤ 3 + 4 * a + 2 * a ^ 2 := by linarith
                have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg b)
                rw [add_div] at hdiv
                linarith
              calc
                (2 / b ^ 2) * (1 / μ n) + (2 * a ^ 2 / b ^ 2 + 1) * (1 / μ n)
                    = (2 / b ^ 2 + (2 * a ^ 2 / b ^ 2 + 1)) * (1 / μ n) := by ring
                _ ≤ ((3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) * (1 / μ n) := by
                    gcongr
                _ = ((3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) / μ n := by ring
    have htotal :
        ∫ k : ℕ, (M / (b + (k : ℝ)) - 1) ^ 2 ∂Bin(m n, p n) ≤
          (8 + 8 * (b + a) ^ 2 + (3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) * (1 / μ n) := by
      have hint12 :
          Integrable (fun k : ℕ ↦ 4 * ((b + (k : ℝ)) / M - 1) ^ 2 +
            ((M / b) ^ 2 + 1) * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) k) Bin(m n, p n) :=
        integrable_binomial _
      have hmono := integral_mono hint_lhs hint12 hpt
      rw [integral_add hint1 hint2, hint_eq] at hmono
      calc
        ∫ k : ℕ, (M / (b + (k : ℝ)) - 1) ^ 2 ∂Bin(m n, p n)
            ≤ (8 + 8 * (b + a) ^ 2) / μ n + ((3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) / μ n :=
              hmono.trans (add_le_add hint_main htail_bound)
        _ = (8 + 8 * (b + a) ^ 2 + (3 + 4 * a + 2 * a ^ 2) / b ^ 2 + 1) * (1 / μ n) := by ring
    have hint_nonneg :
        0 ≤ ∫ k : ℕ, (M / (b + (k : ℝ)) - 1) ^ 2 ∂Bin(m n, p n) :=
      integral_nonneg fun k ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hint_nonneg, Real.norm_of_nonneg (by positivity)]
    exact htotal
  exact Asymptotics.isBigO_iff.mpr ⟨_, hbound⟩

/-- Concrete `Bin(n, p n)` measure version of the second-moment inverse asymptotic. -/
theorem lemma1_binomial_inverse_sq_binomial
    {p : ℕ → unitInterval} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦
        ∫ k : ℕ, ((((n : ℝ) + a) * (p n : ℝ)) / (b + (k : ℝ)) - 1) ^ 2 ∂Bin(n, p n))
      =O[atTop] (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ))) :=
  lemma1_binomial_inverse_sq_seq_binomial ha hb hp

/-- Second-moment inverse asymptotic for any varying sequence of binomial random variables
`X n ~ Bin(m n, p n)` with `m n * p n → ∞`. -/
theorem lemma1_binomial_inverse_sq_seq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : (n : ℕ) → Ω n → ℕ} {m : ℕ → ℕ} {p : ℕ → unitInterval}
    (hX : ∀ n, HasLaw (X n) Bin(m n, p n) (P n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦
        ∫ ω, ((((m n : ℝ) + a) * (p n : ℝ)) / (b + (X n ω : ℝ)) - 1) ^ 2 ∂(P n))
      =O[atTop] (fun n : ℕ ↦ 1 / ((m n : ℝ) * (p n : ℝ))) := by
  have heq : (fun n : ℕ ↦
        ∫ ω, ((((m n : ℝ) + a) * (p n : ℝ)) / (b + (X n ω : ℝ)) - 1) ^ 2 ∂(P n)) =
      (fun n : ℕ ↦
        ∫ k : ℕ, ((((m n : ℝ) + a) * (p n : ℝ)) / (b + (k : ℝ)) - 1) ^ 2 ∂Bin(m n, p n)) := by
    ext n
    exact (hX n).integral_comp
      (f := fun k : ℕ ↦ ((((m n : ℝ) + a) * (p n : ℝ)) / (b + (k : ℝ)) - 1) ^ 2)
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  rw [heq]
  exact lemma1_binomial_inverse_sq_seq_binomial ha hb hp

/-- Second-moment inverse asymptotic for any sequence of `Bin(n, p n)` random variables:
for fixed constants `a ≥ 0` and `b > 0`, as `n * p n → ∞`,
`E [(((n + a) * p n) / (b + X n) - 1) ^ 2] = O(1 / (n * p n))`. -/
theorem lemma1_binomial_inverse_sq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : (n : ℕ) → Ω n → ℕ} {p : ℕ → unitInterval}
    (hX : ∀ n, HasLaw (X n) Bin(n, p n) (P n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦ ∫ ω, ((((n : ℝ) + a) * (p n : ℝ)) / (b + (X n ω : ℝ)) - 1) ^ 2 ∂(P n))
      =O[atTop] (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ))) :=
  lemma1_binomial_inverse_sq_seq hX ha hb hp

/-! ### First inverse moment asymptotic -/

/-- First inverse moment asymptotic for `Bin(m n, p n)` as `m n * p n → ∞`:
`∑_{k=1}^{m n} (1 / k) * Bin(m n, p n).real {k} - 1 / (m n * p n) = O(1 / (m n * p n) ^ 2)`. -/
theorem binomial_inv_moment_asymptotic_seq
    {m : ℕ → ℕ} {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 (m n), (1 / (k : ℝ)) * (Bin(m n, p n)).real {k}) -
        1 / ((m n : ℝ) * (p n : ℝ)))
      =O[atTop] (fun n : ℕ ↦ 1 / ((m n : ℝ) * (p n : ℝ)) ^ 2) := by
  let μ : ℕ → ℝ := fun n ↦ (m n : ℝ) * (p n : ℝ)
  have hexp1 := eventually_exp_neg_mul_le_inv_rpow hp (c := (1 : ℝ)) one_pos 2
  have hexp8 := eventually_exp_neg_mul_le_inv_rpow hp (c := (1 / 8 : ℝ)) (by norm_num) 2
  have hbound : ∀ᶠ n in atTop,
      ‖(∑ k ∈ Finset.Icc 1 (m n), (1 / (k : ℝ)) * (Bin(m n, p n)).real {k}) - 1 / μ n‖ ≤
        5 * ‖1 / (μ n) ^ 2‖ := by
    filter_upwards [hp.eventually_ge_atTop 1, hexp1, hexp8] with n hμ1 hexp1n hexp8n
    have hμpos : 0 < μ n := lt_of_lt_of_le zero_lt_one hμ1
    let w : ℕ → ℝ := fun k ↦ (Bin(m n, p n)).real {k}
    have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ measureReal_nonneg
    have hsum1 : ∑ k ∈ Finset.Icc 1 (m n), w k = 1 - w 0 := by
      have h := sum_Iic_eq_zero_add_Icc (m n) w
      rw [sum_Iic_binomial_real] at h
      linarith
    have hlin : ∑ k ∈ Finset.Icc 1 (m n), (μ n - (k : ℝ)) * w k = -μ n * w 0 := by
      have hIic : ∑ k ∈ Finset.Iic (m n), (μ n - (k : ℝ)) * w k = 0 := by
        calc
          ∑ k ∈ Finset.Iic (m n), (μ n - (k : ℝ)) * w k
              = μ n * (∑ k ∈ Finset.Iic (m n), w k) -
                  ∑ k ∈ Finset.Iic (m n), w k * (k : ℝ) := by
                simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = μ n * 1 - μ n := by
                rw [sum_Iic_binomial_real, sum_Iic_mul_natCast_binomial_real]
          _ = 0 := by ring
      have hsplit := sum_Iic_eq_zero_add_Icc (m n) (fun k ↦ (μ n - (k : ℝ)) * w k)
      rw [hIic, Nat.cast_zero, sub_zero] at hsplit
      linarith
    have halg :
        (∑ k ∈ Finset.Icc 1 (m n), (1 / (k : ℝ)) * w k) - 1 / μ n =
          -2 * w 0 / μ n +
            ∑ k ∈ Finset.Icc 1 (m n),
              ((μ n - (k : ℝ)) ^ 2 / ((μ n) ^ 2 * (k : ℝ))) * w k := by
      have hsplit_sum :
          (∑ k ∈ Finset.Icc 1 (m n), (1 / (k : ℝ)) * w k) - 1 / μ n =
            (∑ k ∈ Finset.Icc 1 (m n), (1 / (k : ℝ) - 1 / μ n) * w k) - w 0 / μ n := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
        ring
      rw [hsplit_sum]
      have hterm :
          ∑ k ∈ Finset.Icc 1 (m n), (1 / (k : ℝ) - 1 / μ n) * w k =
            (1 / (μ n) ^ 2) * (∑ k ∈ Finset.Icc 1 (m n), (μ n - (k : ℝ)) * w k) +
              ∑ k ∈ Finset.Icc 1 (m n),
                ((μ n - (k : ℝ)) ^ 2 / ((μ n) ^ 2 * (k : ℝ))) * w k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        field_simp [hkpos.ne', hμpos.ne']
        ring
      rw [hterm, hlin]
      field_simp [hμpos.ne']
      ring
    have hw0_bound : w 0 ≤ Real.exp (-μ n) := by
      have h1p : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
      have hle : 1 - (p n : ℝ) ≤ Real.exp (-(p n : ℝ)) := by
        linarith [Real.add_one_le_exp (-(p n : ℝ))]
      calc
        w 0 = (1 - (p n : ℝ)) ^ m n := binomial_real_zero (m n) (p n)
        _ ≤ (Real.exp (-(p n : ℝ))) ^ m n := pow_le_pow_left₀ h1p hle (m n)
        _ = Real.exp (-μ n) := by
            rw [← Real.exp_nat_mul]
            congr 1
            dsimp only [μ]
            ring
    have hw0_abs : |-2 * w 0 / μ n| ≤ 2 / (μ n) ^ 2 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg (hw_nn 0),
        abs_of_pos hμpos]
      have hdiv : 2 * w 0 / μ n ≤ 2 * w 0 := div_le_self (by positivity) hμ1
      have h2exp : Real.exp (-μ n) ≤ 1 / (μ n) ^ 2 := by
        have h1 : Real.exp (-(1 : ℝ) * μ n) ≤ (μ n) ^ (-2 : ℝ) := hexp1n
        rw [neg_one_mul, Real.rpow_neg hμpos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div] at h1
        exact h1
      calc
        2 * w 0 / μ n ≤ 2 * w 0 := hdiv
        _ ≤ 2 * Real.exp (-μ n) := by gcongr
        _ ≤ 2 * (1 / (μ n) ^ 2) := by gcongr
        _ = 2 / (μ n) ^ 2 := by ring
    let f : ℕ → ℝ := fun k ↦ ((μ n - (k : ℝ)) ^ 2 / ((μ n) ^ 2 * (k : ℝ))) * w k
    have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by positivity
    have hsplit_filter := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m n))
      (fun k : ℕ ↦ μ n / 2 ≤ (k : ℝ)) f
    have hgood :
        ∑ k ∈ (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ μ n / 2 ≤ (k : ℝ)), f k ≤
          2 / (μ n) ^ 2 := by
      have hpt : ∀ k ∈ (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ μ n / 2 ≤ (k : ℝ)),
          f k ≤ (2 / (μ n) ^ 3) * (((k : ℝ) - μ n) ^ 2 * w k) := by
        intro k hk
        have hk1 : μ n / 2 ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
        have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
        have hinv : 1 / (k : ℝ) ≤ 2 / μ n := by
          rw [div_le_div_iff₀ hkpos hμpos]
          linarith
        have hsq : (μ n - (k : ℝ)) ^ 2 = ((k : ℝ) - μ n) ^ 2 := by ring
        dsimp only [f]
        rw [hsq]
        have heq1 : ((k : ℝ) - μ n) ^ 2 / ((μ n) ^ 2 * (k : ℝ)) * w k =
            (1 / (k : ℝ)) * (((k : ℝ) - μ n) ^ 2 / (μ n) ^ 2 * w k) := by ring
        have heq2 : (2 / (μ n) ^ 3) * (((k : ℝ) - μ n) ^ 2 * w k) =
            (2 / μ n) * (((k : ℝ) - μ n) ^ 2 / (μ n) ^ 2 * w k) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
      have hle_filter := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hle_filter
      have hsub_iic :
          (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ μ n / 2 ≤ (k : ℝ)) ⊆ Finset.Iic (m n) :=
        (Finset.filter_subset _ _).trans Finset.Icc_subset_Iic_self
      have hle_iic :
          ∑ k ∈ (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ μ n / 2 ≤ (k : ℝ)),
              ((k : ℝ) - μ n) ^ 2 * w k ≤
            ∑ k ∈ Finset.Iic (m n), ((k : ℝ) - μ n) ^ 2 * w k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_iic (fun _ _ _ ↦ by positivity)
      have hvar_eq :
          ∑ k ∈ Finset.Iic (m n), ((k : ℝ) - μ n) ^ 2 * w k ≤ μ n := by
        have h := integral_sq_sub_mean_binomial_le (m n) (p n)
        rw [integral_binomial_eq_sum_measureReal] at h
        simpa [w, μ, mul_comm] using h
      calc
        ∑ k ∈ (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ μ n / 2 ≤ (k : ℝ)), f k
            ≤ (2 / (μ n) ^ 3) *
                ∑ k ∈ Finset.Iic (m n), ((k : ℝ) - μ n) ^ 2 * w k :=
              hle_filter.trans (mul_le_mul_of_nonneg_left hle_iic (by positivity))
        _ ≤ (2 / (μ n) ^ 3) * μ n := mul_le_mul_of_nonneg_left hvar_eq (by positivity)
        _ = 2 / (μ n) ^ 2 := by
            field_simp [hμpos.ne']
    have hbad :
        ∑ k ∈ (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ ¬ μ n / 2 ≤ (k : ℝ)), f k ≤
          1 / (μ n) ^ 2 := by
      let S : Set ℕ := {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2 : ℝ) * ((p n : ℝ) * m n)}
      have hpt : ∀ k ∈ (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ ¬ μ n / 2 ≤ (k : ℝ)),
          f k ≤ w k * S.indicator (fun _ ↦ (1 : ℝ)) k := by
        intro k hk
        rw [Finset.mem_filter] at hk
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk.1).1
        have hk_lt : (k : ℝ) < μ n / 2 := not_le.mp hk.2
        have hk_mem : k ∈ S := by
          simp only [S, mem_ofPred_eq]
          have : (1 - 1 / 2 : ℝ) * ((p n : ℝ) * m n) = μ n / 2 := by dsimp only [μ]; ring
          linarith
        rw [indicator_of_mem hk_mem, mul_one]
        have hsq_le : (μ n - (k : ℝ)) ^ 2 ≤ (μ n) ^ 2 := by nlinarith
        have hden : (μ n) ^ 2 ≤ (μ n) ^ 2 * (k : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hk_ge1
        have hdiv_le : (μ n - (k : ℝ)) ^ 2 / ((μ n) ^ 2 * (k : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        dsimp only [f]
        exact mul_le_of_le_one_left (hw_nn k) hdiv_le
      have hsub_iic :
          (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ ¬ μ n / 2 ≤ (k : ℝ)) ⊆ Finset.Iic (m n) :=
        (Finset.filter_subset _ _).trans Finset.Icc_subset_Iic_self
      have hle_iic :
          ∑ k ∈ (Finset.Icc 1 (m n)).filter (fun k : ℕ ↦ ¬ μ n / 2 ≤ (k : ℝ)),
              w k * S.indicator (fun _ ↦ (1 : ℝ)) k ≤
            ∑ k ∈ Finset.Iic (m n), w k * S.indicator (fun _ ↦ (1 : ℝ)) k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_iic
          (fun k _ _ ↦ mul_nonneg (hw_nn k) (indicator_nonneg (fun _ _ ↦ zero_le_one) k))
      have hint_S :
          ∑ k ∈ Finset.Iic (m n), w k * S.indicator (fun _ ↦ (1 : ℝ)) k =
            (Bin(m n, p n)).real S := by
        rw [← integral_binomial_eq_sum_measureReal, integral_indicator .of_discrete,
          setIntegral_const, smul_eq_mul, mul_one]
      have hch := ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp (m n) (p n)
        (δ := 1 / 2) (by norm_num)
      have hch' : (Bin(m n, p n)).real S ≤ Real.exp (-(1 / 8 : ℝ) * μ n) := by
        refine hch.trans_eq ?_
        congr 1
        dsimp only [μ]
        ring
      have h8 : Real.exp (-(1 / 8 : ℝ) * μ n) ≤ 1 / (μ n) ^ 2 := by
        have h1 : Real.exp (-(1 / 8 : ℝ) * μ n) ≤ (μ n) ^ (-2 : ℝ) := hexp8n
        rw [Real.rpow_neg hμpos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div] at h1
        exact h1
      exact (Finset.sum_le_sum hpt).trans (hle_iic.trans (hint_S.symm ▸ hch'.trans h8))
    have hsum_pos :
        0 ≤ ∑ k ∈ Finset.Icc 1 (m n), f k :=
      Finset.sum_nonneg fun k _ ↦ hf_nn k
    have hsum_le : ∑ k ∈ Finset.Icc 1 (m n), f k ≤ 3 / (μ n) ^ 2 :=
      (hsplit_filter.symm.le.trans (add_le_add hgood hbad)).trans_eq (by ring)
    rw [halg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc
      |-2 * w 0 / μ n + ∑ k ∈ Finset.Icc 1 (m n), f k|
          ≤ |-2 * w 0 / μ n| + |∑ k ∈ Finset.Icc 1 (m n), f k| := abs_add_le _ _
      _ = |-2 * w 0 / μ n| + ∑ k ∈ Finset.Icc 1 (m n), f k := by
            rw [abs_of_nonneg hsum_pos]
      _ ≤ 2 / (μ n) ^ 2 + 3 / (μ n) ^ 2 := add_le_add hw0_abs hsum_le
      _ = 5 * (1 / (μ n) ^ 2) := by ring
  exact Asymptotics.isBigO_iff.mpr ⟨5, hbound⟩

/-- First inverse moment asymptotic for `Bin(n, p n)`:
`∑_{m=1}^n (1 / m) * Bin(n, p n).real {m} - 1 / (n * p n) = O(1 / (n * p n) ^ 2)`. -/
theorem binomial_inv_moment_asymptotic
    {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦ (∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) * (Bin(n, p n)).real {m}) -
        1 / ((n : ℝ) * (p n : ℝ)))
      =O[atTop] (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ)) ^ 2) :=
  binomial_inv_moment_asymptotic_seq hp

/-! ### Inverse real-power moment asymptotic -/

/-- Inverse real-power moment asymptotic directly on `Bin(m n, p n)` for `b > 0`, `α > 0`, and
any trial sequence `m : ℕ → ℕ` with `m n * p n → ∞`. -/
theorem lemma2_binomial_inverse_rpow_seq_binomial
    {m : ℕ → ℕ} {p : ℕ → unitInterval} {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hp : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ((m n : ℝ) * (p n : ℝ)) ^ α * ∫ k : ℕ, (b + (k : ℝ)) ^ (-α) ∂Bin(m n, p n))
      atTop (𝓝 1) := by
  let μ : ℕ → ℝ := fun n ↦ (m n : ℝ) * (p n : ℝ)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    have hcont : ContinuousAt (fun ε : ℝ ↦ (1 + ε) ^ (-α)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
    have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ (-α)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hpos_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hεpos, hεl⟩ := (hpos_ev.and (hlim.eventually (lt_mem_nhds hl))).exists
    have hε2pos : 0 < ε / 2 := half_pos hεpos
    have hrate : 0 < (ε / 2) ^ 2 / (2 + 2 * (ε / 2) / 3) := by positivity
    have htail0 :
        Tendsto (fun n : ℕ ↦ Real.exp (-μ n * (ε / 2) ^ 2 / (2 + 2 * (ε / 2) / 3)))
          atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp <|
        (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hrate)).mpr hp
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, μ]
      congr 1
      ring
    have hlim_low :
        Tendsto (fun n : ℕ ↦
            (1 + ε) ^ (-α) * (1 - Real.exp (-μ n * (ε / 2) ^ 2 / (2 + 2 * (ε / 2) / 3))))
          atTop (𝓝 ((1 + ε) ^ (-α))) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htail0).const_mul ((1 + ε) ^ (-α))
    filter_upwards [hp.eventually_gt_atTop 0, hp.eventually_ge_atTop (2 * b / ε),
      hlim_low.eventually (lt_mem_nhds hεl)] with n hμpos hμb hln
    have hbeps : b ≤ (ε / 2) * μ n := by
      have := mul_le_mul_of_nonneg_left hμb hε2pos.le
      have heq : (ε / 2) * (2 * b / ε) = b := by field_simp [hεpos.ne']
      linarith
    let S₂ : Set ℕ := {k : ℕ | (k : ℝ) ≤ (1 + ε / 2) * μ n}
    have hpt : ∀ k : ℕ,
        ((1 + ε) * μ n) ^ (-α) * S₂.indicator (fun _ ↦ (1 : ℝ)) k ≤ (b + (k : ℝ)) ^ (-α) := by
      intro k
      have hbk : 0 < b + (k : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg k)
      by_cases hk : k ∈ S₂
      · rw [indicator_of_mem hk, mul_one]
        have hle : b + (k : ℝ) ≤ (1 + ε) * μ n := by
          have hk' : (k : ℝ) ≤ (1 + ε / 2) * μ n := hk
          linarith
        exact Real.rpow_le_rpow_of_nonpos hbk hle (neg_nonpos.mpr hα.le)
      · rw [indicator_of_notMem hk, mul_zero]
        exact Real.rpow_nonneg hbk.le (-α)
    have hmono := integral_mono (integrable_binomial (n := m n) (p := p n) _)
      (integrable_binomial (n := m n) (p := p n) _) hpt
    rw [integral_const_mul, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul,
      mul_one] at hmono
    have hS₂_prob :
        1 - Real.exp (-μ n * (ε / 2) ^ 2 / (2 + 2 * (ε / 2) / 3)) ≤ (Bin(m n, p n)).real S₂ := by
      have hcompl : S₂ᶜ ⊆ {k : ℕ | (1 + ε / 2) * ((p n : ℝ) * m n) ≤ (k : ℝ)} := by
        intro k hk
        simp only [S₂, mem_compl_iff, mem_ofPred_eq, not_le] at hk ⊢
        have : (p n : ℝ) * m n = μ n := by dsimp only [μ]; ring
        linarith
      have hch := ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp (m n) (p n) hε2pos.le
      have hup : (Bin(m n, p n)).real S₂ᶜ ≤
          Real.exp (-μ n * (ε / 2) ^ 2 / (2 + 2 * (ε / 2) / 3)) := by
        refine (measureReal_mono hcompl).trans (hch.trans_eq ?_)
        congr 1
        dsimp only [μ]
        ring
      have hc := measureReal_compl (μ := Bin(m n, p n)) (s := S₂) .of_discrete
      rw [probReal_univ] at hc
      linarith
    have hrpow_mul : (μ n) ^ α * ((1 + ε) * μ n) ^ (-α) = (1 + ε) ^ (-α) := by
      have h1e : 0 ≤ 1 + ε := by linarith
      rw [Real.mul_rpow h1e hμpos.le, ← mul_assoc, mul_comm ((μ n) ^ α), mul_assoc,
        ← Real.rpow_add hμpos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hmul :
        (1 + ε) ^ (-α) * (1 - Real.exp (-μ n * (ε / 2) ^ 2 / (2 + 2 * (ε / 2) / 3))) ≤
          (μ n) ^ α * ∫ k : ℕ, (b + (k : ℝ)) ^ (-α) ∂Bin(m n, p n) := by
      have h1 :
          (1 + ε) ^ (-α) * (1 - Real.exp (-μ n * (ε / 2) ^ 2 / (2 + 2 * (ε / 2) / 3))) ≤
            (1 + ε) ^ (-α) * (Bin(m n, p n)).real S₂ :=
        mul_le_mul_of_nonneg_left hS₂_prob (Real.rpow_nonneg (by linarith) (-α))
      have h2 :
          (1 + ε) ^ (-α) * (Bin(m n, p n)).real S₂ ≤
            (μ n) ^ α * ∫ k : ℕ, (b + (k : ℝ)) ^ (-α) ∂Bin(m n, p n) := by
        have hstep := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hμpos.le α)
        rwa [← mul_assoc, hrpow_mul] at hstep
      exact h1.trans h2
    exact lt_of_lt_of_le hln hmul
  · intro u hu
    have hcont : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ (-α)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
    have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ (-α)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hpos_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have hlt1_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨ε, hεpos, hε1, hεu⟩ :=
      (hpos_ev.and (hlt1_ev.and (hlim.eventually (gt_mem_nhds hu)))).exists
    have hrate : 0 < ε ^ 2 / 2 := by positivity
    have htail0 :
        Tendsto (fun n : ℕ ↦ b ^ (-α) * ((μ n) ^ α * Real.exp (-(ε ^ 2 / 2) * μ n)))
          atTop (𝓝 0) := by
      simpa using ((_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α _ hrate).comp
        hp).const_mul (b ^ (-α))
    have hlim_up :
        Tendsto (fun n : ℕ ↦
            (1 - ε) ^ (-α) + b ^ (-α) * ((μ n) ^ α * Real.exp (-(ε ^ 2 / 2) * μ n)))
          atTop (𝓝 ((1 - ε) ^ (-α))) := by
      simpa using (tendsto_const_nhds (x := (1 - ε) ^ (-α))).add htail0
    filter_upwards [hp.eventually_gt_atTop 0, hlim_up.eventually (gt_mem_nhds hεu)] with
      n hμpos hun
    have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    let S₁ : Set ℕ := {k : ℕ | (1 - ε) * μ n ≤ (k : ℝ)}
    have hpt : ∀ k : ℕ,
        (b + (k : ℝ)) ^ (-α) ≤
          ((1 - ε) * μ n) ^ (-α) + b ^ (-α) * S₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) k := by
      intro k
      have hbk : 0 < b + (k : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg k)
      by_cases hk : k ∈ S₁
      · have hnot : k ∉ S₁ᶜ := fun h ↦ h hk
        rw [indicator_of_notMem hnot, mul_zero, add_zero]
        have hpos1 : 0 < (1 - ε) * μ n := mul_pos h1e hμpos
        have hk' : (1 - ε) * μ n ≤ (k : ℝ) := hk
        exact Real.rpow_le_rpow_of_nonpos hpos1 (by linarith) (neg_nonpos.mpr hα.le)
      · have hk' : k ∈ S₁ᶜ := hk
        rw [indicator_of_mem hk', mul_one]
        have hle_b : (b + (k : ℝ)) ^ (-α) ≤ b ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hb (le_add_of_nonneg_right (Nat.cast_nonneg k))
            (neg_nonpos.mpr hα.le)
        have hnn : 0 ≤ ((1 - ε) * μ n) ^ (-α) :=
          Real.rpow_nonneg (mul_pos h1e hμpos).le (-α)
        linarith
    have hmono := integral_mono (integrable_binomial (n := m n) (p := p n) _)
      (integrable_binomial (n := m n) (p := p n) _) hpt
    rw [integral_add (integrable_const _) (integrable_binomial _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul,
      mul_one] at hmono
    have htail_bound : (Bin(m n, p n)).real S₁ᶜ ≤ Real.exp (-(ε ^ 2 / 2) * μ n) := by
      have hsub : S₁ᶜ ⊆ {k : ℕ | (k : ℝ) ≤ (1 - ε) * ((p n : ℝ) * m n)} := by
        intro k hk
        simp only [S₁, mem_compl_iff, mem_ofPred_eq, not_le] at hk ⊢
        have : (p n : ℝ) * m n = μ n := by dsimp only [μ]; ring
        linarith
      have hch := ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp (m n) (p n) hεpos.le
      refine (measureReal_mono hsub).trans (hch.trans_eq ?_)
      congr 1
      dsimp only [μ]
      ring
    have hrpow_mul : (μ n) ^ α * ((1 - ε) * μ n) ^ (-α) = (1 - ε) ^ (-α) := by
      rw [Real.mul_rpow h1e.le hμpos.le, ← mul_assoc, mul_comm ((μ n) ^ α), mul_assoc,
        ← Real.rpow_add hμpos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hmul :
        (μ n) ^ α * ∫ k : ℕ, (b + (k : ℝ)) ^ (-α) ∂Bin(m n, p n) ≤
          (1 - ε) ^ (-α) + b ^ (-α) * ((μ n) ^ α * Real.exp (-(ε ^ 2 / 2) * μ n)) := by
      have h1 :
          (μ n) ^ α * ∫ k : ℕ, (b + (k : ℝ)) ^ (-α) ∂Bin(m n, p n) ≤
            (μ n) ^ α * ((1 - ε) * μ n) ^ (-α) +
              (μ n) ^ α * (b ^ (-α) * (Bin(m n, p n)).real S₁ᶜ) := by
        simpa only [mul_add] using mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hμpos.le α)
      rw [hrpow_mul] at h1
      have h2 :
          (μ n) ^ α * (b ^ (-α) * (Bin(m n, p n)).real S₁ᶜ) ≤
            b ^ (-α) * ((μ n) ^ α * Real.exp (-(ε ^ 2 / 2) * μ n)) := by
        have hbnn : 0 ≤ b ^ (-α) := Real.rpow_nonneg hb.le (-α)
        have hμnn : 0 ≤ (μ n) ^ α := Real.rpow_nonneg hμpos.le α
        calc
          (μ n) ^ α * (b ^ (-α) * (Bin(m n, p n)).real S₁ᶜ)
              = b ^ (-α) * ((μ n) ^ α * (Bin(m n, p n)).real S₁ᶜ) := by ring
          _ ≤ b ^ (-α) * ((μ n) ^ α * Real.exp (-(ε ^ 2 / 2) * μ n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail_bound hμnn) hbnn
      linarith
    exact lt_of_le_of_lt hmul hun

/-- Concrete `Bin(n, p n)` measure version of the inverse real-power moment asymptotic. -/
theorem lemma2_binomial_inverse_rpow_binomial
    {p : ℕ → unitInterval} {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (p n : ℝ)) ^ α * ∫ k : ℕ, (b + (k : ℝ)) ^ (-α) ∂Bin(n, p n))
      atTop (𝓝 1) :=
  lemma2_binomial_inverse_rpow_seq_binomial hb hα hp

/-- Inverse real-power moment asymptotic for any varying sequence of binomial random variables
`X n ~ Bin(m n, p n)` with `m n * p n → ∞`. -/
theorem lemma2_binomial_inverse_rpow_seq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : (n : ℕ) → Ω n → ℕ} {m : ℕ → ℕ} {p : ℕ → unitInterval}
    (hX : ∀ n, HasLaw (X n) Bin(m n, p n) (P n))
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hp : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ((m n : ℝ) * (p n : ℝ)) ^ α * ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n))
      atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦
        ((m n : ℝ) * (p n : ℝ)) ^ α * ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n)) =
      (fun n : ℕ ↦
        ((m n : ℝ) * (p n : ℝ)) ^ α * ∫ k : ℕ, (b + (k : ℝ)) ^ (-α) ∂Bin(m n, p n)) := by
    ext n
    congr 1
    exact (hX n).integral_comp (f := fun k : ℕ ↦ (b + (k : ℝ)) ^ (-α))
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  rw [heq]
  exact lemma2_binomial_inverse_rpow_seq_binomial hb hα hp

/-- Inverse real-power moment asymptotic for any sequence of `Bin(n, p n)` random variables:
for fixed constants `b > 0` and `α > 0`, as `n * p n → ∞`,
`(n * p n) ^ α * E [(b + X n) ^ (-α)] → 1`. -/
theorem lemma2_binomial_inverse_rpow
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : (n : ℕ) → Ω n → ℕ} {p : ℕ → unitInterval}
    (hX : ∀ n, HasLaw (X n) Bin(n, p n) (P n))
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (p n : ℝ)) ^ α * ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n))
      atTop (𝓝 1) :=
  lemma2_binomial_inverse_rpow_seq hX hb hα hp

/-- Big-O bound for inverse real-power moments: `E [(b + X n) ^ (-α)] = O((m n * p n) ^ (-α))`. -/
theorem lemma2_binomial_inverse_rpow_isBigO
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : (n : ℕ) → Ω n → ℕ} {m : ℕ → ℕ} {p : ℕ → unitInterval}
    (hX : ∀ n, HasLaw (X n) Bin(m n, p n) (P n))
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hp : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦ ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n)) =O[atTop]
      (fun n : ℕ ↦ ((m n : ℝ) * (p n : ℝ)) ^ (-α)) := by
  have htend := lemma2_binomial_inverse_rpow_seq hX hb hα hp
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [hp.eventually_gt_atTop 0,
    htend.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hμpos hn2
  have hint_nn : 0 ≤ ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n) :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg
      (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (X n ω))).le (-α)
  have hrpow_pos : 0 < ((m n : ℝ) * (p n : ℝ)) ^ α := Real.rpow_pos_of_pos hμpos α
  have hrpow_neg_pos : 0 < ((m n : ℝ) * (p n : ℝ)) ^ (-α) := Real.rpow_pos_of_pos hμpos (-α)
  rw [Real.norm_of_nonneg hint_nn, Real.norm_of_nonneg hrpow_neg_pos.le]
  have hmul :
      ((m n : ℝ) * (p n : ℝ)) ^ α * ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n) ≤ 2 := hn2.le
  calc
    ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n)
        = ((m n : ℝ) * (p n : ℝ)) ^ (-α) *
            (((m n : ℝ) * (p n : ℝ)) ^ α * ∫ ω, (b + (X n ω : ℝ)) ^ (-α) ∂(P n)) := by
          rw [← mul_assoc, ← Real.rpow_add hμpos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ ((m n : ℝ) * (p n : ℝ)) ^ (-α) * 2 :=
          mul_le_mul_of_nonneg_left hmul hrpow_neg_pos.le
    _ = 2 * ((m n : ℝ) * (p n : ℝ)) ^ (-α) := mul_comm _ _

end Papers.arxiv_2311_09804
