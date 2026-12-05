module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_06884.AnalyticFoundations
public import Papers.arxiv_2305_06884.MartingaleStitching
public import Papers.arxiv_2305_06884.SequentialBettingCS

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Control-Variate Confidence Sequences for Arbitrary Side Information

Formalization of Section 4 and Appendix B.2 of `arXiv:2305.06884v1` under standard Lean axioms:

1. **Control variate process `U_t`**: `worControlVariate`, `ℱ t`-measurability, integrability,
   `P[U_t | ℱ (t - 1)] =ᵐ[P] 0` via `condExp_apply_index_eq`, and `U_t ∈ [-μ_S, 1 - μ_S] ⊆ [-1, 1]`
   for `[0, 1]`-valued side information `side`.
2. **Control-variate wealth `\widetilde{W}_t(m)` and Theorem 2 (`thm:SideCSthm`)**: `worCVWealth`,
   identification with `bettingWealthProcess`, test-martingale theorem, `controlVariateCS`,
   `thm_SideCSthm_isAuditConfidenceSeq`, `thm_SideCSthm_isRLFA`, and `β = 0` recovery.
3. **Quadratic surrogate `\widetilde{B}_n`, predictable `β_n`, and `ApproxKelly` betting**:
   `worCVPayoffDev`, `worCVQuadGrowthBound`, `worCVDenomSum`, `worOptBeta`,
   `cvDenomSum_worOptBeta_le`, `worPredictableOptBeta`, and `safeCVApproxKellyBet`.
4. **Concentration of `∑ β_t U_t` (`prop:control-variates-1`)**: `prop_control_variates_1` via
   `martingale_howard_eq11_abs_of_ae_abs_le_one`, `howardBound_div_eq`, and explicit
   `10 √(log (log n / δ) / n)` bound `prop_control_variates_1_sqrt_log_log` for `3 ≤ n ≤ N`.
5. **Concrete `WoRSpace 3` witness**: `benchmarkPropM_controlVariateCS_witness` on
   `benchmarkPropMMeasure` and `benchmarkAuditPop3`.

## Main declarations

- `Papers.arxiv_2305_06884.worControlVariate`,
  `Papers.arxiv_2305_06884.condExp_worControlVariate_eq_zero`,
  `Papers.arxiv_2305_06884.worCVWealth`, `Papers.arxiv_2305_06884.controlVariateCS`,
  `Papers.arxiv_2305_06884.thm_SideCSthm_isAuditConfidenceSeq`,
  `Papers.arxiv_2305_06884.thm_SideCSthm_isRLFA`.
- `Papers.arxiv_2305_06884.worCVPayoffDev`, `Papers.arxiv_2305_06884.worCVQuadGrowthBound`,
  `Papers.arxiv_2305_06884.worCVDenomSum`, `Papers.arxiv_2305_06884.worOptBeta`,
  `Papers.arxiv_2305_06884.worPredictableOptBeta`,
  `Papers.arxiv_2305_06884.safeCVApproxKellyBet`.
- `Papers.arxiv_2305_06884.prop_control_variates_1`,
  `Papers.arxiv_2305_06884.prop_control_variates_1_sqrt_log_log`,
  `Papers.arxiv_2305_06884.benchmarkPropM_controlVariateCS_witness`.

## Source correspondence

From `tex/main_arxiv.tex` and `tex/appendix.tex`:

- `\label{sec:side information}`, `\label{thm:SideCSthm}`
  (Section 4, lines 376–391): `worControlVariate`, `condExp_worControlVariate_eq_zero`,
  `worCVWealth`, `controlVariateCS`, `thm_SideCSthm_isAuditConfidenceSeq`, `thm_SideCSthm_isRLFA`.
- `\label{eq:control-variates-exponent-1}` and denominator minimization (Section 4, lines 392–420):
  `worCVQuadGrowthBound`, `sum_worCVQuadGrowthBound_le_clampedKellyBet`, `worCVDenomSum`,
  `worOptBeta`, `cvDenomSum_worOptBeta_le`, `worPredictableOptBeta`, `safeCVApproxKellyBet`.
- `\label{prop:control-variates-1}` and `\label{proof:control-variates-1}` (Section 4,
  lines 402–408 and Appendix B.2, lines 68–77): `prop_control_variates_1`,
  `prop_control_variates_1_sqrt_log_log`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Control variate process `U_t` -/

/-- The control variate `U_t = S(I_t) - ∑ i, q_t(i) * S(i)` from arbitrary side information
`side : Fin N → ℝ` and step-`t` sampling distribution `q t`. -/
def worControlVariate {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ)
    (side : Fin N → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  side (I t ω) - ∑ i : Fin N, q t ω i * side i

/-- Definitional equality for `worControlVariate`. -/
@[grind =]
lemma worControlVariate_def {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (t : ℕ) (ω : Ω) :
    worControlVariate I q side t ω = side (I t ω) - ∑ i : Fin N, q t ω i * side i := rfl

/-- Under `IsSequentialWoRSampling`, `worControlVariate I q side t` is `ℱ t`-strongly measurable
for every `t ∈ Finset.Icc 1 N`. -/
theorem worControlVariate_stronglyMeasurable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (side : Fin N → ℝ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ t] (worControlVariate I q side t) :=
  (((measurable_of_finite side).comp (hWoR t ht).1).stronglyMeasurable).sub
    (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (((hWoR t ht).2.1 i).mono (ℱ.mono (Nat.sub_le t 1))).mul stronglyMeasurable_const)

private lemma abs_sum_mul_le_sum_abs {N : ℕ} {S : Finset (Fin N)} {q side : Fin N → ℝ}
    (hq : IsRemainingDist S q) :
    |∑ i : Fin N, q i * side i| ≤ ∑ i : Fin N, |side i| := by
  calc |∑ i : Fin N, q i * side i| ≤ ∑ i : Fin N, |q i * side i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, q i * |side i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hq.nonneg i)]
    _ ≤ ∑ i : Fin N, 1 * |side i| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hq.le_one i) (abs_nonneg (side i))
    _ = ∑ i : Fin N, |side i| := by simp

private lemma abs_worControlVariate_le_of_isRemainingDist {N : ℕ} {Ω : Type*}
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) {t : ℕ} {ω : Ω}
    (hq : IsRemainingDist (remainingIndices I t ω) (q t ω)) :
    |worControlVariate I q side t ω| ≤ 2 * ∑ i : Fin N, |side i| := by
  have h1 : |side (I t ω)| ≤ ∑ i : Fin N, |side i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (side i)) (Finset.mem_univ (I t ω))
  have h2 := abs_sum_mul_le_sum_abs (side := side) hq
  rw [worControlVariate_def]
  calc |side (I t ω) - ∑ i : Fin N, q t ω i * side i|
      ≤ |side (I t ω)| + |∑ i : Fin N, q t ω i * side i| := abs_sub _ _
    _ ≤ 2 * ∑ i : Fin N, |side i| := by linarith

/-- Under `IsSequentialWoRSampling`, `worControlVariate I q side t` is bounded everywhere and hence
`P`-integrable on any finite measure space for `t ∈ Finset.Icc 1 N`. -/
theorem integrable_worControlVariate {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) (side : Fin N → ℝ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    Integrable (worControlVariate I q side t) P :=
  Integrable.of_bound
    ((worControlVariate_stronglyMeasurable hWoR side ht).mono (ℱ.le t)).aestronglyMeasurable
    (2 * ∑ i : Fin N, |side i|) (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_worControlVariate_le_of_isRemainingDist I q side ((hWoR t ht).2.2.1 ω))

/-- **Conditional zero-mean property of `U_t`**: under `IsSequentialWoRSampling`,
`P[worControlVariate I q side t | ℱ (t - 1)] =ᵐ[P] 0` for every `t ∈ Finset.Icc 1 N`. -/
theorem condExp_worControlVariate_eq_zero {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} (hWoR : IsSequentialWoRSampling ℱ P I q) (side : Fin N → ℝ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    P[worControlVariate I q side t | ℱ (t - 1)] =ᵐ[P] 0 := by
  let X : Ω → ℝ := fun ω ↦ side (I t ω)
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin N, q t ω i * side i
  have hX_int : Integrable X P := Integrable.of_bound
    (((measurable_of_finite side).comp (hWoR t ht).1).stronglyMeasurable.mono
      (ℱ.le t)).aestronglyMeasurable (∑ i : Fin N, |side i|) (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (side i)) (Finset.mem_univ (I t ω)))
  have hY_m : StronglyMeasurable[ℱ (t - 1)] Y :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ((hWoR t ht).2.1 i).mul stronglyMeasurable_const
  have hY_int : Integrable Y P := Integrable.of_bound
    (hY_m.mono (ℱ.le (t - 1))).aestronglyMeasurable (∑ i : Fin N, |side i|)
    (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_sum_mul_le_sum_abs (side := side) ((hWoR t ht).2.2.1 ω))
  have hce_X : P[X | ℱ (t - 1)] =ᵐ[P] Y := condExp_apply_index_eq hWoR ht
    (g := fun i _ ↦ side i) (fun _ ↦ stronglyMeasurable_const) (fun i ↦ integrable_const _)
  have hce_Y : P[Y | ℱ (t - 1)] = Y := condExp_of_stronglyMeasurable (ℱ.le (t - 1)) hY_m hY_int
  change P[X - Y | ℱ (t - 1)] =ᵐ[P] 0
  filter_upwards [condExp_sub hX_int hY_int (ℱ (t - 1)), hce_X] with ω hsub hXω
  have hsub' : P[X - Y | ℱ (t - 1)] ω = P[X | ℱ (t - 1)] ω - P[Y | ℱ (t - 1)] ω := hsub
  rw [hsub', hXω, hce_Y, sub_self]; rfl

/-- When `side i ∈ [0, 1]` and `q t ω` is a remaining-set distribution,
`μ_S := ∑ i, q t ω i * side i` lies in `[0, 1]` and `U_t ∈ [-μ_S, 1 - μ_S]` (width `1`). -/
theorem worControlVariate_mem_Icc {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) {side : Fin N → ℝ} (hside : ∀ i, side i ∈ Set.Icc 0 1)
    {t : ℕ} {ω : Ω} (hq : IsRemainingDist (remainingIndices I t ω) (q t ω)) :
    let μ_S := ∑ i : Fin N, q t ω i * side i
    μ_S ∈ Set.Icc 0 1 ∧
      worControlVariate I q side t ω ∈ Set.Icc (-μ_S) (1 - μ_S) ∧ (1 - μ_S) - (-μ_S) = 1 := by
  dsimp only
  let μ_S : ℝ := ∑ i : Fin N, q t ω i * side i
  have hsum : ∑ i : Fin N, q t ω i = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hq.eq_zero_of_notMem hi).symm.trans
      hq.sum_eq_one
  have hμ_nn : 0 ≤ μ_S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq.nonneg i) (hside i).1
  have hμ_le : μ_S ≤ 1 := by
    calc μ_S ≤ ∑ i : Fin N, q t ω i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hside i).2 (hq.nonneg i)
      _ = 1 := by simp [hsum]
  rw [worControlVariate_def]
  exact ⟨⟨hμ_nn, hμ_le⟩, ⟨by linarith [(hside (I t ω)).1], by linarith [(hside (I t ω)).2]⟩,
    by ring⟩

/-- When `side i ∈ [0, 1]` and `q t ω` is a remaining-set distribution, `|U_t| ≤ 1`. -/
theorem abs_worControlVariate_le_one {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) {side : Fin N → ℝ} (hside : ∀ i, side i ∈ Set.Icc 0 1)
    {t : ℕ} {ω : Ω} (hq : IsRemainingDist (remainingIndices I t ω) (q t ω)) :
    |worControlVariate I q side t ω| ≤ 1 := by
  obtain ⟨hμ, hmem, _⟩ := worControlVariate_mem_Icc I q hside hq
  exact abs_le.mpr ⟨by linarith [hmem.1, hμ.2], by linarith [hmem.2, hμ.1]⟩

/-! ### 2. Control-variate wealth process `\widetilde{W}_t(m)` and Theorem 2 (`thm:SideCSthm`) -/

/-- Control-variate wealth process `\widetilde{W}_t(m)`:
`\widetilde{W}_0(m) = 1` and
`\widetilde{W}_{t+1}(m) = \widetilde{W}_t(m)(1 + λ_{t+1}(m)(Z_{t+1} + β_{t+1} U_{t+1} -
μ_{t+1}(m)))` for `t < N`, frozen for `t ≥ N`. -/
def worCVWealth {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ) (m : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | t + 1, ω => if t < N then worCVWealth pop I q side beta bet m t ω *
      (1 + bet (t + 1) ω * (worObs pop I q (t + 1) ω +
        beta (t + 1) ω * worControlVariate I q side (t + 1) ω - worRemMean pop I (t + 1) ω m))
    else worCVWealth pop I q side beta bet m t ω

/-- Definitional recursion for `worCVWealth`. -/
lemma worCVWealth_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) :
    worCVWealth pop I q side beta bet m t ω = match t with
      | 0 => 1
      | k + 1 => if k < N then worCVWealth pop I q side beta bet m k ω *
          (1 + bet (k + 1) ω * (worObs pop I q (k + 1) ω +
            beta (k + 1) ω * worControlVariate I q side (k + 1) ω -
            worRemMean pop I (k + 1) ω m))
        else worCVWealth pop I q side beta bet m k ω := by cases t <;> rfl

/-- Initial unit wealth `\widetilde{W}_0(m) = 1`. -/
@[simp, grind =]
lemma worCVWealth_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    worCVWealth pop I q side beta bet m 0 ω = 1 := rfl

/-- Successor recurrence for `worCVWealth`. -/
lemma worCVWealth_succ {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) :
    worCVWealth pop I q side beta bet m (t + 1) ω = if t < N then
        worCVWealth pop I q side beta bet m t ω * (1 + bet (t + 1) ω *
          (worObs pop I q (t + 1) ω + beta (t + 1) ω * worControlVariate I q side (t + 1) ω -
            worRemMean pop I (t + 1) ω m))
      else worCVWealth pop I q side beta bet m t ω := rfl

/-- Multiplicative update for `worCVWealth` when `t + 1 ≤ N`. -/
theorem worCVWealth_succ_of_le {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ}
    (ht : t + 1 ≤ N) (ω : Ω) :
    worCVWealth pop I q side beta bet m (t + 1) ω =
      worCVWealth pop I q side beta bet m t ω * (1 + bet (t + 1) ω *
        (worObs pop I q (t + 1) ω + beta (t + 1) ω * worControlVariate I q side (t + 1) ω -
          worRemMean pop I (t + 1) ω m)) := by
  rw [worCVWealth_succ, ite_eq_left_iff.mpr fun h ↦ by omega]

/-- For `N ≤ t`, `worCVWealth` stays frozen at `worCVWealth ... N ω`. -/
theorem worCVWealth_eq_of_ge {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ}
    (ht : N ≤ t) (ω : Ω) :
    worCVWealth pop I q side beta bet m t ω = worCVWealth pop I q side beta bet m N ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, worCVWealth_succ, ite_eq_right_iff.mpr fun h ↦ by omega,
      ih (Nat.le_add_right N k)]

/-- Explicit product representation of `worCVWealth` for `t ≤ N`. -/
theorem worCVWealth_eq_prod {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ) (m : ℝ) {t : ℕ}
    (ht : t ≤ N) (ω : Ω) :
    worCVWealth pop I q side beta bet m t ω = ∏ j ∈ Finset.Icc 1 t, (1 + bet j ω *
      (worObs pop I q j ω + beta j ω * worControlVariate I q side j ω -
        worRemMean pop I j ω m)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [worCVWealth_succ_of_le pop I q side beta bet m ht, ih (Nat.le_of_succ_le ht),
      hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Identification of `worCVWealth` with `ProbabilityTheory.bettingWealthProcess`. -/
theorem worCVWealth_eq_bettingWealthProcess {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta bet : ℕ → Ω → ℝ)
    (m : ℝ) :
    worCVWealth pop I q side beta bet m = bettingWealthProcess
      (fun k ω ↦ if k < N then
        worStepEst pop I q (k + 1) ω + beta (k + 1) ω * worControlVariate I q side (k + 1) ω
      else m) (fun k ω ↦ if k < N then bet (k + 1) ω else 0) m := by
  funext t ω
  induction t with
  | zero => simp
  | succ t ih =>
    rw [bettingWealthProcess_succ, ← ih, worCVWealth_succ]
    by_cases ht : t < N
    · simp only [ht, ↓reduceIte]
      have halg : worObs pop I q (t + 1) ω +
            beta (t + 1) ω * worControlVariate I q side (t + 1) ω -
            worRemMean pop I (t + 1) ω m =
          worStepEst pop I q (t + 1) ω +
            beta (t + 1) ω * worControlVariate I q side (t + 1) ω - m := by
        linarith [worObs_sub_worRemMean pop I q (t + 1) ω m]
      rw [halg]
    · simp [ht]

/-- Setting `beta = 0` in `worCVWealth` recovers `worWealth` (`main_arxiv.tex`, line 401). -/
@[simp, grind =]
theorem worCVWealth_eq_worWealth_of_beta_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (bet : ℕ → Ω → ℝ)
    (m : ℝ) :
    worCVWealth pop I q side 0 bet m = worWealth pop I q bet m := by
  funext t ω
  induction t with | zero => simp | succ t ih => rw [worCVWealth_succ, worWealth_succ, ih]; simp

/-- Strong `ℱ`-adaptedness of `worCVWealth` under `IsSequentialWoRSampling` and predictable
`beta` and `bet`. -/
theorem worCVWealth_stronglyAdapted {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {beta bet : ℕ → Ω → ℝ} {m : ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hbeta : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbet : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t)) :
    StronglyAdapted ℱ (worCVWealth pop I q side beta bet m) := by
  rw [worCVWealth_eq_bettingWealthProcess]
  refine stronglyAdapted_bettingWealthProcess (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k < N
    · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
      have hbm := (hbeta (k + 1) hk1).mono (ℱ.mono (by omega : k + 1 - 1 ≤ k + 1))
      have heq : (fun ω ↦ if k < N then worStepEst pop I q (k + 1) ω +
            beta (k + 1) ω * worControlVariate I q side (k + 1) ω else m) =
          worStepEst pop I q (k + 1) +
            beta (k + 1) * worControlVariate I q side (k + 1) := by
        ext ω; simp only [hk, ↓reduceIte]; rfl
      exact heq ▸ (worStepEst_stronglyMeasurable (pop := pop) hWoR hk1).add
        (hbm.mul (worControlVariate_stronglyMeasurable hWoR side hk1))
    · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const
  · by_cases hk : k < N
    · simpa only [hk, ↓reduceIte, Nat.add_sub_cancel] using
        hbet (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
    · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const

/-- Almost-everywhere nonnegativity of `worCVWealth` when one-step factors are `P`-a.e.
nonnegative. -/
theorem worCVWealth_nonneg_of_ae {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}
    {side : Fin N → ℝ} {beta bet : ℕ → Ω → ℝ} {m : ℝ} (hfac : ∀ t ∈ Finset.Icc 1 N,
      0 ≤ᵐ[P] fun ω ↦ 1 + bet t ω * (worObs pop I q t ω +
        beta t ω * worControlVariate I q side t ω - worRemMean pop I t ω m)) (t : ℕ) :
    0 ≤ᵐ[P] worCVWealth pop I q side beta bet m t := by
  rw [worCVWealth_eq_bettingWealthProcess]
  refine ae_nonneg_bettingWealthProcess (fun k ↦ ?_) t
  by_cases hk : k < N
  · filter_upwards [hfac (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)] with ω hω
    simpa only [hk, ↓reduceIte, show worStepEst pop I q (k + 1) ω +
      beta (k + 1) ω * worControlVariate I q side (k + 1) ω - m =
      worObs pop I q (k + 1) ω + beta (k + 1) ω * worControlVariate I q side (k + 1) ω -
        worRemMean pop I (k + 1) ω m by
      linarith [worObs_sub_worRemMean pop I q (k + 1) ω m]] using hω
  · exact Eventually.of_forall fun ω ↦ by simp [hk]

section CVWealthMartingale

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
  {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {beta bet : ℕ → Ω → ℝ}

/-- **Test martingale theorem for `worCVWealth` at `m = pop.mStar`**: for arbitrary `side`,
predictable `beta` in `[-1, 1]` a.s., and predictable `bet` keeping wealth factors nonnegative
a.s., `worCVWealth pop I q side beta bet pop.mStar` is an `IsTestMartingale`. -/
theorem isTestMartingale_worCVWealth (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω + beta t ω * worControlVariate I q side t ω -
        worRemMean pop I t ω pop.mStar)) :
    IsTestMartingale (worCVWealth pop I q side beta bet pop.mStar) ℱ P := by
  have hprod_int (k : ℕ) (hk : k < N) :
      Integrable (fun ω ↦ beta (k + 1) ω * worControlVariate I q side (k + 1) ω) P := by
    have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have hm : StronglyMeasurable fun ω ↦
        beta (k + 1) ω * worControlVariate I q side (k + 1) ω :=
      ((hbeta_meas (k + 1) hk1).mono (ℱ.le k)).mul
        ((worControlVariate_stronglyMeasurable hWoR side hk1).mono (ℱ.le (k + 1)))
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * ∑ i : Fin N, |side i|) ?_
    filter_upwards [hbeta_mem (k + 1) hk1] with ω hbω
    rw [Real.norm_eq_abs, abs_mul]
    calc |beta (k + 1) ω| * |worControlVariate I q side (k + 1) ω|
        ≤ 1 * (2 * ∑ i : Fin N, |side i|) := mul_le_mul (abs_le.mpr hbω)
          (abs_worControlVariate_le_of_isRemainingDist I q side ((hWoR (k + 1) hk1).2.2.1 ω))
          (abs_nonneg _) zero_le_one
      _ = 2 * ∑ i : Fin N, |side i| := one_mul _
  rw [worCVWealth_eq_bettingWealthProcess]
  refine isTestMartingale_bettingWealthProcess (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    (fun k ↦ ?_) (fun k ↦ ?_) <;> by_cases hk : k < N
  · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have heq : (fun ω ↦ if k < N then worStepEst pop I q (k + 1) ω +
          beta (k + 1) ω * worControlVariate I q side (k + 1) ω else pop.mStar) =
        worStepEst pop I q (k + 1) +
          beta (k + 1) * worControlVariate I q side (k + 1) := by
      ext ω; simp only [hk, ↓reduceIte]; rfl
    exact heq ▸ (worStepEst_stronglyMeasurable (pop := pop) hWoR hk1).add
      (((hbeta_meas (k + 1) hk1).mono (ℱ.mono k.le_succ)).mul
        (worControlVariate_stronglyMeasurable hWoR side hk1))
  · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const
  · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have heq : (fun ω ↦ if k < N then worStepEst pop I q (k + 1) ω +
          beta (k + 1) ω * worControlVariate I q side (k + 1) ω else pop.mStar) =
        worStepEst pop I q (k + 1) +
          fun ω ↦ beta (k + 1) ω * worControlVariate I q side (k + 1) ω := by
      ext ω; simp only [hk, ↓reduceIte]; rfl
    exact heq ▸ (integrable_worStepEst (pop := pop) hWoR hk1).add (hprod_int k hk)
  · simpa only [hk, ↓reduceIte] using integrable_const pop.mStar
  · simpa only [hk, ↓reduceIte, Nat.add_sub_cancel] using
      hbet_meas (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
  · simpa only [hk, ↓reduceIte] using stronglyMeasurable_const
  · filter_upwards [hbet_fac (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)] with ω hω
    simpa only [hk, ↓reduceIte, show worStepEst pop I q (k + 1) ω +
      beta (k + 1) ω * worControlVariate I q side (k + 1) ω - pop.mStar =
      worObs pop I q (k + 1) ω + beta (k + 1) ω * worControlVariate I q side (k + 1) ω -
        worRemMean pop I (k + 1) ω pop.mStar by
      linarith [worObs_sub_worRemMean pop I q (k + 1) ω pop.mStar]] using hω
  · exact Eventually.of_forall fun ω ↦ by simp [hk]
  · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have hce_est := condExp_worStepEst_eq hWoR hk1 (hsupp (k + 1) hk1)
    rw [Nat.add_sub_cancel] at hce_est
    have hce_pull := condExp_mul_of_stronglyMeasurable_left
      (by simpa only [Nat.add_sub_cancel] using hbeta_meas (k + 1) hk1)
      (hprod_int k hk) (integrable_worControlVariate hWoR side hk1)
    have hce_U := condExp_worControlVariate_eq_zero hWoR side hk1
    rw [Nat.add_sub_cancel] at hce_U
    have hce_add := condExp_add (integrable_worStepEst (pop := pop) hWoR hk1)
      (hprod_int k hk) (ℱ k)
    filter_upwards [hce_add, hce_est, hce_pull, hce_U] with ω hadd hest hpull hU
    simp only [hk, ↓reduceIte]
    have hadd' : P[worStepEst pop I q (k + 1) +
          fun x ↦ beta (k + 1) x * worControlVariate I q side (k + 1) x | ℱ k] ω =
        P[worStepEst pop I q (k + 1) | ℱ k] ω +
          P[fun x ↦ beta (k + 1) x * worControlVariate I q side (k + 1) x | ℱ k] ω := hadd
    have hpull' : P[fun x ↦ beta (k + 1) x * worControlVariate I q side (k + 1) x | ℱ k] ω =
        beta (k + 1) ω * P[worControlVariate I q side (k + 1) | ℱ k] ω := hpull
    have hU' : P[worControlVariate I q side (k + 1) | ℱ k] ω = 0 := hU
    rw [show (fun x ↦ worStepEst pop I q (k + 1) x +
        beta (k + 1) x * worControlVariate I q side (k + 1) x) =
      worStepEst pop I q (k + 1) +
        fun x ↦ beta (k + 1) x * worControlVariate I q side (k + 1) x from rfl,
      hadd', hest, hpull', hU', mul_zero, add_zero]
  · filter_upwards with ω
    simp only [hk, ↓reduceIte]
    exact congrFun (condExp_const (ℱ.le k) pop.mStar) ω

/-- `worCVWealth` at `pop.mStar` is a test supermartingale. -/
theorem isTestSupermartingale_worCVWealth (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω + beta t ω * worControlVariate I q side t ω -
        worRemMean pop I t ω pop.mStar)) :
    IsTestSupermartingale (worCVWealth pop I q side beta bet pop.mStar) ℱ P :=
  (isTestMartingale_worCVWealth hWoR hsupp hbeta_meas hbeta_mem hbet_meas
    hbet_fac).isTestSupermartingale

/-- `worCVWealth` at `pop.mStar` is an e-process. -/
theorem isEProcess_worCVWealth (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω + beta t ω * worControlVariate I q side t ω -
        worRemMean pop I t ω pop.mStar)) :
    IsEProcess (worCVWealth pop I q side beta bet pop.mStar) ℱ P :=
  (isTestMartingale_worCVWealth hWoR hsupp hbeta_meas hbeta_mem hbet_meas hbet_fac).isEProcess

/-- At `m = pop.mStar`, `worCVWealth pop I q side beta bet pop.mStar t` has unit expectation. -/
theorem integral_worCVWealth_eq_one (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω + beta t ω * worControlVariate I q side t ω -
        worRemMean pop I t ω pop.mStar)) (t : ℕ) :
    ∫ ω, worCVWealth pop I q side beta bet pop.mStar t ω ∂P = 1 :=
  (isTestMartingale_worCVWealth hWoR hsupp hbeta_meas hbeta_mem hbet_meas
    hbet_fac).integral_eq_one t

/-- Type-I error control for `worCVWealth`: `P(∃ t ∈ [1, N], \widetilde{W}_t(m*) ≥ 1 / δ) ≤ δ`.
-/
theorem prop_SideCSthm_type_I_Icc (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet t ω * (worObs pop I q t ω + beta t ω * worControlVariate I q side t ω -
        worRemMean pop I t ω pop.mStar))
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N,
      1 / δ ≤ worCVWealth pop I q side beta bet pop.mStar t ω} ≤ δ := by
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 N,
        1 / δ ≤ worCVWealth pop I q side beta bet pop.mStar t ω} ⊆
      {ω | ∃ t : ℕ, 1 / δ ≤ worCVWealth pop I q side beta bet pop.mStar t ω} :=
    fun _ ⟨t, _, ht⟩ ↦ ⟨t, ht⟩
  exact (measureReal_mono hsub).trans
    ((isEProcess_worCVWealth hWoR hsupp hbeta_meas hbeta_mem hbet_meas
      hbet_fac).measureReal_exists_one_div_le hδ)

end CVWealthMartingale

/-- Control-variate `(1 - δ)`-confidence sequence:
`\mathcal{C}_t = \{m ∈ [0, 1] : \widetilde{W}_t(m) < 1 / δ\}`. -/
def controlVariateCS {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  {m ∈ Set.Icc 0 1 | worCVWealth pop I q side beta (bet m) m t ω < 1 / δ}

/-- Definitional equality for `controlVariateCS`. -/
lemma controlVariateCS_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) :
    controlVariateCS pop I q side beta bet δ t ω =
      {m ∈ Set.Icc 0 1 | worCVWealth pop I q side beta (bet m) m t ω < 1 / δ} := rfl

/-- Membership characterization for `controlVariateCS`. -/
@[simp, grind =]
lemma mem_controlVariateCS_iff {N : ℕ} {Ω : Type*} {pop : AuditPopulation N}
    {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ}
    {beta : ℕ → Ω → ℝ} {bet : ℝ → ℕ → Ω → ℝ} {δ : ℝ} {t : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ controlVariateCS pop I q side beta bet δ t ω ↔
      m ∈ Set.Icc 0 1 ∧ worCVWealth pop I q side beta (bet m) m t ω < 1 / δ := Iff.rfl

/-- Every `controlVariateCS` confidence set is contained in `Set.Icc 0 1`. -/
theorem controlVariateCS_subset_Icc {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ)
    (beta : ℕ → Ω → ℝ) (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) :
    controlVariateCS pop I q side beta bet δ t ω ⊆ Set.Icc 0 1 := fun _ hm ↦ hm.1

/-- Setting `beta = 0` in `controlVariateCS` recovers `bettingCS`. -/
@[simp, grind =]
theorem controlVariateCS_eq_bettingCS_of_beta_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ)
    (bet : ℝ → ℕ → Ω → ℝ) (δ : ℝ) :
    controlVariateCS pop I q side 0 bet δ = bettingCS pop I q bet δ := by
  funext t ω; simp [controlVariateCS_def, bettingCS_def]

section SideCSValidity

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
  {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {beta : ℕ → Ω → ℝ} {bet : ℝ → ℕ → Ω → ℝ}

/-- **Theorem 2 (`thm:SideCSthm`, confidence sequence validity)**: for any `side`, predictable
`beta` in `[-1, 1]` a.s., `q`, and `bet`, `controlVariateCS` is an `IsAuditConfidenceSeq` for
`pop.mStar` at miscoverage level `δ`. -/
theorem thm_SideCSthm_isAuditConfidenceSeq (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet pop.mStar t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet pop.mStar t ω * (worObs pop I q t ω +
        beta t ω * worControlVariate I q side t ω - worRemMean pop I t ω pop.mStar))
    {δ : ℝ} (hδ : 0 < δ) :
    IsAuditConfidenceSeq ℱ P N (controlVariateCS pop I q side beta bet δ) pop.mStar δ := by
  have hadp := worCVWealth_stronglyAdapted (pop := pop) (side := side) (m := pop.mStar)
    hWoR hbeta_meas hbet_meas
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · have hset : {ω | pop.mStar ∈ controlVariateCS pop I q side beta bet δ t ω} =
        {ω | worCVWealth pop I q side beta (bet pop.mStar) pop.mStar t ω < 1 / δ} := by
      ext ω; simp [pop.mStar_mem_Icc]
    exact hset ▸ measurableSet_lt (hadp t).measurable measurable_const
  · have hset : {ω | ∃ t ∈ Finset.Icc 1 N,
          pop.mStar ∉ controlVariateCS pop I q side beta bet δ t ω} =
        {ω | ∃ t ∈ Finset.Icc 1 N,
          1 / δ ≤ worCVWealth pop I q side beta (bet pop.mStar) pop.mStar t ω} := by
      ext ω; simp [pop.mStar_mem_Icc, not_lt]
    exact hset ▸ prop_SideCSthm_type_I_Icc hWoR hsupp hbeta_meas hbeta_mem hbet_meas hbet_fac hδ

/-- **Theorem 2 (`thm:SideCSthm`, RLFA guarantee)**: stopping `controlVariateCS` at
`auditStoppingTime` yields an `(ε, δ)`-RLFA whenever width `≤ ε` is reached by horizon `N`. -/
theorem thm_SideCSthm_isRLFA (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hsupp : ∀ t ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    (hbet_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (bet pop.mStar t))
    (hbet_fac : ∀ t ∈ Finset.Icc 1 N, 0 ≤ᵐ[P] fun ω ↦
      1 + bet pop.mStar t ω * (worObs pop I q t ω +
        beta t ω * worControlVariate I q side t ω - worRemMean pop I t ω pop.mStar))
    {δ ε : ℝ} (hδ : 0 < δ)
    (hterm : ∀ ω, ∃ t ∈ Finset.Icc 1 N,
      setWidth (controlVariateCS pop I q side beta bet δ t ω) ≤ ε) :
    IsRLFA P (fun ω ↦ controlVariateCS pop I q side beta bet δ
      (auditStoppingTime N (controlVariateCS pop I q side beta bet δ) ε ω) ω)
      pop.mStar ε δ :=
  isRLFA_stopped_of_isAuditConfidenceSeq
    (thm_SideCSthm_isAuditConfidenceSeq hWoR hsupp hbeta_meas hbeta_mem hbet_meas hbet_fac hδ) hterm

end SideCSValidity

/-! ### 3. Quadratic growth surrogate `\widetilde{B}_n`, predictable `β_n`, and betting -/

/-- Step-`t` control-variate payoff deviation `Z_t + β_t U_t - μ_t(m)`. -/
def worCVPayoffDev {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  worPayoffDev pop I q m t ω + beta t ω * worControlVariate I q side t ω

/-- Definitional equality for `worCVPayoffDev`. -/
@[grind =]
lemma worCVPayoffDev_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) :
    worCVPayoffDev pop I q side beta m t ω =
      worPayoffDev pop I q m t ω + beta t ω * worControlVariate I q side t ω := rfl

/-- `worCVPayoffDev` equals `(worStepEst + β_t U_t) - m`. -/
@[grind =]
theorem worCVPayoffDev_eq_worStepEst_sub {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    worCVPayoffDev pop I q side beta m t ω =
      worStepEst pop I q t ω + beta t ω * worControlVariate I q side t ω - m := by
  rw [worCVPayoffDev_def, worPayoffDev_eq_worStepEst_sub]; ring

/-- Setting `beta = 0` in `worCVPayoffDev` recovers `worPayoffDev`. -/
@[simp, grind =]
theorem worCVPayoffDev_zero_beta {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worCVPayoffDev pop I q side 0 m t ω = worPayoffDev pop I q m t ω := by
  rw [worCVPayoffDev_def]; simp

/-- Under `IsSequentialWoRSampling` and predictable `beta`, `worCVPayoffDev` is
`ℱ t`-strongly measurable for `t ∈ Finset.Icc 1 N`. -/
theorem worCVPayoffDev_stronglyMeasurable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {beta : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hbeta : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t)) (m : ℝ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ t] (worCVPayoffDev pop I q side beta m t) :=
  (worPayoffDev_stronglyMeasurable hWoR m ht).add
    (((hbeta t ht).mono (ℱ.mono (Nat.sub_le t 1))).mul
      (worControlVariate_stronglyMeasurable hWoR side ht))

/-- Control-variate quadratic growth surrogate `\widetilde{B}_t(λ, m)` (`main_arxiv.tex`,
Eq. (18)). -/
def worCVQuadGrowthBound {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m lam : ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  quadGrowthBound (worCVPayoffDev pop I q side beta m t ω) lam

/-- Definitional equality for `worCVQuadGrowthBound`. -/
@[grind =]
lemma worCVQuadGrowthBound_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m lam : ℝ) (t : ℕ)
    (ω : Ω) :
    worCVQuadGrowthBound pop I q side beta m lam t ω =
      quadGrowthBound (worCVPayoffDev pop I q side beta m t ω) lam := rfl

/-- Setting `beta = 0` recovers `worQuadGrowthBound` (`main_arxiv.tex`, line 401). -/
@[simp, grind =]
theorem worCVQuadGrowthBound_zero_beta {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m lam : ℝ) (t : ℕ)
    (ω : Ω) :
    worCVQuadGrowthBound pop I q side 0 m lam t ω = worQuadGrowthBound pop I q m lam t ω := by
  simp [worCVQuadGrowthBound_def, worQuadGrowthBound_def]

/-- Whenever `|lam * worCVPayoffDev pop I q side beta m t ω| ≤ 1 / 2`, `worCVQuadGrowthBound`
lower-bounds `oneStepGrowthRate (worCVPayoffDev pop I q side beta m t ω) lam`. -/
theorem worCVQuadGrowthBound_le_oneStepGrowthRate {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    {m lam : ℝ} {t : ℕ} {ω : Ω}
    (h : |lam * worCVPayoffDev pop I q side beta m t ω| ≤ 1 / 2) :
    worCVQuadGrowthBound pop I q side beta m lam t ω ≤
      oneStepGrowthRate (worCVPayoffDev pop I q side beta m t ω) lam :=
  quadGrowthBound_le_oneStepGrowthRate h

/-- Cumulative control-variate quadratic growth bound over `Finset.Icc 1 n`. -/
theorem sum_worCVQuadGrowthBound_eq {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    (m lam : ℝ) (n : ℕ) (ω : Ω) :
    (∑ t ∈ Finset.Icc 1 n, worCVQuadGrowthBound pop I q side beta m lam t ω) =
      lam * (∑ t ∈ Finset.Icc 1 n, worCVPayoffDev pop I q side beta m t ω) -
        lam ^ 2 * (∑ t ∈ Finset.Icc 1 n, (worCVPayoffDev pop I q side beta m t ω) ^ 2) :=
  sum_quadGrowthBound_eq (fun t ↦ worCVPayoffDev pop I q side beta m t ω) n lam

/-- Clamped retrospective Kelly bet maximizes `∑ t ∈ [1, n], \widetilde{B}_t(λ, m)` over
`λ ∈ [-1/(2c), 1/(2c)]`. -/
theorem sum_worCVQuadGrowthBound_le_clampedKellyBet {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    {m c lam : ℝ} {n : ℕ} {ω : Ω} (hc : 0 < c)
    (hV : 0 < ∑ t ∈ Finset.Icc 1 n, (worCVPayoffDev pop I q side beta m t ω) ^ 2)
    (hlam : lam ∈ Set.Icc (-1 / (2 * c)) (1 / (2 * c))) :
    (∑ t ∈ Finset.Icc 1 n, worCVQuadGrowthBound pop I q side beta m lam t ω) ≤
      ∑ t ∈ Finset.Icc 1 n, worCVQuadGrowthBound pop I q side beta m (clampedKellyBet c
        (∑ j ∈ Finset.Icc 1 n, worCVPayoffDev pop I q side beta m j ω)
        (∑ j ∈ Finset.Icc 1 n, (worCVPayoffDev pop I q side beta m j ω) ^ 2)) t ω := by
  rw [sum_worCVQuadGrowthBound_eq, sum_worCVQuadGrowthBound_eq]
  exact quad_obj_le_at_clampedKellyBet hc hV hlam

/-- Empirical denominator sum `∑ t ∈ [1, n], (Z_t - μ_t(m) + β U_t)^2` (Eq. (20)). -/
def worCVDenomSum {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (n : ℕ) (β : ℝ) (ω : Ω) : ℝ :=
  cvDenomSum (fun j ↦ worPayoffDev pop I q m j ω) (fun j ↦ worControlVariate I q side j ω) n β

/-- Definitional equality for `worCVDenomSum`. -/
@[grind =]
lemma worCVDenomSum_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (n : ℕ) (β : ℝ) (ω : Ω) :
    worCVDenomSum pop I q side m n β ω =
      cvDenomSum (fun j ↦ worPayoffDev pop I q m j ω)
        (fun j ↦ worControlVariate I q side j ω) n β := rfl

/-- Hindsight constrained minimizer `β*_n ∈ [-1, 1]` of `worCVDenomSum` (Eq. (20)). -/
def worOptBeta {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  clampedOptBeta (fun j ↦ worPayoffDev pop I q m j ω) (fun j ↦ worControlVariate I q side j ω) n

/-- Definitional equality for `worOptBeta`. -/
@[grind =]
lemma worOptBeta_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    worOptBeta pop I q side m n ω = clampedOptBeta (fun j ↦ worPayoffDev pop I q m j ω)
      (fun j ↦ worControlVariate I q side j ω) n := rfl

/-- `worOptBeta` always takes values in `[-1, 1]`. -/
theorem worOptBeta_mem_Icc {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    worOptBeta pop I q side m n ω ∈ Set.Icc (-1) 1 := clampedOptBeta_mem_Icc _ _ n

/-- **Constrained optimality of `worOptBeta` on `[-1, 1]`** (Eq. (20)): when
`0 < ∑ t ∈ [1, n], U_t^2`, `worOptBeta` minimizes `worCVDenomSum` over `β ∈ [-1, 1]`. -/
theorem cvDenomSum_worOptBeta_le {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (n : ℕ) (ω : Ω)
    (hU : 0 < ∑ t ∈ Finset.Icc 1 n, (worControlVariate I q side t ω) ^ 2)
    {β : ℝ} (hβ : β ∈ Set.Icc (-1) 1) :
    worCVDenomSum pop I q side m n (worOptBeta pop I q side m n ω) ω ≤
      worCVDenomSum pop I q side m n β ω :=
  cvDenomSum_clampedOptBeta_le _ _ n hU hβ

/-- Hindsight `worOptBeta` never increases the empirical second-order denominator compared to
`β = 0` whenever `0 < ∑ t ∈ [1, n], U_t^2`. -/
theorem worCVDenomSum_worOptBeta_le_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (m : ℝ) (n : ℕ) (ω : Ω)
    (hU : 0 < ∑ t ∈ Finset.Icc 1 n, (worControlVariate I q side t ω) ^ 2) :
    worCVDenomSum pop I q side m n (worOptBeta pop I q side m n ω) ω ≤
      ∑ t ∈ Finset.Icc 1 n, (worPayoffDev pop I q m t ω) ^ 2 := by
  have h0 := cvDenomSum_worOptBeta_le pop I q side m n ω hU (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
  simpa [worCVDenomSum_def, cvDenomSum_def] using h0

/-- Predictable control-variate weight sequence `β_n` (Eq. (21)): `0` at `n ≤ 1`, and
`max (-1) (min 1 (c_n * unconstrainedOptBeta (n - 1)))` for `n ≥ 2`. -/
def worPredictableOptBeta {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (c : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  predictableOptBeta (fun j ↦ c j ω) (fun j ↦ worPayoffDev pop I q m j ω)
    (fun j ↦ worControlVariate I q side j ω) n

/-- Definitional equality for `worPredictableOptBeta`. -/
@[grind =]
lemma worPredictableOptBeta_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (c : ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    worPredictableOptBeta pop I q side c m n ω =
      predictableOptBeta (fun j ↦ c j ω) (fun j ↦ worPayoffDev pop I q m j ω)
        (fun j ↦ worControlVariate I q side j ω) n := rfl

/-- At `n = 0`, `worPredictableOptBeta` vanishes. -/
@[simp, grind =]
lemma worPredictableOptBeta_zero {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (c : ℕ → Ω → ℝ)
    (m : ℝ) (ω : Ω) :
    worPredictableOptBeta pop I q side c m 0 ω = 0 := predictableOptBeta_zero _ _ _

/-- At `n = 1`, `worPredictableOptBeta` vanishes (`β_1 = 0`). -/
@[simp, grind =]
lemma worPredictableOptBeta_one {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (c : ℕ → Ω → ℝ)
    (m : ℝ) (ω : Ω) :
    worPredictableOptBeta pop I q side c m 1 ω = 0 := predictableOptBeta_one _ _ _

/-- `worPredictableOptBeta` always takes values in `[-1, 1]`. -/
theorem worPredictableOptBeta_mem_Icc {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (c : ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    worPredictableOptBeta pop I q side c m n ω ∈ Set.Icc (-1) 1 :=
  predictableOptBeta_mem_Icc _ _ _ n

/-- Under `IsSequentialWoRSampling` and `ℱ (n - 1)`-measurable `c n`,
`worPredictableOptBeta pop I q side c m n` is `ℱ (n - 1)`-strongly measurable for
`n ∈ Finset.Icc 1 N`. -/
theorem stronglyMeasurable_worPredictableOptBeta {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {c : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (m : ℝ) {n : ℕ} (hn : n ∈ Finset.Icc 1 N)
    (hc : StronglyMeasurable[ℱ (n - 1)] (c n)) :
    StronglyMeasurable[ℱ (n - 1)] (worPredictableOptBeta pop I q side c m n) := by
  by_cases hn1 : n ≤ 1
  · have heq : worPredictableOptBeta pop I q side c m n = fun _ ↦ 0 := by
      ext ω; rw [worPredictableOptBeta_def, predictableOptBeta_def, ite_eq_left_iff.mpr fun h ↦
        absurd hn1 h]
    exact heq ▸ stronglyMeasurable_const
  · have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 1)) :
        StronglyMeasurable[ℱ (n - 1)] (worPayoffDev pop I q m j) ∧
          StronglyMeasurable[ℱ (n - 1)] (worControlVariate I q side j) := by
      have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans ((Nat.sub_le n 1).trans (Finset.mem_Icc.mp hn).2)⟩
      have hmono := ℱ.mono (Finset.mem_Icc.mp hj).2
      exact ⟨(worPayoffDev_stronglyMeasurable hWoR m hjN).mono hmono,
        (worControlVariate_stronglyMeasurable hWoR side hjN).mono hmono⟩
    have hnum := Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 (n - 1)) fun j hj ↦
      (hterm j hj).1.mul (hterm j hj).2
    have hden := Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 (n - 1)) fun j hj ↦
      (hterm j hj).2.pow 2
    have hclamp : StronglyMeasurable[ℱ (n - 1)] fun ω ↦ max (-1 : ℝ) (min (1 : ℝ)
        (c n ω * (-(∑ j ∈ Finset.Icc 1 (n - 1),
            worPayoffDev pop I q m j ω * worControlVariate I q side j ω) /
          ∑ j ∈ Finset.Icc 1 (n - 1), (worControlVariate I q side j ω) ^ 2))) :=
      (measurable_const.max
        (measurable_const.min (hc.mul (hnum.neg.div hden)).measurable)).stronglyMeasurable
    have heq : worPredictableOptBeta pop I q side c m n = fun ω ↦ max (-1 : ℝ) (min (1 : ℝ)
        (c n ω * (-(∑ j ∈ Finset.Icc 1 (n - 1),
            worPayoffDev pop I q m j ω * worControlVariate I q side j ω) /
          ∑ j ∈ Finset.Icc 1 (n - 1), (worControlVariate I q side j ω) ^ 2))) := by
      ext ω; rw [worPredictableOptBeta_def, predictableOptBeta_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn1, unconstrainedOptBeta_def]
    exact heq ▸ hclamp

/-- Safely rescaled predictable `ApproxKelly` bet for `worCVWealth`. -/
def safeCVApproxKellyBet {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ)
    (ω : Ω) : ℝ :=
  let r := approxKellyRatio (fun j ↦ worCVPayoffDev pop I q side beta m j ω) t
  let S := ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i +
    beta t ω * (side i - ∑ j : Fin N, q t ω j * side j) - worRemMean pop I t ω m|
  (1 / (2 * max 1 (|r| * S))) * r

/-- Definitional equality for `safeCVApproxKellyBet`. -/
@[grind =]
lemma safeCVApproxKellyBet_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    safeCVApproxKellyBet pop I q side beta m t ω =
      (1 / (2 * max 1 (|approxKellyRatio (fun j ↦ worCVPayoffDev pop I q side beta m j ω) t| *
        ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i +
          beta t ω * (side i - ∑ j : Fin N, q t ω j * side j) - worRemMean pop I t ω m|))) *
        approxKellyRatio (fun j ↦ worCVPayoffDev pop I q side beta m j ω) t := rfl

/-- At `t = 1`, `safeCVApproxKellyBet` vanishes. -/
@[simp, grind =]
lemma safeCVApproxKellyBet_one {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m : ℝ) (ω : Ω) :
    safeCVApproxKellyBet pop I q side beta m 1 ω = 0 := by simp [safeCVApproxKellyBet_def]

/-- Under `IsSequentialWoRSampling` and predictable `beta`, `safeCVApproxKellyBet ... t` is
`ℱ (t - 1)`-strongly measurable for every `t ∈ Finset.Icc 1 N`. -/
theorem stronglyMeasurable_safeCVApproxKellyBet {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {pop : AuditPopulation N} {I : ℕ → Ω → Fin N}
    {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {beta : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q)
    (hbeta : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t)) (m : ℝ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ (t - 1)] (safeCVApproxKellyBet pop I q side beta m t) := by
  have hdev (j : ℕ) (hj : j ∈ Finset.Ico 1 t) :
      StronglyMeasurable[ℱ (t - 1)] (worCVPayoffDev pop I q side beta m j) := by
    have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
      (Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2).trans
        ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2)⟩
    exact (worCVPayoffDev_stronglyMeasurable hWoR hbeta m hjN).mono
      (ℱ.mono (Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2))
  have hr : StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ approxKellyRatio (fun j ↦ worCVPayoffDev pop I q side beta m j ω) t) :=
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ hdev j hj).div
      (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ (hdev j hj).pow 2)
  have hμ_S : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ ∑ j : Fin N, q t ω j * side j) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((hWoR t ht).2.1 j).mul stronglyMeasurable_const
  have hS : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ ∑ i : Fin N,
      |stepObs pop.weight pop.f (q t ω) i +
        beta t ω * (side i - ∑ j : Fin N, q t ω j * side j) - worRemMean pop I t ω m|) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      continuous_abs.comp_stronglyMeasurable
        (((stronglyMeasurable_const.mul (stronglyMeasurable_const.div ((hWoR t ht).2.1 i))).add
          ((hbeta t ht).mul (stronglyMeasurable_const.sub hμ_S))).sub
          (worRemMean_stronglyMeasurable hWoR ht m))
  have hmax : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ max (1 : ℝ)
      (|approxKellyRatio (fun j ↦ worCVPayoffDev pop I q side beta m j ω) t| *
        ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i +
          beta t ω * (side i - ∑ j : Fin N, q t ω j * side j) -
          worRemMean pop I t ω m|)) :=
    (measurable_const.max
      ((continuous_abs.comp_stronglyMeasurable hr).mul hS).measurable).stronglyMeasurable
  exact (stronglyMeasurable_const.div (stronglyMeasurable_const.mul hmax)).mul hr

/-- Everywhere quadratic-validity bound: `|safeCVApproxKellyBet * worCVPayoffDev| ≤ 1 / 2`. -/
theorem abs_safeCVApproxKellyBet_mul_worCVPayoffDev_le_half {N : ℕ} {Ω : Type*}
    (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ)
    (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    |safeCVApproxKellyBet pop I q side beta m t ω *
      worCVPayoffDev pop I q side beta m t ω| ≤ 1 / 2 := by
  let r := approxKellyRatio (fun j ↦ worCVPayoffDev pop I q side beta m j ω) t
  let S := ∑ i : Fin N, |stepObs pop.weight pop.f (q t ω) i +
    beta t ω * (side i - ∑ j : Fin N, q t ω j * side j) - worRemMean pop I t ω m|
  have hdev : |worCVPayoffDev pop I q side beta m t ω| ≤ S := by
    rw [worCVPayoffDev_def, worPayoffDev_def, worObs_def, worControlVariate_def]
    rw [show stepObs pop.weight pop.f (q t ω) (I t ω) - worRemMean pop I t ω m +
        beta t ω * (side (I t ω) - ∑ j : Fin N, q t ω j * side j) =
        stepObs pop.weight pop.f (q t ω) (I t ω) + beta t ω * (side (I t ω) -
        ∑ j : Fin N, q t ω j * side j) - worRemMean pop I t ω m by ring]
    exact Finset.single_le_sum (f := fun i ↦ |stepObs pop.weight pop.f (q t ω) i +
      beta t ω * (side i - ∑ j : Fin N, q t ω j * side j) - worRemMean pop I t ω m|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (I t ω))
  have hmax_pos : 0 < max 1 (|r| * S) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hscale_nn : 0 ≤ 1 / (2 * max 1 (|r| * S)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two hmax_pos.le)
  calc |safeCVApproxKellyBet pop I q side beta m t ω *
        worCVPayoffDev pop I q side beta m t ω|
      = (1 / (2 * max 1 (|r| * S))) * (|r| * |worCVPayoffDev pop I q side beta m t ω|) := by
        rw [safeCVApproxKellyBet_def, mul_assoc, abs_mul, abs_of_nonneg hscale_nn, abs_mul]
    _ ≤ (1 / (2 * max 1 (|r| * S))) * (|r| * S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdev (abs_nonneg _)) hscale_nn
    _ ≤ (1 / (2 * max 1 (|r| * S))) * max 1 (|r| * S) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hscale_nn
    _ = 1 / 2 := by field_simp [hmax_pos.ne']

/-- Everywhere strict positivity of the one-step wealth factor under `safeCVApproxKellyBet`. -/
theorem one_add_safeCVApproxKellyBet_mul_pos {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ)
    (m : ℝ) (t : ℕ) (ω : Ω) :
    0 < 1 + safeCVApproxKellyBet pop I q side beta m t ω *
      (worObs pop I q t ω + beta t ω * worControlVariate I q side t ω -
        worRemMean pop I t ω m) := by
  have habs := abs_safeCVApproxKellyBet_mul_worCVPayoffDev_le_half pop I q side beta m t ω
  rw [abs_le, worCVPayoffDev_def, worPayoffDev_def] at habs
  linarith [habs.1]

/-- Everywhere quadratic lower bound on the one-step log-growth rate under
`safeCVApproxKellyBet`. -/
theorem worCVQuadGrowthBound_le_oneStepGrowthRate_safeCVApproxKelly {N : ℕ} {Ω : Type*}
    (pop : AuditPopulation N) (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ)
    (side : Fin N → ℝ) (beta : ℕ → Ω → ℝ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worCVQuadGrowthBound pop I q side beta m
        (safeCVApproxKellyBet pop I q side beta m t ω) t ω ≤
      oneStepGrowthRate (worCVPayoffDev pop I q side beta m t ω)
        (safeCVApproxKellyBet pop I q side beta m t ω) :=
  worCVQuadGrowthBound_le_oneStepGrowthRate pop I q side beta
    (abs_safeCVApproxKellyBet_mul_worCVPayoffDev_le_half pop I q side beta m t ω)

/-! ### 4. Time-uniform concentration of `∑ β_t U_t` (`prop:control-variates-1`) -/

private lemma log_log_two_mul_add_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    0 < Real.log (Real.log (2 * (n : ℝ))) +
      (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ) := by
  have h2_le : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog2_lb : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hll2 : -(1 / 2 : ℝ) < Real.log (Real.log (2 * (n : ℝ))) := by
    have h1 : 1 - (693 / 1000 : ℝ)⁻¹ ≤ Real.log (693 / 1000 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h2 := Real.log_lt_log (by norm_num) hlog2_lb
    have h3 := Real.log_le_log (lt_trans (by norm_num) hlog2_lb)
      (Real.log_le_log (by norm_num) h2_le)
    linarith
  have hratio_ge : (2 : ℝ) ^ (3 : ℕ) ≤ (104 / 10 : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog_ratio : (3 : ℝ) * (693 / 1000 : ℝ) < Real.log ((104 / 10 : ℝ) / δ) := by
    have hpow : Real.log ((2 : ℝ) ^ (3 : ℕ)) = (3 : ℝ) * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    calc (3 : ℝ) * (693 / 1000 : ℝ) < 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ = Real.log ((2 : ℝ) ^ (3 : ℕ)) := hpow.symm
      _ ≤ Real.log ((104 / 10 : ℝ) / δ) := Real.log_le_log (by norm_num) hratio_ge
  linarith

/-- Expanded ratio form of `howardBound n δ / n` for `1 ≤ n` and `δ ∈ (0, 1]`. -/
theorem howardBound_div_eq {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    howardBound n δ / (n : ℝ) = (17 / 10 : ℝ) * Real.sqrt
      ((Real.log (Real.log (2 * (n : ℝ))) +
        (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)) / (n : ℝ)) := by
  let R : ℝ := Real.log (Real.log (2 * (n : ℝ))) +
    (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)
  have hR_pos : 0 < R := log_log_two_mul_add_pos hn hδ0 hδ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [howardBound_def, mul_div_assoc]
  congr 1
  change Real.sqrt ((n : ℝ) * R) / (n : ℝ) = Real.sqrt (R / (n : ℝ))
  rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hR_pos.le]
  field_simp [hsn_pos.ne']
  exact Real.sq_sqrt hn_pos.le

/-- Explicit `O(√(log (log n / δ) / n))` upper bound on `howardBound n δ / n` for all `3 ≤ n` and
`δ ∈ (0, 1]` with universal constant `10`. -/
theorem howardBound_div_le_ten_sqrt_log_log {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    howardBound n δ / (n : ℝ) ≤
      10 * Real.sqrt (Real.log (Real.log (n : ℝ) / δ) / (n : ℝ)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hexp_inv : Real.exp (1 / 11 : ℝ) ≤ 11 / 10 := by
    have h1 := Real.add_one_le_exp (-(1 / 11 : ℝ))
    rw [Real.exp_neg] at h1
    calc Real.exp (1 / 11 : ℝ) = ((Real.exp (1 / 11 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (10 / 11 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 11 / 10 := by norm_num
  have hexp_12 : Real.exp (12 / 11 : ℝ) < 3 := by
    rw [show (12 / 11 : ℝ) = 1 + 1 / 11 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 11 : ℝ)]
  have hlogn_gt : (12 / 11 : ℝ) < Real.log (n : ℝ) :=
    ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_12).trans_le
      (Real.log_le_log (by norm_num) hn3)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlln_lb : (1 / 12 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : 1 - (12 / 11 : ℝ)⁻¹ ≤ Real.log (12 / 11 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h2 := Real.log_le_log (by norm_num) hlogn_gt.le
    linarith
  have hll2n_le : Real.log (Real.log (2 * (n : ℝ))) ≤
      Real.log 2 + Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have hsq : Real.log ((n : ℝ) ^ 2) = 2 * Real.log (n : ℝ) := by
        rw [Real.log_pow]; norm_num
      exact hsq ▸ Real.log_le_log (by positivity) (by nlinarith)
    calc Real.log (Real.log (2 * (n : ℝ)))
        ≤ Real.log (2 * Real.log (n : ℝ)) := Real.log_le_log (Real.log_pos (by linarith)) h1
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) := Real.log_mul two_ne_zero hlogn_pos.ne'
  have hlog104_le : Real.log (104 / 10 : ℝ) ≤ 2 * Real.log 2 + 1 := by
    have h104_lt : (104 / 10 : ℝ) < 4 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 := Real.log_le_log (by norm_num) h104_lt.le
    have h2 : Real.log (4 * Real.exp 1) = Real.log ((2 : ℝ) ^ (2 : ℕ)) + Real.log (Real.exp 1) := by
      rw [← Real.log_mul (by norm_num) (Real.exp_pos 1).ne']; norm_num
    rw [h2, Real.log_pow, Real.log_exp] at h1; simpa using h1
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog_delta : Real.log ((104 / 10 : ℝ) / δ) = Real.log (104 / 10 : ℝ) + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by norm_num) (one_div_pos.mpr hδ0).ne']
  have hnum_le : Real.log (Real.log (2 * (n : ℝ))) +
        (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ) ≤
      31 * Real.log (Real.log (n : ℝ) / δ) := by
    have hsplit : Real.log (Real.log (n : ℝ) / δ) =
        Real.log (Real.log (n : ℝ)) + Real.log (1 / δ) := by
      rw [div_eq_mul_one_div, Real.log_mul hlogn_pos.ne' (one_div_pos.mpr hδ0).ne']
    rw [hsplit, hlog_delta]
    linarith [Real.log_two_lt_d9]
  have hden_nn : 0 ≤ Real.log (Real.log (n : ℝ) / δ) :=
    (Real.log_pos ((one_lt_div hδ0).mpr (by linarith))).le
  have hsq_le : (17 / 10 : ℝ) ^ 2 * ((Real.log (Real.log (2 * (n : ℝ))) +
        (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)) / (n : ℝ)) ≤
      (10 : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ) / δ) / (n : ℝ)) := by
    calc (17 / 10 : ℝ) ^ 2 * ((Real.log (Real.log (2 * (n : ℝ))) +
            (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)) / (n : ℝ))
        ≤ (17 / 10 : ℝ) ^ 2 * ((31 * Real.log (Real.log (n : ℝ) / δ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hn_pos.le) (by positivity)
      _ = ((17 / 10 : ℝ) ^ 2 * 31) * (Real.log (Real.log (n : ℝ) / δ) / (n : ℝ)) := by ring
      _ ≤ (10 : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ) / δ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hden_nn hn_pos.le)
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (by norm_num),
    Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (by norm_num)] at hsqrt_le
  exact (howardBound_div_eq (by omega : 1 ≤ n) hδ0 hδ1).trans_le hsqrt_le

/-- **Proposition 2 (`prop:control-variates-1`, time-uniform Howard Eq. (11) concentration)**:
for any `[0, 1]`-valued `side`, predictable `beta` in `[-1, 1]` a.s., horizon `N : ℕ`, and
`δ ∈ (0, 1]`,
`P.real {ω | ∃ n ∈ [1, N], howardBound n δ / n < |(∑ t ∈ [1, n], β_t U_t) / n|} < δ`. -/
theorem prop_control_variates_1 {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {beta : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (hside : ∀ i, side i ∈ Set.Icc 0 1)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, howardBound n δ / (n : ℝ) <
      |(∑ t ∈ Finset.Icc 1 n, beta t ω * worControlVariate I q side t ω) / (n : ℝ)|} < δ := by
  let X : ℕ → Ω → ℝ := fun k ω ↦
    if k < N then beta (k + 1) ω * worControlVariate I q side (k + 1) ω else 0
  have hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k) := fun k ↦ by
    by_cases hk : k < N
    · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
      have heq : X k = fun ω ↦ beta (k + 1) ω * worControlVariate I q side (k + 1) ω := by
        ext ω; simp [X, hk]
      exact heq ▸ ((hbeta_meas (k + 1) hk1).mono (ℱ.mono k.le_succ)).mul
        (worControlVariate_stronglyMeasurable hWoR side hk1)
    · have heq : X k = 0 := by ext ω; simp [X, hk]
      exact heq ▸ stronglyMeasurable_const
  have hX_abs : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ 1 := fun k ↦ by
    by_cases hk : k < N
    · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
      filter_upwards [hbeta_mem (k + 1) hk1] with ω hbω
      have hU := abs_worControlVariate_le_one I q hside ((hWoR (k + 1) hk1).2.2.1 ω)
      simp only [X, hk, ↓reduceIte, abs_mul]
      exact (mul_le_mul (abs_le.mpr hbω) hU (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · exact Eventually.of_forall fun ω ↦ by simp [X, hk]
  have hX_mean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    by_cases hk : k < N
    · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
      have heq : X k = fun ω ↦ beta (k + 1) ω * worControlVariate I q side (k + 1) ω := by
        ext ω; simp [X, hk]
      have hX_int : Integrable (X k) P :=
        Integrable.of_bound ((hX_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable 1 (hX_abs k)
      have hpull := condExp_mul_of_stronglyMeasurable_left
        (by simpa only [Nat.add_sub_cancel] using hbeta_meas (k + 1) hk1)
        (heq ▸ hX_int) (integrable_worControlVariate hWoR side hk1)
      have hce_U := condExp_worControlVariate_eq_zero hWoR side hk1
      rw [Nat.add_sub_cancel] at hce_U
      filter_upwards [hpull, hce_U] with ω hp hU
      rw [heq]
      have hp' : P[fun x ↦ beta (k + 1) x * worControlVariate I q side (k + 1) x | ℱ k] ω =
          beta (k + 1) ω * P[worControlVariate I q side (k + 1) | ℱ k] ω := hp
      have hU' : P[worControlVariate I q side (k + 1) | ℱ k] ω = 0 := hU
      rw [hp', hU', mul_zero]; rfl
    · have heq : X k = 0 := by ext ω; simp [X, hk]
      rw [heq, condExp_zero]
  have hsum_eq (n : ℕ) (hnN : n ≤ N) (ω : Ω) :
      ∑ j ∈ Finset.range n, X j ω =
        ∑ t ∈ Finset.Icc 1 n, beta t ω * worControlVariate I q side t ω := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N := hnN
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ih hm_lt.le, hIcc, Finset.sum_insert (by simp), add_comm]
      simp [X, hm_lt]
  have hset : {ω | ∃ n ∈ Finset.Icc 1 N, howardBound n δ / (n : ℝ) <
        |(∑ t ∈ Finset.Icc 1 n, beta t ω * worControlVariate I q side t ω) / (n : ℝ)|} =
      {ω | ∃ n ∈ Finset.Icc 1 N, howardBound n δ < |∑ j ∈ Finset.range n, X j ω|} := by
    ext ω
    refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [abs_div, abs_of_pos hn_pos, div_lt_div_iff_of_pos_right hn_pos,
      hsum_eq n (Finset.mem_Icc.mp hn).2 ω]
  rw [hset]
  exact martingale_howard_eq11_abs_of_ae_abs_le_one hX_meas hX_mean hX_abs N hδ0 hδ1

/-- **Proposition 2 (`prop:control-variates-1`, `O(√(log (log n / δ) / n))` form)**:
for all `n ∈ [3, N]` simultaneously, `|(∑ t ∈ [1, n], β_t U_t) / n| ≤ 10 √(log (log n / δ) / n)`
with probability strictly greater than `1 - δ`. -/
theorem prop_control_variates_1_sqrt_log_log {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ} {side : Fin N → ℝ} {beta : ℕ → Ω → ℝ}
    (hWoR : IsSequentialWoRSampling ℱ P I q) (hside : ∀ i, side i ∈ Set.Icc 0 1)
    (hbeta_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (t - 1)] (beta t))
    (hbeta_mem : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂P, beta t ω ∈ Set.Icc (-1) 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∃ n ∈ Finset.Icc 3 N,
      10 * Real.sqrt (Real.log (Real.log (n : ℝ) / δ) / (n : ℝ)) <
        |(∑ t ∈ Finset.Icc 1 n, beta t ω * worControlVariate I q side t ω) / (n : ℝ)|} < δ := by
  have hsub : {ω | ∃ n ∈ Finset.Icc 3 N,
        10 * Real.sqrt (Real.log (Real.log (n : ℝ) / δ) / (n : ℝ)) <
          |(∑ t ∈ Finset.Icc 1 n, beta t ω * worControlVariate I q side t ω) / (n : ℝ)|} ⊆
      {ω | ∃ n ∈ Finset.Icc 1 N, howardBound n δ / (n : ℝ) <
        |(∑ t ∈ Finset.Icc 1 n, beta t ω * worControlVariate I q side t ω) / (n : ℝ)|} := by
    rintro ω ⟨n, hn, hlt⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn3, hnN⟩
    exact ⟨n, Finset.mem_Icc.mpr ⟨by omega, hnN⟩,
      lt_of_le_of_lt (howardBound_div_le_ten_sqrt_log_log hn3 hδ0 hδ1) hlt⟩
  exact (measureReal_mono hsub).trans_lt
    (prop_control_variates_1 hWoR hside hbeta_meas hbeta_mem hδ0 hδ1)

/-! ### 5. Concrete `WoRSpace 3` witness for `thm:SideCSthm` and `prop:control-variates-1` -/

private lemma propMSupport_of_worSpace3 (pop : AuditPopulation 3) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 3) (ω : WoRSpace 3) {i : Fin 3}
    (hi : i ∈ remainingIndices (worSpaceIndex 3) t ω) :
    worSpaceStrategy 3 (propMAdaptiveRule pop) t ω i ≠ 0 := by
  have himg : remainingIndices (worSpaceIndex 3) t ω =
      Finset.univ \ Finset.univ.image (worSpacePrefix 3 (t - 1) ω) := by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht3 : t ≤ 3 := (Finset.mem_Icc.mp ht).2
    rw [remainingIndices_def]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, true_and, worSpacePrefix_def]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ ⟨⟨j - 1, by omega⟩, by simp [show j - 1 + 1 = j by omega, hji]⟩,
      fun ⟨j, hji⟩ ↦ ⟨j.1 + 1, ⟨Nat.succ_pos _, by omega⟩, hji⟩⟩
  change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 (t - 1) ω))
    pop.weight i ≠ 0
  rw [propMDist_of_mem _ (himg ▸ hi)]
  have hsum : 0 < ∑ j ∈ Finset.univ \ Finset.univ.image (worSpacePrefix 3 (t - 1) ω),
      pop.weight j := Finset.sum_pos (fun j _ ↦ txWeight_pos pop.m_pos j) ⟨i, himg ▸ hi⟩
  exact div_ne_zero (txWeight_pos pop.m_pos i).ne' hsum.ne'

local instance instIsProbabilityMeasure_benchmarkPropMMeasure_cv :
    IsProbabilityMeasure benchmarkPropMMeasure :=
  show IsProbabilityMeasure (worSpaceMeasure _ _) from inferInstance

/-- **Concrete `ControlVariateCS` and `prop:control-variates-1` witness** on
`(WoRSpace 3, benchmarkPropMMeasure, benchmarkAuditPop3)` with non-constant `side`, predictable
`beta = worPredictableOptBeta ... (1 / 2)`, and `bet = safeCVApproxKellyBet`. -/
theorem benchmarkPropM_controlVariateCS_witness :
    let pop := benchmarkAuditPop3
    let I := worSpaceIndex 3
    let q := worSpaceStrategy 3 (propMAdaptiveRule pop)
    let side : Fin 3 → ℝ := ![1 / 5, 1 / 2, 4 / 5]
    let beta := worPredictableOptBeta pop I q side (fun _ _ ↦ 1) (1 / 2)
    let bet := safeCVApproxKellyBet pop I q side beta
    (∀ {δ : ℝ}, 0 < δ → IsAuditConfidenceSeq (worSpaceFiltration 3) benchmarkPropMMeasure 3
      (controlVariateCS pop I q side beta bet δ) pop.mStar δ) ∧
    (∃ ω : WoRSpace 3, beta 2 ω ≠ 0 ∧
      0 ∉ controlVariateCS pop I q side beta bet (4 / 5) 3 ω) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      benchmarkPropMMeasure.real {ω | ∃ n ∈ Finset.Icc 1 3, howardBound n δ / (n : ℝ) <
        |(∑ t ∈ Finset.Icc 1 n, beta t ω * worControlVariate I q side t ω) / (n : ℝ)|} < δ) := by
  dsimp only
  let pop := benchmarkAuditPop3
  let I := worSpaceIndex 3
  let q := worSpaceStrategy 3 (propMAdaptiveRule pop)
  let side : Fin 3 → ℝ := ![1 / 5, 1 / 2, 4 / 5]
  let beta := worPredictableOptBeta pop I q side (fun _ _ ↦ 1) (1 / 2)
  let bet := safeCVApproxKellyBet pop I q side beta
  have hWoR := isSequentialWoRSampling_benchmarkPropMMeasure
  have hside : ∀ i, side i ∈ Set.Icc 0 1 := fun i ↦ by fin_cases i <;> simp [side] <;> norm_num
  have hbeta_meas : ∀ t ∈ Finset.Icc 1 3, StronglyMeasurable[worSpaceFiltration 3 (t - 1)]
      (beta t) := fun _ ht ↦ stronglyMeasurable_worPredictableOptBeta hWoR (1 / 2) ht
    stronglyMeasurable_const
  have hbeta_mem : ∀ t ∈ Finset.Icc 1 3, ∀ᵐ ω ∂benchmarkPropMMeasure,
      beta t ω ∈ Set.Icc (-1) 1 := fun t _ ↦
    Eventually.of_forall fun ω ↦ worPredictableOptBeta_mem_Icc _ _ _ _ _ _ t ω
  refine ⟨fun {δ} hδ ↦ thm_SideCSthm_isAuditConfidenceSeq hWoR
    (fun _ ht ↦ Eventually.of_forall fun ω _ hi _ ↦ propMSupport_of_worSpace3 pop ht ω hi)
    hbeta_meas hbeta_mem
    (fun _ ht ↦ stronglyMeasurable_safeCVApproxKellyBet hWoR hbeta_meas pop.mStar ht)
    (fun t _ ↦ Eventually.of_forall fun ω ↦
      (one_add_safeCVApproxKellyBet_mul_pos pop I q side beta pop.mStar t ω).le) hδ,
    ?_, fun {δ} hδ0 hδ1 ↦ prop_control_variates_1 hWoR hside hbeta_meas hbeta_mem hδ0 hδ1⟩
  let ω₀ : WoRSpace 3 := ⟨![2, 1, 0], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hw_eval (i : Fin 3) : pop.weight i = ![1 / 10, 3 / 10, 3 / 5] i := by
    rw [AuditPopulation.weight_def]; change txWeight ![100, 300, 600] i = _
    fin_cases i <;> simp [txWeight_def, totalMonetaryValue_def, Fin.sum_univ_three] <;> norm_num
  have hf_eval (i : Fin 3) : pop.f i = ![1 / 10, 1 / 2, 4 / 5] i := by fin_cases i <;> rfl
  have hq1_eval (i : Fin 3) : q 1 ω₀ i = ![1 / 10, 3 / 10, 3 / 5] i := by
    have h0 : (Finset.univ : Finset (Fin 3)) \ Finset.univ.image (worSpacePrefix 3 0 ω₀) =
        Finset.univ := by ext x; simp
    change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 0 ω₀)) pop.weight i = _
    rw [h0]; fin_cases i <;> simp [Fin.sum_univ_three, hw_eval] <;> norm_num
  have hq2_eval (i : Fin 3) : q 2 ω₀ i = ![1 / 4, 3 / 4, 0] i := by
    have h1 : (Finset.univ : Finset (Fin 3)) \ Finset.univ.image (worSpacePrefix 3 1 ω₀) =
        {0, 1} := by ext x; fin_cases x <;> simp [worSpacePrefix_def, ω₀]
    change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 1 ω₀)) pop.weight i = _
    rw [h1]; fin_cases i <;> simp [hw_eval] <;> norm_num
  have hq3_eval (i : Fin 3) : q 3 ω₀ i = ![1, 0, 0] i := by
    have h2 : (Finset.univ : Finset (Fin 3)) \ Finset.univ.image (worSpacePrefix 3 2 ω₀) =
        {0} := by ext x; fin_cases x <;> simp [worSpacePrefix_def, ω₀]
    change propMDist (Finset.univ \ Finset.univ.image (worSpacePrefix 3 2 ω₀)) pop.weight i = _
    rw [h2]; fin_cases i <;> simp [hw_eval]
  have hs1 (i : Fin 3) : stepObs pop.weight pop.f (q 1 ω₀) i = ![1 / 10, 1 / 2, 4 / 5] i := by
    fin_cases i <;> simp [stepObs_def, hq1_eval, hw_eval, hf_eval]
  have hs2 (i : Fin 3) : stepObs pop.weight pop.f (q 2 ω₀) i = ![1 / 25, 1 / 5, 0] i := by
    fin_cases i <;> simp [stepObs_def, hq2_eval, hw_eval, hf_eval] <;> norm_num
  have hs3 (i : Fin 3) : stepObs pop.weight pop.f (q 3 ω₀) i = ![1 / 100, 0, 0] i := by
    fin_cases i <;> simp [stepObs_def, hq3_eval, hw_eval, hf_eval]; norm_num
  have hI1 : I 1 ω₀ = 2 := rfl
  have hI2 : I 2 ω₀ = 1 := rfl
  have hI3 : I 3 ω₀ = 0 := rfl
  have hm0_1 : worRemMean pop I 1 ω₀ 0 = 0 := by simp [worRemMean_def]
  have hm0_2 : worRemMean pop I 2 ω₀ 0 = -12 / 25 := by
    have hico : Finset.Ico 1 2 = {1} := by decide
    simp [worRemMean_def, hico, hI1, hw_eval, hf_eval]; norm_num
  have hm0_3 : worRemMean pop I 3 ω₀ 0 = -63 / 100 := by
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    rw [worRemMean_def, hico, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hI1, hI2, hw_eval, hf_eval]; norm_num
  have hμS1 : ∑ i : Fin 3, q 1 ω₀ i * side i = 13 / 20 := by
    simp [Fin.sum_univ_three, hq1_eval, side]; norm_num
  have hμS2 : ∑ i : Fin 3, q 2 ω₀ i * side i = 17 / 40 := by
    simp [Fin.sum_univ_three, hq2_eval, side]; norm_num
  have hμS3 : ∑ i : Fin 3, q 3 ω₀ i * side i = 1 / 5 := by
    simp [Fin.sum_univ_three, hq3_eval, side]
  have hU1 : worControlVariate I q side 1 ω₀ = 3 / 20 := by
    rw [worControlVariate_def, hI1, hμS1]; simp [side]; norm_num
  have hU2 : worControlVariate I q side 2 ω₀ = 3 / 40 := by
    rw [worControlVariate_def, hI2, hμS2]; simp [side]; norm_num
  have hU3 : worControlVariate I q side 3 ω₀ = 0 := by
    rw [worControlVariate_def, hI3, hμS3]; simp [side]
  have hd_half1 : worPayoffDev pop I q (1 / 2) 1 ω₀ = 3 / 10 := by
    rw [worPayoffDev_def, worObs_def, hI1, hs1]; simp [worRemMean_def]; norm_num
  have hd_half2 : worPayoffDev pop I q (1 / 2) 2 ω₀ = 9 / 50 := by
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [worPayoffDev_def, worObs_def, hI2, hs2]
    simp [worRemMean_def, hico, hI1, hw_eval, hf_eval]; norm_num
  have hb1 : beta 1 ω₀ = 0 := worPredictableOptBeta_one _ _ _ _ _ _ _
  have hb2 : beta 2 ω₀ = -1 := by
    have h11 : Finset.Icc 1 1 = {1} := by decide
    rw [show beta 2 ω₀ = worPredictableOptBeta pop I q side (fun _ _ ↦ 1) (1 / 2) 2 ω₀ from rfl,
      worPredictableOptBeta_def, predictableOptBeta_def,
      ite_eq_right_iff.mpr (by decide), unconstrainedOptBeta_def]
    simp only [h11, Finset.sum_singleton, hd_half1, hU1]; norm_num
  have hb3 : beta 3 ω₀ = -1 := by
    have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [show beta 3 ω₀ = worPredictableOptBeta pop I q side (fun _ _ ↦ 1) (1 / 2) 3 ω₀ from rfl,
      worPredictableOptBeta_def, predictableOptBeta_def,
      ite_eq_right_iff.mpr (by decide), unconstrainedOptBeta_def,
      show (3 - 1 : ℕ) = 2 by rfl, h12, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton, hd_half1, hd_half2, hU1, hU2]
    norm_num
  have hb2_ne : beta 2 ω₀ ≠ 0 := by rw [hb2]; norm_num
  refine ⟨ω₀, hb2_ne, fun hmem ↦ ?_⟩
  have hlt := (mem_controlVariateCS_iff.mp hmem).2
  have hcv1 : worCVPayoffDev pop I q side beta 0 1 ω₀ = 4 / 5 := by
    rw [worCVPayoffDev_def, worPayoffDev_def, worObs_def, hI1, hs1, hm0_1, hb1, hU1]; norm_num
  have hcv2 : worCVPayoffDev pop I q side beta 0 2 ω₀ = 121 / 200 := by
    rw [worCVPayoffDev_def, worPayoffDev_def, worObs_def, hI2, hs2, hm0_2, hb2, hU2]; norm_num
  have hcv3 : worCVPayoffDev pop I q side beta 0 3 ω₀ = 16 / 25 := by
    rw [worCVPayoffDev_def, worPayoffDev_def, worObs_def, hI3, hs3, hm0_3, hb3, hU3]; norm_num
  have hlam1 : bet 0 1 ω₀ = 0 := safeCVApproxKellyBet_one _ _ _ _ _ _ _
  have hlam2 : bet 0 2 ω₀ = 100 / 291 := by
    have hico : Finset.Ico 1 2 = {1} := by decide
    have hS2 : (∑ i : Fin 3, |stepObs pop.weight pop.f (q 2 ω₀) i +
        beta 2 ω₀ * (side i - ∑ j : Fin 3, q 2 ω₀ j * side j) - worRemMean pop I 2 ω₀ 0|) =
        291 / 200 := by
      rw [hμS2, hm0_2, hb2, Fin.sum_univ_three]; simp [hs2, side]; norm_num
    rw [show bet 0 2 ω₀ = safeCVApproxKellyBet pop I q side beta 0 2 ω₀ from rfl,
      safeCVApproxKellyBet_def, hS2, approxKellyRatio_def, hico, Finset.sum_singleton,
      Finset.sum_singleton, hcv1]; norm_num
  have hlam3 : bet 0 3 ω₀ = 1 / 2 := by
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    have hS3 : (∑ i : Fin 3, |stepObs pop.weight pop.f (q 3 ω₀) i +
        beta 3 ω₀ * (side i - ∑ j : Fin 3, q 3 ω₀ j * side j) - worRemMean pop I 3 ω₀ 0|) =
        1 := by
      rw [hμS3, hm0_3, hb3, Fin.sum_univ_three]; simp [hs3, side]; norm_num
    rw [show bet 0 3 ω₀ = safeCVApproxKellyBet pop I q side beta 0 3 ω₀ from rfl,
      safeCVApproxKellyBet_def, hS3, approxKellyRatio_def, hico, Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton, hcv1, hcv2]
    norm_num
  have hw : worCVWealth pop I q side beta (bet 0) 0 3 ω₀ =
      (1 + bet 0 1 ω₀ * worCVPayoffDev pop I q side beta 0 1 ω₀) *
        (1 + bet 0 2 ω₀ * worCVPayoffDev pop I q side beta 0 2 ω₀) *
        (1 + bet 0 3 ω₀ * worCVPayoffDev pop I q side beta 0 3 ω₀) := by
    rw [worCVWealth_eq_prod _ _ _ _ _ _ _ le_rfl]
    have h3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [h3, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [worCVPayoffDev_def, worPayoffDev_def]; ring
  rw [hw, hlam1, hlam2, hlam3, hcv1, hcv2, hcv3] at hlt
  norm_num at hlt

end

end Papers.arxiv_2305_06884
