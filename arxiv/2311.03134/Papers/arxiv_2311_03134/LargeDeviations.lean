module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalibor Volny, "Martingale approximation of
   non-stationary stochastic processes", arXiv:2311.03134, https://arxiv.org/abs/2311.03134,
   DOI: https://doi.org/10.1142/S0219493706001694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03134/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_03134.FunctionSpace

import PaperLib.Probability.Martingale.Azuma
import PaperLib.Probability.Martingale.BurkholderDavisGundy
import PaperLib.Probability.Martingale.QueueDrift
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Large Deviation Inequalities via Martingale-Coboundary Approximation

This module formalizes Section 2 (`Applications`, Proposition 4) of Dalibor Volný,
*Martingale approximation of non-stationary stochastic processes* (`arXiv:2311.03134`,
lines 493–524). Given a two-sided filtration `ℱ : MeasureTheory.Filtration ℤ mΩ` on a probability
space `(Ω, mΩ, μ)` and integrable processes `X Y U : ℤ → Ω → ℝ` satisfying the coboundary
decomposition `X i =ᵐ[μ] Y i + U i - U (i + 1)` with `(Y i)` a martingale difference sequence:

1. `proposition_4_i`: when `(Y i)` and `(U i)` are uniformly bounded in `L^p(μ)` for
   `2 ≤ p < ∞`, `μ.real {ω | n * x < |∑_{i=1}^n X i ω|} = O(n^{-p/2})` for every `x > 0`
   (proved via the discrete Burkholder–Davis–Gundy inequality and Markov's inequality).
2. `proposition_4_ii`: when `|Y i| ≤ a` and `|U i| ≤ b` a.s., two-sided Azuma–Hoeffding yields
   `μ.real {ω | x * n < |∑_{i=1}^n X i ω|} ≤ 2 * exp(-n * (x - 2 * b / n)^2 / (2 * a^2))` for
   `x > 2 * b / n`.
3. `proposition_4_iii`: Lesigne–Volný stretched-exponential large deviation bound under uniform
   exponential moments `𝔼[exp(λ |Y i|)] ≤ M₁` and `𝔼[exp(c |U i|)] ≤ M₂`: for every `x > 0` and
   `0 < ε < 1`, eventually `μ.real {ω | x * n < |∑_{i=1}^n X i ω|} ≤
   exp(-(1 / 2) * (1 - ε) * λ^{2/3} * x^{2/3} * n^{1/3})`.

## Main declarations

* `Papers.arxiv_2311_03134.proposition_4_i`
* `Papers.arxiv_2311_03134.proposition_4_ii`
* `Papers.arxiv_2311_03134.proposition_4_iii`

## Source correspondence

* `main.tex`, Section 2 (`2. Applications`, Proposition 4(i)–(iii),
  lines 493–524).

## Formalization Notes

* In `proposition_4_ii`, two-sided Azuma–Hoeffding for the two-sided tail
  `{|∑_{i=1}^n X i| > x * n}` under `|U i| ≤ b` produces a leading factor of `2` and shift
  `x - 2 * b / n` (from `|U 1 - U (n + 1)| ≤ 2 * b`), whereas
  `main.tex` (line 508, `arXiv:2311.03134v1`) omits the factor of
  `2` and writes `x - b / n`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_03134

/-! ### Forward `ℕ`-filtration, partial-sum martingale, and coboundary telescoping -/

section TelescopingAndMartingale

private lemma measureReal_mono_ae' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (hst : s ≤ᵐ[μ] t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae hst)

private lemma integrable_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ j ∈ Finset.range n, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ j ∈ Finset.range n, Integrable (f j) μ := fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    simp only [Finset.sum_range_succ]
    exact (ih h1).add (hf n (Finset.self_mem_range_succ n))

private lemma integral_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ j ∈ Finset.range n, Integrable (f j) μ) :
    ∫ ω, (∑ j ∈ Finset.range n, f j ω) ∂μ = ∑ j ∈ Finset.range n, ∫ ω, f j ω ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ j ∈ Finset.range n, Integrable (f j) μ := fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range n h1) (hf n (Finset.self_mem_range_succ n)), ih h1]

private lemma memLp_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℝ≥0∞} {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ j ∈ Finset.range n, MemLp (f j) p μ) :
    MemLp (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) p μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ j ∈ Finset.range n, MemLp (f j) p μ := fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    simp only [Finset.sum_range_succ]
    exact (ih h1).add (hf n (Finset.self_mem_range_succ n))

private def natFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasureTheory.Filtration ℤ mΩ) : MeasureTheory.Filtration ℕ mΩ where
  seq k := ℱ (k : ℤ)
  mono' _ _ hij := ℱ.mono (Int.ofNat_le.mpr hij)
  le' k := ℱ.le (k : ℤ)

private def partialSumProcess {Ω : Type*} (Y : ℤ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, Y ((j : ℤ) + 1) ω

private lemma partialSumProcess_zero {Ω : Type*} (Y : ℤ → Ω → ℝ) (ω : Ω) :
    partialSumProcess Y 0 ω = 0 := by
  simp [partialSumProcess]

private lemma partialSumProcess_succ {Ω : Type*} (Y : ℤ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSumProcess Y (k + 1) ω = partialSumProcess Y k ω + Y ((k : ℤ) + 1) ω := by
  simp [partialSumProcess, Finset.sum_range_succ]

private lemma partialSumProcess_sub_prev {Ω : Type*} (Y : ℤ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSumProcess Y (k + 1) ω - partialSumProcess Y k ω = Y ((k : ℤ) + 1) ω := by
  rw [partialSumProcess_succ, add_sub_cancel_left]

private lemma quadraticVariation_partialSumProcess {Ω : Type*} (Y : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    MeasureTheory.quadraticVariation (partialSumProcess Y) n ω =
      ∑ k ∈ Finset.range n, Y ((k : ℤ) + 1) ω ^ 2 := by
  rw [MeasureTheory.quadraticVariation_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialSumProcess_sub_prev, Real.norm_eq_abs, sq_abs]

private lemma martingale_partialSumProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : MeasureTheory.Filtration ℤ mΩ}
    {Y : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y) :
    Martingale (partialSumProcess Y) (natFiltration ℱ) μ := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro k
    have hfn : partialSumProcess Y k = ∑ j ∈ Finset.range k, Y ((j : ℤ) + 1) := by
      ext ω; simp [partialSumProcess]
    rw [hfn]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact (hY.1 ((j : ℤ) + 1)).mono (ℱ.mono (by omega))
  · exact fun k ↦ integrable_sum_range k fun j _ ↦ hY.2.1 ((j : ℤ) + 1)
  · intro k
    have hdiff : partialSumProcess Y (k + 1) - partialSumProcess Y k = Y ((k : ℤ) + 1) := by
      ext ω; exact partialSumProcess_sub_prev Y k ω
    rw [hdiff]
    simpa [natFiltration] using hY.2.2 ((k : ℤ) + 1)

private lemma sum_Icc_eq_sum_range (f : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n : ℤ), f i = ∑ j ∈ Finset.range n, f ((j : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]; omega
    have hnotmem : ((n : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_range_succ, ih, add_comm]

private lemma sum_range_coboundary (Y U : ℤ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (Y ((j : ℤ) + 1) + U ((j : ℤ) + 1) - U (((j : ℤ) + 1) + 1)) =
      (∑ j ∈ Finset.range n, Y ((j : ℤ) + 1)) + U 1 - U ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_Icc_X_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y U : ℤ → Ω → ℝ} (hX_eq : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1)) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω =
      partialSumProcess Y n ω + U 1 ω - U ((n : ℤ) + 1) ω := by
  have hae : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range n,
      X ((j : ℤ) + 1) ω = Y ((j : ℤ) + 1) ω + U ((j : ℤ) + 1) ω - U (((j : ℤ) + 1) + 1) ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hX_eq ((j : ℤ) + 1)
  filter_upwards [hae] with ω hω
  rw [sum_Icc_eq_sum_range (fun i ↦ X i ω) n, Finset.sum_congr rfl hω,
    sum_range_coboundary (fun i ↦ Y i ω) (fun i ↦ U i ω) n, partialSumProcess]

end TelescopingAndMartingale

/-! ### Part (i): $O(n^{-p/2})$ large deviation bound in $L^p$ ($2 \le p < \infty$) -/

section LpLargeDeviations

private lemma memLp_abs_rpow_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {p M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M)
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hle : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M) :
    Integrable (fun ω ↦ |f ω| ^ p) μ ∧ ∫ ω, |f ω| ^ p ∂μ ≤ M ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hint : Integrable (fun ω ↦ |f ω| ^ p) μ := by
    simpa only [Real.norm_eq_abs, hp_toReal] using hf.integrable_norm_rpow'
  refine ⟨hint, ?_⟩
  have hlint_eq : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [hp_toReal] at heLp
  rw [heLp] at hle
  have hrpow := ENNReal.rpow_le_rpow hle hp_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    hlint_eq, ENNReal.ofReal_rpow_of_nonneg hM hp_pos.le] at hrpow
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM p)).mp hrpow

private lemma integral_quadraticVariation_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℤ → Ω → ℝ} {p M₁ : ℝ}
    (hp : 2 ≤ p) (hM₁ : 0 ≤ M₁)
    (hYp : ∀ i : ℤ, 1 ≤ i →
      MemLp (Y i) (ENNReal.ofReal p) μ ∧ eLpNorm (Y i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M₁)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ MeasureTheory.quadraticVariation (partialSumProcess Y) n ω ^ (p / 2)) μ ∧
      ∫ ω, MeasureTheory.quadraticVariation (partialSumProcess Y) n ω ^ (p / 2) ∂μ ≤
        (n : ℝ) ^ (p / 2) * M₁ ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j ∈ Finset.range n,
      Integrable (fun ω ↦ |Y ((j : ℤ) + 1) ω| ^ p) μ ∧
        ∫ ω, |Y ((j : ℤ) + 1) ω| ^ p ∂μ ≤ M₁ ^ p := fun j _ ↦
    memLp_abs_rpow_bounds hp hM₁ (hYp ((j : ℤ) + 1) (by omega)).1
      (hYp ((j : ℤ) + 1) (by omega)).2
  have hpt : ∀ ω, MeasureTheory.quadraticVariation (partialSumProcess Y) n ω ^ (p / 2) ≤
      (n : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range n, |Y ((j : ℤ) + 1) ω| ^ p := by
    intro ω
    rw [quadraticVariation_partialSumProcess]
    have hsum := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.range n)
      (f := fun j ↦ Y ((j : ℤ) + 1) ω ^ 2) (by linarith : 1 ≤ p / 2)
    simp only [Finset.card_range, abs_sq] at hsum
    refine hsum.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sq_abs, ← Real.rpow_natCast |Y ((j : ℤ) + 1) ω| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have hmaj_int : Integrable
      (fun ω ↦ (n : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range n, |Y ((j : ℤ) + 1) ω| ^ p) μ :=
    (integrable_sum_range n fun j hj ↦ (hterm j hj).1).const_mul _
  have hqv_meas : AEStronglyMeasurable
      (fun ω ↦ MeasureTheory.quadraticVariation (partialSumProcess Y) n ω ^ (p / 2)) μ := by
    have hqv_eq : (fun ω ↦ MeasureTheory.quadraticVariation (partialSumProcess Y) n ω) =
        ∑ j ∈ Finset.range n, fun ω ↦ Y ((j : ℤ) + 1) ω ^ 2 := by
      ext ω; simp [quadraticVariation_partialSumProcess]
    have hsm : AEStronglyMeasurable
        (fun ω ↦ MeasureTheory.quadraticVariation (partialSumProcess Y) n ω) μ := by
      rw [hqv_eq]
      exact Finset.aestronglyMeasurable_sum _ fun j _ ↦
        ((hYp ((j : ℤ) + 1) (by omega)).1.aestronglyMeasurable).pow 2
    exact hsm.aemeasurable.pow_const (p / 2) |>.aestronglyMeasurable
  have hqv_int : Integrable
      (fun ω ↦ MeasureTheory.quadraticVariation (partialSumProcess Y) n ω ^ (p / 2)) μ := by
    refine hmaj_int.mono' hqv_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (MeasureTheory.quadraticVariation_nonneg _ n ω) _)]
    exact hpt ω
  refine ⟨hqv_int, (integral_mono hqv_int hmaj_int hpt).trans ?_⟩
  rw [integral_const_mul, integral_sum_range n fun j hj ↦ (hterm j hj).1]
  have hsum_le : ∑ j ∈ Finset.range n, ∫ ω, |Y ((j : ℤ) + 1) ω| ^ p ∂μ ≤ (n : ℝ) * M₁ ^ p :=
    (Finset.sum_le_sum fun j hj ↦ (hterm j hj).2).trans (by simp)
  refine (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add_one hn_pos.ne', sub_add_cancel]

private lemma markov_abs_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hint : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    μ.real {ω | t ≤ |f ω|} ≤ (∫ ω, |f ω| ^ p ∂μ) / t ^ p := by
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hsub : {ω | t ≤ |f ω|} ⊆ {ω | t ^ p ≤ |f ω| ^ p} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; exact Real.rpow_le_rpow ht.le hω hp.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p) hint (t ^ p)
  rw [le_div_iff₀' htp_pos]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) htp_pos.le).trans hmarkov

/-- **Proposition 4(i)** (`arXiv:2311.03134`, Section 2, line 500): if `X_i = Y_i + U_i - U_{i+1}`
where `(Y_i)` is a martingale difference sequence and `(Y_i)`, `(U_i)` are uniformly bounded in
`L^p(μ)` for `2 ≤ p < ∞`, then for every `x > 0`, `μ.real {|∑_{i=1}^n X_i| > n x} = O(n^{-p/2})`. -/
theorem proposition_4_i {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : MeasureTheory.Filtration ℤ mΩ}
    {X Y U : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y)
    (hX_eq : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    {p M₁ M₂ x : ℝ} (hp : 2 ≤ p) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hYp : ∀ i : ℤ, 1 ≤ i →
      MemLp (Y i) (ENNReal.ofReal p) μ ∧ eLpNorm (Y i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M₁)
    (hUp : ∀ i : ℤ, 1 ≤ i →
      MemLp (U i) (ENNReal.ofReal p) μ ∧ eLpNorm (U i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M₂)
    (hx : 0 < x) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | (n : ℝ) * x < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|} ≤ C * (n : ℝ) ^ (-p / 2) := by
  have hp_pos : 0 < p := by linarith
  have hbdg_pos : 0 < MeasureTheory.discreteBdgConst p := MeasureTheory.discreteBdgConst_pos p
  have hM := martingale_partialSumProcess hY
  have hM0 : partialSumProcess Y 0 =ᵐ[μ] 0 := .of_forall (partialSumProcess_zero Y)
  refine ⟨MeasureTheory.discreteBdgConst p * M₁ ^ p / (x / 2) ^ p +
    2 * (M₂ ^ p / (x / 4) ^ p) + 1, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  obtain ⟨hqv_int, hqv_le⟩ := integral_quadraticVariation_rpow_le hp hM₁ hYp hn
  have hbdg := hM.integral_abs_rpow_le_quadraticVariation hM0 (by linarith : 1 ≤ p) n hqv_int
  have hMn_int : Integrable (fun ω ↦ |partialSumProcess Y n ω| ^ p) μ := by
    have hmem : MemLp (partialSumProcess Y n) (ENNReal.ofReal p) μ :=
      memLp_sum_range n fun j _ ↦ (hYp ((j : ℤ) + 1) (by omega)).1
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hmem.integrable_norm_rpow'
  have hMn_mom : ∫ ω, |partialSumProcess Y n ω| ^ p ∂μ ≤
      MeasureTheory.discreteBdgConst p * M₁ ^ p * (n : ℝ) ^ (p / 2) :=
    hbdg.trans ((mul_le_mul_of_nonneg_left hqv_le hbdg_pos.le).trans_eq (by ring))
  obtain ⟨hU1_int, hU1_mom⟩ :=
    memLp_abs_rpow_bounds hp hM₂ (hUp 1 le_rfl).1 (hUp 1 le_rfl).2
  obtain ⟨hUn_int, hUn_mom⟩ :=
    memLp_abs_rpow_bounds hp hM₂ (hUp ((n : ℤ) + 1) (by omega)).1 (hUp ((n : ℤ) + 1) (by omega)).2
  set t : ℝ := (n : ℝ) * x / 2
  have hae_sub : {ω | (n : ℝ) * x < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|} ≤ᵐ[μ]
      ({ω | t ≤ |partialSumProcess Y n ω|} ∪
        ({ω | t / 2 ≤ |U 1 ω|} ∪ {ω | t / 2 ≤ |U ((n : ℤ) + 1) ω|})) := by
    filter_upwards [sum_Icc_X_ae_eq hX_eq n] with ω hω hlt
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hlt ⊢
    rw [hω] at hlt
    have htri : |partialSumProcess Y n ω + U 1 ω - U ((n : ℤ) + 1) ω| ≤
        |partialSumProcess Y n ω| + |U 1 ω| + |U ((n : ℤ) + 1) ω| := by
      calc |partialSumProcess Y n ω + U 1 ω - U ((n : ℤ) + 1) ω|
        _ ≤ |partialSumProcess Y n ω + U 1 ω| + |U ((n : ℤ) + 1) ω| := abs_sub _ _
        _ ≤ |partialSumProcess Y n ω| + |U 1 ω| + |U ((n : ℤ) + 1) ω| := by
            gcongr; exact abs_add_le _ _
    by_contra! hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have hsum : t + t / 2 + t / 2 = (n : ℝ) * x := by dsimp only [t]; ring
    linarith
  have hunion : μ.real {ω | (n : ℝ) * x < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|} ≤
      μ.real {ω | t ≤ |partialSumProcess Y n ω|} +
        μ.real {ω | t / 2 ≤ |U 1 ω|} + μ.real {ω | t / 2 ≤ |U ((n : ℤ) + 1) ω|} := by
    calc μ.real {ω | (n : ℝ) * x < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|}
      _ ≤ μ.real ({ω | t ≤ |partialSumProcess Y n ω|} ∪
            ({ω | t / 2 ≤ |U 1 ω|} ∪ {ω | t / 2 ≤ |U ((n : ℤ) + 1) ω|})) :=
          measureReal_mono_ae' hae_sub
      _ ≤ μ.real {ω | t ≤ |partialSumProcess Y n ω|} +
            μ.real ({ω | t / 2 ≤ |U 1 ω|} ∪ {ω | t / 2 ≤ |U ((n : ℤ) + 1) ω|}) :=
          measureReal_union_le _ _
      _ ≤ μ.real {ω | t ≤ |partialSumProcess Y n ω|} +
            (μ.real {ω | t / 2 ≤ |U 1 ω|} + μ.real {ω | t / 2 ≤ |U ((n : ℤ) + 1) ω|}) := by
          gcongr; exact measureReal_union_le _ _
      _ = _ := by ring
  have h1_bound : μ.real {ω | t ≤ |partialSumProcess Y n ω|} ≤
      (MeasureTheory.discreteBdgConst p * M₁ ^ p / (x / 2) ^ p) * (n : ℝ) ^ (-p / 2) := by
    refine (markov_abs_rpow_le hp_pos (by positivity : 0 < t) hMn_int).trans ?_
    have htp : t ^ p = (x / 2) ^ p * (n : ℝ) ^ p := by
      rw [show t = (x / 2) * (n : ℝ) by dsimp only [t]; ring,
        Real.mul_rpow (by positivity) hn_pos.le]
    rw [htp, div_mul_eq_div_div]
    refine (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hMn_mom (Real.rpow_nonneg (by positivity) p))
      (Real.rpow_nonneg hn_pos.le p)).trans_eq ?_
    rw [mul_div_right_comm, mul_div_assoc, ← Real.rpow_sub hn_pos]
    congr 2; ring
  have hU_tail_bound : ∀ {W : Ω → ℝ}, Integrable (fun ω ↦ |W ω| ^ p) μ →
      ∫ ω, |W ω| ^ p ∂μ ≤ M₂ ^ p →
      μ.real {ω | t / 2 ≤ |W ω|} ≤ (M₂ ^ p / (x / 4) ^ p) * (n : ℝ) ^ (-p / 2) := by
    intro W hW_int hW_mom
    refine (markov_abs_rpow_le hp_pos (by positivity : 0 < t / 2) hW_int).trans ?_
    have htp : (t / 2) ^ p = (x / 4) ^ p * (n : ℝ) ^ p := by
      rw [show t / 2 = (x / 4) * (n : ℝ) by dsimp only [t]; ring,
        Real.mul_rpow (by positivity) hn_pos.le]
    rw [htp, div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hW_mom (Real.rpow_nonneg (by positivity) p))
      (Real.rpow_nonneg hn_pos.le _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
        (by positivity))
  have h2_bound := hU_tail_bound hU1_int hU1_mom
  have h3_bound := hU_tail_bound hUn_int hUn_mom
  have hnonneg : 0 ≤ (n : ℝ) ^ (-p / 2) := Real.rpow_nonneg hn_pos.le _
  linarith

end LpLargeDeviations

/-! ### Part (ii): Azuma–Hoeffding exponential tail bound for uniformly bounded increments -/

section BoundedAzuma

/-- **Proposition 4(ii)** (`arXiv:2311.03134`, Section 2, line 505): two-sided Azuma–Hoeffding
exponential tail bound when `|Y_i| ≤ a` and `|U_i| ≤ b` a.s. for all `i ≥ 1`. -/
theorem proposition_4_ii {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : MeasureTheory.Filtration ℤ mΩ}
    {X Y U : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y)
    (hX_eq : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hYa : ∀ i : ℤ, 1 ≤ i → ∀ᵐ ω ∂μ, |Y i ω| ≤ a)
    (hUb : ∀ i : ℤ, 1 ≤ i → ∀ᵐ ω ∂μ, |U i ω| ≤ b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 2 * b / (n : ℝ) < x) :
    μ.real {ω | x * (n : ℝ) < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|} ≤
      2 * Real.exp (-(n : ℝ) * (x - 2 * b / (n : ℝ)) ^ 2 / (2 * a ^ 2)) := by
  have _ := hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM := martingale_partialSumProcess hY
  set ε : ℝ := (x - 2 * b / (n : ℝ)) * (n : ℝ)
  have hε : 0 ≤ ε := mul_nonneg (sub_nonneg.mpr hx.le) hn_pos.le
  have hae_sub : {ω | x * (n : ℝ) < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|} ≤ᵐ[μ]
      ({ω | partialSumProcess Y n ω - partialSumProcess Y 0 ω ≤ -ε} ∪
        {ω | ε ≤ partialSumProcess Y n ω - partialSumProcess Y 0 ω}) := by
    filter_upwards [sum_Icc_X_ae_eq hX_eq n, hUb 1 le_rfl, hUb ((n : ℤ) + 1) (by omega)] with
      ω hω hU1 hUn hlt
    simp only [Set.mem_ofPred_eq, Set.mem_union, partialSumProcess_zero, sub_zero] at hlt ⊢
    rw [hω] at hlt
    have htri : |partialSumProcess Y n ω + U 1 ω - U ((n : ℤ) + 1) ω| ≤
        |partialSumProcess Y n ω| + 2 * b := by
      calc |partialSumProcess Y n ω + U 1 ω - U ((n : ℤ) + 1) ω|
        _ ≤ |partialSumProcess Y n ω + U 1 ω| + |U ((n : ℤ) + 1) ω| := abs_sub _ _
        _ ≤ |partialSumProcess Y n ω| + |U 1 ω| + |U ((n : ℤ) + 1) ω| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |partialSumProcess Y n ω| + 2 * b := by linarith
    have hε_eq : ε = x * (n : ℝ) - 2 * b := by
      dsimp only [ε]; rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    have habs_ge : ε ≤ |partialSumProcess Y n ω| := by linarith
    rcases le_total 0 (partialSumProcess Y n ω) with hnonneg | hneg
    · right; rwa [abs_of_nonneg hnonneg] at habs_ge
    · left; rw [abs_of_nonpos hneg] at habs_ge; linarith
  have hinc : ∀ k < n, ∀ᵐ ω ∂μ, |partialSumProcess Y (k + 1) ω - partialSumProcess Y k ω| ≤ a := by
    intro k _
    filter_upwards [hYa ((k : ℤ) + 1) (by omega)] with ω hω
    rwa [partialSumProcess_sub_prev]
  have hlow := hM.submartingale.measureReal_sub_le_neg_le_exp_const ha.le n hinc hε
  have hhigh := hM.supermartingale.measureReal_sub_ge_le_exp_const ha.le n hinc hε
  have hexp_eq : -ε ^ 2 / (2 * (n : ℝ) * a ^ 2) =
      -(n : ℝ) * (x - 2 * b / (n : ℝ)) ^ 2 / (2 * a ^ 2) := by
    dsimp only [ε]
    calc -((x - 2 * b / (n : ℝ)) * (n : ℝ)) ^ 2 / (2 * (n : ℝ) * a ^ 2)
      _ = (-(n : ℝ) * (x - 2 * b / (n : ℝ)) ^ 2 * (n : ℝ)) / (2 * a ^ 2 * (n : ℝ)) := by ring
      _ = -(n : ℝ) * (x - 2 * b / (n : ℝ)) ^ 2 / (2 * a ^ 2) :=
          mul_div_mul_right _ _ hn_pos.ne'
  calc μ.real {ω | x * (n : ℝ) < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|}
    _ ≤ μ.real ({ω | partialSumProcess Y n ω - partialSumProcess Y 0 ω ≤ -ε} ∪
          {ω | ε ≤ partialSumProcess Y n ω - partialSumProcess Y 0 ω}) :=
        measureReal_mono_ae' hae_sub
    _ ≤ μ.real {ω | partialSumProcess Y n ω - partialSumProcess Y 0 ω ≤ -ε} +
          μ.real {ω | ε ≤ partialSumProcess Y n ω - partialSumProcess Y 0 ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (n : ℝ) * a ^ 2)) +
          Real.exp (-ε ^ 2 / (2 * (n : ℝ) * a ^ 2)) := add_le_add hlow hhigh
    _ = 2 * Real.exp (-(n : ℝ) * (x - 2 * b / (n : ℝ)) ^ 2 / (2 * a ^ 2)) := by
        rw [hexp_eq, ← two_mul]

end BoundedAzuma

/-! ### Part (iii): Lesigne–Volný stretched-exponential bound -/

section StretchedExponential

private lemma exp_rpow_param_identities {lam x r : ℝ} (hlam : 0 < lam) (hx : 0 < x) (hr : 0 < r) :
    let A := lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)
    let K := (1 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)
    let θ := lam ^ ((2 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3) * r ^ (-(2 : ℝ) / 3)
    lam * K = (1 / 2 : ℝ) * A * r ^ ((1 : ℝ) / 3) ∧
      θ * (r * x) = A * r ^ ((1 : ℝ) / 3) ∧
      2 * r * θ ^ 2 * K ^ 2 = (1 / 2 : ℝ) * A * r ^ ((1 : ℝ) / 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h1 : lam * lam ^ (-(1 : ℝ) / 3) = lam ^ ((2 : ℝ) / 3) := by
      rw [show (2 : ℝ) / 3 = 1 + -(1 : ℝ) / 3 by norm_num, Real.rpow_add hlam, Real.rpow_one]
    calc lam * ((1 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3))
      _ = (1 / 2 : ℝ) * (lam * lam ^ (-(1 : ℝ) / 3)) * x ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := by
          ring
      _ = (1 / 2 : ℝ) * (lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) := by
          rw [h1]; ring
  · have hx1 : x ^ (-(1 : ℝ) / 3) * x = x ^ ((2 : ℝ) / 3) := by
      rw [show (2 : ℝ) / 3 = -(1 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]
    have hr1 : r ^ (-(2 : ℝ) / 3) * r = r ^ ((1 : ℝ) / 3) := by
      rw [show (1 : ℝ) / 3 = -(2 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hr, Real.rpow_one]
    calc lam ^ ((2 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3) * r ^ (-(2 : ℝ) / 3) * (r * x)
      _ = lam ^ ((2 : ℝ) / 3) * (x ^ (-(1 : ℝ) / 3) * x) * (r ^ (-(2 : ℝ) / 3) * r) := by ring
      _ = lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := by rw [hx1, hr1]
  · have hlam2 : (lam ^ ((2 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3)) ^ 2 = lam ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hlam, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le]; congr 1; norm_num
    have hx2 : (x ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hx, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]; congr 1; norm_num
    have hr2 : r * (r ^ (-(2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)) ^ 2 = r ^ ((1 : ℝ) / 3) := by
      have hbase : r ^ (-(2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) = r ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_add hr]; congr 1; norm_num
      rw [hbase, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le,
        show (1 : ℝ) / 3 = 1 + -(1 : ℝ) / 3 * (2 : ℕ) by norm_num,
        Real.rpow_add hr, Real.rpow_one]
    calc 2 * r * (lam ^ ((2 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3) * r ^ (-(2 : ℝ) / 3)) ^ 2 *
          ((1 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)) ^ 2
      _ = (1 / 2 : ℝ) * (lam ^ ((2 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3)) ^ 2 *
            (x ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) ^ 2 *
            (r * (r ^ (-(2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)) ^ 2) := by ring
      _ = (1 / 2 : ℝ) * (lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) := by
          rw [hlam2, hx2, hr2]; ring

private noncomputable def truncDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (μ : Measure Ω) (Y : ℤ → Ω → ℝ) (K : ℝ)
    (j : ℤ) : Ω → ℝ :=
  let Yt := {ω | |Y j ω| ≤ K}.indicator (Y j)
  Yt - μ[Yt | ℱ (j - 1)]

private noncomputable def truncRem {Ω : Type*} (Y : ℤ → Ω → ℝ) (K : ℝ) (j : ℤ) : Ω → ℝ :=
  {ω | |Y j ω| ≤ K}ᶜ.indicator (Y j)

private lemma truncDiff_properties {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : MeasureTheory.Filtration ℤ mΩ}
    {Y : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y) {K : ℝ} (hK : 0 < K) (j : ℤ) :
    StronglyMeasurable[ℱ j] (truncDiff ℱ μ Y K j) ∧
      (∀ᵐ ω ∂μ, |truncDiff ℱ μ Y K j ω| ≤ 2 * K) ∧
      μ[truncDiff ℱ μ Y K j | ℱ (j - 1)] =ᵐ[μ] 0 ∧
      Y j =ᵐ[μ] truncDiff ℱ μ Y K j + truncRem Y K j - μ[truncRem Y K j | ℱ (j - 1)] := by
  let S : Set Ω := {ω | |Y j ω| ≤ K}
  let Yt : Ω → ℝ := S.indicator (Y j)
  let R : Ω → ℝ := Sᶜ.indicator (Y j)
  have hS_meas : MeasurableSet[ℱ j] S := ((hY.1 j).norm.measurable) measurableSet_Iic
  have hYt_meas : StronglyMeasurable[ℱ j] Yt := (hY.1 j).indicator hS_meas
  have hYt_int : Integrable Yt μ := (hY.2.1 j).indicator (ℱ.le j S hS_meas)
  have hR_int : Integrable R μ := (hY.2.1 j).indicator (ℱ.le j Sᶜ hS_meas.compl)
  have hYt_bdd : ∀ ω, |Yt ω| ≤ K := fun ω ↦ by
    by_cases hω : ω ∈ S
    · dsimp only [Yt]; rw [Set.indicator_of_mem hω]; exact hω
    · dsimp only [Yt]; rw [Set.indicator_of_notMem hω, abs_zero]; exact hK.le
  have hcond_bdd : ∀ᵐ ω ∂μ, |μ[Yt | ℱ (j - 1)] ω| ≤ K :=
    MeasureTheory.ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall hYt_bdd)
  refine ⟨hYt_meas.sub (stronglyMeasurable_condExp.mono (ℱ.mono (by omega))), ?_, ?_, ?_⟩
  · filter_upwards [hcond_bdd] with ω hω
    change |Yt ω - μ[Yt | ℱ (j - 1)] ω| ≤ 2 * K
    linarith [abs_sub (Yt ω) (μ[Yt | ℱ (j - 1)] ω), hYt_bdd ω]
  · change μ[Yt - μ[Yt | ℱ (j - 1)] | ℱ (j - 1)] =ᵐ[μ] 0
    have hce_int : Integrable (μ[Yt | ℱ (j - 1)] : Ω → ℝ) μ := integrable_condExp
    filter_upwards [condExp_sub hYt_int hce_int (ℱ (j - 1)),
      condExp_condExp_of_le (f := Yt) (le_refl (ℱ (j - 1))) (ℱ.le (j - 1))] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, sub_self]
  · have hsum : Yt + R = Y j := Set.indicator_self_add_compl S (Y j)
    filter_upwards [condExp_add hYt_int hR_int (ℱ (j - 1)), hY.2.2 j] with ω hadd hzero
    have hsum_ω : Yt ω + R ω = Y j ω := congrFun hsum ω
    change Y j ω = Yt ω - μ[Yt | ℱ (j - 1)] ω + R ω - μ[R | ℱ (j - 1)] ω
    simp only [Pi.add_apply, Pi.zero_apply] at hadd hzero
    rw [hsum] at hadd
    linarith

private lemma abs_truncRem_le_exp {y K lam α : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α < 1) :
    |({z : ℝ | |z| ≤ K}ᶜ.indicator id y : ℝ)| ≤
      (1 / (α * lam)) * Real.exp (-(1 - α) * lam * K) * Real.exp (lam * |y|) := by
  by_cases hy : |y| ≤ K
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hy, not_true_eq_false, not_false_eq_true,
      Set.indicator_of_notMem, abs_zero]
    positivity
  · push Not at hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le.mpr hy, not_false_eq_true,
      Set.indicator_of_mem, id_eq]
    have hαlam : 0 < α * lam := mul_pos hα0 hlam
    have hlin : α * lam * |y| ≤ Real.exp (α * lam * |y|) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hexp1 : Real.exp ((1 - α) * lam * K) ≤ Real.exp ((1 - α) * lam * |y|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.le (mul_nonneg (by linarith) hlam.le))
    have hprod : α * lam * |y| * Real.exp ((1 - α) * lam * K) ≤ Real.exp (lam * |y|) := by
      calc α * lam * |y| * Real.exp ((1 - α) * lam * K)
        _ ≤ Real.exp (α * lam * |y|) * Real.exp ((1 - α) * lam * |y|) :=
            mul_le_mul hlin hexp1 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (lam * |y|) := by rw [← Real.exp_add]; congr 1; ring
    rw [show -(1 - α) * lam * K = -((1 - α) * lam * K) by ring, Real.exp_neg,
      mul_right_comm, le_mul_inv_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀' hαlam]
    linarith

private lemma measureReal_sum_truncDiff_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : MeasureTheory.Filtration ℤ mΩ}
    {Y : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y)
    {K θ thresh : ℝ} (hK : 0 < K) (hθ : 0 < θ) (n : ℕ) :
    μ.real {ω | thresh ≤ |∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω|} ≤
      2 * Real.exp (2 * (n : ℝ) * θ ^ 2 * K ^ 2 - θ * thresh) := by
  have hone_side : ∀ s : ℝ, |s| = 1 →
      μ.real {ω | thresh ≤ ∑ k ∈ Finset.range n, s * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω} ≤
        Real.exp (2 * (n : ℝ) * θ ^ 2 * K ^ 2 - θ * thresh) := by
    intro s hs
    let D : ℕ → Ω → ℝ := fun k ω ↦ s * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω
    have hD_meas : ∀ k ∈ Finset.Ico 0 (0 + n),
        StronglyMeasurable[(natFiltration ℱ) (k + 1)] (D k) := fun k _ ↦
      (truncDiff_properties hY hK ((k : ℤ) + 1)).1.const_mul s
    have hD_bdd : ∀ k ∈ Finset.Ico 0 (0 + n), ∀ᵐ ω ∂μ, |D k ω| ≤ 2 * K := fun k _ ↦ by
      filter_upwards [(truncDiff_properties hY hK ((k : ℤ) + 1)).2.1] with ω hω
      dsimp only [D]; rw [abs_mul, hs, one_mul]; exact hω
    have hD_mart : ∀ k ∈ Finset.Ico 0 (0 + n), μ[D k | (natFiltration ℱ) k] =ᵐ[μ] 0 := by
      intro k _
      have hfn : D k = s • truncDiff ℱ μ Y K ((k : ℤ) + 1) := by ext ω; simp [D, smul_eq_mul]
      have hfil : (natFiltration ℱ) k = ℱ (((k : ℤ) + 1) - 1) := by
        dsimp only [natFiltration]; congr 1; omega
      rw [hfn, hfil]
      filter_upwards [condExp_smul s (truncDiff ℱ μ Y K ((k : ℤ) + 1)) (ℱ (((k : ℤ) + 1) - 1)),
        (truncDiff_properties hY hK ((k : ℤ) + 1)).2.2.1] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    have hce := ProbabilityTheory.condExp_exp_mul_sum_Ico_le_of_martingale_diff
      (P := μ) (ℱ := natFiltration ℱ) (D := D) (c := fun _ ↦ 2 * K) θ 0 n
      (fun _ _ ↦ by positivity) hD_meas hD_bdd hD_mart
    simp only [zero_add, Nat.Ico_zero_eq_range] at hce
    have hint_exp : ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range n, D k ω) ∂μ ≤
        Real.exp (2 * (n : ℝ) * θ ^ 2 * K ^ 2) := by
      have hmono := integral_mono_ae integrable_condExp (integrable_const _) hce
      rw [integral_condExp ((natFiltration ℱ).le 0), integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
      refine hmono.trans_eq ?_
      congr 1; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hint_f : Integrable (fun ω ↦ Real.exp (θ * ∑ k ∈ Finset.range n, D k ω)) μ := by
      have hmeas : AEStronglyMeasurable
          (fun ω ↦ Real.exp (θ * ∑ k ∈ Finset.range n, D k ω)) μ := by
        have hsum_sm : StronglyMeasurable[(natFiltration ℱ) n]
            (fun ω ↦ ∑ k ∈ Finset.range n, D k ω) := by
          have hfn : (fun ω ↦ ∑ k ∈ Finset.range n, D k ω) = ∑ k ∈ Finset.range n, D k := by
            ext ω; simp
          rw [hfn]
          refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          exact (hD_meas k (by simp [hk])).mono
            ((natFiltration ℱ).mono (Nat.succ_le_of_lt hk))
        exact (Real.continuous_exp.comp_stronglyMeasurable (hsum_sm.const_mul θ)).mono
          ((natFiltration ℱ).le n) |>.aestronglyMeasurable
      have hae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range n, |D k ω| ≤ 2 * K :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hD_bdd k (by simpa using hk)
      refine Integrable.of_bound hmeas (Real.exp (θ * ((n : ℝ) * (2 * K)))) ?_
      filter_upwards [hae] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ hθ.le
      exact (Finset.sum_le_sum fun k _ ↦ le_abs_self _).trans
        ((Finset.sum_le_sum hω).trans (by simp))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint_f (Real.exp (θ * thresh))
    have hsub : {ω | thresh ≤ ∑ k ∈ Finset.range n, D k ω} ⊆
        {ω | Real.exp (θ * thresh) ≤ Real.exp (θ * ∑ k ∈ Finset.range n, D k ω)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ.le)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hint_exp)
  have hsub_union :
      {ω | thresh ≤ |∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω|} ⊆
      {ω | thresh ≤ ∑ k ∈ Finset.range n, (1 : ℝ) * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω} ∪
        {ω | thresh ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at hω ⊢
    rcases le_total 0 (∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω) with hnn | hneg
    · left; rwa [abs_of_nonneg hnn] at hω
    · right; rwa [abs_of_nonpos hneg] at hω
  calc μ.real {ω | thresh ≤ |∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω|}
    _ ≤ μ.real ({ω | thresh ≤ ∑ k ∈ Finset.range n, (1 : ℝ) * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω} ∪
          {ω | thresh ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω}) :=
        measureReal_mono hsub_union
    _ ≤ μ.real {ω | thresh ≤ ∑ k ∈ Finset.range n, (1 : ℝ) * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω} +
          μ.real {ω | thresh ≤
            ∑ k ∈ Finset.range n, (-1 : ℝ) * truncDiff ℱ μ Y K ((k : ℤ) + 1) ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (2 * (n : ℝ) * θ ^ 2 * K ^ 2 - θ * thresh) +
          Real.exp (2 * (n : ℝ) * θ ^ 2 * K ^ 2 - θ * thresh) :=
        add_le_add (hone_side 1 (by norm_num)) (hone_side (-1) (by norm_num))
    _ = 2 * Real.exp (2 * (n : ℝ) * θ ^ 2 * K ^ 2 - θ * thresh) := (two_mul _).symm

private lemma eventually_stretched_exp_tail_bounds {lam c M₁ M₂ x eps : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hx : 0 < x) (heps0 : 0 < eps) (heps1 : eps < 1) :
    let A := lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)
    let δ := eps / 4
    let α := eps / 2
    ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      2 * Real.exp (-(eps / 4) * A * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 4 ∧
      (n : ℝ) * M₁ * Real.exp (-(eps / 2) * A * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 4 ∧
      (2 * M₁ / (α * lam * δ * x)) * Real.exp (-(eps / 4) * A * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 4 ∧
      2 * M₂ * Real.exp ((1 / 2 : ℝ) * (1 - eps) * A * (n : ℝ) ^ ((1 : ℝ) / 3) -
        (c * δ * x / 4) * (n : ℝ)) ≤ 1 / 4 := by
  dsimp only
  set A : ℝ := lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)
  have hA : 0 < A := by positivity
  set δ : ℝ := eps / 4
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  set α : ℝ := eps / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hu_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-(eps / 4) * A * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(eps / 4) * A * (n : ℝ) ^ ((1 : ℝ) / 3)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr (by positivity)) hu_top)).const_mul 2
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * M₁ * Real.exp (-(eps / 2) * A * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 4 := by
    have hb : 0 < (eps / 8) * A := by positivity
    have hu_le : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * M₁ * Real.exp (-(eps / 2) * A * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤
          (M₁ / ((eps / 8) * A) ^ 4) * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      filter_upwards [hu_top.eventually_ge_atTop (1 : ℝ)] with n hu1
      set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
      have hu_pos : 0 < u := by linarith
      have hn_eq : (n : ℝ) = u ^ 3 := by
        dsimp only [u]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
      have hlin : (eps / 8) * A * u ≤ Real.exp ((eps / 8) * A * u) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hpow4 : ((eps / 8) * A * u) ^ 4 ≤ Real.exp ((eps / 2) * A * u) := by
        calc ((eps / 8) * A * u) ^ 4
          _ ≤ (Real.exp ((eps / 8) * A * u)) ^ 4 := pow_le_pow_left₀ (by positivity) hlin 4
          _ = Real.exp (4 * ((eps / 8) * A * u)) := (Real.exp_nat_mul _ 4).symm
          _ = Real.exp ((eps / 2) * A * u) := by congr 1; ring
      have hexp_inv : Real.exp (-(eps / 2) * A * u) ≤ 1 / ((eps / 8) * A * u) ^ 4 := by
        rw [show -(eps / 2) * A * u = -((eps / 2) * A * u) by ring, Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) hpow4
      calc (n : ℝ) * M₁ * Real.exp (-(eps / 2) * A * u)
        _ ≤ u ^ 3 * M₁ * (1 / ((eps / 8) * A * u) ^ 4) := by
            rw [hn_eq]; exact mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = (M₁ / ((eps / 8) * A) ^ 4) * u⁻¹ := by field_simp [hb.ne', hu_pos.ne']
    have ht_zero : Tendsto
        (fun n : ℕ ↦ (M₁ / ((eps / 8) * A) ^ 4) * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hu_top).const_mul (M₁ / ((eps / 8) * A) ^ 4)
    have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_zero
      (.of_forall fun _ ↦ by positivity) hu_le
    exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hev3 : ∀ᶠ n : ℕ in atTop,
      (2 * M₁ / (α * lam * δ * x)) *
        Real.exp (-(eps / 4) * A * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ (2 * M₁ / (α * lam * δ * x)) *
        Real.exp (-(eps / 4) * A * (n : ℝ) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr (by positivity)) hu_top)).const_mul _
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hev4 : ∀ᶠ n : ℕ in atTop,
      2 * M₂ * Real.exp ((1 / 2 : ℝ) * (1 - eps) * A * (n : ℝ) ^ ((1 : ℝ) / 3) -
        (c * δ * x / 4) * (n : ℝ)) ≤ 1 / 4 := by
    set C1 : ℝ := (1 / 2 : ℝ) * (1 - eps) * A
    set C2 : ℝ := c * δ * x / 4
    have hC2 : 0 < C2 := by positivity
    have hev_dom : ∀ᶠ n : ℕ in atTop,
        2 * M₂ * Real.exp (C1 * (n : ℝ) ^ ((1 : ℝ) / 3) - C2 * (n : ℝ)) ≤
          2 * M₂ * Real.exp (-(C2 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
      filter_upwards
        [hu_top.eventually_ge_atTop (max 1 (Real.sqrt ((|C1| + C2 / 2) / (C2 / 2))))]
        with n hu
      set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
      have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
      have husq : (|C1| + C2 / 2) / (C2 / 2) ≤ u ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hu) 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hn_eq : (n : ℝ) = u ^ 3 := by
        dsimp only [u]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
      have hexp_le : C1 * u - C2 * (n : ℝ) ≤ -(C2 / 2) * u := by
        have h1 : |C1| + C2 / 2 ≤ (C2 / 2) * u ^ 2 := (div_le_iff₀' (by positivity)).mp husq
        have h2 : (|C1| + C2 / 2) * u ≤ (C2 / 2) * u ^ 3 := by
          calc (|C1| + C2 / 2) * u
            _ ≤ ((C2 / 2) * u ^ 2) * u := mul_le_mul_of_nonneg_right h1 (by linarith)
            _ = (C2 / 2) * u ^ 3 := by ring
        rw [hn_eq]; nlinarith [le_abs_self C1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    have ht_zero : Tendsto (fun n : ℕ ↦ 2 * M₂ * Real.exp (-(C2 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr (by positivity)) hu_top)).const_mul _
    filter_upwards [hev_dom, ht_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
      n h1 h2
    exact h1.trans h2.le
  exact (eventually_ge_atTop 1).and (hev1.and (hev2.and (hev3.and hev4)))

private lemma measureReal_truncRem_condExp_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : MeasureTheory.Filtration ℤ mΩ}
    {Y : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y)
    {lam M₁ K α thresh : ℝ} (hlam : 0 < lam)
    (hYexp : ∀ i : ℤ, 1 ≤ i →
      Integrable (fun ω ↦ Real.exp (lam * |Y i ω|)) μ ∧
        ∫ ω, Real.exp (lam * |Y i ω|) ∂μ ≤ M₁)
    (hα0 : 0 < α) (hα1 : α < 1) (hthresh : 0 < thresh) (n : ℕ) :
    μ.real {ω | thresh ≤
        ∑ k ∈ Finset.range n, |μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω|} ≤
      ((n : ℝ) * (1 / (α * lam)) * M₁ / thresh) * Real.exp (-(1 - α) * lam * K) := by
  have hZ_int : ∀ k ∈ Finset.range n,
      Integrable (fun ω ↦ |μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω|) μ :=
    fun _ _ ↦ integrable_condExp.abs
  have hZ_mom : ∀ k ∈ Finset.range n,
      ∫ ω, |μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω| ∂μ ≤
        (1 / (α * lam)) * Real.exp (-(1 - α) * lam * K) * M₁ := by
    intro k _
    obtain ⟨hint_Y, hmom_Y⟩ := hYexp ((k : ℤ) + 1) (by omega)
    have hce_le : ∫ ω, |μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω| ∂μ ≤
        ∫ ω, |truncRem Y K ((k : ℤ) + 1) ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.integral_norm_condExp_le (truncRem Y K ((k : ℤ) + 1))
    let S : Set Ω := {ω | |Y ((k : ℤ) + 1) ω| ≤ K}
    have hS_meas : MeasurableSet[ℱ ((k : ℤ) + 1)] S :=
      ((hY.1 ((k : ℤ) + 1)).norm.measurable) measurableSet_Iic
    have hR_int : Integrable (fun ω ↦ |truncRem Y K ((k : ℤ) + 1) ω|) μ :=
      ((hY.2.1 ((k : ℤ) + 1)).indicator (ℱ.le _ Sᶜ hS_meas.compl)).abs
    refine hce_le.trans ((integral_mono hR_int (hint_Y.const_mul _) fun ω ↦
      abs_truncRem_le_exp hlam hα0 hα1).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmom_Y (by positivity)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (integrable_sum_range n hZ_int) thresh
  rw [div_mul_eq_mul_div, le_div_iff₀' hthresh]
  refine hmarkov.trans ?_
  rw [integral_sum_range n hZ_int]
  refine (Finset.sum_le_sum hZ_mom).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Proposition 4(iii)** (`arXiv:2311.03134`, Section 2, line 510): Lesigne–Volný stretched-
exponential large deviation bound under uniform exponential integrability of `|Y_i|` and `|U_i|`.
-/
theorem proposition_4_iii {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : MeasureTheory.Filtration ℤ mΩ}
    {X Y U : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y)
    (hX_eq : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    {lam c M₁ M₂ x eps : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hYexp : ∀ i : ℤ, 1 ≤ i →
      Integrable (fun ω ↦ Real.exp (lam * |Y i ω|)) μ ∧
        ∫ ω, Real.exp (lam * |Y i ω|) ∂μ ≤ M₁)
    (hUexp : ∀ i : ℤ, 1 ≤ i →
      Integrable (fun ω ↦ Real.exp (c * |U i ω|)) μ ∧
        ∫ ω, Real.exp (c * |U i ω|) ∂μ ≤ M₂)
    (hx : 0 < x) (heps0 : 0 < eps) (heps1 : eps < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      μ.real {ω | x * (n : ℝ) < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|} ≤
        Real.exp (-(1 / 2 : ℝ) * (1 - eps) * lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) *
          (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  set A : ℝ := lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)
  have hA : 0 < A := by positivity
  set δ : ℝ := eps / 4
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  set α : ℝ := eps / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (eventually_stretched_exp_tail_bounds hlam hc hM₁ hM₂ hx heps0 heps1)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hb1, hb2, hb3, hb4⟩ := hn₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  set K : ℝ := (1 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) * u
  set θ : ℝ := lam ^ ((2 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3)
  have hK : 0 < K := by positivity
  have hθ : 0 < θ := by positivity
  obtain ⟨hlamK, hθnx, hquadK⟩ := exp_rpow_param_identities hlam hx hn_pos
  set target : ℝ := Real.exp (-(1 / 2 : ℝ) * (1 - eps) * A * u)
  have htarget_pos : 0 < target := Real.exp_pos _
  set E1 : Set Ω := {ω | (1 - δ) * (n : ℝ) * x ≤
    |∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω|}
  set E2 : Set Ω := ⋃ k ∈ Finset.range n, {ω | K < |Y ((k : ℤ) + 1) ω|}
  set E3 : Set Ω := {ω | (δ / 2) * (n : ℝ) * x ≤
    ∑ k ∈ Finset.range n, |μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω|}
  set E4 : Set Ω := {ω | (δ / 2) * (n : ℝ) * x ≤ |U 1 ω - U ((n : ℤ) + 1) ω|}
  have hae_decomp : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range n,
      Y ((k : ℤ) + 1) ω = truncDiff ℱ μ Y K ((k : ℤ) + 1) ω +
        truncRem Y K ((k : ℤ) + 1) ω -
        μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      (truncDiff_properties hY hK ((k : ℤ) + 1)).2.2.2
  have hae_sub : {ω | x * (n : ℝ) < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|} ≤ᵐ[μ]
      (E1 ∪ (E2 ∪ (E3 ∪ E4))) := by
    filter_upwards [sum_Icc_X_ae_eq hX_eq n, hae_decomp] with ω hX_ω hY_ω hlt
    simp only [E1, E2, E3, E4, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      exists_prop] at hlt ⊢
    by_contra! hcon
    obtain ⟨h1, h2, h3, h4⟩ := hcon
    have hrem_zero : ∀ k ∈ Finset.range n, truncRem Y K ((k : ℤ) + 1) ω = 0 := fun k hk ↦ by
      simp [truncRem, h2 k hk]
    have hsumY : ∑ k ∈ Finset.range n, Y ((k : ℤ) + 1) ω =
        (∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω) -
          ∑ k ∈ Finset.range n, μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω := by
      rw [Finset.sum_congr rfl hY_ω, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hrem_zero k hk, add_zero]
    rw [hX_ω, partialSumProcess, hsumY] at hlt
    have habs_Z : |∑ k ∈ Finset.range n,
        μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω| ≤
        ∑ k ∈ Finset.range n, |μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω| :=
      Finset.abs_sum_le_sum_abs _ _
    have htri : |(∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω) -
        (∑ k ∈ Finset.range n, μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω) +
        U 1 ω - U ((n : ℤ) + 1) ω| ≤
        |∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω| +
        (∑ k ∈ Finset.range n, |μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω|) +
        |U 1 ω - U ((n : ℤ) + 1) ω| := by
      calc |(∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω) -
            (∑ k ∈ Finset.range n, μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω) +
            U 1 ω - U ((n : ℤ) + 1) ω|
        _ = |((∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω) -
              ∑ k ∈ Finset.range n, μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω) +
              (U 1 ω - U ((n : ℤ) + 1) ω)| := by ring_nf
        _ ≤ |(∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω) -
              ∑ k ∈ Finset.range n, μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω| +
              |U 1 ω - U ((n : ℤ) + 1) ω| := abs_add_le _ _
        _ ≤ |∑ k ∈ Finset.range n, truncDiff ℱ μ Y K ((k : ℤ) + 1) ω| +
              |∑ k ∈ Finset.range n, μ[truncRem Y K ((k : ℤ) + 1) | ℱ (((k : ℤ) + 1) - 1)] ω| +
              |U 1 ω - U ((n : ℤ) + 1) ω| := by gcongr; exact abs_sub _ _
        _ ≤ _ := by linarith
    have htot : (1 - δ) * (n : ℝ) * x + (δ / 2) * (n : ℝ) * x + (δ / 2) * (n : ℝ) * x =
        x * (n : ℝ) := by ring
    linarith
  have hE1 : μ.real E1 ≤ (1 / 4) * target := by
    refine (measureReal_sum_truncDiff_ge_le hY hK hθ n).trans ?_
    have hexp_eq : 2 * (n : ℝ) * θ ^ 2 * K ^ 2 - θ * ((1 - δ) * (n : ℝ) * x) =
        -(1 / 2 : ℝ) * (1 - eps) * A * u + -(eps / 4) * A * u := by
      have hmul : θ * ((1 - δ) * (n : ℝ) * x) = (1 - δ) * (θ * ((n : ℝ) * x)) := by ring
      rw [hmul, hθnx, hquadK]; dsimp only [δ]; ring
    rw [hexp_eq, Real.exp_add]
    calc 2 * (target * Real.exp (-(eps / 4) * A * u))
      _ = (2 * Real.exp (-(eps / 4) * A * u)) * target := by ring
      _ ≤ (1 / 4) * target := mul_le_mul_of_nonneg_right hb1 htarget_pos.le
  have hE2 : μ.real E2 ≤ (1 / 4) * target := by
    have hstep : ∀ k ∈ Finset.range n,
        μ.real {ω | K < |Y ((k : ℤ) + 1) ω|} ≤ M₁ * Real.exp (-lam * K) := by
      intro k _
      obtain ⟨hint_Y, hmom_Y⟩ := hYexp ((k : ℤ) + 1) (by omega)
      have hsub : {ω | K < |Y ((k : ℤ) + 1) ω|} ⊆
          {ω | Real.exp (lam * K) ≤ Real.exp (lam * |Y ((k : ℤ) + 1) ω|)} := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hlam.le)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint_Y (Real.exp (lam * K))
      rw [show -lam * K = -(lam * K) by ring, Real.exp_neg,
        le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmarkov.trans hmom_Y)
    have hsum_le : μ.real E2 ≤ (n : ℝ) * M₁ * Real.exp (-lam * K) :=
      (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum hstep).trans (by simp [mul_assoc]))
    have hexp_eq : -lam * K = -(1 / 2 : ℝ) * (1 - eps) * A * u + -(eps / 2) * A * u := by
      rw [neg_mul, hlamK]; ring
    refine hsum_le.trans ?_
    rw [hexp_eq, Real.exp_add]
    calc (n : ℝ) * M₁ * (target * Real.exp (-(eps / 2) * A * u))
      _ = ((n : ℝ) * M₁ * Real.exp (-(eps / 2) * A * u)) * target := by ring
      _ ≤ (1 / 4) * target := mul_le_mul_of_nonneg_right hb2 htarget_pos.le
  have hE3 : μ.real E3 ≤ (1 / 4) * target := by
    refine (measureReal_truncRem_condExp_sum_le hY hlam hYexp hα0 hα1 (by positivity) n).trans ?_
    have hcoeff : (n : ℝ) * (1 / (α * lam)) * M₁ / ((δ / 2) * (n : ℝ) * x) =
        2 * M₁ / (α * lam * δ * x) := by
      field_simp [hα0.ne', hlam.ne', hδ0.ne', hx.ne', hn_pos.ne']
    have hexp_eq : -(1 - α) * lam * K =
        -(1 / 2 : ℝ) * (1 - eps) * A * u + -(eps / 4) * A * u := by
      rw [show -(1 - α) * lam * K = -(1 - α) * (lam * K) by ring, hlamK]; dsimp only [α]; ring
    rw [hcoeff, hexp_eq, Real.exp_add]
    calc (2 * M₁ / (α * lam * δ * x)) * (target * Real.exp (-(eps / 4) * A * u))
      _ = ((2 * M₁ / (α * lam * δ * x)) * Real.exp (-(eps / 4) * A * u)) * target := by ring
      _ ≤ (1 / 4) * target := mul_le_mul_of_nonneg_right hb3 htarget_pos.le
  have hE4 : μ.real E4 ≤ (1 / 4) * target := by
    have hU_tail : ∀ i : ℤ, 1 ≤ i →
        μ.real {ω | (δ / 4) * (n : ℝ) * x ≤ |U i ω|} ≤
          M₂ * Real.exp (-(c * δ * x / 4) * (n : ℝ)) := by
      intro i hi
      obtain ⟨hint_U, hmom_U⟩ := hUexp i hi
      have hsub : {ω | (δ / 4) * (n : ℝ) * x ≤ |U i ω|} ⊆
          {ω | Real.exp (c * ((δ / 4) * (n : ℝ) * x)) ≤ Real.exp (c * |U i ω|)} := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hc.le)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint_U (Real.exp (c * ((δ / 4) * (n : ℝ) * x)))
      rw [show -(c * δ * x / 4) * (n : ℝ) = -(c * ((δ / 4) * (n : ℝ) * x)) by ring,
        Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmarkov.trans hmom_U)
    have hsub4 : E4 ⊆ {ω | (δ / 4) * (n : ℝ) * x ≤ |U 1 ω|} ∪
        {ω | (δ / 4) * (n : ℝ) * x ≤ |U ((n : ℤ) + 1) ω|} := by
      intro ω hω; simp only [E4, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hcon; linarith [abs_sub (U 1 ω) (U ((n : ℤ) + 1) ω)]
    have hE4_le : μ.real E4 ≤ 2 * M₂ * Real.exp (-(c * δ * x / 4) * (n : ℝ)) :=
      (measureReal_mono hsub4).trans ((measureReal_union_le _ _).trans
        ((add_le_add (hU_tail 1 le_rfl) (hU_tail ((n : ℤ) + 1) (by omega))).trans_eq (by ring)))
    have hexp_eq : -(c * δ * x / 4) * (n : ℝ) =
        -(1 / 2 : ℝ) * (1 - eps) * A * u +
          ((1 / 2 : ℝ) * (1 - eps) * A * u - (c * δ * x / 4) * (n : ℝ)) := by ring
    refine hE4_le.trans ?_
    rw [hexp_eq, Real.exp_add]
    calc 2 * M₂ * (target * Real.exp ((1 / 2 : ℝ) * (1 - eps) * A * u - (c * δ * x / 4) * (n : ℝ)))
      _ = (2 * M₂ * Real.exp ((1 / 2 : ℝ) * (1 - eps) * A * u - (c * δ * x / 4) * (n : ℝ))) *
            target := by ring
      _ ≤ (1 / 4) * target := mul_le_mul_of_nonneg_right hb4 htarget_pos.le
  calc μ.real {ω | x * (n : ℝ) < |∑ i ∈ Finset.Icc 1 (n : ℤ), X i ω|}
    _ ≤ μ.real (E1 ∪ (E2 ∪ (E3 ∪ E4))) := measureReal_mono_ae' hae_sub
    _ ≤ μ.real E1 + μ.real (E2 ∪ (E3 ∪ E4)) := measureReal_union_le _ _
    _ ≤ μ.real E1 + (μ.real E2 + μ.real (E3 ∪ E4)) := by gcongr; exact measureReal_union_le _ _
    _ ≤ μ.real E1 + (μ.real E2 + (μ.real E3 + μ.real E4)) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ (1 / 4) * target + ((1 / 4) * target + ((1 / 4) * target + (1 / 4) * target)) := by
        linarith
    _ = Real.exp (-(1 / 2 : ℝ) * (1 - eps) * lam ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) *
          (n : ℝ) ^ ((1 : ℝ) / 3)) := by
        dsimp only [target, A, u]; ring_nf

end StretchedExponential

end Papers.arxiv_2311_03134
