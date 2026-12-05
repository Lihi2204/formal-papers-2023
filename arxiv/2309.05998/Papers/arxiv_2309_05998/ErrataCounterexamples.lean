module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Papers.arxiv_2309_05998.UniformRateBias
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Independence.InfinitePi

/-!
# Supercritical Rate-Bias Stabilization and Errata Counterexamples

Formalization of the supercritical asymptotic stabilization of the ancestral reproductive rate bias
(`II.tex:187`, $B(T - u, T, \ell) \to 1$ as $T \to \infty$) and
compiling genuine-carrier counterexamples for the compiled TeX errata in
`II.tex` of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral
reproductive bias in continuous-time branching trees under various sampling schemes*
(`arXiv:2309.05998`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_05998.tendsto_bhPGF_nnrealExpMeasure_atTop`: convergence of
  `ProbabilityTheory.bhPGF ν (nnrealExpMeasure r) T s` to `ProbabilityTheory.gwExtinctionProb ν` as
  `T → ∞` for every supercritical finite-mean offspring law `ν`, exponential rate `r > 0`, and
  `s ∈ [0, 1)`.
- `Papers.arxiv_2309_05998.tendsto_bhRateBias_nnrealExpMeasure_atTop`,
  `Papers.arxiv_2309_05998.tendsto_bhRateBias_binaryOffspringMeasure_nnrealExpMeasure_atTop`:
  asymptotic stabilization `bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ → 1` as `T → ∞` for
  fixed `u : ℝ≥0`, `ℓ : ℕ`, and `r > 0` (`II.tex:187`).
- `Papers.arxiv_2309_05998.rateBias_density_denom_ne_counterexample`: genuine Bellman–Harris
  counterexample at `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `t = 0`,
  `T = 1` to the denominator `1 - F_t(0)` in `II.tex:183` (which must be `1 - F_T(0)`).
- `Papers.arxiv_2309_05998.dirac_one_renewal_boundary_counterexample`: genuine Bellman–Harris
  counterexample at `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `T = 1`
  to the non-strict renewal boundary `τ_{j+1} ≥ T` (`II.tex:257, 292, 304, 328, 348`) and the
  reversed inequality `τ_1 ≤ T` (`II.tex:312`).

## Source correspondence

- `II.tex`: Section 2 (`II.tex:183`, `II.tex:187`), Section 4
  (`II.tex:257`), Section 5 (`II.tex:292`, `II.tex:304`, `II.tex:312`, `II.tex:328`), and Section 6
  (`II.tex:348`).

## Formalization Notes

- `II.tex:183` writes `F_T'(s) / (1 - F_t(0))` instead of `F_T'(s) / (1 - F_T(0))`.
- `II.tex:257, 292, 304, 328, 348` write `τ_{j+1} ≥ T` instead of `τ_{j+1} > T`, and `II.tex:312`
  writes `τ_1 ≤ T` instead of `τ_1 > T`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory TauCeti.Probability

/-! ### 1. Supercritical asymptotic stabilization of the ancestral rate bias -/

section SupercriticalStabilization

private lemma exists_two_le_measureReal_pos_of_isSupercriticalOffspring (ν : Measure ℕ)
    [hν : IsSupercriticalOffspring ν] :
    ∃ k : ℕ, 2 ≤ k ∧ 0 < ν.real {k} := by
  by_contra hall
  push Not at hall
  have hzero : ∀ k : ℕ, 2 ≤ k → ν.real {k} = 0 := fun k hk ↦
    le_antisymm (hall k hk) measureReal_nonneg
  have hmean : offspringMean ν = ν.real {1} := by
    rw [offspringMean_def, integral_countable hν.toHasFiniteOffspringMean.integrable_natCast,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hzero k hk]
  have hle1 : ν.real {1} ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  linarith [hν.one_lt_offspringMean]

private lemma pow_convex_Icc {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (k : ℕ) :
    ((1 - lam) * a + lam * b) ^ k ≤ (1 - lam) * a ^ k + lam * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc_nn : 0 ≤ (1 - lam) * a + lam * b := by nlinarith
    have h1l : 0 ≤ 1 - lam := sub_nonneg.mpr hl1
    have hprod : ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) ≤
        (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) := by
      rcases le_total a b with hab | hba
      · have hpow : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha hab k
        have hd : 0 ≤ (1 - lam) * lam * (b - a) * (b ^ k - a ^ k) :=
          mul_nonneg (mul_nonneg (mul_nonneg h1l hl0) (sub_nonneg.mpr hab)) (sub_nonneg.mpr hpow)
        linarith [show (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) -
            ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) =
            (1 - lam) * lam * (b - a) * (b ^ k - a ^ k) by ring]
      · have hpow : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb hba k
        have hd : 0 ≤ (1 - lam) * lam * (a - b) * (a ^ k - b ^ k) :=
          mul_nonneg (mul_nonneg (mul_nonneg h1l hl0) (sub_nonneg.mpr hba)) (sub_nonneg.mpr hpow)
        linarith [show (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) -
            ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) =
            (1 - lam) * lam * (a - b) * (a ^ k - b ^ k) by ring]
    calc ((1 - lam) * a + lam * b) ^ (k + 1)
        = ((1 - lam) * a + lam * b) * ((1 - lam) * a + lam * b) ^ k := by ring
      _ ≤ ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) :=
          mul_le_mul_of_nonneg_left ih hc_nn
      _ ≤ (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) := hprod

private lemma pow_strictConvex_Icc {a b lam : ℝ} (ha : 0 ≤ a) (hab : a < b) (hl0 : 0 < lam)
    (hl1 : lam < 1) {k : ℕ} (hk : 2 ≤ k) :
    ((1 - lam) * a + lam * b) ^ k < (1 - lam) * a ^ k + lam * b ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hb : 0 ≤ b := ha.trans hab.le
  have hc_nn : 0 ≤ (1 - lam) * a + lam * b := by nlinarith
  have h1l : 0 < 1 - lam := sub_pos.mpr hl1
  have hpow_lt : a ^ (1 + m) < b ^ (1 + m) := pow_lt_pow_left₀ hab ha (by omega)
  have hdiff_pos : 0 < (1 - lam) * lam * (b - a) * (b ^ (1 + m) - a ^ (1 + m)) :=
    mul_pos (mul_pos (mul_pos h1l hl0) (sub_pos.mpr hab)) (sub_pos.mpr hpow_lt)
  have hprod : ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ (1 + m) + lam * b ^ (1 + m)) <
      (1 - lam) * a ^ (2 + m) + lam * b ^ (2 + m) := by
    linarith [show (1 - lam) * a ^ (2 + m) + lam * b ^ (2 + m) -
        ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ (1 + m) + lam * b ^ (1 + m)) =
        (1 - lam) * lam * (b - a) * (b ^ (1 + m) - a ^ (1 + m)) by ring]
  calc ((1 - lam) * a + lam * b) ^ (2 + m)
      = ((1 - lam) * a + lam * b) * ((1 - lam) * a + lam * b) ^ (1 + m) := by ring
    _ ≤ ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ (1 + m) + lam * b ^ (1 + m)) :=
        mul_le_mul_of_nonneg_left (pow_convex_Icc ha hb hl0.le hl1.le (1 + m)) hc_nn
    _ < (1 - lam) * a ^ (2 + m) + lam * b ^ (2 + m) := hprod

private lemma pgf_strictConvex_Icc (ν : Measure ℕ) [IsSupercriticalOffspring ν] {a b lam : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hl0 : 0 < lam) (hl1 : lam < 1) :
    TauCeti.Probability.pgf id ν ((1 - lam) * a + lam * b) <
      (1 - lam) * TauCeti.Probability.pgf id ν a + lam * TauCeti.Probability.pgf id ν b := by
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have ha1 : a ≤ 1 := hab.le.trans hb1
  have hc0 : 0 ≤ (1 - lam) * a + lam * b := by nlinarith
  have hc1 : (1 - lam) * a + lam * b ≤ 1 := by nlinarith
  have habs_a : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  have habs_b : |b| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
  have habs_c : |(1 - lam) * a + lam * b| ≤ 1 := abs_le.mpr ⟨by linarith, hc1⟩
  rw [TauCeti.Probability.pgf_eq_tsum ν (t := (1 - lam) * a + lam * b) habs_c,
    TauCeti.Probability.pgf_eq_tsum ν (t := a) habs_a,
    TauCeti.Probability.pgf_eq_tsum ν (t := b) habs_b]
  have hsum_a : Summable (fun k : ℕ ↦ ν.real {k} * a ^ k) :=
    (TauCeti.Probability.hasSum_pgf ν habs_a).summable
  have hsum_b : Summable (fun k : ℕ ↦ ν.real {k} * b ^ k) :=
    (TauCeti.Probability.hasSum_pgf ν habs_b).summable
  have hsum_c : Summable (fun k : ℕ ↦ ν.real {k} * ((1 - lam) * a + lam * b) ^ k) :=
    (TauCeti.Probability.hasSum_pgf ν habs_c).summable
  have hsum_rhs : Summable (fun k : ℕ ↦
      (1 - lam) * (ν.real {k} * a ^ k) + lam * (ν.real {k} * b ^ k)) :=
    (hsum_a.mul_left (1 - lam)).add (hsum_b.mul_left lam)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (hsum_a.mul_left (1 - lam)).tsum_add (hsum_b.mul_left lam)]
  obtain ⟨k₀, hk₀, hpos_k₀⟩ := exists_two_le_measureReal_pos_of_isSupercriticalOffspring ν
  refine Summable.tsum_lt_tsum (i := k₀) (fun k ↦ ?_) ?_ hsum_c hsum_rhs
  · have hle := pow_convex_Icc ha0 hb0 hl0.le hl1.le k
    calc ν.real {k} * ((1 - lam) * a + lam * b) ^ k
        ≤ ν.real {k} * ((1 - lam) * a ^ k + lam * b ^ k) :=
          mul_le_mul_of_nonneg_left hle measureReal_nonneg
      _ = (1 - lam) * (ν.real {k} * a ^ k) + lam * (ν.real {k} * b ^ k) := by ring
  · have hlt := pow_strictConvex_Icc ha0 hab hl0 hl1 hk₀
    calc ν.real {k₀} * ((1 - lam) * a + lam * b) ^ k₀
        < ν.real {k₀} * ((1 - lam) * a ^ k₀ + lam * b ^ k₀) :=
          mul_lt_mul_of_pos_left hlt hpos_k₀
      _ = (1 - lam) * (ν.real {k₀} * a ^ k₀) + lam * (ν.real {k₀} * b ^ k₀) := by ring

private lemma self_lt_pgf_of_lt_gwExtinctionProb (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {z : ℝ} (hz0 : 0 ≤ z) (hzq : z < gwExtinctionProb ν) :
    z < TauCeti.Probability.pgf id ν z := by
  have hq1 : gwExtinctionProb ν < 1 := gwExtinctionProb_lt_one_of_isSupercriticalOffspring ν
  let lam : ℝ := (gwExtinctionProb ν - z) / (1 - z)
  have h1z : 0 < 1 - z := by linarith
  have hl0 : 0 < lam := div_pos (sub_pos.mpr hzq) h1z
  have hl1 : lam < 1 := (div_lt_one h1z).mpr (by linarith)
  have hcomb : (1 - lam) * z + lam * 1 = gwExtinctionProb ν := by
    dsimp [lam]; field_simp [h1z.ne']; ring
  have hsc := pgf_strictConvex_Icc ν hz0 (hzq.trans hq1) le_rfl hl0 hl1
  rw [hcomb, pgf_gwExtinctionProb, TauCeti.Probability.pgf_one, probReal_univ, mul_one] at hsc
  have h1l : 0 < 1 - lam := sub_pos.mpr hl1
  nlinarith

private lemma pgf_lt_self_of_gt_gwExtinctionProb (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {z : ℝ} (hqz : gwExtinctionProb ν < z) (hz1 : z < 1) :
    TauCeti.Probability.pgf id ν z < z := by
  have hq0 : 0 ≤ gwExtinctionProb ν := (gwExtinctionProb_mem_Icc ν).1
  let lam : ℝ := (z - gwExtinctionProb ν) / (1 - gwExtinctionProb ν)
  have h1q : 0 < 1 - gwExtinctionProb ν := by linarith
  have hl0 : 0 < lam := div_pos (sub_pos.mpr hqz) h1q
  have hl1 : lam < 1 := (div_lt_one h1q).mpr (by linarith)
  have hcomb : (1 - lam) * gwExtinctionProb ν + lam * 1 = z := by
    dsimp [lam]; field_simp [h1q.ne']; ring
  have hsc := pgf_strictConvex_Icc ν hq0 (hqz.trans hz1) le_rfl hl0 hl1
  rw [hcomb, pgf_gwExtinctionProb, TauCeti.Probability.pgf_one, probReal_univ, mul_one] at hsc
  linarith

private lemma bhPGF_nnrealExpMeasure_gwExtinctionProb (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    bhPGF ν (nnrealExpMeasure r) t (gwExtinctionProb ν) = gwExtinctionProb ν := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let q := gwExtinctionProb ν
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith [hq_mem.1], hq_mem.2⟩
  let f : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal q
  let K : ℝ := r * (offspringMean ν + 1)
  let E : ℝ → ℝ := fun u ↦ Real.exp (-2 * K * u) * (f u - q) ^ 2
  have hf_cont : Continuous f := continuous_bhPGF_nnrealExpMeasure ν hr hq_abs
  have hE_cont : ContinuousOn E (Icc 0 (t : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hf_cont.sub continuous_const).continuousOn.pow 2)
  have hE_deriv : ∀ u ∈ interior (Icc 0 (t : ℝ)),
      HasDerivWithinAt E
        (Real.exp (-2 * K * u) * (2 * (f u - q) *
          (r * (TauCeti.Probability.pgf id ν (f u) - f u)) - 2 * K * (f u - q) ^ 2))
        (interior (Icc 0 (t : ℝ))) u := fun u hu ↦ by
    rw [interior_Icc] at hu ⊢
    have hd_exp : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-2 * K * x))
        ((-2 * K) * Real.exp (-2 * K * u)) (Ioo 0 (t : ℝ)) u :=
      (((hasDerivAt_id' u).const_mul (-2 * K)).exp).hasDerivWithinAt.congr_deriv (by ring)
    have hd_diff : HasDerivWithinAt (fun x ↦ f x - q)
        (r * (TauCeti.Probability.pgf id ν (f u) - f u)) (Ioo 0 (t : ℝ)) u :=
      ((hasDerivAt_bhPGF_nnrealExpMeasure ν hr hq_abs hu.1).sub_const q).hasDerivWithinAt
    have hd_sq : HasDerivWithinAt (fun x ↦ (f x - q) ^ 2)
        (2 * (f u - q) * (r * (TauCeti.Probability.pgf id ν (f u) - f u))) (Ioo 0 (t : ℝ)) u :=
      (hd_diff.pow 2).congr_deriv (by ring)
    exact (hd_exp.mul hd_sq).congr_deriv (by ring)
  have hE_nonpos : ∀ u ∈ interior (Icc 0 (t : ℝ)),
      Real.exp (-2 * K * u) * (2 * (f u - q) *
        (r * (TauCeti.Probability.pgf id ν (f u) - f u)) - 2 * K * (f u - q) ^ 2) ≤ 0 := by
    intro u _
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hfu_abs : |f u| ≤ 1 := abs_bhPGF_le_one ν (nnrealExpMeasure r) _ hq_abs
    have hlip : |r * (TauCeti.Probability.pgf id ν (f u) - f u)| ≤ K * |f u - q| := by
      have hfix : TauCeti.Probability.pgf id ν q = q := pgf_gwExtinctionProb ν
      rw [abs_mul, abs_of_pos hr]
      calc r * |TauCeti.Probability.pgf id ν (f u) - f u|
          = r * |(TauCeti.Probability.pgf id ν (f u) - TauCeti.Probability.pgf id ν q) -
              (f u - q)| := by rw [hfix]; ring_nf
        _ ≤ r * (|TauCeti.Probability.pgf id ν (f u) - TauCeti.Probability.pgf id ν q| +
              |f u - q|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hr.le
        _ ≤ r * (offspringMean ν * |f u - q| + |f u - q|) := by
            gcongr; exact abs_pgf_sub_pgf_le ν hfu_abs hq_abs
        _ = K * |f u - q| := by dsimp [K]; ring
    have h1 : 2 * (f u - q) * (r * (TauCeti.Probability.pgf id ν (f u) - f u)) ≤
        2 * |f u - q| * |r * (TauCeti.Probability.pgf id ν (f u) - f u)| := by
      calc 2 * (f u - q) * (r * (TauCeti.Probability.pgf id ν (f u) - f u))
          ≤ |2 * (f u - q) * (r * (TauCeti.Probability.pgf id ν (f u) - f u))| := le_abs_self _
        _ = 2 * |f u - q| * |r * (TauCeti.Probability.pgf id ν (f u) - f u)| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have h2 : 2 * |f u - q| * |r * (TauCeti.Probability.pgf id ν (f u) - f u)| ≤
        2 * K * (f u - q) ^ 2 := by
      calc 2 * |f u - q| * |r * (TauCeti.Probability.pgf id ν (f u) - f u)|
          ≤ 2 * |f u - q| * (K * |f u - q|) :=
            mul_le_mul_of_nonneg_left hlip (mul_nonneg two_pos.le (abs_nonneg _))
        _ = 2 * K * (f u - q) ^ 2 := by rw [← sq_abs (f u - q)]; ring
    linarith
  have hanti : AntitoneOn E (Icc 0 (t : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (t : ℝ)) hE_cont hE_deriv hE_nonpos
  have hE_le : E (t : ℝ) ≤ E 0 :=
    hanti (left_mem_Icc.mpr t.coe_nonneg) (right_mem_Icc.mpr t.coe_nonneg) t.coe_nonneg
  have h0 : f 0 = q := by
    simpa [f] using bhPGF_zero_of_null_zero ν (nnrealExpMeasure r) (measure_singleton 0) hq_abs
  have hE0 : E 0 = 0 := by simp [E, h0]
  rw [hE0] at hE_le
  have hsq : (f (t : ℝ) - q) ^ 2 ≤ 0 :=
    (mul_nonpos_iff.mp hE_le).elim (fun ⟨_, h⟩ ↦ h)
      (fun ⟨h, _⟩ ↦ absurd h (Real.exp_pos _).not_ge)
  simpa [f, q] using sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma bhPGF_lt_one_of_lt_one (ν : Measure ℕ) [IsSupercriticalOffspring ν] {r : ℝ}
    (hr : 0 < r) (t : ℝ≥0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    bhPGF ν (nnrealExpMeasure r) t s < 1 := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1.le⟩
  have ht0_lt : bhPGF ν (nnrealExpMeasure r) t 0 < 1 := by
    have hq_mem := gwExtinctionProb_mem_Icc ν
    calc bhPGF ν (nnrealExpMeasure r) t 0
        ≤ bhPGF ν (nnrealExpMeasure r) t (gwExtinctionProb ν) :=
          monotoneOn_bhPGF_Icc ν (nnrealExpMeasure r) t ⟨le_rfl, zero_le_one⟩ hq_mem hq_mem.1
      _ = gwExtinctionProb ν := bhPGF_nnrealExpMeasure_gwExtinctionProb ν hr t
      _ < 1 := gwExtinctionProb_lt_one_of_isSupercriticalOffspring ν
  have hint1 : Integrable (fun ω : List ℕ → ℕ × ℝ≥0 ↦ s ^ bhPopSize ω t)
      (bhTreeMeasure ν (nnrealExpMeasure r)) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one (measurable_bhPopSize t).aemeasurable hs_abs
  have hm0 : MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | bhPopSize ω t = 0} :=
    (measurable_bhPopSize t) (measurableSet_singleton 0)
  have hint2 : Integrable (fun ω : List ℕ → ℕ × ℝ≥0 ↦
      {ω | bhPopSize ω t = 0}.indicator (fun _ ↦ (1 : ℝ)) ω +
        {ω | bhPopSize ω t = 0}ᶜ.indicator (fun _ ↦ s) ω)
      (bhTreeMeasure ν (nnrealExpMeasure r)) :=
    (integrable_const (1 : ℝ)).indicator hm0 |>.add
      ((integrable_const s).indicator hm0.compl)
  have hle_pt : ∀ ω : List ℕ → ℕ × ℝ≥0, s ^ bhPopSize ω t ≤
      {ω | bhPopSize ω t = 0}.indicator (fun _ ↦ (1 : ℝ)) ω +
        {ω | bhPopSize ω t = 0}ᶜ.indicator (fun _ ↦ s) ω := fun ω ↦ by
    by_cases h0 : bhPopSize ω t = 0
    · simp [h0]
    · simp only [Set.mem_ofPred_eq, h0, not_false_eq_true, Set.indicator_of_notMem,
        Set.mem_compl_iff, Set.indicator_of_mem, zero_add]
      exact pow_le_of_le_one hs0 hs1.le h0
  have hint_le : bhPGF ν (nnrealExpMeasure r) t s ≤
      (bhTreeMeasure ν (nnrealExpMeasure r)).real {ω | bhPopSize ω t = 0} * 1 +
        (bhTreeMeasure ν (nnrealExpMeasure r)).real {ω | bhPopSize ω t = 0}ᶜ * s := by
    rw [bhPGF_def, TauCeti.Probability.pgf_def]
    refine (integral_mono hint1 hint2 hle_pt).trans_eq ?_
    rw [integral_add ((integrable_const (1 : ℝ)).indicator hm0)
        ((integrable_const s).indicator hm0.compl),
      integral_indicator hm0, integral_indicator hm0.compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  rw [bhPGF_zero_arg] at ht0_lt
  rw [probReal_compl_eq_one_sub hm0] at hint_le
  nlinarith

private lemma monotone_bhPGF_nnrealExpMeasure_of_le_q (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {r : ℝ} (hr : 0 < r) {s : ℝ} (hs0 : 0 ≤ s) (hsq : s ≤ gwExtinctionProb ν) :
    Monotone (fun t : ℝ≥0 ↦ bhPGF ν (nnrealExpMeasure r) t s) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hsq.trans hq_mem.2⟩
  let f : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_bhPGF_nnrealExpMeasure ν hr hs_abs).continuousOn
      (fun u hu ↦ (hasDerivAt_bhPGF_nnrealExpMeasure ν hr hs_abs
        (by simpa [interior_Ici] using hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu_pos : 0 < u := by simpa [interior_Ici] using hu
    rw [(hasDerivAt_bhPGF_nnrealExpMeasure ν hr hs_abs hu_pos).deriv]
    have hfu_mem := bhPGF_mem_Icc ν (nnrealExpMeasure r) u.toNNReal ⟨hs0, hsq.trans hq_mem.2⟩
    have hfu_le_q : f u ≤ gwExtinctionProb ν := by
      calc bhPGF ν (nnrealExpMeasure r) u.toNNReal s
          ≤ bhPGF ν (nnrealExpMeasure r) u.toNNReal (gwExtinctionProb ν) :=
            monotoneOn_bhPGF_Icc ν (nnrealExpMeasure r) u.toNNReal
              ⟨hs0, hsq.trans hq_mem.2⟩ hq_mem hsq
        _ = gwExtinctionProb ν := bhPGF_nnrealExpMeasure_gwExtinctionProb ν hr u.toNNReal
    rcases eq_or_lt_of_le hfu_le_q with heq | hlt
    · dsimp [f] at heq
      rw [heq, pgf_gwExtinctionProb, sub_self, mul_zero]
    · exact mul_nonneg hr.le (sub_nonneg.mpr
        (self_lt_pgf_of_lt_gwExtinctionProb ν hfu_mem.1 hlt).le)
  intro t₁ t₂ hle
  simpa [f] using hmono t₁.coe_nonneg t₂.coe_nonneg hle

private lemma antitone_bhPGF_nnrealExpMeasure_of_ge_q (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {r : ℝ} (hr : 0 < r) {s : ℝ} (hqs : gwExtinctionProb ν ≤ s) (hs1 : s < 1) :
    Antitone (fun t : ℝ≥0 ↦ bhPGF ν (nnrealExpMeasure r) t s) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hs0 : 0 ≤ s := hq_mem.1.trans hqs
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1.le⟩
  let f : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  have hanti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_bhPGF_nnrealExpMeasure ν hr hs_abs).continuousOn
      (fun u hu ↦ (hasDerivAt_bhPGF_nnrealExpMeasure ν hr hs_abs
        (by simpa [interior_Ici] using hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu_pos : 0 < u := by simpa [interior_Ici] using hu
    rw [(hasDerivAt_bhPGF_nnrealExpMeasure ν hr hs_abs hu_pos).deriv]
    have hq_le_fu : gwExtinctionProb ν ≤ f u := by
      calc gwExtinctionProb ν
          = bhPGF ν (nnrealExpMeasure r) u.toNNReal (gwExtinctionProb ν) :=
            (bhPGF_nnrealExpMeasure_gwExtinctionProb ν hr u.toNNReal).symm
        _ ≤ bhPGF ν (nnrealExpMeasure r) u.toNNReal s :=
            monotoneOn_bhPGF_Icc ν (nnrealExpMeasure r) u.toNNReal hq_mem ⟨hs0, hs1.le⟩ hqs
    have hfu_lt_1 : f u < 1 := bhPGF_lt_one_of_lt_one ν hr u.toNNReal hs0 hs1
    rcases eq_or_lt_of_le hq_le_fu with heq | hlt
    · dsimp [f] at heq
      rw [← heq, pgf_gwExtinctionProb, sub_self, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr
        (pgf_lt_self_of_gt_gwExtinctionProb ν hlt hfu_lt_1).le)
  intro t₁ t₂ hle
  simpa [f] using hanti t₁.coe_nonneg t₂.coe_nonneg hle

private lemma self_lt_bhPGF_one_of_lt_q (ν : Measure ℕ) [IsSupercriticalOffspring ν] {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs0 : 0 ≤ s) (hsq : s < gwExtinctionProb ν) :
    s < bhPGF ν (nnrealExpMeasure r) 1 s := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hsq.le.trans (gwExtinctionProb_mem_Icc ν).2⟩
  let f : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  have hd := hasDerivWithinAt_bhPGF_nnrealExpMeasure ν hr hs_abs (le_rfl : (0 : ℝ) ≤ 0)
  simp only [Real.toNNReal_zero, bhPGF_zero_of_null_zero ν (nnrealExpMeasure r)
    (measure_singleton 0) hs_abs] at hd
  have hd_pos : 0 < r * (TauCeti.Probability.pgf id ν s - s) :=
    mul_pos hr (sub_pos.mpr (self_lt_pgf_of_lt_gwExtinctionProb ν hs0 hsq))
  have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
  obtain ⟨ε, hε, hball⟩ := hsl
  let u : ℝ := min (1 / 2) (ε / 2)
  have hu0 : 0 < u := lt_min (by norm_num) (half_pos hε)
  have hu1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hdist : dist u 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hpos_sl := hball hdist ⟨mem_Ici.mpr hu0.le, hu0.ne'⟩
  rw [slope_def_field, sub_zero, div_pos_iff] at hpos_sl
  have hfu_gt : s < f u := by
    rcases hpos_sl with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [Real.toNNReal_zero, bhPGF_zero_of_null_zero ν (nnrealExpMeasure r)
        (measure_singleton 0) hs_abs] at h1
      dsimp [f]; linarith
    · linarith
  have hmono := monotone_bhPGF_nnrealExpMeasure_of_le_q ν hr hs0 hsq.le
    (show u.toNNReal ≤ 1 from Real.toNNReal_le_iff_le_coe.mpr hu1)
  simpa [f] using hfu_gt.trans_le hmono

private lemma bhPGF_one_lt_self_of_gt_q (ν : Measure ℕ) [IsSupercriticalOffspring ν] {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hqs : gwExtinctionProb ν < s) (hs1 : s < 1) :
    bhPGF ν (nnrealExpMeasure r) 1 s < s := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hs0 : 0 ≤ s := (gwExtinctionProb_mem_Icc ν).1.trans hqs.le
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1.le⟩
  let f : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  have hd := hasDerivWithinAt_bhPGF_nnrealExpMeasure ν hr hs_abs (le_rfl : (0 : ℝ) ≤ 0)
  simp only [Real.toNNReal_zero, bhPGF_zero_of_null_zero ν (nnrealExpMeasure r)
    (measure_singleton 0) hs_abs] at hd
  have hd_neg : r * (TauCeti.Probability.pgf id ν s - s) < 0 :=
    mul_neg_of_pos_of_neg hr (sub_neg.mpr (pgf_lt_self_of_gt_gwExtinctionProb ν hqs hs1))
  have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
  obtain ⟨ε, hε, hball⟩ := hsl
  let u : ℝ := min (1 / 2) (ε / 2)
  have hu0 : 0 < u := lt_min (by norm_num) (half_pos hε)
  have hu1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hdist : dist u 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hneg_sl := hball hdist ⟨mem_Ici.mpr hu0.le, hu0.ne'⟩
  rw [slope_def_field, sub_zero, div_neg_iff] at hneg_sl
  have hfu_lt : f u < s := by
    rcases hneg_sl with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · rw [Real.toNNReal_zero, bhPGF_zero_of_null_zero ν (nnrealExpMeasure r)
        (measure_singleton 0) hs_abs] at h1
      dsimp [f]; linarith
  have hanti := antitone_bhPGF_nnrealExpMeasure_of_ge_q ν hr hqs.le hs1
    (show u.toNNReal ≤ 1 from Real.toNNReal_le_iff_le_coe.mpr hu1)
  simpa [f] using hanti.trans_lt hfu_lt

private lemma bhPGF_nnrealExpMeasure_natCast_eq_iterate (ν : Measure ℕ)
    [HasFiniteOffspringMean ν] {r : ℝ} (hr : 0 < r) (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    bhPGF ν (nnrealExpMeasure r) (n : ℝ≥0) s = (bhPGF ν (nnrealExpMeasure r) 1)^[n] s := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  induction n with
  | zero =>
    rw [Nat.cast_zero, bhPGF_zero_of_null_zero ν (nnrealExpMeasure r) (measure_singleton 0) hs,
      Function.iterate_zero_apply]
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, bhPGF_nnrealExpMeasure_add ν hr 1 (n : ℝ≥0) hs, ih,
      Function.iterate_succ_apply']

private lemma tendsto_iterate_bhPGF_one (ν : Measure ℕ) [IsSupercriticalOffspring ν] {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (bhPGF ν (nnrealExpMeasure r) 1)^[n] s) atTop
      (𝓝 (gwExtinctionProb ν)) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let g : ℝ → ℝ := bhPGF ν (nnrealExpMeasure r) 1
  let q := gwExtinctionProb ν
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuousOn_bhPGF_Icc ν (nnrealExpMeasure r) 1).mono (Icc_subset_Icc (by norm_num) le_rfl)
  have hg_mono : MonotoneOn g (Icc 0 1) := monotoneOn_bhPGF_Icc ν (nnrealExpMeasure r) 1
  have hg_q : g q = q := bhPGF_nnrealExpMeasure_gwExtinctionProb ν hr 1
  have hiter_mem : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) 1 → ∀ n : ℕ, g^[n] z ∈ Icc (0 : ℝ) 1 := by
    intro z hz n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact bhPGF_mem_Icc ν (nnrealExpMeasure r) 1 ih
  rcases le_total s q with hsq | hqs
  · have hmono0 : Monotone (fun n : ℕ ↦ g^[n] 0) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      induction n with
      | zero => exact (bhPGF_mem_Icc ν (nnrealExpMeasure r) 1 ⟨le_rfl, zero_le_one⟩).1
      | succ n ih =>
        have hm1 := hiter_mem ⟨le_rfl, zero_le_one⟩ (n + 1)
        rw [Function.iterate_succ_apply'] at hm1 ih
        rw [Function.iterate_succ_apply' (n := n + 1), Function.iterate_succ_apply' (n := n)]
        exact hg_mono (hiter_mem ⟨le_rfl, zero_le_one⟩ n) hm1 ih
    have hle_q : ∀ n : ℕ, g^[n] 0 ≤ q := fun n ↦ by
      induction n with
      | zero => exact hq_mem.1
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← hg_q]
        exact hg_mono (hiter_mem ⟨le_rfl, zero_le_one⟩ n) hq_mem ih
    have hbdd : BddAbove (range fun n : ℕ ↦ g^[n] 0) := ⟨q, by rintro _ ⟨n, rfl⟩; exact hle_q n⟩
    let q₀ := ⨆ n : ℕ, g^[n] 0
    have ht0 : Tendsto (fun n : ℕ ↦ g^[n] 0) atTop (𝓝 q₀) := tendsto_atTop_ciSup hmono0 hbdd
    have hq0_mem : q₀ ∈ Icc (0 : ℝ) q := ⟨(le_ciSup hbdd 0).trans_eq rfl, ciSup_le hle_q⟩
    have hfix0 : g q₀ = q₀ := by
      have hc : Tendsto (fun n : ℕ ↦ g (g^[n] 0)) atTop (𝓝 (g q₀)) :=
        (hg_cont q₀ ⟨hq0_mem.1, hq0_mem.2.trans hq_mem.2⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
            (Eventually.of_forall fun n ↦ hiter_mem ⟨le_rfl, zero_le_one⟩ n))
      have hsh : Tendsto (fun n : ℕ ↦ g^[n + 1] 0) atTop (𝓝 q₀) :=
        (tendsto_add_atTop_iff_nat 1).mpr ht0
      simp only [Function.iterate_succ_apply'] at hsh
      exact tendsto_nhds_unique hc hsh
    have hq0_eq : q₀ = q := by
      rcases eq_or_lt_of_le hq0_mem.2 with heq | hlt
      · exact heq
      · exact absurd hfix0 (self_lt_bhPGF_one_of_lt_q ν hr hq0_mem.1 hlt).ne'
    rw [hq0_eq] at ht0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · induction n with
      | zero => exact hs.1
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hg_mono (hiter_mem ⟨le_rfl, zero_le_one⟩ n) (hiter_mem ⟨hs.1, hs.2.le⟩ n) ih
    · induction n with
      | zero => exact hsq
      | succ n ih =>
        dsimp only [q] at hg_q ⊢
        rw [Function.iterate_succ_apply', ← hg_q]
        exact hg_mono (hiter_mem ⟨hs.1, hs.2.le⟩ n) hq_mem ih
  · have hge_q : ∀ n : ℕ, q ≤ g^[n] s := fun n ↦ by
      induction n with
      | zero => exact hqs
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← hg_q]
        exact hg_mono hq_mem (hiter_mem ⟨hs.1, hs.2.le⟩ n) ih
    have hanti_s : Antitone (fun n : ℕ ↦ g^[n] s) := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      induction n with
      | zero =>
        rcases eq_or_lt_of_le hqs with rfl | hlt
        · exact hg_q.le
        · exact (bhPGF_one_lt_self_of_gt_q ν hr hlt hs.2).le
      | succ n ih =>
        have hm1 := hiter_mem ⟨hs.1, hs.2.le⟩ (n + 1)
        rw [Function.iterate_succ_apply'] at hm1 ih
        rw [Function.iterate_succ_apply' (n := n + 1), Function.iterate_succ_apply' (n := n)]
        exact hg_mono hm1 (hiter_mem ⟨hs.1, hs.2.le⟩ n) ih
    have hbdd : BddBelow (range fun n : ℕ ↦ g^[n] s) := ⟨q, by rintro _ ⟨n, rfl⟩; exact hge_q n⟩
    let q₁ := ⨅ n : ℕ, g^[n] s
    have hts : Tendsto (fun n : ℕ ↦ g^[n] s) atTop (𝓝 q₁) := tendsto_atTop_ciInf hanti_s hbdd
    have hq1_mem : q₁ ∈ Icc q s := ⟨le_ciInf fun n ↦ hge_q n, (ciInf_le hbdd 0).trans_eq rfl⟩
    have hfix1 : g q₁ = q₁ := by
      have hc : Tendsto (fun n : ℕ ↦ g (g^[n] s)) atTop (𝓝 (g q₁)) :=
        (hg_cont q₁ ⟨hq_mem.1.trans hq1_mem.1, hq1_mem.2.trans hs.2.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hts
            (Eventually.of_forall fun n ↦ hiter_mem ⟨hs.1, hs.2.le⟩ n))
      have hsh : Tendsto (fun n : ℕ ↦ g^[n + 1] s) atTop (𝓝 q₁) :=
        (tendsto_add_atTop_iff_nat 1).mpr hts
      simp only [Function.iterate_succ_apply'] at hsh
      exact tendsto_nhds_unique hc hsh
    have hq1_eq : q₁ = q := by
      rcases eq_or_lt_of_le hq1_mem.1 with heq | hlt
      · exact heq.symm
      · exact absurd hfix1 (bhPGF_one_lt_self_of_gt_q ν hr hlt (hq1_mem.2.trans_lt hs.2)).ne
    rwa [hq1_eq] at hts

/-- Asymptotic convergence of the Markov Bellman–Harris probability generating function
`ProbabilityTheory.bhPGF ν (nnrealExpMeasure r) T s` to the Galton–Watson extinction probability
`ProbabilityTheory.gwExtinctionProb ν` as `T → ∞` for every supercritical finite-mean offspring
law `ν`, exponential rate `r > 0`, and `s ∈ [0, 1)`. -/
theorem tendsto_bhPGF_nnrealExpMeasure_atTop (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun T : ℝ≥0 ↦ bhPGF ν (nnrealExpMeasure r) T s) atTop
      (𝓝 (gwExtinctionProb ν)) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
  have hfloor : Tendsto (fun T : ℝ≥0 ↦ ⌊(T : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hnat : Tendsto (fun T : ℝ≥0 ↦ bhPGF ν (nnrealExpMeasure r) (⌊(T : ℝ)⌋₊ : ℝ≥0) s)
      atTop (𝓝 (gwExtinctionProb ν)) := by
    have hcomp := (tendsto_iterate_bhPGF_one ν hr hs).comp hfloor
    refine hcomp.congr fun T ↦ ?_
    exact (bhPGF_nnrealExpMeasure_natCast_eq_iterate ν hr ⌊(T : ℝ)⌋₊ hs_abs).symm
  rcases le_total s (gwExtinctionProb ν) with hsq | hqs
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hnat tendsto_const_nhds
      (fun T ↦ monotone_bhPGF_nnrealExpMeasure_of_le_q ν hr hs.1 hsq
        (Nat.floor_le T.coe_nonneg))
      (fun T ↦ ?_)
    calc bhPGF ν (nnrealExpMeasure r) T s
        ≤ bhPGF ν (nnrealExpMeasure r) T (gwExtinctionProb ν) :=
          monotoneOn_bhPGF_Icc ν (nnrealExpMeasure r) T ⟨hs.1, hs.2.le⟩
            (gwExtinctionProb_mem_Icc ν) hsq
      _ = gwExtinctionProb ν := bhPGF_nnrealExpMeasure_gwExtinctionProb ν hr T
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnat
      (fun T ↦ ?_)
      (fun T ↦ antitone_bhPGF_nnrealExpMeasure_of_ge_q ν hr hqs hs.2
        (Nat.floor_le T.coe_nonneg))
    calc gwExtinctionProb ν
        = bhPGF ν (nnrealExpMeasure r) T (gwExtinctionProb ν) :=
          (bhPGF_nnrealExpMeasure_gwExtinctionProb ν hr T).symm
      _ ≤ bhPGF ν (nnrealExpMeasure r) T s :=
          monotoneOn_bhPGF_Icc ν (nnrealExpMeasure r) T
            (gwExtinctionProb_mem_Icc ν) ⟨hs.1, hs.2.le⟩ hqs

/-- Supercritical asymptotic stabilization of the ancestral reproductive rate bias
(`II.tex:187`): for any supercritical finite-mean offspring law `ν`,
exponential rate `r > 0`, fixed lag `u : ℝ≥0`, and family size `ℓ : ℕ`,
`bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ → 1` as `T → ∞`. -/
theorem tendsto_bhRateBias_nnrealExpMeasure_atTop (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {r : ℝ} (hr : 0 < r) (u : ℝ≥0) (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦ bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ) atTop (𝓝 1) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let μ := nnrealExpMeasure r
  let q := gwExtinctionProb ν
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hq1 : q < 1 := gwExtinctionProb_lt_one_of_isSupercriticalOffspring ν
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hFT0_le : ∀ T : ℝ≥0, bhPGF ν μ T 0 ≤ q := fun T ↦ by
    calc bhPGF ν μ T 0
        ≤ bhPGF ν μ T q := monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ hq_mem hq_mem.1
      _ = q := bhPGF_nnrealExpMeasure_gwExtinctionProb ν hr T
  have hden_ge : ∀ T : ℝ≥0, 1 - q ≤ 1 - bhPGF ν μ T 0 := fun T ↦ by linarith [hFT0_le T]
  have hden_pos : ∀ T : ℝ≥0, 0 < 1 - bhPGF ν μ T 0 := fun T ↦ lt_of_lt_of_le h1q (hden_ge T)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_g : ContinuousOn (fun s : ℝ ↦ (bhPGF ν μ u s) ^ (ℓ - 1)) (Icc 0 1) :=
    ((continuousOn_bhPGF_Icc ν μ u).mono (Icc_subset_Icc (by norm_num) le_rfl)).pow (ℓ - 1)
  have hg1 : (bhPGF ν μ u 1) ^ (ℓ - 1) = 1 := by simp [bhPGF_one_arg ν μ u]
  have hnear1 := (Metric.continuousWithinAt_iff.mp (hcont_g 1 ⟨zero_le_one, le_rfl⟩))
    (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := hnear1
  let s₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs₀1 : s₀ < 1 := max_lt (by norm_num) (by linarith)
  have htail_le : ∀ s ∈ Ico s₀ 1, 1 - (bhPGF ν μ u s) ^ (ℓ - 1) ≤ ε / 2 := fun s hs ↦ by
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀0.le.trans hs.1, hs.2.le⟩
    have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
      have hge : 1 - δ / 2 ≤ s₀ := le_max_right _ _
      linarith [hs.1]
    have hgd := hball hs_mem hdist
    rw [hg1, Real.dist_eq, abs_sub_comm] at hgd
    exact (le_abs_self _).trans hgd.le
  have hlim_s₀ := tendsto_bhPGF_nnrealExpMeasure_atTop ν hr ⟨hs₀0.le, hs₀1⟩
  have hlim_0 := tendsto_bhPGF_nnrealExpMeasure_atTop ν hr ⟨le_rfl, zero_lt_one⟩
  have hlim_diff : Tendsto (fun T : ℝ≥0 ↦ (1 - q)⁻¹ * (bhPGF ν μ T s₀ - bhPGF ν μ T 0))
      atTop (𝓝 0) := by
    simpa [q] using tendsto_const_nhds.mul (hlim_s₀.sub hlim_0)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_diff) (ε / 2) (half_pos hε)
  refine ⟨max u T₁, fun T hT ↦ ?_⟩
  have huT : u ≤ T := (le_max_left u T₁).trans hT
  have hT1_le : T₁ ≤ T := (le_max_right u T₁).trans hT
  have hbias_le : bhRateBias ν μ (T - u) T ℓ ≤ 1 :=
    bhRateBias_le_one ν μ (T - u) T ℓ (lt_of_le_of_lt (hFT0_le T) hq1)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hbias_le), neg_sub]
  have hsub_u : T - (T - u) = u := tsub_tsub_cancel_of_le huT
  have hi_tot : IntegrableOn (deriv (bhPGF ν μ T)) (Ioo 0 1) := integrableOn_deriv_bhPGF_Ioo ν μ T
  have hi_prod : IntegrableOn (fun s ↦ (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s)
      (Ioo 0 1) := by
    refine integrableOn_mul_deriv_bhPGF_Ioo ν μ T (C := 1)
      (((measurable_uncurry_bhPGF ν μ).comp (measurable_const.prodMk measurable_id)).pow_const
        (ℓ - 1)) fun s hs ↦ ?_
    have hmem := bhPGF_mem_Icc ν μ u (Ioo_subset_Icc_self hs)
    rw [abs_of_nonneg (pow_nonneg hmem.1 _)]
    exact pow_le_one₀ hmem.1 hmem.2
  have hdiff_int : 1 - bhRateBias ν μ (T - u) T ℓ =
      (1 - bhPGF ν μ T 0)⁻¹ *
        ∫ s in Ioo (0 : ℝ) 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s := by
    have hne : 1 - bhPGF ν μ T 0 ≠ 0 := (hden_pos T).ne'
    have h1_factor : 1 - (1 - bhPGF ν μ T 0)⁻¹ *
          ∫ s in Ioo (0 : ℝ) 1, (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s =
        (1 - bhPGF ν μ T 0)⁻¹ * ((1 - bhPGF ν μ T 0) -
          ∫ s in Ioo (0 : ℝ) 1, (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s) := by
      field_simp [hne]
    rw [bhRateBias_def, hsub_u, h1_factor, ← integral_deriv_bhPGF_Ioo ν μ T,
      ← integral_sub hi_tot hi_prod]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hpart : Ioo (0 : ℝ) 1 = Ioo 0 s₀ ∪ Ico s₀ 1 :=
    (Ioo_union_Ico_eq_Ioo hs₀0 hs₀1.le).symm
  have hi_sub : IntegrableOn
      (fun s ↦ (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) (Ioo 0 1) := by
    have hcon : (fun s ↦ (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) =
        fun s ↦ deriv (bhPGF ν μ T) s - (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s :=
      funext fun s ↦ by ring
    rw [hcon]; exact hi_tot.sub hi_prod
  have hdisj : Disjoint (Ioo (0 : ℝ) s₀) (Ico s₀ 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsplit : ∫ s in Ioo (0 : ℝ) 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s =
      (∫ s in Ioo (0 : ℝ) s₀, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) +
        (∫ s in Ico s₀ 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) := by
    rw [hpart]
    exact setIntegral_union hdisj measurableSet_Ico
      (hi_sub.mono_set (hpart ▸ subset_union_left))
      (hi_sub.mono_set (hpart ▸ subset_union_right))
  have hleft_le : (∫ s in Ioo (0 : ℝ) s₀,
      (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
      bhPGF ν μ T s₀ - bhPGF ν μ T 0 := by
    have hmono_l : (∫ s in Ioo (0 : ℝ) s₀,
        (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
        ∫ s in Ioo (0 : ℝ) s₀, deriv (bhPGF ν μ T) s := by
      refine setIntegral_mono_on (hi_sub.mono_set (hpart ▸ subset_union_left))
        (hi_tot.mono_set (hpart ▸ subset_union_left)) measurableSet_Ioo fun s hs ↦ ?_
      have hmem := bhPGF_mem_Icc ν μ u ⟨hs.1.le, (hs.2.trans hs₀1).le⟩
      exact mul_le_of_le_one_left (deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2.trans hs₀1⟩)
        (sub_le_self 1 (pow_nonneg hmem.1 _))
    refine hmono_l.trans_eq ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs₀0.le]
    have hdiff_s₀ : ∀ x ∈ uIcc (0 : ℝ) s₀,
        HasDerivAt (bhPGF ν μ T) (deriv (bhPGF ν μ T) x) x := fun x hx ↦ by
      rw [uIcc_of_le hs₀0.le] at hx
      have hx_nhds : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.trans_lt hs₀1⟩
      exact ((analyticOnNhd_bhPGF ν μ T x hx_nhds).differentiableAt).hasDerivAt
    have hi_ioc : IntegrableOn (deriv (bhPGF ν μ T)) (Ioc 0 s₀) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hi_tot.mono_set (hpart ▸ subset_union_left)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_s₀
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀0.le).mpr hi_ioc)
  have hright_le : (∫ s in Ico s₀ 1,
      (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
      (ε / 2) * (1 - bhPGF ν μ T 0) := by
    have hmono_r : (∫ s in Ico s₀ 1,
        (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
        ∫ s in Ico s₀ 1, (ε / 2) * deriv (bhPGF ν μ T) s := by
      refine setIntegral_mono_on (hi_sub.mono_set (hpart ▸ subset_union_right))
        ((hi_tot.mono_set (hpart ▸ subset_union_right)).const_mul (ε / 2))
        measurableSet_Ico fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right (htail_le s hs)
        (deriv_bhPGF_nonneg ν μ T ⟨hs₀0.le.trans hs.1, hs.2⟩)
    have hsub_tot : (∫ s in Ico s₀ 1, deriv (bhPGF ν μ T) s) ≤
        ∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ T) s := by
      refine setIntegral_mono_set hi_tot ?_ (Eventually.of_forall (hpart ▸ subset_union_right))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2⟩
    rw [integral_const_mul] at hmono_r
    refine hmono_r.trans ((mul_le_mul_of_nonneg_left hsub_tot (half_pos hε).le).trans_eq ?_)
    rw [integral_deriv_bhPGF_Ioo]
  have hterm1 : (1 - bhPGF ν μ T 0)⁻¹ * (bhPGF ν μ T s₀ - bhPGF ν μ T 0) < ε / 2 := by
    have hinv_le : (1 - bhPGF ν μ T 0)⁻¹ ≤ (1 - q)⁻¹ :=
      inv_anti₀ h1q (hden_ge T)
    have hdiff_nn : 0 ≤ bhPGF ν μ T s₀ - bhPGF ν μ T 0 :=
      sub_nonneg.mpr (monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ ⟨hs₀0.le, hs₀1.le⟩ hs₀0.le)
    have hT1_d := hT₁ T hT1_le
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h1q.le) hdiff_nn)] at hT1_d
    exact (mul_le_mul_of_nonneg_right hinv_le hdiff_nn).trans_lt hT1_d
  have hterm2 : (1 - bhPGF ν μ T 0)⁻¹ * ((ε / 2) * (1 - bhPGF ν μ T 0)) = ε / 2 := by
    have hne : 1 - bhPGF ν μ T 0 ≠ 0 := (hden_pos T).ne'
    field_simp [hne]
  rw [hdiff_int, hsplit]
  calc (1 - bhPGF ν μ T 0)⁻¹ *
        ((∫ s in Ioo (0 : ℝ) s₀, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) +
          (∫ s in Ico s₀ 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s))
      ≤ (1 - bhPGF ν μ T 0)⁻¹ *
          ((bhPGF ν μ T s₀ - bhPGF ν μ T 0) + (ε / 2) * (1 - bhPGF ν μ T 0)) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft_le hright_le) (inv_nonneg.mpr (hden_pos T).le)
    _ = (1 - bhPGF ν μ T 0)⁻¹ * (bhPGF ν μ T s₀ - bhPGF ν μ T 0) +
          (1 - bhPGF ν μ T 0)⁻¹ * ((ε / 2) * (1 - bhPGF ν μ T 0)) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2.le
    _ = ε := add_halves ε

/-- Supercritical binary Markov specialization of
`Papers.arxiv_2309_05998.tendsto_bhRateBias_nnrealExpMeasure_atTop`: for
`ν = binaryOffspringMeasure p₀ p₁ p₂` with `0 ≤ p₀`, `0 ≤ p₁`, `p₀ < p₂`, `p₀ + p₁ + p₂ = 1`, and
`0 < r`, `bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ → 1` as `T → ∞`. -/
theorem tendsto_bhRateBias_binaryOffspringMeasure_nnrealExpMeasure_atTop {p₀ p₁ p₂ r : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hlt : p₀ < p₂) (hsum : p₀ + p₁ + p₂ = 1) (hr : 0 < r)
    (u : ℝ≥0) (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦
      bhRateBias (binaryOffspringMeasure p₀ p₁ p₂) (nnrealExpMeasure r) (T - u) T ℓ)
      atTop (𝓝 1) := by
  have : IsSupercriticalOffspring (binaryOffspringMeasure p₀ p₁ p₂) :=
    isSupercriticalOffspring_binaryOffspringMeasure hp₀ hp₁ (hp₀.trans_lt hlt).le hsum
      (by linarith)
  exact tendsto_bhRateBias_nnrealExpMeasure_atTop _ hr u ℓ

end SupercriticalStabilization

/-! ### 2. Genuine-carrier counterexamples for compiled TeX errata -/

section ErrataCounterexamples

/-- Genuine Bellman–Harris counterexample to the denominator `1 - F_t(0)` written in
`II.tex:183` (which should be `1 - F_T(0)`):
for `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `t = 0`, and `T = 1`,
`1 - bhPGF ν μ 0 0 = 1 ≠ 3 / 4 = 1 - bhPGF ν μ 1 0`, so dividing `F_T'(s)` by `1 - F_t(0)`
gives total integral `3 / 4 ≠ 1`. -/
theorem rateBias_density_denom_ne_counterexample :
    let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let μ : Measure ℝ≥0 := Measure.dirac 1
    IsSupercriticalOffspring ν ∧ IsProbabilityMeasure μ ∧
      bhPGF ν μ 1 0 < 1 ∧
      1 - bhPGF ν μ 0 0 = 1 ∧ 1 - bhPGF ν μ 1 0 = 3 / 4 ∧
      1 - bhPGF ν μ 0 0 ≠ 1 - bhPGF ν μ 1 0 ∧
      (∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ 1) s / (1 - bhPGF ν μ 0 0)) = 3 / 4 := by
  dsimp only
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 := Measure.dirac 1
  have hν_sup : IsSupercriticalOffspring ν :=
    isSupercriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)
  have hμ0 : μ {0} = 0 := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
  have h00 : bhPGF ν μ 0 0 = 0 :=
    bhPGF_zero_of_null_zero ν μ hμ0 (by norm_num)
  have h10 : bhPGF ν μ 1 0 = 1 / 4 := by
    rw [← Nat.cast_one, bhPGF_dirac_one_natCast ν 1 (by norm_num), Function.iterate_one,
      pgf_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hden0 : 1 - bhPGF ν μ 0 0 = 1 := by rw [h00]; norm_num
  have hden1 : 1 - bhPGF ν μ 1 0 = 3 / 4 := by rw [h10]; norm_num
  have hne : 1 - bhPGF ν μ 0 0 ≠ 1 - bhPGF ν μ 1 0 := by rw [hden0, hden1]; norm_num
  have hint : (∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ 1) s / (1 - bhPGF ν μ 0 0)) = 3 / 4 := by
    simp_rw [hden0, div_one]
    rw [integral_deriv_bhPGF_Ioo, h10]
    norm_num
  exact ⟨hν_sup, inferInstance, by rw [h10]; norm_num, hden0, hden1, hne, hint⟩

/-- Genuine Bellman–Harris counterexample to the non-strict renewal boundary `τ_{j+1} ≥ T` in
`II.tex:257, 292, 304, 328, 348` and the reversed inequality
`τ_1 ≤ T` in `II.tex:312`:
at `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, and `T = 1`, the i.i.d.
renewal sequence satisfies `τ_1 = 1` almost surely, so `{ξ | τ_1(ξ) ≤ 1}` and `{ξ | 1 ≤ τ_1(ξ)}`
both have product probability `1`, the `j = 0` renewal slice
`bhRenewalSlice 1 0 = {ξ | 1 < τ_1(ξ)}` has mass `0` matching
`bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 0} = 0`,
and the `j = 1` renewal slice `bhRenewalSlice 1 1 = {ξ | τ_1(ξ) ≤ 1 < τ_2(ξ)}` has mass `1`. -/
theorem dirac_one_renewal_boundary_counterexample :
    let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let μ : Measure ℝ≥0 := Measure.dirac 1
    let Pμ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ
    Pμ {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1} = 1 ∧
      Pμ {ξ | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ} = 1 ∧
      Pμ (bhRenewalSlice 1 0) = 0 ∧
      Pμ (bhRenewalSlice 1 1) = 1 ∧
      bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 0} = 0 ∧
      bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1} =
        ENNReal.ofReal (3 / 4) := by
  dsimp only
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 := Measure.dirac 1
  let Pμ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hae_one : ∀ᵐ ξ ∂Pμ, ξ = fun _ : ℕ ↦ (1 : ℝ≥0) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ by
      rw [ae_iff, show {ξ : ℕ → ℝ≥0 | ¬ ξ k = 1} = (fun ξ : ℕ → ℝ≥0 ↦ ξ k) ⁻¹' ({1}ᶜ) from rfl,
        ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton (1 : ℝ≥0)).compl,
        Measure.infinitePi_map_eval]
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ≥0)).compl]] with ξ hξ
    exact funext hξ
  have hle1 : Pμ {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1} = 1 := by
    have hm : MeasurableSet
        {ξ : ℕ → ℝ≥0 | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1} :=
      measurableSet_le
        (TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) 1)
        measurable_const
    have hcompl :
        Pμ {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1}ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_one] with ξ hξ
      subst hξ
      simp [TauCeti.Probability.arrival_def]
    rw [← prob_compl_eq_zero_iff hm]
    exact hcompl
  have hge1 : Pμ {ξ | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ} = 1 := by
    have hm : MeasurableSet
        {ξ : ℕ → ℝ≥0 | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ} :=
      measurableSet_le measurable_const
        (TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) 1)
    have hcompl :
        Pμ {ξ | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ}ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_one] with ξ hξ
      subst hξ
      simp [TauCeti.Probability.arrival_def]
    rw [← prob_compl_eq_zero_iff hm]
    exact hcompl
  have hslice0 : Pμ (bhRenewalSlice 1 0) = 0 := by
    rw [infinitePi_bhRenewalSlice_zero]
    simp [μ, Measure.dirac_apply' _ measurableSet_Ioi]
  have hslice1 : Pμ (bhRenewalSlice 1 1) = 1 := by
    have hcompl : Pμ (bhRenewalSlice 1 1)ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_one] with ξ hξ
      subst hξ
      simp only [Set.mem_compl_iff, mem_bhRenewalSlice_iff, TauCeti.Probability.arrival_def]
      norm_num
    rw [← prob_compl_eq_zero_iff (measurableSet_bhRenewalSlice 1 1)]
    exact hcompl
  have hlen0 : bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 0} = 0 := by
    have hae := ae_length_bhUnifPicked_dirac_one ν 1
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    rintro ω ⟨hpos, hlen⟩ himp
    have h1 := himp (by simpa using hpos)
    simp at h1
    omega
  have hlen1 : bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1} =
      ENNReal.ofReal (3 / 4) := by
    have hcongr : {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) |
        0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1} =ᵐ[bhUnifMeasure ν μ]
        {ω | 0 < bhPopSize ω.1 1} := by
      rw [ae_eq_set]
      have hae := ae_length_bhUnifPicked_dirac_one ν 1
      refine ⟨measure_mono_null (by rintro ω ⟨⟨hpos, _⟩, hn⟩ _; exact hn hpos) (ae_iff.mp hae),
        measure_mono_null
          (by rintro ω ⟨hpos, hn⟩ himp; exact hn ⟨hpos, by simpa using himp (by simpa using hpos)⟩)
          (ae_iff.mp hae)⟩
    rw [measure_congr hcongr, bhUnifMeasure_pos_eq]
    have h10 : bhPGF ν μ 1 0 = 1 / 4 := by
      rw [← Nat.cast_one, bhPGF_dirac_one_natCast ν 1 (by norm_num), Function.iterate_one,
        pgf_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
      norm_num
    rw [h10]
    norm_num
  exact ⟨hle1, hge1, hslice0, hslice1, hlen0, hlen1⟩

end ErrataCounterexamples

end Papers.arxiv_2309_05998
