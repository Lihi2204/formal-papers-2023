module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2307_10099.BayesianHistogram
public import Papers.arxiv_2307_10099.ConcentrationBounds
public import Papers.arxiv_2307_10099.DyadicPartitions
public import Papers.arxiv_2307_10099.UnitCube
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Posterior Contraction Around the Posterior Mean Histogram

This module formalizes posterior contraction around the posterior mean histogram $\bar{P}_n$ in
$W_v$-Wasserstein distance for the Bayesian histogram model of Jacobs, Patel, Bhattacharya, and
Pati (`arXiv:2307.10099v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_10099.C1Min`, `Papers.arxiv_2307_10099.C2Min`,
  `Papers.arxiv_2307_10099.C3Min`, `Papers.arxiv_2307_10099.tauThreshold`: exact lower bounds
  for the constants $C_1, C_2, C_3$ and rate threshold sequence $\tau_n(d, v)$.
- `Papers.arxiv_2307_10099.gridIdxBnEquiv`, `Papers.arxiv_2307_10099.dyadicSubIndicesBn`:
  dyadic sub-index sets $I_{S, k, n}$ on `GridIdx d (bnSeq k n)`.
- `Papers.arxiv_2307_10099.KnSeq_le_C2Min_mul_log`,
  `Papers.arxiv_2307_10099.closeInParamHelper`,
  `Papers.arxiv_2307_10099.closeInParamHelper_literal_counterexample`: sharp repaired
  multiresolution aggregation bound ($n = 1 \lor 2^d \le n^2$ when $d = 2v$) together with an
  exact counterexample to the literal $n \in \mathbb{N}$ claim at $d = 4, v = 2, n = 2, \gamma = 2$.
- `Papers.arxiv_2307_10099.eq_B19_step_counterexample`: concrete counterexample on
  `dirichletMeasure` disproving the reversed scaling step in the appendix probability bound.
- `Papers.arxiv_2307_10099.psiMap_apply_dyadicCell`,
  `Papers.arxiv_2307_10099.wasserstein_psiMap_le_dyadic_weights`: dyadic-weight Wasserstein
  upper bound for $\psi_{b_n}$.
- `Papers.arxiv_2307_10099.measurable_posterior_ball_prob`,
  `Papers.arxiv_2307_10099.posterior_contraction_central_deterministic_bound`,
  `Papers.arxiv_2307_10099.contractionAroundCentralEstimatorDwasser_pointwise`,
  `Papers.arxiv_2307_10099.contractionAroundCentralEstimatorDwasser_of_pos`,
  `Papers.arxiv_2307_10099.contractionAroundCentralEstimatorDwasser_ae`,
  `Papers.arxiv_2307_10099.contractionAroundCentralEstimatorDwasser`: uniform contraction bound
  and almost-sure and $L^1$ posterior contraction around $\bar{P}_n$ with the exact constants
  $C_4, C_5, C_6$.

## Source correspondence

- Lemma 2 (`\label{closeInParamHelper}`, `appendix.tex`, lines 168–207):
  `C1Min`, `C2Min`, `C3Min`, `KnSeq_le_C2Min_mul_log`, `closeInParamHelper`,
  `closeInParamHelper_literal_counterexample`.
- Equation (B.17) (`\label{temporaryUpper}`, `appendix.tex`, lines 218–230):
  `psiMap_apply_dyadicCell`, `wasserstein_psiMap_le_dyadic_weights`.
- Equation (B.18) (`\label{settingUpTheUnionBound}`, `appendix.tex`, lines 245–257):
  `eq_B19_step_counterexample`.
- Theorem 2 (`\label{contractionAroundCentralEstimatorDwasser}`, `4ddim_bayes_hist.tex`,
  lines 121–150; `appendix.tex`, lines 210–314, Eq. (B.26) `\label{ultimate}`):
  `tauThreshold`, `measurable_posterior_ball_prob`,
  `posterior_contraction_central_deterministic_bound`,
  `contractionAroundCentralEstimatorDwasser_pointwise`,
  `contractionAroundCentralEstimatorDwasser_of_pos`,
  `contractionAroundCentralEstimatorDwasser_ae`,
  `contractionAroundCentralEstimatorDwasser`.

## Formalization notes

1. In Lemma 2 (`appendix.tex`, lines 168–207), the bound $K_n \le \frac{2}{d \log 2} \log n$ in
   the critical regime $d = 2v$ fails for $1 < n < 2^{d/2}$
   (`closeInParamHelper_literal_counterexample`). The sharp repaired bound holds under
   $n = 1 \lor 2^d \le n^2$ (`closeInParamHelper`).
2. In Equation (B.18) (`\label{settingUpTheUnionBound}`, `appendix.tex`, lines 252–256), factoring
   $2^{-(k-1)v} = 2^v \cdot 2^{-kv}$ multiplies the RHS threshold by $2^{-v}$ rather than $2^v$,
   reversing the event inclusion (`eq_B19_step_counterexample`). Theorem 2 itself holds verbatim
   with the original constants $C_4, C_5, C_6$ by absorbing the factor $2^{-(v+1)}$ into an
   intermediate exponent $\gamma' = (1 + \gamma)/2 < \gamma$.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Constants $C_1, C_2, C_3$ and rate threshold sequence $\tau_n(d, v)$ -/

/-- Minimum constant $C_1(d, v) = 2^{d/2 - v} / (1 - 2^{d/2 - v})$ for the subcritical regime
$d < 2v$. -/
def C1Min (d : ℕ) (v : ℝ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 2 - v) / (1 - (2 : ℝ) ^ ((d : ℝ) / 2 - v))

/-- Unapplied definition of `C1Min`. -/
theorem C1Min_def : C1Min = fun (d : ℕ) (v : ℝ) ↦
    (2 : ℝ) ^ ((d : ℝ) / 2 - v) / (1 - (2 : ℝ) ^ ((d : ℝ) / 2 - v)) := by rfl

/-- Applied formula for `C1Min`. -/
@[simp] theorem C1Min_apply (d : ℕ) (v : ℝ) :
    C1Min d v = (2 : ℝ) ^ ((d : ℝ) / 2 - v) / (1 - (2 : ℝ) ^ ((d : ℝ) / 2 - v)) := by rfl

/-- Positivity of `C1Min d v` when $d < 2v$. -/
theorem C1Min_pos {d : ℕ} {v : ℝ} (h : (d : ℝ) < 2 * v) : 0 < C1Min d v :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

/-- Minimum constant $C_2(d) = 2 / (d \log 2)$ for the critical regime $d = 2v$. -/
def C2Min (d : ℕ) : ℝ := 2 / ((d : ℝ) * Real.log 2)

/-- Unapplied definition of `C2Min`. -/
theorem C2Min_def : C2Min = fun (d : ℕ) ↦ 2 / ((d : ℝ) * Real.log 2) := by rfl

/-- Applied formula for `C2Min`. -/
@[simp] theorem C2Min_apply (d : ℕ) : C2Min d = 2 / ((d : ℝ) * Real.log 2) := by rfl

/-- Positivity of `C2Min d` when $d \ge 1$. -/
theorem C2Min_pos {d : ℕ} (hd : 1 ≤ d) : 0 < C2Min d :=
  div_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hd) (Real.log_pos (by norm_num)))

/-- Minimum constant $C_3(d, v) = 2^{2(d/2 - v)} / (2^{d/2 - v} - 1)$ for the supercritical regime
$2v < d$. -/
def C3Min (d : ℕ) (v : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * ((d : ℝ) / 2 - v)) / ((2 : ℝ) ^ ((d : ℝ) / 2 - v) - 1)

/-- Unapplied definition of `C3Min`. -/
theorem C3Min_def : C3Min = fun (d : ℕ) (v : ℝ) ↦
    (2 : ℝ) ^ (2 * ((d : ℝ) / 2 - v)) / ((2 : ℝ) ^ ((d : ℝ) / 2 - v) - 1) := by rfl

/-- Applied formula for `C3Min`. -/
@[simp] theorem C3Min_apply (d : ℕ) (v : ℝ) :
    C3Min d v = (2 : ℝ) ^ (2 * ((d : ℝ) / 2 - v)) / ((2 : ℝ) ^ ((d : ℝ) / 2 - v) - 1) := by rfl

/-- Positivity of `C3Min d v` when $2v < d$. -/
theorem C3Min_pos {d : ℕ} {v : ℝ} (h : 2 * v < (d : ℝ)) : 0 < C3Min d v :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith)))

/-- Rate threshold sequence $\tau_n(d, v)$ for posterior contraction around the posterior mean
histogram. -/
def tauThreshold (d : ℕ) (v γ C₄ C₅ C₆ : ℝ) (n : ℕ) : ℝ :=
  if (d : ℝ) < 2 * v then C₄ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ (γ / v)
  else if (d : ℝ) = 2 * v then C₅ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ ((1 + γ) / v)
  else C₆ * (n : ℝ) ^ (-(1 / (d : ℝ))) * Real.log (n : ℝ) ^ (γ / v)

/-- Unapplied definition of `tauThreshold`. -/
theorem tauThreshold_def (d : ℕ) (v γ C₄ C₅ C₆ : ℝ) :
    tauThreshold d v γ C₄ C₅ C₆ = fun n : ℕ ↦
      if (d : ℝ) < 2 * v then C₄ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ (γ / v)
      else if (d : ℝ) = 2 * v then
        C₅ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ ((1 + γ) / v)
      else C₆ * (n : ℝ) ^ (-(1 / (d : ℝ))) * Real.log (n : ℝ) ^ (γ / v) := by rfl

/-- Applied formula for `tauThreshold`. -/
@[simp] theorem tauThreshold_apply (d : ℕ) (v γ C₄ C₅ C₆ : ℝ) (n : ℕ) :
    tauThreshold d v γ C₄ C₅ C₆ n =
      if (d : ℝ) < 2 * v then C₄ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ (γ / v)
      else if (d : ℝ) = 2 * v then
        C₅ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ ((1 + γ) / v)
      else C₆ * (n : ℝ) ^ (-(1 / (d : ℝ))) * Real.log (n : ℝ) ^ (γ / v) := by rfl

/-- Value of `tauThreshold` when $d < 2v$. -/
theorem tauThreshold_of_lt {d : ℕ} {v γ C₄ C₅ C₆ : ℝ} (h : (d : ℝ) < 2 * v) (n : ℕ) :
    tauThreshold d v γ C₄ C₅ C₆ n =
      C₄ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ (γ / v) := by
  rw [tauThreshold_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Value of `tauThreshold` when $d = 2v$. -/
theorem tauThreshold_of_eq {d : ℕ} {v γ C₄ C₅ C₆ : ℝ} (h : (d : ℝ) = 2 * v) (n : ℕ) :
    tauThreshold d v γ C₄ C₅ C₆ n =
      C₅ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ ((1 + γ) / v) := by
  rw [tauThreshold_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd h hlt.ne),
    ite_eq_left_iff.mpr (fun hne ↦ absurd h hne)]

/-- Value of `tauThreshold` when $2v < d$. -/
theorem tauThreshold_of_gt {d : ℕ} {v γ C₄ C₅ C₆ : ℝ} (h : 2 * v < (d : ℝ)) (n : ℕ) :
    tauThreshold d v γ C₄ C₅ C₆ n =
      C₆ * (n : ℝ) ^ (-(1 / (d : ℝ))) * Real.log (n : ℝ) ^ (γ / v) := by
  rw [tauThreshold_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd h (not_lt.mpr hlt.le)),
    ite_eq_right_iff.mpr (fun heq ↦ absurd heq h.ne')]

/-- Positivity of `tauThreshold` for $n \ge 2$ whenever the active constant is positive. -/
theorem tauThreshold_pos {d : ℕ} {v γ C₄ C₅ C₆ : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hC₄ : (d : ℝ) < 2 * v → 0 < C₄) (hC₅ : (d : ℝ) = 2 * v → 0 < C₅)
    (hC₆ : 2 * v < (d : ℝ) → 0 < C₆) :
    0 < tauThreshold d v γ C₄ C₅ C₆ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rcases lt_trichotomy (d : ℝ) (2 * v) with h | h | h
  · rw [tauThreshold_of_lt h]
    exact mul_pos (mul_pos (hC₄ h) (Real.rpow_pos_of_pos hn_pos _)) (Real.rpow_pos_of_pos hlog _)
  · rw [tauThreshold_of_eq h]
    exact mul_pos (mul_pos (hC₅ h) (Real.rpow_pos_of_pos hn_pos _)) (Real.rpow_pos_of_pos hlog _)
  · rw [tauThreshold_of_gt h]
    exact mul_pos (mul_pos (hC₆ h) (Real.rpow_pos_of_pos hn_pos _)) (Real.rpow_pos_of_pos hlog _)

/-! ### 2. Dyadic sub-index sets on `GridIdx d (bnSeq k n)` -/

/-- Canonical equivalence identifying `GridIdx d (bnSeq k n)` with `GridIdx d (2 ^ KnSeq k n)`. -/
def gridIdxBnEquiv (d : ℕ) (k : ℕ → ℝ) (n : ℕ) :
    GridIdx d (bnSeq k n) ≃ GridIdx d (2 ^ KnSeq k n) :=
  Equiv.piCongrRight fun _ ↦ (Fin.castOrderIso (bnSeq_apply k n)).toEquiv

/-- Natural-number coordinates are preserved by `gridIdxBnEquiv`. -/
@[simp] theorem coe_gridIdxBnEquiv_apply (d : ℕ) (k : ℕ → ℝ) (n : ℕ)
    (j : GridIdx d (bnSeq k n)) (m : Fin d) :
    (gridIdxBnEquiv d k n j m : ℕ) = (j m : ℕ) := by rfl

/-- Natural-number coordinates are preserved by `(gridIdxBnEquiv d k n).symm`. -/
@[simp] theorem coe_gridIdxBnEquiv_symm_apply (d : ℕ) (k : ℕ → ℝ) (n : ℕ)
    (j : GridIdx d (2 ^ KnSeq k n)) (m : Fin d) :
    ((gridIdxBnEquiv d k n).symm j m : ℕ) = (j m : ℕ) := by rfl

/-- Grid cells at resolution `bnSeq k n` coincide with level-`KnSeq k n` dyadic cells. -/
theorem gridCell_bnSeq_eq_dyadicCell (d : ℕ) (p : ℝ≥0∞) (k : ℕ → ℝ) (n : ℕ)
    (j : GridIdx d (bnSeq k n)) :
    gridCell d p (bnSeq k n) j = dyadicCell d p (KnSeq k n) (gridIdxBnEquiv d k n j) := by
  have hbn : (bnSeq k n : ℝ) = (2 : ℝ) ^ KnSeq k n := by rw [bnSeq_apply]; norm_cast
  ext x
  rw [mem_gridCell_iff, mem_dyadicCell_iff]
  refine forall_congr' fun m ↦ ?_
  rw [coe_gridIdxBnEquiv_apply, hbn]

/-- Sub-index set $I_{S, l, n} \subseteq [b_n]^d$ of level-`KnSeq k n` grid indices contained in the
level-`l` dyadic cell indexed by `i`. -/
def dyadicSubIndicesBn (d : ℕ) (k : ℕ → ℝ) (n l : ℕ) (i : GridIdx d (2 ^ l)) :
    Finset (GridIdx d (bnSeq k n)) :=
  Finset.univ.filter fun j ↦ ∀ m : Fin d, (j m : ℕ) / 2 ^ (KnSeq k n - l) = (i m : ℕ)

/-- Unapplied definition of `dyadicSubIndicesBn`. -/
theorem dyadicSubIndicesBn_def (d : ℕ) (k : ℕ → ℝ) (n l : ℕ) :
    dyadicSubIndicesBn d k n l = fun i ↦
      Finset.univ.filter fun j ↦ ∀ m : Fin d, (j m : ℕ) / 2 ^ (KnSeq k n - l) = (i m : ℕ) := by
  rfl

/-- Membership characterization of `dyadicSubIndicesBn`. -/
@[simp] theorem mem_dyadicSubIndicesBn_iff {d : ℕ} {k : ℕ → ℝ} {n l : ℕ} {i : GridIdx d (2 ^ l)}
    {j : GridIdx d (bnSeq k n)} :
    j ∈ dyadicSubIndicesBn d k n l i ↔
      ∀ m : Fin d, (j m : ℕ) / 2 ^ (KnSeq k n - l) = (i m : ℕ) := by
  simp [dyadicSubIndicesBn_def]

/-- For `l ≤ KnSeq k n`, `dyadicSubIndicesBn` matches `dyadicSubIndices` via `gridIdxBnEquiv`. -/
theorem mem_dyadicSubIndicesBn_iff_mem_dyadicSubIndices {d : ℕ} {k : ℕ → ℝ} {n l : ℕ}
    (hl : l ≤ KnSeq k n) {i : GridIdx d (2 ^ l)} {j : GridIdx d (bnSeq k n)} :
    j ∈ dyadicSubIndicesBn d k n l i ↔
      gridIdxBnEquiv d k n j ∈ dyadicSubIndices d l (KnSeq k n) hl i := by
  rw [mem_dyadicSubIndicesBn_iff, mem_dyadicSubIndices_iff]
  exact ⟨fun h ↦ funext fun m ↦ Fin.ext (by simpa [coe_dyadicAncestor_apply] using h m),
    fun h m ↦ by simpa [coe_dyadicAncestor_apply] using congrArg Fin.val (congrFun h m)⟩

/-- For `l ≤ KnSeq k n`, every sub-index finset `dyadicSubIndicesBn d k n l i` is nonempty. -/
theorem dyadicSubIndicesBn_nonempty (d : ℕ) (k : ℕ → ℝ) (n l : ℕ) (hl : l ≤ KnSeq k n)
    (i : GridIdx d (2 ^ l)) : (dyadicSubIndicesBn d k n l i).Nonempty := by
  obtain ⟨j', hj'⟩ := dyadicSubIndices_nonempty d l (KnSeq k n) hl i
  exact ⟨(gridIdxBnEquiv d k n).symm j',
    (mem_dyadicSubIndicesBn_iff_mem_dyadicSubIndices hl).mpr (by simpa using hj')⟩

/-- Distinct coarse indices have pairwise disjoint `dyadicSubIndicesBn` finsets. -/
theorem pairwise_disjoint_dyadicSubIndicesBn (d : ℕ) (k : ℕ → ℝ) (n l : ℕ) :
    Pairwise fun i₁ i₂ : GridIdx d (2 ^ l) ↦
      Disjoint (dyadicSubIndicesBn d k n l i₁) (dyadicSubIndicesBn d k n l i₂) := fun _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ hne <| funext fun m ↦ Fin.ext <|
    (mem_dyadicSubIndicesBn_iff.mp hj₁ m).symm.trans (mem_dyadicSubIndicesBn_iff.mp hj₂ m)

/-- For `l ≤ KnSeq k n`, `{dyadicSubIndicesBn d k n l i}` covers `GridIdx d (bnSeq k n)`. -/
theorem exists_mem_dyadicSubIndicesBn (d : ℕ) (k : ℕ → ℝ) (n l : ℕ) (hl : l ≤ KnSeq k n)
    (j : GridIdx d (bnSeq k n)) :
    ∃ i : GridIdx d (2 ^ l), j ∈ dyadicSubIndicesBn d k n l i :=
  ⟨dyadicAncestor hl (gridIdxBnEquiv d k n j),
    (mem_dyadicSubIndicesBn_iff_mem_dyadicSubIndices hl).mpr (mem_dyadicSubIndices_iff.mpr rfl)⟩

/-! ### 3. Lemma 2 (`closeInParamHelper`): sharp repair and literal counterexample -/

private lemma sum_Icc_one_pow (K : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.Icc 1 K, r ^ k = r * ∑ j ∈ Finset.range K, r ^ j := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, mul_add, pow_succ']

private lemma ceil_le_two_mul_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    (Nat.ceil x : ℝ) ≤ 2 * x := by
  by_cases hx1 : x ≤ 1
  · have hcast : (Nat.ceil x : ℝ) ≤ 1 := by exact_mod_cast Nat.ceil_le.mpr (by simpa using hx1)
    linarith
  · push Not at hx1
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]

/-- Sharp boundary bound $K_n \le \frac{2}{d \log 2} \log n$ when $d = 2v$ and $2^d \le n^2$
(equivalently $n \ge 2^{d/2}$), valid for both even and odd $d \ge 1$. -/
theorem KnSeq_le_C2Min_mul_log {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hdv : (d : ℝ) = 2 * v)
    {n : ℕ} (hn : 2 ^ d ≤ n ^ 2) :
    (KnSeq (knSeq d v) n : ℝ) ≤ C2Min d * Real.log (n : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_sq_ge : (2 : ℝ) ^ d ≤ (n : ℝ) ^ 2 := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by
    by_contra hle; push Not at hle
    have hn0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
    rw [hn0, zero_pow (by norm_num)] at hn_sq_ge
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
  have hk_eq : knSeq d v n = (n : ℝ) ^ (1 / (d : ℝ)) := by
    rw [knSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hdv.le h), ← hdv]
  have hlog_k : Real.logb 2 (knSeq d v n) = (1 / (d : ℝ)) * Real.logb 2 (n : ℝ) := by
    rw [hk_eq, Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
  have hd_le_two_log : (d : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn_sq_ge
  have hhalf : (1 / 2 : ℝ) ≤ Real.logb 2 (knSeq d v n) := by
    rw [hlog_k, one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hd_pos]; linarith
  calc
    (KnSeq (knSeq d v) n : ℝ) ≤ 2 * Real.logb 2 (knSeq d v n) := by
      rw [KnSeq_apply]; exact ceil_le_two_mul_of_half_le hhalf
    _ = C2Min d * Real.log (n : ℝ) := by rw [hlog_k, Real.logb, C2Min_apply]; ring

/-- Weighted dyadic $\ell^1$ aggregation bound for histogram simplex weights: holds unconditionally
for all $n \ge 1$ when $d \ne 2v$, and under the sharp condition $n = 1 \lor 2^d \le n^2$
(equivalently $n = 1$ or $n \ge 2^{d/2}$) when $d = 2v$. -/
theorem closeInParamHelper
    {d : ℕ} (hd : 1 ≤ d) {v γ C₁ C₂ C₃ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    {n : ℕ} (hn : 1 ≤ n)
    (hC₁ : C1Min d v ≤ C₁) (hC₂ : C2Min d ≤ C₂) (hC₃ : C3Min d v ≤ C₃)
    (hn_crit : (d : ℝ) = 2 * v → n = 1 ∨ 2 ^ d ≤ n ^ 2)
    {α : GridIdx d (bnSeq (knSeq d v) n) → ℝ} (hα : ∀ j, 0 < α j)
    {π₁ π₂ : GridIdx d (bnSeq (knSeq d v) n) → ℝ}
    (hclose : ∀ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
      ∑ i : GridIdx d (2 ^ k),
        |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n k i, π₁ j -
          ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n k i, π₂ j| ≤
        Real.log (n : ℝ) ^ γ *
          Real.sqrt ((2 : ℝ) ^ (d * k) / ((n : ℝ) + ∑ j, α j))) :
    ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
        (1 / 2 : ℝ) ^ ((k : ℝ) * v) *
          ∑ i : GridIdx d (2 ^ k),
            |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n k i, π₁ j -
              ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n k i, π₂ j| ≤
      if (d : ℝ) < 2 * v then C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ
      else if (d : ℝ) = 2 * v then C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ (1 + γ)
      else C₃ * Real.log (n : ℝ) ^ γ * (n : ℝ) ^ (-(v / (d : ℝ))) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hK0 : KnSeq (knSeq d v) 1 = 0 := by
      have hk1 : knSeq d v 1 = 1 := by rw [knSeq_apply]; split_ifs <;> simp
      rw [KnSeq_apply, hk1]; simp
    rw [hK0]
    simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, Nat.cast_one,
      Real.log_one, Real.zero_rpow (by linarith : γ ≠ 0),
      Real.zero_rpow (by linarith : 1 + γ ≠ 0), mul_zero, zero_mul]
    split_ifs <;> exact le_refl 0
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hpref_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ :=
      mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
    let j₀ : GridIdx d (bnSeq (knSeq d v) n) := fun _ ↦ ⟨0, one_le_bnSeq (knSeq d v) n⟩
    have hα_pos : 0 < ∑ j, α j := Finset.sum_pos (fun j _ ↦ hα j) ⟨j₀, Finset.mem_univ j₀⟩
    set K := KnSeq (knSeq d v) n
    set r : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 - v)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hstep1 :
        ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ ((k : ℝ) * v) *
            ∑ i : GridIdx d (2 ^ k),
              |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n k i, π₁ j -
                ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n k i, π₂ j| ≤
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ * ∑ k ∈ Finset.Icc 1 K, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (d * k) / ((n : ℝ) + ∑ j, α j)) ≤
          Real.sqrt ((2 : ℝ) ^ (d * k) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith))
      have hsqrt_eq : Real.sqrt ((2 : ℝ) ^ (d * k) / (n : ℝ)) =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg hn_pos.le, mul_comm]
        congr 2; push_cast; ring
      have hpow_eq : (1 / 2 : ℝ) ^ ((k : ℝ) * v) * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2)) = r ^ k := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast r, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      calc
        _ ≤ (1 / 2 : ℝ) ^ ((k : ℝ) * v) * (Real.log (n : ℝ) ^ γ *
              Real.sqrt ((2 : ℝ) ^ (d * k) / ((n : ℝ) + ∑ j, α j))) :=
          mul_le_mul_of_nonneg_left (hclose k hk) (Real.rpow_nonneg (by norm_num) _)
        _ ≤ (1 / 2 : ℝ) ^ ((k : ℝ) * v) * (Real.log (n : ℝ) ^ γ *
              Real.sqrt ((2 : ℝ) ^ (d * k) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hlog_pos.le _))
            (Real.rpow_nonneg (by norm_num) _)
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ * r ^ k := by
          rw [hsqrt_eq, ← hpow_eq]; ring
    rcases lt_trichotomy (d : ℝ) (2 * v) with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hgeo : ∑ k ∈ Finset.Icc 1 K, r ^ k ≤ C1Min d v := by
        rw [sum_Icc_one_pow, geom_sum_eq hr_lt.ne, C1Min_apply, mul_div_assoc']
        have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
        rw [show r * (r ^ K - 1) / (r - 1) = r * (1 - r ^ K) / (1 - r) by
          field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt.ne)]; ring]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hr_pos.le K]) h1mr.le
      calc
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ * C₁ :=
          hstep1.trans (mul_le_mul_of_nonneg_left (hgeo.trans hC₁) hpref_nn)
        _ = C₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ := by ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd heq h.ne),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      have hr1 : r = 1 := by simp [r, show (d : ℝ) / 2 - v = 0 by linarith]
      have hsum_eq : ∑ k ∈ Finset.Icc 1 K, r ^ k = (K : ℝ) := by simp [hr1, Nat.card_Icc]
      have hK_le : (K : ℝ) ≤ C₂ * Real.log (n : ℝ) :=
        (KnSeq_le_C2Min_mul_log hd heq ((hn_crit heq).resolve_left hn1)).trans
          (mul_le_mul_of_nonneg_right hC₂ hlog_pos.le)
      calc
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ * (C₂ * Real.log (n : ℝ)) := by
          rw [← hsum_eq] at hK_le
          exact hstep1.trans (mul_le_mul_of_nonneg_left hK_le hpref_nn)
        _ = C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (Real.log (n : ℝ) ^ (1 : ℝ) * Real.log (n : ℝ) ^ γ) := by rw [Real.rpow_one]; ring
        _ = C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ (1 + γ) := by
          rw [← Real.rpow_add hlog_pos]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt.mpr h.le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hexp : 0 < (d : ℝ) / 2 - v := by linarith
      have hr_gt : 1 < r := Real.one_lt_rpow (by norm_num) hexp
      have hbn_le : (2 : ℝ) ^ K ≤ 2 * (n : ℝ) ^ (1 / (d : ℝ)) := by
        have h := bnSeq_le_two_mul_knSeq hd hv hn
        rw [bnSeq_apply, knSeq_apply, ite_eq_right_iff.mpr (fun hle ↦ absurd hgt (not_lt.mpr hle))]
          at h
        simpa [K] using h
      have hrK_le : r ^ K ≤ r * (n : ℝ) ^ (((d : ℝ) / 2 - v) / (d : ℝ)) := by
        rw [show r ^ K = ((2 : ℝ) ^ K) ^ ((d : ℝ) / 2 - v) by
          rw [← Real.rpow_natCast r, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm]]
        calc
          _ ≤ (2 * (n : ℝ) ^ (1 / (d : ℝ))) ^ ((d : ℝ) / 2 - v) :=
            Real.rpow_le_rpow (by positivity) hbn_le hexp.le
          _ = r * (n : ℝ) ^ (((d : ℝ) / 2 - v) / (d : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
              ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
      have hgeo : ∑ k ∈ Finset.Icc 1 K, r ^ k ≤
          C3Min d v * (n : ℝ) ^ (((d : ℝ) / 2 - v) / (d : ℝ)) := by
        rw [sum_Icc_one_pow, geom_sum_eq hr_gt.ne', C3Min_apply,
          show (2 : ℝ) ^ (2 * ((d : ℝ) / 2 - v)) = r * r by
            rw [two_mul, Real.rpow_add (by norm_num)]]
        have hrm1 : 0 < r - 1 := sub_pos.mpr hr_gt
        calc
          r * ((r ^ K - 1) / (r - 1)) ≤ r * (r ^ K / (r - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hrm1.le) hr_pos.le
          _ ≤ r * ((r * (n : ℝ) ^ (((d : ℝ) / 2 - v) / (d : ℝ))) / (r - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrK_le hrm1.le) hr_pos.le
          _ = r * r / (r - 1) * (n : ℝ) ^ (((d : ℝ) / 2 - v) / (d : ℝ)) := by ring
      have hn_exp : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (((d : ℝ) / 2 - v) / (d : ℝ)) =
          (n : ℝ) ^ (-(v / (d : ℝ))) := by
        rw [← Real.rpow_add hn_pos]; congr 1; field_simp [hd_pos.ne']; ring
      calc
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ *
              (C₃ * (n : ℝ) ^ (((d : ℝ) / 2 - v) / (d : ℝ))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left
            (hgeo.trans (mul_le_mul_of_nonneg_right hC₃ (Real.rpow_nonneg hn_pos.le _))) hpref_nn)
        _ = C₃ * Real.log (n : ℝ) ^ γ * (n : ℝ) ^ (-(v / (d : ℝ))) := by
          rw [← hn_exp]; ring

/-- Counterexample showing that the critical-regime ($d = 2v$) weighted dyadic $\ell^1$ bound
fails without the sample-size threshold $2^d \le n^2$: for $d = 4$, $v = 2$, $n = 2$, $\gamma = 2$,
and $C_2 = \mathrm{C2Min}(4)$, there exist strictly positive $\alpha$ and probability simplex
vectors $\pi_1, \pi_2$ satisfying all levelwise $\ell^1$ bounds whose weighted dyadic $\ell^1$ sum
strictly exceeds $C_2 n^{-1/2} \log^{1+\gamma}(n)$. -/
theorem closeInParamHelper_literal_counterexample :
    ∃ (α : GridIdx 4 (bnSeq (knSeq 4 2) 2) → ℝ)
      (π₁ π₂ : GridIdx 4 (bnSeq (knSeq 4 2) 2) → ℝ),
      (∀ j, 0 < α j) ∧ IsProbWeights π₁ ∧ IsProbWeights π₂ ∧
      (∀ k ∈ Finset.Icc 1 (KnSeq (knSeq 4 2) 2),
        ∑ i : GridIdx 4 (2 ^ k),
          |∑ j ∈ dyadicSubIndicesBn 4 (knSeq 4 2) 2 k i, π₁ j -
            ∑ j ∈ dyadicSubIndicesBn 4 (knSeq 4 2) 2 k i, π₂ j| ≤
          Real.log (2 : ℝ) ^ (2 : ℝ) *
            Real.sqrt ((2 : ℝ) ^ (4 * k) / ((2 : ℝ) + ∑ j, α j))) ∧
      C2Min 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (2 : ℝ) ^ (1 + (2 : ℝ)) <
        ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq 4 2) 2),
          (1 / 2 : ℝ) ^ ((k : ℝ) * (2 : ℝ)) *
            ∑ i : GridIdx 4 (2 ^ k),
              |∑ j ∈ dyadicSubIndicesBn 4 (knSeq 4 2) 2 k i, π₁ j -
                ∑ j ∈ dyadicSubIndicesBn 4 (knSeq 4 2) 2 k i, π₂ j| := by
  classical
  have hK : KnSeq (knSeq 4 2) 2 = 1 := by
    have hk : knSeq 4 2 2 = (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [knSeq_apply, ite_eq_left_iff.mpr (by norm_num)]; norm_num
    rw [KnSeq_apply, hk, Real.logb_rpow (by norm_num) (by norm_num)]
    exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hbn : bnSeq (knSeq 4 2) 2 = 2 := by rw [bnSeq_apply, hK]; norm_num
  let α : GridIdx 4 (bnSeq (knSeq 4 2) 2) → ℝ := fun _ ↦ 1 / 160
  have hcard : Fintype.card (GridIdx 4 (bnSeq (knSeq 4 2) 2)) = 16 := by
    change Fintype.card (Fin 4 → Fin (bnSeq (knSeq 4 2) 2)) = 16
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hbn]; norm_num
  have hα_sum : ∑ j, α j = 1 / 10 := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_num
  let L : ℝ := Real.log (2 : ℝ) ^ (2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (4 * 1) / ((2 : ℝ) + ∑ j, α j))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := mul_pos (Real.rpow_pos_of_pos hlog2_pos _)
    (Real.sqrt_pos.mpr (by rw [hα_sum]; norm_num))
  have hL_le_two : L ≤ 2 := by
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (4 * 1) / ((2 : ℝ) + ∑ j, α j)) ≤ 4 := by
      rw [hα_sum]
      exact (Real.sqrt_le_sqrt (by norm_num : _ ≤ (16 : ℝ))).trans_eq
        (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hlog_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
    have hlog_sq : Real.log (2 : ℝ) ^ (2 : ℝ) < 1 / 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    calc
      L ≤ (1 / 2 : ℝ) * 4 :=
        mul_le_mul hlog_sq.le hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  let j₀ : GridIdx 4 (bnSeq (knSeq 4 2) 2) := fun _ ↦ ⟨0, by omega⟩
  let j₁ : GridIdx 4 (bnSeq (knSeq 4 2) 2) := fun _ ↦ ⟨1, by omega⟩
  have hjne : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg (fun f : GridIdx 4 (bnSeq (knSeq 4 2) 2) ↦ (f ⟨0, by omega⟩ : ℕ)) h
    simp [j₀, j₁] at this
  let π₁ : GridIdx 4 (bnSeq (knSeq 4 2) 2) → ℝ := fun j ↦ if j = j₀ then 1 else 0
  let π₂ : GridIdx 4 (bnSeq (knSeq 4 2) 2) → ℝ :=
    fun j ↦ if j = j₀ then 1 - L / 2 else if j = j₁ then L / 2 else 0
  have hπ₁ : IsProbWeights π₁ := (isProbWeights_iff π₁).mpr
    ⟨fun j ↦ by dsimp only [π₁]; split_ifs <;> norm_num, by simp [π₁]⟩
  have hπ₂ : IsProbWeights π₂ := (isProbWeights_iff π₂).mpr
    ⟨fun j ↦ by dsimp only [π₂]; split_ifs <;> linarith, by
      rw [← Finset.add_sum_erase Finset.univ π₂ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) π₂
          (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₁⟩)]
      have h0 : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, π₂ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [π₂, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
      rw [h0]; simp [π₂, hjne.symm]⟩
  let e : GridIdx 4 (2 ^ 1) ≃ GridIdx 4 (bnSeq (knSeq 4 2) 2) :=
    Equiv.piCongrRight fun _ ↦ (Fin.castOrderIso (by omega : 2 ^ 1 = bnSeq (knSeq 4 2) 2)).toEquiv
  have hsing : ∀ i : GridIdx 4 (2 ^ 1), dyadicSubIndicesBn 4 (knSeq 4 2) 2 1 i = {e i} := by
    intro i; ext j
    simp only [mem_dyadicSubIndicesBn_iff, hK, Nat.sub_self, pow_zero, Nat.div_one,
      Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun m ↦ Fin.ext (h m), fun h m ↦ by subst h; rfl⟩
  have hl1_eq : ∑ i : GridIdx 4 (2 ^ 1),
      |∑ j ∈ dyadicSubIndicesBn 4 (knSeq 4 2) 2 1 i, π₁ j -
        ∑ j ∈ dyadicSubIndicesBn 4 (knSeq 4 2) 2 1 i, π₂ j| = L := by
    simp_rw [hsing, Finset.sum_singleton]
    rw [Fintype.sum_equiv e _ (fun j ↦ |π₁ j - π₂ j|) (fun _ ↦ rfl),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) _
        (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₁⟩)]
    have h0 : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, |π₁ j - π₂ j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [π₁, π₂, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
          (Finset.mem_erase.mp hj).1]
    rw [h0, add_zero]
    simp only [π₁, π₂, ↓reduceIte, hjne.symm]
    rw [show (1 : ℝ) - (1 - L / 2) = L / 2 by ring, zero_sub, abs_neg,
      abs_of_pos (by linarith : 0 < L / 2)]
    ring
  refine ⟨α, π₁, π₂, fun _ ↦ by norm_num [α], hπ₁, hπ₂, ?_, ?_⟩
  · intro k hk
    rw [hK, Finset.Icc_self, Finset.mem_singleton] at hk; subst hk; exact hl1_eq.le
  · rw [hK, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, hl1_eq]
    have hrhs_eq : C2Min 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (2 : ℝ) ^ (1 + (2 : ℝ)) =
        Real.log (2 : ℝ) ^ (2 : ℝ) / Real.sqrt 8 := by
      rw [C2Min_apply, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        Real.rpow_add hlog2_pos, Real.rpow_one,
        show Real.sqrt 8 = 2 * Real.sqrt 2 by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]]
      field_simp [hlog2_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      ring
    have hlhs_eq : (1 / 2 : ℝ) ^ ((1 : ℝ) * (2 : ℝ)) * L =
        Real.log (2 : ℝ) ^ (2 : ℝ) / Real.sqrt (21 / 10) := by
      have h14 : (1 / 2 : ℝ) ^ ((1 : ℝ) * (2 : ℝ)) = 1 / 4 := by
        rw [one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hsq : Real.sqrt ((2 : ℝ) ^ (4 * 1) / ((2 : ℝ) + ∑ j, α j)) =
          4 / Real.sqrt (21 / 10) := by
        rw [hα_sum, show (2 : ℝ) ^ (4 * 1) = 4 ^ 2 by norm_num,
          show (2 : ℝ) + 1 / 10 = 21 / 10 by norm_num, Real.sqrt_div (by norm_num),
          Real.sqrt_sq (by norm_num)]
      dsimp only [L]; rw [h14, hsq]; ring
    rw [hrhs_eq, hlhs_eq]
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hlog2_pos _)
      (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-! ### 4. Counterexample to the intermediate step Eq. (B.18) -/

/-- Counterexample showing that scaling the dyadic weights $2^{-(k-1)v}$ down to $2^{-kv}$ cannot
multiply the lower threshold by $2^v$: for $d = 1, v = 2, K = 1, T = 1/2$, under
$\mathrm{Dir}(1, 1)$ on `GridIdx 1 (2 ^ 1)`, the probability of
$\sum_{k=1}^K 2^{-(k-1)v} S_k(\pi) \ge \frac{1}{2} T$ strictly exceeds the probability of
$\sum_{k=1}^K 2^{-kv} S_k(\pi) \ge 2^{v-1} T$ ($0$ versus strictly positive). -/
theorem eq_B19_step_counterexample :
    let a : GridIdx 1 (2 ^ 1) → ℝ := fun _ ↦ 1
    let μ := TauCeti.Probability.dirichletMeasure a
    let S₁ : EuclideanSpace ℝ (GridIdx 1 (2 ^ 1)) → ℝ := fun π ↦
      ∑ i : GridIdx 1 (2 ^ 1), |π i - ∫ x, x i ∂μ|
    μ.real {π | (2 : ℝ) ^ ((2 : ℝ) - 1) * (1 / 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ ((1 : ℝ) * (2 : ℝ)) * S₁ π} <
      μ.real {π | (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ (((1 - 1 : ℕ) : ℝ) * (2 : ℝ)) * S₁ π} := by
  intro a μ S₁
  have ha : ∀ i : GridIdx 1 (2 ^ 1), 0 < a i := fun _ ↦ by norm_num [a]
  let i₀ : GridIdx 1 (2 ^ 1) := fun _ ↦ ⟨0, by decide⟩
  let i₁ : GridIdx 1 (2 ^ 1) := fun _ ↦ ⟨1, by decide⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg (fun f : GridIdx 1 (2 ^ 1) ↦ (f ⟨0, by decide⟩ : ℕ)) h
    simp [i₀, i₁] at this
  let _ : Nonempty (GridIdx 1 (2 ^ 1)) := ⟨i₀⟩
  let _ : Nontrivial (GridIdx 1 (2 ^ 1)) := ⟨⟨i₀, i₁, hi_ne⟩⟩
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have huniv : (Finset.univ : Finset (GridIdx 1 (2 ^ 1))) = {i₀, i₁} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hlt := (j ⟨0, by decide⟩).isLt
    rcases (show (j ⟨0, by decide⟩ : ℕ) = 0 ∨ (j ⟨0, by decide⟩ : ℕ) = 1 by omega) with h0 | h1
    · exact Or.inl (funext fun m ↦ by fin_cases m; exact Fin.ext h0)
    · exact Or.inr (funext fun m ↦ by fin_cases m; exact Fin.ext h1)
  have hsum_a : ∑ i : GridIdx 1 (2 ^ 1), a i = 2 := by
    rw [huniv, Finset.sum_pair hi_ne]; norm_num [a]
  have hmean : ∀ i : GridIdx 1 (2 ^ 1), (∫ x, x i ∂μ) = 1 / 2 := fun i ↦ by
    rw [TauCeti.Probability.integral_eval_dirichletMeasure ha i, hsum_a]
  have hzero : μ.real {π | (2 : ℝ) ^ ((2 : ℝ) - 1) * (1 / 2 : ℝ) ≤
      (1 / 2 : ℝ) ^ ((1 : ℝ) * (2 : ℝ)) * S₁ π} = 0 := by
    have hae : ∀ᵐ π ∂μ, π ∉ {π | (2 : ℝ) ^ ((2 : ℝ) - 1) * (1 / 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ ((1 : ℝ) * (2 : ℝ)) * S₁ π} := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
        TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with π hpos hsum
      simp only [not_le]
      have hsum2 : π i₀ + π i₁ = 1 := by simpa [huniv, Finset.sum_pair hi_ne] using hsum
      have hS₁ : S₁ π = |π i₀ - 1 / 2| + |π i₁ - 1 / 2| := by
        simp only [S₁, huniv, Finset.sum_pair hi_ne, hmean]
      have h0_le : |π i₀ - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hpos i₀], by linarith [hpos i₁]⟩
      have h1_le : |π i₁ - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hpos i₁], by linarith [hpos i₀]⟩
      have hc1 : (1 / 2 : ℝ) ^ ((1 : ℝ) * (2 : ℝ)) = 1 / 4 := by
        rw [one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hc2 : (2 : ℝ) ^ ((2 : ℝ) - 1) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [hS₁, hc1, hc2]; linarith
    rw [Measure.real_def, measure_eq_zero_iff_ae_notMem.mpr hae, ENNReal.toReal_zero]
  have hpos_rhs : 0 < μ.real {π | (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤
      (1 / 2 : ℝ) ^ (((1 - 1 : ℕ) : ℝ) * (2 : ℝ)) * S₁ π} := by
    have hsub : (fun π : EuclideanSpace ℝ (GridIdx 1 (2 ^ 1)) ↦ π i₀) ⁻¹' Set.Ioo (0 : ℝ) (1 / 4) ⊆
        {π | (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) ^ (((1 - 1 : ℕ) : ℝ) * (2 : ℝ)) * S₁ π} := by
      intro π hπ
      simp only [Set.mem_preimage, Set.mem_Ioo] at hπ
      simp only [Set.mem_ofPred_eq, Nat.sub_self, Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul,
        S₁, huniv, Finset.sum_pair hi_ne, hmean]
      have habs : 1 / 4 ≤ |π i₀ - 1 / 2| := by rw [abs_of_neg (by linarith)]; linarith
      linarith [abs_nonneg (π i₁ - 1 / 2)]
    have hmap : μ.map (fun π ↦ π i₀) = betaMeasure 1 1 := by
      have hm := TauCeti.Probability.map_eval_dirichletMeasure ha i₀
      have hsum_ne : ∑ j with j ≠ i₀, a j = 1 := by
        have hfilt : (Finset.univ.filter fun j : GridIdx 1 (2 ^ 1) ↦ j ≠ i₀) = {i₁} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          have hmem : j ∈ ({i₀, i₁} : Finset _) := by rw [← huniv]; exact Finset.mem_univ j
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact ⟨fun hne ↦ hmem.resolve_left hne, fun hj ↦ hj ▸ hi_ne.symm⟩
        rw [hfilt, Finset.sum_singleton]
      rw [hm, hsum_ne]
    have hbeta_pos : 0 < betaMeasure 1 1 (Set.Ioo (0 : ℝ) (1 / 4)) := by
      rw [betaMeasure, withDensity_apply _ measurableSet_Ioo]
      have hcongr : ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), betaPDF 1 1 x =
          ∫⁻ _ in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (1 / beta 1 1) :=
        setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [betaPDF_of_pos_lt_one hx.1 (hx.2.trans (by norm_num))]; simp
      rw [hcongr, setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (div_pos zero_lt_one (beta_pos zero_lt_one zero_lt_one))).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hmeas_eval : Measurable (fun π : EuclideanSpace ℝ (GridIdx 1 (2 ^ 1)) ↦ π i₀) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).measurable
    have hpre_pos : 0 < μ ((fun π ↦ π i₀) ⁻¹' Set.Ioo (0 : ℝ) (1 / 4)) := by
      rwa [← Measure.map_apply hmeas_eval measurableSet_Ioo, hmap]
    exact ENNReal.toReal_pos (lt_of_lt_of_le hpre_pos (measure_mono hsub)).ne' (measure_ne_top μ _)
  linarith

/-! ### 5. Equation (B.17): dyadic weight bound for $\psi_{b_n}$ -/

/-- Exact dyadic-cell mass of `psiMap d p (bnSeq k n) (one_le_bnSeq k n) π` as the sum over
`dyadicSubIndicesBn`. -/
theorem psiMap_apply_dyadicCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ → ℝ) (n l : ℕ)
    (hl : l ≤ KnSeq k n) {π : EuclideanSpace ℝ (GridIdx d (bnSeq k n))}
    (hπ : IsProbWeights (fun j ↦ π j)) (i : GridIdx d (2 ^ l)) :
    ((psiMap d p (bnSeq k n) (one_le_bnSeq k n) π : Measure (UnitCube d p))
        (dyadicCell d p l i)).toReal =
      ∑ j ∈ dyadicSubIndicesBn d k n l i, π j := by
  let μ := (psiMap d p (bnSeq k n) (one_le_bnSeq k n) π : Measure (UnitCube d p))
  rw [measure_dyadicCell_eq_sum_dyadicSubIndices d p hl μ i,
    ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
  refine Finset.sum_bij (fun j' _ ↦ (gridIdxBnEquiv d k n).symm j')
    (fun j' hj' ↦ (mem_dyadicSubIndicesBn_iff_mem_dyadicSubIndices hl).mpr (by simpa using hj'))
    (fun _ _ _ _ h ↦ (gridIdxBnEquiv d k n).symm.injective h)
    (fun j hj ↦ ⟨gridIdxBnEquiv d k n j,
      (mem_dyadicSubIndicesBn_iff_mem_dyadicSubIndices hl).mp hj,
      (gridIdxBnEquiv d k n).symm_apply_apply j⟩)
    (fun j' _ ↦ ?_)
  rw [show dyadicCell d p (KnSeq k n) j' =
      gridCell d p (bnSeq k n) ((gridIdxBnEquiv d k n).symm j') by
    rw [gridCell_bnSeq_eq_dyadicCell, Equiv.apply_symm_apply]]
  exact psiMap_apply_gridCell d p (bnSeq k n) (one_le_bnSeq k n) hπ _

/-- Multiresolution $W_v$-Wasserstein upper bound for $\psi_{b_n}(\pi_1)$ and $\psi_{b_n}(\pi_2)$
in terms of dyadic sub-index weight differences. -/
theorem wasserstein_psiMap_le_dyadic_weights
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {v : ℝ} (hv : 1 ≤ v) (k : ℕ → ℝ) (n : ℕ)
    {π₁ π₂ : EuclideanSpace ℝ (GridIdx d (bnSeq k n))}
    (hπ₁ : IsProbWeights (fun j ↦ π₁ j)) (hπ₂ : IsProbWeights (fun j ↦ π₂ j)) :
    wassersteinDist d p v
        (psiMap d p (bnSeq k n) (one_le_bnSeq k n) π₁)
        (psiMap d p (bnSeq k n) (one_le_bnSeq k n) π₂) ^ v ≤
      (d : ℝ) ^ (v / p.toReal) *
        ((1 / 2 : ℝ) ^ ((KnSeq k n : ℝ) * v) +
          ∑ l ∈ Finset.Icc 1 (KnSeq k n),
            (1 / 2 : ℝ) ^ (((l - 1 : ℕ) : ℝ) * v) *
              ∑ i : GridIdx d (2 ^ l),
                |∑ j ∈ dyadicSubIndicesBn d k n l i, π₁ j -
                  ∑ j ∈ dyadicSubIndicesBn d k n l i, π₂ j|) := by
  refine (wassersteinDist_rpow_le_dyadic d p hp hv (KnSeq k n) _ _).trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [psiMap_apply_dyadicCell d p k n l (Finset.mem_Icc.mp hl).2 hπ₁ i,
    psiMap_apply_dyadicCell d p k n l (Finset.mem_Icc.mp hl).2 hπ₂ i]

/-! ### 6. Measurability, uniform contraction bound, and Theorem 2 -/

/-- Joint Borel measurability of the posterior Wasserstein ball probability as a function of the
sample $Y = (Y_1, \dots, Y_n)$. -/
theorem measurable_posterior_ball_prob
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j) (v τ : ℝ) (n : ℕ) :
    Measurable fun Y : Fin n → UnitCube d p ↦
      (posteriorHistogramMeasure d p hb α Y).real
        {P : ProbSpace d p |
          τ ≤ wassersteinDist d p v P (posteriorMeanHistogram d p hb α Y)} := by
  let _ : IsMarkovKernel (posteriorSimplexKernel d p hb α n) :=
    isMarkovKernel_posteriorSimplexKernel d p hb hα n
  let T : Set ((Fin n → UnitCube d p) × EuclideanSpace ℝ (GridIdx d b)) :=
    {z | τ ≤ wassersteinDist d p v (psiMap d p b hb z.2) (posteriorMeanHistogram d p hb α z.1)}
  have hT : MeasurableSet T := measurableSet_Ici.preimage <|
    (measurable_wassersteinDist d p v).comp
      (((measurable_psiMap d p b hb).comp measurable_snd).prodMk
        ((measurable_posteriorMeanHistogram d p hb α n).comp measurable_fst))
  have hfun :
      (fun Y : Fin n → UnitCube d p ↦
        (posteriorHistogramMeasure d p hb α Y).real
          {P : ProbSpace d p | τ ≤ wassersteinDist d p v P (posteriorMeanHistogram d p hb α Y)}) =
        fun Y ↦ (posteriorSimplexKernel d p hb α n Y (Prod.mk Y ⁻¹' T)).toReal := by
    ext Y
    have hB : MeasurableSet {P : ProbSpace d p |
        τ ≤ wassersteinDist d p v P (posteriorMeanHistogram d p hb α Y)} :=
      measurableSet_Ici.preimage ((measurable_wassersteinDist d p v).comp
        (measurable_id.prodMk measurable_const))
    rw [Measure.real_def, posteriorHistogramMeasure_apply d p hb α Y hB,
      posteriorSimplexKernel_apply]
    rfl
  rw [hfun]
  exact (Kernel.measurable_kernel_prodMk_left hT).ennreal_toReal

private lemma eventually_lt_const_mul_log_rpow {A B α : ℝ} (hB : 0 < B) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, A < B * Real.log (n : ℝ) ^ α :=
  (Filter.Tendsto.const_mul_atTop hB
    ((tendsto_rpow_atTop hα).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_gt_atTop A

private lemma tauThreshold_rpow_v {d : ℕ} {v γ C₄ C₅ C₆ : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 2 ≤ n)
    (hC₄ : (d : ℝ) < 2 * v → 0 < C₄) (hC₅ : (d : ℝ) = 2 * v → 0 < C₅)
    (hC₆ : 2 * v < (d : ℝ) → 0 < C₆) :
    tauThreshold d v γ C₄ C₅ C₆ n ^ v =
      if (d : ℝ) < 2 * v then C₄ ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ γ
      else if (d : ℝ) = 2 * v then C₅ ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ (1 + γ)
      else C₆ ^ v * (n : ℝ) ^ (-(v / (d : ℝ))) * Real.log (n : ℝ) ^ γ := by
  have hv_ne : v ≠ 0 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rcases lt_trichotomy (d : ℝ) (2 * v) with hlt | heq | hgt
  · rw [tauThreshold_of_lt hlt, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      Real.mul_rpow (mul_nonneg (hC₄ hlt).le (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg hlog.le _), Real.mul_rpow (hC₄ hlt).le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog.le]
    congr 2 <;> [congr 1; skip] <;> field_simp [hv_ne]
  · rw [tauThreshold_of_eq heq, ite_eq_right_iff.mpr (fun h ↦ absurd heq h.ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
      Real.mul_rpow (mul_nonneg (hC₅ heq).le (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg hlog.le _), Real.mul_rpow (hC₅ heq).le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog.le]
    congr 2 <;> [congr 1; skip] <;> field_simp [hv_ne]
  · rw [tauThreshold_of_gt hgt, ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt.mpr h.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'),
      Real.mul_rpow (mul_nonneg (hC₆ hgt).le (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg hlog.le _), Real.mul_rpow (hC₆ hgt).le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog.le]
    congr 2
    · congr 1; ring
    · field_simp [hv_ne]

private lemma tendsto_KnSeq_mul_log_rpow_neg {d : ℕ} (hd : 1 ≤ d) {v β : ℝ} (hv : 1 ≤ v)
    (hβ : 1 < β) :
    Tendsto (fun n : ℕ ↦ (KnSeq (knSeq d v) n : ℝ) * Real.log (n : ℝ) ^ (-β)) atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ ↦ (2 / Real.log 2) * Real.log (n : ℝ) ^ (-(β - 1)))
      atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < β - 1)).comp hlog).const_mul
      (2 / Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hkn_le_n : knSeq d v n ≤ (n : ℝ) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [knSeq_apply]
      split_ifs
      · exact (Real.rpow_le_rpow_of_exponent_le hn1
          (by rw [div_le_one (by linarith)]; linarith)).trans_eq (Real.rpow_one _)
      · exact (Real.rpow_le_rpow_of_exponent_le hn1
          (by rw [div_le_one (by linarith)]; linarith)).trans_eq (Real.rpow_one _)
    have hK_le : (KnSeq (knSeq d v) n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      have h1 := KnSeq_le_logb_add_one hd hv (show 1 ≤ n by omega)
      have h2 : Real.logb 2 (knSeq d v n) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num)
          (zero_lt_one.trans_le (one_le_knSeq hd hv (show 1 ≤ n by omega))) hkn_le_n
      have h3 : 1 ≤ Real.log (n : ℝ) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
      simp only [Real.logb] at h1 h2
      have hsplit : (2 / Real.log 2) * Real.log (n : ℝ) =
          Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) / Real.log 2 := by ring
      linarith
    calc
      (KnSeq (knSeq d v) n : ℝ) * Real.log (n : ℝ) ^ (-β)
          ≤ ((2 / Real.log 2) * Real.log (n : ℝ)) * Real.log (n : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hlog_pos.le _)
      _ = (2 / Real.log 2) * (Real.log (n : ℝ) ^ (1 : ℝ) * Real.log (n : ℝ) ^ (-β)) := by
        rw [Real.rpow_one]; ring
      _ = (2 / Real.log 2) * Real.log (n : ℝ) ^ (-(β - 1)) := by
        rw [← Real.rpow_add hlog_pos]; congr 2; ring

private lemma eventually_threshold_ineqs
    (d : ℕ) (p : ℝ≥0∞) (hd : 1 ≤ d) {v γ C₄ C₅ C₆ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₄ : (d : ℝ) < 2 * v → 0 < C₄) (hC₅ : (d : ℝ) = 2 * v → 0 < C₅)
    (hC₆ : 2 * v < (d : ℝ) → 0 < C₆) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 2 ^ d ≤ n ^ 2 ∧
      (1 / 2 : ℝ) ^ ((KnSeq (knSeq d v) n : ℝ) * v) ≤
        (1 / 2 : ℝ) * (d : ℝ) ^ (-(v / p.toReal)) * tauThreshold d v γ C₄ C₅ C₆ n ^ v ∧
      (if (d : ℝ) < 2 * v then
        C1Min d v * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ ((1 + γ) / 2)
      else if (d : ℝ) = 2 * v then
        C2Min d * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ^ (1 + (1 + γ) / 2)
      else
        C3Min d v * Real.log (n : ℝ) ^ ((1 + γ) / 2) * (n : ℝ) ^ (-(v / (d : ℝ)))) <
        (2 : ℝ) ^ (-(v + 1)) * (d : ℝ) ^ (-(v / p.toReal)) *
          tauThreshold d v γ C₄ C₅ C₆ n ^ v := by
  let γ' : ℝ := (1 + γ) / 2
  have hγ_sub : 0 < γ - γ' := by dsimp [γ']; linarith
  have hdvp : 0 < (d : ℝ) ^ (-(v / p.toReal)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have h2vp : 0 < (2 : ℝ) ^ (-(v + 1)) := Real.rpow_pos_of_pos (by norm_num) _
  rcases lt_trichotomy (d : ℝ) (2 * v) with hlt | heq | hgt
  · have hB₁ : 0 < (1 / 2 : ℝ) * (d : ℝ) ^ (-(v / p.toReal)) * C₄ ^ v :=
      mul_pos (mul_pos (by norm_num) hdvp) (Real.rpow_pos_of_pos (hC₄ hlt) _)
    have hB₂ : 0 < (2 : ℝ) ^ (-(v + 1)) * (d : ℝ) ^ (-(v / p.toReal)) * C₄ ^ v :=
      mul_pos (mul_pos h2vp hdvp) (Real.rpow_pos_of_pos (hC₄ hlt) _)
    filter_upwards [eventually_ge_atTop (max 2 (2 ^ d)),
      eventually_lt_const_mul_log_rpow (A := 1) hB₁ (by linarith : 0 < γ),
      eventually_lt_const_mul_log_rpow (A := C1Min d v) hB₂ hγ_sub] with n hn h1 h2
    have hn2 : 2 ≤ n := (le_max_left 2 (2 ^ d)).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have htau := tauThreshold_rpow_v (γ := γ) hv hn2 hC₄ hC₅ hC₆
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at htau
    refine ⟨hn2, ((le_max_right 2 (2 ^ d)).trans hn).trans (by rw [sq]; exact Nat.le_mul_self n),
      ?_, ?_⟩
    · have hkn : (knSeq d v n) ^ (-v) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [knSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), ← Real.rpow_mul hn_pos.le]
        congr 1; field_simp [(by linarith : v ≠ 0)]
      rw [htau]
      calc
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := hkn ▸ inv_two_pow_KnSeq_le hd hv (by omega)
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ)))
          linarith
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), htau,
        show Real.log (n : ℝ) ^ γ = Real.log (n : ℝ) ^ (γ - γ') * Real.log (n : ℝ) ^ γ' by
          rw [← Real.rpow_add hlog]; congr 1; ring]
      have := mul_lt_mul_of_pos_right h2
        (mul_pos (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))) (Real.rpow_pos_of_pos hlog γ'))
      linarith
  · have hB₁ : 0 < (1 / 2 : ℝ) * (d : ℝ) ^ (-(v / p.toReal)) * C₅ ^ v :=
      mul_pos (mul_pos (by norm_num) hdvp) (Real.rpow_pos_of_pos (hC₅ heq) _)
    have hB₂ : 0 < (2 : ℝ) ^ (-(v + 1)) * (d : ℝ) ^ (-(v / p.toReal)) * C₅ ^ v :=
      mul_pos (mul_pos h2vp hdvp) (Real.rpow_pos_of_pos (hC₅ heq) _)
    filter_upwards [eventually_ge_atTop (max 2 (2 ^ d)),
      eventually_lt_const_mul_log_rpow (A := 1) hB₁ (by linarith : 0 < 1 + γ),
      eventually_lt_const_mul_log_rpow (A := C2Min d) hB₂ hγ_sub] with n hn h1 h2
    have hn2 : 2 ≤ n := (le_max_left 2 (2 ^ d)).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have htau := tauThreshold_rpow_v (γ := γ) hv hn2 hC₄ hC₅ hC₆
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd heq h.ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd heq h)] at htau
    refine ⟨hn2, ((le_max_right 2 (2 ^ d)).trans hn).trans (by rw [sq]; exact Nat.le_mul_self n),
      ?_, ?_⟩
    · have hkn : (knSeq d v n) ^ (-v) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [knSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq.le h), ← Real.rpow_mul hn_pos.le]
        congr 1; field_simp [(by linarith : v ≠ 0)]
      rw [htau]
      calc
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := hkn ▸ inv_two_pow_KnSeq_le hd hv (by omega)
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ)))
          linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd heq h.ne),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h), htau,
        show Real.log (n : ℝ) ^ (1 + γ) =
            Real.log (n : ℝ) ^ (γ - γ') * Real.log (n : ℝ) ^ (1 + γ') by
          rw [← Real.rpow_add hlog]; congr 1; ring]
      have := mul_lt_mul_of_pos_right h2
        (mul_pos (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))) (Real.rpow_pos_of_pos hlog (1 + γ')))
      linarith
  · have hB₁ : 0 < (1 / 2 : ℝ) * (d : ℝ) ^ (-(v / p.toReal)) * C₆ ^ v :=
      mul_pos (mul_pos (by norm_num) hdvp) (Real.rpow_pos_of_pos (hC₆ hgt) _)
    have hB₂ : 0 < (2 : ℝ) ^ (-(v + 1)) * (d : ℝ) ^ (-(v / p.toReal)) * C₆ ^ v :=
      mul_pos (mul_pos h2vp hdvp) (Real.rpow_pos_of_pos (hC₆ hgt) _)
    filter_upwards [eventually_ge_atTop (max 2 (2 ^ d)),
      eventually_lt_const_mul_log_rpow (A := 1) hB₁ (by linarith : 0 < γ),
      eventually_lt_const_mul_log_rpow (A := C3Min d v) hB₂ hγ_sub] with n hn h1 h2
    have hn2 : 2 ≤ n := (le_max_left 2 (2 ^ d)).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have htau := tauThreshold_rpow_v (γ := γ) hv hn2 hC₄ hC₅ hC₆
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt.mpr h.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')] at htau
    refine ⟨hn2, ((le_max_right 2 (2 ^ d)).trans hn).trans (by rw [sq]; exact Nat.le_mul_self n),
      ?_, ?_⟩
    · have hkn : (knSeq d v n) ^ (-v) = (n : ℝ) ^ (-(v / (d : ℝ))) := by
        rw [knSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt.mpr h)),
          ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      rw [htau]
      calc
        _ ≤ (n : ℝ) ^ (-(v / (d : ℝ))) := hkn ▸ inv_two_pow_KnSeq_le hd hv (by omega)
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hn_pos.le (-(v / (d : ℝ))))
          linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt.mpr h.le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), htau,
        show Real.log (n : ℝ) ^ γ = Real.log (n : ℝ) ^ (γ - γ') * Real.log (n : ℝ) ^ γ' by
          rw [← Real.rpow_add hlog]; congr 1; ring]
      have := mul_lt_mul_of_pos_right h2
        (mul_pos (Real.rpow_pos_of_pos hlog γ') (Real.rpow_pos_of_pos hn_pos (-(v / (d : ℝ)))))
      linarith

/-- **Deterministic uniform contraction bound**: there exists $N \in \mathbb{N}$ independent of
the sample $Y$ and prior $\alpha$ such that for all $n \ge N$, all strictly positive $\alpha$, and
ALL $Y \in ([0, 1)^d)^n$,
$\Pi_n(\{P \mid W_v(P, \bar{P}_n(Y)) \ge \tau_n\} \mid Y) \le K_n (\log n)^{-(1+\gamma)/2}$. -/
theorem posterior_contraction_central_deterministic_bound
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ C₄ C₅ C₆ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₄ : (d : ℝ) < 2 * v → 0 < C₄) (hC₅ : (d : ℝ) = 2 * v → 0 < C₅)
    (hC₆ : 2 * v < (d : ℝ) → 0 < C₆) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (α : GridIdx d (bnSeq (knSeq d v) n) → ℝ), (∀ j, 0 < α j) →
      ∀ (Y : Fin n → UnitCube d p),
        (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) α Y).real
          {P : ProbSpace d p |
            tauThreshold d v γ C₄ C₅ C₆ n ≤
              wassersteinDist d p v P
                (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) α Y)} ≤
          (KnSeq (knSeq d v) n : ℝ) * Real.log (n : ℝ) ^ (-((1 + γ) / 2)) := by
  have hev := eventually_threshold_ineqs d p hd hv hγ hC₄ hC₅ hC₆
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn α hα Y ↦ ?_⟩
  rcases hN n hn with ⟨hn2, hn_sq, hdecay, hlem2_lt⟩
  let γ' : ℝ := (1 + γ) / 2
  have hn1 : 1 ≤ n := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdvp_pos : 0 < (d : ℝ) ^ (-(v / p.toReal)) := Real.rpow_pos_of_pos hd_pos _
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let hb : 1 ≤ bnSeq (knSeq d v) n := one_le_bnSeq (knSeq d v) n
  let μ := posteriorSimplexMeasure d p hb α Y
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_posteriorSimplexMeasure d p hb hα Y
  let πBar := posteriorMeanWeights d p hb α Y
  let PBar := posteriorMeanHistogram d p hb α Y
  let τ := tauThreshold d v γ C₄ C₅ C₆ n
  let B : Set (ProbSpace d p) := {P | τ ≤ wassersteinDist d p v P PBar}
  have hB_meas : MeasurableSet B := measurableSet_Ici.preimage
    ((measurable_wassersteinDist d p v).comp (measurable_id.prodMk measurable_const))
  let Ssimp : Set (EuclideanSpace ℝ (GridIdx d (bnSeq (knSeq d v) n))) :=
    {π | IsProbWeights (fun j ↦ π j)}
  let E : ℕ → Set (EuclideanSpace ℝ (GridIdx d (bnSeq (knSeq d v) n))) := fun l ↦
    {π | Real.log (n : ℝ) ^ γ' * Real.sqrt ((2 : ℝ) ^ (d * l) / ((n : ℝ) + ∑ j, α j)) <
      ∑ i : GridIdx d (2 ^ l),
        |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
          ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, πBar j|}
  have hsub : (psiMap d p (bnSeq (knSeq d v) n) hb ⁻¹' B) ∩ Ssimp ⊆
      ⋃ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), E l := by
    intro π ⟨hπB, hπS⟩
    simp only [Set.mem_iUnion]; by_contra hnone; push Not at hnone
    have hclose : ∀ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
        ∑ i : GridIdx d (2 ^ l),
          |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
            ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, πBar j| ≤
          Real.log (n : ℝ) ^ γ' * Real.sqrt ((2 : ℝ) ^ (d * l) / ((n : ℝ) + ∑ j, α j)) :=
      fun l hl ↦ by simpa [E] using hnone l hl
    have hL2 := closeInParamHelper hd hv (by dsimp [γ']; linarith) hn1 (le_refl _) (le_refl _)
      (le_refl _) (fun _ ↦ Or.inr hn_sq) hα hclose
    have hπBar : IsProbWeights (fun j ↦ πBar j) :=
      isProbWeights_posteriorMeanWeights d p hb (fun j ↦ (hα j).le) hn1 Y
    have hw_ge : τ ^ v ≤
        wassersteinDist d p v (psiMap d p (bnSeq (knSeq d v) n) hb π)
          (psiMap d p (bnSeq (knSeq d v) n) hb πBar) ^ v := by
      have h := Real.rpow_le_rpow (tauThreshold_pos hn2 hC₄ hC₅ hC₆).le hπB (by linarith : 0 ≤ v)
      simpa only [PBar, posteriorMeanHistogram_def] using h
    have hcomb : (d : ℝ) ^ (-(v / p.toReal)) * τ ^ v ≤
        (1 / 2 : ℝ) ^ ((KnSeq (knSeq d v) n : ℝ) * v) +
          ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
            (1 / 2 : ℝ) ^ (((l - 1 : ℕ) : ℝ) * v) *
              ∑ i : GridIdx d (2 ^ l),
                |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
                  ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, πBar j| := by
      have hmul := mul_le_mul_of_nonneg_left
        (hw_ge.trans (wasserstein_psiMap_le_dyadic_weights d p hp hv (knSeq d v) n hπS hπBar))
        hdvp_pos.le
      rw [← mul_assoc, ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    have hsum_ge : (1 / 2 : ℝ) * (d : ℝ) ^ (-(v / p.toReal)) * τ ^ v ≤
        ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
          (1 / 2 : ℝ) ^ (((l - 1 : ℕ) : ℝ) * v) *
            ∑ i : GridIdx d (2 ^ l),
              |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
                ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, πBar j| := by linarith
    have hfactor :
        ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
            (1 / 2 : ℝ) ^ (((l - 1 : ℕ) : ℝ) * v) *
              ∑ i : GridIdx d (2 ^ l),
                |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
                  ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, πBar j| =
          (2 : ℝ) ^ v * ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
            (1 / 2 : ℝ) ^ ((l : ℝ) * v) *
              ∑ i : GridIdx d (2 ^ l),
                |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
                  ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, πBar j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← mul_assoc]; congr 1
      rw [Nat.cast_sub (Finset.mem_Icc.mp hl).1, Nat.cast_one, one_div,
        Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hdiv_ge : (2 : ℝ) ^ (-(v + 1)) * (d : ℝ) ^ (-(v / p.toReal)) * τ ^ v ≤
        ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
          (1 / 2 : ℝ) ^ ((l : ℝ) * v) *
            ∑ i : GridIdx d (2 ^ l),
              |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
                ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, πBar j| := by
      rw [hfactor] at hsum_ge
      have hmul := mul_le_mul_of_nonneg_left hsum_ge
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-v))
      rw [← mul_assoc ((2 : ℝ) ^ (-v)) ((2 : ℝ) ^ v), ← Real.rpow_add (by norm_num),
        neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      have h2m1 : (2 : ℝ) ^ (-v) * (1 / 2 : ℝ) = (2 : ℝ) ^ (-(v + 1)) := by
        rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]; congr 1; ring
      calc
        _ = (2 : ℝ) ^ (-v) * ((1 / 2 : ℝ) * (d : ℝ) ^ (-(v / p.toReal)) * τ ^ v) := by
          rw [← h2m1]; ring
        _ ≤ _ := hmul
    exact not_lt_of_ge (hdiv_ge.trans hL2) hlem2_lt
  have hSsimp_compl : μ Ssimpᶜ = 0 := by
    rw [show μ = TauCeti.Probability.dirichletMeasure (alphaStar d p hb α Y) from
      posteriorSimplexMeasure_def d p hb α Y]
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := alphaStar d p hb α Y),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := alphaStar d p hb α Y)] with π hp hs
    exact (isProbWeights_iff _).mpr ⟨fun j ↦ (hp j).le, hs⟩
  have hE_bound : ∀ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
      μ.real (E l) ≤ Real.log (n : ℝ) ^ (-γ') := by
    intro l hl
    have hle : l ≤ KnSeq (knSeq d v) n := (Finset.mem_Icc.mp hl).2
    let _ : Nonempty (GridIdx d (2 ^ l)) := ⟨fun _ ↦ ⟨0, Nat.one_le_two_pow⟩⟩
    have hconc := dirichletConcentration_partition_mean_gt
      (I := dyadicSubIndicesBn d (knSeq d v) n l)
      (fun i ↦ dyadicSubIndicesBn_nonempty d (knSeq d v) n l hle i)
      (fun _ _ hne ↦ pairwise_disjoint_dyadicSubIndicesBn d (knSeq d v) n l hne)
      (fun j ↦ exists_mem_dyadicSubIndicesBn d (knSeq d v) n l hle j)
      (alphaStar_pos d p hb hα Y) (Real.rpow_pos_of_pos hlog_pos (-γ'))
    have hcard_k : (Fintype.card (GridIdx d (2 ^ l)) : ℝ) = (2 : ℝ) ^ (d * l) := by
      change (Fintype.card (Fin d → Fin (2 ^ l)) : ℝ) = (2 : ℝ) ^ (d * l)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]; norm_cast
    have hsum_as := sum_alphaStar d p hb α Y
    have hsum_as_pos : 0 < (n : ℝ) + ∑ j, α j :=
      hsum_as ▸ sum_alphaStar_pos d p hb (fun j ↦ (hα j).le) hn1 Y
    have hthresh :
        (∑ j : GridIdx d (bnSeq (knSeq d v) n), alphaStar d p hb α Y j) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (Fintype.card (GridIdx d (2 ^ l)) : ℝ) / Real.log (n : ℝ) ^ (-γ') =
          Real.log (n : ℝ) ^ γ' * Real.sqrt ((2 : ℝ) ^ (d * l) / ((n : ℝ) + ∑ j, α j)) := by
      rw [hsum_as, hcard_k, Real.rpow_neg hlog_pos.le, div_inv_eq_mul,
        Real.sqrt_div (by positivity), Real.sqrt_eq_rpow ((n : ℝ) + ∑ j, α j),
        Real.rpow_neg hsum_as_pos.le, div_eq_mul_inv]
      ring
    have hset_eq : E l =
        {π : EuclideanSpace ℝ (GridIdx d (bnSeq (knSeq d v) n)) |
          (∑ j, alphaStar d p hb α Y j) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (Fintype.card (GridIdx d (2 ^ l)) : ℝ) / Real.log (n : ℝ) ^ (-γ') <
            ∑ i : GridIdx d (2 ^ l),
              |∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i, π j -
                ∑ j ∈ dyadicSubIndicesBn d (knSeq d v) n l i,
                  alphaStar d p hb α Y j / ∑ m, alphaStar d p hb α Y m|} := by
      ext π; simp only [E, Set.mem_ofPred_eq, hthresh, πBar, posteriorMeanWeights_apply]
    rw [show μ = TauCeti.Probability.dirichletMeasure (alphaStar d p hb α Y) from
      posteriorSimplexMeasure_def d p hb α Y, hset_eq]
    exact hconc
  have hmeas_le : posteriorHistogramMeasure d p hb α Y B ≤
      ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), μ (E l) := by
    rw [posteriorHistogramMeasure_apply d p hb α Y hB_meas]
    calc
      μ (psiMap d p (bnSeq (knSeq d v) n) hb ⁻¹' B)
          ≤ μ ((psiMap d p (bnSeq (knSeq d v) n) hb ⁻¹' B) ∩ Ssimp ∪ Ssimpᶜ) :=
        measure_mono fun π hπ ↦ by
          by_cases hS : π ∈ Ssimp
          · exact Or.inl ⟨hπ, hS⟩
          · exact Or.inr hS
      _ ≤ μ ((psiMap d p (bnSeq (knSeq d v) n) hb ⁻¹' B) ∩ Ssimp) + μ Ssimpᶜ :=
        measure_union_le _ _
      _ = μ ((psiMap d p (bnSeq (knSeq d v) n) hb ⁻¹' B) ∩ Ssimp) := by rw [hSsimp_compl, add_zero]
      _ ≤ μ (⋃ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), E l) := measure_mono hsub
      _ ≤ ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), μ (E l) := measure_biUnion_finset_le _ _
  have hreal_le : (posteriorHistogramMeasure d p hb α Y).real B ≤
      ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), μ.real (E l) := by
    rw [Measure.real_def]
    refine (ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun l _ ↦ measure_ne_top μ (E l)) hmeas_le).trans_eq ?_
    rw [ENNReal.toReal_sum (fun l _ ↦ measure_ne_top μ (E l))]; rfl
  calc
    (posteriorHistogramMeasure d p hb α Y).real B
        ≤ ∑ l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), μ.real (E l) := hreal_le
    _ ≤ ∑ _l ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), Real.log (n : ℝ) ^ (-γ') :=
      Finset.sum_le_sum fun l hl ↦ hE_bound l hl
    _ = (KnSeq (knSeq d v) n : ℝ) * Real.log (n : ℝ) ^ (-γ') := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Pointwise posterior contraction around $\bar{P}_n$ for any deterministic sample sequence
`Y : ∀ n, Fin n → UnitCube d p` and positive constants $C_4, C_5, C_6$ on their respective
regimes. -/
theorem contractionAroundCentralEstimatorDwasser_pointwise
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ C₄ C₅ C₆ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₄ : (d : ℝ) < 2 * v → 0 < C₄) (hC₅ : (d : ℝ) = 2 * v → 0 < C₅)
    (hC₆ : 2 * v < (d : ℝ) → 0 < C₆)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ) (hα : ∀ n j, 0 < α n j)
    (Y : ∀ n, Fin n → UnitCube d p) :
    Tendsto
      (fun n : ℕ ↦
        (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n) (Y n)).real
          {P : ProbSpace d p |
            tauThreshold d v γ C₄ C₅ C₆ n ≤
              wassersteinDist d p v P
                (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (Y n))})
      atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := posterior_contraction_central_deterministic_bound d p hp hd hv hγ hC₄ hC₅ hC₆
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_KnSeq_mul_log_rpow_neg hd hv (by linarith : 1 < (1 + γ) / 2))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN n hn (α n) (hα n) (Y n)

/-- General $L^1$ posterior contraction around $\bar{P}_n$ for any constants $C_4, C_5, C_6$
positive on their respective regimes. -/
theorem contractionAroundCentralEstimatorDwasser_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ C₄ C₅ C₆ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₄ : (d : ℝ) < 2 * v → 0 < C₄) (hC₅ : (d : ℝ) = 2 * v → 0 < C₅)
    (hC₆ : 2 * v < (d : ℝ) → 0 < C₆)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ) (hα : ∀ n j, 0 < α n j)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t ↦ Y n t ω)).real
          {P : ProbSpace d p |
            tauThreshold d v γ C₄ C₅ C₆ n ≤
              wassersteinDist d p v P
                (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n)
                  (fun t ↦ Y n t ω))} ∂μ)
      atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := posterior_contraction_central_deterministic_bound d p hp hd hv hγ hC₄ hC₅ hC₆
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_KnSeq_mul_log_rpow_neg hd hv (by linarith : 1 < (1 + γ) / 2))
    (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hY_meas : AEMeasurable (fun ω t ↦ Y n t ω) μ :=
    AEMeasurable.of_eval fun t ↦ (hY n t).aemeasurable
  have hmeas := measurable_posterior_ball_prob d p (one_le_bnSeq (knSeq d v) n) (hα n) v
    (tauThreshold d v γ C₄ C₅ C₆ n) n
  have hint : Integrable (fun ω ↦
      (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
          (fun t ↦ Y n t ω)).real
        {P : ProbSpace d p |
          tauThreshold d v γ C₄ C₅ C₆ n ≤
            wassersteinDist d p v P
              (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n)
                (fun t ↦ Y n t ω))}) μ := by
    refine Integrable.of_bound (hmeas.comp_aemeasurable hY_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    let _ : IsProbabilityMeasure
        (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n) (fun t ↦ Y n t ω)) :=
      isProbabilityMeasure_posteriorHistogramMeasure d p _ (hα n) _
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  exact (integral_mono hint (integrable_const _) fun ω ↦
    hN n hn (α n) (hα n) (fun t ↦ Y n t ω)).trans_eq (by simp [integral_const, probReal_univ])

private lemma pos_constants_of_paper_bounds {d : ℕ} {p : ℝ≥0∞} (hd : 1 ≤ d)
    {v C₁ C₂ C₃ C₄ C₅ C₆ : ℝ}
    (hC₁ : C1Min d v ≤ C₁) (hC₂ : C2Min d ≤ C₂) (hC₃ : C3Min d v ≤ C₃)
    (hC₄ : (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₄)
    (hC₅ : (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₅)
    (hC₆ : (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₆) :
    ((d : ℝ) < 2 * v → 0 < C₄) ∧ ((d : ℝ) = 2 * v → 0 < C₅) ∧ (2 * v < (d : ℝ) → 0 < C₆) := by
  have h2_pos : 0 < (2 : ℝ) ^ (1 / v) := Real.rpow_pos_of_pos (by norm_num) _
  have hdp_pos : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  refine ⟨fun hlt ↦ (mul_pos (mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos ((C1Min_pos hlt).trans_le hC₁) _)) h2_pos) hdp_pos).trans hC₄,
    fun _ ↦ (mul_pos (mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos ((C2Min_pos hd).trans_le hC₂) _)) h2_pos) hdp_pos).trans hC₅,
    fun hgt ↦ (mul_pos (mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos ((C3Min_pos hgt).trans_le hC₃) _)) h2_pos) hdp_pos).trans hC₆⟩

/-- Almost-sure posterior contraction around the posterior mean histogram $\bar{P}_n$ in
$W_v$-Wasserstein distance at rate $\tau_n(d, v)$ under the constants $C_1, \dots, C_6$:
almost surely under $\mu$, $\Pi_n(\{P \in \mathcal{P}_d \mid W_v(P, \bar{P}_n) \ge \tau_n(d, v)\})
\to 0$. -/
theorem contractionAroundCentralEstimatorDwasser_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ C₁ C₂ C₃ C₄ C₅ C₆ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₁ : C1Min d v ≤ C₁) (hC₂ : C2Min d ≤ C₂) (hC₃ : C3Min d v ≤ C₃)
    (hC₄ : (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₄)
    (hC₅ : (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₅)
    (hC₆ : (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₆)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ) (hα : ∀ n j, 0 < α n j)
    (Y : ∀ n, Fin n → Ω → UnitCube d p) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦
        (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t ↦ Y n t ω)).real
          {P : ProbSpace d p |
            tauThreshold d v γ C₄ C₅ C₆ n ≤
              wassersteinDist d p v P
                (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n)
                  (fun t ↦ Y n t ω))})
      atTop (nhds 0) := by
  rcases pos_constants_of_paper_bounds hd hC₁ hC₂ hC₃ hC₄ hC₅ hC₆ with ⟨h4, h5, h6⟩
  exact Eventually.of_forall fun ω ↦
    contractionAroundCentralEstimatorDwasser_pointwise d p hp hd hv hγ h4 h5 h6 α hα
      (fun n t ↦ Y n t ω)

/-- Posterior contraction in $L^1$ around the posterior mean histogram $\bar{P}_n$: for
$Y_1, \dots, Y_n \sim P_0 \in \mathcal{P}_d$, resolution sequence `knSeq d v`, $\gamma > 1$,
$\alpha_{\mathbf{j}, b_n} > 0$, $1 \le p < \infty$, $1 \le v$, $1 \le d$, and constants
$C_1, \dots, C_6$ satisfying the stated lower bounds,
$\mathbb{E}_{P_0}[\Pi_n(\{P \in \mathcal{P}_d \mid W_v(P, \bar{P}_n) \ge \tau_n(d, v)\})] \to 0$
as $n \to \infty$. -/
theorem contractionAroundCentralEstimatorDwasser
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ C₁ C₂ C₃ C₄ C₅ C₆ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₁ : C1Min d v ≤ C₁) (hC₂ : C2Min d ≤ C₂) (hC₃ : C3Min d v ≤ C₃)
    (hC₄ : (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₄)
    (hC₅ : (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₅)
    (hC₆ : (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₆)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ) (hα : ∀ n j, 0 < α n j)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t ↦ Y n t ω)).real
          {P : ProbSpace d p |
            tauThreshold d v γ C₄ C₅ C₆ n ≤
              wassersteinDist d p v P
                (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n)
                  (fun t ↦ Y n t ω))} ∂μ)
      atTop (nhds 0) := by
  rcases pos_constants_of_paper_bounds hd hC₁ hC₂ hC₃ hC₄ hC₅ hC₆ with ⟨h4, h5, h6⟩
  exact contractionAroundCentralEstimatorDwasser_of_pos d p hp hd hv hγ h4 h5 h6 P₀ α hα Y hY

end Papers.arxiv_2307_10099
