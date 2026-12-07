/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Ding, "f-Betas and Portfolio
   Optimization with f-Divergence induced Risk Measures", arXiv:2302.00452 (v3),
   https://arxiv.org/abs/2302.00452. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00452.EmpiricalRiskIdentifiers

import PaperLib.Analysis.Convex.MaxAffineEnvelope
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Drawdown Risk, Peak Discrepancy, and the Multi-Peak Drawdown CAPM

Section 7 (`main_revised.tex` L707--L732) of Rui Ding, *"f-Betas and Portfolio Optimization with
f-Divergence induced Risk Measures"* (`arXiv:2302.00452v3`).

## Main declarations

* `cumReturn`, `marketDrawdown`, `IsPeakSelector`, `peakTime`, `activePeakSet`: running peaks.
* `paperAssetDrawdown`, `paperDrawdownFBeta`, `paperHellingerDrawdownBeta`,
  `sum_paperAssetDrawdown_mul_eq`, `paperAssetDrawdown_aggregation_discrepancy`: inclusive asset
  drawdown and peak-boundary discrepancy.
* `postPeakAssetDrawdown`, `postPeakDrawdownVec`, `portfolioDrawdown`, `convexOn_portfolioDrawdown`,
  `sum_postPeakAssetDrawdown_mul_eq_marketDrawdown`, `subdifferential_portfolioDrawdown_eq`,
  `eventuallyEq_portfolioDrawdown_of_unique_peak`,
  `subdifferential_portfolioDrawdown_of_unique_peak`: strict post-peak drawdowns & subdifferentials.
* `drawdownFBeta`, `hellingerDrawdownBeta`, `weightedDrawdownFBeta`, `drawdown_capm`,
  `drawdown_capm_of_unique_peak`, `drawdown_capm_tied_peak_counterexample`,
  `drawdown_capm_two_asset_witness`: Drawdown CAPM, counterexample, and 2-asset witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Optimization Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2302_00452

/-! ### Section 7: Cumulative Returns, Market Drawdown, and Peak Selection -/

/-- Uncompounded cumulative return $w_t = \sum_{\tau \le t} R_\tau$ up to period $t$. -/
def cumReturn {T : ℕ} (R : Fin T → ℝ) (t : Fin T) : ℝ := ∑ τ ∈ Finset.Iic t, R τ

/-- Definitional equality for `cumReturn`. -/
lemma cumReturn_def {T : ℕ} (R : Fin T → ℝ) :
    cumReturn R = fun t ↦ ∑ τ ∈ Finset.Iic t, R τ := by rfl

/-- Pointwise evaluation of `cumReturn`. -/
@[simp, grind =] lemma cumReturn_apply {T : ℕ} (R : Fin T → ℝ) (t : Fin T) :
    cumReturn R t = ∑ τ ∈ Finset.Iic t, R τ := by rfl

/-- Telescoping difference of `cumReturn` for $s \le t$:
$w_s - w_t = -\sum_{s < \tau \le t} R_\tau$. -/
theorem cumReturn_sub_cumReturn_of_le {T : ℕ} (R : Fin T → ℝ) {s t : Fin T} (hst : s ≤ t) :
    cumReturn R s - cumReturn R t = -∑ τ ∈ Finset.Ioc s t, R τ := by
  have hun : Finset.Iic t = Finset.Iic s ∪ Finset.Ioc s t := by
    ext τ; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc, Fin.le_def, Fin.lt_def]
    omega
  have hdj : Disjoint (Finset.Iic s) (Finset.Ioc s t) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (not_lt_of_ge (Finset.mem_Iic.mp h₁)) (Finset.mem_Ioc.mp h₂).1
  rw [cumReturn_apply, cumReturn_apply, hun, Finset.sum_union hdj]; ring

/-- Market drawdown $dd_t^M = \max_{\tau \le t} w_\tau^M - w_t^M$ at period $t$. -/
def marketDrawdown {T : ℕ} (rM : Fin T → ℝ) (t : Fin T) : ℝ :=
  (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) - cumReturn rM t

/-- Definitional equality for `marketDrawdown`. -/
lemma marketDrawdown_def {T : ℕ} (rM : Fin T → ℝ) : marketDrawdown rM =
    fun t ↦ (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) - cumReturn rM t := by rfl

/-- Pointwise evaluation of `marketDrawdown`. -/
@[simp, grind =] lemma marketDrawdown_apply {T : ℕ} (rM : Fin T → ℝ) (t : Fin T) :
    marketDrawdown rM t =
      (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) - cumReturn rM t := by rfl

/-- Market drawdown is nonnegative at every period $t$. -/
theorem marketDrawdown_nonneg {T : ℕ} (rM : Fin T → ℝ) (t : Fin T) : 0 ≤ marketDrawdown rM t :=
  sub_nonneg.mpr (Finset.le_sup' (cumReturn rM) (Finset.mem_Iic.mpr le_rfl))

/-- Predicate asserting that $\tau_{\mathrm{peak}}(t) \le t$ attains the running cumulative-return
peak $\max_{\tau \le t} w_\tau^M$ at every period $t$. -/
def IsPeakSelector {T : ℕ} (rM : Fin T → ℝ) (τPeak : Fin T → Fin T) : Prop :=
  ∀ t : Fin T, τPeak t ≤ t ∧
    cumReturn rM (τPeak t) = (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM)

/-- Definitional characterization for `IsPeakSelector`. -/
lemma isPeakSelector_def {T : ℕ} (rM : Fin T → ℝ) (τPeak : Fin T → Fin T) :
    IsPeakSelector rM τPeak ↔ ∀ t : Fin T, τPeak t ≤ t ∧
      cumReturn rM (τPeak t) = (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) := by rfl

/-- Simp characterization for `IsPeakSelector`. -/
@[simp, grind =] lemma isPeakSelector_iff {T : ℕ} {rM : Fin T → ℝ} {τPeak : Fin T → Fin T} :
    IsPeakSelector rM τPeak ↔ ∀ t : Fin T, τPeak t ≤ t ∧
      cumReturn rM (τPeak t) = (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) := by rfl

/-- Canonical historic peak time $\tau(t) \le t$ attaining $\max_{\tau \le t} w_\tau^M$. -/
noncomputable def peakTime {T : ℕ} (rM : Fin T → ℝ) (t : Fin T) : Fin T :=
  ((Finset.Iic t).exists_mem_eq_sup' Finset.nonempty_Iic (cumReturn rM)).choose

/-- `peakTime rM t` precedes or equals `t` and attains the running cumulative-return maximum. -/
theorem isPeakSelector_peakTime {T : ℕ} (rM : Fin T → ℝ) : IsPeakSelector rM (peakTime rM) :=
  isPeakSelector_iff.mpr fun t ↦
    let h := ((Finset.Iic t).exists_mem_eq_sup' Finset.nonempty_Iic (cumReturn rM)).choose_spec
    ⟨Finset.mem_Iic.mp h.1, h.2.symm⟩

/-! ### Inclusive Paper Asset Drawdown and Peak-Boundary Discrepancy -/

/-- Inclusive asset drawdown $-\sum_{\tau(t) \le \tau \le t} r_\tau^i$. -/
def paperAssetDrawdown {T I : ℕ} (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ)
    (t : Fin T) (i : Fin I) : ℝ := -∑ τ ∈ Finset.Icc (τPeak t) t, r τ i

/-- Definitional equality for `paperAssetDrawdown`. -/
lemma paperAssetDrawdown_def {T I : ℕ} (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) :
    paperAssetDrawdown τPeak r = fun t i ↦ -∑ τ ∈ Finset.Icc (τPeak t) t, r τ i := by rfl

/-- Pointwise evaluation of `paperAssetDrawdown`. -/
@[simp, grind =] lemma paperAssetDrawdown_apply {T I : ℕ} (τPeak : Fin T → Fin T)
    (r : Fin T → Fin I → ℝ) (t : Fin T) (i : Fin I) :
    paperAssetDrawdown τPeak r t i = -∑ τ ∈ Finset.Icc (τPeak t) t, r τ i := by rfl

/-- Verbatim inclusive $f$-Drawdown Beta defined from `paperAssetDrawdown`. -/
noncomputable def paperDrawdownFBeta {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : ℝ :=
  (∑ t : Fin T, qStar t * paperAssetDrawdown τPeak r t i) /
    singlePathFDivRisk φ δ (marketDrawdown (fun τ ↦ ∑ j : Fin I, r τ j * xStar.ofLp j))

/-- Definitional equality for `paperDrawdownFBeta`. -/
lemma paperDrawdownFBeta_def {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) : paperDrawdownFBeta φ δ τPeak r xStar qStar = fun i ↦
      (∑ t : Fin T, qStar t * paperAssetDrawdown τPeak r t i) / singlePathFDivRisk φ δ
        (marketDrawdown (fun τ ↦ ∑ j : Fin I, r τ j * xStar.ofLp j)) := by rfl

/-- Coordinate evaluation of `paperDrawdownFBeta`. -/
@[simp, grind =] lemma paperDrawdownFBeta_apply {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : paperDrawdownFBeta φ δ τPeak r xStar qStar i =
      (∑ t : Fin T, qStar t * paperAssetDrawdown τPeak r t i) / singlePathFDivRisk φ δ
        (marketDrawdown (fun τ ↦ ∑ j : Fin I, r τ j * xStar.ofLp j)) := by rfl

/-- Verbatim inclusive Hellinger-Drawdown Beta induced by `hellingerHalfGen`. -/
noncomputable def paperHellingerDrawdownBeta {T I : ℕ} [NeZero T] (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : ℝ :=
  paperDrawdownFBeta hellingerHalfGen δ τPeak r xStar qStar i

/-- Definitional equality for `paperHellingerDrawdownBeta`. -/
lemma paperHellingerDrawdownBeta_def {T I : ℕ} [NeZero T] (δ : ℝ) (τPeak : Fin T → Fin T)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ) :
    paperHellingerDrawdownBeta δ τPeak r xStar qStar =
      paperDrawdownFBeta hellingerHalfGen δ τPeak r xStar qStar := by rfl

/-- Coordinate evaluation of `paperHellingerDrawdownBeta`. -/
@[simp, grind =] lemma paperHellingerDrawdownBeta_apply {T I : ℕ} [NeZero T] (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : paperHellingerDrawdownBeta δ τPeak r xStar qStar i =
      paperDrawdownFBeta hellingerHalfGen δ τPeak r xStar qStar i := by rfl

/-- Exact discrepancy formula for `paperAssetDrawdown`: aggregating the inclusive sum
yields `marketDrawdown rM t - rM (τPeak t)`. -/
theorem sum_paperAssetDrawdown_mul_eq {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) {τPeak : Fin T → Fin T}
    (hpeak : IsPeakSelector (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) τPeak) (t : Fin T) :
    ∑ i : Fin I, paperAssetDrawdown τPeak r t i * xStar.ofLp i =
      marketDrawdown (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) t -
        ∑ i : Fin I, r (τPeak t) i * xStar.ofLp i := by
  set rM : Fin T → ℝ := fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i
  obtain ⟨hle, hsup⟩ := (isPeakSelector_iff.mp hpeak) t
  have hIcc : Finset.Icc (τPeak t) t = insert (τPeak t) (Finset.Ioc (τPeak t) t) := by
    ext τ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc, Fin.ext_iff,
      Fin.le_def, Fin.lt_def]; omega
  simp only [paperAssetDrawdown_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, show (fun τ ↦ ∑ i, r τ i * xStar.ofLp i) = rM from rfl, hIcc,
    Finset.sum_insert (by simp), marketDrawdown_apply, ← hsup,
    cumReturn_sub_cumReturn_of_le rM hle]; ring

/-- **Peak-Boundary Discrepancy Witness for Inclusive Asset Drawdown**: on a 2-period, 1-asset
market with $x^\star = (1)$ and $r = (2, -1)$, `paperAssetDrawdown` evaluates to $(-2, -1) \ne
(0, 1)$, making portfolio-weighted `paperDrawdownFBeta` strictly negative ($\ne 1$). -/
theorem paperAssetDrawdown_aggregation_discrepancy :
    let r : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 2 else -1
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let rM : Fin 2 → ℝ := fun τ ↦ ∑ i : Fin 1, r τ i * xStar.ofLp i
    cumReturn rM 0 = 2 ∧ cumReturn rM 1 = 1 ∧
      marketDrawdown rM 0 = 0 ∧ marketDrawdown rM 1 = 1 ∧
      (∀ τPeak : Fin 2 → Fin 2, IsPeakSelector rM τPeak →
        τPeak 0 = 0 ∧ τPeak 1 = 0 ∧
        paperAssetDrawdown τPeak r 0 0 = -2 ∧ paperAssetDrawdown τPeak r 1 0 = -1 ∧
        paperAssetDrawdown τPeak r 0 0 ≠ marketDrawdown rM 0 ∧
        paperAssetDrawdown τPeak r 1 0 ≠ marketDrawdown rM 1 ∧
        ∀ (φ : ℝ → EReal) (δ : ℝ) (qStar : Fin 2 → ℝ),
          IsProbDist qStar → 0 < singlePathFDivRisk φ δ (marketDrawdown rM) →
          ∑ i : Fin 1, xStar.ofLp i * paperDrawdownFBeta φ δ τPeak r xStar qStar i < 0) := by
  intro r xStar rM
  have hc0 : cumReturn rM 0 = 2 := by
    rw [cumReturn_apply, show Finset.Iic (0 : Fin 2) = {0} by decide]; simp [rM, r, xStar]
  have hc1 : cumReturn rM 1 = 1 := by
    rw [cumReturn_apply, show Finset.Iic (1 : Fin 2) = Finset.univ by decide, Fin.sum_univ_two]
    simp [rM, r, xStar]; norm_num
  have hs (t : Fin 2) : (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) = 2 :=
    le_antisymm (Finset.sup'_le _ _ fun τ _ ↦ by
      rcases (by omega : (τ : ℕ) = 0 ∨ (τ : ℕ) = 1) with h | h
      · rw [show τ = 0 from Fin.ext h, hc0]
      · rw [show τ = 1 from Fin.ext h, hc1]; norm_num)
      (hc0.symm.trans_le (Finset.le_sup' (cumReturn rM) (Finset.mem_Iic.mpr (Fin.zero_le t))))
  have hm0 : marketDrawdown rM 0 = 0 := by rw [marketDrawdown_apply, hs 0, hc0]; norm_num
  have hm1 : marketDrawdown rM 1 = 1 := by rw [marketDrawdown_apply, hs 1, hc1]; norm_num
  refine ⟨hc0, hc1, hm0, hm1, fun τPeak hpeak ↦ ?_⟩
  have hτ0 : τPeak 0 = 0 := le_antisymm ((isPeakSelector_iff.mp hpeak) 0).1 (Fin.zero_le _)
  have hτ1 : τPeak 1 = 0 := by_contra fun hne ↦ by
    have hp1 := ((isPeakSelector_iff.mp hpeak) 1).2
    have h1 : τPeak 1 = 1 := Fin.ext (by
      have := (τPeak 1).isLt; have h0 : (τPeak 1 : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h); omega)
    rw [h1, hc1, hs 1] at hp1; norm_num at hp1
  have hp0 : paperAssetDrawdown τPeak r 0 0 = -2 := by simp [hτ0, r]
  have hp1 : paperAssetDrawdown τPeak r 1 0 = -1 := by
    rw [paperAssetDrawdown_apply, hτ1, show Finset.Icc (0 : Fin 2) 1 = Finset.univ by decide,
      Fin.sum_univ_two]; simp [r]; norm_num
  refine ⟨hτ0, hτ1, hp0, hp1, by linarith [hm0], by linarith [hm1], fun φ δ qStar hq hpos ↦ ?_⟩
  rw [Fin.sum_univ_one, paperDrawdownFBeta_apply, show xStar.ofLp 0 = 1 from rfl, one_mul]
  refine div_neg_of_neg_of_pos ?_ hpos; rw [Fin.sum_univ_two, hp0, hp1]
  linarith [hq.nonneg 0, show qStar 0 + qStar 1 = 1 by simpa [Fin.sum_univ_two] using hq.sum_eq_one]

/-! ### Strict Post-Peak Asset Drawdowns, Portfolio Drawdown Convexity & Subdifferentials -/

/-- Strict post-peak asset drawdown $dd_t^i = -\sum_{\tau(t) < \tau \le t} r_\tau^i$. -/
def postPeakAssetDrawdown {T I : ℕ} (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ)
    (t : Fin T) (i : Fin I) : ℝ := -∑ τ ∈ Finset.Ioc (τPeak t) t, r τ i

/-- Definitional equality for `postPeakAssetDrawdown`. -/
lemma postPeakAssetDrawdown_def {T I : ℕ} (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) :
    postPeakAssetDrawdown τPeak r = fun t i ↦ -∑ τ ∈ Finset.Ioc (τPeak t) t, r τ i := by rfl

/-- Pointwise evaluation of `postPeakAssetDrawdown`. -/
@[simp, grind =] lemma postPeakAssetDrawdown_apply {T I : ℕ} (τPeak : Fin T → Fin T)
    (r : Fin T → Fin I → ℝ) (t : Fin T) (i : Fin I) :
    postPeakAssetDrawdown τPeak r t i = -∑ τ ∈ Finset.Ioc (τPeak t) t, r τ i := by rfl

/-- **Exact Portfolio Drawdown Aggregation**: for any valid peak selector $\tau(t)$ of $r^M$, the
portfolio-weighted sum of `postPeakAssetDrawdown` equals `marketDrawdown` at every period $t$. -/
theorem sum_postPeakAssetDrawdown_mul_eq_marketDrawdown {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) {τPeak : Fin T → Fin T}
    (hpeak : IsPeakSelector (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) τPeak) (t : Fin T) :
    ∑ i : Fin I, postPeakAssetDrawdown τPeak r t i * xStar.ofLp i =
      marketDrawdown (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) t := by
  set rM : Fin T → ℝ := fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i
  obtain ⟨hle, hsup⟩ := (isPeakSelector_iff.mp hpeak) t
  simp only [postPeakAssetDrawdown_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, show (fun τ ↦ ∑ i, r τ i * xStar.ofLp i) = rM from rfl,
    ← cumReturn_sub_cumReturn_of_le rM hle, marketDrawdown_apply, hsup]

/-- Portfolio drawdown $dd_t(x) = \max_{\tau \le t} w_\tau(x) - w_t(x)$ as a function of $x$. -/
def portfolioDrawdown {T I : ℕ} (r : Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I))
    (t : Fin T) : ℝ := marketDrawdown (fun τ ↦ ∑ i : Fin I, r τ i * x.ofLp i) t

/-- Definitional equality for `portfolioDrawdown`. -/
lemma portfolioDrawdown_def {T I : ℕ} (r : Fin T → Fin I → ℝ) :
    portfolioDrawdown r = fun (x : EuclideanSpace ℝ (Fin I)) t ↦
      marketDrawdown (fun τ ↦ ∑ i : Fin I, r τ i * x.ofLp i) t := by rfl

/-- Pointwise evaluation of `portfolioDrawdown`. -/
@[simp, grind =] lemma portfolioDrawdown_apply {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    portfolioDrawdown r x t = marketDrawdown (fun τ ↦ ∑ i : Fin I, r τ i * x.ofLp i) t := by rfl

/-- Positive homogeneity of `portfolioDrawdown` for $c \ge 0$. -/
theorem portfolioDrawdown_smul_of_nonneg {T I : ℕ} (r : Fin T → Fin I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    portfolioDrawdown r (c • x) t = c * portfolioDrawdown r x t := by
  have hcum (σ : Fin T) : cumReturn (fun τ ↦ ∑ i : Fin I, r τ i * (c • x).ofLp i) σ =
      c * cumReturn (fun τ ↦ ∑ i : Fin I, r τ i * x.ofLp i) σ := by
    simp only [cumReturn_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [portfolioDrawdown_apply, marketDrawdown_apply, hcum t, mul_sub]; congr 1
  refine le_antisymm (Finset.sup'_le _ _ fun σ hσ ↦
    (hcum σ).symm ▸ mul_le_mul_of_nonneg_left (Finset.le_sup' _ hσ) hc) ?_
  obtain ⟨σ₀, hσ₀, hmax⟩ := (Finset.Iic t).exists_mem_eq_sup' Finset.nonempty_Iic
    (cumReturn fun τ ↦ ∑ i : Fin I, r τ i * x.ofLp i)
  rw [hmax, ← hcum σ₀]; exact Finset.le_sup' _ hσ₀

/-- Subadditivity of `portfolioDrawdown` in portfolio weights $x, y$. -/
theorem portfolioDrawdown_add_le {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (x y : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    portfolioDrawdown r (x + y) t ≤ portfolioDrawdown r x t + portfolioDrawdown r y t := by
  have hcum (σ : Fin T) : cumReturn (fun τ ↦ ∑ i : Fin I, r τ i * (x + y).ofLp i) σ =
      cumReturn (fun τ ↦ ∑ i : Fin I, r τ i * x.ofLp i) σ +
        cumReturn (fun τ ↦ ∑ i : Fin I, r τ i * y.ofLp i) σ := by
    simp only [cumReturn_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [portfolioDrawdown_apply, marketDrawdown_apply, hcum t]
  have hsup : (Finset.Iic t).sup' Finset.nonempty_Iic
        (cumReturn fun τ ↦ ∑ i : Fin I, r τ i * (x + y).ofLp i) ≤
      (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn fun τ ↦ ∑ i : Fin I, r τ i * x.ofLp i) +
      (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn fun τ ↦ ∑ i : Fin I, r τ i * y.ofLp i) :=
    Finset.sup'_le _ _ fun σ hσ ↦ by
      rw [hcum σ]; exact add_le_add (Finset.le_sup' _ hσ) (Finset.le_sup' _ hσ)
  linarith

/-- Convexity of `portfolioDrawdown` in portfolio weights $x$ on `EuclideanSpace ℝ (Fin I)`. -/
theorem convexOn_portfolioDrawdown {T I : ℕ} (r : Fin T → Fin I → ℝ) (t : Fin T) :
    ConvexOn ℝ Set.univ (fun x ↦ portfolioDrawdown r x t) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (portfolioDrawdown_add_le r (a • x) (b • y) t).trans_eq
    (by simp only [smul_eq_mul, portfolioDrawdown_smul_of_nonneg r ha,
      portfolioDrawdown_smul_of_nonneg r hb])⟩

/-- Finset of running peak times $\tau \le t$ attaining the cumulative market return maximum. -/
noncomputable def activePeakSet {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (t : Fin T) : Finset (Fin T) :=
  @Finset.filter (Fin T) (fun τ ↦ cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) τ =
    (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i))
    (Classical.decPred _) (Finset.Iic t)

/-- Definitional equality for `activePeakSet`. -/
lemma activePeakSet_def {T I : ℕ} (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (t : Fin T) : activePeakSet r xStar t = @Finset.filter (Fin T) (fun τ ↦
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) τ = (Finset.Iic t).sup'
        Finset.nonempty_Iic (cumReturn fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i))
      (Classical.decPred _) (Finset.Iic t) := by rfl

/-- Membership characterization for `activePeakSet`. -/
@[simp, grind =] lemma mem_activePeakSet_iff {T I : ℕ} {r : Fin T → Fin I → ℝ}
    {xStar : EuclideanSpace ℝ (Fin I)} {t τ : Fin T} : τ ∈ activePeakSet r xStar t ↔ τ ≤ t ∧
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) τ = (Finset.Iic t).sup'
        Finset.nonempty_Iic (cumReturn fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) := by
  simp [activePeakSet_def]

/-- `activePeakSet r xStar t` is nonempty at every period `t`. -/
lemma nonempty_activePeakSet {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (t : Fin T) : (activePeakSet r xStar t).Nonempty :=
  let ⟨τ, hτ, heq⟩ := (Finset.Iic t).exists_mem_eq_sup' Finset.nonempty_Iic
    (cumReturn fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i)
  ⟨τ, mem_activePeakSet_iff.mpr ⟨Finset.mem_Iic.mp hτ, heq.symm⟩⟩

/-- Post-peak asset drawdown vector $d(t, \tau) \in \mathbb{R}^I$ with coordinates
$d^i(t, \tau) = -\sum_{\tau < s \le t} r_s^i$. -/
def postPeakDrawdownVec {T I : ℕ} (r : Fin T → Fin I → ℝ) (t τ : Fin T) :
    EuclideanSpace ℝ (Fin I) := WithLp.toLp 2 (fun i ↦ -∑ s ∈ Finset.Ioc τ t, r s i)

/-- Definitional equality for `postPeakDrawdownVec`. -/
lemma postPeakDrawdownVec_def {T I : ℕ} (r : Fin T → Fin I → ℝ) (t τ : Fin T) :
    postPeakDrawdownVec r t τ = WithLp.toLp 2 (fun i ↦ -∑ s ∈ Finset.Ioc τ t, r s i) := by rfl

/-- Coordinatewise evaluation of `postPeakDrawdownVec`. -/
@[simp, grind =] lemma postPeakDrawdownVec_ofLp {T I : ℕ} (r : Fin T → Fin I → ℝ) (t τ : Fin T)
    (i : Fin I) : (postPeakDrawdownVec r t τ).ofLp i = -∑ s ∈ Finset.Ioc τ t, r s i := by rfl

/-- Evaluating `postPeakDrawdownVec` at `τPeak t` equals `WithLp.toLp 2 (postPeakAssetDrawdown
τPeak r t)`. -/
lemma postPeakDrawdownVec_peak {T I : ℕ} (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ)
    (t : Fin T) : postPeakDrawdownVec r t (τPeak t) =
      WithLp.toLp 2 (postPeakAssetDrawdown τPeak r t) := by rfl

private lemma inner_postPeakDrawdownVec_of_le {T I : ℕ} (r : Fin T → Fin I → ℝ)
    {τ t : Fin T} (hτ : τ ≤ t) (y : EuclideanSpace ℝ (Fin I)) :
    ⟪postPeakDrawdownVec r t τ, y⟫ = cumReturn (fun s ↦ ∑ i : Fin I, r s i * y.ofLp i) τ -
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * y.ofLp i) t := by
  rw [postPeakDrawdownVec_def, inner_toLp_eq_sum, cumReturn_sub_cumReturn_of_le _ hτ]
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]; rw [Finset.sum_comm]

private lemma portfolioDrawdown_eq_maxAffineFun {T I : ℕ} (r : Fin T → Fin I → ℝ) (t : Fin T)
    (y : EuclideanSpace ℝ (Fin I)) : portfolioDrawdown r y t = TauCeti.maxAffineFun
      (Finset.Iic t) Finset.nonempty_Iic (fun _ ↦ 0) (postPeakDrawdownVec r t) (fun _ ↦ 0) y := by
  rw [TauCeti.maxAffineFun_def, TauCeti.finsetSupFun_def, portfolioDrawdown_apply,
    marketDrawdown_apply]; simp only [sub_zero, zero_add]
  rw [Finset.sup'_congr Finset.nonempty_Iic rfl fun τ hτ ↦
    inner_postPeakDrawdownVec_of_le r (Finset.mem_Iic.mp hτ) y]
  exact le_antisymm (sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun τ hτ ↦
      sub_le_iff_le_add.mp (Finset.le_sup' (fun σ ↦ cumReturn (fun s ↦ ∑ i, r s i * y.ofLp i) σ -
        cumReturn (fun s ↦ ∑ i, r s i * y.ofLp i) t) hτ)))
    (Finset.sup'_le _ _ fun τ hτ ↦ sub_le_sub_right (Finset.le_sup' _ hτ) _)

private lemma activeMaxAffineSet_eq_activePeakSet {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    TauCeti.activeMaxAffineSet (Finset.Iic t) Finset.nonempty_Iic (fun _ ↦ 0)
      (postPeakDrawdownVec r t) (fun _ ↦ 0) xStar = activePeakSet r xStar t := by
  ext τ; rw [TauCeti.mem_activeMaxAffineSet_iff, mem_activePeakSet_iff, Finset.mem_Iic]
  refine and_congr_right fun hτ ↦ ?_
  rw [zero_add, sub_zero, inner_postPeakDrawdownVec_of_le r hτ xStar,
    ← portfolioDrawdown_eq_maxAffineFun r t xStar, portfolioDrawdown_apply, marketDrawdown_apply,
    sub_left_inj]

/-- **Exact Subdifferential of Portfolio Drawdown**: at any portfolio $x^\star$ and period $t$,
$\partial (dd_t)(x^\star)$ equals the convex hull of `postPeakDrawdownVec r t τ` over
`activePeakSet r xStar t`. -/
theorem subdifferential_portfolioDrawdown_eq {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (t : Fin T) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
      (fun y : EuclideanSpace ℝ (Fin I) ↦ (portfolioDrawdown r y t : EReal)) xStar =
      convexHull ℝ (postPeakDrawdownVec r t '' (activePeakSet r xStar t : Set (Fin T))) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin I) ↦ (portfolioDrawdown r y t : EReal)) =
      fun y ↦ (TauCeti.maxAffineFun (Finset.Iic t) Finset.nonempty_Iic (fun _ ↦ 0)
        (postPeakDrawdownVec r t) (fun _ ↦ 0) y : EReal) from
      funext fun y ↦ by rw [portfolioDrawdown_eq_maxAffineFun],
    TauCeti.subdifferential_coe_maxAffineFun_eq_convexHull, activeMaxAffineSet_eq_activePeakSet]

/-- Under unique running-peak attainment at $t$, `portfolioDrawdown r · t` agrees with
$y \mapsto \sum_i dd_t^i y_i$ on a neighborhood of $x^\star$. -/
theorem eventuallyEq_portfolioDrawdown_of_unique_peak {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) {τPeak : Fin T → Fin T}
    (hpeak : IsPeakSelector (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) τPeak) (t : Fin T)
    (huniq : ∀ τ : Fin T, τ ≤ t → τ ≠ τPeak t →
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) τ <
        cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) (τPeak t)) :
    ∀ᶠ y : EuclideanSpace ℝ (Fin I) in 𝓝 xStar,
      portfolioDrawdown r y t = ∑ i : Fin I, postPeakAssetDrawdown τPeak r t i * y.ofLp i := by
  obtain ⟨hle, _⟩ := (isPeakSelector_iff.mp hpeak) t
  have hev : ∀ᶠ y : EuclideanSpace ℝ (Fin I) in 𝓝 xStar, ∀ τ ∈ (Finset.Iic t).erase (τPeak t),
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * y.ofLp i) τ <
        cumReturn (fun s ↦ ∑ i : Fin I, r s i * y.ofLp i) (τPeak t) := by
    have hc (τ : Fin T) : Continuous (fun y : EuclideanSpace ℝ (Fin I) ↦
        cumReturn (fun s ↦ ∑ i : Fin I, r s i * y.ofLp i) τ) := by
      simp only [cumReturn_apply]; fun_prop
    rw [Finset.eventually_all]; intro τ hτ
    exact Tendsto.eventually_lt (hc τ).continuousAt (hc (τPeak t)).continuousAt
      (huniq τ (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hτ)) (Finset.ne_of_mem_erase hτ))
  filter_upwards [hev] with y hy
  have hsup_y : (Finset.Iic t).sup' Finset.nonempty_Iic
      (cumReturn fun s ↦ ∑ i : Fin I, r s i * y.ofLp i) =
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * y.ofLp i) (τPeak t) :=
    le_antisymm (Finset.sup'_le _ _ fun τ hτ ↦ (eq_or_ne τ (τPeak t)).elim (fun h ↦ h ▸ le_rfl)
      fun hne ↦ (hy τ (Finset.mem_erase.mpr ⟨hne, hτ⟩)).le)
      (Finset.le_sup' _ (Finset.mem_Iic.mpr hle))
  rw [portfolioDrawdown_apply, marketDrawdown_apply, hsup_y, cumReturn_sub_cumReturn_of_le _ hle]
  simp only [postPeakAssetDrawdown_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Under unique running-peak attainment at period $t$, the subdifferential of
$y \mapsto dd_t(y)$ at $x^\star$ is `{WithLp.toLp 2 (postPeakAssetDrawdown τPeak r t)}`. -/
theorem subdifferential_portfolioDrawdown_of_unique_peak {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) {τPeak : Fin T → Fin T}
    (hpeak : IsPeakSelector (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) τPeak) (t : Fin T)
    (huniq : ∀ τ : Fin T, τ ≤ t → τ ≠ τPeak t →
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) τ <
        cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) (τPeak t)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
      (fun y : EuclideanSpace ℝ (Fin I) ↦ (portfolioDrawdown r y t : EReal)) xStar =
      {WithLp.toLp 2 (postPeakAssetDrawdown τPeak r t)} := by
  have hact : activePeakSet r xStar t = {τPeak t} := by
    ext τ; rw [mem_activePeakSet_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hτ, hsup⟩ ↦ by_contra fun hne ↦ (huniq τ hτ hne).ne
      (hsup.trans ((isPeakSelector_iff.mp hpeak) t).2.symm),
      fun h ↦ h ▸ (isPeakSelector_iff.mp hpeak) t⟩
  rw [subdifferential_portfolioDrawdown_eq, hact, Finset.coe_singleton, Set.image_singleton,
    convexHull_singleton, postPeakDrawdownVec_peak]

/-! ### Drawdown $f$-Betas, Weighted Drawdown CAPM, and Unique-Peak Specialization -/

/-- **$f$-Drawdown Beta** defined on strict `postPeakAssetDrawdown`. -/
noncomputable def drawdownFBeta {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : ℝ :=
  (∑ t : Fin T, qStar t * postPeakAssetDrawdown τPeak r t i) /
    singlePathFDivRisk φ δ (portfolioDrawdown r xStar)

/-- Definitional equality for `drawdownFBeta`. -/
lemma drawdownFBeta_def {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) : drawdownFBeta φ δ τPeak r xStar qStar = fun i ↦
      (∑ t : Fin T, qStar t * postPeakAssetDrawdown τPeak r t i) /
        singlePathFDivRisk φ δ (portfolioDrawdown r xStar) := by rfl

/-- Coordinate evaluation of `drawdownFBeta`. -/
@[simp, grind =] lemma drawdownFBeta_apply {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : drawdownFBeta φ δ τPeak r xStar qStar i =
      (∑ t : Fin T, qStar t * postPeakAssetDrawdown τPeak r t i) /
        singlePathFDivRisk φ δ (portfolioDrawdown r xStar) := by rfl

/-- **Hellinger-Drawdown Beta** induced by `hellingerHalfGen`. -/
noncomputable def hellingerDrawdownBeta {T I : ℕ} [NeZero T] (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : ℝ :=
  drawdownFBeta hellingerHalfGen δ τPeak r xStar qStar i

/-- Definitional equality for `hellingerDrawdownBeta`. -/
lemma hellingerDrawdownBeta_def {T I : ℕ} [NeZero T] (δ : ℝ) (τPeak : Fin T → Fin T)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ) :
    hellingerDrawdownBeta δ τPeak r xStar qStar =
      drawdownFBeta hellingerHalfGen δ τPeak r xStar qStar := by rfl

/-- Coordinate evaluation of `hellingerDrawdownBeta`. -/
@[simp, grind =] lemma hellingerDrawdownBeta_apply {T I : ℕ} [NeZero T] (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) : hellingerDrawdownBeta δ τPeak r xStar qStar i =
      drawdownFBeta hellingerHalfGen δ τPeak r xStar qStar i := by rfl

/-- Peak-averaged $f$-Drawdown Beta induced by convex peak weights `w : Fin T → Fin T → ℝ`. -/
noncomputable def weightedDrawdownFBeta {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (w : Fin T → Fin T → ℝ) (i : Fin I) : ℝ :=
  (∑ t : Fin T, qStar t * ∑ τ : Fin T, w t τ * (postPeakDrawdownVec r t τ).ofLp i) /
    singlePathFDivRisk φ δ (portfolioDrawdown r xStar)

/-- Definitional equality for `weightedDrawdownFBeta`. -/
lemma weightedDrawdownFBeta_def {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (w : Fin T → Fin T → ℝ) : weightedDrawdownFBeta φ δ r xStar qStar w = fun i ↦
      (∑ t : Fin T, qStar t * ∑ τ : Fin T, w t τ * (postPeakDrawdownVec r t τ).ofLp i) /
        singlePathFDivRisk φ δ (portfolioDrawdown r xStar) := by rfl

/-- Coordinate evaluation of `weightedDrawdownFBeta`. -/
@[simp, grind =] lemma weightedDrawdownFBeta_apply {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (w : Fin T → Fin T → ℝ) (i : Fin I) : weightedDrawdownFBeta φ δ r xStar qStar w i =
      (∑ t : Fin T, qStar t * ∑ τ : Fin T, w t τ * (postPeakDrawdownVec r t τ).ofLp i) /
        singlePathFDivRisk φ δ (portfolioDrawdown r xStar) := by rfl

/-- Indicator peak weights specialize `weightedDrawdownFBeta` to `drawdownFBeta`. -/
theorem weightedDrawdownFBeta_ite_eq_drawdownFBeta {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (τPeak : Fin T → Fin T) (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (qStar : Fin T → ℝ) (i : Fin I) :
    weightedDrawdownFBeta φ δ r xStar qStar
        (fun t τ ↦ @ite ℝ (τ = τPeak t) (Classical.propDecidable _) 1 0) i =
      drawdownFBeta φ δ τPeak r xStar qStar i := by
  classical
  simp [weightedDrawdownFBeta_apply, drawdownFBeta_apply, postPeakDrawdownVec_ofLp,
    postPeakAssetDrawdown_apply]

private lemma sum_weighted_postPeak_mul_xStar {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (w : Fin T → Fin T → ℝ)
    (hsupp : ∀ t τ : Fin T, w t τ ≠ 0 → τ ∈ activePeakSet r xStar t)
    (hsum1 : ∀ t : Fin T, ∑ τ : Fin T, w t τ = 1) (t : Fin T) :
    ∑ τ : Fin T, w t τ * ∑ i : Fin I, (postPeakDrawdownVec r t τ).ofLp i * xStar.ofLp i =
      portfolioDrawdown r xStar t := by
  trans ∑ τ : Fin T, w t τ * portfolioDrawdown r xStar t
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hw0 : w t τ = 0
    · simp [hw0]
    · obtain ⟨hle, hsup⟩ := mem_activePeakSet_iff.mp (hsupp t τ hw0)
      rw [← inner_toLp_eq_sum _ xStar, inner_postPeakDrawdownVec_of_le r hle xStar,
        portfolioDrawdown_apply, marketDrawdown_apply, hsup]
  · rw [← Finset.sum_mul, hsum1 t, one_mul]

/-- Portfolio-weighted sum of `weightedDrawdownFBeta` equals `1` whenever `w t` sums to `1` and is
supported on `activePeakSet r xStar t`, and `qStar` attains nonzero drawdown risk. -/
theorem sum_mul_weightedDrawdownFBeta_eq_one {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (w : Fin T → Fin T → ℝ)
    (hsupp : ∀ t τ : Fin T, w t τ ≠ 0 → τ ∈ activePeakSet r xStar t)
    (hsum1 : ∀ t : Fin T, ∑ τ : Fin T, w t τ = 1)
    (hatt : singlePathFDivRisk φ δ (portfolioDrawdown r xStar) =
      ∑ t : Fin T, qStar t * portfolioDrawdown r xStar t)
    (hnz : singlePathFDivRisk φ δ (portfolioDrawdown r xStar) ≠ 0) :
    ∑ i : Fin I, xStar.ofLp i * weightedDrawdownFBeta φ δ r xStar qStar w i = 1 := by
  simp only [weightedDrawdownFBeta_apply, mul_div_assoc', ← Finset.sum_div]
  rw [show (∑ i : Fin I, xStar.ofLp i * ∑ t : Fin T, qStar t *
      ∑ τ : Fin T, w t τ * (postPeakDrawdownVec r t τ).ofLp i) =
      singlePathFDivRisk φ δ (portfolioDrawdown r xStar) by
    rw [hatt]; simp_rw [← sum_weighted_postPeak_mul_xStar r xStar w hsupp hsum1]
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring, div_self hnz]

/-- Portfolio-weighted sum of `drawdownFBeta` equals `1` for every valid peak selector $\tau(t)$
whenever $q^\star$ attains a nonzero market drawdown risk. -/
theorem sum_mul_drawdownFBeta_eq_one {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    {τPeak : Fin T → Fin T} (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I))
    (hpeak : IsPeakSelector (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) τPeak)
    (qStar : Fin T → ℝ)
    (hatt : singlePathFDivRisk φ δ (portfolioDrawdown r xStar) =
      ∑ t : Fin T, qStar t * portfolioDrawdown r xStar t)
    (hnz : singlePathFDivRisk φ δ (portfolioDrawdown r xStar) ≠ 0) :
    ∑ i : Fin I, xStar.ofLp i * drawdownFBeta φ δ τPeak r xStar qStar i = 1 := by
  classical
  let w : Fin T → Fin T → ℝ := fun t τ ↦ if τ = τPeak t then 1 else 0
  have hsupp : ∀ t τ : Fin T, w t τ ≠ 0 → τ ∈ activePeakSet r xStar t := fun t τ hne ↦ by
    obtain rfl : τ = τPeak t := by_contra fun h ↦ hne (by simp [w, h])
    exact mem_activePeakSet_iff.mpr ((isPeakSelector_iff.mp hpeak) t)
  simpa [w] using
    sum_mul_weightedDrawdownFBeta_eq_one φ δ r xStar qStar w hsupp (fun t ↦ by simp [w]) hatt hnz

private lemma exists_convex_weights_of_mem_convexHull_finset_image {α E : Type*}
    [Fintype α] [AddCommGroup E] [Module ℝ E] {s : Finset α} {f : α → E} {v : E}
    (hv : v ∈ convexHull ℝ (f '' (s : Set α))) :
    ∃ w : α → ℝ, (∀ τ, 0 ≤ w τ) ∧ (∀ τ, τ ∉ s → w τ = 0) ∧
      (∑ τ : α, w τ = 1) ∧ ∑ τ : α, w τ • f τ = v := by
  classical
  let C : Set E := {u : E | ∃ w : α → ℝ, (∀ τ, 0 ≤ w τ) ∧ (∀ τ, τ ∉ s → w τ = 0) ∧
    (∑ τ : α, w τ = 1) ∧ ∑ τ : α, w τ • f τ = u}
  change v ∈ C; refine convexHull_min ?_ ?_ hv
  · rintro _ ⟨τ₀, hτ₀, rfl⟩
    exact ⟨fun τ ↦ if τ = τ₀ then 1 else 0, fun τ ↦ by dsimp only; split_ifs <;> norm_num,
      fun τ hτ ↦ by rw [ite_eq_right_iff]; exact fun h0 ↦ absurd (h0 ▸ hτ₀) hτ, by simp, by simp⟩
  · rintro _ ⟨w₁, h1_nn, h1_s, h1_1, rfl⟩ _ ⟨w₂, h2_nn, h2_s, h2_1, h2⟩ a b ha hb hab
    exact ⟨fun τ ↦ a * w₁ τ + b * w₂ τ,
      fun τ ↦ add_nonneg (mul_nonneg ha (h1_nn τ)) (mul_nonneg hb (h2_nn τ)),
      fun τ hτ ↦ by simp [h1_s τ hτ, h2_s τ hτ],
      by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1_1, h2_1, mul_one, hab],
      by simp only [← h2, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩

/-- **Multi-Peak Drawdown CAPM Optimality Theorem**: if $x^\star$ minimizes
$\rho_{\phi,\delta}(dd(x))$ subject to $\mathbb{E}[r(x)] \ge \bar{r} > 0$ with
$\rho_{\phi,\delta}(dd(x^\star)) > 0$, then (without assuming unique running peaks) there exist
$q^\star \in \mathcal{Q}_{\phi,\delta}(\bar{p})$ and active-peak convex weights $w_{t\tau} \ge 0$
($\sum_\tau w_{t\tau} = 1$, supported on `activePeakSet r xStar t`) with $\mathbb{E}[r(x^\star)] =
\bar{r}$, $\mathbb{E}[r^i] = \beta_{\phi,\delta}^{i,\mathrm{DD}}(w) \mathbb{E}[r(x^\star)]$, and
$\sum_{i=1}^I x_i^\star \beta_{\phi,\delta}^{i,\mathrm{DD}}(w) = 1$. -/
theorem drawdown_capm {T I : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hfeas : rBar ≤ empiricalPortfolioMeanReturn r xStar)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk φ δ (portfolioDrawdown r x))
      {x : EuclideanSpace ℝ (Fin I) | rBar ≤ empiricalPortfolioMeanReturn r x} xStar)
    (hrisk_pos : 0 < singlePathFDivRisk φ δ (portfolioDrawdown r xStar)) :
    ∃ (qStar : Fin T → ℝ) (w : Fin T → Fin T → ℝ),
      qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ ∧
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * portfolioDrawdown r xStar t)
        (fDivProbBall (uniformDist (Fin T)) φ δ) qStar ∧
      singlePathFDivRisk φ δ (portfolioDrawdown r xStar) =
        ∑ t : Fin T, qStar t * portfolioDrawdown r xStar t ∧
      (∀ t τ : Fin T, 0 ≤ w t τ) ∧
      (∀ t τ : Fin T, w t τ ≠ 0 → τ ∈ activePeakSet r xStar t) ∧
      (∀ t : Fin T, ∑ τ : Fin T, w t τ = 1) ∧
      empiricalPortfolioMeanReturn r xStar = rBar ∧
      (∀ i : Fin I, empiricalMeanReturn r i =
        weightedDrawdownFBeta φ δ r xStar qStar w i * empiricalPortfolioMeanReturn r xStar) ∧
      ∑ i : Fin I, xStar.ofLp i * weightedDrawdownFBeta φ δ r xStar qStar w i = 1 := by
  obtain ⟨lam, qStar, ξ, _, hcompl, hqStar_mem, hqStar_max, hqStar_att, hξ_mem, hsum_eq⟩ :=
    singlePathFDivRisk_kkt_subdiff hconv hlsc hbot hneg h1 hδ (convexOn_portfolioDrawdown r) hrBar
      (by simpa only [empiricalPortfolioMeanReturn_eq_sum_mul] using hfeas)
      (by simpa only [empiricalPortfolioMeanReturn_eq_sum_mul] using hmin)
  choose w hw_nn hw_supp hw_sum1 hw_vec using fun t ↦
    exists_convex_weights_of_mem_convexHull_finset_image
      ((subdifferential_portfolioDrawdown_eq r xStar t) ▸ hξ_mem t)
  have hcoord (i : Fin I) : ∑ t : Fin T, qStar t * ∑ τ : Fin T, w t τ *
      (postPeakDrawdownVec r t τ).ofLp i = lam * empiricalMeanReturn r i := by
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin I) ↦ v.ofLp i) hsum_eq
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] at h1'
    rw [h1']; refine Finset.sum_congr rfl fun t _ ↦ congrArg (qStar t * ·) ?_
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin I) ↦ v.ofLp i) (hw_vec t)
  have hsupp' : ∀ t τ : Fin T, w t τ ≠ 0 → τ ∈ activePeakSet r xStar t :=
    fun t τ hne ↦ by_contra fun hnm ↦ hne (hw_supp t τ hnm)
  have hsum_euler : singlePathFDivRisk φ δ (portfolioDrawdown r xStar) =
      lam * empiricalPortfolioMeanReturn r xStar := by
    rw [empiricalPortfolioMeanReturn_eq_sum_mul, hqStar_att]
    trans ∑ i : Fin I, (∑ t : Fin T, qStar t * ∑ τ : Fin T, w t τ *
        (postPeakDrawdownVec r t τ).ofLp i) * xStar.ofLp i
    · simp_rw [← sum_weighted_postPeak_mul_xStar r xStar w hsupp' hw_sum1]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun τ _ ↦ by ring
    · simp_rw [hcoord, mul_assoc]; rw [← Finset.mul_sum]
  have hret_pos : 0 < empiricalPortfolioMeanReturn r xStar := hrBar.trans_le hfeas
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hrisk_pos.ne' (by rw [hsum_euler, h0, zero_mul])
  have htight : empiricalPortfolioMeanReturn r xStar = rBar := by
    have hc := (mul_eq_zero.mp hcompl).resolve_left hlam_ne
    rw [← empiricalPortfolioMeanReturn_eq_sum_mul] at hc; linarith
  refine ⟨qStar, w, hqStar_mem, hqStar_max, hqStar_att, hw_nn, hsupp', hw_sum1, htight,
    fun i ↦ ?_, sum_mul_weightedDrawdownFBeta_eq_one φ δ r xStar qStar w hsupp' hw_sum1 hqStar_att
      hrisk_pos.ne'⟩
  rw [weightedDrawdownFBeta_apply, hcoord i, hsum_euler, div_mul_eq_mul_div]
  field_simp [hlam_ne, hret_pos.ne']

/-- **Unique-Peak Drawdown CAPM Corollary**: when the market cumulative return attains its running
maximum uniquely at $\tau(t)$ for every $t$, `drawdown_capm` reduces to `drawdownFBeta`. -/
theorem drawdown_capm_of_unique_peak {T I : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)} {τPeak : Fin T → Fin T}
    (hpeak : IsPeakSelector (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) τPeak)
    (hpeak_uniq : ∀ t : Fin T, ∀ τ : Fin T, τ ≤ t → τ ≠ τPeak t →
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) τ <
        cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) (τPeak t))
    (hfeas : rBar ≤ empiricalPortfolioMeanReturn r xStar)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk φ δ (portfolioDrawdown r x))
      {x : EuclideanSpace ℝ (Fin I) | rBar ≤ empiricalPortfolioMeanReturn r x} xStar)
    (hrisk_pos : 0 < singlePathFDivRisk φ δ (portfolioDrawdown r xStar)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * portfolioDrawdown r xStar t)
        (fDivProbBall (uniformDist (Fin T)) φ δ) qStar ∧
      singlePathFDivRisk φ δ (portfolioDrawdown r xStar) =
        ∑ t : Fin T, qStar t * portfolioDrawdown r xStar t ∧
      empiricalPortfolioMeanReturn r xStar = rBar ∧
      (∀ i : Fin I, empiricalMeanReturn r i =
        drawdownFBeta φ δ τPeak r xStar qStar i * empiricalPortfolioMeanReturn r xStar) ∧
      ∑ i : Fin I, xStar.ofLp i * drawdownFBeta φ δ τPeak r xStar qStar i = 1 := by
  obtain ⟨qStar, w, hq, hmax, hatt, _, hsupp, hsum1, htight, hcapm, hbeta1⟩ :=
    drawdown_capm hconv hlsc hbot hneg h1 hδ r hrBar hfeas hmin hrisk_pos
  have hw_eq : w = fun t τ ↦ @ite ℝ (τ = τPeak t) (Classical.propDecidable _) 1 0 := by
    ext t τ; have hw0 : ∀ σ ≠ τPeak t, w t σ = 0 := fun σ hne ↦ by_contra fun hnz ↦
      let ⟨hle, hsup⟩ := mem_activePeakSet_iff.mp (hsupp t σ hnz)
      (hpeak_uniq t σ hle hne).ne (hsup.trans ((isPeakSelector_iff.mp hpeak) t).2.symm)
    split_ifs with hτ
    · subst hτ; have hs := hsum1 t
      rw [← Finset.add_sum_erase Finset.univ (w t) (Finset.mem_univ _),
        Finset.sum_eq_zero fun σ hσ ↦ hw0 σ (Finset.ne_of_mem_erase hσ)] at hs; linarith
    · exact hw0 τ hτ
  simp only [hw_eq, weightedDrawdownFBeta_ite_eq_drawdownFBeta] at hcapm hbeta1
  exact ⟨qStar, hq, hmax, hatt, htight, hcapm, hbeta1⟩

/-- **Hellinger-Drawdown Beta CAPM Corollary**: specializing `drawdown_capm_of_unique_peak` to
`hellingerHalfGen` (`\eqref{hbeta_drawdown}`, `main_revised.tex` L729) yields an optimal
Hellinger-ball perturbation `qStar` pricing every security via `hellingerDrawdownBeta` without
auxiliary regularity hypotheses. -/
theorem hellingerDrawdownBeta_capm {T I : ℕ} [NeZero T] {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)} {τPeak : Fin T → Fin T}
    (hpeak : IsPeakSelector (fun τ ↦ ∑ i : Fin I, r τ i * xStar.ofLp i) τPeak)
    (hpeak_uniq : ∀ t : Fin T, ∀ τ : Fin T, τ ≤ t → τ ≠ τPeak t →
      cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) τ <
        cumReturn (fun s ↦ ∑ i : Fin I, r s i * xStar.ofLp i) (τPeak t))
    (hfeas : rBar ≤ empiricalPortfolioMeanReturn r xStar)
    (hmin : IsMinOn (fun x ↦ singlePathFDivRisk hellingerHalfGen δ (portfolioDrawdown r x))
      {x : EuclideanSpace ℝ (Fin I) | rBar ≤ empiricalPortfolioMeanReturn r x} xStar)
    (hrisk_pos :
      0 < singlePathFDivRisk hellingerHalfGen δ (portfolioDrawdown r xStar)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) hellingerHalfGen δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * portfolioDrawdown r xStar t)
        (fDivProbBall (uniformDist (Fin T)) hellingerHalfGen δ) qStar ∧
      singlePathFDivRisk hellingerHalfGen δ (portfolioDrawdown r xStar) =
        ∑ t : Fin T, qStar t * portfolioDrawdown r xStar t ∧
      empiricalPortfolioMeanReturn r xStar = rBar ∧
      (∀ i : Fin I, empiricalMeanReturn r i =
        hellingerDrawdownBeta δ τPeak r xStar qStar i * empiricalPortfolioMeanReturn r xStar) ∧
      ∑ i : Fin I, xStar.ofLp i * hellingerDrawdownBeta δ τPeak r xStar qStar i = 1 := by
  obtain ⟨hconv, hlsc, hbot, hneg, h1⟩ := hellingerHalfGen_reg
  obtain ⟨qStar, hq, hmax, hatt, htight, hcapm, hbeta1⟩ :=
    drawdown_capm_of_unique_peak hconv hlsc hbot hneg h1 hδ r hrBar hpeak hpeak_uniq hfeas hmin
      hrisk_pos
  exact ⟨qStar, hq, hmax, hatt, htight,
    fun i ↦ by rw [hellingerDrawdownBeta_apply]; exact hcapm i,
    by simp_rw [hellingerDrawdownBeta_apply]; exact hbeta1⟩

/-! ### Tied-Peak Sharpness Counterexample and Two-Asset Total-Variation Witness -/

private lemma fin3_tvPhi_dd_opt {δ c : ℝ} (hδ : 0 ≤ δ) (r : Fin 3 → Fin 2 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 2)) (qStar : Fin 3 → ℝ)
    (hq : qStar ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ) (hq2 : qStar 2 = 1 / 3 + δ)
    (hd0 : portfolioDrawdown r xStar 0 = 0) (hd1 : portfolioDrawdown r xStar 1 = 0)
    (hd2 : portfolioDrawdown r xStar 2 = c) :
    IsMaxOn (fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * portfolioDrawdown r xStar t)
      (fDivProbBall (uniformDist (Fin 3)) tvPhi δ) qStar ∧
    singlePathFDivRisk tvPhi δ (portfolioDrawdown r xStar) = (1 / 3 + δ) * c := by
  have hub : ∀ q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ,
      ∑ t : Fin 3, q t * portfolioDrawdown r xStar t ≤ (1 / 3 + δ) * c := fun q hq' ↦ by
    have hq'2 := tvPhi_fin3_q2_le hq'; rw [Fin.sum_univ_three, hd0, hd1, hd2]
    nlinarith [show 0 ≤ c from hd2 ▸ marketDrawdown_nonneg _ 2]
  have hatt : ∑ t : Fin 3, qStar t * portfolioDrawdown r xStar t = (1 / 3 + δ) * c := by
    rw [Fin.sum_univ_three, hd0, hd1, hd2, hq2]; ring
  exact ⟨fun q hq' ↦ (hub q hq').trans_eq hatt.symm,
    fin3_tvPhi_risk_eq_of_attained hδ _ qStar hq hatt hub⟩

private lemma fin3_tvPhi_drawdown_lb {δ : ℝ} (hδ : 0 ≤ δ) (r : Fin 3 → Fin 2 → ℝ)
    {q : Fin 3 → ℝ} (hq : q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ) (hq2 : 0 ≤ q 2)
    (x : EuclideanSpace ℝ (Fin 2)) {b : ℝ} (hb : b ≤ portfolioDrawdown r x 2) :
    q 2 * b ≤ singlePathFDivRisk tvPhi δ (portfolioDrawdown r x) := by
  have hle := fin3_le_singlePathFDivRisk_tvPhi hδ (portfolioDrawdown r x) hq
  have hq_nn := (mem_fDivProbBall_iff.mp hq).1.nonneg
  have hn (t : Fin 3) : 0 ≤ portfolioDrawdown r x t := marketDrawdown_nonneg _ t
  rw [Fin.sum_univ_three] at hle; nlinarith [hq_nn 0, hq_nn 1, hn 0, hn 1]

private lemma fin3_sup_eq_of_le {f : Fin 3 → ℝ} {t : Fin 3} (k : Fin 3) (hk : k ≤ t)
    (h0 : f 0 ≤ f k) (h1 : f 1 ≤ f k) (h2 : f 2 ≤ f k) :
    (Finset.Iic t).sup' Finset.nonempty_Iic f = f k :=
  le_antisymm (Finset.sup'_le _ _ fun τ _ ↦ by fin_cases τ <;> assumption)
    (Finset.le_sup' _ (Finset.mem_Iic.mpr hk))

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (t : Fin 3) :
    P t := by fin_cases t <;> [exact h0; exact h1; exact h2]

private lemma fin3_Iic_0 : Finset.Iic (0 : Fin 3) = {0} := by decide
private lemma fin3_Iic_1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
private lemma fin3_Iic_2 : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
private lemma fin3_Ioc_12 : Finset.Ioc (1 : Fin 3) 2 = {2} := by decide

/-- **Tied-Peak Sharpness Counterexample**: on a 2-asset, 3-period total-variation market
($\delta = 1/2$, $r_0 = (4,2), r_1 = (-2,2), r_2 = (0,-2)$, $\bar{r} = 2/3$, $x^\star = (1/2,1/2)$),
$w^M = (3, 3, 2)$ has a running-peak tie at $t = 1$. Every hypothesis of `drawdown_capm` holds, yet
for EVERY `IsPeakSelector` $\tau_{\mathrm{peak}}$ and EVERY optimal $q^\star \in \arg\max$,
single-selector `drawdownFBeta` violates the Drawdown CAPM equation for some asset $i$. -/
theorem drawdown_capm_tied_peak_counterexample :
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let r : Fin 3 → Fin 2 → ℝ := fun t ↦
      if t = 0 then ![4, 2] else if t = 1 then ![-2, 2] else ![0, -2]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let rM : Fin 3 → ℝ := fun τ ↦ ∑ i : Fin 2, r τ i * xStar.ofLp i
    empiricalPortfolioMeanReturn r xStar = 2 / 3 ∧
      IsMinOn (fun x ↦ singlePathFDivRisk φ (1 / 2) (portfolioDrawdown r x))
        {x : EuclideanSpace ℝ (Fin 2) | 2 / 3 ≤ empiricalPortfolioMeanReturn r x} xStar ∧
      0 < singlePathFDivRisk φ (1 / 2) (portfolioDrawdown r xStar) ∧
      cumReturn rM 0 = 3 ∧ cumReturn rM 1 = 3 ∧ cumReturn rM 2 = 2 ∧
      ∀ (τPeak : Fin 3 → Fin 3) (qStar : Fin 3 → ℝ), IsPeakSelector rM τPeak →
        qStar ∈ fDivProbBall (uniformDist (Fin 3)) φ (1 / 2) →
        IsMaxOn (fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * portfolioDrawdown r xStar t)
          (fDivProbBall (uniformDist (Fin 3)) φ (1 / 2)) qStar →
        ∃ i : Fin 2, empiricalMeanReturn r i ≠
          drawdownFBeta φ (1 / 2) τPeak r xStar qStar i * empiricalPortfolioMeanReturn r xStar := by
  intro φ r xStar rM
  have hφ_eq : φ = tvPhi := tvPhi_def.symm
  let qSym : Fin 3 → ℝ := ![1 / 12, 1 / 12, 5 / 6]
  have hqSym : qSym ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 2) := tvPhi_fin3_mem
    (fun t ↦ by fin_cases t <;> norm_num [qSym]) (by norm_num [qSym]) (by norm_num [qSym])
  have hmean0 : empiricalMeanReturn r 0 = 2 / 3 := by simp [Fin.sum_univ_three, r]; norm_num
  have hmean1 : empiricalMeanReturn r 1 = 2 / 3 := by simp [Fin.sum_univ_three, r]; norm_num
  have hret_x (x : EuclideanSpace ℝ (Fin 2)) :
      empiricalPortfolioMeanReturn r x = (2 / 3) * (x.ofLp 0 + x.ofLp 1) := by
    rw [empiricalPortfolioMeanReturn_eq_sum_mul, Fin.sum_univ_two, hmean0, hmean1]; ring
  have hpmean : empiricalPortfolioMeanReturn r xStar = 2 / 3 := by
    rw [hret_x]; dsimp [xStar]; norm_num
  have hcum0 : cumReturn rM 0 = 3 := by simp [rM, r, xStar]; norm_num
  have hcum1 : cumReturn rM 1 = 3 := by simp [fin3_Iic_1, rM, r, xStar]; norm_num
  have hcum2 : cumReturn rM 2 = 2 := by
    simp [fin3_Iic_2, Fin.sum_univ_three, rM, r, xStar]; norm_num
  have hsup_eq (t : Fin 3) : (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) = 3 := by
    rw [← hcum0]; exact fin3_sup_eq_of_le 0 (Fin.zero_le t) le_rfl
      (by rw [hcum1, hcum0]) (by rw [hcum2, hcum0]; norm_num)
  have hdd_eq (t : Fin 3) : portfolioDrawdown r xStar t = 3 - cumReturn rM t := by
    rw [portfolioDrawdown_apply, marketDrawdown_apply, hsup_eq]
  have hdd0 : portfolioDrawdown r xStar 0 = 0 := by rw [hdd_eq, hcum0]; norm_num
  have hdd1 : portfolioDrawdown r xStar 1 = 0 := by rw [hdd_eq, hcum1]; norm_num
  have hdd2 : portfolioDrawdown r xStar 2 = 1 := by rw [hdd_eq, hcum2]; norm_num
  obtain ⟨_, hrisk_star⟩ := fin3_tvPhi_dd_opt (by norm_num) r xStar qSym hqSym
    (by norm_num [qSym]) hdd0 hdd1 hdd2
  norm_num only at hrisk_star; rw [← hφ_eq] at hrisk_star
  refine ⟨hpmean, fun x hx ↦ ?_, by rw [hrisk_star]; norm_num, hcum0, hcum1, hcum2,
    fun τPeak qStar hpeak hq hq_max ↦ ?_⟩
  · have h01 (k : Fin 3) (hk : k ≤ 2) : cumReturn (fun s ↦ ∑ i, r s i * x.ofLp i) k -
        cumReturn (fun s ↦ ∑ i, r s i * x.ofLp i) 2 ≤ portfolioDrawdown r x 2 :=
      sub_le_sub_right (Finset.le_sup' _ (Finset.mem_Iic.mpr hk)) _
    have h0 := h01 0 (Fin.zero_le 2); have h1 := h01 1 (by decide)
    simp only [cumReturn_apply, fin3_Iic_0, fin3_Iic_1, fin3_Iic_2, Finset.sum_singleton,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Fin.sum_univ_three, Fin.sum_univ_two]
      at h0 h1; dsimp [r] at h0 h1
    have hlb := fin3_tvPhi_drawdown_lb (by norm_num) r hqSym (by norm_num [qSym]) x
      (by linarith : x.ofLp 0 + x.ofLp 1 ≤ portfolioDrawdown r x 2)
    dsimp [qSym] at hlb; dsimp only; rw [hrisk_star, hφ_eq]; rw [Set.mem_ofPred_eq, hret_x] at hx
    exact (by linarith : (5 / 6 : ℝ) ≤ _).trans hlb
  · have hq2_eq : qStar 2 = 5 / 6 := by
      have hm := hq_max (by simpa only [← hφ_eq] using hqSym)
      dsimp only [Set.mem_ofPred_eq] at hm
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hdd0, hdd1, hdd2] at hm
      have hq2 := tvPhi_fin3_q2_le (by simpa only [← hφ_eq] using hq)
      norm_num [qSym] at hm; linarith
    have hq_nn := (mem_fDivProbBall_iff.mp hq).1.nonneg
    have hq_sum : qStar 0 + qStar 1 + qStar 2 = 1 := by
      simpa [Fin.sum_univ_three] using (mem_fDivProbBall_iff.mp hq).1.sum_eq_one
    have hq1_le : qStar 1 ≤ 1 / 6 := by linarith [hq_nn 0]
    have hτ0 : τPeak 0 = 0 := le_antisymm ((isPeakSelector_iff.mp hpeak) 0).1 (Fin.zero_le _)
    have hτ1 : τPeak 1 = 0 ∨ τPeak 1 = 1 :=
      (by decide : ∀ a : Fin 3, a ≤ 1 → a = 0 ∨ a = 1) _ ((isPeakSelector_iff.mp hpeak) 1).1
    have hτ2 : τPeak 2 = 0 ∨ τPeak 2 = 1 := by
      have h2 := ((isPeakSelector_iff.mp hpeak) 2).2; rw [hsup_eq 2] at h2
      exact (by decide : ∀ a : Fin 3, a ≠ 2 → a = 0 ∨ a = 1) _ fun h ↦ by
        rw [h, hcum2] at h2; norm_num at h2
    have hdd0_eq (i : Fin 2) : postPeakAssetDrawdown τPeak r 0 i = 0 := by simp [hτ0]
    have hdd1_0_le : postPeakAssetDrawdown τPeak r 1 0 ≤ 2 := by
      rcases hτ1 with h | h <;> simp [h, show Finset.Ioc (0 : Fin 3) 1 = {1} by decide, r]
    have hdd1_1_le : postPeakAssetDrawdown τPeak r 1 1 ≤ 0 := by
      rcases hτ1 with h | h <;> simp [h, show Finset.Ioc (0 : Fin 3) 1 = {1} by decide, r]
    rcases hτ2 with h20 | h21
    · refine ⟨1, fun heq ↦ ?_⟩
      have hdd2_1 : postPeakAssetDrawdown τPeak r 2 1 = 0 := by
        rw [postPeakAssetDrawdown_apply, h20, show Finset.Ioc (0 : Fin 3) 2 = {1, 2} by decide,
          Finset.sum_pair (by decide)]; dsimp [r]; norm_num
      have hnum : ∑ t : Fin 3, qStar t * postPeakAssetDrawdown τPeak r t 1 ≤ 0 := by
        rw [Fin.sum_univ_three, hdd0_eq 1, hdd2_1]; nlinarith [hq_nn 1]
      rw [drawdownFBeta_apply, hrisk_star, hmean1, hpmean] at heq; linarith
    · refine ⟨0, fun heq ↦ ?_⟩
      have hdd2_0 : postPeakAssetDrawdown τPeak r 2 0 = 0 := by
        rw [postPeakAssetDrawdown_apply, h21, fin3_Ioc_12, Finset.sum_singleton]
        dsimp [r]; norm_num
      have hnum : ∑ t : Fin 3, qStar t * postPeakAssetDrawdown τPeak r t 0 ≤ 1 / 3 := by
        rw [Fin.sum_univ_three, hdd0_eq 0, hdd2_0]; nlinarith [hq_nn 1]
      rw [drawdownFBeta_apply, hrisk_star, hmean0, hpmean] at heq; linarith

/-- **Concrete Two-Asset Drawdown-CAPM Witness**: on a 2-asset, 3-period total-variation market
($\delta = 1/3 > 0$, $r_0 = (0,4), r_1 = (2,6), r_2 = (-1,-5)$, $\bar{r} = 1$,
$x^\star = (1/2,1/2)$, $\tau_{\mathrm{peak}} = (0,1,1)$), every hypothesis of `drawdown_capm` and
`drawdown_capm_of_unique_peak` holds simultaneously with optimal risk `2`,
$q^\star = (1/6,1/6,2/3)$, and distinct betas `1/3` and `5/3`. -/
theorem drawdown_capm_two_asset_witness :
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let r : Fin 3 → Fin 2 → ℝ := fun t ↦
      if t = 0 then ![0, 4] else if t = 1 then ![2, 6] else ![-1, -5]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let τPeak : Fin 3 → Fin 3 := ![0, 1, 1]
    let qStar : Fin 3 → ℝ := ![1 / 6, 1 / 6, 2 / 3]
    let rM : Fin 3 → ℝ := fun τ ↦ ∑ i : Fin 2, r τ i * xStar.ofLp i
    empiricalMeanReturn r 0 = 1 / 3 ∧ empiricalMeanReturn r 1 = 5 / 3 ∧
      empiricalPortfolioMeanReturn r xStar = 1 ∧ IsPeakSelector rM τPeak ∧
      (∀ t τ : Fin 3, τ ≤ t → τ ≠ τPeak t → cumReturn rM τ < cumReturn rM (τPeak t)) ∧
      singlePathFDivRisk φ (1 / 3) (portfolioDrawdown r xStar) = 2 ∧
      IsMinOn (fun x ↦ singlePathFDivRisk φ (1 / 3) (portfolioDrawdown r x))
        {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ empiricalPortfolioMeanReturn r x} xStar ∧
      qStar ∈ fDivProbBall (uniformDist (Fin 3)) φ (1 / 3) ∧
      IsMaxOn (fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * portfolioDrawdown r xStar t)
        (fDivProbBall (uniformDist (Fin 3)) φ (1 / 3)) qStar ∧
      drawdownFBeta φ (1 / 3) τPeak r xStar qStar 0 = 1 / 3 ∧
      drawdownFBeta φ (1 / 3) τPeak r xStar qStar 1 = 5 / 3 ∧
      (∀ i : Fin 2, empiricalMeanReturn r i =
        drawdownFBeta φ (1 / 3) τPeak r xStar qStar i * empiricalPortfolioMeanReturn r xStar) ∧
      ∑ i : Fin 2, xStar.ofLp i * drawdownFBeta φ (1 / 3) τPeak r xStar qStar i = 1 := by
  intro φ r xStar τPeak qStar rM
  have hφ_eq : φ = tvPhi := tvPhi_def.symm
  have hq_mem : qStar ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3) := tvPhi_fin3_mem
    (fun t ↦ by fin_cases t <;> norm_num [qStar]) (by norm_num [qStar]) (by norm_num [qStar])
  have hmean0 : empiricalMeanReturn r 0 = 1 / 3 := by simp [Fin.sum_univ_three, r]; norm_num
  have hmean1 : empiricalMeanReturn r 1 = 5 / 3 := by simp [Fin.sum_univ_three, r]; norm_num
  have hret_x (x : EuclideanSpace ℝ (Fin 2)) :
      empiricalPortfolioMeanReturn r x = (1 / 3) * x.ofLp 0 + (5 / 3) * x.ofLp 1 := by
    rw [empiricalPortfolioMeanReturn_eq_sum_mul, Fin.sum_univ_two, hmean0, hmean1]
  have hpmean : empiricalPortfolioMeanReturn r xStar = 1 := by rw [hret_x]; dsimp [xStar]; norm_num
  have hcum0 : cumReturn rM 0 = 2 := by simp [rM, r, xStar]; norm_num
  have hcum1 : cumReturn rM 1 = 6 := by simp [fin3_Iic_1, rM, r, xStar]; norm_num
  have hcum2 : cumReturn rM 2 = 3 := by
    simp [fin3_Iic_2, Fin.sum_univ_three, rM, r, xStar]; norm_num
  have hsup0 : (Finset.Iic (0 : Fin 3)).sup' Finset.nonempty_Iic (cumReturn rM) = 2 := by
    simp only [fin3_Iic_0, Finset.sup'_singleton, hcum0]
  have hsup12 {t : Fin 3} (ht : 1 ≤ t) :
      (Finset.Iic t).sup' Finset.nonempty_Iic (cumReturn rM) = 6 := by
    rw [← hcum1]; exact fin3_sup_eq_of_le 1 ht
      (by rw [hcum0, hcum1]; norm_num) le_rfl (by rw [hcum2, hcum1]; norm_num)
  have hpeak : IsPeakSelector rM τPeak := isPeakSelector_iff.mpr (fin3_forall
    ⟨le_rfl, by rw [show τPeak 0 = 0 from rfl, hcum0, hsup0]⟩
    ⟨le_rfl, by rw [show τPeak 1 = 1 from rfl, hcum1, hsup12 le_rfl]⟩
    ⟨by decide, by rw [show τPeak 2 = 1 from rfl, hcum1, hsup12 (by decide)]⟩)
  have huniq : ∀ t τ : Fin 3, τ ≤ t → τ ≠ τPeak t →
      cumReturn rM τ < cumReturn rM (τPeak t) := fun t τ hτ hne ↦ by
    rcases (by decide : ∀ t τ : Fin 3, τ ≤ t → τ ≠ ![0, 1, 1] t →
        (t = 1 ∧ τ = 0) ∨ (t = 2 ∧ τ = 0) ∨ (t = 2 ∧ τ = 2)) t τ hτ hne with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show τPeak 1 = 1 from rfl, hcum0, hcum1]; norm_num
    · rw [show τPeak 2 = 1 from rfl, hcum0, hcum1]; norm_num
    · rw [show τPeak 2 = 1 from rfl, hcum2, hcum1]; norm_num
  have hdd0 : portfolioDrawdown r xStar 0 = 0 := by
    rw [portfolioDrawdown_apply, marketDrawdown_apply, hsup0, hcum0]; norm_num
  have hdd1 : portfolioDrawdown r xStar 1 = 0 := by
    rw [portfolioDrawdown_apply, marketDrawdown_apply, hsup12 le_rfl, hcum1]; norm_num
  have hdd2 : portfolioDrawdown r xStar 2 = 3 := by
    rw [portfolioDrawdown_apply, marketDrawdown_apply, hsup12 (by decide), hcum2]; norm_num
  obtain ⟨hmax_star, hrisk_star⟩ := fin3_tvPhi_dd_opt (by norm_num) r xStar qStar hq_mem
    (by norm_num [qStar]) hdd0 hdd1 hdd2
  norm_num only at hrisk_star; rw [← hφ_eq] at hrisk_star hmax_star
  have hb (i : Fin 2) :
      drawdownFBeta φ (1 / 3) τPeak r xStar qStar i = if i = 0 then 1 / 3 else 5 / 3 := by
    rw [drawdownFBeta_apply, hrisk_star, Fin.sum_univ_three]
    fin_cases i <;> simp only [postPeakAssetDrawdown_apply, show τPeak 0 = 0 from rfl,
      show τPeak 1 = 1 from rfl, show τPeak 2 = 1 from rfl, Finset.Ioc_self, fin3_Ioc_12,
      Finset.sum_empty, Finset.sum_singleton] <;> dsimp [qStar, r] <;> norm_num
  have hb0 : drawdownFBeta φ (1 / 3) τPeak r xStar qStar 0 = 1 / 3 := by simpa using hb 0
  have hb1 : drawdownFBeta φ (1 / 3) τPeak r xStar qStar 1 = 5 / 3 := by simpa using hb 1
  refine ⟨hmean0, hmean1, hpmean, hpeak, huniq, hrisk_star, fun x hx ↦ ?_, hφ_eq ▸ hq_mem,
    hmax_star, hb0, hb1, Fin.forall_fin_two.mpr
      ⟨by rw [hmean0, hb0, hpmean]; norm_num, by rw [hmean1, hb1, hpmean]; norm_num⟩,
    by rw [Fin.sum_univ_two, hb0, hb1]; dsimp [xStar]; norm_num⟩
  · have h1 : cumReturn (fun s ↦ ∑ i, r s i * x.ofLp i) 1 -
        cumReturn (fun s ↦ ∑ i, r s i * x.ofLp i) 2 ≤ portfolioDrawdown r x 2 :=
      sub_le_sub_right (Finset.le_sup' _ (Finset.mem_Iic.mpr (by decide : (1 : Fin 3) ≤ 2))) _
    simp only [cumReturn_apply, fin3_Iic_1, fin3_Iic_2,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Fin.sum_univ_three, Fin.sum_univ_two] at h1
    dsimp [r] at h1
    have hlb := fin3_tvPhi_drawdown_lb (by norm_num) r hq_mem (by norm_num [qStar]) x
      (by rw [hret_x]; linarith : 3 * empiricalPortfolioMeanReturn r x ≤ portfolioDrawdown r x 2)
    dsimp [qStar] at hlb; dsimp only; rw [hrisk_star, hφ_eq]; rw [Set.mem_ofPred_eq] at hx
    exact (by linarith : (2 : ℝ) ≤ _).trans hlb

end Papers.arxiv_2302_00452
