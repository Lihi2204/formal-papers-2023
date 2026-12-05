module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.Estimators
public import Papers.arxiv_2311_15128.Metrics
public import Papers.arxiv_2311_15128.SequentialHelpers

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Non-Parametric GLR-CuSum Test and False Alarm Analysis

Non-parametric generalized likelihood ratio CuSum (NGLR-CuSum) increment (`nglrIncrement`) in
`EReal`, test statistic (`nglrStat`), stopping rule (`nglrStoppingTime`), window-size growth
predicate (`SatisfiesNGLRWindowLower`), pre-change product likelihood-ratio moment condition
(`SatisfiesNGLRProdMoment`), threshold selection (`IsNGLRThreshold`), auxiliary stopping rule
(`nglrAuxStoppingTime`), and Lemma III.1 on asymptotic false alarm control
(`nglr_falseAlarmRate_asymptotic`), proved without subexponential window-growth or LOO
positivity assumptions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_15128.nglrIncrement`, `Papers.arxiv_2311_15128.nglrStat`,
  `Papers.arxiv_2311_15128.nglrStoppingTime`,
  `Papers.arxiv_2311_15128.SatisfiesNGLRWindowLower`,
  `Papers.arxiv_2311_15128.measurable_nglrIncrement`,
  `Papers.arxiv_2311_15128.measurable_nglrStat`,
  `Papers.arxiv_2311_15128.isStoppingTime_nglrStoppingTime`.
* `Papers.arxiv_2311_15128.SatisfiesNGLRProdMoment`,
  `Papers.arxiv_2311_15128.IsNGLRThreshold`,
  `Papers.arxiv_2311_15128.nglrAuxStoppingTime`,
  `Papers.arxiv_2311_15128.nglr_falseAlarmRate_asymptotic`.

## Source correspondence

From `main.tex`:

* `\label{eq:est_llr}`, `\label{eq:mb_lower}` (lines 395–410):
  `nglrIncrement`, `nglrStat`, `nglrStoppingTime`, `SatisfiesNGLRWindowLower`,
  `isStoppingTime_nglrStoppingTime`.
* `\label{lem:fa_loo_0}`, `\label{loo:choose_b_alpha_0}`
  (lines 417–431, 1150–1192): `SatisfiesNGLRProdMoment`, `IsNGLRThreshold`,
  `nglrAuxStoppingTime`, `nglr_falseAlarmRate_asymptotic`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

section NGLRTest

/-- Extended-real leave-one-out log-likelihood ratio increment
`Ẑ^{n,k}_i = erealLogRatio (p̂^{n,k}_{-i}(X_i)) (p₀(X_i))`. -/
noncomputable def nglrIncrement (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k n i : ℕ) (ω : TrajSpace d) : EReal :=
  erealLogRatio (looEstimate T k n i ω (seqObs d i ω)) (p₀ (seqObs d i ω))

theorem nglrIncrement_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k n i : ℕ) (ω : TrajSpace d) :
    nglrIncrement p₀ T k n i ω =
      erealLogRatio (looEstimate T k n i ω (seqObs d i ω)) (p₀ (seqObs d i ω)) := by rfl

@[simp, grind =] theorem nglrIncrement_apply (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k n i : ℕ) (ω : TrajSpace d) :
    nglrIncrement p₀ T k n i ω =
      erealLogRatio (looEstimate T k n i ω (seqObs d i ω)) (p₀ (seqObs d i ω)) := by rfl

/-- Non-parametric GLR-CuSum statistic `max_{(n - m)^+ < k ≤ n - 1} ∑_{i=k}^n Ẑ^{n,k}_i`
(`0` if `n ≤ 1` or `m ≤ 1`, since `(n - 1, n - 1]` is empty when `m = 1`). -/
noncomputable def nglrStat (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (m n : ℕ) (ω : TrajSpace d) : EReal :=
  if h : 1 < n ∧ 1 < m then
    (Finset.Ioc (n - m) (n - 1)).sup'
      ⟨n - 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ fun k ↦
      ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω
  else 0

theorem nglrStat_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (m n : ℕ) (ω : TrajSpace d) :
    nglrStat p₀ T m n ω = if h : 1 < n ∧ 1 < m then
      (Finset.Ioc (n - m) (n - 1)).sup'
        ⟨n - 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ fun k ↦
        ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω
    else 0 := by rfl

/-- Non-parametric GLR-CuSum stopping rule
`τ̂(b) = inf {n > 1 : (b : EReal) ≤ nglrStat p₀ T m n}`. -/
noncomputable def nglrStoppingTime (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (m : ℕ) (b : ℝ) (ω : TrajSpace d) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | 1 < n ∧ 1 < m ∧ (b : EReal) ≤ nglrStat p₀ T m n ω})

theorem nglrStoppingTime_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (m : ℕ) (b : ℝ) (ω : TrajSpace d) :
    nglrStoppingTime p₀ T m b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 < n ∧ 1 < m ∧ (b : EReal) ≤ nglrStat p₀ T m n ω}) := by rfl

/-- Window-size lower growth condition `1 < η` and `liminf_{b → ∞} m_b / b ≥ η / I` in `EReal`. -/
def SatisfiesNGLRWindowLower (I : ℝ) (m : ℝ → ℕ) (η : ℝ) : Prop :=
  1 < η ∧
    ((η / I : ℝ) : EReal) ≤
      Filter.liminf (fun b : ℝ ↦ (((m b : ℝ) / b : ℝ) : EReal)) Filter.atTop

theorem satisfiesNGLRWindowLower_def (I : ℝ) (m : ℝ → ℕ) (η : ℝ) :
    SatisfiesNGLRWindowLower I m η = (1 < η ∧
      ((η / I : ℝ) : EReal) ≤
        Filter.liminf (fun b : ℝ ↦ (((m b : ℝ) / b : ℝ) : EReal)) Filter.atTop) := by rfl

@[simp, grind =] theorem satisfiesNGLRWindowLower_iff {I : ℝ} {m : ℝ → ℕ} {η : ℝ} :
    SatisfiesNGLRWindowLower I m η ↔ 1 < η ∧
      ((η / I : ℝ) : EReal) ≤
        Filter.liminf (fun b : ℝ ↦ (((m b : ℝ) / b : ℝ) : EReal)) Filter.atTop := by rfl

/-- Any super-linear window `(m b : ℝ) / b → +∞` satisfies `SatisfiesNGLRWindowLower`. -/
theorem satisfiesNGLRWindowLower_of_tendsto_atTop {I : ℝ} {m : ℝ → ℕ} {η : ℝ} (hη : 1 < η)
    (ht : Tendsto (fun b : ℝ ↦ (m b : ℝ) / b) Filter.atTop Filter.atTop) :
    SatisfiesNGLRWindowLower I m η :=
  ⟨hη, Filter.le_liminf_of_le (f := Filter.atTop)
    (u := fun b : ℝ ↦ (((m b : ℝ) / b : ℝ) : EReal))
    (a := ((η / I : ℝ) : EReal))
    (h := ((ht.eventually_ge_atTop (η / I)).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h))⟩

/-- Any convergent-ratio window `(m b : ℝ) / b → L ≥ η / I` satisfies
`SatisfiesNGLRWindowLower`. -/
theorem satisfiesNGLRWindowLower_of_tendsto_nhds {I : ℝ} {m : ℝ → ℕ} {η L : ℝ} (hη : 1 < η)
    (hL : η / I ≤ L) (ht : Tendsto (fun b : ℝ ↦ (m b : ℝ) / b) Filter.atTop (𝓝 L)) :
    SatisfiesNGLRWindowLower I m η :=
  ⟨hη, (EReal.coe_le_coe_iff.mpr hL).trans_eq (EReal.tendsto_coe.mpr ht).liminf_eq.symm⟩

/-- Measurability of `nglrIncrement p₀ T k n i` with respect to `obsFiltration d n`. -/
theorem measurable_nglrIncrement {μ : Measure (ObsSpace d)} {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) (hp₀ : Measurable p₀)
    {k n i : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) (hkn : k < n) :
    Measurable[obsFiltration d n] (nglrIncrement p₀ T k n i) := by
  have hsamp : Measurable[obsFiltration d n] (looSample (α := ObsSpace d) k n i) :=
    @Measurable.of_eval _ _ _ (obsFiltration d n) _ _ fun j : Fin (n - k) ↦ by
      change Measurable[obsFiltration d n]
        (fun ω : TrajSpace d ↦ if k + j.1 < i then ω (k - 1 + j.1) else ω (k + j.1))
      split_ifs <;> exact measurable_eval_obsFiltration (by omega)
  have hobs : Measurable[obsFiltration d n] (seqObs d i) :=
    measurable_seqObs_obsFiltration (by omega) hin
  exact measurable_erealLogRatio.comp
    (((hT.measurable_uncurry (Nat.sub_pos_of_lt hkn)).comp (hsamp.prodMk hobs)).prodMk
      (hp₀.comp hobs))

/-- Measurability of `nglrStat p₀ T m n` with respect to `obsFiltration d n`. -/
theorem measurable_nglrStat {μ : Measure (ObsSpace d)} {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) (hp₀ : Measurable p₀) (m n : ℕ) :
    Measurable[obsFiltration d n] (nglrStat p₀ T m n) := by
  change Measurable[obsFiltration d n] (fun ω ↦ if h : 1 < n ∧ 1 < m then
    (Finset.Ioc (n - m) (n - 1)).sup'
      ⟨n - 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ fun k ↦
      ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω else 0)
  split_ifs with h
  · let hs : (Finset.Ioc (n - m) (n - 1)).Nonempty :=
      ⟨n - 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
    let F : ℕ → TrajSpace d → EReal := fun k ω ↦ ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω
    have hsup : (fun ω : TrajSpace d ↦ (Finset.Ioc (n - m) (n - 1)).sup'
          ⟨n - 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ fun k ↦
          ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω) =
        (Finset.Ioc (n - m) (n - 1)).sup' hs F :=
      funext fun ω ↦ (Finset.sup'_apply (C := fun _ : TrajSpace d ↦ EReal) hs F ω).symm
    rw [hsup]
    refine Finset.sup'_induction hs F
      (p := fun g : TrajSpace d → EReal ↦ Measurable[obsFiltration d n] g)
      (fun _ hf _ hg ↦ Measurable.sup hf hg) fun k hk ↦ ?_
    have hsum : (fun ω : TrajSpace d ↦ ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω) =
        ∑ i ∈ Finset.Icc k n, fun ω ↦ nglrIncrement p₀ T k n i ω :=
      funext fun ω ↦ (Finset.sum_apply ω (Finset.Icc k n) _).symm
    dsimp only [F]; rw [hsum]
    refine Finset.sum_induction _
      (fun g : TrajSpace d → EReal ↦ Measurable[obsFiltration d n] g)
      (fun _ _ hf hg ↦ Measurable.add hf hg)
      (@measurable_const EReal (TrajSpace d) _ (obsFiltration d n) 0)
      fun i hi ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    exact measurable_nglrIncrement hT hp₀ (by omega) hi1 hi2 (by omega)
  · exact @measurable_const EReal (TrajSpace d) _ (obsFiltration d n) 0

/-- `nglrStoppingTime p₀ T m b` is a stopping time with respect to `obsFiltration d`. -/
theorem isStoppingTime_nglrStoppingTime {μ : Measure (ObsSpace d)} {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) (hp₀ : Measurable p₀) (m : ℕ) (b : ℝ) :
    IsStoppingTime (obsFiltration d) (nglrStoppingTime p₀ T m b) := by
  intro N
  change MeasurableSet[obsFiltration d N]
    {ω : TrajSpace d | nglrStoppingTime p₀ T m b ω ≤ (N : WithTop ℕ)}
  have heq : {ω : TrajSpace d | nglrStoppingTime p₀ T m b ω ≤ (N : WithTop ℕ)} =
      ⋃ n ∈ Finset.Icc 2 N, {ω : TrajSpace d | 1 < m ∧ (b : EReal) ≤ nglrStat p₀ T m n ω} := by
    ext ω
    simp only [nglrStoppingTime_def, mem_ofPred_eq, sInf_natCast_le_iff, Finset.mem_Icc,
      mem_iUnion]
    exact ⟨fun ⟨n, hnN, hn2, hm1, hstat⟩ ↦ ⟨n, ⟨by omega, hnN⟩, hm1, hstat⟩,
      fun ⟨n, ⟨hn2, hnN⟩, hm1, hstat⟩ ↦ ⟨n, hnN, by omega, hm1, hstat⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun n hn ↦ ?_
  have h1m : MeasurableSet[obsFiltration d n] {ω : TrajSpace d | 1 < m} :=
    @MeasurableSet.const (TrajSpace d) (obsFiltration d n) (1 < m)
  exact (obsFiltration d).mono (Finset.mem_Icc.mp hn).2 _
    (h1m.inter (measurableSet_le (@measurable_const EReal (TrajSpace d) _ (obsFiltration d n) b)
      (measurable_nglrStat hT hp₀ m n)))

end NGLRTest

section FalseAlarmAnalysis

/-- Pre-change product likelihood-ratio moment bound `\eqref{eq:loo_fa_prod_assump}`. -/
def SatisfiesNGLRProdMoment (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (m : ℝ → ℕ) (ς : ℝ) : Prop :=
  0 < ς ∧
  ∀ᶠ b in Filter.atTop, 1 ≤ m b ∧ ∀ k : ℕ, 1 ≤ k →
    ∫⁻ ω, (Finset.Icc (k + 1) (k + m b)).sup
      (fun n ↦ ∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (looEstimate T k n i ω (seqObs d i ω) / p₀ (seqObs d i ω)))
      ∂iidSeqMeasure μ p₀ ≤ ENNReal.ofReal (b ^ ς)

theorem satisfiesNGLRProdMoment_def (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (m : ℝ → ℕ) (ς : ℝ) :
    SatisfiesNGLRProdMoment μ p₀ T m ς = (0 < ς ∧
      ∀ᶠ b in Filter.atTop, 1 ≤ m b ∧ ∀ k : ℕ, 1 ≤ k →
        ∫⁻ ω, (Finset.Icc (k + 1) (k + m b)).sup
          (fun n ↦ ∏ i ∈ Finset.Icc k n,
            ENNReal.ofReal (looEstimate T k n i ω (seqObs d i ω) / p₀ (seqObs d i ω)))
          ∂iidSeqMeasure μ p₀ ≤ ENNReal.ofReal (b ^ ς)) := by rfl

@[simp, grind =] theorem satisfiesNGLRProdMoment_iff {μ : Measure (ObsSpace d)}
    {p₀ : ObsSpace d → ℝ} {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    {m : ℝ → ℕ} {ς : ℝ} :
    SatisfiesNGLRProdMoment μ p₀ T m ς ↔ 0 < ς ∧
      ∀ᶠ b in Filter.atTop, 1 ≤ m b ∧ ∀ k : ℕ, 1 ≤ k →
        ∫⁻ ω, (Finset.Icc (k + 1) (k + m b)).sup
          (fun n ↦ ∏ i ∈ Finset.Icc k n,
            ENNReal.ofReal (looEstimate T k n i ω (seqObs d i ω) / p₀ (seqObs d i ω)))
          ∂iidSeqMeasure μ p₀ ≤ ENNReal.ofReal (b ^ ς) := by rfl

/-- Threshold selection equation `b_α - ς * log b_α = |log α| + log 8` with `1 ≤ b_α`
eventually as `α → 0⁺`. -/
def IsNGLRThreshold (ς : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 ≤ b α ∧ b α - ς * Real.log (b α) = |Real.log α| + Real.log 8

theorem isNGLRThreshold_def (ς : ℝ) (b : ℝ → ℝ) :
    IsNGLRThreshold ς b =
      (∀ᶠ α in 𝓝[>] (0 : ℝ),
        1 ≤ b α ∧ b α - ς * Real.log (b α) = |Real.log α| + Real.log 8) := by rfl

@[simp, grind =] theorem isNGLRThreshold_iff {ς : ℝ} {b : ℝ → ℝ} :
    IsNGLRThreshold ς b ↔
      ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 ≤ b α ∧ b α - ς * Real.log (b α) = |Real.log α| + Real.log 8 := by
  rfl

/-- Auxiliary window-restricted stopping time `τ_k(b)` starting at `k ≥ 1`. -/
noncomputable def nglrAuxStoppingTime (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k m : ℕ) (b : ℝ) (ω : TrajSpace d) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | k + 1 ≤ n ∧ n ≤ k + m ∧
      (b : EReal) ≤ ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω})

theorem nglrAuxStoppingTime_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k m : ℕ) (b : ℝ) (ω : TrajSpace d) :
    nglrAuxStoppingTime p₀ T k m b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | k + 1 ≤ n ∧ n ≤ k + m ∧
          (b : EReal) ≤ ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω}) := by rfl

/-- Lemma III.1: under `SatisfiesNGLRProdMoment` and `IsNGLRThreshold`,
eventually as `α → 0⁺`, `𝔼_∞[τ̂(b_α)] ≥ α⁻¹` and `FAR(τ̂(b_α)) ≤ α`, without subexponential
window-growth or LOO positivity hypotheses. -/
theorem nglr_falseAlarmRate_asymptotic {μ : Measure (ObsSpace d)} {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    {m : ℝ → ℕ} {b : ℝ → ℝ} {ς : ℝ}
    (hp₀ : IsProbDensity μ p₀) (hT : IsLOODensityEstimator μ T)
    (hprod : SatisfiesNGLRProdMoment μ p₀ T m ς)
    (hb : IsNGLRThreshold ς b) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal α⁻¹ ≤
        ∫⁻ ω, ENat.toENNReal (nglrStoppingTime p₀ T (m (b α)) (b α) ω) ∂iidSeqMeasure μ p₀ ∧
      falseAlarmRate μ p₀ (nglrStoppingTime p₀ T (m (b α)) (b α)) ≤ ENNReal.ofReal α := by
  let P₀ := iidSeqMeasure μ p₀
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  obtain ⟨hς, hprod_ev⟩ := hprod
  have ht_b : Tendsto b (𝓝[>] 0) atTop := by
    have ht_log : Tendsto (fun α : ℝ ↦ |Real.log α| + Real.log 8) (𝓝[>] 0) atTop :=
      (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' _ ?_ ht_log
    filter_upwards [hb] with α ⟨hb1, hbeq⟩
    linarith [mul_nonneg hς.le (Real.log_nonneg hb1)]
  have hp0_ae := ae_pos_seqObs_iid (d := d) hp₀ hp₀.measurable (ae_pos_of_isProbDensity hp₀)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), hb, ht_b.eventually hprod_ev,
    ht_b.eventually_gt_atTop 0] with α hα ⟨hb1, hbeq⟩ ⟨hm1, hprod_b⟩ hb_pos
  let mb := m (b α)
  let τ := nglrStoppingTime p₀ T mb (b α)
  let N : ℕ := Nat.floor (4 * α⁻¹)
  have hτ_st := isStoppingTime_nglrStoppingTime hT hp₀.measurable mb (b α)
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime hτ_st
  have hexp_eq : Real.exp (-b α) * (b α) ^ ς = α / 8 := by
    rw [Real.rpow_def_of_pos hb_pos, ← Real.exp_add]
    have harg : -b α + Real.log (b α) * ς = Real.log α - Real.log 8 := by
      rw [abs_of_neg (Real.log_neg hα.1 hα.2)] at hbeq; linarith
    rw [harg, Real.exp_sub, Real.exp_log hα.1, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  have htauk_le (k : ℕ) (hk1 : 1 ≤ k) :
      P₀ {ω | nglrAuxStoppingTime p₀ T k mb (b α) ω ≤ ((k + mb : ℕ) : WithTop ℕ)} ≤
        ENNReal.ofReal (α / 8) := by
    have hae_pos : ∀ᵐ ω ∂P₀, ∀ i ∈ Finset.Icc k (k + mb), 0 < p₀ (seqObs d i ω) := by
      simpa only [Finset.mem_coe] using
        (ae_ball_iff (Finset.countable_toSet (Finset.Icc k (k + mb)))).mpr fun i _ ↦ hp0_ae i
    have hpoint_ae : ∀ᵐ ω ∂P₀,
        ({ω' | nglrAuxStoppingTime p₀ T k mb (b α) ω' ≤
          ((k + mb : ℕ) : WithTop ℕ)}).indicator (1 : TrajSpace d → ℝ≥0∞) ω ≤
        ENNReal.ofReal (Real.exp (-b α)) *
          (Finset.Icc (k + 1) (k + mb)).sup fun n ↦ ∏ i ∈ Finset.Icc k n,
            ENNReal.ofReal (looEstimate T k n i ω (seqObs d i ω) / p₀ (seqObs d i ω)) := by
      filter_upwards [hae_pos] with ω hp0_w
      by_cases hω : ω ∈ {ω' | nglrAuxStoppingTime p₀ T k mb (b α) ω' ≤
          ((k + mb : ℕ) : WithTop ℕ)}
      · rw [indicator_of_mem hω, Pi.one_apply]
        simp only [nglrAuxStoppingTime_def, mem_ofPred_eq, sInf_natCast_le_iff] at hω
        obtain ⟨n₀, _, hn₀_1, hn₀_2, hsum_ge⟩ := hω
        have hn₀_mem : n₀ ∈ Finset.Icc (k + 1) (k + mb) := Finset.mem_Icc.mpr ⟨hn₀_1, hn₀_2⟩
        have hexp_le : ENNReal.ofReal (Real.exp (b α)) ≤
            ∏ i ∈ Finset.Icc k n₀,
              ENNReal.ofReal (looEstimate T k n₀ i ω (seqObs d i ω) / p₀ (seqObs d i ω)) := by
          rw [← EReal.exp_coe (b α)]
          refine (EReal.exp_monotone hsum_ge).trans ?_
          rw [exp_sum_ereal]
          refine (Finset.prod_congr rfl fun i hi ↦ ?_).le
          have hi_mb : i ∈ Finset.Icc k (k + mb) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hn₀_2⟩
          exact exp_erealLogRatio _ (hp0_w i hi_mb)
        calc (1 : ℝ≥0∞)
            = ENNReal.ofReal (Real.exp (-b α) * Real.exp (b α)) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
          _ = ENNReal.ofReal (Real.exp (-b α)) * ENNReal.ofReal (Real.exp (b α)) :=
              ENNReal.ofReal_mul (Real.exp_nonneg _)
          _ ≤ ENNReal.ofReal (Real.exp (-b α)) *
                ∏ i ∈ Finset.Icc k n₀,
                  ENNReal.ofReal (looEstimate T k n₀ i ω (seqObs d i ω) / p₀ (seqObs d i ω)) :=
              mul_le_mul_of_nonneg_left hexp_le zero_le
          _ ≤ ENNReal.ofReal (Real.exp (-b α)) *
                (Finset.Icc (k + 1) (k + mb)).sup fun n ↦ ∏ i ∈ Finset.Icc k n,
                  ENNReal.ofReal (looEstimate T k n i ω (seqObs d i ω) / p₀ (seqObs d i ω)) :=
              mul_le_mul_of_nonneg_left
                (Finset.le_sup (f := fun n ↦ ∏ i ∈ Finset.Icc k n,
                  ENNReal.ofReal (looEstimate T k n i ω (seqObs d i ω) / p₀ (seqObs d i ω)))
                  hn₀_mem)
                zero_le
      · rw [indicator_of_notMem hω]; exact zero_le
    have hmeas_aux : MeasurableSet
        {ω | nglrAuxStoppingTime p₀ T k mb (b α) ω ≤ ((k + mb : ℕ) : WithTop ℕ)} := by
      have heq_aux :
          {ω | nglrAuxStoppingTime p₀ T k mb (b α) ω ≤ ((k + mb : ℕ) : WithTop ℕ)} =
          ⋃ n ∈ Finset.Icc (k + 1) (k + mb),
            {ω | (b α : EReal) ≤ ∑ i ∈ Finset.Icc k n, nglrIncrement p₀ T k n i ω} := by
        ext ω; simp only [nglrAuxStoppingTime_def, mem_ofPred_eq, sInf_natCast_le_iff,
          Finset.mem_Icc, mem_iUnion]
        exact ⟨fun ⟨n, _, hn1, hn2, hsum⟩ ↦ ⟨n, ⟨hn1, hn2⟩, hsum⟩,
          fun ⟨n, ⟨hn1, hn2⟩, hsum⟩ ↦ ⟨n, hn2, hn1, hn2, hsum⟩⟩
      rw [heq_aux]
      refine Finset.measurableSet_biUnion _ fun n hn ↦
        measurableSet_le (α := EReal) measurable_const (Finset.measurable_sum _ fun i hi ↦ ?_)
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      exact (measurable_nglrIncrement hT hp₀.measurable hk1 hi1 hi2 (by omega)).mono
        ((obsFiltration d).le n) le_rfl
    rw [← lintegral_indicator_one hmeas_aux]
    refine (lintegral_mono_ae hpoint_ae).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_of_nonneg_left (hprod_b k hk1) zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hexp_eq])
  have hsub_union :
      {ω | τ ω ≤ (N : WithTop ℕ)} ⊆
      ⋃ k ∈ Finset.Icc 1 (N - 1),
        {ω | nglrAuxStoppingTime p₀ T k mb (b α) ω ≤ ((k + mb : ℕ) : WithTop ℕ)} := by
    intro ω hω
    simp only [τ, nglrStoppingTime_def, mem_ofPred_eq, sInf_natCast_le_iff] at hω
    obtain ⟨n₀, hn₀_le, hn₀_gt, hm_gt, hstat⟩ := hω
    rw [nglrStat_def, dite_eq_left ⟨hn₀_gt, hm_gt⟩] at hstat
    obtain ⟨k, hk_mem, hk_sum⟩ := (Finset.le_sup'_iff _).mp hstat
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk_mem
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [nglrAuxStoppingTime_def, sInf_natCast_le_iff]
    exact ⟨n₀, by omega, by omega, by omega, hk_sum⟩
  have hle_half : P₀ {ω | τ ω ≤ (N : WithTop ℕ)} ≤ ENNReal.ofReal (1 / 2) := by
    have hcard_le : ((Finset.Icc 1 (N - 1)).card : ℝ) * (α / 8) ≤ 1 / 2 := by
      have hc : ((Finset.Icc 1 (N - 1)).card : ℝ) ≤ (N : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : N - 1 + 1 - 1 ≤ N)
      have hN_le : (N : ℝ) ≤ 4 * α⁻¹ := Nat.floor_le (by linarith [inv_pos.mpr hα.1])
      have h_eq : (4 * α⁻¹) * (α / 8) = 1 / 2 := by
        rw [show (4 * α⁻¹) * (α / 8) = (4 / 8) * (α⁻¹ * α) by ring,
          inv_mul_cancel₀ hα.1.ne', mul_one]
        norm_num
      calc ((Finset.Icc 1 (N - 1)).card : ℝ) * (α / 8)
          ≤ (4 * α⁻¹) * (α / 8) :=
            mul_le_mul_of_nonneg_right (hc.trans hN_le) (div_nonneg hα.1.le (by norm_num))
        _ = 1 / 2 := h_eq
    calc P₀ {ω | τ ω ≤ (N : WithTop ℕ)}
        ≤ P₀ (⋃ k ∈ Finset.Icc 1 (N - 1),
            {ω | nglrAuxStoppingTime p₀ T k mb (b α) ω ≤ ((k + mb : ℕ) : WithTop ℕ)}) :=
          measure_mono hsub_union
      _ ≤ ∑ k ∈ Finset.Icc 1 (N - 1),
            P₀ {ω | nglrAuxStoppingTime p₀ T k mb (b α) ω ≤ ((k + mb : ℕ) : WithTop ℕ)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 (N - 1), ENNReal.ofReal (α / 8) :=
          Finset.sum_le_sum fun k hk ↦ htauk_le k (Finset.mem_Icc.mp hk).1
      _ = ((Finset.Icc 1 (N - 1)).card : ℝ≥0∞) * ENNReal.ofReal (α / 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((Finset.Icc 1 (N - 1)).card : ℝ) * (α / 8)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hcard_le
  have hgt_half : ENNReal.ofReal (1 / 2) ≤ P₀ {ω | (N : WithTop ℕ) < τ ω} := by
    have hcomp : {ω | (N : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (N : WithTop ℕ)}ᶜ := by
      ext ω; simp [not_le]
    have hstN : MeasurableSet {ω | τ ω ≤ (N : WithTop ℕ)} := (obsFiltration d).le N _ (hτ_st N)
    have hsum1 : P₀ {ω | τ ω ≤ (N : WithTop ℕ)} + P₀ {ω | (N : WithTop ℕ) < τ ω} =
        ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [hcomp, measure_add_measure_compl hstN, measure_univ,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hsum2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal (1 / 2) + P₀ {ω | (N : WithTop ℕ) < τ ω} :=
      hsum1 ▸ add_le_add_left hle_half _
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum2
  have hblock_enn : ENNReal.ofReal α⁻¹ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := by
    have hinv_le : α⁻¹ ≤ ((N + 1 : ℕ) : ℝ) * (1 / 2) := by
      have hlt : 4 * α⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one (4 * α⁻¹)
      have : (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
      linarith [inv_pos.mpr hα.1]
    have hmeas_gt : MeasurableSet {ω | (N : WithTop ℕ) < τ ω} :=
      (measurableSet_Ioi.preimage hτ_meas)
    calc ENNReal.ofReal α⁻¹
        ≤ ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * (1 / 2)) := ENNReal.ofReal_le_ofReal hinv_le
      _ = ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ((N + 1 : ℕ) : ℝ≥0∞) * P₀ {ω | (N : WithTop ℕ) < τ ω} :=
          mul_le_mul_of_nonneg_left hgt_half zero_le
      _ = ∫⁻ _ in {ω | (N : WithTop ℕ) < τ ω}, ((N + 1 : ℕ) : ℝ≥0∞) ∂P₀ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in {ω | (N : WithTop ℕ) < τ ω}, ENat.toENNReal (τ ω) ∂P₀ := by
          refine setLIntegral_mono' hmeas_gt fun ω hω ↦ ?_
          change (N : WithTop ℕ) < τ ω at hω
          cases hτw : τ ω with
          | top =>
            change ((N + 1 : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal (⊤ : ENat)
            rw [ENat.toENNReal_top]; exact le_top
          | coe a =>
            have ha : N + 1 ≤ a := Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp (hτw ▸ hω))
            exact ENat.toENNReal_coe a ▸ Nat.cast_le.mpr ha
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := setLIntegral_le_lintegral _ _
  refine ⟨hblock_enn, ?_⟩
  rw [falseAlarmRate_le_iff]
  rwa [ENNReal.ofReal_inv_of_pos hα.1] at hblock_enn

end FalseAlarmAnalysis

end Papers.arxiv_2311_15128

end
