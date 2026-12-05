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
public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.LikelihoodRatioTest

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw

/-!
# Non-Parametric Window-Limited Adaptive CuSum (NWLA-CuSum) Procedure

Formalization of Section IV of Liang and Veeravalli (2024): the
non-parametric window-limited adaptive log-likelihood increment $\widehat{Z}^w_n$ (both real-valued
`nwlaIncrement` for Wald analysis and extended-real `nwlaErealIncrement`), recursive NWLA-CuSum
statistic $\overline{W}^w(n)$ in `EReal`, stopping rule $\overline{\tau}(b)$, mean post-change
drift $\widehat{I}$, unconditional pre-change ARL lower bound and false alarm membership
(Lemma IV.1), post-change conditional delay essential supremum bound (Lemma IV.2), unreflected
random walk dominance under positivity (Lemma IV.3), and almost-sure post-change termination
(Lemma IV.4).

## Main declarations

* `Papers.arxiv_2311_15128.nwlaIncrement`, `Papers.arxiv_2311_15128.nwlaErealIncrement`,
  `Papers.arxiv_2311_15128.nwlaStat`, `Papers.arxiv_2311_15128.nwlaStoppingTime`,
  `Papers.arxiv_2311_15128.nwlaMeanDrift`.
* `Papers.arxiv_2311_15128.isStoppingTime_nwlaStoppingTime`,
  `Papers.arxiv_2311_15128.integral_nwlaIncrement_eq_nwlaMeanDrift`,
  `Papers.arxiv_2311_15128.nwlaMeanDrift_ge_sub`.
* `Papers.arxiv_2311_15128.nwlaSRENN`,
  `Papers.arxiv_2311_15128.nwla_lintegral_ge_exp`,
  `Papers.arxiv_2311_15128.nwlaStoppingTime_mem_falseAlarmClass`.
* `Papers.arxiv_2311_15128.essSup_nwla_postChangeDelay_le`,
  `Papers.arxiv_2311_15128.wadd_nwlaStoppingTime_le`.
* `Papers.arxiv_2311_15128.nwlaUnreflectedWalk`,
  `Papers.arxiv_2311_15128.nwlaUnreflectedStoppingTime`,
  `Papers.arxiv_2311_15128.nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos`.
* `Papers.arxiv_2311_15128.ae_nwlaUnreflectedStoppingTime_lt_top`,
  `Papers.arxiv_2311_15128.ae_nwlaStoppingTime_lt_top`.

## Source correspondence

From `main.tex`:

* `\label{wla:llr}`, `\label{eq:hatI_lower_bound}`
  (lines 602–646): `nwlaIncrement`, `nwlaErealIncrement`, `nwlaStat`, `nwlaStoppingTime`,
  `nwlaMeanDrift`, `nwlaMeanDrift_ge_sub`.
* Lemma IV.1 (`\label{lem:fa_wla}`, lines 654–667 and 1434–1458): `nwla_lintegral_ge_exp`,
  `nwlaStoppingTime_mem_falseAlarmClass`.
* Lemma IV.2 (`\label{lem:wla_esssup}`, lines 696–700 and 1460–1495):
  `essSup_nwla_postChangeDelay_le`, `wadd_nwlaStoppingTime_le`.
* Lemma IV.3 (`\label{lem:dominance}`, lines 756–771):
  `nwlaUnreflectedWalk`, `nwlaUnreflectedStoppingTime`,
  `nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos`.
* Lemma IV.4 (`\label{lem:wla_stop}`, lines 773–802): `ae_nwlaUnreflectedStoppingTime_lt_top`,
  `ae_nwlaStoppingTime_lt_top`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

section DefinitionsAndDrift

variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-- Adaptively estimated log-likelihood increment `Ẑ^w_n = log (p̂^w_n(X_n) / p₀(X_n))`. -/
noncomputable def nwlaIncrement (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ)
    (ω : TrajSpace d) : ℝ :=
  Real.log (windowEstimate T w n ω (seqObs d n ω) / p₀ (seqObs d n ω))

theorem nwlaIncrement_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    nwlaIncrement p₀ T w n ω =
      Real.log (windowEstimate T w n ω (seqObs d n ω) / p₀ (seqObs d n ω)) := rfl

@[simp, grind =] theorem nwlaIncrement_apply (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    nwlaIncrement p₀ T w n ω =
      Real.log (windowEstimate T w n ω (seqObs d n ω) / p₀ (seqObs d n ω)) := rfl

/-- Extended-real adaptive log-likelihood increment `Ẑ^w_n` in `EReal`, matching `log 0 = ⊥` and
`log (pos / 0) = ⊤`. -/
noncomputable def nwlaErealIncrement (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ)
    (ω : TrajSpace d) : EReal :=
  erealLogRatio (windowEstimate T w n ω (seqObs d n ω)) (p₀ (seqObs d n ω))

theorem nwlaErealIncrement_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    nwlaErealIncrement p₀ T w n ω =
      erealLogRatio (windowEstimate T w n ω (seqObs d n ω)) (p₀ (seqObs d n ω)) := rfl

@[simp, grind =] theorem nwlaErealIncrement_apply (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    nwlaErealIncrement p₀ T w n ω =
      erealLogRatio (windowEstimate T w n ω (seqObs d n ω)) (p₀ (seqObs d n ω)) := rfl

/-- When both `p̂^w_n(X_n) > 0` and `p₀(X_n) > 0`, `nwlaErealIncrement` coerces `nwlaIncrement`. -/
theorem nwlaErealIncrement_of_pos {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {w n : ℕ} {ω : TrajSpace d}
    (hq : 0 < windowEstimate T w n ω (seqObs d n ω)) (hp : 0 < p₀ (seqObs d n ω)) :
    nwlaErealIncrement p₀ T w n ω = (nwlaIncrement p₀ T w n ω : EReal) :=
  erealLogRatio_of_pos hq hp

private lemma nwlaIncrement_seqShift (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n) (s : ℕ) (ω : TrajSpace d) :
    nwlaIncrement p₀ T w n (seqShift s ω) = nwlaIncrement p₀ T w (s + n) ω := by
  have hwin : windowEstimate T w n (seqShift s ω) = windowEstimate T w (s + n) ω := by
    ext x; rw [windowEstimate_apply, windowEstimate_apply]
    refine congrArg (fun u ↦ T w u x) (funext fun j : Fin w ↦ ?_)
    change (seqShift s ω) (n - w + j.1 - 1) = ω (s + n - w + j.1 - 1)
    rw [seqShift_apply]; congr 1; omega
  have hobs : seqObs d n (seqShift s ω) = seqObs d (s + n) ω := by
    change (seqShift s ω) (n - 1) = ω (s + n - 1); rw [seqShift_apply]; congr 1; omega
  rw [nwlaIncrement_apply, nwlaIncrement_apply, hwin, hobs]

private lemma nwlaErealIncrement_seqShift (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n) (s : ℕ) (ω : TrajSpace d) :
    nwlaErealIncrement p₀ T w n (seqShift s ω) = nwlaErealIncrement p₀ T w (s + n) ω := by
  have hwin : windowEstimate T w n (seqShift s ω) = windowEstimate T w (s + n) ω := by
    ext x; rw [windowEstimate_apply, windowEstimate_apply]
    refine congrArg (fun u ↦ T w u x) (funext fun j : Fin w ↦ ?_)
    change (seqShift s ω) (n - w + j.1 - 1) = ω (s + n - w + j.1 - 1)
    rw [seqShift_apply]; congr 1; omega
  have hobs : seqObs d n (seqShift s ω) = seqObs d (s + n) ω := by
    change (seqShift s ω) (n - 1) = ω (s + n - 1); rw [seqShift_apply]; congr 1; omega
  rw [nwlaErealIncrement_apply, nwlaErealIncrement_apply, hwin, hobs]

private lemma measurable_nwlaIncrement_obsFiltration {p₀ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    Measurable[obsFiltration d n] (nwlaIncrement p₀ T w n) := by
  have hobs : Measurable[obsFiltration d n] (seqObs d n) :=
    measurable_seqObs_obsFiltration (by omega) le_rfl
  have htup : Measurable[obsFiltration d n]
      (fun ω : TrajSpace d ↦ fun j : Fin w ↦ seqObs d (n - w + j.1) ω) :=
    @Measurable.of_eval _ _ _ (obsFiltration d n) _ _ fun j ↦
      measurable_seqObs_obsFiltration (by omega) (by omega)
  exact Real.measurable_log.comp
    (((hT.measurable_uncurry hw).comp (htup.prodMk hobs)).div (hp₀.comp hobs))

private lemma measurable_nwlaIncrement {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    Measurable (nwlaIncrement p₀ T w n) :=
  (measurable_nwlaIncrement_obsFiltration hp₀ hT hw hwn).mono ((obsFiltration d).le n) le_rfl

private lemma measurable_nwlaErealIncrement_obsFiltration {p₀ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    Measurable[obsFiltration d n] (nwlaErealIncrement p₀ T w n) := by
  have hobs : Measurable[obsFiltration d n] (seqObs d n) :=
    measurable_seqObs_obsFiltration (by omega) le_rfl
  have htup : Measurable[obsFiltration d n]
      (fun ω : TrajSpace d ↦ fun j : Fin w ↦ seqObs d (n - w + j.1) ω) :=
    @Measurable.of_eval _ _ _ (obsFiltration d n) _ _ fun j ↦
      measurable_seqObs_obsFiltration (by omega) (by omega)
  exact measurable_erealLogRatio.comp
    (((hT.measurable_uncurry hw).comp (htup.prodMk hobs)).prodMk (hp₀.comp hobs))

/-- NWLA-CuSum statistic `W̄^w(n)` in `EReal`, initialized to `0` for `n ≤ w` and updated
recursively by `W̄^w(n) = max (W̄^w(n - 1)) 0 + Ẑ^w_n` for `n > w`. -/
noncomputable def nwlaStat (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) :
    ℕ → TrajSpace d → EReal
  | 0, _ => 0
  | n + 1, ω =>
      if n + 1 ≤ w then 0
      else max (nwlaStat p₀ T w n ω) 0 + nwlaErealIncrement p₀ T w (n + 1) ω

theorem nwlaStat_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    nwlaStat p₀ T w n ω = match n with
      | 0 => 0
      | k + 1 => if k + 1 ≤ w then 0
        else max (nwlaStat p₀ T w k ω) 0 + nwlaErealIncrement p₀ T w (k + 1) ω := by
  cases n <;> rfl

@[simp, grind =] theorem nwlaStat_zero (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) (ω : TrajSpace d) :
    nwlaStat p₀ T w 0 ω = 0 := rfl

/-- For `n ≤ w`, `nwlaStat p₀ T w n ω = 0`. -/
theorem nwlaStat_of_le (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hnw : n ≤ w) (ω : TrajSpace d) :
    nwlaStat p₀ T w n ω = 0 := by
  cases n with
  | zero => rfl
  | succ k => change (if k + 1 ≤ w then 0 else _) = 0; split_ifs; rfl

/-- For `w < n + 1`, `nwlaStat` satisfies `W̄^w(n + 1) = max (W̄^w(n)) 0 + Ẑ^w_{n + 1}`. -/
theorem nwlaStat_succ_of_gt (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n + 1) (ω : TrajSpace d) :
    nwlaStat p₀ T w (n + 1) ω =
      max (nwlaStat p₀ T w n ω) 0 + nwlaErealIncrement p₀ T w (n + 1) ω := by
  change (if n + 1 ≤ w then 0 else _) = _; split_ifs <;> [omega; rfl]

/-- Bridge between Page's `cusumProcess` on shifted increments `j ↦ Ẑ^w_{w + 1 + j}` and the
positive part of `nwlaStat` at time `w + k` when all window estimates and `p₀` evaluations are
positive. -/
theorem cusumProcess_nwlaIncrement_eq_of_pos (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) {w k : ℕ} {ω : TrajSpace d}
    (hpos : ∀ m, w < m → m ≤ w + k →
      0 < windowEstimate T w m ω (seqObs d m ω) ∧ 0 < p₀ (seqObs d m ω)) :
    ((cusumProcess (fun j ω' ↦ nwlaIncrement p₀ T w (w + 1 + j) ω') k ω : ℝ) : EReal) =
      max (nwlaStat p₀ T w (w + k) ω) 0 := by
  have hcoe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
    EReal.coe_strictMono.monotone.map_max
  induction k with
  | zero => simp [nwlaStat_of_le p₀ T le_rfl]
  | succ k ih =>
    have hk := hpos (w + 1 + k) (by omega) (by omega)
    rw [cusumProcess_succ, hcoe_max, EReal.coe_add, EReal.coe_zero,
      ih (fun m hm1 hm2 ↦ hpos m hm1 (hm2.trans (Nat.le_succ _))),
      show w + (k + 1) = (w + k) + 1 by omega, nwlaStat_succ_of_gt p₀ T (by omega),
      show w + k + 1 = w + 1 + k by omega, nwlaErealIncrement_of_pos hk.1 hk.2]

private lemma measurable_nwlaStat_obsFiltration {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    Measurable[obsFiltration d n] (nwlaStat p₀ T w n) := by
  induction n with
  | zero => exact @measurable_const EReal (TrajSpace d) _ (obsFiltration d 0) 0
  | succ k ih =>
    by_cases hkw : k + 1 ≤ w
    · rw [show nwlaStat p₀ T w (k + 1) = fun _ ↦ 0 from funext fun ω ↦ nwlaStat_of_le p₀ T hkw ω]
      exact @measurable_const EReal (TrajSpace d) _ (obsFiltration d (k + 1)) 0
    · rw [show nwlaStat p₀ T w (k + 1) =
          fun ω ↦ max (nwlaStat p₀ T w k ω) 0 + nwlaErealIncrement p₀ T w (k + 1) ω from
        funext fun ω ↦ nwlaStat_succ_of_gt p₀ T (not_le.mp hkw) ω]
      exact ((ih.mono ((obsFiltration d).mono (Nat.le_succ k)) le_rfl).max
        (@measurable_const EReal (TrajSpace d) _ (obsFiltration d (k + 1)) 0)).add
        (measurable_nwlaErealIncrement_obsFiltration hp₀ hT hw (not_le.mp hkw))

/-- NWLA-CuSum stopping rule `τ̄(b) = inf {n > w : (b : EReal) ≤ W̄^w(n)}` in `WithTop ℕ`. -/
noncomputable def nwlaStoppingTime (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) (b : ℝ)
    (ω : TrajSpace d) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ (b : EReal) ≤ nwlaStat p₀ T w n ω})

theorem nwlaStoppingTime_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) (b : ℝ)
    (ω : TrajSpace d) :
    nwlaStoppingTime p₀ T w b ω = sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | w < n ∧ (b : EReal) ≤ nwlaStat p₀ T w n ω}) := rfl

private lemma sInf_natCast_image_le_iff {P : ℕ → Prop} {n : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | P k}) ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, P k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hkn, hk⟩ ↦
    (sInf_le (Set.mem_image_of_mem _ hk)).trans (WithTop.coe_le_coe.mpr hkn)⟩
  by_contra! hall
  have hle : ((n + 1 : ℕ) : WithTop ℕ) ≤
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | P k}) := by
    refine le_sInf ?_; rintro _ ⟨k, hk, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hkn ↦ hall k hkn hk))
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))) (hle.trans h)

/-- Characterization
`nwlaStoppingTime p₀ T w b ω ≤ n ↔ ∃ k ≤ n, w < k ∧ (b : EReal) ≤ nwlaStat p₀ T w k ω`. -/
theorem nwlaStoppingTime_le_iff {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {w n : ℕ} {b : ℝ}
    {ω : TrajSpace d} :
    nwlaStoppingTime p₀ T w b ω ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, w < k ∧ (b : EReal) ≤ nwlaStat p₀ T w k ω :=
  sInf_natCast_image_le_iff

/-- `nwlaStoppingTime p₀ T w b` is an `obsFiltration d`-stopping time. -/
theorem isStoppingTime_nwlaStoppingTime {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (b : ℝ) :
    IsStoppingTime (obsFiltration d) (nwlaStoppingTime p₀ T w b) := by
  intro n
  change MeasurableSet[obsFiltration d n]
    {ω : TrajSpace d | nwlaStoppingTime p₀ T w b ω ≤ (n : WithTop ℕ)}
  have heq : {ω : TrajSpace d | nwlaStoppingTime p₀ T w b ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Ioc w n, {ω : TrajSpace d | (b : EReal) ≤ nwlaStat p₀ T w k ω} := by
    ext ω; simp only [mem_ofPred_eq, nwlaStoppingTime_le_iff, mem_iUnion, Finset.mem_Ioc]
    exact ⟨fun ⟨k, hkn, hwk, hb⟩ ↦ ⟨k, ⟨hwk, hkn⟩, hb⟩, fun ⟨k, ⟨hwk, hkn⟩, hb⟩ ↦ ⟨k, hkn, hwk, hb⟩⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.Ioc w n).countable_toSet fun k hk ↦
    ((obsFiltration d).mono (Finset.mem_Ioc.mp hk).2) _
      (measurableSet_le (@measurable_const EReal (TrajSpace d) _ (obsFiltration d k) (b : EReal))
        (measurable_nwlaStat_obsFiltration hp₀ hT hw k))

/-- When `1 ≤ w`, `nwlaStoppingTime p₀ T w b ω` is at least `1`. -/
theorem one_le_nwlaStoppingTime (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) {w : ℕ} (hw : 1 ≤ w) (b : ℝ)
    (ω : TrajSpace d) :
    (1 : WithTop ℕ) ≤ nwlaStoppingTime p₀ T w b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, _⟩, rfl⟩
  rw [← Nat.cast_one]; exact Nat.cast_le.mpr (by omega)

/-- Mean post-change adaptive log-likelihood drift `Î = E_1[Ẑ^w_{w + 1}]`. -/
noncomputable def nwlaMeanDrift (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) : ℝ :=
  ∫ ω, nwlaIncrement p₀ T w (w + 1) ω ∂iidSeqMeasure μ p₁

theorem nwlaMeanDrift_def (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) :
    nwlaMeanDrift μ p₀ p₁ T w =
      ∫ ω, nwlaIncrement p₀ T w (w + 1) ω ∂iidSeqMeasure μ p₁ := rfl

/-- Shift invariance of `Integrable (nwlaIncrement p₀ T w n)` under `iidSeqMeasure μ p₁`
for all `w < n`. -/
theorem integrable_nwlaIncrement_iff {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    Integrable (nwlaIncrement p₀ T w n) (iidSeqMeasure μ p₁) ↔
      Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁) := by
  have hw1 : w < w + 1 := by omega
  have hcomp : nwlaIncrement p₀ T w n =
      nwlaIncrement p₀ T w (w + 1) ∘ seqShift (n - w - 1) := by
    ext ω; rw [Function.comp_apply, nwlaIncrement_seqShift p₀ T hw1]; congr 1; omega
  conv_lhs => rw [hcomp]
  conv_rhs => rw [← map_seqShift_iidSeqMeasure hp₁ (n - w - 1)]
  exact (integrable_map_measure
    (measurable_nwlaIncrement hp₀ hT hw hw1).aestronglyMeasurable
    (measurable_seqShift (n - w - 1)).aemeasurable).symm

/-- Shift invariance of expectation (`\eqref{eq:hatI_lower_bound}`): for all `w < n`,
`E_1[Ẑ^w_n] = Î`. -/
theorem integral_nwlaIncrement_eq_nwlaMeanDrift {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    ∫ ω, nwlaIncrement p₀ T w n ω ∂iidSeqMeasure μ p₁ = nwlaMeanDrift μ p₀ p₁ T w := by
  have hw1 : w < w + 1 := by omega
  have hcomp : (fun ω ↦ nwlaIncrement p₀ T w (w + 1) (seqShift (n - w - 1) ω)) =
      nwlaIncrement p₀ T w n := by
    ext ω; rw [nwlaIncrement_seqShift p₀ T hw1]; congr 1; omega
  calc ∫ ω, nwlaIncrement p₀ T w n ω ∂iidSeqMeasure μ p₁
      = ∫ ω, nwlaIncrement p₀ T w (w + 1) (seqShift (n - w - 1) ω) ∂iidSeqMeasure μ p₁ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ (congrFun hcomp ω).symm)
    _ = ∫ ω, nwlaIncrement p₀ T w (w + 1) ω ∂(iidSeqMeasure μ p₁).map (seqShift (n - w - 1)) :=
          (integral_map (measurable_seqShift (n - w - 1)).aemeasurable
            (measurable_nwlaIncrement hp₀ hT hw hw1).aestronglyMeasurable).symm
    _ = nwlaMeanDrift μ p₀ p₁ T w := by
          rw [map_seqShift_iidSeqMeasure hp₁ (n - w - 1), nwlaMeanDrift_def]

private lemma measurable_densityKLDiv_window [SigmaFinite μ] {p₁ : ObsSpace d → ℝ}
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) :
    Measurable (fun ω : TrajSpace d ↦ densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω)) := by
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  let ν₁ := densityMeasure μ p₁
  let W : TrajSpace d → (Fin w → ObsSpace d) := fun ω j ↦ seqObs d (w + 1 - w + j.1) ω
  have hW_meas : Measurable W := Measurable.of_eval fun j ↦ measurable_seqObs d (w + 1 - w + j.1)
  have hq_meas : Measurable (fun z : TrajSpace d × ObsSpace d ↦ T w (W z.1) z.2) :=
    (hT.measurable_uncurry hw).comp ((hW_meas.comp measurable_fst).prodMk measurable_snd)
  let nullInd : TrajSpace d × ObsSpace d → ℝ≥0∞ :=
    fun z ↦ if T w (W z.1) z.2 ≤ 0 then 1 else 0
  have hnull_meas : Measurable nullInd :=
    Measurable.ite (measurableSet_Iic.preimage hq_meas) measurable_const measurable_const
  let A : Set (TrajSpace d) := {ω | ∫⁻ x, nullInd (ω, x) ∂ν₁ = 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_eq_fun hnull_meas.lintegral_prod_right' measurable_const
  have hA_iff (ω : TrajSpace d) : ω ∈ A ↔ ν₁ ≪ densityMeasure μ (T w (W ω)) := by
    let Q := densityMeasure μ (T w (W ω))
    let _ := (hT.isProbDensity hw (W ω)).isProbabilityMeasure_densityMeasure
    have hsupp : (∫⁻ x, nullInd (ω, x) ∂ν₁ = 0) ↔ ν₁ {x : ObsSpace d | T w (W ω) x ≤ 0} = 0 := by
      have hset : (fun x ↦ nullInd (ω, x)) =
          {x : ObsSpace d | T w (W ω) x ≤ 0}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; dsimp only [nullInd]; split_ifs with h
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]
      have hset_meas : MeasurableSet[inferInstance] {x : ObsSpace d | T w (W ω) x ≤ 0} :=
        (hT.isProbDensity hw (W ω)).1 measurableSet_Iic
      rw [hset, lintegral_indicator_const (μ := ν₁) hset_meas 1, one_mul]
    rw [show ω ∈ A ↔ ∫⁻ x, nullInd (ω, x) ∂ν₁ = 0 from Iff.rfl, hsupp]
    refine ⟨fun hnull ↦ Measure.AbsolutelyContinuous.mk fun E hE hQE ↦ ?_, fun hac ↦ ?_⟩
    · rw [densityMeasure_def, withDensity_apply _ hE, setLIntegral_eq_zero_iff' hE
        (hT.isProbDensity hw (W ω)).1.ennreal_ofReal.aemeasurable] at hQE
      have hpos_null : μ (E ∩ {x : ObsSpace d | 0 < T w (W ω) x}) = 0 := by
        have hsub0 : E ∩ {x : ObsSpace d | 0 < T w (W ω) x} ⊆
            {x | ¬(x ∈ E → ENNReal.ofReal (T w (W ω) x) = 0)} :=
          fun x ⟨hxE, hpos⟩ h ↦ (ENNReal.ofReal_pos.mpr hpos).ne' (h hxE)
        exact measure_mono_null hsub0 (ae_iff.mp hQE)
      have hsub : E ⊆ {x : ObsSpace d | T w (W ω) x ≤ 0} ∪
          (E ∩ {x : ObsSpace d | 0 < T w (W ω) x}) := by
        intro x hxE
        rcases le_or_gt (T w (W ω) x) 0 with hle | hgt
        · exact Or.inl hle
        · exact Or.inr ⟨hxE, hgt⟩
      exact measure_mono_null hsub
        (measure_union_null hnull ((densityMeasure_absolutelyContinuous μ p₁) hpos_null))
    · have hae : ∀ᵐ x ∂ν₁, 0 < T w (W ω) x :=
        hac.ae_le (ae_pos_of_isProbDensity (hT.isProbDensity hw (W ω)))
      simpa [not_lt] using ae_iff.mp hae
  let klInt : TrajSpace d → ℝ≥0∞ := fun ω ↦
    ∫⁻ x, ENNReal.ofReal (T w (W ω) x) *
      ENNReal.ofReal (InformationTheory.klFun (p₁ x / T w (W ω) x)) ∂μ
  have hklInt_meas : Measurable klInt :=
    ((hq_meas.ennreal_ofReal).mul
      ((InformationTheory.measurable_klFun.comp
        ((hp₁.measurable.comp measurable_snd).div hq_meas)).ennreal_ofReal)).lintegral_prod_right'
  have heq_ite : (fun ω ↦ densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω)) =
      A.piecewise klInt (fun _ ↦ ⊤) := by
    ext ω; dsimp only [Set.piecewise]; split_ifs with hω
    · have hac := (hA_iff ω).mp hω
      let Q := densityMeasure μ (T w (W ω))
      let _ := (hT.isProbDensity hw (W ω)).isProbabilityMeasure_densityMeasure
      have hQμ : Q ≪ μ := densityMeasure_absolutelyContinuous μ (T w (W ω))
      have hrn : ∀ᵐ x ∂Q, (ν₁.rnDeriv Q x).toReal = p₁ x / T w (W ω) x := by
        filter_upwards [hQμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hac),
          hQμ.ae_le (Measure.rnDeriv_withDensity μ hp₁.1.ennreal_ofReal),
          hQμ.ae_le (Measure.rnDeriv_withDensity μ (hT.isProbDensity hw (W ω)).1.ennreal_ofReal),
          ae_pos_of_isProbDensity (hT.isProbDensity hw (W ω))] with x hmul hpx hqx hpos
        change ν₁.rnDeriv Q x * Q.rnDeriv μ x = ν₁.rnDeriv μ x at hmul
        rw [show Q.rnDeriv μ x = ENNReal.ofReal (T w (W ω) x) from hqx,
          show ν₁.rnDeriv μ x = ENNReal.ofReal (p₁ x) from hpx] at hmul
        have hto := congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le,
          ENNReal.toReal_ofReal (hp₁.nonneg x)] at hto
        exact eq_div_of_mul_eq hpos.ne' hto
      have hfun_meas : Measurable (fun x : ObsSpace d ↦
          ENNReal.ofReal (InformationTheory.klFun (p₁ x / T w (W ω) x))) :=
        (InformationTheory.measurable_klFun.comp
          (hp₁.1.div (hT.isProbDensity hw (W ω)).1)).ennreal_ofReal
      change InformationTheory.klDiv ν₁ Q = klInt ω
      rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac,
        lintegral_congr_ae (hrn.mono fun x hx ↦ by rw [hx]),
        lintegral_densityMeasure (hT.isProbDensity hw (W ω)).1 hfun_meas]
    · exact InformationTheory.klDiv_of_not_ac fun hac ↦ hω ((hA_iff ω).mpr hac)
  rw [heq_ite]; exact hklInt_meas.piecewise hA_meas measurable_const

/-- Exact KL-loss decomposition `Î = D(p₁ ‖ p₀) - KL-loss(p̂^w_{w + 1})` when both divergences are
finite and `Ẑ^w_{w + 1}` is `P₁`-integrable. -/
theorem nwlaMeanDrift_eq_sub_klLoss [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤) (hkl_fin : klLoss μ p₁ T w (w + 1) ≠ ⊤)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁)) :
    nwlaMeanDrift μ p₀ p₁ T w =
      (densityKLDiv μ p₁ p₀).toReal - (klLoss μ p₁ T w (w + 1)).toReal := by
  let P₁ := iidSeqMeasure μ p₁
  let ν₁ := densityMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  let W : TrajSpace d → (Fin w → ObsSpace d) := fun ω j ↦ seqObs d (w + 1 - w + j.1) ω
  have hW_meas : Measurable W := Measurable.of_eval fun j ↦ measurable_seqObs d (w + 1 - w + j.1)
  let F : (Fin w → ObsSpace d) × ObsSpace d → ℝ := fun z ↦ Real.log (T w z.1 z.2 / p₀ z.2)
  have hF_meas : Measurable F :=
    Real.measurable_log.comp (((hT.measurable_uncurry hw).comp measurable_id).div
      (hp₀.measurable.comp measurable_snd))
  have hmap : P₁.map (fun ω ↦ (W ω, seqObs d (w + 1) ω)) = (P₁.map W).prod ν₁ := by
    rw [IndepFun.map_prod_eq_prod_map_map hW_meas.aemeasurable
        (measurable_seqObs d (w + 1)).aemeasurable
        (indepFun_windowTuple_seqObs_iidSeqMeasure hp₁ (Nat.lt_succ_self w)),
      map_seqObs_iidSeqMeasure hp₁ (w + 1)]
  have hF_int : Integrable F ((P₁.map W).prod ν₁) := by
    rw [← hmap]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable
      (hW_meas.prodMk (measurable_seqObs d (w + 1))).aemeasurable).mpr hint
  obtain ⟨hint_p0, heq_p0⟩ := toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin
  have hkl_meas := measurable_densityKLDiv_window hp₁ hT hw
  have hae_lt : ∀ᵐ ω ∂P₁, densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω) < ⊤ :=
    ae_lt_top hkl_meas hkl_fin
  have hinner (ω : TrajSpace d) (hω : densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω) ≠ ⊤) :
      ∫ x, F (W ω, x) ∂ν₁ =
        (densityKLDiv μ p₁ p₀).toReal -
          (densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω)).toReal := by
    obtain ⟨hint_q, heq_q⟩ := toReal_densityKLDiv_eq_integral hp₁ (hT.isProbDensity hw (W ω)) hω
    have hae_log : (fun x ↦ F (W ω, x)) =ᵐ[ν₁]
        fun x ↦ Real.log (p₁ x / p₀ x) - Real.log (p₁ x / T w (W ω) x) := by
      filter_upwards [ae_pos_of_isProbDensity hp₁,
        ae_pos_right_of_densityKLDiv_ne_top hp₀ hI_fin,
        ae_pos_right_of_densityKLDiv_ne_top (hT.isProbDensity hw (W ω)) hω] with x hp1 hp0 hq
      change Real.log (T w (W ω) x / p₀ x) =
        Real.log (p₁ x / p₀ x) - Real.log (p₁ x / T w (W ω) x)
      rw [Real.log_div hq.ne' hp0.ne', Real.log_div hp1.ne' hp0.ne', Real.log_div hp1.ne' hq.ne']
      ring
    rw [integral_congr_ae hae_log, integral_sub hint_p0 hint_q, heq_p0, ← heq_q]
    rfl
  have hkl_int :
      Integrable (fun ω ↦ (densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω)).toReal) P₁ :=
    integrable_toReal_of_lintegral_ne_top hkl_meas.aemeasurable hkl_fin
  calc nwlaMeanDrift μ p₀ p₁ T w
      = ∫ ω, F (W ω, seqObs d (w + 1) ω) ∂P₁ := rfl
    _ = ∫ z, F z ∂((P₁.map W).prod ν₁) := by
        rw [← hmap, integral_map (hW_meas.prodMk (measurable_seqObs d (w + 1))).aemeasurable
          hF_meas.aestronglyMeasurable]
    _ = ∫ s, (∫ x, F (s, x) ∂ν₁) ∂(P₁.map W) := MeasureTheory.integral_prod F hF_int
    _ = ∫ ω, (∫ x, F (W ω, x) ∂ν₁) ∂P₁ :=
        integral_map hW_meas.aemeasurable (hF_int.integral_prod_left).aestronglyMeasurable
    _ = ∫ ω, ((densityKLDiv μ p₁ p₀).toReal -
          (densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω)).toReal) ∂P₁ :=
        integral_congr_ae (hae_lt.mono fun ω hω ↦ hinner ω hω.ne)
    _ = (densityKLDiv μ p₁ p₀).toReal -
          ∫ ω, (densityKLDiv μ p₁ (windowEstimate T w (w + 1) ω)).toReal ∂P₁ := by
        rw [integral_sub (integrable_const _) hkl_int, integral_const, probReal_univ, one_smul]
    _ = (densityKLDiv μ p₁ p₀).toReal - (klLoss μ p₁ T w (w + 1)).toReal := by
        rw [integral_toReal hkl_meas.aemeasurable hae_lt, klLoss_def]

/-- Polynomial KL-loss drift lower bound (`\eqref{eq:hatI_lower_bound}`):
`Î ≥ D(p₁ ‖ p₀) - C₁ / w^{β₁}`. -/
theorem nwlaMeanDrift_ge_sub [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤) {C₁ β₁ : ℝ} (hC : 0 ≤ C₁ / (w : ℝ) ^ β₁)
    (hkl_le : klLoss μ p₁ T w (w + 1) ≤ ENNReal.ofReal (C₁ / (w : ℝ) ^ β₁))
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁)) :
    (densityKLDiv μ p₁ p₀).toReal - C₁ / (w : ℝ) ^ β₁ ≤ nwlaMeanDrift μ p₀ p₁ T w := by
  rw [nwlaMeanDrift_eq_sub_klLoss hp₀ hp₁ hT hw hI_fin
    (hkl_le.trans_lt ENNReal.ofReal_lt_top).ne hint]
  have htoReal : (klLoss μ p₁ T w (w + 1)).toReal ≤ C₁ / (w : ℝ) ^ β₁ := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
  linarith

end DefinitionsAndDrift

section FalseAlarmBound

variable {d : ℕ} {μ : Measure (ObsSpace d)}

private lemma obsFiltration_eq_comap_finPi (d m : ℕ) :
    obsFiltration d m =
      MeasurableSpace.comap (fun (ω : TrajSpace d) (i : Fin m) ↦ ω i.1) inferInstance := by
  let π : TrajSpace d → (Fin m → ObsSpace d) := fun ω i ↦ ω i.1
  refine le_antisymm ?_ ?_
  · rw [obsFiltration_def, prefixFiltration_def]; refine iSup₂_le fun k hk ↦ ?_
    have heq : (fun ω : TrajSpace d ↦ ω k) = (fun u : Fin m → ObsSpace d ↦ u ⟨k, hk⟩) ∘ π := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · exact (@Measurable.of_eval _ _ _ (obsFiltration d m) _ π fun i ↦
      measurable_eval_obsFiltration i.2).comap_le

private lemma map_prefix_prod_eval_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (m : ℕ) :
    (iidSeqMeasure μ p).map (fun ω : TrajSpace d ↦ (fun i : Fin m ↦ ω i.1, ω m)) =
      ((iidSeqMeasure μ p).map (fun ω : TrajSpace d ↦ fun i : Fin m ↦ ω i.1)).prod
        (densityMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let π : TrajSpace d → (Fin m → ObsSpace d) := fun ω i ↦ ω i.1
  have hπ_meas : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hind : IndepFun π (fun ω : TrajSpace d ↦ ω m) (iidSeqMeasure μ p) :=
    ((iIndepFun_iidSeqMeasure hp).indepFun_finset (Finset.range m) {m}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_pi_apply).comp
      (Measurable.of_eval fun i : Fin m ↦
        measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range m))
      (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
  rw [IndepFun.map_prod_eq_prod_map_map hπ_meas.aemeasurable
      (measurable_pi_apply m).aemeasurable hind, map_eval_iidSeqMeasure hp m]

/-- Shiryaev–Roberts extended-nonnegative supermartingale `R^w_n` associated with `nwlaStat`. -/
noncomputable def nwlaSRENN (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) : ℕ → TrajSpace d → ℝ≥0∞
  | 0, _ => 0
  | n + 1, ω =>
      if n + 1 ≤ w then 0
      else (1 + nwlaSRENN p₀ T w n ω) * EReal.exp (nwlaErealIncrement p₀ T w (n + 1) ω)

theorem nwlaSRENN_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    nwlaSRENN p₀ T w n ω = match n with
      | 0 => 0
      | k + 1 => if k + 1 ≤ w then 0
        else (1 + nwlaSRENN p₀ T w k ω) * EReal.exp (nwlaErealIncrement p₀ T w (k + 1) ω) := by
  cases n <;> rfl

/-- Pointwise dominance `EReal.exp (nwlaStat p₀ T w n ω) ≤ nwlaSRENN p₀ T w n ω` for `w < n`. -/
theorem exp_nwlaStat_le_nwlaSRENN (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) {w n : ℕ} (hwn : w < n)
    (ω : TrajSpace d) : EReal.exp (nwlaStat p₀ T w n ω) ≤ nwlaSRENN p₀ T w n ω := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [nwlaStat_succ_of_gt p₀ T hwn]
    change EReal.exp (max (nwlaStat p₀ T w k ω) 0 + nwlaErealIncrement p₀ T w (k + 1) ω) ≤
      if k + 1 ≤ w then 0
      else (1 + nwlaSRENN p₀ T w k ω) * EReal.exp (nwlaErealIncrement p₀ T w (k + 1) ω)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hwn),
      EReal.exp_add, EReal.exp_monotone.map_max, EReal.exp_zero]
    refine mul_le_mul_of_nonneg_right (max_le ?_ le_self_add) zero_le
    rcases le_or_gt k w with hkw | hwk
    · rw [nwlaStat_of_le p₀ T hkw, EReal.exp_zero]; exact le_self_add
    · exact (ih hwk).trans le_add_self

/-- `nwlaSRENN p₀ T w n` is `obsFiltration d n`-measurable. -/
theorem measurable_nwlaSRENN {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (n : ℕ) : Measurable[obsFiltration d n] (nwlaSRENN p₀ T w n) := by
  induction n with
  | zero => exact @measurable_const ℝ≥0∞ (TrajSpace d) _ (obsFiltration d 0) 0
  | succ k ih =>
    by_cases hkw : k + 1 ≤ w
    · rw [show nwlaSRENN p₀ T w (k + 1) = fun _ ↦ 0 from funext fun _ ↦ by
        change (if k + 1 ≤ w then 0 else _) = 0; split_ifs; rfl]
      exact @measurable_const ℝ≥0∞ (TrajSpace d) _ (obsFiltration d (k + 1)) 0
    · rw [show nwlaSRENN p₀ T w (k + 1) = fun ω ↦ (1 + nwlaSRENN p₀ T w k ω) *
          EReal.exp (nwlaErealIncrement p₀ T w (k + 1) ω) from funext fun _ ↦ by
        change (if k + 1 ≤ w then 0 else _) = _; split_ifs; rfl]
      exact ((@measurable_const ℝ≥0∞ (TrajSpace d) _ (obsFiltration d (k + 1)) 1).add
        (ih.mono ((obsFiltration d).mono (Nat.le_succ k)) le_rfl)).mul
        (measurable_nwlaErealIncrement_obsFiltration hp₀ hT hw (not_le.mp hkw)).ereal_exp

/-- Optional-stopping one-step inequality for `nwlaSRENN` under `iidSeqMeasure μ p₀`
without any positivity assumption on the estimator or densities. -/
theorem setLIntegral_nwlaSRENN_succ_le {p₀ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w)
    {A : Set (TrajSpace d)} (hA : MeasurableSet[obsFiltration d n] A) :
    ∫⁻ ω in A, nwlaSRENN p₀ T w (n + 1) ω ∂iidSeqMeasure μ p₀ ≤
      iidSeqMeasure μ p₀ A + ∫⁻ ω in A, nwlaSRENN p₀ T w n ω ∂iidSeqMeasure μ p₀ := by
  let P₀ := iidSeqMeasure μ p₀
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  let _ := hp₀.isProbabilityMeasure_densityMeasure
  by_cases hnw : n + 1 ≤ w
  · rw [show nwlaSRENN p₀ T w (n + 1) = fun _ ↦ 0 from funext fun _ ↦ by
      change (if n + 1 ≤ w then 0 else _) = 0; split_ifs; rfl]
    simp
  · have hwn : w < n + 1 := not_le.mp hnw
    let π : TrajSpace d → (Fin n → ObsSpace d) := fun ω i ↦ ω i.1
    have hπ_meas : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    obtain ⟨G, hG_meas, hG_eq⟩ := ((measurable_nwlaSRENN hp₀.measurable hT hw n).mono
      (obsFiltration_eq_comap_finPi d n).le le_rfl).exists_eq_measurable_comp
    obtain ⟨S, hS_meas, rfl⟩ := (obsFiltration_eq_comap_finPi d n ▸ hA :
      MeasurableSet[MeasurableSpace.comap π inferInstance] A)
    let φ₁ : (Fin n → ObsSpace d) × ObsSpace d → (Fin w → ObsSpace d) × ObsSpace d :=
      fun z ↦ (fun j : Fin w ↦ z.1 ⟨n - w + j.1, by omega⟩, z.2)
    have hφ₁ : Measurable φ₁ := (Measurable.of_eval fun j : Fin w ↦
      (measurable_pi_apply (⟨n - w + j.1, by omega⟩ : Fin n)).comp measurable_fst).prodMk
      measurable_snd
    let ψ : (Fin n → ObsSpace d) × ObsSpace d → ℝ≥0∞ :=
      fun z ↦ EReal.exp (erealLogRatio (T w (φ₁ z).1 z.2) (p₀ z.2))
    have hψ_meas : Measurable ψ :=
      (measurable_erealLogRatio.comp (((hT.measurable_uncurry hw).comp hφ₁).prodMk
        (hp₀.measurable.comp measurable_snd))).ereal_exp
    have hinner_le (u : Fin n → ObsSpace d) :
        ∫⁻ x, ψ (u, x) ∂densityMeasure μ p₀ ≤ 1 := by
      let s : Fin w → ObsSpace d := fun j ↦ u ⟨n - w + j.1, by omega⟩
      have hae : (fun x ↦ ψ (u, x)) =ᵐ[densityMeasure μ p₀]
          fun x ↦ ENNReal.ofReal (T w s x / p₀ x) :=
        (ae_pos_of_isProbDensity hp₀).mono fun x hx ↦ exp_erealLogRatio _ hx
      have hm_div : Measurable (fun x : ObsSpace d ↦ ENNReal.ofReal (T w s x / p₀ x)) :=
        ((hT.isProbDensity hw s).measurable.div hp₀.measurable).ennreal_ofReal
      rw [lintegral_congr_ae hae, lintegral_densityMeasure hp₀.measurable hm_div]
      calc ∫⁻ x, ENNReal.ofReal (p₀ x) * ENNReal.ofReal (T w s x / p₀ x) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (T w s x) ∂μ := lintegral_mono fun x ↦ by
            rcases le_or_gt (p₀ x) 0 with hp | hp
            · simp [ENNReal.ofReal_eq_zero.mpr hp]
            · rw [← ENNReal.ofReal_mul hp.le]
              exact (congrArg ENNReal.ofReal (mul_div_cancel₀ _ hp.ne')).le
        _ = 1 := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hT.isProbDensity hw s).integrable
              (Eventually.of_forall (hT.isProbDensity hw s).nonneg),
              (hT.isProbDensity hw s).integral_eq_one, ENNReal.ofReal_one]
    have hstep_eq : nwlaSRENN p₀ T w (n + 1) = fun ω ↦ (1 + G (π ω)) * ψ (π ω, ω n) := by
      ext ω
      change (if n + 1 ≤ w then 0 else (1 + nwlaSRENN p₀ T w n ω) *
        EReal.exp (nwlaErealIncrement p₀ T w (n + 1) ω)) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnw, hG_eq]
      dsimp only [ψ, φ₁, π, nwlaErealIncrement, Function.comp_apply]
      rw [windowEstimate_apply, seqObs_succ]
      refine congrArg (fun s ↦ (1 + G (π ω)) * EReal.exp (erealLogRatio (T w s (ω n)) (p₀ (ω n))))
        (funext fun j : Fin w ↦ ?_)
      rw [seqObs_def]; congr 1; omega
    have hpre : (fun ω : TrajSpace d ↦ (π ω, ω n)) ⁻¹' (S ×ˢ Set.univ) = π ⁻¹' S := by ext ω; simp
    have hpi_full : MeasurableSet (π ⁻¹' S) := hS_meas.preimage hπ_meas
    have hF_meas : Measurable fun z : (Fin n → ObsSpace d) × ObsSpace d ↦
        (1 + G z.1) * ψ z := (measurable_const.add (hG_meas.comp measurable_fst)).mul hψ_meas
    have h1G : Measurable (fun u ↦ 1 + G u) := measurable_const.add hG_meas
    calc ∫⁻ ω in π ⁻¹' S, nwlaSRENN p₀ T w (n + 1) ω ∂P₀
        = ∫⁻ ω in π ⁻¹' S, (1 + G (π ω)) * ψ (π ω, ω n) ∂P₀ :=
          setLIntegral_congr_fun hpi_full fun ω _ ↦ congrFun hstep_eq ω
      _ = ∫⁻ z in S ×ˢ Set.univ, (1 + G z.1) * ψ z ∂((P₀.map π).prod (densityMeasure μ p₀)) := by
          rw [← map_prefix_prod_eval_iidSeqMeasure hp₀ n, ← hpre,
            ← setLIntegral_map (hS_meas.prod MeasurableSet.univ) hF_meas
              (hπ_meas.prodMk (measurable_pi_apply n))]
      _ = ∫⁻ u in S, (1 + G u) * ∫⁻ x, ψ (u, x) ∂densityMeasure μ p₀ ∂(P₀.map π) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hF_meas.aemeasurable]
          refine setLIntegral_congr_fun hS_meas fun u _ ↦ ?_
          dsimp only
          exact lintegral_const_mul _ (hψ_meas.comp (measurable_const.prodMk measurable_id))
      _ ≤ ∫⁻ u in S, (1 + G u) * 1 ∂(P₀.map π) :=
          setLIntegral_mono' hS_meas fun u _ ↦ mul_le_mul_of_nonneg_left (hinner_le u) zero_le
      _ = P₀ (π ⁻¹' S) + ∫⁻ ω in π ⁻¹' S, nwlaSRENN p₀ T w n ω ∂P₀ := by
          simp_rw [mul_one]; rw [setLIntegral_map hS_meas h1G hπ_meas]
          rw [setLIntegral_congr_fun hpi_full fun ω _ ↦
            show 1 + G (π ω) = 1 + nwlaSRENN p₀ T w n ω by rw [hG_eq]; rfl]
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]

/-- **Lemma IV.1 (`\label{lem:fa_wla}`, unconditional ARL lower bound)**: for `1 ≤ w` and `0 < b`,
`E_∞[τ̄(b)] ≥ exp(b)`, without any estimator positivity assumption. -/
theorem nwla_lintegral_ge_exp {p₀ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) {b : ℝ} (_hb : 0 < b) :
    ENNReal.ofReal (Real.exp b) ≤
      ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₀ := by
  let P₀ := iidSeqMeasure μ p₀
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  let τ := nwlaStoppingTime p₀ T w b
  have hτ_st := isStoppingTime_nwlaStoppingTime hp₀.measurable hT hw b
  have hτ_meas : Measurable τ := measurable_of_Iic fun k ↦ match k with
    | ⊤ => by simp
    | (n : ℕ) => (obsFiltration d).le n _ (hτ_st n)
  have htsum_τ : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ =
      ∑' j : ℕ, P₀ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
    have hpoint (ω : TrajSpace d) : ENat.toENNReal (τ ω) =
        ∑' j : ℕ, ({ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : TrajSpace d → ℝ≥0∞)
          ω := by
      cases h : τ ω with
      | top =>
        have hmem (j : ℕ) : ω ∈ {ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := by
          simp only [mem_ofPred_eq, h, le_top]
        simp_rw [indicator_of_mem (hmem _), Pi.one_apply]
        exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      | coe n =>
        have hiff (j : ℕ) : ω ∈ {ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} ↔ j < n := by
          simp only [mem_ofPred_eq, h]
          change ((j + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) ↔ j < n
          rw [Nat.cast_le]; omega
        have hterm (j : ℕ) :
            ({ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : TrajSpace d → ℝ≥0∞) ω =
              if j < n then 1 else 0 := by
          split_ifs with hj
          · exact indicator_of_mem ((hiff j).mpr hj) _
          · exact indicator_of_notMem (mt (hiff j).mp hj) _
        simp_rw [hterm]
        rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦
          ite_eq_right_iff.mpr fun hjlt ↦ absurd (Finset.mem_range.mpr hjlt) hj,
          Finset.sum_boole, Finset.filter_true_of_mem fun j hj ↦ Finset.mem_range.mp hj,
          Finset.card_range]
        exact (ENat.toENNReal_coe n).symm
    simp_rw [hpoint]
    exact (lintegral_tsum fun j ↦
      (measurable_const.indicator (measurableSet_le measurable_const hτ_meas)).aemeasurable).trans
      (tsum_congr fun j ↦ lintegral_indicator_one (measurableSet_le measurable_const hτ_meas))
  have hPhi (N : ℕ) : ∫⁻ ω, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ ≤
      ∑ n ∈ Finset.range N, P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
    induction N with
    | zero => simp [nwlaSRENN]
    | succ N ih =>
      let A_N : Set (TrajSpace d) := {ω | ((N + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
      have hA_filt : MeasurableSet[obsFiltration d N] A_N := by
        have heq : A_N = {ω | τ ω ≤ (N : WithTop ℕ)}ᶜ := by
          ext ω; simp only [A_N, mem_compl_iff, mem_ofPred_eq, not_le]
          cases τ ω with
          | top => simp
          | coe k =>
            change ((N + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ↔ (N : WithTop ℕ) < (k : WithTop ℕ)
            rw [Nat.cast_le, Nat.cast_lt]; omega
        rw [heq]; exact (hτ_st N).compl
      have hA_meas := (obsFiltration d).le N _ hA_filt
      have hmin {ω} (hω : ω ∈ A_N) (M : ℕ) (hM : M ≤ N + 1) : min M ((τ ω).untopD M) = M := by
        cases hτw : τ ω with
        | top => simp [WithTop.untopD]
        | coe k =>
          have hNk : N + 1 ≤ k := Nat.cast_le.mp (by simpa [A_N, hτw] using hω)
          change min M k = M; omega
      have hA_eq : ∫⁻ ω in A_N, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ =
          ∫⁻ ω in A_N, nwlaSRENN p₀ T w (N + 1) ω ∂P₀ :=
        setLIntegral_congr_fun hA_meas fun ω hω ↦
          congrArg (nwlaSRENN p₀ T w · ω) (hmin hω _ le_rfl)
      have hA_eq' : ∫⁻ ω in A_N, nwlaSRENN p₀ T w N ω ∂P₀ =
          ∫⁻ ω in A_N, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ :=
        setLIntegral_congr_fun hA_meas fun ω hω ↦
          congrArg (nwlaSRENN p₀ T w · ω) (hmin hω N (Nat.le_succ N)).symm
      have hcompl_eq :
          ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ =
          ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ :=
        setLIntegral_congr_fun hA_meas.compl fun ω hω ↦ by
          have hlt : τ ω < ((N + 1 : ℕ) : WithTop ℕ) := not_le.mp hω
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
          have hkN : k ≤ N := by rw [← hk] at hlt; have := Nat.cast_lt.mp hlt; omega
          rw [← hk]; congr 1; change min (N + 1) k = min N k; omega
      calc ∫⁻ ω, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀
          = ∫⁻ ω in A_N, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ +
              ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ :=
            (lintegral_add_compl _ hA_meas).symm
        _ ≤ (P₀ A_N + ∫⁻ ω in A_N, nwlaSRENN p₀ T w N ω ∂P₀) +
              ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ := by
            rw [hA_eq, hcompl_eq]; gcongr
            exact setLIntegral_nwlaSRENN_succ_le hp₀ hT hw hA_filt
        _ = P₀ A_N + ∫⁻ ω, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ := by
            rw [hA_eq', add_assoc, lintegral_add_compl _ hA_meas]
        _ ≤ ∑ n ∈ Finset.range (N + 1), P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
            rw [Finset.sum_range_succ, add_comm]; exact add_le_add_left ih _
  have hN_bound (N : ℕ) :
      ENNReal.ofReal (Real.exp b) * P₀ {ω | τ ω ≤ (N : WithTop ℕ)} ≤
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := by
    let B_N := {ω : TrajSpace d | τ ω ≤ (N : WithTop ℕ)}
    have hB_le : ENNReal.ofReal (Real.exp b) * P₀ B_N ≤
        ∫⁻ ω in B_N, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' ((obsFiltration d).le N _ (hτ_st N)) fun ω hω ↦ ?_
      have hω' : τ ω ≤ (N : WithTop ℕ) := hω
      cases hτw : τ ω with
      | top => rw [hτw] at hω'; exact absurd hω' (by simp)
      | coe k₀ =>
        have hk₀_le : k₀ ≤ N := Nat.cast_le.mp (hτw ▸ hω')
        have hk₀_le_τ : τ ω ≤ (k₀ : WithTop ℕ) := hτw ▸ le_rfl
        obtain ⟨j, hjk₀, hwj, hj_stat⟩ := nwlaStoppingTime_le_iff.mp hk₀_le_τ
        have hτ_le_j : τ ω ≤ (j : WithTop ℕ) := sInf_le ⟨j, ⟨hwj, hj_stat⟩, rfl⟩
        obtain rfl : k₀ = j := le_antisymm (Nat.cast_le.mp (hτw ▸ hτ_le_j)) hjk₀
        change ENNReal.ofReal (Real.exp b) ≤ nwlaSRENN p₀ T w (min N k₀) ω
        rw [min_eq_right hk₀_le, ← EReal.exp_coe b]
        exact (EReal.exp_monotone hj_stat).trans (exp_nwlaStat_le_nwlaSRENN p₀ T hwj ω)
    calc ENNReal.ofReal (Real.exp b) * P₀ B_N
        ≤ ∫⁻ ω, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ :=
          hB_le.trans (setLIntegral_le_lintegral _ _)
      _ ≤ ∑' n : ℕ, P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := (hPhi N).trans (sum_le_tsum _)
      _ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := htsum_τ.symm
  by_cases htop : P₀ {ω | τ ω = ⊤} = 0
  · have huniv : P₀ {ω | τ ω < ⊤} = 1 := by
      rw [show {ω | τ ω < ⊤} = (τ ⁻¹' {⊤})ᶜ from by ext ω; simp [lt_top_iff_ne_top],
        measure_compl (hτ_meas (measurableSet_singleton ⊤)) (measure_ne_top P₀ _), measure_univ,
        show P₀ (τ ⁻¹' {⊤}) = 0 from htop, tsub_zero]
    have hsup : ⨆ N : ℕ, P₀ {ω | τ ω ≤ (N : WithTop ℕ)} = 1 := by
      rw [← huniv, show {ω | τ ω < ⊤} = ⋃ N : ℕ, {ω | τ ω ≤ (N : WithTop ℕ)} from by
        ext ω; simp only [mem_iUnion, mem_ofPred_eq, lt_top_iff_ne_top]
        exact ⟨fun h ↦ let ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp h; ⟨N, hN ▸ le_rfl⟩,
          fun ⟨N, hN⟩ ht ↦ by simp [ht] at hN⟩]
      exact (Monotone.measure_iUnion (μ := P₀) (s := fun N : ℕ ↦ {ω | τ ω ≤ (N : WithTop ℕ)})
        fun _ _ h ω (hω : τ ω ≤ _) ↦ hω.trans (Nat.cast_le.mpr h)).symm
    calc ENNReal.ofReal (Real.exp b)
        = ⨆ N : ℕ, ENNReal.ofReal (Real.exp b) * P₀ {ω | τ ω ≤ (N : WithTop ℕ)} := by
          rw [← ENNReal.mul_iSup, hsup, mul_one]
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := iSup_le hN_bound
  · have htop_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ = ⊤ := top_unique <| by
      calc ⊤ = ∫⁻ _ in {ω | τ ω = ⊤}, (⊤ : ℝ≥0∞) ∂P₀ := by
            rw [setLIntegral_const, ENNReal.top_mul htop]
        _ = ∫⁻ ω in {ω | τ ω = ⊤}, ENat.toENNReal (τ ω) ∂P₀ := setLIntegral_congr_fun
            (hτ_meas (measurableSet_singleton ⊤)) fun ω hω ↦ by
              simp only [mem_ofPred_eq] at hω; rw [hω]; rfl
        _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := setLIntegral_le_lintegral _ _
    rw [htop_int]; exact le_top

/-- **Lemma IV.1 (`\label{lem:fa_wla}`, unconditional false-alarm membership)**: for `1 ≤ w` and
`0 < α ≤ 1`, `τ̄(|log α|) ∈ 𝒞_α`, without any estimator positivity assumption. -/
theorem nwlaStoppingTime_mem_falseAlarmClass {p₀ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    nwlaStoppingTime p₀ T w |Real.log α| ∈ falseAlarmClass μ p₀ α := by
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  refine ⟨isStoppingTime_nwlaStoppingTime hp₀.measurable hT hw _, ?_⟩
  rw [falseAlarmRate_le_iff, ← ENNReal.ofReal_inv_of_pos hα0]
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · rw [show |Real.log (1 : ℝ)| = 0 by simp, inv_one, ENNReal.ofReal_one]
    calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂iidSeqMeasure μ p₀ := by simp
      _ ≤ ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w 0 ω) ∂iidSeqMeasure μ p₀ :=
          lintegral_mono fun ω ↦
            (ENat.toENNReal_one.symm).trans_le
              (ENat.toENNReal_mono (one_le_nwlaStoppingTime p₀ T hw 0 ω))
  · have hlog_neg : Real.log α < 0 := Real.log_neg hα0 hlt
    have hexp : Real.exp |Real.log α| = α⁻¹ := by
      rw [abs_of_neg hlog_neg, Real.exp_neg, Real.exp_log hα0]
    simpa only [hexp] using nwla_lintegral_ge_exp hp₀ hT hw (abs_pos.mpr hlog_neg.ne)

end FalseAlarmBound

section PostChangeDelaySup

variable {d : ℕ} {μ : Measure (ObsSpace d)}

private lemma nwlaStat_seqShift_le (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w ν : ℕ} {k : ℕ} (hk : w + 1 ≤ k) (ω : TrajSpace d) :
    nwlaStat p₀ T w k (seqShift (ν - 1) ω) ≤ nwlaStat p₀ T w (ν - 1 + k) ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    rw [add_zero, nwlaStat_succ_of_gt p₀ T (Nat.lt_succ_self w),
      nwlaStat_of_le p₀ T le_rfl, max_self, zero_add,
      nwlaErealIncrement_seqShift p₀ T (Nat.lt_succ_self w),
      show ν - 1 + (w + 1) = (ν - 1 + w) + 1 by omega,
      nwlaStat_succ_of_gt p₀ T (by omega), show ν - 1 + w + 1 = ν - 1 + (w + 1) by omega]
    exact (zero_add _).symm.trans_le (add_le_add (le_max_right _ (0 : EReal)) le_rfl)
  | succ m ih =>
    have h1 : w + 1 + (m + 1) = (w + 1 + m) + 1 := by omega
    have h2 : ν - 1 + ((w + 1 + m) + 1) = (ν - 1 + (w + 1 + m)) + 1 := by omega
    simp only [h1, h2]
    rw [nwlaStat_succ_of_gt p₀ T (by omega), nwlaErealIncrement_seqShift p₀ T (by omega),
      nwlaStat_succ_of_gt p₀ T (by omega),
      show ν - 1 + (w + 1 + m) + 1 = ν - 1 + (w + 1 + m + 1) by omega]
    have hih := ih (by omega)
    exact add_le_add (max_le_max hih le_rfl) le_rfl

private lemma nwlaStoppingTime_le_add_seqShift (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (w ν : ℕ) (b : ℝ) (ω : TrajSpace d) :
    nwlaStoppingTime p₀ T w b ω ≤
      ((ν - 1 : ℕ) : WithTop ℕ) + nwlaStoppingTime p₀ T w b (seqShift (ν - 1) ω) := by
  cases hτ : nwlaStoppingTime p₀ T w b (seqShift (ν - 1) ω) with
  | top => simp
  | coe k =>
    have hle : nwlaStoppingTime p₀ T w b (seqShift (ν - 1) ω) ≤ (k : WithTop ℕ) := by
      rw [hτ]; exact le_rfl
    obtain ⟨j, hjk, hwj, hbj⟩ := nwlaStoppingTime_le_iff.mp hle
    change nwlaStoppingTime p₀ T w b ω ≤ ((ν - 1 : ℕ) : WithTop ℕ) + (k : WithTop ℕ)
    rw [← Nat.cast_add]
    refine nwlaStoppingTime_le_iff.mpr ⟨ν - 1 + j, Nat.add_le_add_left hjk (ν - 1), by omega, ?_⟩
    exact hbj.trans (nwlaStat_seqShift_le p₀ T (by omega) ω)

private lemma postChangeDelay_add_pred {α : Type*} {ν : ℕ} (hν : 1 ≤ ν) (t : WithTop ℕ) (a : α) :
    postChangeDelay (fun _ : α ↦ ((ν - 1 : ℕ) : WithTop ℕ) + t) ν a = ENat.toENNReal t := by
  rw [postChangeDelay_def]
  cases t with
  | top => rfl
  | coe k =>
    have hsub : (((ν - 1 : ℕ) : WithTop ℕ) + WithTop.some k + (1 : WithTop ℕ) -
        WithTop.some ν) = WithTop.some k := by
      change WithTop.some (ν - 1 + k + 1 - ν) = WithTop.some k
      exact congrArg WithTop.some (by omega)
    exact congrArg (fun x : WithTop ℕ ↦ ENat.toENNReal x) hsub

/-- **Lemma IV.2**: for any change-point `ν ≥ 1`,
`essSup E_ν[(τ̄(b) - ν + 1)^+ | ℱ_{ν - 1}] ≤ E_1[τ̄(b)]`. -/
theorem essSup_nwla_postChangeDelay_le {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w ν : ℕ} (hw : 1 ≤ w) (hν : 1 ≤ ν) (b : ℝ) :
    essSup
      (condExpENNReal (changePointMeasure μ p₀ p₁ ν) (obsFiltration d (ν - 1))
        (postChangeDelay (nwlaStoppingTime p₀ T w b) ν))
      (changePointMeasure μ p₀ p₁ ν) ≤
      ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ := by
  let Pν := changePointMeasure μ p₀ p₁ ν
  let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
  have hτ_meas : Measurable (nwlaStoppingTime p₀ T w b) :=
    (isStoppingTime_nwlaStoppingTime hp₀.measurable hT hw b).measurable'
  let Y : TrajSpace d → ℝ≥0∞ :=
    fun ω ↦ ENat.toENNReal (nwlaStoppingTime p₀ T w b (seqShift (ν - 1) ω))
  have hY_comap : Measurable[MeasurableSpace.comap (seqShift (ν - 1)) inferInstance] Y :=
    ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ_meas).comp
      (comap_measurable (seqShift (ν - 1)))
  have hY_meas : Measurable Y := hY_comap.mono (measurable_seqShift (ν - 1)).comap_le le_rfl
  have hdom : postChangeDelay (nwlaStoppingTime p₀ T w b) ν ≤ᵐ[Pν] Y :=
    Eventually.of_forall fun ω ↦
      (postChangeDelay_mono (nwlaStoppingTime_le_add_seqShift p₀ T w ν b ω) ν).trans_eq
        (postChangeDelay_add_pred hν (nwlaStoppingTime p₀ T w b (seqShift (ν - 1) ω)) ω)
  have hind : Indep (obsFiltration d (ν - 1)) (MeasurableSpace.comap Y inferInstance) Pν :=
    indep_of_indep_of_le_right
      (indep_obsFiltration_seqShift_changePointMeasure hp₀ hp₁ ν ν) hY_comap.comap_le
  calc essSup
        (condExpENNReal Pν (obsFiltration d (ν - 1))
          (postChangeDelay (nwlaStoppingTime p₀ T w b) ν)) Pν
      ≤ essSup (condExpENNReal Pν (obsFiltration d (ν - 1)) Y) Pν :=
        essSup_condExpENNReal_mono_ae (measurable_postChangeDelay hτ_meas ν) hY_meas hdom
    _ = ∫⁻ ω, Y ω ∂Pν :=
        essSup_condExpENNReal_of_indep ((obsFiltration d).le (ν - 1)) hY_meas hind
    _ = ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ := by
        let φ : TrajSpace d → ℝ≥0∞ := fun ω' ↦ ENat.toENNReal (nwlaStoppingTime p₀ T w b ω')
        have hφ : Measurable φ :=
          (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ_meas
        have hmap_int := lintegral_map (μ := Pν) hφ (measurable_seqShift (ν - 1))
        rw [map_seqShift_changePointMeasure hp₀ hp₁ le_rfl] at hmap_int
        exact hmap_int.symm

/-- Worst-case average detection delay bound `WADD(τ̄(b)) ≤ E_1[τ̄(b)]` following from
Lemma IV.2. -/
theorem wadd_nwlaStoppingTime_le {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (b : ℝ) :
    wadd μ p₀ p₁ (nwlaStoppingTime p₀ T w b) ≤
      ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ :=
  wadd_le_iff.mpr fun _ hν ↦ essSup_nwla_postChangeDelay_le hp₀ hp₁ hT hw hν b

end PostChangeDelaySup

section UnreflectedWalkAndTermination

variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-- Unreflected adaptive random walk `U_n` (`U_1 = … = U_w = 0`, `U_n = U_{n - 1} + Ẑ^w_n` for
`n > w`). -/
noncomputable def nwlaUnreflectedWalk (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) :
    ℕ → TrajSpace d → ℝ
  | 0, _ => 0
  | n + 1, ω =>
      if n + 1 ≤ w then 0
      else nwlaUnreflectedWalk p₀ T w n ω + nwlaIncrement p₀ T w (n + 1) ω

theorem nwlaUnreflectedWalk_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    nwlaUnreflectedWalk p₀ T w n ω = match n with
      | 0 => 0
      | k + 1 => if k + 1 ≤ w then 0
        else nwlaUnreflectedWalk p₀ T w k ω + nwlaIncrement p₀ T w (k + 1) ω := by
  cases n <;> rfl

@[simp, grind =] theorem nwlaUnreflectedWalk_zero (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) (ω : TrajSpace d) :
    nwlaUnreflectedWalk p₀ T w 0 ω = 0 := rfl

/-- For `n ≤ w`, `nwlaUnreflectedWalk p₀ T w n ω = 0`. -/
theorem nwlaUnreflectedWalk_of_le (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hnw : n ≤ w) (ω : TrajSpace d) :
    nwlaUnreflectedWalk p₀ T w n ω = 0 := by
  cases n with
  | zero => rfl
  | succ k => change (if k + 1 ≤ w then 0 else _) = 0; split_ifs; rfl

/-- For `w < n + 1`, `nwlaUnreflectedWalk p₀ T w (n + 1) ω = U_n + Ẑ^w_{n + 1}`. -/
theorem nwlaUnreflectedWalk_succ_of_gt (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n + 1) (ω : TrajSpace d) :
    nwlaUnreflectedWalk p₀ T w (n + 1) ω =
      nwlaUnreflectedWalk p₀ T w n ω + nwlaIncrement p₀ T w (n + 1) ω := by
  change (if n + 1 ≤ w then 0 else _) = _; split_ifs <;> [omega; rfl]

/-- At time `w + k`, `nwlaUnreflectedWalk p₀ T w (w + k) ω` equals `partialSumProcess` of the
shifted increments `j ↦ Ẑ^w_{w + 1 + j}`. -/
theorem nwlaUnreflectedWalk_add_eq_partialSumProcess (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w k : ℕ) (ω : TrajSpace d) :
    nwlaUnreflectedWalk p₀ T w (w + k) ω =
      partialSumProcess (fun j ω' ↦ nwlaIncrement p₀ T w (w + 1 + j) ω') k ω := by
  induction k with
  | zero => simp [nwlaUnreflectedWalk_of_le p₀ T le_rfl]
  | succ k ih =>
    rw [partialSumProcess_succ, ← ih, show w + (k + 1) = (w + k) + 1 by omega,
      nwlaUnreflectedWalk_succ_of_gt p₀ T (by omega), show w + k + 1 = w + 1 + k by omega]

/-- Pathwise dominance `(U_n : EReal) ≤ W̄^w(n)` whenever `0 < windowEstimate T w m ω (X_m)`
for all `w < m ≤ n`. -/
theorem nwlaUnreflectedWalk_le_nwlaStat_of_pos (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) {w n : ℕ} {ω : TrajSpace d}
    (hpos : ∀ m, w < m → m ≤ n → 0 < windowEstimate T w m ω (seqObs d m ω)) :
    (nwlaUnreflectedWalk p₀ T w n ω : EReal) ≤ nwlaStat p₀ T w n ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hkw : k + 1 ≤ w
    · rw [nwlaUnreflectedWalk_of_le p₀ T hkw, nwlaStat_of_le p₀ T hkw, EReal.coe_zero]
    · rw [nwlaUnreflectedWalk_succ_of_gt p₀ T (not_le.mp hkw),
        nwlaStat_succ_of_gt p₀ T (not_le.mp hkw), EReal.coe_add]
      have hq : 0 < windowEstimate T w (k + 1) ω (seqObs d (k + 1) ω) :=
        hpos (k + 1) (not_le.mp hkw) le_rfl
      rcases lt_or_ge 0 (p₀ (seqObs d (k + 1) ω)) with hp | hp
      · rw [nwlaErealIncrement_of_pos hq hp]
        exact add_le_add ((ih fun m hm1 hm2 ↦ hpos m hm1 (hm2.trans (Nat.le_succ _))).trans
          (le_max_left _ _)) le_rfl
      · rw [nwlaErealIncrement_apply, erealLogRatio_of_den_nonpos hq hp,
          EReal.add_top_of_ne_bot (EReal.bot_lt_zero.trans_le (le_max_right _ _)).ne']
        exact le_top

/-- Unreflected walk stopping time `τ_u(b) = inf {n > w : U_n ≥ b}` in `WithTop ℕ`. -/
noncomputable def nwlaUnreflectedStoppingTime (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) (b : ℝ)
    (ω : TrajSpace d) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ b ≤ nwlaUnreflectedWalk p₀ T w n ω})

theorem nwlaUnreflectedStoppingTime_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w : ℕ) (b : ℝ)
    (ω : TrajSpace d) :
    nwlaUnreflectedStoppingTime p₀ T w b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | w < n ∧ b ≤ nwlaUnreflectedWalk p₀ T w n ω}) := rfl

/-- Characterization `nwlaUnreflectedStoppingTime p₀ T w b ω ≤ n`. -/
theorem nwlaUnreflectedStoppingTime_le_iff {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {w n : ℕ} {b : ℝ}
    {ω : TrajSpace d} :
    nwlaUnreflectedStoppingTime p₀ T w b ω ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, w < k ∧ b ≤ nwlaUnreflectedWalk p₀ T w k ω :=
  sInf_natCast_image_le_iff

/-- **Lemma IV.3**: pathwise stopping-time dominance `τ̄(b) ≤ τ_u(b)`
when `0 < windowEstimate T w n ω (seqObs d n ω)` for all `w < n`. -/
theorem nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) {w : ℕ} (b : ℝ) {ω : TrajSpace d}
    (hpos : ∀ n, w < n → 0 < windowEstimate T w n ω (seqObs d n ω)) :
    nwlaStoppingTime p₀ T w b ω ≤ nwlaUnreflectedStoppingTime p₀ T w b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, hbn⟩, rfl⟩
  exact sInf_le ⟨n, ⟨hwn, (EReal.coe_le_coe_iff.mpr hbn).trans
    (nwlaUnreflectedWalk_le_nwlaStat_of_pos p₀ T (fun m hm _ ↦ hpos m hm))⟩, rfl⟩

private lemma sum_range_mul_subcycle (f : ℕ → ℝ) (m N : ℕ) :
    ∑ i ∈ Finset.range (m * N), f i =
      ∑ j : Fin m, ∑ ℓ ∈ Finset.range N, f (m * ℓ + j.1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ f (m * N + j)) m, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_range_succ (fun ℓ ↦ f (m * ℓ + j.1)) N).symm

private lemma measurable_nwlaIncrement_subcycle {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (j : Fin (w + 1)) (ℓ : ℕ) :
    Measurable[MeasurableSpace.comap
      (Finset.Ico ((w + 1) * ℓ + j.1) ((w + 1) * (ℓ + 1) + j.1)).restrict inferInstance]
      (fun ω : TrajSpace d ↦ nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω) := by
  set B : Finset ℕ := Finset.Ico ((w + 1) * ℓ + j.1) ((w + 1) * (ℓ + 1) + j.1)
  have hcoord (t : ℕ) (ht : t ∈ B) :
      Measurable[MeasurableSpace.comap B.restrict inferInstance] (fun ω : TrajSpace d ↦ ω t) := by
    let res : TrajSpace d → B → ObsSpace d := B.restrict
    change Measurable[MeasurableSpace.comap res inferInstance]
      ((fun u : B → ObsSpace d ↦ u ⟨t, ht⟩) ∘ res)
    exact (@measurable_pi_apply B (fun _ ↦ ObsSpace d) (fun _ ↦ inferInstance) ⟨t, ht⟩).comp
      (comap_measurable res)
  have hstep : (w + 1) * ℓ + w < (w + 1) * (ℓ + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hobs : Measurable[MeasurableSpace.comap B.restrict inferInstance]
      (seqObs d (w + 1 + ((w + 1) * ℓ + j.1))) :=
    hcoord ((w + 1 + ((w + 1) * ℓ + j.1)) - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have htup : Measurable[MeasurableSpace.comap B.restrict inferInstance]
      (fun ω : TrajSpace d ↦
        fun r : Fin w ↦ seqObs d ((w + 1 + ((w + 1) * ℓ + j.1)) - w + r.1) ω) :=
    @Measurable.of_eval _ _ _ (MeasurableSpace.comap B.restrict inferInstance) _ _ fun r ↦
      hcoord ((w + 1 + ((w + 1) * ℓ + j.1)) - w + r.1 - 1)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  exact Real.measurable_log.comp
    (((hT.measurable_uncurry hw).comp (htup.prodMk hobs)).div (hp₀.comp hobs))

private lemma indepFun_nwlaIncrement_subcycle {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (j : Fin (w + 1)) :
    Pairwise ((· ⟂ᵢ[iidSeqMeasure μ p₁] ·) on
      fun ℓ ω ↦ nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω) := by
  intro ℓ₁ ℓ₂ hne
  let B₁ : Finset ℕ := Finset.Ico ((w + 1) * ℓ₁ + j.1) ((w + 1) * (ℓ₁ + 1) + j.1)
  let B₂ : Finset ℕ := Finset.Ico ((w + 1) * ℓ₂ + j.1) ((w + 1) * (ℓ₂ + 1) + j.1)
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
    rcases Finset.mem_Ico.mp ht1 with ⟨_, h1⟩
    rcases Finset.mem_Ico.mp ht2 with ⟨h2, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (w + 1) * (ℓ₁ + 1) ≤ (w + 1) * ℓ₂ := Nat.mul_le_mul_left (w + 1) hlt; omega
    · have : (w + 1) * (ℓ₂ + 1) ≤ (w + 1) * ℓ₁ := Nat.mul_le_mul_left (w + 1) hgt; omega
  obtain ⟨f₁, hf₁, heq₁⟩ :=
    (measurable_nwlaIncrement_subcycle hp₀ hT hw j ℓ₁).exists_eq_measurable_comp
  obtain ⟨f₂, hf₂, heq₂⟩ :=
    (measurable_nwlaIncrement_subcycle hp₀ hT hw j ℓ₂).exists_eq_measurable_comp
  dsimp only [Function.onFun]; rw [heq₁, heq₂]
  exact ((iIndepFun_iidSeqMeasure hp₁).indepFun_finset B₁ B₂ hdisj measurable_pi_apply).comp hf₁ hf₂

private lemma identDistrib_nwlaIncrement_subcycle {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (j : Fin (w + 1)) (ℓ : ℕ) :
    IdentDistrib (fun ω ↦ nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω)
      (fun ω ↦ nwlaIncrement p₀ T w (w + 1 + j.1) ω)
      (iidSeqMeasure μ p₁) (iidSeqMeasure μ p₁) := by
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hwj : w < w + 1 + j.1 := by omega
  have hcomp : (fun ω : TrajSpace d ↦ nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω) =
      (fun ω : TrajSpace d ↦ nwlaIncrement p₀ T w (w + 1 + j.1) ω) ∘
        seqShift ((w + 1) * ℓ) := by
    ext ω; rw [Function.comp_apply, nwlaIncrement_seqShift p₀ T hwj]; congr 1; omega
  rw [hcomp]
  exact IdentDistrib.comp
    ⟨(measurable_seqShift ((w + 1) * ℓ)).aemeasurable, aemeasurable_id,
      by simpa using map_seqShift_iidSeqMeasure hp₁ ((w + 1) * ℓ)⟩
    (measurable_nwlaIncrement hp₀ hT hw hwj)

/-- **Lemma IV.4 (`\label{lem:wla_stop}`, unreflected stopping finiteness)**: if `Î > 0` and
`Ẑ^w_{w + 1}` is `ℙ_1`-integrable, then `τ_u(b) < ∞` almost surely under `ℙ_1`. -/
theorem ae_nwlaUnreflectedStoppingTime_lt_top {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁)) (b : ℝ) :
    ∀ᵐ ω ∂iidSeqMeasure μ p₁, nwlaUnreflectedStoppingTime p₀ T w b ω < ⊤ := by
  let P₁ := iidSeqMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let Ihat := nwlaMeanDrift μ p₀ p₁ T w
  have hslln : ∀ j : Fin (w + 1), ∀ᵐ ω ∂P₁,
      Tendsto (fun N : ℕ ↦
        (∑ ℓ ∈ Finset.range N, nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω) / (N : ℝ))
        atTop (𝓝 Ihat) := by
    intro j
    have hwj : w < w + 1 + j.1 := by omega
    have h0 : (fun ω ↦ nwlaIncrement p₀ T w (w + 1 + ((w + 1) * 0 + j.1)) ω) =
        fun ω ↦ nwlaIncrement p₀ T w (w + 1 + j.1) ω := by ext ω; congr 1; omega
    have hint_j : Integrable (fun ω ↦ nwlaIncrement p₀ T w (w + 1 + ((w + 1) * 0 + j.1)) ω) P₁ := by
      rw [h0]; exact (integrable_nwlaIncrement_iff hp₀ hp₁ hT hw hwj).mpr hint
    have heq_j : ∫ ω, nwlaIncrement p₀ T w (w + 1 + ((w + 1) * 0 + j.1)) ω ∂P₁ = Ihat := by
      rw [h0]; exact integral_nwlaIncrement_eq_nwlaMeanDrift hp₀ hp₁ hT hw hwj
    have hlaw := strong_law_ae_real
      (fun ℓ ω ↦ nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω)
      hint_j (indepFun_nwlaIncrement_subcycle hp₀ hp₁ hT hw j)
      (fun ℓ ↦ by simpa only [Nat.mul_zero, zero_add] using
        identDistrib_nwlaIncrement_subcycle hp₀ hp₁ hT hw j ℓ)
    rwa [heq_j] at hlaw
  filter_upwards [ae_all_iff.mpr hslln] with ω hω
  have hev_all : ∀ᶠ N : ℕ in atTop,
      (∀ j : Fin (w + 1),
        Ihat / 2 ≤ (∑ ℓ ∈ Finset.range N,
          nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω) / (N : ℝ)) ∧
        1 ≤ N ∧ max b 0 / (Ihat / 2) ≤ (N : ℝ) := by
    refine ((eventually_all.mpr fun j ↦
        ((hω j).eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le).and
      ((eventually_ge_atTop 1).and (eventually_ge_atTop (Nat.ceil (max b 0 / (Ihat / 2))))))
      |>.mono fun N ⟨hN1, hN2, hN3⟩ ↦ ⟨hN1, hN2, (Nat.le_ceil _).trans (Nat.cast_le.mpr hN3)⟩
  obtain ⟨N, hNj, hN1, hNb⟩ := hev_all.exists
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hsum_ge : b ≤ nwlaUnreflectedWalk p₀ T w (w + (w + 1) * N) ω := by
    rw [nwlaUnreflectedWalk_add_eq_partialSumProcess, partialSumProcess_def]; dsimp only
    rw [sum_range_mul_subcycle]
    have htot : ((w + 1 : ℕ) : ℝ) * ((Ihat / 2) * (N : ℝ)) ≤
        ∑ j : Fin (w + 1), ∑ ℓ ∈ Finset.range N,
          nwlaIncrement p₀ T w (w + 1 + ((w + 1) * ℓ + j.1)) ω := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (le_div_iff₀ hNpos).mp (hNj j)
    have hb_le : b ≤ ((w + 1 : ℕ) : ℝ) * ((Ihat / 2) * (N : ℝ)) := by
      have hw1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 w
      have hhalf : max b 0 ≤ (Ihat / 2) * (N : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ (by linarith)).mp hNb
      nlinarith [le_max_left b 0, le_max_right b 0]
    exact hb_le.trans htot
  exact lt_of_le_of_lt (nwlaUnreflectedStoppingTime_le_iff.mpr
    ⟨w + (w + 1) * N, le_rfl, by nlinarith, hsum_ge⟩) (WithTop.coe_lt_top _)

/-- Almost-sure termination `τ̄(b) < ∞` under `ℙ_1` when `Î > 0`, `Ẑ^w_{w + 1}` is
`ℙ_1`-integrable, and `0 < p̂^w_{w + 1}(X_{w + 1})` `ℙ_1`-almost surely, combining Lemmas IV.3
and IV.4. -/
theorem ae_nwlaStoppingTime_lt_top {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    (b : ℝ) :
    ∀ᵐ ω ∂iidSeqMeasure μ p₁, nwlaStoppingTime p₀ T w b ω < ⊤ := by
  have hpos_all : ∀ᵐ ω ∂iidSeqMeasure μ p₁,
      ∀ n, w < n → 0 < windowEstimate T w n ω (seqObs d n ω) := by
    rw [ae_all_iff]; intro n
    by_cases hwn : w < n
    · have hm : Measurable fun ω ↦ windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω) :=
        (hT.measurable_windowEstimate hw (w + 1)).comp
          (measurable_id.prodMk (measurable_seqObs d _))
      have hae := hpos_w
      rw [← map_seqShift_iidSeqMeasure hp₁ (n - w - 1), ae_map_iff
        (measurable_seqShift _).aemeasurable (measurableSet_lt measurable_const hm)] at hae
      refine hae.mono fun ω hω _ ↦ ?_
      have hsh : windowEstimate T w n ω (seqObs d n ω) =
          windowEstimate T w (w + 1) (seqShift (n - w - 1) ω)
            (seqObs d (w + 1) (seqShift (n - w - 1) ω)) := by
        simp only [windowEstimate_apply, seqObs_def, seqShift_apply]
        congr 1 <;> [exact funext fun j ↦ congrArg ω (by omega); exact congrArg ω (by omega)]
      rwa [hsh]
    · exact Eventually.of_forall fun _ h ↦ absurd h hwn
  filter_upwards [ae_nwlaUnreflectedStoppingTime_lt_top hp₀ hp₁ hT hw hdrift hint b,
    hpos_all] with ω hω hpos
  exact lt_of_le_of_lt (nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos p₀ T b hpos) hω

end UnreflectedWalkAndTermination

end Papers.arxiv_2311_15128

end
