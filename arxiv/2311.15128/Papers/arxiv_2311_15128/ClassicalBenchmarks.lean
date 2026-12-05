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

public import Papers.arxiv_2311_15128.SequentialHelpers
public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.LikelihoodRatioTest
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Classical Quickest Change Detection Benchmarks: Page's CuSum and Lai's Minimax Bound

Page's CuSum (`pageCusumStat`, `pageCusumStoppingTime`,
`pageCusumStoppingTime_mem_falseAlarmClass`), Lai's GLR (`laiGLRStoppingTime`,
`SatisfiesLaiUpperLLR`, `SatisfiesLaiLowerLLR`, `satisfiesLaiLowerLLR_of_kl_pos`), Lai's (1998)
minimax bound (`liminf_minimaxWADD_div_ge`, `liminf_minimaxWADD_div_ge_of_kl_pos`), and Lorden
(1971) / Page (1954) optimality (`pageCusum_asymptotic_optimality`), under standard Lean axioms.
`pageCusumStat` and `laiGLRStoppingTime` use extended-real `erealLogRatio` increments (and an
`EReal`-valued parameter supremum for GLR) to avoid zero-density or empty-parameter junk values.
Source: `main.tex` (`\label{def:cusum}` 337–353,
`\label{eq:lai_upper}`–`\label{eq:lai_perf}` 354–390). Errata: none.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

section Helpers
private noncomputable abbrev llr (p₀ p₁ : ObsSpace d → ℝ) (x : ObsSpace d) : ℝ :=
  Real.log (p₁ x / p₀ x)
private noncomputable abbrev llrSum (p₀ p₁ : ObsSpace d → ℝ) (a b : ℕ) (ω : TrajSpace d) : ℝ :=
  ∑ i ∈ Finset.Icc a b, llr p₀ p₁ (seqObs d i ω)
private noncomputable abbrev erealLLR (p₀ p₁ : ObsSpace d → ℝ) (x : ObsSpace d) : EReal :=
  erealLogRatio (p₁ x) (p₀ x)
private noncomputable abbrev erealLLRSum (p₀ p₁ : ObsSpace d → ℝ) (a b : ℕ) (ω : TrajSpace d) :
    EReal :=
  ∑ i ∈ Finset.Icc a b, erealLLR p₀ p₁ (seqObs d i ω)
private noncomputable def logRatioIncr (p₀ p₁ : ObsSpace d → ℝ) (j : ℕ) (ω : TrajSpace d) :
    ℝ := llr p₀ p₁ (seqObs d (j + 1) ω)
private lemma meas_llr {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) :
    Measurable (llr p₀ p₁) := Real.measurable_log.comp (hp₁.div hp₀)
private lemma meas_llr_filt {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀) (hp₁ : Measurable p₁)
    {i m : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) : Measurable[obsFiltration d m] fun ω ↦
    llr p₀ p₁ (seqObs d i ω) := (meas_llr hp₀ hp₁).comp (measurable_seqObs_obsFiltration hi1 him)
private lemma meas_erealLLR_filt {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : Measurable p₁) {i m : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    Measurable[obsFiltration d m] fun ω ↦ erealLLR p₀ p₁ (seqObs d i ω) :=
  measurable_erealLogRatio.comp ((hp₁.comp (measurable_seqObs_obsFiltration hi1 him)).prodMk
    (hp₀.comp (measurable_seqObs_obsFiltration hi1 him)))
private lemma toENNReal_natCast (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = n := ENat.toENNReal_coe n
private lemma measSet_lt_of_isStoppingTime {τ : TrajSpace d → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration d) τ) {m : ℕ} (hm : 1 ≤ m) :
    MeasurableSet[obsFiltration d (m - 1)] {ω | τ ω < (m : WithTop ℕ)} :=
  (show {ω | τ ω < (m : WithTop ℕ)} = {ω | τ ω ≤ ((m - 1 : ℕ) : WithTop ℕ)} from by
    ext ω; simp only [mem_ofPred_eq]; cases τ ω with | top => simp | coe k =>
      change (k : WithTop ℕ) < (m : WithTop ℕ) ↔ (k : WithTop ℕ) ≤ _
      rw [Nat.cast_lt, Nat.cast_le]; omega) ▸ hτ (m - 1)
private lemma measSet_ge_of_isStoppingTime {τ : TrajSpace d → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration d) τ) {ν : ℕ} (hν : 1 ≤ ν) :
    MeasurableSet[obsFiltration d (ν - 1)] {ω | (ν : WithTop ℕ) ≤ τ ω} :=
  (show {ω | (ν : WithTop ℕ) ≤ τ ω} = {ω | τ ω < (ν : WithTop ℕ)}ᶜ from by ext ω; simp only
    [mem_compl_iff, mem_ofPred_eq, not_lt]) ▸ (measSet_lt_of_isStoppingTime hτ hν).compl
private lemma sum_Icc_seqObs (f : ObsSpace d → ℝ) {a k : ℕ} (ha : 1 ≤ a) (ω : TrajSpace d) :
    ∑ i ∈ Finset.Icc a (a + k - 1), f (seqObs d i ω) =
      ∑ j ∈ Finset.range k, f ((seqShift (a - 1) ω) j) := by
  rw [show Finset.Icc a (a + k - 1) = Finset.Ico a (a + k) from by ext; simp; omega,
    Finset.sum_Ico_eq_sum_range, show a + k - a = k by omega]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [seqObs_def, seqShift_apply]; congr 2; omega
private lemma sum_Icc_one_seqObs (f : ObsSpace d → ℝ) (n : ℕ) (ω : TrajSpace d) :
    ∑ i ∈ Finset.Icc 1 n, f (seqObs d i ω) = ∑ j ∈ Finset.range n, f (ω j) := by
  simpa only [Nat.sub_self, seqShift_zero, show 1 + n - 1 = n by omega] using
    sum_Icc_seqObs f (a := 1) (k := n) le_rfl ω
private lemma condExp_seqObs_succ_iid {μ : Measure (ObsSpace d)} {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) {h : ObsSpace d → ℝ} (hh_m : Measurable h)
    (hh_int : Integrable h (densityMeasure μ p)) (n : ℕ) :
    Integrable (fun ω ↦ h (seqObs d (n + 1) ω)) (iidSeqMeasure μ p) ∧
      (iidSeqMeasure μ p)[fun ω ↦ h (seqObs d (n + 1) ω) | obsFiltration d n]
        =ᵐ[iidSeqMeasure μ p] fun _ ↦ ∫ x, h x ∂densityMeasure μ p := by
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  have hc : (fun ω : TrajSpace d ↦ h (seqObs d (n + 1) ω)) = (fun u ↦ h (u 0)) ∘ seqShift n :=
    funext fun ω ↦ by simp only [seqObs_succ, comp_apply, seqShift_apply, add_zero]
  have hm := (measurable_seqObs d (n + 1)).aemeasurable (μ := iidSeqMeasure μ p)
  have hce := condExp_indep_eq (measurable_seqShift n).comap_le ((obsFiltration d).le n) (hc ▸
    ((hh_m.comp (measurable_pi_apply 0)).comp (comap_measurable (seqShift n))).stronglyMeasurable)
    (indep_obsFiltration_seqShift_iidSeqMeasure hp n).symm
  rw [← integral_map hm hh_m.aestronglyMeasurable, map_seqObs_iidSeqMeasure hp (n + 1)] at hce
  exact ⟨(integrable_map_measure hh_m.aestronglyMeasurable hm).mp
    (map_seqObs_iidSeqMeasure hp (n + 1) ▸ hh_int), hce⟩
private lemma toReal_densityKLDiv_of_isProbDensity {μ : Measure (ObsSpace d)}
    {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤) : Integrable (llr p₀ p₁) (densityMeasure μ p₁) ∧
      (densityKLDiv μ p₁ p₀).toReal = ∫ x, llr p₀ p₁ x ∂densityMeasure μ p₁ := by
  let q x := p₀ x + p₁ x; let S : Set (ObsSpace d) := {x | 0 < q x}; let μ' := μ.restrict S
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (hp₀.measurable.add hp₁.measurable)
  let A (k : ℕ) := Sᶜ ∪ {x | 1 / ((k : ℝ) + 1) ≤ q x}
  have hfin k : μ' (A k) < ⊤ := (measure_union_le _ _).trans_lt <| by
    rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty, zero_add]
    exact (Measure.restrict_le_self _).trans_lt
      ((hp₀.integrable.add hp₁.integrable).measure_ge_lt_top (by positivity))
  have hspan : ⋃ k : ℕ, A k = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, A, mem_union, mem_compl_iff, mem_ofPred_eq]
    exact (le_or_gt (q x) 0).elim (fun h ↦ ⟨0, .inl h.not_gt⟩) fun h ↦ ⟨⌈1 / q x⌉₊, .inr
      ((one_div_lt (by positivity) h).mpr (lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _))).le⟩
  have mk {p} (hp : IsProbDensity μ p) (hle : ∀ x, p x ≤ q x) :
      IsProbDensity μ' p ∧ densityMeasure μ' p = densityMeasure μ p := by
    have hs x (hx : x ∉ S) : p x = 0 := le_antisymm ((hle x).trans (not_lt.mp hx)) (hp.nonneg x)
    refine ⟨⟨hp.measurable, hp.nonneg, hp.integrable.integrableOn,
      (setIntegral_eq_integral_of_forall_compl_eq_zero hs).trans hp.integral_eq_one⟩, ?_⟩
    ext E hE; rw [densityMeasure_def, densityMeasure_def, withDensity_apply _ hE,
      withDensity_apply _ hE, Measure.restrict_restrict hE, ← lintegral_inter_add_sdiff _ E hS,
      (setLIntegral_congr_fun (hE.diff hS) fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr
        (hs _ hx.2).le).trans lintegral_zero, add_zero]
  obtain ⟨hp₀', hd₀⟩ := mk hp₀ fun x ↦ le_add_of_nonneg_right (hp₁.nonneg x)
  obtain ⟨hp₁', hd₁⟩ := mk hp₁ fun x ↦ le_add_of_nonneg_left (hp₀.nonneg x)
  obtain ⟨hint, hkl⟩ := @toReal_densityKLDiv_eq_integral _ _ μ' ⟨⟨⟨A, fun _ ↦ trivial, hfin,
    hspan⟩⟩⟩ p₁ p₀ hp₁' hp₀' (by rwa [densityKLDiv_def, hd₁, hd₀, ← densityKLDiv_def])
  exact ⟨hd₁ ▸ hint, (by rw [densityKLDiv_def, ← hd₁, ← hd₀, ← densityKLDiv_def] :
    (densityKLDiv μ p₁ p₀).toReal = _).trans (hd₁ ▸ hkl)⟩
private lemma llr_seqObs_int_exp {μ : Measure (ObsSpace d)} {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    (i : ℕ) : Integrable (fun ω ↦ llr p₀ p₁ (seqObs d i ω)) (iidSeqMeasure μ p₁) ∧
      ∫ ω, llr p₀ p₁ (seqObs d i ω) ∂iidSeqMeasure μ p₁ = (densityKLDiv μ p₁ p₀).toReal := by
  obtain ⟨hint, hkl⟩ := toReal_densityKLDiv_of_isProbDensity hp₀ hp₁ hI_fin
  have hm : AEStronglyMeasurable (llr p₀ p₁) ((iidSeqMeasure μ p₁).map (seqObs d i)) :=
    (meas_llr hp₀.measurable hp₁.measurable).aestronglyMeasurable
  exact ⟨(integrable_map_measure hm (measurable_seqObs d i).aemeasurable).mp
    ((map_seqObs_iidSeqMeasure hp₁ i).symm ▸ hint), (integral_map (measurable_seqObs d
      i).aemeasurable hm).symm.trans (by rw [map_seqObs_iidSeqMeasure hp₁ i, hkl])⟩
end Helpers

section PageCusum
/-- Page's CuSum statistic `W(n) = max_{1 ≤ k ≤ n} ∑_{i=k}^n erealLogRatio(p₁(X_i), p₀(X_i))`
(`0` at `0`). -/
noncomputable def pageCusumStat (p₀ p₁ : ObsSpace d → ℝ) (n : ℕ) (ω : TrajSpace d) : EReal :=
  if h : 1 ≤ n then (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun k ↦
    ∑ i ∈ Finset.Icc k n, erealLogRatio (p₁ (seqObs d i ω)) (p₀ (seqObs d i ω)) else 0
theorem pageCusumStat_def (p₀ p₁ : ObsSpace d → ℝ) (n : ℕ) (ω : TrajSpace d) :
    pageCusumStat p₀ p₁ n ω = if h : 1 ≤ n then (Finset.Icc 1 n).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun k ↦
        ∑ i ∈ Finset.Icc k n, erealLogRatio (p₁ (seqObs d i ω)) (p₀ (seqObs d i ω))
      else 0 := by rfl
@[simp, grind =] theorem pageCusumStat_zero (p₀ p₁ : ObsSpace d → ℝ) (ω : TrajSpace d) :
    pageCusumStat p₀ p₁ 0 ω = 0 := by rw [pageCusumStat_def]; simp
/-- At `n = 1`, `pageCusumStat` equals `erealLogRatio (p₁(X₁)) (p₀(X₁))`. -/
theorem pageCusumStat_one (p₀ p₁ : ObsSpace d → ℝ) (ω : TrajSpace d) :
    pageCusumStat p₀ p₁ 1 ω = erealLogRatio (p₁ (seqObs d 1 ω)) (p₀ (seqObs d 1 ω)) := by
  rw [pageCusumStat_def]; split_ifs with h
  · simp [Finset.Icc_self]
  · exact absurd le_rfl h
/-- Recursive update `W(n + 1) = max W(n) 0 + erealLogRatio (p₁(X_{n+1})) (p₀(X_{n+1}))`. -/
theorem pageCusumStat_succ (p₀ p₁ : ObsSpace d → ℝ) (n : ℕ) (ω : TrajSpace d) :
    pageCusumStat p₀ p₁ (n + 1) ω = max (pageCusumStat p₀ p₁ n ω) 0 +
      erealLogRatio (p₁ (seqObs d (n + 1) ω)) (p₀ (seqObs d (n + 1) ω)) := by
  cases n with | zero => simpa [pageCusumStat_zero] using pageCusumStat_one p₀ p₁ ω | succ m =>
    let z i : EReal := erealLLR p₀ p₁ (seqObs d i ω); let S k M : EReal := ∑ i ∈ Finset.Icc k M, z i
    have hsp {k} (hk : k ≤ m + 1) : S k (m + 2) = S k (m + 1) + z (m + 2) := by
      dsimp only [S]; rw [show Finset.Icc k (m + 2) = insert (m + 2) (Finset.Icc k (m + 1)) from
        by ext; simp; omega, Finset.sum_insert (by simp), add_comm]
    rw [pageCusumStat_def, pageCusumStat_def]; split_ifs <;> try omega
    let hm2 : (Finset.Icc 1 (m + 2)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let hm1 : (Finset.Icc 1 (m + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    change (Finset.Icc 1 (m + 2)).sup' hm2 (fun k ↦ S k (m + 2)) =
      max ((Finset.Icc 1 (m + 1)).sup' hm1 fun k ↦ S k (m + 1)) 0 + z (m + 2)
    cases hz : z (m + 2) using EReal.rec with
    | bot =>
      rw [EReal.add_bot]; refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) bot_le
      obtain ⟨_, hkm⟩ := Finset.mem_Icc.mp hk; rcases eq_or_lt_of_le hkm with rfl | hlt
      · simp [S, hz]
      · rw [hsp (Nat.lt_succ_iff.mp hlt), hz, EReal.add_bot]
    | top =>
      have htop : (Finset.Icc 1 (m + 2)).sup' hm2 (fun k ↦ S k (m + 2)) = ⊤ :=
        top_unique <| (by simp [S, hz] : (⊤ : EReal) ≤ S (m + 2) (m + 2)).trans
          (Finset.le_sup' (fun k ↦ S k (m + 2)) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      have hne : max ((Finset.Icc 1 (m + 1)).sup' hm1 fun k ↦ S k (m + 1)) 0 ≠ ⊥ :=
        (EReal.bot_lt_zero.trans_le (le_max_right _ _)).ne'
      rw [htop, EReal.add_top_of_ne_bot hne]
    | coe r =>
      let A := (Finset.Icc 1 (m + 2)).sup' hm2 fun k ↦ S k (m + 2)
      refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
      · obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk; rcases eq_or_lt_of_le hkm with rfl | hlt
        · rw [show S (m + 2) (m + 2) = (r : EReal) from by simp [S, hz]]
          exact (zero_add (r : EReal)).symm.trans_le
            (add_le_add (le_max_right _ (0 : EReal)) le_rfl)
        · have hk' : k ≤ m + 1 := Nat.lt_succ_iff.mp hlt; rw [hsp hk', hz]
          exact add_le_add ((Finset.le_sup' (fun j ↦ S j (m + 1))
            (Finset.mem_Icc.mpr ⟨hk1, hk'⟩)).trans (le_max_left _ _)) le_rfl
      · have hcancel : ∀ x : EReal, (x + (r : EReal)) + ((-r : ℝ) : EReal) = x := fun x ↦ by
          rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
        have hcancel' : ∀ x : EReal, (x + ((-r : ℝ) : EReal)) + (r : EReal) = x := fun x ↦ by
          rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
        have hmax : max ((Finset.Icc 1 (m + 1)).sup' hm1 fun k ↦ S k (m + 1)) 0 ≤
            A + ((-r : ℝ) : EReal) := max_le (Finset.sup'_le _ _ fun k hk ↦ by
          obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
          rw [← hcancel (S k (m + 1)), ← hz, ← hsp hkm]
          exact add_le_add (Finset.le_sup' (fun j ↦ S j (m + 2))
            (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)) le_rfl) (by
          rw [← hcancel 0, zero_add, ← hz]
          have hlast : z (m + 2) = S (m + 2) (m + 2) := by simp [S]
          exact add_le_add (hlast ▸ Finset.le_sup' (fun j ↦ S j (m + 2))
            (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) le_rfl)
        exact (add_le_add hmax le_rfl).trans_eq (hcancel' A)
/-- Page's CuSum stopping rule `τ_Page(b) = inf {n ≥ 1 : (b : EReal) ≤ W(n)}`. -/
noncomputable def pageCusumStoppingTime (p₀ p₁ : ObsSpace d → ℝ) (b : ℝ) (ω : TrajSpace d) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ (b : EReal) ≤ pageCusumStat p₀ p₁ n ω})
theorem pageCusumStoppingTime_def (p₀ p₁ : ObsSpace d → ℝ) (b : ℝ) (ω : TrajSpace d) :
    pageCusumStoppingTime p₀ p₁ b ω = sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | 1 ≤ n ∧ (b : EReal) ≤ pageCusumStat p₀ p₁ n ω}) := by rfl
private lemma pageCusumStat_eq_of_pos {p₀ p₁ : ObsSpace d → ℝ} {n : ℕ} {ω : TrajSpace d}
    (hpos : ∀ i ∈ Finset.Icc 1 n, 0 < p₀ (seqObs d i ω) ∧ 0 < p₁ (seqObs d i ω)) :
    pageCusumStat p₀ p₁ n ω = ((if h : 1 ≤ n then (Finset.Icc 1 n).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun k ↦ llrSum p₀ p₁ k n ω else 0 : ℝ) : EReal) := by
  rw [pageCusumStat_def]; split_ifs with h
  · let hs : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
    let φ : ℝ →+ EReal := ⟨⟨fun x : ℝ ↦ (x : EReal), EReal.coe_zero⟩, EReal.coe_add⟩
    have hsum : ∀ k ∈ Finset.Icc 1 n, (∑ i ∈ Finset.Icc k n,
        erealLogRatio (p₁ (seqObs d i ω)) (p₀ (seqObs d i ω))) =
        ((llrSum p₀ p₁ k n ω : ℝ) : EReal) := fun k hk ↦ by
      change _ = φ (∑ i ∈ Finset.Icc k n, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)))
      rw [map_sum]
      exact Finset.sum_congr rfl fun i hi ↦
        have hi' := Finset.mem_Icc.mp hi; have hk' := Finset.mem_Icc.mp hk
        have hp := hpos i (Finset.mem_Icc.mpr ⟨hk'.1.trans hi'.1, hi'.2⟩)
        erealLogRatio_of_pos hp.2 hp.1
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
    · rw [hsum k hk, EReal.coe_le_coe_iff]
      exact Finset.le_sup' (fun j ↦ llrSum p₀ p₁ j n ω) hk
    · obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hs fun k ↦ llrSum p₀ p₁ k n ω
      rw [hmax, ← hsum k hk]
      exact Finset.le_sup' (fun j ↦ ∑ i ∈ Finset.Icc j n,
        erealLogRatio (p₁ (seqObs d i ω)) (p₀ (seqObs d i ω))) hk
  · simp
private lemma cusumProcess_page_eq_of_pos {p₀ p₁ : ObsSpace d → ℝ} {n : ℕ} {ω : TrajSpace d}
    (hpos : ∀ i ∈ Finset.Icc 1 n, 0 < p₀ (seqObs d i ω) ∧ 0 < p₁ (seqObs d i ω)) :
    ((cusumProcess (logRatioIncr p₀ p₁) n ω : ℝ) : EReal) = max (pageCusumStat p₀ p₁ n ω) 0 := by
  have hcoe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
    EReal.coe_strictMono.monotone.map_max
  induction n with
  | zero => simp only [cusumProcess_zero, pageCusumStat_zero, max_self, EReal.coe_zero]
  | succ n ih =>
    have ih' := ih fun i hi ↦ hpos i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans n.le_succ⟩)
    have h1 := hpos (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [cusumProcess_succ, hcoe_max, EReal.coe_add, EReal.coe_zero, ih', pageCusumStat_succ]
    congr 2
    exact (erealLogRatio_of_pos h1.2 h1.1).symm
private lemma pageCusumStoppingTime_eq_cusumStoppingTime_of_pos {p₀ p₁ : ObsSpace d → ℝ}
    {b : ℝ} (hb : 0 < b) {ω : TrajSpace d}
    (hpos : ∀ i : ℕ, 0 < p₀ (seqObs d i ω) ∧ 0 < p₁ (seqObs d i ω)) :
    pageCusumStoppingTime p₀ p₁ b ω = cusumStoppingTime (logRatioIncr p₀ p₁) b ω := by
  rw [pageCusumStoppingTime_def, cusumStoppingTime_def]; congr 1; ext t
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨n, ⟨_, hW⟩, ht⟩ ↦ ⟨n, ?_, ht⟩, fun ⟨n, hW, ht⟩ ↦ ?_⟩
  · have heq := cusumProcess_page_eq_of_pos (n := n) (fun i _ ↦ hpos i)
    rw [← EReal.coe_le_coe_iff, heq]; exact le_max_of_le_left hW
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [cusumProcess_zero] at hW; exact absurd hW hb.not_ge
    · have heq := cusumProcess_page_eq_of_pos (n := n) (fun i _ ↦ hpos i)
      have hmax : (b : EReal) ≤ max (pageCusumStat p₀ p₁ n ω) 0 := by
        rw [← heq]; exact EReal.coe_le_coe_iff.mpr hW
      exact ⟨n, ⟨hn, (le_max_iff.mp hmax).resolve_right (EReal.coe_lt_coe_iff.mpr hb).not_ge⟩, ht⟩
/-- Page's CuSum rule `pageCusumStoppingTime p₀ p₁ b` is an `obsFiltration d`-stopping time. -/
theorem isStoppingTime_pageCusumStoppingTime {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) (b : ℝ) :
    IsStoppingTime (obsFiltration d) (pageCusumStoppingTime p₀ p₁ b) := by
  intro m; change MeasurableSet[obsFiltration d m] {ω | pageCusumStoppingTime p₀ p₁ b ω ≤ m}
  rw [show {ω : TrajSpace d | pageCusumStoppingTime p₀ p₁ b ω ≤ (m : WithTop ℕ)} =
      ⋃ n ∈ Finset.Icc 1 m, ⋃ k ∈ Finset.Icc 1 n,
        {ω | (b : EReal) ≤ erealLLRSum p₀ p₁ k n ω} from by
    ext ω; simp only [mem_ofPred_eq, pageCusumStoppingTime_def, sInf_natCast_le_iff, mem_iUnion,
      Finset.mem_Icc, exists_prop, pageCusumStat_def]
    refine ⟨fun ⟨n, hnm, hn1, hb⟩ ↦ ?_, fun ⟨n, ⟨hn1, hnm⟩, k, hk, hle⟩ ↦ ⟨n, hnm, hn1, ?_⟩⟩
    · split_ifs at hb; obtain ⟨k, hk, hle⟩ := (Finset.le_sup'_iff _).mp hb
      exact ⟨n, ⟨hn1, hnm⟩, k, Finset.mem_Icc.mp hk, hle⟩
    · split_ifs <;> [exact hle.trans (Finset.le_sup' (fun k ↦ erealLLRSum p₀ p₁ k n ω)
        (Finset.mem_Icc.mpr hk)); omega]]
  exact Finset.measurableSet_biUnion _ fun n hn ↦ Finset.measurableSet_biUnion _ fun k hk ↦
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i hi ↦ meas_erealLLR_filt hp₀ hp₁
      ((Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hi).1)
      ((Finset.mem_Icc.mp hi).2.trans (Finset.mem_Icc.mp hn).2))
private noncomputable def pageSRENN (p₀ p₁ : ObsSpace d → ℝ) : ℕ → TrajSpace d → ℝ≥0∞
  | 0, _ => 0
  | n + 1, ω => (1 + pageSRENN p₀ p₁ n ω) * EReal.exp (erealLLR p₀ p₁ (seqObs d (n + 1) ω))
private lemma exp_pageCusumStat_le_pageSRENN {p₀ p₁ : ObsSpace d → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ω : TrajSpace d) : EReal.exp (pageCusumStat p₀ p₁ n ω) ≤ pageSRENN p₀ p₁ n ω := by
  cases n with | zero => omega | succ m =>
    induction m with
    | zero => rw [pageCusumStat_one]; simp [pageSRENN, erealLLR]
    | succ k ih =>
      rw [pageCusumStat_succ]
      change EReal.exp (max (pageCusumStat p₀ p₁ (k + 1) ω) 0 +
          erealLLR p₀ p₁ (seqObs d (k + 2) ω)) ≤
        (1 + pageSRENN p₀ p₁ (k + 1) ω) * EReal.exp (erealLLR p₀ p₁ (seqObs d (k + 2) ω))
      rw [EReal.exp_add, EReal.exp_monotone.map_max, EReal.exp_zero]
      exact mul_le_mul_of_nonneg_right
        (max_le ((ih (by omega)).trans le_add_self) le_self_add) bot_le
private lemma measurable_pageSRENN {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : Measurable p₁) (n : ℕ) : Measurable[obsFiltration d n] (pageSRENN p₀ p₁ n) := by
  induction n with
  | zero => exact @measurable_const ℝ≥0∞ (TrajSpace d) _ (obsFiltration d 0) 0
  | succ k ih =>
    change Measurable[obsFiltration d (k + 1)] fun ω ↦
      (1 + pageSRENN p₀ p₁ k ω) * EReal.exp (erealLLR p₀ p₁ (seqObs d (k + 1) ω))
    exact ((@measurable_const ℝ≥0∞ (TrajSpace d) _ (obsFiltration d (k + 1)) 1).add
      (ih.mono ((obsFiltration d).mono (Nat.le_succ k)) le_rfl)).mul
      (meas_erealLLR_filt hp₀ hp₁ (by omega) le_rfl).ereal_exp
private lemma setLIntegral_pageSRENN_succ_le {μ : Measure (ObsSpace d)} {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (n : ℕ) {A : Set (TrajSpace d)}
    (hA : MeasurableSet[obsFiltration d n] A) :
    ∫⁻ ω in A, pageSRENN p₀ p₁ (n + 1) ω ∂iidSeqMeasure μ p₀ ≤
      iidSeqMeasure μ p₀ A + ∫⁻ ω in A, pageSRENN p₀ p₁ n ω ∂iidSeqMeasure μ p₀ := by
  let P₀ := iidSeqMeasure μ p₀
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure; let _ := hp₀.isProbabilityMeasure_densityMeasure
  let f : TrajSpace d → ℝ≥0∞ := A.indicator fun ω ↦ 1 + pageSRENN p₀ p₁ n ω
  let g : TrajSpace d → ℝ≥0∞ := fun ω ↦ EReal.exp (erealLLR p₀ p₁ (seqObs d (n + 1) ω))
  have hf_filt : Measurable[obsFiltration d n] f :=
    (measurable_const.add (measurable_pageSRENN hp₀.measurable hp₁.measurable n)).indicator hA
  have hf_meas : Measurable f := hf_filt.mono ((obsFiltration d).le n) le_rfl
  have hg_comap : Measurable[MeasurableSpace.comap (seqShift n) inferInstance] g := by
    change Measurable[MeasurableSpace.comap (seqShift n) inferInstance]
      ((fun u : TrajSpace d ↦ EReal.exp (erealLLR p₀ p₁ (u 0))) ∘ seqShift n)
    exact ((measurable_erealLogRatio.comp ((hp₁.measurable.comp (measurable_pi_apply 0)).prodMk
      (hp₀.measurable.comp (measurable_pi_apply 0)))).ereal_exp).comp
      (comap_measurable (seqShift n))
  have hg_meas : Measurable g := hg_comap.mono (measurable_seqShift n).comap_le le_rfl
  have hind : IndepFun f g P₀ :=
    indep_of_indep_of_le (indep_obsFiltration_seqShift_iidSeqMeasure hp₀ n)
      hf_filt.comap_le hg_comap.comap_le
  have hg_le : ∫⁻ ω, g ω ∂P₀ ≤ 1 := by
    have hm_exp : Measurable (fun x : ObsSpace d ↦ EReal.exp (erealLLR p₀ p₁ x)) :=
      (measurable_erealLogRatio.comp (hp₁.measurable.prodMk hp₀.measurable)).ereal_exp
    have hg_eq : ∫⁻ ω, g ω ∂P₀ = ∫⁻ x, EReal.exp (erealLLR p₀ p₁ x) ∂P₀.map (seqObs d (n + 1)) :=
      (lintegral_map hm_exp (measurable_seqObs d (n + 1))).symm
    rw [hg_eq, map_seqObs_iidSeqMeasure hp₀ (n + 1)]
    have hae : (fun x ↦ EReal.exp (erealLLR p₀ p₁ x)) =ᵐ[densityMeasure μ p₀]
        fun x ↦ ENNReal.ofReal (p₁ x / p₀ x) :=
      (ae_pos_of_isProbDensity hp₀).mono fun x hx ↦ exp_erealLogRatio _ hx
    have hm_div : Measurable (fun x : ObsSpace d ↦ ENNReal.ofReal (p₁ x / p₀ x)) :=
      (hp₁.measurable.div hp₀.measurable).ennreal_ofReal
    rw [lintegral_congr_ae hae, lintegral_densityMeasure hp₀.measurable hm_div]
    calc ∫⁻ x, ENNReal.ofReal (p₀ x) * ENNReal.ofReal (p₁ x / p₀ x) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (p₁ x) ∂μ := lintegral_mono fun x ↦ by
          rcases le_or_gt (p₀ x) 0 with hp | hp
          · simp [ENNReal.ofReal_eq_zero.mpr hp]
          · rw [← ENNReal.ofReal_mul hp.le]; exact (congrArg ENNReal.ofReal
              (mul_div_cancel₀ _ hp.ne')).le
      _ = 1 := by rw [← ofReal_integral_eq_lintegral_ofReal hp₁.integrable
          (Eventually.of_forall hp₁.nonneg), hp₁.integral_eq_one, ENNReal.ofReal_one]
  have hA_full := (obsFiltration d).le n A hA
  have hfg : ∫⁻ ω in A, pageSRENN p₀ p₁ (n + 1) ω ∂P₀ = ∫⁻ ω, (f * g) ω ∂P₀ := by
    rw [← lintegral_indicator hA_full]; refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A <;> simp [f, g, pageSRENN, hω]
  rw [hfg, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf_meas hg_meas hind]
  calc (∫⁻ ω, f ω ∂P₀) * (∫⁻ ω, g ω ∂P₀)
      ≤ (∫⁻ ω, f ω ∂P₀) * 1 := mul_le_mul_of_nonneg_left hg_le zero_le
    _ = P₀ A + ∫⁻ ω in A, pageSRENN p₀ p₁ n ω ∂P₀ := by
        rw [mul_one]; dsimp only [f]; rw [lintegral_indicator hA_full,
          lintegral_add_left measurable_const, setLIntegral_const, one_mul]
/-- Page's CuSum rule with threshold `b = |Real.log α|` belongs to `falseAlarmClass μ p₀ α` for
`0 < α ≤ 1`, without needing `p₁ > 0` on `supp(p₀)` because `erealLogRatio` gives exact
exponentiation `EReal.exp (erealLogRatio (p₁ x) (p₀ x)) = ENNReal.ofReal (p₁ x / p₀ x)`. -/
theorem pageCusumStoppingTime_mem_falseAlarmClass {μ : Measure (ObsSpace d)}
    {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    pageCusumStoppingTime p₀ p₁ |Real.log α| ∈ falseAlarmClass μ p₀ α := by
  let P₀ := iidSeqMeasure μ p₀; let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  let τ := pageCusumStoppingTime p₀ p₁ |Real.log α|
  have hτ_st := isStoppingTime_pageCusumStoppingTime hp₀.measurable hp₁.measurable |Real.log α|
  refine ⟨hτ_st, ?_⟩; rw [falseAlarmRate_le_iff, ← ENNReal.ofReal_inv_of_pos hα0]
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · simp only [inv_one, ENNReal.ofReal_one]
    exact (by simp : (1 : ℝ≥0∞) = ∫⁻ _ : TrajSpace d, 1 ∂P₀).trans_le
      (lintegral_mono fun ω ↦ (by simp : (1 : ℝ≥0∞) = ENat.toENNReal 1).trans_le
        (ENat.toENNReal_mono (by rw [pageCusumStoppingTime_def]; exact le_sInf fun _ ⟨n, hn, h⟩ ↦
          h ▸ WithTop.coe_le_coe.mpr hn.1)))
  · let b := |Real.log α|; have hτ_meas := measurable_of_isStoppingTime hτ_st
    have hPhi (N : ℕ) : ∫⁻ ω, pageSRENN p₀ p₁ (min N ((τ ω).untopD N)) ω ∂P₀ ≤
        ∑ n ∈ Finset.range N, P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
      induction N with | zero => simp [pageSRENN] | succ N ih =>
        let A_N : Set (TrajSpace d) := {ω | ((N + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
        have hA_filt : MeasurableSet[obsFiltration d N] A_N := by
          have heq : A_N = {ω | τ ω ≤ (N : WithTop ℕ)}ᶜ := by
            ext ω; simp only [A_N, mem_compl_iff, mem_ofPred_eq, not_le]
            cases τ ω with | top => simp | coe k =>
              change ((N + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ↔
                (N : WithTop ℕ) < (k : WithTop ℕ)
              rw [Nat.cast_le, Nat.cast_lt]; omega
          rw [heq]; exact (hτ_st N).compl
        have hA_meas := (obsFiltration d).le N _ hA_filt
        have hmin {ω} (hω : ω ∈ A_N) (M : ℕ) (hM : M ≤ N + 1) : min M ((τ ω).untopD M) = M := by
          cases hτw : τ ω with | top => simp [WithTop.untopD] | coe k =>
            have hNk : N + 1 ≤ k := Nat.cast_le.mp (by simpa [A_N, hτw] using hω)
            change min M k = M; omega
        have hA_eq : ∫⁻ ω in A_N, pageSRENN p₀ p₁ (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ =
            ∫⁻ ω in A_N, pageSRENN p₀ p₁ (N + 1) ω ∂P₀ :=
          setLIntegral_congr_fun hA_meas fun ω hω ↦
            congrArg (pageSRENN p₀ p₁ · ω) (hmin hω _ le_rfl)
        have hA_eq' : ∫⁻ ω in A_N, pageSRENN p₀ p₁ N ω ∂P₀ =
            ∫⁻ ω in A_N, pageSRENN p₀ p₁ (min N ((τ ω).untopD N)) ω ∂P₀ :=
          setLIntegral_congr_fun hA_meas fun ω hω ↦
            congrArg (pageSRENN p₀ p₁ · ω) (hmin hω N (Nat.le_succ N)).symm
        have hcompl_eq :
            ∫⁻ ω in A_Nᶜ, pageSRENN p₀ p₁ (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ =
            ∫⁻ ω in A_Nᶜ, pageSRENN p₀ p₁ (min N ((τ ω).untopD N)) ω ∂P₀ :=
          setLIntegral_congr_fun hA_meas.compl fun ω hω ↦ by
            have hlt : τ ω < ((N + 1 : ℕ) : WithTop ℕ) := not_le.mp hω
            obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
            have hkN : k ≤ N := by rw [← hk] at hlt; have := Nat.cast_lt.mp hlt; omega
            rw [← hk]; congr 1; change min (N + 1) k = min N k; omega
        calc ∫⁻ ω, pageSRENN p₀ p₁ (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀
            = ∫⁻ ω in A_N, pageSRENN p₀ p₁ (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ +
              ∫⁻ ω in A_Nᶜ, pageSRENN p₀ p₁ (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ :=
              (lintegral_add_compl _ hA_meas).symm
          _ ≤ (P₀ A_N + ∫⁻ ω in A_N, pageSRENN p₀ p₁ N ω ∂P₀) +
              ∫⁻ ω in A_Nᶜ, pageSRENN p₀ p₁ (min N ((τ ω).untopD N)) ω ∂P₀ := by
              rw [hA_eq, hcompl_eq]; gcongr
              exact setLIntegral_pageSRENN_succ_le hp₀ hp₁ N hA_filt
          _ = P₀ A_N + ∫⁻ ω, pageSRENN p₀ p₁ (min N ((τ ω).untopD N)) ω ∂P₀ := by
              rw [hA_eq', add_assoc, lintegral_add_compl _ hA_meas]
          _ ≤ ∑ n ∈ Finset.range (N + 1), P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
              rw [Finset.sum_range_succ, add_comm]; exact add_le_add_left ih _
    have hN_bound (N : ℕ) :
        ENNReal.ofReal (Real.exp b) * P₀ {ω | τ ω ≤ (N : WithTop ℕ)} ≤
          ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := by
      let B_N := {ω : TrajSpace d | τ ω ≤ (N : WithTop ℕ)}
      have hB_le : ENNReal.ofReal (Real.exp b) * P₀ B_N ≤
          ∫⁻ ω in B_N, pageSRENN p₀ p₁ (min N ((τ ω).untopD N)) ω ∂P₀ := by
        rw [← setLIntegral_const]; refine setLIntegral_mono' ((obsFiltration d).le N _ (hτ_st N))
          fun ω hω ↦ ?_
        have hω' : τ ω ≤ (N : WithTop ℕ) := hω
        cases hτw : τ ω with
        | top => rw [hτw] at hω'; exact absurd hω' (by simp)
        | coe k₀ =>
          have hk₀_le : k₀ ≤ N := Nat.cast_le.mp (hτw ▸ hω')
          have hk₀_le_τ : τ ω ≤ (k₀ : WithTop ℕ) := hτw ▸ le_rfl
          obtain ⟨j, hjk₀, hj1, hj_stat⟩ := by
            simpa [τ, pageCusumStoppingTime_def, sInf_natCast_le_iff] using hk₀_le_τ
          have hτ_le_j : τ ω ≤ (j : WithTop ℕ) := sInf_le ⟨j, ⟨hj1, hj_stat⟩, rfl⟩
          obtain rfl : k₀ = j := le_antisymm (Nat.cast_le.mp (hτw ▸ hτ_le_j)) hjk₀
          change ENNReal.ofReal (Real.exp b) ≤ pageSRENN p₀ p₁ (min N k₀) ω
          rw [min_eq_right hk₀_le, ← EReal.exp_coe b]
          exact (EReal.exp_monotone hj_stat).trans (exp_pageCusumStat_le_pageSRENN hj1 ω)
      calc ENNReal.ofReal (Real.exp b) * P₀ B_N
          ≤ ∫⁻ ω, pageSRENN p₀ p₁ (min N ((τ ω).untopD N)) ω ∂P₀ :=
            hB_le.trans (setLIntegral_le_lintegral _ _)
        _ ≤ ∑' n : ℕ, P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := (hPhi N).trans (sum_le_tsum _)
        _ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := (lintegral_toENNReal_eq_tsum hτ_meas).symm
    have hexp_b : Real.exp b = α⁻¹ := by
      rw [show b = -Real.log α from abs_of_neg (Real.log_neg hα0 hα_lt),
        Real.exp_neg, Real.exp_log hα0]
    rw [← hexp_b]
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
end PageCusum

section LaiBenchmark
/-- Lai's window-limited generalized likelihood ratio CuSum stopping rule `τ̃_GLR(b)`. -/
noncomputable def laiGLRStoppingTime {Θ : Type*} (p₀ : ObsSpace d → ℝ) (p₁ : Θ → ObsSpace d → ℝ)
    (m : ℕ) (b : ℝ) (ω : TrajSpace d) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | ∃ (hn : 1 ≤ n) (hm : 1 ≤ m),
    (b : EReal) ≤ (Finset.Icc (n - m + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
      fun k ↦ ⨆ θ : Θ, ∑ i ∈ Finset.Icc k n,
        erealLogRatio (p₁ θ (seqObs d i ω)) (p₀ (seqObs d i ω))})
theorem laiGLRStoppingTime_def {Θ : Type*} (p₀ : ObsSpace d → ℝ) (p₁ : Θ → ObsSpace d → ℝ)
    (m : ℕ) (b : ℝ) (ω : TrajSpace d) : laiGLRStoppingTime p₀ p₁ m b ω = sInf ((Nat.cast : ℕ →
    WithTop ℕ) '' {n : ℕ | ∃ (hn : 1 ≤ n) (hm : 1 ≤ m), (b : EReal) ≤ (Finset.Icc (n - m + 1)
      n).sup' ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ fun k ↦ ⨆ θ : Θ,
        ∑ i ∈ Finset.Icc k n, erealLogRatio (p₁ θ (seqObs d i ω)) (p₀ (seqObs d i ω))}) := by rfl
/-- Lai's upper log-likelihood ratio concentration condition as `n → ∞`. -/
def SatisfiesLaiUpperLLR (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ) : Prop :=
  let I := (densityKLDiv μ p₁ p₀).toReal; ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ)
    (_ : 1 ≤ ν), (changePointMeasure μ p₀ p₁ ν).real {ω | ∃ t ≤ n, (1 + δ) * (n : ℝ) * I ≤
      ∑ i ∈ Finset.Icc ν (ν + t), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω))}) atTop (𝓝 0)
theorem satisfiesLaiUpperLLR_def (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ) :
    SatisfiesLaiUpperLLR μ p₀ p₁ = (let I := (densityKLDiv μ p₁ p₀).toReal; ∀ δ > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν), (changePointMeasure μ p₀ p₁ ν).real {ω |
        ∃ t ≤ n, (1 + δ) * (n : ℝ) * I ≤ ∑ i ∈ Finset.Icc ν (ν + t),
          Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω))}) atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem satisfiesLaiUpperLLR_iff {μ : Measure (ObsSpace d)}
    {p₀ p₁ : ObsSpace d → ℝ} : SatisfiesLaiUpperLLR μ p₀ p₁ ↔ let I :=
    (densityKLDiv μ p₁ p₀).toReal; ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν),
      (changePointMeasure μ p₀ p₁ ν).real {ω | ∃ t ≤ n, (1 + δ) * (n : ℝ) * I ≤ ∑ i ∈ Finset.Icc
        ν (ν + t), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω))}) atTop (𝓝 0) := by
  rw [satisfiesLaiUpperLLR_def]
/-- Lai's lower log-likelihood ratio concentration condition as `n → ∞`. -/
def SatisfiesLaiLowerLLR (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ) : Prop :=
  let I := (densityKLDiv μ p₁ p₀).toReal; ∀ δ ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ ↦
    ⨆ (ν : ℕ) (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), (changePointMeasure μ p₀ p₁ ν).real {ω |
      ∑ i ∈ Finset.Icc t (t + n), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ) * (n : ℝ) * I}) atTop (𝓝 0)
theorem satisfiesLaiLowerLLR_def (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ) :
    SatisfiesLaiLowerLLR μ p₀ p₁ = (let I := (densityKLDiv μ p₁ p₀).toReal; ∀ δ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), (changePointMeasure μ p₀ p₁
        ν).real {ω | ∑ i ∈ Finset.Icc t (t + n), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω))
          ≤ (1 - δ) * (n : ℝ) * I}) atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem satisfiesLaiLowerLLR_iff {μ : Measure (ObsSpace d)}
    {p₀ p₁ : ObsSpace d → ℝ} : SatisfiesLaiLowerLLR μ p₀ p₁ ↔ let I :=
    (densityKLDiv μ p₁ p₀).toReal; ∀ δ ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν)
      (t : ℕ) (_ : ν ≤ t), (changePointMeasure μ p₀ p₁ ν).real {ω | ∑ i ∈ Finset.Icc t (t + n),
        Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤ (1 - δ) * (n : ℝ) * I}) atTop (𝓝 0) :=
  by rw [satisfiesLaiLowerLLR_def]
private lemma prob_laiLower_le_iSup {μ : Measure (ObsSpace d)} {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (c : ℝ) (n : ℕ) :
    (iidSeqMeasure μ p₁).real {ω | llrSum p₀ p₁ 1 (1 + n) ω ≤ c} ≤ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (t : ℕ)
      (_ : ν ≤ t), (changePointMeasure μ p₀ p₁ ν).real {ω | llrSum p₀ p₁ t (t + n) ω ≤ c} := by
  let f ν t := (changePointMeasure μ p₀ p₁ ν).real {ω | llrSum p₀ p₁ t (t + n) ω ≤ c}
  have hf ν t : f ν t ≤ 1 := by
    let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν; exact probReal_le_one' _
  have hb₁ ν : BddAbove (range fun t ↦ ⨆ (_ : ν ≤ t), f ν t) :=
    ⟨1, forall_mem_range.mpr fun t ↦ Real.iSup_le (fun _ ↦ hf ν t) zero_le_one⟩
  have hb₀ : BddAbove (range fun ν ↦ ⨆ (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), f ν t) :=
    ⟨1, forall_mem_range.mpr fun ν ↦ Real.iSup_le (fun _ ↦ ciSup_le fun t ↦
      Real.iSup_le (fun _ ↦ hf ν t) zero_le_one) zero_le_one⟩
  rw [← changePointMeasure_one μ p₀ p₁]
  exact ((@ciSup_const _ _ _ ⟨le_rfl⟩ _).symm.trans_le (le_ciSup (hb₁ 1) 1)).trans
    ((@ciSup_const _ _ _ ⟨le_rfl⟩ _).symm.trans_le (le_ciSup hb₀ 1))
/-- For i.i.d. observations with finite positive KL divergence `I = D(p₁ ‖ p₀) ∈ (0, ∞)`,
Lai's lower log-likelihood ratio condition `SatisfiesLaiLowerLLR μ p₀ p₁` holds by the strong law
of large numbers. -/
theorem satisfiesLaiLowerLLR_of_kl_pos {μ : Measure (ObsSpace d)}
    {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤) :
    SatisfiesLaiLowerLLR μ p₀ p₁ := by
  rw [satisfiesLaiLowerLLR_iff]; dsimp only; intro δ hδ; rw [mem_Ioo] at hδ
  let I := (densityKLDiv μ p₁ p₀).toReal; let P₁ := iidSeqMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let g := llr p₀ p₁
  let Z k (ω : TrajSpace d) := g (ω k); have hg_m := meas_llr hp₀.measurable hp₁.measurable
  have hZ_m k : Measurable (Z k) := hg_m.comp (measurable_pi_apply k)
  obtain ⟨hZ0_int, hZ0_exp⟩ := llr_seqObs_int_exp hp₀ hp₁ hI_fin 1
  have hinm := tendstoInMeasure_of_tendsto_ae (f := fun n ω ↦ (∑ k ∈ Finset.range (n + 1),
    Z k ω) / ((n + 1 : ℕ) : ℝ)) (fun n ↦ ((Finset.measurable_sum _ fun k _ ↦
      hZ_m k).div_const _).aestronglyMeasurable) ((hZ0_exp ▸ strong_law_ae_real Z hZ0_int
        (fun _ _ hij ↦ ((iIndepFun_iidSeqMeasure hp₁).indepFun hij).comp hg_m hg_m) fun i ↦
          ⟨(hZ_m i).aemeasurable, (hZ_m 0).aemeasurable, by
            change P₁.map (g ∘ fun ω ↦ ω i) = P₁.map (g ∘ fun ω ↦ ω 0)
            rw [← Measure.map_map hg_m (measurable_pi_apply i),
              ← Measure.map_map hg_m (measurable_pi_apply 0), map_eval_iidSeqMeasure hp₁ i,
              map_eval_iidSeqMeasure hp₁ 0]⟩).mono
        fun _ hω ↦ hω.comp (tendsto_add_atTop_nat 1))
  let E₀ n := {ω : TrajSpace d | ∑ k ∈ Finset.range (n + 1), Z k ω ≤ (1 - δ) * (n : ℝ) * I}
  have hterm_eq n ν t (hνt : ν ≤ t) (ht : 1 ≤ t) : (changePointMeasure μ p₀ p₁ ν).real
      {ω | llrSum p₀ p₁ t (t + n) ω ≤ (1 - δ) * (n : ℝ) * I} = P₁.real (E₀ n) := by
    rw [show {ω : TrajSpace d | llrSum p₀ p₁ t (t + n) ω ≤ (1 - δ) * (n : ℝ) * I} =
        seqShift (t - 1) ⁻¹' E₀ n from by
      ext ω; simp only [E₀, mem_preimage, mem_ofPred_eq]; dsimp only [llrSum]
      rw [show t + n = t + (n + 1) - 1 by omega, sum_Icc_seqObs g ht ω],
      Measure.real, Measure.real, ← Measure.map_apply (measurable_seqShift (t - 1))
      (measurableSet_le (Finset.measurable_sum _ fun k _ ↦ hZ_m k) measurable_const),
      map_seqShift_changePointMeasure hp₀ hp₁ hνt]
  have hsup_eq n : (⨆ (ν : ℕ) (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), (changePointMeasure μ p₀ p₁
      ν).real {ω | llrSum p₀ p₁ t (t + n) ω ≤ (1 - δ) * (n : ℝ) * I}) = P₁.real (E₀ n) :=
    le_antisymm (Real.iSup_le (fun _ ↦ Real.iSup_le (fun hν ↦ Real.iSup_le (fun _ ↦ Real.iSup_le
      (fun hνt ↦ (hterm_eq n _ _ hνt (hν.trans hνt)).le) measureReal_nonneg) measureReal_nonneg)
      measureReal_nonneg) measureReal_nonneg) (by rw [← hterm_eq n 1 1 le_rfl le_rfl]; simpa only
        [changePointMeasure_one] using prob_laiLower_le_iSup hp₀ hp₁ _ n)
  change Tendsto (fun n ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), (changePointMeasure μ p₀ p₁
    ν).real {ω | llrSum p₀ p₁ t (t + n) ω ≤ (1 - δ) * (n : ℝ) * I}) atTop (𝓝 0); simp_rw [hsup_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendstoInMeasure_iff_measureReal_dist.mp hinm) (δ * I) (mul_pos hδ.1 hI_pos))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
      measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [E₀, mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast n.le_succ
  have hle_avg : (∑ k ∈ Finset.range (n + 1), Z k ω) / ((n + 1 : ℕ) : ℝ) ≤ (1 - δ) * I :=
    (div_le_iff₀ (Nat.cast_pos.mpr n.succ_pos)).mpr
      (by nlinarith [hω, mul_nonneg (sub_nonneg.mpr hδ.2.le) hI_pos.le])
  exact le_trans (by linarith) (neg_le_abs _)
private lemma laiUpperLLR_prob_tendsto_zero {μ : Measure (ObsSpace d)}
    {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    (hlower : SatisfiesLaiLowerLLR μ p₀ p₁) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (iidSeqMeasure μ p₁).real {ω | (1 + η) * (n : ℝ) *
      (densityKLDiv μ p₁ p₀).toReal ≤ llrSum p₀ p₁ 1 n ω}) atTop (𝓝 0) := by
  let I := (densityKLDiv μ p₁ p₀).toReal; let P₁ := iidSeqMeasure μ p₁
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let _ := hp₁.isProbabilityMeasure_densityMeasure
  let g := llr p₀ p₁; let S := llrSum p₀ p₁ 1; have hg_m := meas_llr hp₀.measurable hp₁.measurable
  have hterm i := llr_seqObs_int_exp hp₀ hp₁ hI_fin i
  have hS_int n : Integrable (S n) P₁ := integrable_finsetSum _ fun i _ ↦ (hterm i).1
  have hS_exp n : ∫ ω, S n ω ∂P₁ = (n : ℝ) * I := by
    rw [integral_finsetSum _ fun i _ ↦ (hterm i).1]; simp [(hterm _).2, Nat.card_Icc, I]
  have hneg_bd n : ∫ ω, max (-S n ω) 0 ∂P₁ ≤ 1 := by
    let u x := ENNReal.ofReal (p₀ x / p₁ x)
    have hu_m : Measurable u := (hp₀.measurable.div hp₁.measurable).ennreal_ofReal
    have hu_le : ∫⁻ x, u x ∂densityMeasure μ p₁ ≤ 1 := by
      rw [lintegral_densityMeasure hp₁.measurable hu_m]; refine (lintegral_mono fun x ↦ ?_).trans_eq
        (by rw [← ofReal_integral_eq_lintegral_ofReal hp₀.integrable (ae_of_all _ hp₀.nonneg),
          hp₀.integral_eq_one, ENNReal.ofReal_one])
      rcases eq_or_lt_of_le (hp₁.nonneg x) with h0 | hx <;>
        [simp [← h0]; rw [← ENNReal.ofReal_mul hx.le, mul_div_cancel₀ _ hx.ne']]
    have hind : iIndepFun (fun j ω ↦ u (ω j)) P₁ :=
      (iIndepFun_iidSeqMeasure hp₁).comp (fun _ ↦ u) (fun _ ↦ hu_m)
    have hprod_le : ∫⁻ ω, ∏ j ∈ Finset.range n, u (ω j) ∂P₁ ≤ 1 := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hind
        fun j ↦ hu_m.comp (measurable_pi_apply j)]
      exact Finset.prod_le_one fun j _ ↦ by
        rwa [← lintegral_map hu_m (measurable_pi_apply j), map_eval_iidSeqMeasure hp₁ j]
    have hae_le : (fun ω ↦ ENNReal.ofReal (max (-S n ω) 0)) ≤ᵐ[P₁]
        fun ω ↦ ∏ j ∈ Finset.range n, u (ω j) := by
      have hall : ∀ᵐ ω ∂P₁, ∀ j : ℕ, 0 < p₀ (ω j) ∧ 0 < p₁ (ω j) := ae_all_iff.mpr fun j ↦
        (ae_pos_seqObs_iid hp₁ hp₀.measurable (ae_pos_right_of_densityKLDiv_ne_top hp₀ hI_fin)
          (j + 1)).and (ae_pos_seqObs_iid hp₁ hp₁.measurable (ae_pos_of_isProbDensity hp₁) (j + 1))
      filter_upwards [hall] with ω hω
      refine (ENNReal.ofReal_le_ofReal (max_le (by linarith [Real.add_one_le_exp (-S n ω)])
        (Real.exp_pos _).le)).trans_eq ?_
      rw [show S n ω = ∑ j ∈ Finset.range n, g (ω j) from sum_Icc_one_seqObs g n ω,
        ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_congr rfl fun j _ ↦ by
          rw [← Real.log_inv, inv_div, Real.exp_log (div_pos (hω j).1 (hω j).2)],
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (div_pos (hω j).1 (hω j).2).le]
    have hneg_int : Integrable (fun ω ↦ max (-S n ω) 0) P₁ :=
      (hS_int n).neg.sup (integrable_zero _ _ _)
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top ((lintegral_mono_ae hae_le).trans hprod_le)
    rwa [← ofReal_integral_eq_lintegral_ofReal hneg_int (Eventually.of_forall fun _ ↦
      le_max_right _ _), ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ (0 : ℝ)),
      ENNReal.toReal_one] at htr
  rw [Metric.tendsto_nhds]; intro ε hε; let δ' := min (ε * η / 4) (1 / 2); let δ'' := δ' / 3
  have hδ' : δ' ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδ'' : δ'' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hδ'.1 (by norm_num),
    (div_lt_self hδ'.1 (by norm_num)).trans hδ'.2⟩
  have hq : 0 < (ε * η) / 4 := by positivity
  filter_upwards [eventually_ge_atTop (Nat.ceil (6 / δ') + 2), ((satisfiesLaiLowerLLR_iff.mp hlower
    δ'' hδ'').comp (tendsto_sub_atTop_nat 1)).eventually (Iio_mem_nhds hq),
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
      hI_pos)).eventually (Iio_mem_nhds hq)] with n hn hlow_lt hrem_lt
  have hn1 : 1 ≤ n := by omega
  let m := n - 1; let nI := (n : ℝ) * I; have hnI_pos := mul_pos (Nat.cast_pos.mpr hn1) hI_pos
  have hcoef : (1 - δ') * (n : ℝ) ≤ (1 - δ'') * (m : ℝ) := by
    have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by dsimp [m]; rw [Nat.cast_sub hn1, Nat.cast_one]
    have hmul : 6 ≤ (n : ℝ) * δ' := (div_le_iff₀ hδ'.1).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (6 / δ') ≤ n)))
    have : (1 - δ'') * (m : ℝ) - (1 - δ') * (n : ℝ) =
        ((n : ℝ) * δ' - 6) * (2 / 3) + 3 + δ' / 3 := by rw [hm_cast]; dsimp [δ'']; ring
    nlinarith [hδ'.1]
  let U := {ω | (1 + η) * nI ≤ S n ω}; let L := {ω | S n ω ≤ (1 - δ') * nI}
  have hS_m : Measurable (S n) :=
    Finset.measurable_sum _ fun i _ ↦ hg_m.comp (measurable_seqObs d i)
  have hU_m := measurableSet_le (measurable_const (a := (1 + η) * nI)) hS_m
  have hL_m := measurableSet_le hS_m (measurable_const (a := (1 - δ') * nI))
  have hPL_le : P₁.real L ≤ (ε * η) / 4 := (measureReal_mono (fun ω hω ↦ by
    simp only [L, nI, I, S, mem_ofPred_eq] at hω ⊢; rw [show 1 + m = n by omega, ← mul_assoc] at *
    exact hω.trans (mul_le_mul_of_nonneg_right hcoef hI_pos.le)) (measure_ne_top _ _)).trans
    ((prob_laiLower_le_iSup hp₀ hp₁ _ m).trans hlow_lt.le)
  let negS ω := max (-S n ω) 0; let fU := U.indicator fun _ ↦ (η + δ') * nI
  let fM := Lᶜ.indicator fun _ ↦ (1 - δ') * nI
  have hneg_int : Integrable negS P₁ := (hS_int n).neg.sup (integrable_zero _ _ _)
  have hUM_int : Integrable (fun ω ↦ fU ω + fM ω) P₁ :=
    ((integrable_const _).indicator hU_m).add ((integrable_const _).indicator hL_m.compl)
  have hlo_int : Integrable (fun ω ↦ fU ω + fM ω - negS ω) P₁ := hUM_int.sub hneg_int
  have hlo_le ω : fU ω + fM ω - negS ω ≤ S n ω := by
    dsimp [fU, fM, negS, U, L]; simp only [indicator_apply, mem_ofPred_eq, mem_compl_iff]
    split_ifs <;> nlinarith [hδ'.1, hnI_pos, le_max_left (-S n ω) 0, le_max_right (-S n ω) 0]
  have hint_le : (η + δ') * nI * P₁.real U + (1 - δ') * nI * (1 - P₁.real L) -
      ∫ ω, negS ω ∂P₁ ≤ nI := by
    have hi := (integral_mono hlo_int (hS_int n) hlo_le).trans_eq (hS_exp n)
    rw [integral_sub hUM_int hneg_int, integral_add ((integrable_const _).indicator hU_m)
      ((integrable_const _).indicator hL_m.compl)] at hi
    simp only [integral_indicator_const _ hU_m, integral_indicator_const _ hL_m.compl, smul_eq_mul,
      measureReal_compl hL_m, probReal_univ] at hi; linarith
  have hneg_le := hneg_bd n; have hδ'_le : δ' ≤ ε * η / 4 := min_le_left _ _
  have hPL_mul : (1 - δ') * P₁.real L ≤ 1 * (ε * η / 4) :=
    mul_le_mul (sub_le_self 1 hδ'.1.le) hPL_le measureReal_nonneg zero_le_one
  have h1_lt : 1 < (ε * η / 4) * nI := (div_lt_iff₀ hnI_pos).mp hrem_lt
  have hdiv_lt : (η + δ') * P₁.real U < 3 * (ε * η / 4) := lt_of_mul_lt_mul_right
    (by nlinarith [hδ'.1, hnI_pos] : _ < 3 * (ε * η / 4) * nI) hnI_pos.le
  have hη_le : 3 * (ε * η / 4) ≤ 3 / 4 * ε * (η + δ') := by nlinarith [hδ'.1, hε]
  have hPU : P₁.real U < ε := by nlinarith [hδ'.1, hε]
  simpa only [U, nI, S, I, mul_assoc, Real.dist_eq, sub_zero,
    abs_of_nonneg measureReal_nonneg] using hPU

/-- Lai (1998) Theorem 1 asymptotic minimax lower bound: under `SatisfiesLaiLowerLLR`, for every
`δ ∈ (0, 1)`, eventually as `α → 0⁺`, `(1 - δ) * |log α| / I ≤ (minimaxWADD μ p₀ p₁ α).toReal`. -/
theorem liminf_minimaxWADD_div_ge {μ : Measure (ObsSpace d)} {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    (hlower : SatisfiesLaiLowerLLR μ p₀ p₁) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), (1 - δ) * |Real.log α| / (densityKLDiv μ p₁ p₀).toReal ≤
      (minimaxWADD μ p₀ p₁ α).toReal := by
  let P₀ := iidSeqMeasure μ p₀; let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  let I := (densityKLDiv μ p₁ p₀).toReal; have hI : 0 < I := hI_pos; let g := llr p₀ p₁
  have hg_m := meas_llr hp₀.measurable hp₁.measurable
  have hminimax_ne_top : ∀ᶠ α in 𝓝[>] (0 : ℝ), minimaxWADD μ p₀ p₁ α ≠ ⊤ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    let N := Nat.ceil α⁻¹; let τ_det : TrajSpace d → WithTop ℕ := fun _ ↦ (N : WithTop ℕ)
    have hτ_st : IsStoppingTime (obsFiltration d) τ_det := fun m ↦ by
      change MeasurableSet[obsFiltration d m] {ω | (N : WithTop ℕ) ≤ _}
      by_cases h : N ≤ m <;> simp [h]
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (N + 1)) ((minimaxWADD_le_of_mem ⟨hτ_st, by
      rw [falseAlarmRate_le_iff, ← ENNReal.ofReal_inv_of_pos hα.1]; simpa only [τ_det,
        toENNReal_natCast, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal (Nat.le_ceil α⁻¹)⟩).trans <| wadd_le_iff.mpr fun ν _ ↦ ?_)
    let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
    rw [essSup_condExpENNReal_eq_sSup ((obsFiltration d).le (ν - 1))
      (measurable_postChangeDelay (measurable_of_isStoppingTime hτ_st) ν)]
    refine sSup_le ?_; rintro _ ⟨A, hA_m, hPA_ne0, rfl⟩
    rw [ENNReal.div_le_iff_le_mul (.inl hPA_ne0) (.inl (measure_ne_top _ _)), ← setLIntegral_const]
    exact setLIntegral_mono' ((obsFiltration d).le (ν - 1) A hA_m) fun _ _ ↦ (ENat.toENNReal_mono
      (tsub_le_self : ((N : ENat) + 1) - (ν : ENat) ≤ _)).trans_eq (by push_cast; rfl)
  let δ₁ := δ / 2; let η := δ₁ / 4; let δ' := δ₁ / 3
  have hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, (half_lt_self hδ.1).trans hδ.2⟩
  have hη : 0 < η := div_pos hδ₁.1 (by norm_num)
  have hδ' : δ' ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ₁.1 (by norm_num), (div_lt_self hδ₁.1 (by norm_num)).trans hδ₁.2⟩
  let n α := Nat.floor ((1 - δ₁) * |Real.log α| / I)
  have ht_log := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ht_n := tendsto_nat_floor_atTop.comp
    ((ht_log.const_mul_atTop (sub_pos.mpr hδ₁.2)).atTop_div_const hI)
  have ht_exp : Tendsto (fun α : ℝ ↦ (n α : ℝ) * α * Real.exp ((1 + η) * (n α : ℝ) * I))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_floor_log_mul_exp hI hδ') (Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
        fun α hα ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hα.1.le) (Real.exp_nonneg _)) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), ht_log.eventually_ge_atTop (4 * I / δ₁)]
      with α hα hlog_ge
    let n' := Nat.floor ((1 - δ') * |Real.log α| / I)
    have hn_le : (n α : ℝ) ≤ n' := Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [δ']; linarith [hδ₁.1]) (abs_nonneg _)) hI.le))
    have h1 : (n α : ℝ) * I ≤ (1 - δ₁) * |Real.log α| := (le_div_iff₀ hI).mp (Nat.floor_le
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁.2.le) (abs_nonneg _)) hI.le))
    have h2 : (1 - δ') * |Real.log α| - I ≤ (n' : ℝ) * I := by
      have h := mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor ((1 - δ') * |Real.log α| / I)).le
        hI.le; rwa [sub_mul, div_mul_cancel₀ _ hI.ne', one_mul] at h
    have hmul_log : 4 * I ≤ δ₁ * |Real.log α| := (div_le_iff₀' hδ₁.1).mp hlog_ge
    have hexp : (1 + η) * (n α : ℝ) * I ≤ (1 - δ' / 2) * (n' : ℝ) * I := by
      have hsq : 0 ≤ (11 / 36 : ℝ) * δ₁ ^ 2 * |Real.log α| := by positivity
      have : (1 - δ' / 2) * ((1 - δ') * |Real.log α| - I) - (1 + η) * (1 - δ₁) * |Real.log α| =
          (δ₁ * |Real.log α| / 4 - (1 - δ₁ / 6) * I) + (11 / 36 : ℝ) * δ₁ ^ 2 * |Real.log α| :=
        by dsimp [δ', η]; ring
      nlinarith [hδ₁.1, hδ'.2, hI_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hn_le hα.1.le) (Real.exp_le_exp.mpr hexp)
      (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hα.1.le)
  have ht_nα : Tendsto (fun α : ℝ ↦ (n α : ℝ) * α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_exp
      (Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) fun α hα ↦ mul_nonneg
        (Nat.cast_nonneg _) hα.1.le) (Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
          fun α hα ↦ le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hα.1.le)
            (Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith [hη]) (Nat.cast_nonneg _))
              hI.le)))
  have hδ6 : 0 < δ / 6 := by linarith [hδ.1]
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), hminimax_ne_top, ht_n.eventually_ge_atTop 1,
    ht_nα.eventually_lt_const hδ6, ht_exp.eventually_lt_const hδ6, ((laiUpperLLR_prob_tendsto_zero
      hp₀ hp₁ hI_pos hI_fin hlower hη).comp ht_n).eventually_lt_const hδ6] with
    α hα hmin_fin hn1 hnα h_exp h_bad
  have hwadd_all : ∀ τ ∈ falseAlarmClass μ p₀ α,
      ENNReal.ofReal ((1 - δ) * |Real.log α| / I) ≤ wadd μ p₀ p₁ τ := by
    intro τ ⟨hτ_st, hτ_far⟩; rw [falseAlarmRate_le_iff] at hτ_far
    obtain ⟨ν, hν1, hA_pos, hA_small⟩ := exists_shift_block_prob_le (measurable_of_isStoppingTime
      hτ_st) hn1 hα.1 (hnα.trans (by linarith [hδ.2])) hτ_far
    let Pν := changePointMeasure μ p₀ p₁ ν
    let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
    let A := {ω : TrajSpace d | (ν : WithTop ℕ) ≤ τ ω}
    have hA_meas := measSet_ge_of_isStoppingTime hτ_st hν1
    have hPA_eq : Pν.real A = P₀.real A := by
      rw [Measure.real, Measure.real,
        changePointMeasure_eq_iidSeqMeasure_of_measurableSet hp₀ hp₁ ν hA_meas]
    let B := {ω : TrajSpace d | (1 + η) * (n α : ℝ) * I ≤ llrSum p₀ p₁ ν (ν + n α - 1) ω}
    let B₀ := {ω : TrajSpace d | (1 + η) * (n α : ℝ) * I ≤ llrSum p₀ p₁ 1 (n α) ω}
    have hB_shift : B = seqShift (ν - 1) ⁻¹' B₀ := by
      ext ω; simp only [B, B₀, mem_preimage, mem_ofPred_eq]; dsimp only [llrSum]
      rw [sum_Icc_seqObs g hν1 ω, sum_Icc_one_seqObs g (n α) (seqShift (ν - 1) ω)]
    have hB₀_m : MeasurableSet B₀ := measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ hg_m.comp (measurable_seqObs d i))
    have hPAB : Pν.real (A ∩ B) ≤ (δ / 6) * Pν.real A := by
      rw [Measure.real, show Pν (A ∩ B) = Pν A * Pν B from hB_shift ▸
        indep_shift_inter_cp hp₀ hp₁ ν ν hA_meas hB₀_m, ENNReal.toReal_mul, ← Measure.real,
        ← Measure.real, show Pν.real B = (iidSeqMeasure μ p₁).real B₀ from by rw [hB_shift,
          Measure.real, Measure.real, ← Measure.map_apply (measurable_seqShift (ν - 1)) hB₀_m,
          map_seqShift_changePointMeasure hp₀ hp₁ le_rfl], mul_comm]
      exact mul_le_mul_of_nonneg_right h_bad.le measureReal_nonneg
    let W := {ω : TrajSpace d | τ ω < ((ν + n α : ℕ) : WithTop ℕ)}; let E := (A ∩ W) \ B
    have hW_meas := measSet_lt_of_isStoppingTime hτ_st (m := ν + n α) (Nat.le_add_right_of_le hν1)
    have hE_meas : MeasurableSet[obsFiltration d (ν + n α - 1)] E :=
      (((obsFiltration d).mono (Nat.sub_le_sub_right (Nat.le_add_right ν (n α)) 1) A hA_meas).inter
        hW_meas).diff (measurableSet_le measurable_const (Finset.measurable_sum _ fun i hi ↦
          meas_llr_filt hp₀.measurable hp₁.measurable (hν1.trans (Finset.mem_Icc.mp hi).1)
            (Finset.mem_Icc.mp hi).2))
    have hPE_le : Pν.real E ≤ (δ / 6) * Pν.real A := by
      have hrn := measure_le_mul_of_prefix_rnDeriv hp₀ hp₁ hI_fin hν1 (M := ν + n α - 1)
        (Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right hn1)) hE_meas
        (C := Real.exp ((1 + η) * (n α : ℝ) * I)) fun ω hω hpos ↦ by
          rw [show ∏ i ∈ Finset.Icc ν (ν + n α - 1), p₁ (seqObs d i ω) / p₀ (seqObs d i ω) =
              Real.exp (llrSum p₀ p₁ ν (ν + n α - 1) ω) from by
            rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i hi ↦
              (Real.exp_log (div_pos (hpos i hi).2 (hpos i hi).1)).symm]
          exact Real.exp_le_exp.mpr (not_le.mp hω.2).le
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        hrn).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Measure.real]
      refine (mul_le_mul_of_nonneg_left ((measureReal_mono sdiff_subset (measure_ne_top _ _)).trans
        (hPA_eq ▸ hA_small)) (Real.exp_nonneg _)).trans ?_
      rw [← mul_assoc, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right h_exp.le measureReal_nonneg
    have hPAW : Pν.real (A ∩ W) ≤ (δ / 2) * Pν.real A := by
      have hu := (measureReal_mono (μ := Pν) (fun ω ⟨hA, hW⟩ ↦ if hB : ω ∈ B then Or.inr ⟨hA, hB⟩
        else Or.inl ⟨⟨hA, hW⟩, hB⟩ : A ∩ W ⊆ E ∪ (A ∩ B)) (measure_ne_top _ _)).trans
        (measureReal_union_le E (A ∩ B))
      nlinarith [hδ.1, measureReal_nonneg (μ := Pν) (s := A)]
    have hPA_ne0 : Pν A ≠ 0 := fun h0 ↦ by
      have : 0 < Pν.real A := hPA_eq.symm ▸ hA_pos; simp [Measure.real, h0] at this
    have hAW_m : MeasurableSet (A \ W) := ((obsFiltration d).le (ν - 1) A hA_meas).diff
      ((obsFiltration d).le (ν + n α - 1) W hW_meas)
    have hmeas_ge : (1 - δ / 2) * Pν.real A ≤ Pν.real (A \ W) := by
      have hsum := measureReal_union (disjoint_inf_sdiff (x := A) (y := W)) hAW_m
        (measure_ne_top Pν _) (measure_ne_top Pν _)
      rw [Set.inter_union_sdiff A W] at hsum; linarith
    have hmarkov : ENNReal.ofReal (((n α : ℝ) + 1) * (1 - δ / 2)) * Pν A ≤
        ∫⁻ ω in A, postChangeDelay τ ν ω ∂Pν := by
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc, ← ofReal_measureReal (μ := Pν) (s := A),
        ← ENNReal.ofReal_mul (by linarith [hδ.2])]
      refine (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal hmeas_ge).trans_eq
        ofReal_measureReal) bot_le).trans ?_; rw [← setLIntegral_const]
      refine (setLIntegral_mono' hAW_m fun ω ⟨_, hnW⟩ ↦ ?_).trans (lintegral_mono_set sdiff_subset)
      simp only [W, mem_ofPred_eq, not_lt] at hnW
      refine le_trans ?_ (postChangeDelay_mono (τ₁ := fun _ ↦ ((ν + n α : ℕ) : WithTop ℕ)) hnW ν)
      rw [postChangeDelay_def, ← Nat.cast_add_one, ENNReal.ofReal_natCast,
        ← ENat.toENNReal_coe (n α + 1)]
      exact ENat.toENNReal_mono (by change ((n α + 1 : ℕ) : ENat) ≤
        (((ν + n α : ℕ) : ENat) + 1 - (ν : ENat) : ENat); norm_cast; omega)
    have hnum_le : (1 - δ) * |Real.log α| / I ≤ ((n α : ℝ) + 1) * (1 - δ / 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [δ₁]; nlinarith [hδ.1]
        : 1 - δ ≤ (1 - δ₁) * (1 - δ / 2)) (abs_nonneg _)) hI.le).trans (by
          rw [show (1 - δ₁) * (1 - δ / 2) * |Real.log α| / I = ((1 - δ₁) * |Real.log α| / I) *
            (1 - δ / 2) by ring]
          exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by linarith [hδ.2]))
    refine (ENNReal.ofReal_le_ofReal hnum_le).trans (((ENNReal.le_div_iff_mul_le (.inl hPA_ne0)
      (.inl (measure_ne_top _ A))).mpr hmarkov).trans (le_trans ?_
        (essSup_condExpENNReal_le_wadd τ hν1)))
    rw [essSup_condExpENNReal_eq_sSup ((obsFiltration d).le (ν - 1))
      (measurable_postChangeDelay (measurable_of_isStoppingTime hτ_st) ν)]
    exact le_sSup (mem_ofPred_eq.mpr ⟨A, hA_meas, hPA_ne0, rfl⟩)
  have htoReal := ENNReal.toReal_mono hmin_fin (le_minimaxWADD_iff.mpr hwadd_all)
  rwa [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (sub_nonneg.mpr hδ.2.le) (abs_nonneg _))
    hI.le)] at htoReal

/-- Corollary of `liminf_minimaxWADD_div_ge` under i.i.d. observations with finite positive KL
divergence, deducing `SatisfiesLaiLowerLLR` automatically. -/
theorem liminf_minimaxWADD_div_ge_of_kl_pos {μ : Measure (ObsSpace d)}
    {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), (1 - δ) * |Real.log α| / (densityKLDiv μ p₁ p₀).toReal ≤
      (minimaxWADD μ p₀ p₁ α).toReal :=
  liminf_minimaxWADD_div_ge hp₀ hp₁ hI_pos hI_fin
    (satisfiesLaiLowerLLR_of_kl_pos hp₀ hp₁ hI_pos hI_fin) hδ
end LaiBenchmark

section Optimality
private lemma pageCusumStat_shift_le (p₀ p₁ : ObsSpace d → ℝ) (s : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ω : TrajSpace d) : pageCusumStat p₀ p₁ k (seqShift s ω) ≤ pageCusumStat p₀ p₁ (s + k) ω := by
  rw [pageCusumStat_def, pageCusumStat_def]; split_ifs <;> try omega
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
  have heq : ∑ i ∈ Finset.Icc j k, erealLogRatio (p₁ (seqObs d i (seqShift s ω)))
        (p₀ (seqObs d i (seqShift s ω))) =
      ∑ i ∈ Finset.Icc (s + j) (s + k),
        erealLogRatio (p₁ (seqObs d i ω)) (p₀ (seqObs d i ω)) :=
    Finset.sum_bij (fun i _ ↦ s + i)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
        by have := (Finset.mem_Icc.mp hi).2; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i' hi' ↦ ⟨i' - s, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi').1; omega,
        by have := (Finset.mem_Icc.mp hi').2; omega⟩,
        by have := (Finset.mem_Icc.mp hi').1; omega⟩)
      fun i hi ↦ by
        have hi1 : 1 ≤ i := hj1.trans (Finset.mem_Icc.mp hi).1
        rw [show seqObs d i (seqShift s ω) = seqObs d (s + i) ω from by
          change (seqShift s ω) (i - 1) = ω (s + i - 1); rw [seqShift_apply]; congr 1; omega]
  rw [heq]
  exact Finset.le_sup'
    (fun m ↦ ∑ i ∈ Finset.Icc m (s + k), erealLogRatio (p₁ (seqObs d i ω)) (p₀ (seqObs d i ω)))
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
private lemma cusumStoppingTime_mono_incr {Z₁ Z₂ : ℕ → TrajSpace d → ℝ}
    (hle : ∀ j ω, Z₁ j ω ≤ Z₂ j ω) (b : ℝ) (ω : TrajSpace d) :
    cusumStoppingTime Z₂ b ω ≤ cusumStoppingTime Z₁ b ω := by
  have hproc n : cusumProcess Z₁ n ω ≤ cusumProcess Z₂ n ω := by
    induction n with | zero => simp | succ n ih => exact max_le_max (add_le_add ih (hle n ω)) le_rfl
  cases h : cusumStoppingTime Z₁ b ω with | top => exact le_top | coe k =>
    obtain ⟨j, _, hb⟩ := cusumStoppingTime_le_iff.mp h.le
    exact cusumStoppingTime_le_iff.mpr ⟨j, ‹_›, hb.trans (hproc j)⟩
/-- Lorden (1971) / Page (1954) first-order asymptotic optimality of Page's CuSum rule: for i.i.d.
observations with finite positive KL divergence `I = D(p₁ ‖ p₀) ∈ (0, ∞)`, both
`minimaxWADD μ p₀ p₁ α` and `wadd μ p₀ p₁ (pageCusumStoppingTime p₀ p₁ |Real.log α|)` are
asymptotically equivalent (`Asymptotics.IsEquivalent`) to `|Real.log α| / I` as `α → 0⁺`. -/
theorem pageCusum_asymptotic_optimality {μ : Measure (ObsSpace d)} [SigmaFinite μ]
    {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤) :
    let I := (densityKLDiv μ p₁ p₀).toReal
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun α ↦ (minimaxWADD μ p₀ p₁ α).toReal) (fun α ↦ |Real.log α| / I) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun α ↦ (wadd μ p₀ p₁ (pageCusumStoppingTime p₀ p₁ |Real.log α|)).toReal)
      (fun α ↦ |Real.log α| / I) := by
  let I := (densityKLDiv μ p₁ p₀).toReal; let Q₁ := densityMeasure μ p₁
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_densityMeasure
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let z := llr p₀ p₁
  let zM (M : ℕ) x := min (z x) (M : ℝ); let μM (M : ℕ) := ∫ x, zM M x ∂Q₁
  have hz_m := meas_llr hp₀.measurable hp₁.measurable
  have hzM_m M : Measurable (zM M) := hz_m.min measurable_const
  obtain ⟨hz_int, hI_eq⟩ := toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin
  have hzM_bd M x : ‖zM M x‖ ≤ ‖z x‖ := by
    rcases le_or_gt (z x) M with h | h <;> [simp [zM, min_eq_left h];
      simpa [zM, min_eq_right h.le, Real.norm_of_nonneg (Nat.cast_nonneg M),
        Real.norm_of_nonneg ((Nat.cast_nonneg M).trans h.le)] using h.le]
  have hμM_lim : Tendsto μM atTop (𝓝 I) := by
    dsimp only [I]; rw [hI_eq]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖z x‖) (fun M ↦
      (hzM_m M).aestronglyMeasurable) hz_int.norm (fun M ↦ Eventually.of_forall (hzM_bd M))
      (Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (z x))
        fun M hM ↦ min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hM)))
  have hwadd_ub b (hb : 0 < b) {M : ℕ} (hμM : 0 < μM M) :
      wadd μ p₀ p₁ (pageCusumStoppingTime p₀ p₁ b) ≤ ENNReal.ofReal ((b + (M : ℝ)) / μM M) := by
    let τ := pageCusumStoppingTime p₀ p₁ b; let fτ ω := ENat.toENNReal (τ ω)
    have hτ_m := measurable_of_isStoppingTime (isStoppingTime_pageCusumStoppingTime hp₀.measurable
      hp₁.measurable b)
    have hwadd_le_lint : wadd μ p₀ p₁ τ ≤ ∫⁻ ω, fτ ω ∂P₁ := by
      rw [wadd_le_iff]; intro ν _; let Pν := changePointMeasure μ p₀ p₁ ν
      let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
      have hshift_pt ω : postChangeDelay τ ν ω ≤ fτ (seqShift (ν - 1) ω) := by
        dsimp only [fτ]; cases h : τ (seqShift (ν - 1) ω) with | top => exact le_top | coe k =>
          obtain ⟨j, hjk, hj1, hbj⟩ := by
            simpa [τ, pageCusumStoppingTime_def, sInf_natCast_le_iff] using
              (h ▸ le_rfl : τ (seqShift (ν - 1) ω) ≤ (k : WithTop ℕ))
          refine (postChangeDelay_mono (τ₂ := fun _ ↦ ((ν - 1 + k : ℕ) : WithTop ℕ)) (by
            dsimp only [τ]; rw [pageCusumStoppingTime_def, sInf_natCast_le_iff]
            exact ⟨ν - 1 + j, by omega, by omega, hbj.trans (pageCusumStat_shift_le p₀ p₁
              (ν - 1) hj1 ω)⟩) ν).trans_eq ?_
          rw [postChangeDelay_def]; congr 1
          change (((ν - 1 + k : ℕ) : ENat) + 1 - (ν : ENat) : ENat) = (k : ENat)
          norm_cast; omega
      have hfτ_m : Measurable fτ := (measurable_of_countable _).comp hτ_m
      refine (essSup_condExpENNReal_mono_ae (P := Pν) (m := obsFiltration d (ν - 1))
        (measurable_postChangeDelay hτ_m ν) (hfτ_m.comp (measurable_seqShift (ν - 1)))
        (Eventually.of_forall hshift_pt)).trans ?_
      rw [essSup_condExpENNReal_of_indep ((obsFiltration d).le (ν - 1)) (hfτ_m.comp
        (measurable_seqShift (ν - 1))) (indep_of_indep_of_le
          (indep_obsFiltration_seqShift_changePointMeasure hp₀ hp₁ ν ν) le_rfl (by
            rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hfτ_m.comap_le))]
      dsimp only [comp_apply]; rw [← lintegral_map hfτ_m (measurable_seqShift (ν - 1)),
        map_seqShift_changePointMeasure hp₀ hp₁ le_rfl]
    have hae_pos : ∀ᵐ ω ∂P₁, ∀ i : ℕ, 0 < p₀ (seqObs d i ω) ∧ 0 < p₁ (seqObs d i ω) :=
      ae_all_iff.mpr fun i ↦
        (ae_pos_seqObs_iid hp₁ hp₀.measurable
          (ae_pos_right_of_densityKLDiv_ne_top hp₀ hI_fin) i).and
          (ae_pos_seqObs_iid hp₁ hp₁.measurable (ae_pos_of_isProbDensity hp₁) i)
    have hae_eq : fτ =ᵐ[P₁] fun ω ↦ ENat.toENNReal (cusumStoppingTime (logRatioIncr p₀ p₁) b ω) :=
      hae_pos.mono fun ω hω ↦ congrArg ENat.toENNReal
        (pageCusumStoppingTime_eq_cusumStoppingTime_of_pos hb hω)
    have hce := condExp_seqObs_succ_iid hp₁ (hzM_m M)
      (hz_int.mono (hzM_m M).aestronglyMeasurable (Eventually.of_forall (hzM_bd M)))
    exact hwadd_le_lint.trans ((lintegral_congr_ae hae_eq).le.trans
      ((lintegral_mono fun ω ↦ ENat.toENNReal_mono
        (cusumStoppingTime_mono_incr (fun _ _ ↦ min_le_left _ _) b ω)).trans
      (lintegral_cusumStoppingTime_le_ofReal_div hb hμM (Nat.cast_nonneg M) (fun _ ↦
        ((hzM_m M).comp (measurable_seqObs_obsFiltration (by omega) le_rfl)).stronglyMeasurable)
        (fun n ↦ (hce n).1) (fun n ↦ (hce n).2.symm.le)
        (fun _ ↦ Eventually.of_forall fun _ ↦ min_le_right _ _))))
  let τ α := pageCusumStoppingTime p₀ p₁ |Real.log α|; let den α := |Real.log α| / I
  have hB_ne : ∀ᶠ α : ℝ in 𝓝[>] 0, den α ≠ 0 := Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
    fun α hα ↦ div_ne_zero (abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne) hI_pos.ne'
  have hboth_eps : ∀ ε > (0 : ℝ), ∀ᶠ α : ℝ in 𝓝[>] 0, |(minimaxWADD μ p₀ p₁ α).toReal / den α -
      1| < ε ∧ |(wadd μ p₀ p₁ (τ α)).toReal / den α - 1| < ε := by
    intro ε hε; let δ := min (ε / 2) (1 / 2)
    have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    have h_ratio : Tendsto (fun M : ℕ ↦ I / μM M) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := I)).div hμM_lim hI_pos.ne'
      rwa [div_self hI_pos.ne'] at h
    obtain ⟨M, hμM_pos, hIM_lt⟩ := ((hμM_lim.eventually (Ioi_mem_nhds (half_lt_self hI_pos))).and
      (h_ratio.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 2)))).exists
    have hμM := (half_pos hI_pos).trans hμM_pos
    have ht_ub : Tendsto (fun α ↦ (I / μM M) * (1 + (M : ℝ) / |Real.log α|)) (𝓝[>] 0)
        (𝓝 (I / μM M)) := by
      simpa using (tendsto_const_nhds (x := I / μM M)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
          (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), liminf_minimaxWADD_div_ge_of_kl_pos hp₀ hp₁
      hI_pos hI_fin hδ, ht_ub.eventually (Iio_mem_nhds (hIM_lt.trans (by linarith :
        1 + ε / 2 < 1 + ε)))] with α hα hmin_lb hub_lt
    have hlog : 0 < |Real.log α| := abs_pos.mpr (Real.log_neg hα.1 hα.2).ne
    have hden : 0 < den α := div_pos hlog hI_pos; have hwadd_le := hwadd_ub |Real.log α| hlog hμM
    have hmid : (minimaxWADD μ p₀ p₁ α).toReal / den α ≤ (wadd μ p₀ p₁ (τ α)).toReal / den α :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        hwadd_le) (minimaxWADD_le_of_mem (pageCusumStoppingTime_mem_falseAlarmClass hp₀ hp₁
          hα.1 hα.2.le))) hden.le
    have hlow := (le_div_iff₀ hden).mpr (mul_div_assoc' (1 - δ) |Real.log α| I ▸ hmin_lb)
    have hup : (wadd μ p₀ p₁ (τ α)).toReal / den α < 1 + ε := (div_le_div_of_nonneg_right
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hwadd_le).trans_eq (ENNReal.toReal_ofReal
        (div_nonneg (by positivity) hμM.le))) hden.le).trans_lt (by rwa [show ((|Real.log α| +
          (M : ℝ)) / μM M) / den α = (I / μM M) * (1 + (M : ℝ) / |Real.log α|) from by
            dsimp only [den]; field_simp [hI_pos.ne', hμM.ne', hlog.ne']])
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨(Asymptotics.isEquivalent_iff_tendsto_one hB_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
    (hboth_eps ε hε).mono fun _ h ↦ h.1),
    (Asymptotics.isEquivalent_iff_tendsto_one hB_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
      (hboth_eps ε hε).mono fun _ h ↦ h.2)⟩
end Optimality

end Papers.arxiv_2311_15128

end
