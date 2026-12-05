module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2305_09239.ContourExistence

import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Directional Threshold Contours and Uniqueness of Proper Contours

Formalization of threshold contour characterizations, support characterizations, and uniqueness of
proper contours from Section 2 (`\label{eq:CeqB_def}`) and Section 5
(`\label{prop:BgeqC_properties}`–`\label{prop:propQ}`) of Åsmund Hausken Sande,
*Convex Environmental Contours for Non-Stationary Processes* (`arXiv:2305.09239`).

## Source correspondence

Source paper: `main.tex` (`arXiv:2305.09239`).

- Section 1 (`ExceedenceThreshold`): `\label{eq:CeqB_def}` (`main.tex:312-324`) —
  `eq_biInter_lowerHalfSpace_exceedenceThreshold`, `eq_of_dirSupport_eq_exceedenceThreshold`,
  `exceedenceThreshold_attained`, `exceedenceThreshold_le_iff`,
  `isValidExceedenceContour_iff_exceedenceThreshold_le`,
  `isValidExceedenceContour_of_exceedenceThreshold_le`,
  `isProperExceedenceContour_of_dirSupport_eq_exceedenceThreshold`, `activeExceedenceSet`,
  `isOpen_activeExceedenceSet`, `measureReal_gt_inner_lt_of_mem_activeExceedenceSet_of_lt`,
  `dirSupport_eq_exceedenceThreshold_of_isProper`,
  `eq_biInter_lowerHalfSpace_exceedenceThreshold_of_isProper`, `eq_of_isProperExceedenceContour`.
- Section 2 (`PropBgeqC`): `\label{prop:BgeqC_properties}` (`main.tex:692-717`) —
  `survivalProb_ge_iff_quantileThreshold_le`, `isValidQuantileContour_iff_quantileThreshold_le`,
  `returnPeriod_ge_iff_returnPeriodThreshold_le`,
  `isValidReturnPeriodContour_iff_returnPeriodThreshold_le`.
- Section 3 (`PropQAndReturnPeriodUnique`): `\label{prop:propQ}` and unlabelled Proposition
  (`main.tex:733-802`) — `activeThresholdSet`, `isOpen_activeThresholdSet`,
  `aemeasurable_toReal_runningMaxProj`, `hasContinuousRunningMax_of_map_withDensity`,
  `halfSpaceHittingCDF_lt_of_mem_activeThresholdSet_of_lt`, `strictAntiOn_halfSpaceHittingCDF`,
  `strictAntiOn_halfSpaceHittingCDF_ofReal`, `dirSupport_eq_quantileThreshold_of_isProper`,
  `eq_biInter_lowerHalfSpace_quantileThreshold_of_isProper`,
  `dirSupport_eq_returnPeriodThreshold_of_isProper`,
  `eq_biInter_lowerHalfSpace_returnPeriodThreshold_of_isProper`.
- Section 4 (`NonUniquenessCounterexample`): counterexample to unguarded uniqueness of proper
  exceedence contours under $V \ll \mathrm{Leb}$ alone (`main.tex:244, 318`) —
  `nonUniqExceedenceDensity`, `nonUniqExceedenceMeasure`,
  `nonUniqExceedenceMeasure_absolutelyContinuous`, `exceedenceThreshold_nonUniqExceedenceMeasure`,
  `isProperExceedenceContour_closedBall_one_nonUniq`,
  `isProperExceedenceContour_closedBall_two_nonUniq`,
  `exists_nonUnique_isProperExceedenceContour_of_absolutelyContinuous`.

## Formalization notes

- Statement discrepancy (`\label{eq:CeqB_def}`, `main.tex:244, 318`): under only the standing
  hypothesis $V \ll \mathrm{Leb}$ (`main.tex:244`), a proper exceedence contour $\mathcal{B}_1$
  satisfying $B(\mathcal{B}_1, \cdot) = C_e(\cdot)$ need not be the unique proper exceedence
  contour (`exists_nonUnique_isProperExceedenceContour_of_absolutelyContinuous`: in $d = 1$ with
  density $\frac{1}{4}\mathbf{1}_{(-3,-2)\cup(-1,1)\cup(2,3)}$ and $p_e = 1/4$, both $[-1, 1]$
  and $[-2, 2]$ are nonempty proper exceedence contours with nonempty interior). Reconstructing
  $\mathcal{B} = \bigcap_{u \in S^{d-1}} \Pi^-(u, C(u))$ also requires $\mathcal{B} \neq
  \emptyset$.
- Clarification (`\label{prop:propQ}`, `main.tex:734`): the parenthetical remark identifies strict
  positivity $f_t^u > 0$ on $\mathcal{U}_t^u$ with connected support; our formalization directly
  assumes/proves $0 < f_t^u(b)$ on `activeThresholdSet` (which avoids isolated-zero issues in
  topological support).
- Typographical misprint (`\label{prop:BgeqC_properties}`, `main.tex:693, 708`): prints $p_s$ for
  $q_s$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_09239

private lemma measure_eq_of_subset_of_sdiff_null {α : Type*} [MeasurableSpace α] (P : Measure α)
    {A B : Set α} (hAB : A ⊆ B) (hdiff : P (B \ A) = 0) : P A = P B :=
  le_antisymm (measure_mono hAB)
    ((measure_mono (show B ⊆ A ∪ (B \ A) from
      fun _ h ↦ (em _).elim Or.inl fun h' ↦ Or.inr ⟨h, h'⟩)).trans
      ((measure_union_le A (B \ A)).trans_eq (by rw [hdiff, add_zero])))

private lemma runningMaxProj_eq_coe {Ω : Type*} {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω}
    (htop : runningMaxProj V u t ω ≠ ⊤) :
    ∃ y : ℝ, runningMaxProj V u t ω = (y : EReal) := by
  cases h : runningMaxProj V u t ω using EReal.rec with
  | bot => exact absurd h (runningMaxProj_ne_bot V u t ω)
  | top => exact absurd h htop
  | coe y => exact ⟨y, rfl⟩

/-! ### 1. Classical exceedence threshold constructions (Section 2, `\label{eq:CeqB_def}`) -/

section ExceedenceThreshold

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Half-space intersection representation of a nonempty compact convex set whose support function
matches `exceedenceThreshold P X p_e` on $S^{d-1}$ (`\label{eq:CeqB_def}`). -/
theorem eq_biInter_lowerHalfSpace_exceedenceThreshold
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (p_e : ℝ)
    {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty)
    (h_eq : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B u = exceedenceThreshold P X p_e u) :
    B = ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      lowerHalfSpace u (exceedenceThreshold P X p_e u) :=
  eq_biInter_lowerHalfSpace_of_dirSupport_eq hB_cpt hB_conv hB_ne h_eq

/-- Uniqueness of a nonempty compact convex set whose support function equals
`exceedenceThreshold P X p_e` on $S^{d-1}$ (`\label{eq:CeqB_def}`). -/
theorem eq_of_dirSupport_eq_exceedenceThreshold
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (p_e : ℝ)
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hB₁_cpt : IsCompact B₁) (hB₁_conv : Convex ℝ B₁) (hB₁_ne : B₁.Nonempty)
    (hB₂_cpt : IsCompact B₂) (hB₂_conv : Convex ℝ B₂) (hB₂_ne : B₂.Nonempty)
    (h₁ : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B₁ u = exceedenceThreshold P X p_e u)
    (h₂ : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B₂ u = exceedenceThreshold P X p_e u) :
    B₁ = B₂ :=
  eq_of_dirSupport_eq hB₁_cpt hB₁_conv hB₁_ne hB₂_cpt hB₂_conv hB₂_ne
    fun u hu ↦ (h₁ u hu).trans (h₂ u hu).symm

private lemma measureReal_gt_inner_eq_ge (P : Measure Ω)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (u : EuclideanSpace ℝ (Fin d))
    (hatom : ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0) (c : ℝ) :
    P.real {ω | c < ⟪u, X ω⟫_ℝ} = P.real {ω | c ≤ ⟪u, X ω⟫_ℝ} := by
  have hdiff : {ω | c ≤ ⟪u, X ω⟫_ℝ} \ {ω | c < ⟪u, X ω⟫_ℝ} = {ω | ⟪u, X ω⟫_ℝ = c} := by
    ext ω; exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1, fun h ↦ ⟨h.ge, not_lt.mpr h.le⟩⟩
  simp only [measureReal_def]
  rw [measure_eq_of_subset_of_sdiff_null P (A := {ω | c < ⟪u, X ω⟫_ℝ})
    (B := {ω | c ≤ ⟪u, X ω⟫_ℝ}) (fun _ (h : c < _) ↦ h.le) (hdiff ▸ hatom c)]

private lemma continuous_measureReal_gt_inner (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (u : EuclideanSpace ℝ (Fin d)) (hatom : ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0) :
    Continuous (fun c : ℝ ↦ P.real {ω | c < ⟪u, X ω⟫_ℝ}) := by
  have hY : Measurable (fun ω ↦ ⟪u, X ω⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hX
  let g : ℝ → ℝ := fun c ↦ P.real {ω | c < ⟪u, X ω⟫_ℝ}
  have hanti : Antitone g :=
    fun _ _ hc ↦ measureReal_mono (fun _ (h : _ < _) ↦ hc.trans_lt h) (measure_ne_top P _)
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [continuous_iff_continuousAt]; intro c
  have hleft : Tendsto (fun n : ℕ ↦ g (c - 1 / ((n : ℝ) + 1))) atTop (𝓝 (g c)) := by
    change Tendsto (fun n : ℕ ↦ P.real {ω | c - 1 / ((n : ℝ) + 1) < ⟪u, X ω⟫_ℝ}) atTop
      (𝓝 (P.real {ω | c < ⟪u, X ω⟫_ℝ}))
    rw [measureReal_gt_inner_eq_ge P u hatom c]; simp_rw [measureReal_def]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hlim : Tendsto (fun n : ℕ ↦ c - 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub h0
    have hinter : (⋂ n : ℕ, {ω | c - 1 / ((n : ℝ) + 1) < ⟪u, X ω⟫_ℝ}) =
        {ω | c ≤ ⟪u, X ω⟫_ℝ} := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h ↦ le_of_tendsto' hlim fun n ↦ (h n).le,
        fun h n ↦ lt_of_lt_of_le (sub_lt_self c (by positivity)) h⟩
    exact hinter ▸ tendsto_measure_iInter_atTop
      (fun _ ↦ (measurableSet_lt measurable_const hY).nullMeasurableSet)
      (fun _ _ hmn _ (hω : _ < _) ↦
        (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) c).trans_lt hω)
      ⟨0, measure_ne_top P _⟩
  have hright : Tendsto (fun n : ℕ ↦ g (c + 1 / ((n : ℝ) + 1))) atTop (𝓝 (g c)) := by
    simp_rw [g, measureReal_def]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hlim : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add h0
    have hunion : (⋃ n : ℕ, {ω | c + 1 / ((n : ℝ) + 1) < ⟪u, X ω⟫_ℝ}) =
        {ω | c < ⟪u, X ω⟫_ℝ} := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ lt_trans (lt_add_of_pos_right c (by positivity)) hn,
        fun hlt ↦ (hlim.eventually (gt_mem_nhds hlt)).exists⟩
    exact hunion ▸ tendsto_measure_iUnion_atTop fun _ _ hmn _ (hω : _ < _) ↦
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) c).trans_lt hω
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hleft ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hright ε hε
  let N : ℕ := max N₁ N₂
  have hN_pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  filter_upwards [Ioo_mem_nhds (sub_lt_self c hN_pos) (lt_add_of_pos_right c hN_pos)] with x hx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hanti hx.2.le,
        (abs_lt.mp (Real.dist_eq _ (g c) ▸ hN₂ N (le_max_right _ _))).1],
    by linarith [hanti hx.1.le, (abs_lt.mp (Real.dist_eq _ (g c) ▸ hN₁ N (le_max_left _ _))).2]⟩

private lemma tendsto_measureReal_gt_inner_atTop (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun c : ℝ ↦ P.real {ω | c < ⟪u, X ω⟫_ℝ}) atTop (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < ⟪u, X ω⟫_ℝ}) atTop (𝓝 0) := by
    simp_rw [measureReal_def]; rw [show (0 : ℝ) = (P ∅).toReal by simp]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hinter : (⋂ n : ℕ, {ω | (n : ℝ) < ⟪u, X ω⟫_ℝ}) = ∅ := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨n, hn⟩ := exists_nat_gt ⟪u, X ω⟫_ℝ; exact ⟨n, hn.le⟩
    exact hinter ▸ tendsto_measure_iInter_atTop
      (fun _ ↦ (measurableSet_lt measurable_const
        ((continuous_const.inner continuous_id).measurable.comp hX)).nullMeasurableSet)
      (fun _ _ hmn _ (hω : (_ : ℝ) < _) ↦ (Nat.cast_le.mpr hmn).trans_lt hω)
      ⟨0, measure_ne_top P _⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε; refine ⟨(N : ℝ), fun c hc ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle : P.real {ω | c < ⟪u, X ω⟫_ℝ} ≤ P.real {ω | (N : ℝ) < ⟪u, X ω⟫_ℝ} :=
    measureReal_mono (fun _ (h : c < _) ↦ hc.trans_lt h) (measure_ne_top P _)
  exact hle.trans_lt
    (by simpa [Real.dist_eq, abs_of_nonneg (measureReal_nonneg (μ := P))] using hN N le_rfl)

private lemma tendsto_measureReal_gt_inner_atBot (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun c : ℝ ↦ P.real {ω | c < ⟪u, X ω⟫_ℝ}) atBot (𝓝 1) := by
  have hseq : Tendsto (fun n : ℕ ↦ P.real {ω | -(n : ℝ) < ⟪u, X ω⟫_ℝ}) atTop (𝓝 1) := by
    simp_rw [measureReal_def]; rw [show (1 : ℝ) = (P Set.univ).toReal by simp]
    refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
    have hunion : (⋃ n : ℕ, {ω | -(n : ℝ) < ⟪u, X ω⟫_ℝ}) = Set.univ := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-⟪u, X ω⟫_ℝ); exact ⟨n, by linarith⟩
    exact hunion ▸ tendsto_measure_iUnion_atTop
      fun _ _ hmn _ (hω : (_ : ℝ) < _) ↦ (neg_le_neg (Nat.cast_le.mpr hmn)).trans_lt hω
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
  filter_upwards [eventually_le_atBot (-(N : ℝ))] with c hc
  have hle1 : P.real {ω | c < ⟪u, X ω⟫_ℝ} ≤ 1 :=
    measureReal_def (μ := P) _ ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
  have hge : P.real {ω | -(N : ℝ) < ⟪u, X ω⟫_ℝ} ≤ P.real {ω | c < ⟪u, X ω⟫_ℝ} :=
    measureReal_mono (fun _ (h : _ < _) ↦ hc.trans_lt h) (measure_ne_top P _)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith [(abs_lt.mp (Real.dist_eq _ 1 ▸ hN N le_rfl)).1]

private lemma exceedenceThreshold_set_props (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (u : EuclideanSpace ℝ (Fin d)) (hatom : ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1) :
    let S : Set ℝ := {c : ℝ | P.real {ω | c < ⟪u, X ω⟫_ℝ} = p_e}
    IsClosed S ∧ S.Nonempty ∧ BddBelow S := by
  intro S; let g : ℝ → ℝ := fun c ↦ P.real {ω | c < ⟪u, X ω⟫_ℝ}
  have hg_cont : Continuous g := continuous_measureReal_gt_inner P hX u hatom
  have hg_anti : Antitone g :=
    fun _ _ hc ↦ measureReal_mono (fun _ (h : _ < _) ↦ hc.trans_lt h) (measure_ne_top P _)
  obtain ⟨a, ha⟩ :=
    ((tendsto_measureReal_gt_inner_atBot P X u).eventually (lt_mem_nhds hp.2)).exists
  obtain ⟨b, hb⟩ :=
    ((tendsto_measureReal_gt_inner_atTop P hX u).eventually (gt_mem_nhds hp.1)).exists
  have hab : a ≤ b := by by_contra hlt; push Not at hlt; linarith [hg_anti hlt.le]
  refine ⟨isClosed_singleton.preimage hg_cont, ?_, ⟨a, fun c hc ↦ ?_⟩⟩
  · obtain ⟨c₀, _, hc₀⟩ := intermediate_value_Icc' hab hg_cont.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨c₀, hc₀⟩
  · by_contra hca; push Not at hca; change g c = p_e at hc; linarith [hg_anti hca.le]

/-- Attainability of the directional exceedence threshold $C_e(u)$ under measurability and
atomless projection $\langle u, X \rangle$ (`\label{def:Cu}`, `\label{eq:CeqB_def}`). -/
theorem exceedenceThreshold_attained (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (u : EuclideanSpace ℝ (Fin d)) (hatom : ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1) :
    P.real {ω | exceedenceThreshold P X p_e u < ⟪u, X ω⟫_ℝ} = p_e := by
  obtain ⟨hclosed, hne, hbdd⟩ := exceedenceThreshold_set_props P hX u hatom hp
  rw [exceedenceThreshold_def]; exact hclosed.csInf_mem hne hbdd

/-- Equivalence between $C_e(u) \le c$ and $\mathbb{P}(X \in \Pi^+(u, c)) \le p_e$ under
atomless directional projections (`\label{eq:CeqB_def}`). -/
theorem exceedenceThreshold_le_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (u : EuclideanSpace ℝ (Fin d)) (hatom : ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1) (c : ℝ) :
    exceedenceThreshold P X p_e u ≤ c ↔ P.real {ω | X ω ∈ upperHalfSpace u c} ≤ p_e := by
  have hset : {ω | X ω ∈ upperHalfSpace u c} = {ω | c ≤ ⟪u, X ω⟫_ℝ} := by
    ext ω; simp [mem_upperHalfSpace]
  rw [hset, ← measureReal_gt_inner_eq_ge P u hatom c]
  obtain ⟨_, _, hbdd⟩ := exceedenceThreshold_set_props P hX u hatom hp
  have hatt := exceedenceThreshold_attained P hX u hatom hp
  refine ⟨fun hc ↦ hatt ▸ measureReal_mono
      (fun _ (h : _ < _) ↦ hc.trans_lt h) (measure_ne_top P _), fun hp_le ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hnot : c ∉ {c' : ℝ | P.real {ω | c' < ⟪u, X ω⟫_ℝ} = p_e} :=
    fun hmem ↦ not_le.mpr hlt (exceedenceThreshold_def P X p_e u ▸ csInf_le hbdd hmem)
  have hge : p_e ≤ P.real {ω | c < ⟪u, X ω⟫_ℝ} := hatt ▸
    measureReal_mono (fun _ (h : _ < _) ↦ hlt.le.trans_lt h) (measure_ne_top P _)
  exact hnot (le_antisymm hp_le hge)

/-- Support-function characterization of valid exceedence contours for compact convex sets with
nonempty interior (`\label{eq:exprobhalf}`, `\label{eq:CeqB_def}`). -/
theorem isValidExceedenceContour_iff_exceedenceThreshold_le [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hatom : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_int : (interior B).Nonempty) :
    IsValidExceedenceContour P X p_e B ↔
      IsCompact B ∧ Convex ℝ B ∧
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          exceedenceThreshold P X p_e u ≤ dirSupport B u := by
  rw [isValidExceedenceContour_def]
  refine ⟨fun ⟨hB_cpt, hB_conv, hPe⟩ ↦ ⟨hB_cpt, hB_conv, fun u hu ↦ ?_⟩,
    fun ⟨hB_cpt, hB_conv, hle⟩ ↦ ⟨hB_cpt, hB_conv, ?_⟩⟩
  · rw [exceedenceThreshold_le_iff P hX u (hatom u hu) hp]
    rw [exceedenceProb_eq_iSup_sphere P X hB_cpt hB_conv hB_int] at hPe
    have hbdd : BddAbove (range fun u' ↦
        ⨆ (_ : u' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          P.real {ω | X ω ∈ upperHalfSpace u' (dirSupport B u')}) := ⟨1, by
      rintro _ ⟨u', rfl⟩; dsimp only
      by_cases hu' : u' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [ciSup_pos hu', measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P))
      · rw [ciSup_neg hu', Real.sSup_empty]; exact zero_le_one⟩
    have hle_u := le_ciSup hbdd u
    rw [ciSup_pos hu] at hle_u
    exact hle_u.trans hPe
  · rw [exceedenceProb_eq_iSup_sphere P X hB_cpt hB_conv hB_int]
    refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    · rw [ciSup_pos hu]; exact (exceedenceThreshold_le_iff P hX u (hatom u hu) hp _).mp (hle u hu)
    · rw [ciSup_neg hu, Real.sSup_empty]; exact hp.1.le

/-- Sufficiency direction of `isValidExceedenceContour_iff_exceedenceThreshold_le`
(`\label{eq:CeqB_def}`). -/
theorem isValidExceedenceContour_of_exceedenceThreshold_le [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hatom : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B) (hB_int : (interior B).Nonempty)
    (hle : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      exceedenceThreshold P X p_e u ≤ dirSupport B u) :
    IsValidExceedenceContour P X p_e B :=
  (isValidExceedenceContour_iff_exceedenceThreshold_le P hX hatom hp hB_int).mpr
    ⟨hB_cpt, hB_conv, hle⟩

/-- Any compact convex set whose support function equals `exceedenceThreshold P X p_e` on
$S^{d-1}$ is a proper exceedence contour (`\label{eq:CeqB_def}`). -/
theorem isProperExceedenceContour_of_dirSupport_eq_exceedenceThreshold
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hatom : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (h_eq : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B u = exceedenceThreshold P X p_e u) :
    IsProperExceedenceContour P X p_e B := by
  rw [isProperExceedenceContour_def]
  refine ⟨hB_cpt, hB_conv, fun u hu ↦ ?_⟩
  have hset : {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} =
      {ω | exceedenceThreshold P X p_e u ≤ ⟪u, X ω⟫_ℝ} := by
    ext ω; simp [mem_upperHalfSpace, h_eq u hu]
  rw [hset, ← measureReal_gt_inner_eq_ge P u (hatom u hu)]
  exact exceedenceThreshold_attained P hX u (hatom u hu) hp

/-- Active exceedence threshold set $\{c \in \mathbb{R} : \mathbb{P}(\langle u, X \rangle > c)
\in (0, 1)\}$ (`main.tex:318`). -/
def activeExceedenceSet (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {c : ℝ | P.real {ω | c < ⟪u, X ω⟫_ℝ} ∈ Set.Ioo 0 1}

/-- Definitional unfolding of `activeExceedenceSet`. -/
theorem activeExceedenceSet_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    activeExceedenceSet P X u = {c : ℝ | P.real {ω | c < ⟪u, X ω⟫_ℝ} ∈ Set.Ioo 0 1} :=
  (rfl)

/-- Membership criterion for `activeExceedenceSet`. -/
@[simp, grind =]
theorem mem_activeExceedenceSet {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    c ∈ activeExceedenceSet P X u ↔ P.real {ω | c < ⟪u, X ω⟫_ℝ} ∈ Set.Ioo 0 1 :=
  Iff.rfl

/-- Under measurability and atomless directional projection $\langle u, X \rangle$,
`activeExceedenceSet P X u` is open. -/
theorem isOpen_activeExceedenceSet (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (u : EuclideanSpace ℝ (Fin d)) (hatom : ∀ c : ℝ, P {ω | ⟪u, X ω⟫_ℝ = c} = 0) :
    IsOpen (activeExceedenceSet P X u) :=
  isOpen_Ioo.preimage (continuous_measureReal_gt_inner P hX u hatom)

private lemma atomless_inner_of_map_withDensity (P : Measure Ω)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (u : EuclideanSpace ℝ (Fin d))
    {f : ℝ → ℝ≥0∞} (hdens : P.map (fun ω ↦ ⟪u, X ω⟫_ℝ) = volume.withDensity f) (c : ℝ) :
    P {ω | ⟪u, X ω⟫_ℝ = c} = 0 := by
  have hm : Measurable (fun ω ↦ ⟪u, X ω⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hX
  rw [show {ω | ⟪u, X ω⟫_ℝ = c} = (fun ω ↦ ⟪u, X ω⟫_ℝ) ⁻¹' {c} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton c), hdens]
  exact measure_singleton c

/-- Strict decrease of $c \mapsto \mathbb{P}(\langle u, X \rangle > c)$ above any active
threshold $b \in \mathrm{activeExceedenceSet}\,P\,X\,u$ when $\langle u, X \rangle$ admits a
Lebesgue density positive on the active exceedence set (`main.tex:318`). -/
theorem measureReal_gt_inner_lt_of_mem_activeExceedenceSet_of_lt (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (u : EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ≥0∞} (hf_meas : AEMeasurable f volume)
    (hdens : P.map (fun ω ↦ ⟪u, X ω⟫_ℝ) = volume.withDensity f)
    (hf_pos : ∀ c ∈ activeExceedenceSet P X u, 0 < f c)
    {b b' : ℝ} (hb : b ∈ activeExceedenceSet P X u) (hbb' : b < b') :
    P.real {ω | b' < ⟪u, X ω⟫_ℝ} < P.real {ω | b < ⟪u, X ω⟫_ℝ} := by
  have hatom := atomless_inner_of_map_withDensity P hX u hdens
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_activeExceedenceSet P hX u hatom).mem_nhds hb)
  let ε : ℝ := min (δ / 2) ((b' - b) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hbb'))
  have hIoo_sub : Set.Ioo b (b + ε) ⊆ activeExceedenceSet P X u := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], (sub_lt_sub_right hx.2 b).trans_le
      (by linarith [min_le_left (δ / 2) ((b' - b) / 2)])⟩
  have hdens_pos : 0 < (volume.withDensity f) (Set.Ioo b (b + ε)) := by
    rw [pos_iff_ne_zero, ne_eq, withDensity_apply_eq_zero' hf_meas,
      inter_eq_right.mpr fun x hx ↦ (hf_pos x (hIoo_sub hx)).ne',
      Real.volume_Ioo, add_sub_cancel_left]
    exact (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hm : Measurable (fun ω ↦ ⟪u, X ω⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hX
  have hmap_pos : 0 < P.real ((fun ω ↦ ⟪u, X ω⟫_ℝ) ⁻¹' Set.Ioo b (b + ε)) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top P _)
    rw [← Measure.map_apply hm measurableSet_Ioo, hdens]; exact hdens_pos.ne'
  have hsub_hit : {ω | b' < ⟪u, X ω⟫_ℝ} ⊆ {ω | b < ⟪u, X ω⟫_ℝ} :=
    fun _ (h : b' < _) ↦ hbb'.trans h
  have hsub_diff : (fun ω ↦ ⟪u, X ω⟫_ℝ) ⁻¹' Set.Ioo b (b + ε) ⊆
      {ω | b < ⟪u, X ω⟫_ℝ} \ {ω | b' < ⟪u, X ω⟫_ℝ} := by
    intro ω ⟨hω1, hω2⟩
    refine ⟨hω1, fun (h' : b' < ⟪u, X ω⟫_ℝ) ↦ ?_⟩
    have hle : b + ε ≤ b' := by linarith [min_le_right (δ / 2) ((b' - b) / 2)]
    linarith
  have hdiff_pos : 0 < P.real ({ω | b < ⟪u, X ω⟫_ℝ} \ {ω | b' < ⟪u, X ω⟫_ℝ}) :=
    hmap_pos.trans_le (measureReal_mono hsub_diff (measure_ne_top P _))
  rw [measureReal_sdiff hsub_hit (measurableSet_lt measurable_const hm)
    (measure_ne_top P _)] at hdiff_pos
  linarith

/-- Support-function uniqueness for proper exceedence contours when directional projections admit
densities strictly positive on the active exceedence set (`\label{eq:CeqB_def}`, `main.tex:318`). -/
theorem dirSupport_eq_exceedenceThreshold_of_isProper (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ ⟪u, X ω⟫_ℝ) = volume.withDensity f ∧
        ∀ c ∈ activeExceedenceSet P X u, 0 < f c)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : IsProperExceedenceContour P X p_e B) :
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B u = exceedenceThreshold P X p_e u := by
  rw [isProperExceedenceContour_def] at hprop
  intro u hu; obtain ⟨f, hf_meas, hmap, hf_pos⟩ := hdens u hu
  have hatom := atomless_inner_of_map_withDensity P hX u hmap
  have hB_prob : P.real {ω | X ω ∈ upperHalfSpace u (dirSupport B u)} = p_e := hprop.2.2 u hu
  have hle : exceedenceThreshold P X p_e u ≤ dirSupport B u :=
    (exceedenceThreshold_le_iff P hX u hatom hp (dirSupport B u)).mpr hB_prob.le
  rcases hle.eq_or_lt with heq | hlt
  · exact heq.symm
  · exfalso
    have hCe_eq : P.real {ω | exceedenceThreshold P X p_e u < ⟪u, X ω⟫_ℝ} = p_e :=
      exceedenceThreshold_attained P hX u hatom hp
    have hCe_mem : exceedenceThreshold P X p_e u ∈ activeExceedenceSet P X u := by
      rw [mem_activeExceedenceSet, hCe_eq]; exact hp
    have hstrict := measureReal_gt_inner_lt_of_mem_activeExceedenceSet_of_lt P hX u
      hf_meas hmap hf_pos hCe_mem hlt
    have hB_gt : P.real {ω | dirSupport B u < ⟪u, X ω⟫_ℝ} = p_e := by
      rw [measureReal_gt_inner_eq_ge P u hatom]
      convert hB_prob using 2; ext ω; simp [mem_upperHalfSpace]
    linarith

/-- Half-space intersection reconstruction for any nonempty proper exceedence contour
(`\label{eq:CeqB_def}`, `main.tex:318-324`). -/
theorem eq_biInter_lowerHalfSpace_exceedenceThreshold_of_isProper
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ ⟪u, X ω⟫_ℝ) = volume.withDensity f ∧
        ∀ c ∈ activeExceedenceSet P X u, 0 < f c)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_ne : B.Nonempty)
    (hprop : IsProperExceedenceContour P X p_e B) :
    B = ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      lowerHalfSpace u (exceedenceThreshold P X p_e u) := by
  have hprop' := (isProperExceedenceContour_def P X p_e B).mp hprop
  exact eq_biInter_lowerHalfSpace_exceedenceThreshold P X p_e hprop'.1 hprop'.2.1 hB_ne
    (dirSupport_eq_exceedenceThreshold_of_isProper P hX hdens hp hprop)

/-- Uniqueness of nonempty proper exceedence contours (`main.tex:318`): if directional
projections admit densities positive on the active exceedence set, then any two nonempty proper
exceedence contours at level $p_e \in (0, 1)$ coincide. -/
theorem eq_of_isProperExceedenceContour (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ ⟪u, X ω⟫_ℝ) = volume.withDensity f ∧
        ∀ c ∈ activeExceedenceSet P X u, 0 < f c)
    {p_e : ℝ} (hp : p_e ∈ Set.Ioo 0 1)
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))} (hB₁_ne : B₁.Nonempty) (hB₂_ne : B₂.Nonempty)
    (h₁ : IsProperExceedenceContour P X p_e B₁)
    (h₂ : IsProperExceedenceContour P X p_e B₂) :
    B₁ = B₂ :=
  (eq_biInter_lowerHalfSpace_exceedenceThreshold_of_isProper P hX hdens hp hB₁_ne h₁).trans
    (eq_biInter_lowerHalfSpace_exceedenceThreshold_of_isProper P hX hdens hp hB₂_ne h₂).symm

end ExceedenceThreshold

/-! ### 2. Proposition `\label{prop:BgeqC_properties}`: validity via $C_Q$ and $C_T$ -/

section PropBgeqC

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Directional support characterization of the survival probability bound
$Q_s(\mathcal{B}) \ge q_s$ (`\label{prop:BgeqC_properties}`, `main.tex:692-717`). -/
theorem survivalProb_ge_iff_quantileThreshold_le [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_int : (interior B).Nonempty) :
    q_s ≤ survivalProb P V t_s B ↔
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        quantileThreshold P V t_s q_s u ≤ dirSupport B u := by
  rw [survivalProb_eq_iInf_sphere P V t_s hB_cpt hB_conv hB_int]
  have hbdd : BddBelow ((fun u ↦ P.real {ω | (t_s : ℝ≥0∞) <
        firstHittingTime V (upperHalfSpace u (dirSupport B u)) ω}) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact measureReal_nonneg⟩
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  refine ⟨fun hQs u hu ↦
      (quantileThreshold_le_iff P hcontMax hu ht_s hright (hmeas u hu) hq _).mpr
        (hQs.trans (csInf_le hbdd ⟨u, hu, rfl⟩)),
    fun hle ↦ le_csInf (hne.image _) ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (quantileThreshold_le_iff P hcontMax hu ht_s hright (hmeas u hu) hq _).mp (hle u hu)

/-- Equivalence between `IsValidQuantileContour` and $C_Q(u) \le B(\mathcal{B}, u)$ on $S^{d-1}$
(`\label{prop:BgeqC_properties}`). -/
theorem isValidQuantileContour_iff_quantileThreshold_le [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_int : (interior B).Nonempty) :
    IsValidQuantileContour P V t_s q_s B ↔
      IsCompact B ∧ Convex ℝ B ∧
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          quantileThreshold P V t_s q_s u ≤ dirSupport B u := by
  rw [isValidQuantileContour_def]
  exact and_congr_right fun hB_cpt ↦ and_congr_right fun hB_conv ↦
    survivalProb_ge_iff_quantileThreshold_le P hcontMax ht_s hright hmeas hq
      hB_cpt hB_conv hB_int

/-- Directional support characterization of the return-period bound $T_r(\mathcal{B}) \ge t_r$
(`\label{prop:BgeqC_properties}`, `main.tex:697-717`). -/
theorem returnPeriod_ge_iff_returnPeriodThreshold_le
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_int : (interior B).Nonempty) :
    t_r ≤ returnPeriod P V B ↔
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        returnPeriodThreshold P V t_r u ≤ dirSupport B u := by
  rw [returnPeriod_eq_iInf_sphere P V hB_cpt hB_conv hB_int]
  refine ⟨fun hTr u hu ↦ ?_, fun hle ↦ le_iInf₂ fun u hu ↦ ?_⟩
  · obtain ⟨b_star, hb_star, hfin, htop⟩ := hstar u hu
    have hmean : t_r ≤ halfSpaceMeanHittingTime P V u (dirSupport B u) := by
      rw [halfSpaceMeanHittingTime_def]; exact hTr.trans (iInf₂_le u hu)
    exact (returnPeriodThreshold_le_iff P hcontMax hu hright (hmeas u hu)
      hb_star hfin htop ht_pos ht_fin _).mpr hmean
  · obtain ⟨b_star, hb_star, hfin, htop⟩ := hstar u hu
    rw [← halfSpaceMeanHittingTime_def]
    exact (returnPeriodThreshold_le_iff P hcontMax hu hright (hmeas u hu)
      hb_star hfin htop ht_pos ht_fin _).mp (hle u hu)

/-- Equivalence between `IsValidReturnPeriodContour` and $C_T(u) \le B(\mathcal{B}, u)$ on
$S^{d-1}$ (`\label{prop:BgeqC_properties}`). -/
theorem isValidReturnPeriodContour_iff_returnPeriodThreshold_le
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_int : (interior B).Nonempty) :
    IsValidReturnPeriodContour P V t_r B ↔
      IsCompact B ∧ Convex ℝ B ∧
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          returnPeriodThreshold P V t_r u ≤ dirSupport B u := by
  rw [isValidReturnPeriodContour_def]
  exact and_congr_right fun hB_cpt ↦ and_congr_right fun hB_conv ↦
    returnPeriod_ge_iff_returnPeriodThreshold_le P hcontMax hright hmeas hstar
      ht_pos ht_fin hB_cpt hB_conv hB_int

end PropBgeqC

/-! ### 3. Proposition `\label{prop:propQ}` and return-period contour uniqueness -/

section PropQAndReturnPeriodUnique

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The active threshold set $\mathcal{U}_t^u = \{ b \in \mathbb{R} : F_b^u(t) \in (0, 1) \}$
(`\label{prop:propQ}`, `main.tex:734`). -/
def activeThresholdSet (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : Set ℝ :=
  {b : ℝ | halfSpaceHittingCDF P V u b t ∈ Set.Ioo 0 1}

/-- Definitional unfolding of `activeThresholdSet`. -/
theorem activeThresholdSet_def (P : Measure Ω)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    activeThresholdSet P V u t = {b : ℝ | halfSpaceHittingCDF P V u b t ∈ Set.Ioo 0 1} :=
  (rfl)

/-- Membership criterion for `activeThresholdSet`. -/
@[simp, grind =]
theorem mem_activeThresholdSet {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {b : ℝ} :
    b ∈ activeThresholdSet P V u t ↔ halfSpaceHittingCDF P V u b t ∈ Set.Ioo 0 1 :=
  Iff.rfl

/-- Whenever $b \mapsto F_b^u(t)$ is continuous, `activeThresholdSet P V u t` is open
(`\label{prop:propQ}`). -/
theorem isOpen_activeThresholdSet {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0}
    (hcont : Continuous (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t)) :
    IsOpen (activeThresholdSet P V u t) :=
  isOpen_Ioo.preimage hcont

omit [MeasurableSpace Ω] in
private lemma coe_lt_runningMaxProj_eq_iUnion {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0}
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t) (b : ℝ) :
    {ω | (b : EReal) < runningMaxProj V u t ω} =
      ⋃ n : ℕ, {ω | firstHittingTime V (upperHalfSpace u (b + 1 / ((n : ℝ) + 1))) ω ≤
        (t : ℝ≥0∞)} := by
  ext ω; simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · by_cases htop : runningMaxProj V u t ω = ⊤
    · exact ⟨0, firstHittingTime_le_of_coe_lt_runningMaxProj
        (by rw [htop]; exact EReal.coe_lt_top _)⟩
    · obtain ⟨y, hy⟩ := runningMaxProj_eq_coe htop
      rw [hy, EReal.coe_lt_coe_iff] at hlt
      obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (sub_pos.mpr hlt))).exists
      exact ⟨n, firstHittingTime_le_of_coe_lt_runningMaxProj
        (by rw [hy, EReal.coe_lt_coe_iff]; linarith)⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le
      (coe_le_runningMaxProj_of_firstHittingTime_le (hright ω) hn)

private lemma measurableSet_coe_lt_runningMaxProj
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0}
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    (b : ℝ) :
    MeasurableSet {ω | (b : EReal) < runningMaxProj V u t ω} := by
  rw [coe_lt_runningMaxProj_eq_iUnion hright b]
  exact MeasurableSet.iUnion fun n ↦ hmeas (b + 1 / ((n : ℝ) + 1))

/-- Under right-continuity at $t$, measurability of half-space hitting events, and
$\mathbb{P}(\phi_t^u = \infty) = 0$, the real-valued truncation
$\omega \mapsto (\phi_t^u(\omega)).\mathrm{toReal}$ is a.e. measurable with respect to $P$. -/
theorem aemeasurable_toReal_runningMaxProj (P : Measure Ω)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0}
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    (htop : P {ω | runningMaxProj V u t ω = ⊤} = 0) :
    AEMeasurable (fun ω ↦ (runningMaxProj V u t ω).toReal) P := by
  refine NullMeasurable.aemeasurable ?_
  rw [nullMeasurable_iff_eventuallyMeasurable]
  have hborel : (Real.measurableSpace : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
  change @NullMeasurable Ω ℝ _ Real.measurableSpace (fun ω ↦ (runningMaxProj V u t ω).toReal) P
  rw [hborel, borel_eq_generateFrom_Ioi]
  refine nullMeasurable_generateFrom ?_; rintro _ ⟨b, rfl⟩
  have hiff : ∀ ω, runningMaxProj V u t ω ≠ ⊤ →
      (b < (runningMaxProj V u t ω).toReal ↔ (b : EReal) < runningMaxProj V u t ω) := by
    intro ω hntop; obtain ⟨y, hy⟩ := runningMaxProj_eq_coe hntop; simp [hy, EReal.toReal_coe]
  have hae : (fun ω ↦ (runningMaxProj V u t ω).toReal) ⁻¹' Set.Ioi b =ᵐ[P]
      {ω | (b : EReal) < runningMaxProj V u t ω} := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun ω ⟨h1, h2⟩ ↦ by_contra fun h ↦ h2 ((hiff ω h).mp h1)) htop,
      measure_mono_null (fun ω ⟨h1, h2⟩ ↦ by_contra fun h ↦ h2 ((hiff ω h).mpr h1)) htop⟩
  exact (measurableSet_coe_lt_runningMaxProj hright hmeas b).nullMeasurableSet.congr hae.symm

/-- If for every $u \in S^{d-1}$ and $t > 0$ the running directional maximum $\phi_t^u$ is finite
a.e. and its real pushforward equals a weighted Lebesgue measure `volume.withDensity f`, then
`HasContinuousRunningMax V P` holds automatically (`\label{prop:propQ}`, `main.tex:742`). -/
theorem hasContinuousRunningMax_of_map_withDensity (P : Measure Ω)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → ∀ b : ℝ,
        MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    (htop : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → P {ω | runningMaxProj V u t ω = ⊤} = 0)
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → ∃ f : ℝ → ℝ≥0∞,
        P.map (fun ω ↦ (runningMaxProj V u t ω).toReal) = volume.withDensity f) :
    HasContinuousRunningMax V P := by
  rw [hasContinuousRunningMax_def]
  intro u hu t ht b; cases b using EReal.rec with
  | bot =>
    rw [show {ω | runningMaxProj V u t ω = ⊥} = ∅ by ext ω; simp [runningMaxProj_ne_bot],
      measure_empty]
  | top => exact htop u hu t ht
  | coe c =>
    obtain ⟨f, hmap⟩ := hdens u hu t ht
    have hae :=
      aemeasurable_toReal_runningMaxProj P (hright t ht) (hmeas u hu t ht) (htop u hu t ht)
    have hsub : {ω | runningMaxProj V u t ω = (c : EReal)} ⊆
        (fun ω ↦ (runningMaxProj V u t ω).toReal) ⁻¹' {c} := fun ω hω ↦ by
      change (runningMaxProj V u t ω).toReal = c; rw [hω, EReal.toReal_coe]
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply_of_aemeasurable hae (measurableSet_singleton c), hmap]
    exact measure_singleton c

/-- Strict drop of `halfSpaceHittingCDF` above an active threshold (`\label{prop:propQ}`,
`main.tex:744-766`): if $b \in \mathcal{U}_t^u$ and $b < b'$ (even if $b' \notin \mathcal{U}_t^u$),
then $F_{b'}^u(t) < F_b^u(t)$. -/
theorem halfSpaceHittingCDF_lt_of_mem_activeThresholdSet_of_lt (P : Measure Ω)
    [IsFiniteMeasure P] {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    {f : ℝ → ℝ≥0∞} (hf_meas : AEMeasurable f volume)
    (hdens : P.map (fun ω ↦ (runningMaxProj V u t ω).toReal) = volume.withDensity f)
    (hf_pos : ∀ x ∈ activeThresholdSet P V u t, 0 < f x)
    {b b' : ℝ} (hb : b ∈ activeThresholdSet P V u t) (hbb' : b < b') :
    halfSpaceHittingCDF P V u b' t < halfSpaceHittingCDF P V u b t := by
  have hcont := continuous_halfSpaceHittingCDF P hcontMax hu ht hright hmeas
  have htop : P {ω | runningMaxProj V u t ω = ⊤} = 0 :=
    (hasContinuousRunningMax_def V P).mp hcontMax u hu t ht ⊤
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_activeThresholdSet hcont).mem_nhds hb)
  let ε : ℝ := min (δ / 2) ((b' - b) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hbb'))
  have hIoo_sub : Set.Ioo b (b + ε) ⊆ activeThresholdSet P V u t := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], (sub_lt_sub_right hx.2 b).trans_le
      (by linarith [min_le_left (δ / 2) ((b' - b) / 2)])⟩
  let φ : Ω → ℝ := fun ω ↦ (runningMaxProj V u t ω).toReal
  have hae : AEMeasurable φ P := aemeasurable_toReal_runningMaxProj P hright hmeas htop
  have hdens_pos : 0 < (volume.withDensity f) (Set.Ioo b (b + ε)) := by
    rw [pos_iff_ne_zero, ne_eq, withDensity_apply_eq_zero' hf_meas,
      inter_eq_right.mpr fun x hx ↦ (hf_pos x (hIoo_sub hx)).ne',
      Real.volume_Ioo, add_sub_cancel_left]
    exact (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hmap_pos : 0 < P.real (φ ⁻¹' Set.Ioo b (b + ε)) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top P _)
    rw [← Measure.map_apply_of_aemeasurable hae measurableSet_Ioo, hdens]; exact hdens_pos.ne'
  let Ab := {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)}
  let Ab' := {ω | firstHittingTime V (upperHalfSpace u b') ω ≤ (t : ℝ≥0∞)}
  have hsub_hit : Ab' ⊆ Ab :=
    fun ω hω ↦ (firstHittingTime_anti (upperHalfSpace_anti u hbb'.le) ω).trans hω
  have hsub_diff : (φ ⁻¹' Set.Ioo b (b + ε)) \ {ω | runningMaxProj V u t ω = ⊤} ⊆ Ab \ Ab' := by
    intro ω ⟨hω_mem, hntop⟩; obtain ⟨y, hy⟩ := runningMaxProj_eq_coe hntop
    rw [mem_preimage, mem_Ioo, show φ ω = y by simp [φ, hy]] at hω_mem
    have hy_lt_b' : y < b' :=
      hω_mem.2.trans_le (by linarith [min_le_right (δ / 2) ((b' - b) / 2)])
    refine ⟨firstHittingTime_le_of_coe_lt_runningMaxProj (by rw [hy]; exact_mod_cast hω_mem.1),
      fun hAb' ↦ ?_⟩
    have hle' := coe_le_runningMaxProj_of_firstHittingTime_le (hright ω) hAb'
    rw [hy, EReal.coe_le_coe_iff] at hle'; linarith
  have hsdiff_eq : P.real ((φ ⁻¹' Set.Ioo b (b + ε)) \ {ω | runningMaxProj V u t ω = ⊤}) =
      P.real (φ ⁻¹' Set.Ioo b (b + ε)) := by
    simp only [measureReal_def]; congr 1
    exact measure_eq_of_subset_of_sdiff_null P sdiff_subset
      (measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩) htop)
  have hdiff_pos : 0 < P.real (Ab \ Ab') :=
    hmap_pos.trans_le (hsdiff_eq ▸ measureReal_mono hsub_diff (measure_ne_top P _))
  rw [measureReal_sdiff hsub_hit (hmeas b') (measure_ne_top P _)] at hdiff_pos
  rw [halfSpaceHittingCDF_def, halfSpaceHittingCDF_def]; linarith

/-- Strict antitonicity of $b \mapsto F_b^u(t)$ on `activeThresholdSet P V u t`
(`\label{prop:propQ}`, `main.tex:736`). -/
theorem strictAntiOn_halfSpaceHittingCDF (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    {f : ℝ → ℝ≥0∞} (hf_meas : AEMeasurable f volume)
    (hdens : P.map (fun ω ↦ (runningMaxProj V u t ω).toReal) = volume.withDensity f)
    (hf_pos : ∀ x ∈ activeThresholdSet P V u t, 0 < f x) :
    StrictAntiOn (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) (activeThresholdSet P V u t) :=
  fun _ hb _ _ hbb' ↦
    halfSpaceHittingCDF_lt_of_mem_activeThresholdSet_of_lt P hcontMax hu ht hright hmeas
      hf_meas hdens hf_pos hb hbb'

/-- Real-density version of `strictAntiOn_halfSpaceHittingCDF` for `ENNReal.ofReal ∘ fReal`. -/
theorem strictAntiOn_halfSpaceHittingCDF_ofReal (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ≥0} (ht : 0 < t)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas :
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t : ℝ≥0∞)})
    {fReal : ℝ → ℝ} (hf_meas : AEMeasurable fReal volume)
    (hdens : P.map (fun ω ↦ (runningMaxProj V u t ω).toReal) =
      volume.withDensity (ENNReal.ofReal ∘ fReal))
    (hf_pos : ∀ x ∈ activeThresholdSet P V u t, 0 < fReal x) :
    StrictAntiOn (fun b : ℝ ↦ halfSpaceHittingCDF P V u b t) (activeThresholdSet P V u t) :=
  strictAntiOn_halfSpaceHittingCDF P hcontMax hu ht hright hmeas hf_meas.ennreal_ofReal hdens
    fun x hx ↦ ENNReal.ofReal_pos.mpr (hf_pos x hx)

/-- Uniqueness of the directional support function of every proper quantile contour
(`\label{prop:propQ}`, `main.tex:736-776`). -/
theorem dirSupport_eq_quantileThreshold_of_isProper (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ (runningMaxProj V u t_s ω).toReal) = volume.withDensity f ∧
        ∀ b ∈ activeThresholdSet P V u t_s, 0 < f b)
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : IsProperQuantileContour P V t_s q_s B) :
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B u = quantileThreshold P V t_s q_s u := by
  rw [isProperQuantileContour_def] at hprop
  intro u hu; obtain ⟨f, hf_meas, hmap, hf_pos⟩ := hdens u hu
  rcases ((quantileThreshold_le_iff P hcontMax hu ht_s hright (hmeas u hu) hq _).mpr
      (hprop.2.2 u hu).ge).eq_or_lt with heq | hlt
  · exact heq.symm
  · exfalso
    have hCQ_cdf :=
      halfSpaceHittingCDF_quantileThreshold P hcontMax hu ht_s hright (hmeas u hu) hq
    have hCQ_mem : quantileThreshold P V t_s q_s u ∈ activeThresholdSet P V u t_s := by
      rw [mem_activeThresholdSet, hCQ_cdf]; exact ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
    have hlt_cdf := halfSpaceHittingCDF_lt_of_mem_activeThresholdSet_of_lt P hcontMax hu ht_s
      hright (hmeas u hu) hf_meas hmap hf_pos hCQ_mem hlt
    have hB_surv := hprop.2.2 u hu
    have h1 := one_sub_halfSpaceHittingCDF P (hmeas u hu (dirSupport B u))
    linarith

/-- Half-space intersection reconstruction for any nonempty proper quantile contour
(`\label{prop:propQ}`, `main.tex:738`). -/
theorem eq_biInter_lowerHalfSpace_quantileThreshold_of_isProper
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ (runningMaxProj V u t_s ω).toReal) = volume.withDensity f ∧
        ∀ b ∈ activeThresholdSet P V u t_s, 0 < f b)
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_ne : B.Nonempty)
    (hprop : IsProperQuantileContour P V t_s q_s B) :
    B = ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      lowerHalfSpace u (quantileThreshold P V t_s q_s u) := by
  have hprop' := (isProperQuantileContour_def P V t_s q_s B).mp hprop
  exact eq_biInter_lowerHalfSpace_of_dirSupport_eq hprop'.1 hprop'.2.1 hB_ne
    (dirSupport_eq_quantileThreshold_of_isProper P hcontMax ht_s hright hmeas hdens hq hprop)

private lemma halfSpaceHittingCDF_right_continuous_time (P : Measure Ω) [IsFiniteMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (u : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (hmeas : Measurable (firstHittingTime V (upperHalfSpace u b))) (t₀ : ℝ≥0) :
    Tendsto (fun n : ℕ ↦
      halfSpaceHittingCDF P V u b (t₀ + 1 / ((n : ℝ≥0) + 1))) atTop
      (𝓝 (halfSpaceHittingCDF P V u b t₀)) := by
  let δ : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hδ_anti : Antitone δ := fun _ _ hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  simp_rw [halfSpaceHittingCDF_def, measureReal_def]
  refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
  have hinter : (⋂ n : ℕ, {ω | firstHittingTime V (upperHalfSpace u b) ω ≤
      ((t₀ + δ n : ℝ≥0) : ℝ≥0∞)}) =
      {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t₀ : ℝ≥0∞)} := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h n ↦ h.trans (ENNReal.coe_le_coe.mpr le_self_add)⟩
    cases hτ : firstHittingTime V (upperHalfSpace u b) ω with
    | top => exact absurd (h 0) (by rw [hτ]; exact not_le.mpr ENNReal.coe_lt_top)
    | coe s =>
      rw [ENNReal.coe_le_coe]
      have hlim : Tendsto (fun n : ℕ ↦ (t₀ : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t₀ : ℝ)) := by
        simpa using
          (tendsto_const_nhds (x := (t₀ : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact NNReal.coe_le_coe.mp (ge_of_tendsto' hlim fun n ↦ by
        have hn := h n; rw [hτ, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hn
        simpa [δ] using hn)
  exact hinter ▸ tendsto_measure_iInter_atTop
    (fun _ ↦ (hmeas measurableSet_Iic).nullMeasurableSet)
    (fun _ _ hmn _ hω ↦ hω.trans (ENNReal.coe_le_coe.mpr (add_le_add_right (hδ_anti hmn) t₀)))
    ⟨0, measure_ne_top P _⟩

/-- Uniqueness of the directional support function of every proper return-period contour
(Section 5 unlabelled Proposition, `main.tex:782-802`). -/
theorem dirSupport_eq_returnPeriodThreshold_of_isProper (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (htop : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → P {ω | runningMaxProj V u t ω = ⊤} = 0)
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ (runningMaxProj V u t ω).toReal) = volume.withDensity f ∧
        ∀ b ∈ activeThresholdSet P V u t, 0 < f b)
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤)
    (hnondet : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      P {ω | firstHittingTime V (upperHalfSpace u (returnPeriodThreshold P V t_r u)) ω = t_r} <
        1)
    {B : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : IsProperReturnPeriodContour P V t_r B) :
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      dirSupport B u = returnPeriodThreshold P V t_r u := by
  have hcontMax : HasContinuousRunningMax V P :=
    hasContinuousRunningMax_of_map_withDensity P hright
      (fun u hu _ _ b ↦ (hmeas u hu b) measurableSet_Iic) htop
      (fun u hu t ht ↦ let ⟨f, _, hm, _⟩ := hdens u hu t ht; ⟨f, hm⟩)
  rw [isProperReturnPeriodContour_def] at hprop
  intro u hu; obtain ⟨b_star, hb_star, hfin, htop_b⟩ := hstar u hu
  let c : ℝ := returnPeriodThreshold P V t_r u
  let b : ℝ := dirSupport B u
  have hmean_B : halfSpaceMeanHittingTime P V u b = t_r := by
    rw [halfSpaceMeanHittingTime_def]; exact hprop.2.2 u hu
  have hmean_C : halfSpaceMeanHittingTime P V u c = t_r :=
    returnPeriodThreshold_attained P hcontMax hu hright (hmeas u hu) hb_star hfin htop_b
      ht_pos ht_fin
  rcases ((returnPeriodThreshold_le_iff P hcontMax hu hright (hmeas u hu) hb_star hfin htop_b
      ht_pos ht_fin b).mpr hmean_B.ge).eq_or_lt with heq | hlt
  · exact heq.symm
  · exfalso
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi 0)
    let τ : Ω → ℝ≥0∞ := firstHittingTime V (upperHalfSpace u c)
    have hFc_int := halfSpaceMeanHittingTime_eq_lintegral P V u c (hmeas u hu c)
    have hFb_int := halfSpaceMeanHittingTime_eq_lintegral P V u b (hmeas u hu b)
    have hmono (a : ℝ) : Monotone (fun t : ℝ ↦ halfSpaceHittingCDF P V u a t.toNNReal) :=
      fun _ _ ht ↦ halfSpaceHittingCDF_mono_time P V u a (Real.toNNReal_mono ht)
    have hdiff_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal
        (halfSpaceHittingCDF P V u c t.toNNReal - halfSpaceHittingCDF P V u b t.toNNReal)) :=
      ((hmono c).measurable.sub (hmono b).measurable).ennreal_ofReal
    have hfc_meas : Measurable (fun t : ℝ ↦
        ENNReal.ofReal (1 - halfSpaceHittingCDF P V u c t.toNNReal)) :=
      (measurable_const.sub (hmono c).measurable).ennreal_ofReal
    have hadd_pt : (fun t : ℝ ↦
        ENNReal.ofReal (1 - halfSpaceHittingCDF P V u c t.toNNReal) +
          ENNReal.ofReal (halfSpaceHittingCDF P V u c t.toNNReal -
            halfSpaceHittingCDF P V u b t.toNNReal)) =
        fun t : ℝ ↦ ENNReal.ofReal (1 - halfSpaceHittingCDF P V u b t.toNNReal) := by
      ext t
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (halfSpaceHittingCDF_le_one P V u c t.toNNReal))
        (sub_nonneg.mpr (halfSpaceHittingCDF_anti_threshold P V u t.toNNReal hlt.le))]
      congr 1; dsimp only [c, b]; ring
    have hadd_int : t_r + ∫⁻ t : ℝ, ENNReal.ofReal
        (halfSpaceHittingCDF P V u c t.toNNReal - halfSpaceHittingCDF P V u b t.toNNReal)
        ∂μ = t_r := by
      conv_lhs => rw [← hmean_C, hFc_int]
      rw [← lintegral_add_left hfc_meas, hadd_pt, ← hFb_int, hmean_B]
    have hint_zero : (∫⁻ t : ℝ, ENNReal.ofReal (halfSpaceHittingCDF P V u c t.toNNReal -
        halfSpaceHittingCDF P V u b t.toNNReal) ∂μ) = 0 :=
      (ENNReal.add_right_inj ht_fin.ne).mp (hadd_int.trans (add_zero t_r).symm)
    have hae_eq : ∀ᵐ t : ℝ ∂μ,
        halfSpaceHittingCDF P V u c t.toNNReal = halfSpaceHittingCDF P V u b t.toNNReal := by
      filter_upwards [(lintegral_eq_zero_iff hdiff_meas).mp hint_zero] with t ht
      linarith [halfSpaceHittingCDF_anti_threshold P V u t.toNNReal hlt.le,
        ENNReal.ofReal_eq_zero.mp ht]
    have hzero_or_one : ∀ t : ℝ≥0, 0 < t →
        halfSpaceHittingCDF P V u c t = 0 ∨ halfSpaceHittingCDF P V u c t = 1 := by
      intro t₀ ht₀; by_contra hnot
      have hmem : c ∈ activeThresholdSet P V u t₀ := ⟨lt_of_le_of_ne
          (halfSpaceHittingCDF_nonneg P V u c t₀) (fun h ↦ hnot (.inl h.symm)),
        lt_of_le_of_ne (halfSpaceHittingCDF_le_one P V u c t₀) (fun h ↦ hnot (.inr h))⟩
      obtain ⟨N, hN⟩ := ((halfSpaceHittingCDF_right_continuous_time P u c
        (hmeas u hu c) t₀).eventually (gt_mem_nhds hmem.2)).exists
      let δ : ℝ≥0 := 1 / ((N : ℝ≥0) + 1)
      have hN' : halfSpaceHittingCDF P V u c (t₀ + δ) < 1 := hN
      have hIoo_ne_zero : μ (Set.Ioo (t₀ : ℝ) ((t₀ : ℝ) + (δ : ℝ))) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (fun _ (hx : _ ∈ Set.Ioo _ _) ↦ (NNReal.coe_pos.mpr ht₀).trans hx.1),
          Real.volume_Ioo, add_sub_cancel_left]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨t, ht_mem, ht_eq⟩ :=
        ((frequently_ae_mem_iff.mpr hIoo_ne_zero).and_eventually hae_eq).exists
      have ht_pos_r : 0 < t := (NNReal.coe_pos.mpr ht₀).trans ht_mem.1
      have ht_pos_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht_pos_r
      have ht_ge : t₀ ≤ t.toNNReal := NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal t ht_pos_r.le]; exact ht_mem.1.le)
      have ht_le : t.toNNReal ≤ t₀ + δ := NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal t ht_pos_r.le, NNReal.coe_add]; exact ht_mem.2.le)
      have hc_act : c ∈ activeThresholdSet P V u t.toNNReal := ⟨hmem.1.trans_le
          (halfSpaceHittingCDF_mono_time P V u c ht_ge),
        (halfSpaceHittingCDF_mono_time P V u c ht_le).trans_lt hN'⟩
      obtain ⟨f, hf_meas, hmap, hf_pos⟩ := hdens u hu t.toNNReal ht_pos_nn
      have hstrict := halfSpaceHittingCDF_lt_of_mem_activeThresholdSet_of_lt P hcontMax hu
        ht_pos_nn (hright t.toNNReal ht_pos_nn) (fun b' ↦ (hmeas u hu b') measurableSet_Iic)
        hf_meas hmap hf_pos hc_act hlt
      linarith
    let S : Set ℝ := {t : ℝ | 0 < t ∧ halfSpaceHittingCDF P V u c t.toNNReal = 1}
    have hS_ne : S.Nonempty := by
      by_contra hS_empty; rw [Set.not_nonempty_iff_eq_empty] at hS_empty
      have hzero_all : ∀ t ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (1 - halfSpaceHittingCDF P V u c t.toNNReal) = 1 := fun t ht ↦ by
        rcases hzero_or_one t.toNNReal (Real.toNNReal_pos.mpr ht) with h0 | h1
        · simp [h0]
        · exact absurd (by simpa [hS_empty] using (show t ∈ S from ⟨ht, h1⟩)) False.elim
      exact ht_fin.ne (hmean_C ▸ by
        rw [hFc_int, setLIntegral_congr_fun measurableSet_Ioi hzero_all,
          setLIntegral_one, Real.volume_Ioi])
    let s : ℝ := sInf S
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
    have hs_nonneg : 0 ≤ s := le_csInf hS_ne fun _ ht ↦ ht.1.le
    have hF_lt (t : ℝ) (ht : 0 < t) (hts : t < s) :
        halfSpaceHittingCDF P V u c t.toNNReal = 0 :=
      (hzero_or_one t.toNNReal (Real.toNNReal_pos.mpr ht)).elim id fun h1 ↦
        absurd (csInf_le hS_bdd ⟨ht, h1⟩) (not_le.mpr hts)
    have hF_gt (t : ℝ) (hst : s < t) : halfSpaceHittingCDF P V u c t.toNNReal = 1 := by
      obtain ⟨t', ht', ht't⟩ := exists_lt_of_csInf_lt hS_ne hst
      exact le_antisymm (halfSpaceHittingCDF_le_one P V u c _)
        (ht'.2.symm.le.trans (halfSpaceHittingCDF_mono_time P V u c (Real.toNNReal_mono ht't.le)))
    have htr_eq : t_r = ENNReal.ofReal s := by
      have hns : ({s} : Set ℝ)ᶜ ∈ ae μ := by
        rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton s)]
        exact le_bot_iff.mp ((measure_mono inter_subset_left).trans_eq (measure_singleton s))
      have hae_ind : ∀ᵐ t : ℝ ∂μ,
          ENNReal.ofReal (1 - halfSpaceHittingCDF P V u c t.toNNReal) =
            (Set.Iio s).indicator (fun _ ↦ 1) t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hns] with t ht hts
        rcases lt_or_gt_of_ne hts with hlt_s | hgt_s
        · rw [hF_lt t ht hlt_s, sub_zero, ENNReal.ofReal_one, indicator_of_mem hlt_s]
        · rw [hF_gt t hgt_s, sub_self, ENNReal.ofReal_zero,
            indicator_of_notMem (not_lt.mpr hgt_s.le)]
      calc t_r = halfSpaceMeanHittingTime P V u c := hmean_C.symm
        _ = ∫⁻ t : ℝ, (Set.Iio s).indicator (fun _ ↦ 1) t ∂μ :=
              hFc_int ▸ lintegral_congr_ae hae_ind
        _ = ENNReal.ofReal s := by
              rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict
                measurableSet_Iio, Set.Iio_inter_Ioi, lintegral_const,
                Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
    have hs_pos : 0 < s := by
      by_contra hs0
      rw [le_antisymm (not_lt.mp hs0) hs_nonneg, ENNReal.ofReal_zero] at htr_eq
      exact ht_pos.ne' htr_eq
    have htr_coe : (s.toNNReal : ℝ≥0∞) = t_r := by
      rw [htr_eq, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal s hs_nonneg]
    have hprob_le : P {ω | τ ω ≤ t_r} = 1 := by
      have hrc := halfSpaceHittingCDF_right_continuous_time P u c (hmeas u hu c) s.toNNReal
      have hconst (n : ℕ) :
          halfSpaceHittingCDF P V u c (s.toNNReal + 1 / ((n : ℝ≥0) + 1)) = 1 := by
        have hgt_s : s < ((s.toNNReal + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_add, Real.coe_toNNReal s hs_nonneg]
          linarith [show (0 : ℝ) < (1 / ((n : ℝ≥0) + 1) : ℝ≥0) by positivity]
        have h1 := hF_gt ((s.toNNReal + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) hgt_s
        rwa [Real.toNNReal_coe] at h1
      simp_rw [hconst] at hrc
      have hcdf1 := tendsto_nhds_unique tendsto_const_nhds hrc
      rw [halfSpaceHittingCDF_def, measureReal_def, htr_coe] at hcdf1
      exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans (hcdf1 ▸ ENNReal.ofReal_one)
    have hprob_lt : P {ω | τ ω < t_r} = 0 := by
      let r : ℕ → ℝ := fun n ↦ s * (1 - 1 / ((n : ℝ) + 2))
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]; push_cast; ring
      have hr_lim : Tendsto r atTop (𝓝 s) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        simpa [r] using (tendsto_const_nhds (x := s)).mul h1
      have hsub_union : {ω | τ ω < t_r} ⊆ ⋃ n : ℕ, {ω | τ ω ≤ ((r n).toNNReal : ℝ≥0∞)} := by
        intro ω hω; rw [mem_ofPred_eq, ← htr_coe] at hω
        cases hτ : τ ω with
        | top => rw [hτ] at hω; exact absurd hω (not_lt.mpr le_top)
        | coe q =>
          rw [hτ, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal s hs_nonneg] at hω
          obtain ⟨n, hn⟩ := (hr_lim.eventually (lt_mem_nhds hω)).exists
          exact mem_iUnion.mpr ⟨n, by
            rw [mem_ofPred_eq, hτ, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
            exact hn.le.trans (Real.le_coe_toNNReal _)⟩
      refine measure_mono_null hsub_union (measure_iUnion_null fun n ↦ ?_)
      have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have h0' := hF_lt (r n) (mul_pos hs_pos (sub_pos.mpr hfrac_lt))
        (mul_lt_of_lt_one_right hs_pos (sub_lt_self 1 (by positivity)))
      rwa [halfSpaceHittingCDF_def, measureReal_eq_zero_iff (measure_ne_top P _)] at h0'
    have hdiff : {ω | τ ω ≤ t_r} \ {ω | τ ω = t_r} = {ω | τ ω < t_r} := by
      ext ω; simp only [Set.mem_sdiff, mem_ofPred_eq]; exact lt_iff_le_and_ne.symm
    have hme := measure_eq_of_subset_of_sdiff_null P (A := {ω | τ ω = t_r}) (B := {ω | τ ω ≤ t_r})
      (fun _ (h : _ = t_r) ↦ h.le) (hdiff ▸ hprob_lt)
    exact not_lt.mpr (hme.trans hprob_le).ge (hnondet u hu)

/-- Half-space intersection reconstruction for any nonempty proper return-period contour
(Section 5 unlabelled Proposition, `main.tex:787`). -/
theorem eq_biInter_lowerHalfSpace_returnPeriodThreshold_of_isProper
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (htop : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → P {ω | runningMaxProj V u t ω = ⊤} = 0)
    (hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ (t : ℝ≥0), 0 < t → ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ (runningMaxProj V u t ω).toReal) = volume.withDensity f ∧
        ∀ b ∈ activeThresholdSet P V u t, 0 < f b)
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤)
    (hnondet : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      P {ω | firstHittingTime V (upperHalfSpace u (returnPeriodThreshold P V t_r u)) ω = t_r} <
        1)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_ne : B.Nonempty)
    (hprop : IsProperReturnPeriodContour P V t_r B) :
    B = ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      lowerHalfSpace u (returnPeriodThreshold P V t_r u) := by
  have hprop' := (isProperReturnPeriodContour_def P V t_r B).mp hprop
  exact eq_biInter_lowerHalfSpace_of_dirSupport_eq hprop'.1 hprop'.2.1 hB_ne
    (dirSupport_eq_returnPeriodThreshold_of_isProper P hright hmeas htop hdens hstar
      ht_pos ht_fin hnondet hprop)

end PropQAndReturnPeriodUnique

/-! ### 4. Counterexample to proper exceedence uniqueness under `V ≪ Leb` (`main.tex:318`) -/

section NonUniquenessCounterexample

/-- Density on `EuclideanSpace ℝ (Fin 1)` equal to `1 / 4` on `(-3, -2) ∪ (-1, 1) ∪ (2, 3)`
in coordinate `v 0` and `0` elsewhere (`main.tex:244, 318`). -/
noncomputable def nonUniqExceedenceDensity (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if v 0 ∈ Set.Ioo (-3 : ℝ) (-2) ∪ Set.Ioo (-1 : ℝ) 1 ∪ Set.Ioo (2 : ℝ) 3 then 1 / 4 else 0

/-- Defining formula for `nonUniqExceedenceDensity`. -/
theorem nonUniqExceedenceDensity_def (v : EuclideanSpace ℝ (Fin 1)) :
    nonUniqExceedenceDensity v =
      if v 0 ∈ Set.Ioo (-3 : ℝ) (-2) ∪ Set.Ioo (-1 : ℝ) 1 ∪ Set.Ioo (2 : ℝ) 3 then 1 / 4 else 0 :=
  (rfl)

/-- Probability measure on `EuclideanSpace ℝ (Fin 1)` with Lebesgue density
`nonUniqExceedenceDensity` (`main.tex:244, 318`). -/
noncomputable def nonUniqExceedenceMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun v ↦ ENNReal.ofReal (nonUniqExceedenceDensity v))

/-- Defining formula for `nonUniqExceedenceMeasure`. -/
theorem nonUniqExceedenceMeasure_def :
    nonUniqExceedenceMeasure =
      volume.withDensity (fun v ↦ ENNReal.ofReal (nonUniqExceedenceDensity v)) := (rfl)

/-- `nonUniqExceedenceMeasure` is absolutely continuous with respect to Lebesgue measure on
`EuclideanSpace ℝ (Fin 1)` (`main.tex:244`). -/
theorem nonUniqExceedenceMeasure_absolutelyContinuous :
    nonUniqExceedenceMeasure ≪ volume :=
  withDensity_absolutelyContinuous volume _

private abbrev nonUniqSet : Set ℝ :=
  Set.Ioo (-3 : ℝ) (-2) ∪ Set.Ioo (-1 : ℝ) 1 ∪ Set.Ioo (2 : ℝ) 3

private lemma measurableSet_nonUniqSet : MeasurableSet nonUniqSet :=
  (measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo

private lemma neg_mem_nonUniqSet {x : ℝ} : -x ∈ nonUniqSet ↔ x ∈ nonUniqSet := by
  simp only [nonUniqSet, Set.mem_union, Set.mem_Ioo]
  constructor <;> rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · right; exact ⟨by linarith, by linarith⟩
  · left; right; exact ⟨by linarith, by linarith⟩
  · left; left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩
  · left; right; exact ⟨by linarith, by linarith⟩
  · left; left; exact ⟨by linarith, by linarith⟩

private lemma volume_nonUniqSet : volume nonUniqSet = 4 := by
  have h12 : Disjoint (Set.Ioo (-3 : ℝ) (-2)) (Set.Ioo (-1 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have h123 : Disjoint (Set.Ioo (-3 : ℝ) (-2) ∪ Set.Ioo (-1 : ℝ) 1) (Set.Ioo (2 : ℝ) 3) :=
    Set.disjoint_left.mpr fun _ h12' h3 ↦ by
      rcases h12' with ⟨_, h1b⟩ | ⟨_, h2b⟩ <;> linarith [h3.1]
  simp only [nonUniqSet]
  rw [measure_union h123 measurableSet_Ioo, measure_union h12 measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
  norm_num

private noncomputable def nonUniqRealDensity : ℝ → ℝ≥0∞ :=
  fun x ↦ ENNReal.ofReal (if x ∈ nonUniqSet then (1 / 4 : ℝ) else 0)

private lemma withDensity_nonUniqRealDensity_apply {A : Set ℝ} (hA : MeasurableSet A) :
    (volume.withDensity nonUniqRealDensity) A =
      ENNReal.ofReal (1 / 4) * volume (A ∩ nonUniqSet) := by
  rw [withDensity_apply _ hA]
  have hf : nonUniqRealDensity = fun x ↦ ENNReal.ofReal (1 / 4) *
      nonUniqSet.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    ext x
    by_cases hx : x ∈ nonUniqSet
    · simp [nonUniqRealDensity, hx]
    · simp [nonUniqRealDensity, hx]
  rw [hf, lintegral_const_mul _ (measurable_const.indicator measurableSet_nonUniqSet)]
  congr 1
  rw [setLIntegral_indicator measurableSet_nonUniqSet, setLIntegral_one, Set.inter_comm]

private lemma map_inner_nonUniqExceedenceMeasure {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    nonUniqExceedenceMeasure.map (fun v ↦ ⟪u, v⟫_ℝ) = volume.withDensity nonUniqRealDensity := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).symm.trans (MeasureTheory.volume_preserving_funUnique _ _)
  have he_apply : ∀ v : EuclideanSpace ℝ (Fin 1), e v = v 0 := fun _ ↦ rfl
  have hmap_zero : nonUniqExceedenceMeasure.map (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) =
      volume.withDensity nonUniqRealDensity := by
    ext A hA
    rw [show (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) = e from funext he_apply,
      Measure.map_apply e.measurable hA, nonUniqExceedenceMeasure_def,
      withDensity_apply _ (e.measurable hA), ← lintegral_indicator (e.measurable hA)]
    have hdens : (fun v : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (nonUniqExceedenceDensity v)) =
        fun v ↦ nonUniqRealDensity (e v) := rfl
    have hcomp : (e ⁻¹' A).indicator (fun v ↦ ENNReal.ofReal (nonUniqExceedenceDensity v)) =
        fun v ↦ A.indicator nonUniqRealDensity (e v) := by
      rw [hdens]
      ext v
      by_cases hv : e v ∈ A
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mem_preimage.mpr hv)]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hv)]
    rw [hcomp, he_mp.lintegral_comp_emb e.measurableEmbedding, lintegral_indicator hA,
      withDensity_apply _ hA]
  have hu0 : u 0 = 1 ∨ u 0 = -1 := by
    have h := EuclideanSpace.real_norm_sq_eq u
    rw [show ‖u‖ = 1 by simpa [Metric.mem_sphere] using hu, one_pow, Fin.sum_univ_one] at h
    exact sq_eq_one_iff.mp h.symm
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪u, v⟫_ℝ = u 0 * v 0 := fun v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  rcases hu0 with h1 | hneg1
  · simpa [h1, hinner] using hmap_zero
  · have hfn : (fun v : EuclideanSpace ℝ (Fin 1) ↦ ⟪u, v⟫_ℝ) =
        Neg.neg ∘ (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) := by
      ext v; simp [hinner v, hneg1]
    have hm0 : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    rw [hfn, ← Measure.map_map measurable_neg hm0, hmap_zero]
    ext A hA
    rw [Measure.map_apply measurable_neg hA,
      withDensity_nonUniqRealDensity_apply (measurable_neg hA),
      withDensity_nonUniqRealDensity_apply hA]
    congr 1
    have hinter : Neg.neg ⁻¹' A ∩ nonUniqSet = Neg.neg ⁻¹' (A ∩ nonUniqSet) := by
      ext x
      exact and_congr_right fun _ ↦ neg_mem_nonUniqSet.symm
    rw [hinter]
    exact (LinearIsometryEquiv.neg ℝ).measurePreserving.measure_preimage
      (hA.inter measurableSet_nonUniqSet).nullMeasurableSet

instance instIsProbabilityMeasureNonUniqExceedenceMeasure :
    IsProbabilityMeasure nonUniqExceedenceMeasure := by
  constructor
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ⟪e0, v⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  calc nonUniqExceedenceMeasure Set.univ
      = (nonUniqExceedenceMeasure.map (fun v ↦ ⟪e0, v⟫_ℝ)) Set.univ := by
        rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    _ = (volume.withDensity nonUniqRealDensity) Set.univ := by
        rw [map_inner_nonUniqExceedenceMeasure he0]
    _ = ENNReal.ofReal (1 / 4) * volume (Set.univ ∩ nonUniqSet) :=
        withDensity_nonUniqRealDensity_apply MeasurableSet.univ
    _ = ENNReal.ofReal (1 / 4) * 4 := by rw [Set.univ_inter, volume_nonUniqSet]
    _ = 1 := by rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num

private lemma nonUniq_prob_Ioi {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (c : ℝ) :
    nonUniqExceedenceMeasure.real {v | c < ⟪u, v⟫_ℝ} =
      (1 / 4 : ℝ) * (volume (Set.Ioi c ∩ nonUniqSet)).toReal := by
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ⟪u, v⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [measureReal_def, show {v : EuclideanSpace ℝ (Fin 1) | c < ⟪u, v⟫_ℝ} =
      (fun v ↦ ⟪u, v⟫_ℝ) ⁻¹' Set.Ioi c from rfl,
    ← Measure.map_apply hm measurableSet_Ioi, map_inner_nonUniqExceedenceMeasure hu,
    withDensity_nonUniqRealDensity_apply measurableSet_Ioi, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)]

private lemma nonUniq_prob_Ioi_eq_quarter_iff {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (c : ℝ) :
    nonUniqExceedenceMeasure.real {v | c < ⟪u, v⟫_ℝ} = 1 / 4 ↔ c ∈ Set.Icc (1 : ℝ) 2 := by
  rw [nonUniq_prob_Ioi hu c]
  have hfin : volume (Set.Ioi c ∩ nonUniqSet) ≠ ⊤ :=
    (measure_mono Set.inter_subset_right |>.trans_lt (by rw [volume_nonUniqSet]; simp)).ne
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · constructor
    · intro heq
      have hvol1 : volume (Set.Ioi c ∩ nonUniqSet) = 1 := by
        have hto : (volume (Set.Ioi c ∩ nonUniqSet)).toReal = 1 := by linarith
        exact (ENNReal.toReal_eq_one_iff _).mp hto
      have hdisj : Disjoint (Set.Ioo (max (-1 : ℝ) c) 1) (Set.Ioo (2 : ℝ) 3) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      have hsub : Set.Ioo (max (-1 : ℝ) c) 1 ∪ Set.Ioo (2 : ℝ) 3 ⊆ Set.Ioi c ∩ nonUniqSet := by
        rintro x (hx | hx)
        · exact ⟨(le_max_right (-1 : ℝ) c).trans_lt hx.1,
            Or.inl (Or.inr ⟨(le_max_left (-1 : ℝ) c).trans_lt hx.1, hx.2⟩)⟩
        · exact ⟨hc1.trans (by linarith [hx.1]), Or.inr hx⟩
      have hge : volume (Set.Ioo (max (-1 : ℝ) c) 1) + volume (Set.Ioo (2 : ℝ) 3) ≤
          volume (Set.Ioi c ∩ nonUniqSet) :=
        (measure_union hdisj measurableSet_Ioo).symm.trans_le (measure_mono hsub)
      rw [Real.volume_Ioo, Real.volume_Ioo, hvol1] at hge
      have hpos : 0 < ENNReal.ofReal (1 - max (-1 : ℝ) c) :=
        ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (by norm_num) hc1))
      norm_num at hge
      have hlt_one : (1 : ℝ≥0∞) < ENNReal.ofReal (1 - max (-1 : ℝ) c) + 1 := by
        simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hpos
      exact absurd hge (not_le_of_gt hlt_one)
    · intro hc; exact absurd hc.1 (not_le_of_gt hc1)
  · have hinter : Set.Ioi (1 : ℝ) ∩ nonUniqSet = Set.Ioo (2 : ℝ) 3 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, nonUniqSet, Set.mem_union, Set.mem_Ioo]
      refine ⟨fun ⟨hx1, hS⟩ ↦ ?_, fun hx ↦ ⟨by linarith [hx.1], Or.inr hx⟩⟩
      rcases hS with (⟨_, ha⟩ | ⟨_, ha⟩) | h
      · linarith
      · linarith
      · exact h
    rw [hinter, Real.volume_Ioo]; norm_num
  · rcases le_or_gt c 2 with hc2 | hc2
    · have hinter : Set.Ioi c ∩ nonUniqSet = Set.Ioo (2 : ℝ) 3 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, nonUniqSet, Set.mem_union, Set.mem_Ioo]
        refine ⟨fun ⟨hxc, hS⟩ ↦ ?_, fun hx ↦ ⟨hc2.trans_lt hx.1, Or.inr hx⟩⟩
        rcases hS with (⟨_, ha⟩ | ⟨_, ha⟩) | h
        · linarith
        · linarith
        · exact h
      rw [hinter, Real.volume_Ioo]; norm_num; exact ⟨hc1.le, hc2⟩
    · have hsub : Set.Ioi c ∩ nonUniqSet ⊆ Set.Ioo c 3 := by
        rintro x ⟨hxc, hS⟩
        rw [Set.mem_Ioi] at hxc
        rcases hS with (⟨_, ha⟩ | ⟨_, ha⟩) | ⟨_, hb⟩
        · linarith
        · linarith
        · exact ⟨hxc, hb⟩
      have hlt : volume (Set.Ioi c ∩ nonUniqSet) < 1 := by
        refine (measure_mono hsub).trans_lt ?_
        rw [Real.volume_Ioo, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
          ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        linarith
      constructor
      · intro heq
        have h1 : (volume (Set.Ioi c ∩ nonUniqSet)).toReal = 1 := by linarith
        exact absurd ((ENNReal.toReal_eq_one_iff _).mp h1) hlt.ne
      · intro hc; exact absurd hc.2 (not_le_of_gt hc2)

private lemma dirSupport_closedBall_zero_fin_one {R : ℝ} (hR : 0 ≤ R)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    dirSupport (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) u = R := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  refine le_antisymm
    ((dirSupport_le_iff ⟨0, Metric.mem_closedBall_self hR⟩ Metric.isBounded_closedBall).mpr
      fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        rw [mem_lowerHalfSpace]
        calc ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
          _ ≤ 1 * R := by rw [hu_norm]; exact mul_le_mul_of_nonneg_left hv zero_le_one
          _ = R := one_mul R) ?_
  have hmem : R • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR, hu_norm, mul_one]
  have hle := le_dirSupport_of_mem (u := u) Metric.isBounded_closedBall hmem
  rwa [real_inner_smul_right, hu_inner, mul_one] at hle

/-- Under `nonUniqExceedenceMeasure`, the directional exceedence threshold at level `1 / 4`
equals `1` in every unit direction `u ∈ S^0`. -/
theorem exceedenceThreshold_nonUniqExceedenceMeasure {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    exceedenceThreshold nonUniqExceedenceMeasure id (1 / 4) u = 1 := by
  rw [exceedenceThreshold_def,
    show {c : ℝ | nonUniqExceedenceMeasure.real {v | c < ⟪u, id v⟫_ℝ} = 1 / 4} =
      Set.Icc (1 : ℝ) 2 from Set.ext fun c ↦ nonUniq_prob_Ioi_eq_quarter_iff hu c]
  exact csInf_Icc (by norm_num)

private lemma nonUniq_proper_closedBall {R : ℝ} (hR1 : 1 ≤ R) (hR2 : R ≤ 2) :
    IsProperExceedenceContour nonUniqExceedenceMeasure id (1 / 4)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) := by
  rw [isProperExceedenceContour_def]
  refine ⟨isCompact_closedBall 0 R, convex_closedBall 0 R, fun u hu ↦ ?_⟩
  rw [dirSupport_closedBall_zero_fin_one (by linarith) hu]
  have hatom : ∀ c : ℝ, nonUniqExceedenceMeasure {v | ⟪u, id v⟫_ℝ = c} = 0 := fun c ↦ by
    have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ⟪u, v⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable
    rw [show {v : EuclideanSpace ℝ (Fin 1) | ⟪u, id v⟫_ℝ = c} =
        (fun v ↦ ⟪u, v⟫_ℝ) ⁻¹' {c} from rfl,
      ← Measure.map_apply hm (measurableSet_singleton c),
      map_inner_nonUniqExceedenceMeasure hu]
    exact measure_singleton c
  rw [show {v : EuclideanSpace ℝ (Fin 1) | id v ∈ upperHalfSpace u R} =
      {v | R ≤ ⟪u, id v⟫_ℝ} from Set.ext fun _ ↦ mem_upperHalfSpace,
    ← measureReal_gt_inner_eq_ge nonUniqExceedenceMeasure u hatom R]
  exact (nonUniq_prob_Ioi_eq_quarter_iff hu R).mpr ⟨hR1, hR2⟩

/-- `Metric.closedBall 0 1` is a proper exceedence contour at level `1 / 4` for
`nonUniqExceedenceMeasure` whose directional support equals `exceedenceThreshold`. -/
theorem isProperExceedenceContour_closedBall_one_nonUniq :
    IsProperExceedenceContour nonUniqExceedenceMeasure id (1 / 4)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  nonUniq_proper_closedBall le_rfl (by norm_num)

/-- `Metric.closedBall 0 2` is also a distinct proper exceedence contour at level `1 / 4` for
`nonUniqExceedenceMeasure` (`main.tex:318`). -/
theorem isProperExceedenceContour_closedBall_two_nonUniq :
    IsProperExceedenceContour nonUniqExceedenceMeasure id (1 / 4)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) :=
  nonUniq_proper_closedBall (by norm_num) le_rfl

/-- Concrete disproof of unguarded proper exceedence contour uniqueness (`main.tex:244, 318`):
there exist a probability measure `P` on `ℝ¹` with `P ≪ volume` and two distinct nonempty compact
convex sets `B₁ ≠ B₂` with nonempty interior that are both proper exceedence contours at level
`p_e = 1 / 4`, even while `dirSupport B₁ u = exceedenceThreshold P id (1 / 4) u` on `S^0`. -/
theorem exists_nonUnique_isProperExceedenceContour_of_absolutelyContinuous :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ P ≪ volume ∧
      ∃ (B₁ B₂ : Set (EuclideanSpace ℝ (Fin 1))),
        B₁.Nonempty ∧ B₂.Nonempty ∧ (interior B₁).Nonempty ∧ (interior B₂).Nonempty ∧
        IsProperExceedenceContour P id (1 / 4) B₁ ∧
        IsProperExceedenceContour P id (1 / 4) B₂ ∧
        (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          dirSupport B₁ u = exceedenceThreshold P id (1 / 4) u) ∧
        B₁ ≠ B₂ := by
  let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let B₂ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  have hne : B₁ ≠ B₂ := by
    intro h
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
    have hx2 : x ∈ B₂ := by
      simp [B₂, x, Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]
    have hx1 : x ∈ B₁ := h ▸ hx2
    simp only [B₁, x, Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)] at hx1
    linarith
  exact ⟨nonUniqExceedenceMeasure, inferInstance, nonUniqExceedenceMeasure_absolutelyContinuous,
    B₁, B₂,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩,
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩,
    isProperExceedenceContour_closedBall_one_nonUniq,
    isProperExceedenceContour_closedBall_two_nonUniq,
    fun u hu ↦ (dirSupport_closedBall_zero_fin_one zero_le_one hu).trans
      (exceedenceThreshold_nonUniqExceedenceMeasure hu).symm,
    hne⟩

end NonUniquenessCounterexample

end Papers.arxiv_2305_09239
