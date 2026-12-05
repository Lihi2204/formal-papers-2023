module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "Prohorov Metric-Based Nonparametric Estimation of the Distribution of Random
   Parameters in Abstract Parabolic Systems with Application to the Transdermal Transport of
   Alcohol", arXiv:2304.11806 (v1), https://arxiv.org/abs/2304.11806. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11806.ProhorovModel
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Existence and Strong Consistency of the Prohorov Least-Squares Estimator

Formalizes Section 3 (`\label{sec:3}`, lines 266–497) of Asserian, Luczak, and Rosen
(`arXiv:2304.11806v1`):
- Measurable existence of the Prohorov-metric nonlinear least-squares estimator
  `\hat{P}_{\bm{n},m}` (Theorem 3.1, `exists_measurable_argmin`).
- Uniform time-grid discretization `t_k^n = (k + 1) T / n` and asymptotic limit functional
  `J_0(P)` under Assumptions **A0–A5** (`asymptoticObjective`).
- Almost-sure pointwise and uniform convergence of the normalized empirical least-squares
  functional `(m n)⁻¹ J_{n,m}(Y; P)` to `J_0(P)` on `LevyProkhorov (ProbabilityMeasure Q)`
  (Theorem 3.2, `\label{thm:consis}`, `uniformGridLoss_tendstoUniformly_ae`).
- Strong consistency `\rho(P_{n,m}, P_0) → 0` almost surely as `n → ∞` (Theorem 3.3,
  `estimator_tendsto_true_ae`).

## Main declarations

* `Papers.«arxiv-2304.11806».uniformTimeGrid` / `uniformTimeGridPoint` / `gridExpectedOutput`:
  Uniform temporal grid `t_k^n = (k + 1) T / n ∈ [0, T]` and evaluated mean model outputs.
* `Papers.«arxiv-2304.11806».asymptoticObjective`: Asymptotic objective `J_0(P)` (`main.tex:309`).
* `Papers.«arxiv-2304.11806».exists_measurable_argmin`: Measurable existence of a global minimizer
  on `LevyProkhorov (ProbabilityMeasure Q)` (Theorem 3.1).
* `Papers.«arxiv-2304.11806».exists_measurable_leastSquares_argmin`: Measurable existence of the
  least-squares estimator `\hat{P}_{\bm{n},m}` for `aggregateLoss` (Theorem 3.1).
* `Papers.«arxiv-2304.11806».uniformGridLoss_tendstoUniformly_ae`: Almost-sure pointwise and
  uniform convergence `(m n)⁻¹ J_{n,m}(Y; P) → J_0(P)` (Theorem 3.2, `\label{thm:consis}`).
* `Papers.«arxiv-2304.11806».estimator_tendsto_true_ae`: Almost-sure convergence of least-squares
  estimators `P_{n,m}` to `P_0` in the Prohorov metric (Theorem 3.3).

## Source correspondence

* Section 3 (`\label{sec:3}`, lines 266–497) of `main.tex`
  (`arXiv:2304.11806v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Function

namespace Papers.arxiv_2304_11806

section Objectives

/-- Uniform time grid coordinate `t_k^n = (k + 1) * (T / n)` for `k : Fin n` (`main.tex:299`). -/
@[expose] def uniformTimeGrid (T : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  ((k.val + 1 : ℕ) : ℝ) * (T / (n : ℝ))

theorem uniformTimeGrid_mem_Icc {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (k : Fin n) :
    uniformTimeGrid T n k ∈ Set.Icc 0 T := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  refine ⟨by unfold uniformTimeGrid; positivity, ?_⟩
  unfold uniformTimeGrid
  have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt
  calc ((k.val + 1 : ℕ) : ℝ) * (T / (n : ℝ))
      ≤ (n : ℝ) * (T / (n : ℝ)) := mul_le_mul_of_nonneg_right hk_le (by positivity)
    _ = T := mul_div_cancel₀ T hn_real.ne'

/-- Uniform time grid point `t_k^n ∈ [0, T]` (`main.tex:299`). -/
@[expose] def uniformTimeGridPoint {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (k : Fin n) : Set.Icc 0 T :=
  ⟨uniformTimeGrid T n k, uniformTimeGrid_mem_Icc hT n k⟩

/-- Model mean output evaluated at the uniform time grid `t_k^n` (`main.tex:299`, `316`). -/
@[expose] def gridExpectedOutput {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} {T : ℝ}
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (hT : 0 ≤ T) (n : ℕ) (i : Fin m) (k : Fin n)
    (P : LevyProkhorov (ProbabilityMeasure Q)) : ℝ :=
  yBar i P (uniformTimeGridPoint hT n k)

@[simp]
theorem gridExpectedOutput_apply {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} {T : ℝ}
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (hT : 0 ≤ T) (n : ℕ) (i : Fin m) (k : Fin n)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    gridExpectedOutput yBar hT n i k P = yBar i P (uniformTimeGridPoint hT n k) := rfl

/-- Asymptotic limit objective `J_0(P)` (`main.tex:309`):
`J_0(P) = σ^2 + m⁻¹ ∑_{i=1}^m ∫_0^T (\bar{y}_i(t; P_0) - \bar{y}_i(t; P))^2 dμ(t)`. -/
@[expose] def asymptoticObjective {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} {T : ℝ} (μ : Measure (Set.Icc 0 T)) (σ : ℝ)
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (P₀ P : LevyProkhorov (ProbabilityMeasure Q)) : ℝ :=
  σ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ t : Set.Icc 0 T, (yBar i P₀ t - yBar i P t) ^ 2 ∂μ

@[simp]
theorem asymptoticObjective_apply {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} {T : ℝ} (μ : Measure (Set.Icc 0 T)) (σ : ℝ)
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (P₀ P : LevyProkhorov (ProbabilityMeasure Q)) :
    asymptoticObjective μ σ yBar P₀ P =
      σ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ t : Set.Icc 0 T, (yBar i P₀ t - yBar i P t) ^ 2 ∂μ :=
  rfl

theorem asymptoticObjective_self {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {m : ℕ} {T : ℝ} (μ : Measure (Set.Icc 0 T)) (σ : ℝ)
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (P₀ : LevyProkhorov (ProbabilityMeasure Q)) :
    asymptoticObjective μ σ yBar P₀ P₀ = σ ^ 2 := by
  simp

end Objectives

section MeasurableExistence

private lemma exists_dense_seq_levyProkhorov {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [SeparableSpace Q] [Nonempty Q] :
    ∃ PSeq : ℕ → LevyProkhorov (ProbabilityMeasure Q), DenseRange PSeq := by
  obtain ⟨qSeq, hq⟩ := TopologicalSpace.exists_dense_seq Q
  have hsep : SeparableSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
    ⟨rationalDiracMeasures qSeq, countable_rationalDiracMeasures qSeq,
      dense_rationalDiracMeasures hq⟩
  have hne : Nonempty (LevyProkhorov (ProbabilityMeasure Q)) := ⟨diracProb (Classical.arbitrary Q)⟩
  exact TopologicalSpace.exists_dense_seq _

private lemma sInf_eq_iInf_of_dense {α : Type*} [MetricSpace α]
    {f : α → ℝ} (hf : Continuous f) (_hne : Nonempty α)
    (hbdd : BddBelow (range f)) {s : ℕ → α} (hs : DenseRange s) :
    sInf (range f) = ⨅ r : ℕ, f (s r) := by
  apply le_antisymm
  · exact le_ciInf fun r ↦ csInf_le hbdd ⟨s r, rfl⟩
  · refine le_csInf (range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    have happrox : ∀ n : ℕ, ∃ r : ℕ, dist x (s r) < 1 / ((n : ℝ) + 1) := fun n ↦
      Metric.denseRange_iff.mp hs x (1 / ((n : ℝ) + 1)) (by positivity)
    choose r hr using happrox
    have htend_s : Tendsto (fun n ↦ s (r n)) atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact lt_of_lt_of_le (hr n) (hle.trans hN.le)
    have hlim : Tendsto (fun n ↦ f (s (r n))) atTop (𝓝 (f x)) :=
      hf.continuousAt.tendsto.comp htend_s
    refine ge_of_tendsto' hlim fun n ↦ ?_
    exact ciInf_le (hbdd.mono (range_comp_subset_range s f)) (r n)

private def prefixBall {α : Type*} [MetricSpace α] (PSeq : ℕ → α) :
    ∀ k : ℕ, (Fin k → ℕ) → Set α :=
  fun k tup ↦ ⋂ j : Fin k, Metric.closedBall (PSeq (tup j)) ((1 / 2 : ℝ) ^ (j.val + 1))

private lemma prefixBall_isCompact {α : Type*} [MetricSpace α] [CompactSpace α]
    (PSeq : ℕ → α) (k : ℕ) (tup : Fin k → ℕ) : IsCompact (prefixBall PSeq k tup) :=
  (isClosed_iInter fun _ ↦ Metric.isClosed_closedBall).isCompact

private def goodTupleSet {Y α : Type*} [MetricSpace α] (PSeq : ℕ → α) (F : Y → α → ℝ)
    (k : ℕ) (tup : Fin k → ℕ) : Set Y :=
  {yData | (prefixBall PSeq k tup).Nonempty ∧
    sInf (F yData '' prefixBall PSeq k tup) = sInf (range (F yData))}

private lemma measurableSet_goodTupleSet {Y α : Type*} [MeasurableSpace Y] [MetricSpace α]
    [SeparableSpace α] (PSeq : ℕ → α) {F : Y → α → ℝ}
    (hF_meas : ∀ P, Measurable (fun yData : Y ↦ F yData P))
    (hF_cont : ∀ yData : Y, Continuous (F yData))
    (hF_bdd : ∀ yData : Y, BddBelow (range (F yData)))
    (hv_meas : Measurable (fun yData : Y ↦ sInf (range (F yData))))
    (k : ℕ) (tup : Fin k → ℕ) : MeasurableSet (goodTupleSet PSeq F k tup) := by
  by_cases hne : (prefixBall PSeq k tup).Nonempty
  · let _ : Nonempty (prefixBall PSeq k tup) := hne.to_subtype
    obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq (prefixBall PSeq k tup)
    have h_inf_eq : ∀ yData : Y,
        sInf (F yData '' prefixBall PSeq k tup) = ⨅ r : ℕ, F yData (s r) := by
      intro yData
      have himg : F yData '' prefixBall PSeq k tup =
          range (F yData ∘ Subtype.val : prefixBall PSeq k tup → ℝ) := by
        ext z; simp
      rw [himg]
      exact sInf_eq_iInf_of_dense ((hF_cont yData).comp continuous_subtype_val) hne.to_subtype
        (himg ▸ (hF_bdd yData).mono (image_subset_range _ _)) hs_dense
    have hset_eq : goodTupleSet PSeq F k tup =
        {yData | (⨅ r : ℕ, F yData (s r)) = sInf (range (F yData))} := by
      ext yData
      simp [goodTupleSet, hne, h_inf_eq yData]
    rw [hset_eq]
    exact measurableSet_eq_fun (Measurable.iInf fun r ↦ hF_meas (s r)) hv_meas
  · have hset_eq : goodTupleSet PSeq F k tup = ∅ := by
      ext yData
      simp [goodTupleSet, hne]
    rw [hset_eq]
    exact MeasurableSet.empty

private lemma goodTupleSet_step {Y α : Type*} [MetricSpace α] [CompactSpace α]
    {PSeq : ℕ → α} (hPSeq : DenseRange PSeq) {F : Y → α → ℝ}
    (hF_cont : ∀ yData : Y, Continuous (F yData))
    (hF_bdd : ∀ yData : Y, BddBelow (range (F yData)))
    (k : ℕ) (tup : Fin k → ℕ) (yData : Y) (hy : yData ∈ goodTupleSet PSeq F k tup) :
    ∃ r : ℕ, yData ∈ goodTupleSet PSeq F (k + 1) (Fin.snoc tup r) := by
  rcases hy with ⟨hne, hinf⟩
  obtain ⟨P_min, hP_mem, hP_min⟩ :=
    (prefixBall_isCompact PSeq k tup).exists_isMinOn hne (hF_cont yData).continuousOn
  have hFP_min : F yData P_min = sInf (range (F yData)) := by
    rw [← hinf]
    refine le_antisymm ?_ (csInf_le ((hF_bdd yData).mono (image_subset_range _ _))
      (mem_image_of_mem _ hP_mem))
    exact le_csInf (hne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hP_min hP)
  obtain ⟨r, hr⟩ :=
    Metric.denseRange_iff.mp hPSeq P_min ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  have hP_mem' : P_min ∈ prefixBall PSeq (k + 1) (Fin.snoc tup r) := by
    simp only [prefixBall, mem_iInter] at hP_mem ⊢
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last, Metric.mem_closedBall]
      exact hr.le
    · intro j'
      simpa [Fin.snoc_castSucc] using hP_mem j'
  refine ⟨r, ⟨P_min, hP_mem'⟩, le_antisymm ?_ ?_⟩
  · rw [← hFP_min]
    exact csInf_le ((hF_bdd yData).mono (image_subset_range _ _)) (mem_image_of_mem _ hP_mem')
  · refine le_csInf ⟨F yData P_min, mem_image_of_mem _ hP_mem'⟩ ?_
    rintro _ ⟨P, _, rfl⟩
    exact csInf_le (hF_bdd yData) ⟨P, rfl⟩

private def goodTupleSeq {Y α : Type*} [MetricSpace α] [CompactSpace α]
    {PSeq : ℕ → α} (hPSeq : DenseRange PSeq) {F : Y → α → ℝ}
    (hF_cont : ∀ yData : Y, Continuous (F yData))
    (hF_bdd : ∀ yData : Y, BddBelow (range (F yData))) [Nonempty α]
    (yData : Y) : ∀ k : ℕ, {tup : Fin k → ℕ // yData ∈ goodTupleSet PSeq F k tup}
  | 0 => ⟨Fin.elim0, by
      have huniv : prefixBall PSeq 0 Fin.elim0 = univ := by ext P; simp [prefixBall]
      exact ⟨by rw [huniv]; exact univ_nonempty, by rw [huniv, image_univ]⟩⟩
  | k + 1 =>
    let prev := goodTupleSeq hPSeq hF_cont hF_bdd yData k
    let _ : DecidablePred (fun r : ℕ ↦ yData ∈ goodTupleSet PSeq F (k + 1) (Fin.snoc prev.1 r)) :=
      Classical.decPred _
    let h := goodTupleSet_step hPSeq hF_cont hF_bdd k prev.1 yData prev.2
    ⟨Fin.snoc prev.1 (Nat.find h), Nat.find_spec h⟩

private lemma measurable_goodTupleSeq {Y α : Type*} [MeasurableSpace Y] [MetricSpace α]
    [CompactSpace α] [SeparableSpace α] [Nonempty α]
    {PSeq : ℕ → α} (hPSeq : DenseRange PSeq) {F : Y → α → ℝ}
    (hF_meas : ∀ P, Measurable (fun yData : Y ↦ F yData P))
    (hF_cont : ∀ yData : Y, Continuous (F yData))
    (hF_bdd : ∀ yData : Y, BddBelow (range (F yData)))
    (hv_meas : Measurable (fun yData : Y ↦ sInf (range (F yData)))) (k : ℕ) :
    Measurable (fun yData : Y ↦ (goodTupleSeq hPSeq hF_cont hF_bdd yData k).1) := by
  classical
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine measurable_to_countable' fun tup ↦ ?_
    have hpre : {yData : Y | (goodTupleSeq hPSeq hF_cont hF_bdd yData (k + 1)).1 = tup} =
        {yData : Y | (goodTupleSeq hPSeq hF_cont hF_bdd yData k).1 = Fin.init tup} ∩
          goodTupleSet PSeq F (k + 1) tup ∩
          ⋂ m' < tup (Fin.last k), (goodTupleSet PSeq F (k + 1) (Fin.snoc (Fin.init tup) m'))ᶜ := by
      ext yData
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
      set prev := (goodTupleSeq hPSeq hF_cont hF_bdd yData k)
      set h := goodTupleSet_step hPSeq hF_cont hF_bdd k prev.1 yData prev.2
      constructor
      · intro heq
        have hinit : prev.1 = Fin.init tup := by
          have h1 := congrArg Fin.init heq
          simpa [goodTupleSeq, prev, Fin.init_snoc] using h1
        have hlast : Nat.find h = tup (Fin.last k) := by
          have h1 := congrFun heq (Fin.last k)
          simpa [goodTupleSeq, prev, h] using h1
        have hmem : yData ∈ goodTupleSet PSeq F (k + 1) tup :=
          heq ▸ (goodTupleSeq hPSeq hF_cont hF_bdd yData (k + 1)).2
        refine ⟨⟨hinit, hmem⟩, fun m' hm' hnot ↦ ?_⟩
        rw [← hinit] at hnot
        rw [← hlast] at hm'
        exact Nat.find_min h hm' hnot
      · rintro ⟨⟨hinit, hmem⟩, hmin⟩
        have hsnoc : Fin.snoc prev.1 (tup (Fin.last k)) = tup := by rw [hinit, Fin.snoc_init_self]
        have hfind : Nat.find h = tup (Fin.last k) := by
          apply le_antisymm
          · exact Nat.find_le (by rwa [hsnoc])
          · by_contra hlt
            push Not at hlt
            exact hmin _ hlt (hinit ▸ Nat.find_spec h)
        change Fin.snoc prev.1 (Nat.find h) = tup
        rw [hfind, hsnoc]
    change MeasurableSet {yData : Y | (goodTupleSeq hPSeq hF_cont hF_bdd yData (k + 1)).1 = tup}
    rw [hpre]
    have hg := measurableSet_goodTupleSet PSeq hF_meas hF_cont hF_bdd hv_meas (k + 1)
    exact ((ih (measurableSet_singleton _)).inter (hg tup)).inter
      (MeasurableSet.iInter fun m' ↦ MeasurableSet.iInter fun _ ↦ (hg _).compl)

private lemma goodTupleSeq_compat {Y α : Type*} [MetricSpace α] [CompactSpace α]
    {PSeq : ℕ → α} (hPSeq : DenseRange PSeq) {F : Y → α → ℝ}
    (hF_cont : ∀ yData : Y, Continuous (F yData))
    (hF_bdd : ∀ yData : Y, BddBelow (range (F yData))) [Nonempty α]
    (yData : Y) (k j : ℕ) (hj : j < k + 1) :
    (goodTupleSeq hPSeq hF_cont hF_bdd yData (k + 1)).1 ⟨j, hj⟩ =
      (goodTupleSeq hPSeq hF_cont hF_bdd yData (j + 1)).1 (Fin.last j) := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    rfl
  | succ k ih =>
    by_cases htop : j = k + 1
    · subst htop
      rfl
    · have hjk : j < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) htop
      have hcast : (⟨j, hj⟩ : Fin (k + 2)) = Fin.castSucc ⟨j, hjk⟩ := rfl
      rw [hcast]
      have h1 : (goodTupleSeq hPSeq hF_cont hF_bdd yData (k + 2)).1 (Fin.castSucc ⟨j, hjk⟩) =
          (goodTupleSeq hPSeq hF_cont hF_bdd yData (k + 1)).1 ⟨j, hjk⟩ := by
        dsimp only [goodTupleSeq]
        exact Fin.snoc_castSucc _ _ ⟨j, hjk⟩
      exact h1.trans (ih hjk)

/-- **Theorem 3.1 (`main.tex:271-287`)**: For a compact separable metric space `(Q, d)` and
Carathéodory subject objectives `J_{n_i}(y_i; P)` measurable in `y_i` for each `P` and continuous
in `P` for each `y_i`, there exists a Borel-measurable selection
`\hat{P}_{\bm{n},m} : \prod_{i=1}^m \mathbb{R}^{n_i} → \mathcal{P}(Q)` attaining the global
minimum of `J_{\bm{n},m}(y; P) = ∑_{i=1}^m J_{n_i}(y_i; P)`. -/
theorem exists_measurable_argmin {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [CompactSpace Q] [SeparableSpace Q] [Nonempty Q]
    {m : ℕ} {n : Fin m → ℕ}
    (J : ∀ i : Fin m, (Fin (n i) → ℝ) → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (hmeas : ∀ i P, Measurable (fun yᵢ ↦ J i yᵢ P))
    (hcont : ∀ i yᵢ, Continuous (fun P ↦ J i yᵢ P)) :
    ∃ P_hat : (∀ i : Fin m, Fin (n i) → ℝ) → LevyProkhorov (ProbabilityMeasure Q),
      @Measurable _ _ _ (borel (LevyProkhorov (ProbabilityMeasure Q))) P_hat ∧
        ∀ yData,
          (∑ i : Fin m, J i (yData i) (P_hat yData)) =
            sInf (Set.range (fun P ↦ ∑ i : Fin m, J i (yData i) P)) := by
  let _ : MeasurableSpace (LevyProkhorov (ProbabilityMeasure Q)) := borel _
  have hBorel : BorelSpace (LevyProkhorov (ProbabilityMeasure Q)) := ⟨rfl⟩
  have hComp : CompactSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
    (compactSpace_iff_compactSpace_levyProkhorov (Q := Q)).mp inferInstance
  have hNe : Nonempty (LevyProkhorov (ProbabilityMeasure Q)) := ⟨diracProb (Classical.arbitrary Q)⟩
  obtain ⟨PSeq, hPSeq⟩ := exists_dense_seq_levyProkhorov (Q := Q)
  have hSep : SeparableSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
    ⟨range PSeq, countable_range PSeq, hPSeq⟩
  let Y := ∀ i : Fin m, Fin (n i) → ℝ
  let F : Y → LevyProkhorov (ProbabilityMeasure Q) → ℝ := fun yData P ↦
    ∑ i : Fin m, J i (yData i) P
  have hF_meas : ∀ P, Measurable (fun yData : Y ↦ F yData P) := fun P ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (hmeas i P).comp (measurable_pi_apply i)
  have hF_cont : ∀ yData : Y, Continuous (F yData) := fun yData ↦
    continuous_finsetSum Finset.univ fun i _ ↦ hcont i (yData i)
  have hF_bdd : ∀ yData : Y, BddBelow (range (F yData)) := fun yData ↦
    (isCompact_range (hF_cont yData)).bddBelow
  have hv_meas : Measurable (fun yData : Y ↦ sInf (range (F yData))) := by
    have : (fun yData : Y ↦ sInf (range (F yData))) = fun yData ↦ ⨅ r : ℕ, F yData (PSeq r) :=
      funext fun yData ↦ sInf_eq_iInf_of_dense (hF_cont yData) hNe (hF_bdd yData) hPSeq
    rw [this]
    exact Measurable.iInf fun r ↦ hF_meas (PSeq r)
  let seq := goodTupleSeq hPSeq hF_cont hF_bdd
  let rChoice : ℕ → Y → ℕ := fun k yData ↦ (seq yData (k + 1)).1 (Fin.last k)
  have hrChoice_meas : ∀ k : ℕ, Measurable (rChoice k) := fun k ↦
    (measurable_pi_apply (Fin.last k)).comp
      (measurable_goodTupleSeq hPSeq hF_meas hF_cont hF_bdd hv_meas (k + 1))
  have hcauchy : ∀ yData : Y, CauchySeq (fun k ↦ PSeq (rChoice k yData)) := by
    intro yData
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    obtain ⟨Pk, hPk⟩ := (seq yData (k + 1)).2.1
    obtain ⟨Pl, hPl⟩ := (seq yData (l + 1)).2.1
    simp only [prefixBall, mem_iInter, Metric.mem_closedBall] at hPk hPl
    have hPk_N : dist Pk (PSeq (rChoice N yData)) ≤ (1 / 2 : ℝ) ^ (N + 1) := by
      dsimp only [rChoice, seq]
      rw [← goodTupleSeq_compat hPSeq hF_cont hF_bdd yData k N (Nat.lt_succ_of_le hk)]
      exact hPk ⟨N, Nat.lt_succ_of_le hk⟩
    have hPk_k : dist Pk (PSeq (rChoice k yData)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      simpa [rChoice, seq] using hPk (Fin.last k)
    have hPl_N : dist Pl (PSeq (rChoice N yData)) ≤ (1 / 2 : ℝ) ^ (N + 1) := by
      dsimp only [rChoice, seq]
      rw [← goodTupleSeq_compat hPSeq hF_cont hF_bdd yData l N (Nat.lt_succ_of_le hl)]
      exact hPl ⟨N, Nat.lt_succ_of_le hl⟩
    have hPl_l : dist Pl (PSeq (rChoice l yData)) ≤ (1 / 2 : ℝ) ^ (l + 1) := by
      simpa [rChoice, seq] using hPl (Fin.last l)
    have hpow_k : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hk 1)
    have hpow_l : (1 / 2 : ℝ) ^ (l + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hl 1)
    rw [dist_comm] at hPk_k hPl_N
    linarith [dist_triangle (PSeq (rChoice k yData)) Pk (PSeq (rChoice N yData)),
      dist_triangle (PSeq (rChoice k yData)) (PSeq (rChoice N yData)) Pl,
      dist_triangle (PSeq (rChoice k yData)) Pl (PSeq (rChoice l yData)),
      show (4 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) = 2 * (1 / 2 : ℝ) ^ N by ring]
  let P_hat : Y → LevyProkhorov (ProbabilityMeasure Q) := fun yData ↦
    limUnder atTop (fun k ↦ PSeq (rChoice k yData))
  have hP_tendsto : ∀ yData : Y,
      Tendsto (fun k ↦ PSeq (rChoice k yData)) atTop (𝓝 (P_hat yData)) := fun yData ↦ by
    obtain ⟨P_lim, hP_lim⟩ := cauchySeq_tendsto_of_complete (hcauchy yData)
    simpa [P_hat, hP_lim.limUnder_eq] using hP_lim
  refine ⟨P_hat, measurable_of_tendsto_metrizable
    (fun k ↦ measurable_from_top.comp (hrChoice_meas k)) (tendsto_pi_nhds.mpr hP_tendsto), ?_⟩
  intro yData
  have hmin_k : ∀ k : ℕ, ∃ Pk ∈ prefixBall PSeq (k + 1) (seq yData (k + 1)).1,
      F yData Pk = sInf (range (F yData)) := fun k ↦ by
    obtain ⟨Pk, hPk_mem, hPk_min⟩ :=
      (prefixBall_isCompact PSeq (k + 1) (seq yData (k + 1)).1).exists_isMinOn
        (seq yData (k + 1)).2.1 (hF_cont yData).continuousOn
    refine ⟨Pk, hPk_mem, ?_⟩
    rw [← (seq yData (k + 1)).2.2]
    refine le_antisymm ?_ (csInf_le ((hF_bdd yData).mono (image_subset_range _ _))
      (mem_image_of_mem _ hPk_mem))
    exact le_csInf ((seq yData (k + 1)).2.1.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hPk_min hP)
  choose Pk hPk_mem hPk_val using hmin_k
  have hPk_tendsto : Tendsto Pk atTop (𝓝 (P_hat yData)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hP_tendsto yData) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hdist_ball : dist (Pk k) (PSeq (rChoice k yData)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      simpa [Metric.mem_closedBall] using mem_iInter.mp (hPk_mem k) (Fin.last k)
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ N₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (le_trans (le_max_right N₁ N₂) (le_trans hk (Nat.le_succ k)))
    linarith [dist_triangle (Pk k) (PSeq (rChoice k yData)) (P_hat yData),
      hN₁ k (le_trans (le_max_left _ _) hk)]
  have hF_lim : Tendsto (fun k ↦ F yData (Pk k)) atTop (𝓝 (F yData (P_hat yData))) :=
    (hF_cont yData).continuousAt.tendsto.comp hPk_tendsto
  have hF_const : (fun k ↦ F yData (Pk k)) = fun _ ↦ sInf (range (F yData)) := funext hPk_val
  rw [hF_const] at hF_lim
  exact tendsto_nhds_unique hF_lim tendsto_const_nhds

/-- Least-squares specialization of Theorem 3.1 (`main.tex:271-287`): when `yBar i k` is continuous
in `P` for every `i` and `k`, there exists a Borel-measurable minimizer `\hat{P}_{\bm{n},m}` of
`aggregateLoss yData yBar`. -/
theorem exists_measurable_leastSquares_argmin {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [CompactSpace Q] [SeparableSpace Q] [Nonempty Q]
    {m : ℕ} {n : Fin m → ℕ}
    (yBar : ∀ i : Fin m, Fin (n i) → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (hyBar_cont : ∀ i k, Continuous (yBar i k)) :
    ∃ P_hat : (∀ i : Fin m, Fin (n i) → ℝ) → LevyProkhorov (ProbabilityMeasure Q),
      @Measurable _ _ _ (borel (LevyProkhorov (ProbabilityMeasure Q))) P_hat ∧
        ∀ yData,
          aggregateLoss yData yBar (P_hat yData) =
            sInf (Set.range (aggregateLoss yData yBar)) := by
  have h := exists_measurable_argmin
    (fun i yᵢ P ↦ subjectLoss yᵢ (yBar i) P)
    (fun i P ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).sub measurable_const).pow_const 2)
    (fun i yᵢ ↦ continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_const.sub (hyBar_cont i k)).pow 2)
  simpa only [← aggregateLoss_apply] using h

end MeasurableExistence

section StrongConsistency

private lemma ae_tendsto_double_avg_of_slln {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    {m : ℕ} (hm : 0 < m) (X : Fin m → ℕ → Ω → ℝ)
    (hX_int : Integrable (X ⟨0, hm⟩ 0) P_Ω)
    (hindep : Pairwise ((· ⟂ᵢ[P_Ω] ·) on Function.uncurry X))
    (hident : ∀ i k, IdentDistrib (X i k) (X ⟨0, hm⟩ 0) P_Ω P_Ω) :
    ∀ᵐ ω ∂P_Ω, Tendsto
      (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, X i k.val ω)
      atTop (𝓝 (∫ x, X ⟨0, hm⟩ 0 x ∂P_Ω)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h_each : ∀ i : Fin m, ∀ᵐ ω ∂P_Ω, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X i k ω)
      atTop (𝓝 (∫ x, X ⟨0, hm⟩ 0 x ∂P_Ω)) := fun i ↦ by
    have hid_i := hident i 0
    have hslln := ProbabilityTheory.strong_law_ae_real (fun k ω ↦ X i k ω)
      (hid_i.integrable_iff.2 hX_int)
      (fun k₁ k₂ hne ↦ hindep (show (i, k₁) ≠ (i, k₂) by simp [hne]))
      (fun k ↦ (hident i k).trans hid_i.symm)
    rw [hid_i.integral_eq] at hslln
    simpa [div_eq_inv_mul] using hslln
  filter_upwards [ae_all_iff.2 h_each] with ω hω
  have hrew : (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, X i k.val ω) =
      fun n : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X i k ω) := by
    ext n; rw [mul_inv, mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      congrArg _ (Fin.sum_univ_eq_sum_range (fun k ↦ X i k ω) n)
  rw [hrew]
  have hlim_eq : (m : ℝ)⁻¹ * ∑ _i : Fin m, ∫ x, X ⟨0, hm⟩ 0 x ∂P_Ω =
      ∫ x, X ⟨0, hm⟩ 0 x ∂P_Ω := by simp [hm_pos.ne']
  rw [← hlim_eq]
  exact (tendsto_finsetSum Finset.univ fun i _ ↦ hω i).const_mul _

private lemma integrable_weighted_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    {n : ℕ} (c : Fin n → ℝ) (X : ℕ → Ω → ℝ) (hX_lp : MemLp (X 0) 2 P_Ω)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P_Ω P_Ω) :
    Integrable (fun ω ↦ (∑ k : Fin n, c k * X k.val ω) ^ 2) P_Ω := by
  have hlp_k : ∀ k, MemLp (X k) 2 P_Ω := fun k ↦ (hident k).memLp_iff.2 hX_lp
  have hexpand : (fun ω ↦ (∑ k : Fin n, c k * X k.val ω) ^ 2) =
      fun ω ↦ ∑ k : Fin n, ∑ l : Fin n, (c k * X k.val ω) * (c l * X l.val ω) := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hexpand]
  exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    ((hlp_k k.val).const_mul (c k)).integrable_mul ((hlp_k l.val).const_mul (c l))

private lemma second_moment_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    [IsProbabilityMeasure P_Ω] {n : ℕ} (c : Fin n → ℝ) {M : ℝ}
    (hc : ∀ k, |c k| ≤ M) (X : ℕ → Ω → ℝ) (hX_lp : MemLp (X 0) 2 P_Ω)
    (hX_mean : ∫ ω, X 0 ω ∂P_Ω = 0) (hindep : Pairwise ((· ⟂ᵢ[P_Ω] ·) on X))
    (hident : ∀ k, IdentDistrib (X k) (X 0) P_Ω P_Ω) :
    ∫ ω, (∑ k : Fin n, c k * X k.val ω) ^ 2 ∂P_Ω ≤
      (n : ℝ) * M ^ 2 * ∫ ω, (X 0 ω) ^ 2 ∂P_Ω := by
  have hint_k : ∀ k, Integrable (X k) P_Ω := fun k ↦
    (hident k).integrable_iff.2 (hX_lp.integrable one_le_two)
  have hmean_k : ∀ k, ∫ ω, X k ω ∂P_Ω = 0 := fun k ↦ (hident k).integral_eq.trans hX_mean
  have hsq_k : ∀ k, ∫ ω, (X k ω) ^ 2 ∂P_Ω = ∫ ω, (X 0 ω) ^ 2 ∂P_Ω := fun k ↦
    ((hident k).comp (measurable_id.pow_const 2)).integral_eq
  have hlp_k : ∀ k, MemLp (X k) 2 P_Ω := fun k ↦ (hident k).memLp_iff.2 hX_lp
  have hpair_int : ∀ k l : Fin n,
      Integrable (fun ω ↦ (c k * X k.val ω) * (c l * X l.val ω)) P_Ω := fun k l ↦
    ((hlp_k k.val).const_mul (c k)).integrable_mul ((hlp_k l.val).const_mul (c l))
  have hexpand : (fun ω ↦ (∑ k : Fin n, c k * X k.val ω) ^ 2) =
      fun ω ↦ ∑ k : Fin n, ∑ l : Fin n, (c k * X k.val ω) * (c l * X l.val ω) := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hexpand, integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hpair_int k l)]
  have hdiag : ∀ k : Fin n,
      ∫ ω, ∑ l : Fin n, (c k * X k.val ω) * (c l * X l.val ω) ∂P_Ω =
        (c k) ^ 2 * ∫ ω, (X 0 ω) ^ 2 ∂P_Ω := fun k ↦ by
    rw [integral_finsetSum _ (fun l _ ↦ hpair_int k l), Finset.sum_eq_single k]
    · have heq : (fun ω ↦ (c k * X k.val ω) * (c k * X k.val ω)) =
          fun ω ↦ (c k) ^ 2 * (X k.val ω) ^ 2 := by ext ω; ring
      rw [heq, integral_const_mul, hsq_k k.val]
    · intro l _ hlk
      have hind_kl : (fun ω ↦ c k * X k.val ω) ⟂ᵢ[P_Ω] (fun ω ↦ c l * X l.val ω) :=
        (hindep (Fin.val_injective.ne hlk.symm)).comp
          (measurable_const_mul (c k)) (measurable_const_mul (c l))
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind_kl
        (hint_k k.val |>.aestronglyMeasurable.const_mul _)
        (hint_k l.val |>.aestronglyMeasurable.const_mul _)]
      simp [integral_const_mul, hmean_k]
    · intro hk_not; exact absurd (Finset.mem_univ k) hk_not
  simp_rw [hdiag]
  have hv_nn : 0 ≤ ∫ ω, (X 0 ω) ^ 2 ∂P_Ω := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∑ k : Fin n, (c k) ^ 2 * ∫ ω, (X 0 ω) ^ 2 ∂P_Ω
      ≤ ∑ _k : Fin n, M ^ 2 * ∫ ω, (X 0 ω) ^ 2 ∂P_Ω := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ hv_nn
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc k) 2
    _ = (n : ℝ) * M ^ 2 * ∫ ω, (X 0 ω) ^ 2 ∂P_Ω := by simp [mul_assoc]

private lemma ae_tendsto_zero_of_summable_sq {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    (U : ℕ → Ω → ℝ) (hU_meas : ∀ r, AEMeasurable (U r) P_Ω)
    (hU_int_sq : ∀ r, Integrable (fun ω ↦ (U r ω) ^ 2) P_Ω)
    (hsum_int : Summable (fun r : ℕ ↦ ∫ ω, (U r ω) ^ 2 ∂P_Ω)) :
    ∀ᵐ ω ∂P_Ω, Tendsto (fun r ↦ U r ω) atTop (𝓝 0) := by
  have hlint_finite : ∫⁻ ω, ∑' r : ℕ, ENNReal.ofReal ((U r ω) ^ 2) ∂P_Ω ≠ ⊤ := by
    rw [lintegral_tsum (fun r ↦ (hU_meas r).pow_const 2 |>.ennreal_ofReal)]
    simp_rw [fun r ↦ (ofReal_integral_eq_lintegral_ofReal (hU_int_sq r)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_int]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top'
    (AEMeasurable.tsum fun r ↦ (hU_meas r).pow_const 2 |>.ennreal_ofReal)
    hlint_finite] with ω hω
  have hsq_sum : Summable (fun r : ℕ ↦ (U r ω) ^ 2) := by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hω.ne
  have hsq_zero : Tendsto (fun r ↦ (U r ω) ^ 2) atTop (𝓝 0) := hsq_sum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at hsq_zero ⊢
  have hnorm_sq : (fun r ↦ ‖(U r ω) ^ 2‖) = fun r ↦ (U r ω) ^ 2 := by
    ext r; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm_sq] at hsq_zero
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
    (Continuous.tendsto Real.continuous_sqrt 0).comp hsq_zero

private lemma tendsto_triangular_subseq_ae {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    [IsProbabilityMeasure P_Ω] {T : ℝ} (hT : 0 < T) (f : C(Set.Icc 0 T, ℝ))
    (X : ℕ → Ω → ℝ) (hX_lp : MemLp (X 0) 2 P_Ω) (hX_mean : ∫ ω, X 0 ω ∂P_Ω = 0)
    (hindep : Pairwise ((· ⟂ᵢ[P_Ω] ·) on X)) (hident : ∀ k, IdentDistrib (X k) (X 0) P_Ω P_Ω) :
    ∀ᵐ ω ∂P_Ω, Tendsto
      (fun r : ℕ ↦ (((r + 1) ^ 2 : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin ((r + 1) ^ 2), f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k) * X k.val ω)
      atTop (𝓝 0) := by
  let v := ∫ ω, (X 0 ω) ^ 2 ∂P_Ω
  refine ae_tendsto_zero_of_summable_sq
    (fun r ω ↦ (((r + 1) ^ 2 : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin ((r + 1) ^ 2), f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k) * X k.val ω)
    (fun r ↦ (Finset.aemeasurable_fun_sum Finset.univ fun (k : Fin ((r + 1) ^ 2)) _ ↦
      (hident k.val).aemeasurable_fst.const_mul _).const_mul _)
    (fun r ↦ by
      have hint := (integrable_weighted_sum_sq
        (fun k : Fin ((r + 1) ^ 2) ↦ f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k))
        X hX_lp hident).const_mul (((((r + 1) ^ 2 : ℕ) : ℝ)⁻¹) ^ 2)
      simpa only [mul_pow] using hint) ?_
  have hsum_inv : Summable (fun r : ℕ ↦ 1 / ((r + 1 : ℝ) ^ 2)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun r ↦ ?_) (hsum_inv.mul_left (‖f‖ ^ 2 * v))
  have hm_pos : (0 : ℝ) < (((r + 1) ^ 2 : ℕ) : ℝ) := by positivity
  have heq : ∫ ω, ((((r + 1) ^ 2 : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin ((r + 1) ^ 2),
          f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k) * X k.val ω) ^ 2 ∂P_Ω =
      (((((r + 1) ^ 2 : ℕ) : ℝ)⁻¹) ^ 2) *
        ∫ ω, (∑ k : Fin ((r + 1) ^ 2),
          f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k) * X k.val ω) ^ 2 ∂P_Ω := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [mul_pow])
  rw [heq]
  have hmom := second_moment_weighted_sum_le
    (fun k : Fin ((r + 1) ^ 2) ↦ f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k))
    (fun k ↦ f.norm_coe_le_norm _) X hX_lp hX_mean hindep hident
  calc (((((r + 1) ^ 2 : ℕ) : ℝ)⁻¹) ^ 2) *
        ∫ ω, (∑ k : Fin ((r + 1) ^ 2),
          f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k) * X k.val ω) ^ 2 ∂P_Ω
      ≤ (((((r + 1) ^ 2 : ℕ) : ℝ)⁻¹) ^ 2) * ((((r + 1) ^ 2 : ℕ) : ℝ) * ‖f‖ ^ 2 * v) :=
        mul_le_mul_of_nonneg_left hmom (sq_nonneg _)
    _ = (‖f‖ ^ 2 * v) * (1 / ((r + 1 : ℝ) ^ 2)) := by push_cast; field_simp [hm_pos.ne']

private lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add_left (abs_add_le a b) _)

private lemma tendsto_grid_shift_zero (T : ℝ) :
    Tendsto (fun r : ℕ ↦ T * ((2 * (r : ℝ) + 3) / ((r + 2 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
  have heq : (fun r : ℕ ↦ (2 * (r : ℝ) + 3) / ((r + 2 : ℕ) : ℝ) ^ 2) =
      fun r : ℕ ↦ 2 * ((r : ℝ) + 2)⁻¹ - ((r : ℝ) + 2)⁻¹ ^ 2 := by
    ext r
    have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp [hr2]; ring
  have hinv : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun r : ℕ ↦ (2 * (r : ℝ) + 3) / ((r + 2 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    rw [heq]; simpa using (hinv.const_mul 2).sub (hinv.pow 2)
  simpa using h1.const_mul T

private lemma tendsto_sq_ratio_one :
    Tendsto (fun r : ℕ ↦ ((r + 2 : ℕ) : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
  have heq : (fun r : ℕ ↦ ((r + 2 : ℕ) : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2) =
      fun r : ℕ ↦ (1 + ((r : ℝ) + 1)⁻¹) ^ 2 := by
    ext r
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hr1]; ring
  have hinv : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  rw [heq]
  have hbase : Tendsto (fun r : ℕ ↦ (1 : ℝ) + ((r : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  simpa using hbase.pow 2

private lemma uniformTimeGridPoint_dist_le {T : ℝ} (hT : 0 < T) {r k n : ℕ}
    (hk : k < (r + 1) ^ 2) (hn_ge : (r + 1) ^ 2 ≤ n) (hn_lt : n < (r + 2) ^ 2) :
    dist (uniformTimeGridPoint hT.le n ⟨k, lt_of_lt_of_le hk hn_ge⟩)
      (uniformTimeGridPoint hT.le ((r + 1) ^ 2) ⟨k, hk⟩) ≤
      T * ((2 * (r : ℝ) + 3) / ((r + 2 : ℕ) : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (((r + 1) ^ 2 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by positivity) hn_ge)
  have hm_le_n : (((r + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn_ge
  have hn_le_r2 : (n : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn_lt.le
  have hk_le_m : ((k + 1 : ℕ) : ℝ) ≤ (((r + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk
  have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) ^ 2 := by positivity
  rw [Subtype.dist_eq, Real.dist_eq]
  dsimp [uniformTimeGridPoint, uniformTimeGrid]
  have hsub_eq : ((k + 1 : ℕ) : ℝ) * (T / (n : ℝ)) -
      ((k + 1 : ℕ) : ℝ) * (T / (((r + 1) ^ 2 : ℕ) : ℝ)) =
      -(((k + 1 : ℕ) : ℝ) * T *
        (((n : ℝ) - (((r + 1) ^ 2 : ℕ) : ℝ)) / ((((r + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ)))) := by
    field_simp [hn_pos.ne', hm_pos.ne']; ring
  rw [hsub_eq, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)), abs_of_pos hT,
    abs_of_nonneg (div_nonneg (sub_nonneg.2 hm_le_n) (mul_nonneg hm_pos.le hn_pos.le))]
  calc ((k + 1 : ℕ) : ℝ) * T *
        (((n : ℝ) - (((r + 1) ^ 2 : ℕ) : ℝ)) / ((((r + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ)))
      ≤ (((r + 1) ^ 2 : ℕ) : ℝ) * T *
        (((n : ℝ) - (((r + 1) ^ 2 : ℕ) : ℝ)) / ((((r + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ))) := by
          gcongr
    _ = T * (((n : ℝ) - (((r + 1) ^ 2 : ℕ) : ℝ)) / (n : ℝ)) := by
          field_simp [hm_pos.ne', hn_pos.ne']
    _ ≤ T * ((((r + 2 : ℕ) : ℝ) ^ 2 - (((r + 1) ^ 2 : ℕ) : ℝ)) / ((r + 2 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hn_pos hr2_pos).2 ?_) hT.le
          have hmul : (((r + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ) ≤
              (((r + 1) ^ 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hn_le_r2 hm_pos.le
          push_cast at hmul ⊢; linarith
    _ = T * ((2 * (r : ℝ) + 3) / ((r + 2 : ℕ) : ℝ) ^ 2) := by
          congr 2; push_cast; ring

private def gridCoeff {T : ℝ} (hT : 0 < T) (f : C(Set.Icc 0 T, ℝ)) (n k : ℕ) : ℝ :=
  if hk : k < n then f (uniformTimeGridPoint hT.le n ⟨k, hk⟩) else 0

private lemma gridCoeff_of_lt {T : ℝ} (hT : 0 < T) (f : C(Set.Icc 0 T, ℝ)) {n k : ℕ} (hk : k < n) :
    gridCoeff hT f n k = f (uniformTimeGridPoint hT.le n ⟨k, hk⟩) := by
  simp [gridCoeff, hk]

private lemma triangular_weighted_decomp {T : ℝ} (hT : 0 < T) (f : C(Set.Icc 0 T, ℝ))
    (x : ℕ → ℝ) {m n : ℕ} (hm_pos : 0 < m) (hm_le_n : m ≤ n) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k) * x k.val =
      ((m : ℝ) / (n : ℝ)) *
        ((m : ℝ)⁻¹ * ∑ k : Fin m, f (uniformTimeGridPoint hT.le m k) * x k.val) +
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (gridCoeff hT f n k - gridCoeff hT f m k) * x k +
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, gridCoeff hT f n k * x k := by
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hlhs : ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k) * x k.val =
      ∑ k ∈ Finset.range n, gridCoeff hT f n k * x k := by
    have h1 : ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k) * x k.val =
        ∑ k : Fin n, gridCoeff hT f n k.val * x k.val :=
      Finset.sum_congr rfl fun k _ ↦ by rw [gridCoeff_of_lt hT f k.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ gridCoeff hT f n k * x k)]
  have hrhs_U : ((m : ℝ) / (n : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ k : Fin m, f (uniformTimeGridPoint hT.le m k) * x k.val) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, gridCoeff hT f m k * x k := by
    have hU_eq : (m : ℝ)⁻¹ * ∑ k : Fin m, f (uniformTimeGridPoint hT.le m k) * x k.val =
        (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, gridCoeff hT f m k * x k := by
      congr 1
      have h1 : ∑ k : Fin m, f (uniformTimeGridPoint hT.le m k) * x k.val =
          ∑ k : Fin m, gridCoeff hT f m k.val * x k.val :=
        Finset.sum_congr rfl fun k _ ↦ by rw [gridCoeff_of_lt hT f k.isLt]
      rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ gridCoeff hT f m k * x k)]
    rw [hU_eq]
    calc ((m : ℝ) / (n : ℝ)) * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, gridCoeff hT f m k * x k)
        = ((m : ℝ) * (m : ℝ)⁻¹) *
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, gridCoeff hT f m k * x k) := by ring
      _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, gridCoeff hT f m k * x k := by
          rw [mul_inv_cancel₀ hm_real_pos.ne', one_mul]
  rw [hlhs, ← Finset.sum_range_add_sum_Ico (fun k ↦ gridCoeff hT f n k * x k) hm_le_n,
    mul_add, hrhs_U]
  have hdiff : ∑ k ∈ Finset.range m, gridCoeff hT f n k * x k =
      (∑ k ∈ Finset.range m, gridCoeff hT f m k * x k) +
        ∑ k ∈ Finset.range m, (gridCoeff hT f n k - gridCoeff hT f m k) * x k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff, mul_add]

private lemma tendsto_triangular_weighted_of_subseq {T : ℝ} (hT : 0 < T)
    (f : C(Set.Icc 0 T, ℝ)) (x : ℕ → ℝ) {L0 : ℝ} (hL0 : 0 ≤ L0)
    (hU : Tendsto (fun r : ℕ ↦ (((r + 1) ^ 2 : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin ((r + 1) ^ 2), f (uniformTimeGridPoint hT.le ((r + 1) ^ 2) k) * x k.val)
      atTop (𝓝 0))
    (hx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |x k|) atTop (𝓝 L0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k) * x k.val)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L := L0 + 1
  have hL_pos : 0 < L := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / (4 * L)) (by positivity)
  let rOf : ℕ → ℕ := fun n ↦ Nat.sqrt n - 1
  have hr_tendsto : Tendsto rOf atTop atTop := tendsto_atTop_atTop.2 fun R ↦
    ⟨(R + 1) ^ 2, fun n hn ↦ by
      have hsq : R + 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa [sq] using hn)
      dsimp [rOf]; omega⟩
  have hm_tendsto : Tendsto (fun n ↦ (rOf n + 1) ^ 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ by
      obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 hr_tendsto N
      exact ⟨R, fun n hn ↦ by have := hR n hn; nlinarith⟩
  have hsq2_tendsto : Tendsto (fun n ↦ (rOf n + 2) ^ 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ by
      obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 hr_tendsto N
      exact ⟨R, fun n hn ↦ by have := hR n hn; nlinarith⟩
  have htail_tendsto : Tendsto
      (fun n ↦ (‖f‖ + 1) *
        ((((rOf n + 2 : ℕ) : ℝ) ^ 2 / ((rOf n + 1 : ℕ) : ℝ) ^ 2) *
          (((rOf n + 2) ^ 2 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((rOf n + 2) ^ 2), |x k|) -
          (((rOf n + 1) ^ 2 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((rOf n + 1) ^ 2), |x k|)))
      atTop (𝓝 0) := by
    have hsub := ((tendsto_sq_ratio_one.comp hr_tendsto).mul (hx.comp hsq2_tendsto)).sub
      (hx.comp hm_tendsto)
    simp only [one_mul, sub_self] at hsub
    simpa using hsub.const_mul (‖f‖ + 1)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hU.comp hr_tendsto) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hx.comp hm_tendsto) 1 zero_lt_one
  obtain ⟨N₄, hN₄⟩ :=
    Metric.tendsto_atTop.mp ((tendsto_grid_shift_zero T).comp hr_tendsto) δ hδ_pos
  obtain ⟨N₅, hN₅⟩ := Metric.tendsto_atTop.mp htail_tendsto (ε / 4) (by positivity)
  refine ⟨max 1 (max N₁ (max N₂ (max N₄ N₅))), fun n hn ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  rcases hn with ⟨hn1, hnN₁, hnN₂, hnN₄, hnN₅⟩
  let r := rOf n
  let m := (r + 1) ^ 2
  have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn1)
  have hm_pos_nat : 0 < m := by positivity
  have hm_le_n : m ≤ n := by
    have hsub_add : r + 1 = Nat.sqrt n := Nat.sub_add_cancel hsqrt_pos
    dsimp [m]; rw [hsub_add, sq]; exact Nat.sqrt_le n
  have hn_lt_succ : n < (r + 2) ^ 2 := by
    have h1 := Nat.lt_succ_sqrt n
    have h2 : Nat.sqrt n + 1 = r + 2 := by dsimp [r, rOf]; omega
    rw [sq, ← h2]; exact h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hn1)
  have hm_le_n_real : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hm_le_n
  rw [Real.dist_eq, sub_zero, triangular_weighted_decomp hT f x hm_pos_nat hm_le_n]
  have htermA' : |((m : ℝ) / (n : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ k : Fin m, f (uniformTimeGridPoint hT.le m k) * x k.val)| < ε / 4 := by
    have hU_lt : |(m : ℝ)⁻¹ *
        ∑ k : Fin m, f (uniformTimeGridPoint hT.le m k) * x k.val| < ε / 4 := by
      simpa [Real.dist_eq, r, m] using hN₁ n hnN₁
    rw [abs_mul, abs_of_pos (div_pos hm_pos hn_pos)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one hn_pos).2 hm_le_n_real)).trans_lt hU_lt
  have havgM_lt : (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, |x k| < L := by
    have h1 := hN₂ n hnN₂
    dsimp only [Function.comp_def] at h1
    rw [Real.dist_eq, abs_lt] at h1
    change -1 < (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, |x k| - L0 ∧
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, |x k| - L0 < 1 at h1
    dsimp [L]; linarith [h1.2]
  have htermB : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
      (gridCoeff hT f n k - gridCoeff hT f m k) * x k| < ε / 4 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hn_pos)]
    have hshift_lt : T * ((2 * (r : ℝ) + 3) / ((r + 2 : ℕ) : ℝ) ^ 2) < δ := by
      have h1 := hN₄ n hnN₄
      dsimp only [Function.comp_def] at h1
      change dist (T * ((2 * (r : ℝ) + 3) / ((r + 2 : ℕ) : ℝ) ^ 2)) 0 < δ at h1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hc_diff : ∀ k ∈ Finset.range m,
        |gridCoeff hT f n k - gridCoeff hT f m k| < ε / (4 * L) := fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.1 hk
      have hkn : k < n := lt_of_lt_of_le hkm hm_le_n
      rw [gridCoeff_of_lt hT f hkn, gridCoeff_of_lt hT f hkm]
      exact hδ ((uniformTimeGridPoint_dist_le hT hkm hm_le_n hn_lt_succ).trans_lt hshift_lt)
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range m, (gridCoeff hT f n k - gridCoeff hT f m k) * x k|
        ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, |(gridCoeff hT f n k - gridCoeff hT f m k) * x k| :=
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hn_pos.le)).trans
            (mul_le_mul_of_nonneg_right (inv_anti₀ hm_pos hm_le_n_real)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (ε / (4 * L)) * |x k| := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k hk ↦ ?_) (inv_nonneg.2 hm_pos.le)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_diff k hk).le (abs_nonneg _)
      _ = (ε / (4 * L)) * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, |x k|) := by
          rw [← Finset.mul_sum]; ring
      _ < (ε / (4 * L)) * L := mul_lt_mul_of_pos_left havgM_lt (by positivity)
      _ = ε / 4 := by field_simp [hL_pos.ne']
  have htermC : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, gridCoeff hT f n k * x k| < ε / 4 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hn_pos)]
    have hcN_le : ∀ k ∈ Finset.Ico m n, |gridCoeff hT f n k| ≤ ‖f‖ + 1 := fun k hk ↦ by
      have hkn : k < n := (Finset.mem_Ico.1 hk).2
      rw [gridCoeff_of_lt hT f hkn, ← Real.norm_eq_abs]
      linarith [f.norm_coe_le_norm (uniformTimeGridPoint hT.le n ⟨k, hkn⟩)]
    have hIco_le : ∑ k ∈ Finset.Ico m n, |x k| ≤
        (∑ k ∈ Finset.range ((r + 2) ^ 2), |x k|) - ∑ k ∈ Finset.range m, |x k| := by
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ |x k|) (le_trans hm_le_n hn_lt_succ.le),
        add_sub_cancel_left]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hn_lt_succ.le)
        fun _ _ _ ↦ abs_nonneg _
    have htail_nn : 0 ≤ (‖f‖ + 1) * ((m : ℝ)⁻¹ *
        ((∑ k ∈ Finset.range ((r + 2) ^ 2), |x k|) - ∑ k ∈ Finset.range m, |x k|)) :=
      mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 hm_pos.le) (sub_nonneg.2
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_trans hm_le_n hn_lt_succ.le))
          fun _ _ _ ↦ abs_nonneg _)))
    have htail_lt : (‖f‖ + 1) * ((m : ℝ)⁻¹ *
        ((∑ k ∈ Finset.range ((r + 2) ^ 2), |x k|) - ∑ k ∈ Finset.range m, |x k|)) < ε / 4 := by
      have h1 := hN₅ n hnN₅
      have hrew_id : (((rOf n + 2 : ℕ) : ℝ) ^ 2 / ((rOf n + 1 : ℕ) : ℝ) ^ 2) *
            (((rOf n + 2) ^ 2 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((rOf n + 2) ^ 2), |x k|) -
            (((rOf n + 1) ^ 2 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((rOf n + 1) ^ 2), |x k|) =
          (m : ℝ)⁻¹ * ((∑ k ∈ Finset.range ((r + 2) ^ 2), |x k|) -
            ∑ k ∈ Finset.range m, |x k|) := by
        have hr2_ne : (((r + 2 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
        have hm_eq : (m : ℝ) = ((r + 1 : ℕ) : ℝ) ^ 2 := by dsimp [m]; push_cast; rfl
        change (((r + 2 : ℕ) : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2) *
            (((r + 2) ^ 2 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((r + 2) ^ 2), |x k|) -
            (((r + 1) ^ 2 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((r + 1) ^ 2), |x k|) = _
        rw [hm_eq]; push_cast; field_simp [hr2_ne, show ((r : ℝ) + 1) ^ 2 ≠ 0 by positivity]
        rfl
      rwa [hrew_id, Real.dist_eq, sub_zero, abs_of_nonneg htail_nn] at h1
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.Ico m n, gridCoeff hT f n k * x k|
        ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, |gridCoeff hT f n k * x k| :=
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hn_pos.le)).trans
            (mul_le_mul_of_nonneg_right (inv_anti₀ hm_pos hm_le_n_real)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, (‖f‖ + 1) * |x k| := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k hk ↦ ?_) (inv_nonneg.2 hm_pos.le)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcN_le k hk) (abs_nonneg _)
      _ ≤ (‖f‖ + 1) * ((m : ℝ)⁻¹ * ((∑ k ∈ Finset.range ((r + 2) ^ 2), |x k|) -
            ∑ k ∈ Finset.range m, |x k|)) := by
          rw [← Finset.mul_sum, show (m : ℝ)⁻¹ * ((‖f‖ + 1) * ∑ k ∈ Finset.Ico m n, |x k|) =
            (‖f‖ + 1) * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, |x k|) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hIco_le (inv_nonneg.2 hm_pos.le)) (by positivity)
      _ < ε / 4 := htail_lt
  linarith [abs_add_three
    (((m : ℝ) / (n : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ k : Fin m, f (uniformTimeGridPoint hT.le m k) * x k.val))
    ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (gridCoeff hT f n k - gridCoeff hT f m k) * x k)
    ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, gridCoeff hT f n k * x k)]

private lemma tendsto_triangular_weighted_ae {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    [IsProbabilityMeasure P_Ω] {T : ℝ} (hT : 0 < T) (f : C(Set.Icc 0 T, ℝ))
    (X : ℕ → Ω → ℝ) (hX_lp : MemLp (X 0) 2 P_Ω) (hX_mean : ∫ ω, X 0 ω ∂P_Ω = 0)
    (hindep : Pairwise ((· ⟂ᵢ[P_Ω] ·) on X)) (hident : ∀ k, IdentDistrib (X k) (X 0) P_Ω P_Ω) :
    ∀ᵐ ω ∂P_Ω, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k) * X k.val ω)
      atTop (𝓝 0) := by
  have hint_abs0 : Integrable (fun ω ↦ |X 0 ω|) P_Ω := (hX_lp.integrable one_le_two).abs
  have hU_ae := tendsto_triangular_subseq_ae hT f X hX_lp hX_mean hindep hident
  have hX_abs_ae : ∀ᵐ ω ∂P_Ω, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |X k ω|)
      atTop (𝓝 (∫ x, |X 0 x| ∂P_Ω)) := by
    simpa [Real.norm_eq_abs, div_eq_inv_mul] using
      ProbabilityTheory.strong_law_ae_real (fun k ω ↦ |X k ω|) hint_abs0
        (hindep.mono fun _ _ h ↦ h.comp measurable_norm measurable_norm)
        (fun k ↦ (hident k).comp measurable_norm)
  filter_upwards [hU_ae, hX_abs_ae] with ω hU_ω hX_ω
  exact tendsto_triangular_weighted_of_subseq hT f (fun k ↦ X k ω)
    (integral_nonneg fun _ ↦ abs_nonneg _) hU_ω hX_ω

private lemma tendstoUniformly_of_equicontinuous_dense {α : Type*} [MetricSpace α]
    [CompactSpace α] {D : Set α} (hD : Dense D) {F : ℕ → α → ℝ} {f : α → ℝ}
    (hF_eq : Equicontinuous F) (hf_cont : Continuous f)
    (hpt : ∀ x ∈ D, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    TendstoUniformly F f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hcover : ∀ x : α, ∃ δ > 0, ∀ y, dist y x < δ →
      (∀ n, dist (F n y) (F n x) < ε / 5) ∧ dist (f y) (f x) < ε / 5 := fun x ↦ by
    obtain ⟨δ₁, hδ₁, hF₁⟩ := Metric.equicontinuousAt_iff.mp (hF_eq x) (ε / 5) (by positivity)
    obtain ⟨δ₂, hδ₂, hf₂⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 5) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ⟨fun n ↦ ?_, ?_⟩⟩
    · rw [dist_comm]
      exact hF₁ y (hy.trans_le (min_le_left _ _)) n
    · exact hf₂ (hy.trans_le (min_le_right _ _))
  choose δ hδ_pos hδ_prop using hcover
  have hd_exists : ∀ x : α, ∃ d ∈ D, dist d x < δ x := fun x ↦ by
    obtain ⟨d, hd_mem, hd_dist⟩ := hD.exists_dist_lt x (hδ_pos x)
    exact ⟨d, hd_mem, by simpa [dist_comm] using hd_dist⟩
  choose d hd_mem hd_dist using hd_exists
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x : α ↦ Metric.ball x (δ x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ_pos x)⟩)
  have hfin_tendsto : ∀ᶠ n in atTop, ∀ x ∈ S, dist (f (d x)) (F n (d x)) < ε / 5 := by
    rw [Finset.eventually_all]
    intro x _
    refine ((hpt (d x) (hd_mem x)).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 5))).mono fun n hn ↦ ?_
    simpa [Metric.mem_ball, dist_comm] using hn
  refine hfin_tendsto.mono fun n hn y ↦ ?_
  have hy_mem : y ∈ ⋃ x ∈ S, Metric.ball x (δ x) := hS_cover (mem_univ y)
  simp only [mem_iUnion, Metric.mem_ball] at hy_mem
  rcases hy_mem with ⟨x, hxS, hyx⟩
  have h1 : dist (f y) (f x) < ε / 5 := (hδ_prop x y hyx).2
  have h2 : dist (f x) (f (d x)) < ε / 5 := by
    rw [dist_comm]; exact (hδ_prop x (d x) (hd_dist x)).2
  have h3 : dist (f (d x)) (F n (d x)) < ε / 5 := hn x hxS
  have h4 : dist (F n (d x)) (F n x) < ε / 5 := (hδ_prop x (d x) (hd_dist x)).1 n
  have h5 : dist (F n x) (F n y) < ε / 5 := by
    rw [dist_comm]; exact (hδ_prop x y hyx).1 n
  calc dist (f y) (F n y)
      ≤ dist (f y) (f x) + dist (f x) (f (d x)) + dist (f (d x)) (F n (d x)) +
          dist (F n (d x)) (F n x) + dist (F n x) (F n y) := by
        linarith [dist_triangle (f y) (f x) (f (d x)), dist_triangle (f y) (f (d x)) (F n (d x)),
          dist_triangle (f y) (F n (d x)) (F n x), dist_triangle (f y) (F n x) (F n y)]
    _ < ε / 5 + ε / 5 + ε / 5 + ε / 5 + ε / 5 := by linarith
    _ = ε := by ring

private lemma continuous_asymptoticObjective {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [CompactSpace Q] {m : ℕ} {T : ℝ} (hT : 0 < T)
    (μ : Measure (Set.Icc 0 T)) (σ : ℝ)
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (P₀ : LevyProkhorov (ProbabilityMeasure Q))
    (hA4 : ∀ f : C(Set.Icc 0 T, ℝ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k))
        atTop (𝓝 (∫ t : Set.Icc 0 T, f t ∂μ))) :
    Continuous (asymptoticObjective μ σ yBar P₀) := by
  have hComp : CompactSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
    (compactSpace_iff_compactSpace_levyProkhorov (Q := Q)).mp inferInstance
  have hμ_fin : IsFiniteMeasure μ := by
    have hlim := hA4 1
    have hconst1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hn)
      simp [hn_pos.ne']
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at hlim
    have hint_eq : μ.real univ = 1 := tendsto_nhds_unique hlim hconst1
    have hint_1 : Integrable (fun _ : Set.Icc 0 T ↦ (1 : ℝ)) μ :=
      Integrable.of_integral_ne_zero (by
        change ∫ _ : Set.Icc 0 T, (1 : ℝ) ∂μ ≠ 0; simp [hint_eq])
    rcases integrable_const_iff.1 hint_1 with h0 | hfin
    · norm_num at h0
    · exact hfin
  let M_y : ℝ := 1 + ∑ i : Fin m,
    sSup (range (fun P' : LevyProkhorov (ProbabilityMeasure Q) ↦ ‖yBar i P'‖))
  have hMy_bound : ∀ (i : Fin m) (P' : LevyProkhorov (ProbabilityMeasure Q)) (t : Set.Icc 0 T),
      |yBar i P' t| ≤ M_y := fun i P' t ↦ by
    have hbdd : ∀ j : Fin m, BddAbove
        (range (fun P'' : LevyProkhorov (ProbabilityMeasure Q) ↦ ‖yBar j P''‖)) := fun j ↦
      (isCompact_range (continuous_norm.comp (yBar j).continuous)).bddAbove
    calc |yBar i P' t| ≤ ‖yBar i P'‖ := (yBar i P').norm_coe_le_norm t
      _ ≤ sSup (range (fun P'' ↦ ‖yBar i P''‖)) := le_csSup (hbdd i) ⟨P', rfl⟩
      _ ≤ ∑ j : Fin m, sSup (range (fun P'' ↦ ‖yBar j P''‖)) :=
          Finset.single_le_sum (fun j _ ↦
            (norm_nonneg (yBar j P₀)).trans (le_csSup (hbdd j) ⟨P₀, rfl⟩)) (Finset.mem_univ i)
      _ ≤ M_y := by dsimp [M_y]; linarith
  refine continuous_const.add (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_))
  refine continuous_of_dominated
    (fun P ↦ (((yBar i P₀ - yBar i P) ^ 2).continuous.aestronglyMeasurable))
    (fun P ↦ Filter.Eventually.of_forall fun t ↦ ?_)
    (integrable_const ((2 * M_y) ^ 2))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · have ht1 : |yBar i P₀ t - yBar i P t| ≤ 2 * M_y := by
      have := abs_sub_le (yBar i P₀ t) 0 (yBar i P t)
      have h1 := hMy_bound i P₀ t
      have h2 := hMy_bound i P t
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ht1 2)
  · exact (continuous_const.sub ((yBar i).continuous.eval_const t)).pow 2

/-- **Theorem 3.2 (`\label{thm:consis}`, `main.tex:313-454`)**: Under Assumptions **A0–A5**
(`m > 0`, i.i.d. zero-mean finite-variance observation errors `e_{k,i}`, compact separable
parameter space `(Q, d)`, continuous forward model `\bar{y}_i \in C(\mathcal{P}(Q), C([0, T]))`,
and weak convergence `n⁻¹ ∑_{k=1}^n f(t_k^n) → ∫_0^T f(t) dμ(t)`), there exists a measurable
event `A : Set Ω` with `P_Ω A = 1` such that for every `ω ∈ A`, the normalized empirical
least-squares objective `(m n)⁻¹ J_{n,m}(Y(ω); P)` converges both pointwise and uniformly on
`\mathcal{P}(Q)` to `J_0(P)` as `n → ∞`. -/
theorem uniformGridLoss_tendstoUniformly_ae {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [CompactSpace Q] [SeparableSpace Q] [Nonempty Q]
    {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {m : ℕ} (hm : 0 < m) {T : ℝ} (hT : 0 < T)
    (μ : Measure (Set.Icc 0 T)) (σ : ℝ)
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (P₀ : LevyProkhorov (ProbabilityMeasure Q))
    (e : Fin m → ℕ → Ω → ℝ)
    (he_lp : MemLp (e ⟨0, hm⟩ 0) 2 P_Ω)
    (he_mean : ∫ ω, e ⟨0, hm⟩ 0 ω ∂P_Ω = 0)
    (he_var : ∫ ω, (e ⟨0, hm⟩ 0 ω) ^ 2 ∂P_Ω = σ ^ 2)
    (hindep : Pairwise ((· ⟂ᵢ[P_Ω] ·) on Function.uncurry e))
    (hident : ∀ i k, IdentDistrib (e i k) (e ⟨0, hm⟩ 0) P_Ω P_Ω)
    (hA4 : ∀ f : C(Set.Icc 0 T, ℝ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k))
        atTop (𝓝 (∫ t : Set.Icc 0 T, f t ∂μ))) :
    ∃ A : Set Ω, MeasurableSet A ∧ P_Ω A = 1 ∧
      ∀ ω ∈ A,
        (∀ P : LevyProkhorov (ProbabilityMeasure Q),
          Tendsto (fun n : ℕ ↦
            ((m : ℝ) * (n : ℝ))⁻¹ *
              uniformGridLoss
                (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
                (gridExpectedOutput yBar hT.le n) P)
            atTop (𝓝 (asymptoticObjective μ σ yBar P₀ P))) ∧
        TendstoUniformly (fun (n : ℕ) (P : LevyProkhorov (ProbabilityMeasure Q)) ↦
          ((m : ℝ) * (n : ℝ))⁻¹ *
            uniformGridLoss
              (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
              (gridExpectedOutput yBar hT.le n) P)
          (asymptoticObjective μ σ yBar P₀) atTop := by
  have hComp : CompactSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
    (compactSpace_iff_compactSpace_levyProkhorov (Q := Q)).mp inferInstance
  have hNe : Nonempty (LevyProkhorov (ProbabilityMeasure Q)) := ⟨P₀⟩
  obtain ⟨qSeq, hqSeq⟩ := TopologicalSpace.exists_dense_seq Q
  let D := rationalDiracMeasures qSeq
  have hD_count : D.Countable := countable_rationalDiracMeasures qSeq
  have hD_dense : Dense D := dense_rationalDiracMeasures hqSeq
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hint_sq0 : Integrable (fun ω ↦ (e ⟨0, hm⟩ 0 ω) ^ 2) P_Ω := he_lp.integrable_sq
  have hint_abs0 : Integrable (fun ω ↦ |e ⟨0, hm⟩ 0 ω|) P_Ω := (he_lp.integrable one_le_two).abs
  let μ_abs := ∫ x, |e ⟨0, hm⟩ 0 x| ∂P_Ω
  have he_sq_ae : ∀ᵐ ω ∂P_Ω, Tendsto
      (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, (e i k.val ω) ^ 2)
      atTop (𝓝 (σ ^ 2)) := by
    simpa [he_var] using ae_tendsto_double_avg_of_slln hm (fun i k ω ↦ (e i k ω) ^ 2) hint_sq0
      (fun p q hpq ↦ (hindep hpq).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
      (fun i k ↦ (hident i k).comp (measurable_id.pow_const 2))
  have he_abs_ae : ∀ᵐ ω ∂P_Ω, Tendsto
      (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω|)
      atTop (𝓝 μ_abs) := by
    simpa [μ_abs] using ae_tendsto_double_avg_of_slln hm (fun i k ω ↦ |e i k ω|) hint_abs0
      (fun p q hpq ↦ (hindep hpq).comp measurable_norm measurable_norm)
      (fun i k ↦ (hident i k).comp measurable_norm)
  have he_cross_D_ae : ∀ᵐ ω ∂P_Ω, ∀ P ∈ D, Tendsto
      (fun n : ℕ ↦ 2 * (((m : ℝ) * (n : ℝ))⁻¹ *
        ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
            e i k.val ω))
      atTop (𝓝 0) := by
    rw [ae_ball_iff hD_count]
    intro P _
    have h_each : ∀ i : Fin m, ∀ᵐ ω ∂P_Ω, Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n,
          (yBar i P₀ - yBar i P) (uniformTimeGridPoint hT.le n k) * e i k.val ω)
        atTop (𝓝 0) := fun i ↦ by
      have hid_i : IdentDistrib (e i 0) (e ⟨0, hm⟩ 0) P_Ω P_Ω := hident i 0
      exact tendsto_triangular_weighted_ae hT (yBar i P₀ - yBar i P) (e i)
        (hid_i.memLp_iff.2 he_lp) (hid_i.integral_eq.trans he_mean)
        (fun k₁ k₂ hne ↦ hindep (show (i, k₁) ≠ (i, k₂) by simp [hne]))
        (fun k ↦ (hident i k).trans hid_i.symm)
    filter_upwards [ae_all_iff.2 h_each] with ω hω
    have hrew : (fun n : ℕ ↦ 2 * (((m : ℝ) * (n : ℝ))⁻¹ *
        ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
            e i k.val ω)) =
        fun n : ℕ ↦ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ((n : ℝ)⁻¹ * ∑ k : Fin n,
          (yBar i P₀ - yBar i P) (uniformTimeGridPoint hT.le n k) * e i k.val ω)) := by
      ext n; simp only [gridExpectedOutput_apply, ContinuousMap.sub_apply]
      rw [mul_inv, mul_assoc, Finset.mul_sum]
    rw [hrew]
    simpa using ((tendsto_finsetSum Finset.univ fun i _ ↦ hω i).const_mul (m : ℝ)⁻¹).const_mul 2
  let GoodOmega : Ω → Prop := fun ω ↦
    Tendsto (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, (e i k.val ω) ^ 2)
      atTop (𝓝 (σ ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω|)
      atTop (𝓝 μ_abs) ∧
    ∀ P ∈ D, Tendsto
      (fun n : ℕ ↦ 2 * (((m : ℝ) * (n : ℝ))⁻¹ *
        ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
            e i k.val ω))
      atTop (𝓝 0)
  have hfull_ae : ∀ᵐ ω ∂P_Ω, GoodOmega ω := by
    filter_upwards [he_sq_ae, he_abs_ae, he_cross_D_ae] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N_null, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfull_ae
  refine ⟨N_nullᶜ, hN_meas.compl, ?_, ?_⟩
  · simp [prob_compl_eq_one_sub hN_meas, hN_zero]
  intro ω hωA
  have hω : GoodOmega ω := by by_contra hnot; exact hωA (hN_sub hnot)
  rcases hω with ⟨hω_sq, hω_abs, hω_D⟩
  have hquad_lim : ∀ P : LevyProkhorov (ProbabilityMeasure Q),
      Tendsto (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
        (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) ^ 2)
        atTop (𝓝 ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ t : Set.Icc 0 T, (yBar i P₀ t - yBar i P t) ^ 2 ∂μ)) := by
    intro P
    have hrew : (fun n : ℕ ↦ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
        (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) ^ 2) =
        fun n : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ((yBar i P₀ - yBar i P) ^ 2) (uniformTimeGridPoint hT.le n k)) := by
      ext n
      simp only [gridExpectedOutput_apply, ContinuousMap.pow_apply, ContinuousMap.sub_apply]
      rw [mul_inv, mul_assoc, Finset.mul_sum]
    rw [hrew]
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ ?_).const_mul (m : ℝ)⁻¹
    exact hA4 ((yBar i P₀ - yBar i P) ^ 2)
  let F_emp : ℕ → LevyProkhorov (ProbabilityMeasure Q) → ℝ := fun n P ↦
    ((m : ℝ) * (n : ℝ))⁻¹ *
      uniformGridLoss
        (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
        (gridExpectedOutput yBar hT.le n) P
  have hpointwise : ∀ P : LevyProkhorov (ProbabilityMeasure Q),
      Tendsto (fun n : ℕ ↦ F_emp n P) atTop (𝓝 (asymptoticObjective μ σ yBar P₀ P)) := by
    intro P
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L := μ_abs + 1
    have hL_pos : 0 < L := by
      have : 0 ≤ μ_abs := integral_nonneg fun _ ↦ abs_nonneg _
      linarith
    have hcont_P : Continuous (fun P' : LevyProkhorov (ProbabilityMeasure Q) ↦
        ∑ i : Fin m, ‖yBar i P - yBar i P'‖) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_norm.comp (continuous_const.sub (yBar i).continuous)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_P.continuousAt
      (ε / (8 * L)) (by positivity)
    obtain ⟨PM, hPM_mem, hPM_dist⟩ := hD_dense.exists_dist_lt P hδ_pos
    have hPM_sum_lt : ∑ i : Fin m, ‖yBar i P - yBar i PM‖ < ε / (8 * L) := by
      have h1 := hδ (by simpa [dist_comm] using hPM_dist)
      simpa [Real.dist_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using h1
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hω_abs 1 zero_lt_one
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hω_D PM hPM_mem) (ε / 4) (by positivity)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hω_sq (ε / 4) (by positivity)
    obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp (hquad_lim P) (ε / 4) (by positivity)
    refine ⟨max 1 (max N₁ (max N₂ (max N₃ N₄))), fun n hn ↦ ?_⟩
    simp only [ge_iff_le, max_le_iff] at hn
    rcases hn with ⟨hn1, hnN₁, hnN₂, hnN₃, hnN₄⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hn1)
    have hmn_inv_nn : (0 : ℝ) ≤ ((m : ℝ) * (n : ℝ))⁻¹ :=
      inv_nonneg.2 (mul_pos hm_real_pos hn_pos).le
    have hdecomp : F_emp n P - asymptoticObjective μ σ yBar P₀ P =
        (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, (e i k.val ω) ^ 2 - σ ^ 2) +
        (2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
            e i k.val ω)) +
        (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) ^ 2 -
          (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ t : Set.Icc 0 T, (yBar i P₀ t - yBar i P t) ^ 2 ∂μ) := by
      simp only [F_emp, uniformGridLoss_apply, noisyObservation_apply, asymptoticObjective_apply]
      have hsum_id : ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ + e i k.val ω -
            gridExpectedOutput yBar hT.le n i k P) ^ 2 =
          (∑ i : Fin m, ∑ k : Fin n, (e i k.val ω) ^ 2) +
          2 * (∑ i : Fin m, ∑ k : Fin n,
            (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
              e i k.val ω) +
          (∑ i : Fin m, ∑ k : Fin n,
            (gridExpectedOutput yBar hT.le n i k P₀ -
              gridExpectedOutput yBar hT.le n i k P) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_id]; ring
    have havg_abs_lt : ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω| < L := by
      have h1 := hN₁ n hnN₁; rw [Real.dist_eq, abs_lt] at h1; dsimp [L]; linarith [h1.2]
    have hcross_lt : |2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
        (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
          e i k.val ω)| < ε / 2 := by
      have hsplit_cross : 2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
            e i k.val ω) =
          (2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
            (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k PM) *
              e i k.val ω)) +
          (2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
            (gridExpectedOutput yBar hT.le n i k PM - gridExpectedOutput yBar hT.le n i k P) *
              e i k.val ω)) := by
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit_cross]
      have hPM_term : |2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k PM) *
            e i k.val ω)| < ε / 4 := by
        simpa [Real.dist_eq] using hN₂ n hnN₂
      have hrem_term : |2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
          (gridExpectedOutput yBar hT.le n i k PM - gridExpectedOutput yBar hT.le n i k P) *
            e i k.val ω)| < ε / 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg hmn_inv_nn]
        have hsum_le : |∑ i : Fin m, ∑ k : Fin n,
            (gridExpectedOutput yBar hT.le n i k PM - gridExpectedOutput yBar hT.le n i k P) *
              e i k.val ω| ≤
            (∑ j : Fin m, ‖yBar j P - yBar j PM‖) * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω| := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hpt : |gridExpectedOutput yBar hT.le n i k PM -
              gridExpectedOutput yBar hT.le n i k P| ≤ ‖yBar i P - yBar i PM‖ := by
            rw [abs_sub_comm]; exact (yBar i P - yBar i PM).norm_coe_le_norm _
          exact hpt.trans (Finset.single_le_sum
            (fun j _ ↦ norm_nonneg (yBar j P - yBar j PM)) (Finset.mem_univ i))
        calc 2 * (((m : ℝ) * (n : ℝ))⁻¹ * |∑ i : Fin m, ∑ k : Fin n,
              (gridExpectedOutput yBar hT.le n i k PM - gridExpectedOutput yBar hT.le n i k P) *
                e i k.val ω|)
            ≤ 2 * ((∑ j : Fin m, ‖yBar j P - yBar j PM‖) *
                (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω|)) := by
              have h1 := mul_le_mul_of_nonneg_left hsum_le hmn_inv_nn
              linarith [show ((m : ℝ) * (n : ℝ))⁻¹ * ((∑ j : Fin m, ‖yBar j P - yBar j PM‖) *
                  ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω|) =
                (∑ j : Fin m, ‖yBar j P - yBar j PM‖) *
                  (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω|) by ring]
          _ < 2 * ((ε / (8 * L)) * L) := by
              have hnonneg : 0 ≤ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω| :=
                mul_nonneg hmn_inv_nn
                  (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              exact mul_lt_mul_of_pos_left (mul_lt_mul'' hPM_sum_lt havg_abs_lt
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hnonneg) (by norm_num)
          _ = ε / 4 := by field_simp [hL_pos.ne']; ring
      exact (abs_add_le _ _).trans_lt (by linarith)
    rw [Real.dist_eq, hdecomp]
    have h1 : |((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, (e i k.val ω) ^ 2 - σ ^ 2| <
        ε / 4 := by simpa [Real.dist_eq] using hN₃ n hnN₃
    have h3 : |((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
        (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) ^ 2 -
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ t : Set.Icc 0 T, (yBar i P₀ t - yBar i P t) ^ 2 ∂μ| < ε / 4 := by
      simpa [Real.dist_eq] using hN₄ n hnN₄
    linarith [abs_add_three
      (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, (e i k.val ω) ^ 2 - σ ^ 2)
      (2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
        (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) *
          e i k.val ω))
      (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n,
        (gridExpectedOutput yBar hT.le n i k P₀ - gridExpectedOutput yBar hT.le n i k P) ^ 2 -
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ t : Set.Icc 0 T, (yBar i P₀ t - yBar i P t) ^ 2 ∂μ)]
  let M_y : ℝ := 1 + ∑ i : Fin m,
    sSup (range (fun P' : LevyProkhorov (ProbabilityMeasure Q) ↦ ‖yBar i P'‖))
  have hMy_bound : ∀ (i : Fin m) (P' : LevyProkhorov (ProbabilityMeasure Q)) (t : Set.Icc 0 T),
      |yBar i P' t| ≤ M_y := fun i P' t ↦ by
    have hbdd : ∀ j : Fin m, BddAbove
        (range (fun P'' : LevyProkhorov (ProbabilityMeasure Q) ↦ ‖yBar j P''‖)) := fun j ↦
      (isCompact_range (continuous_norm.comp (yBar j).continuous)).bddAbove
    calc |yBar i P' t| ≤ ‖yBar i P'‖ := (yBar i P').norm_coe_le_norm t
      _ ≤ sSup (range (fun P'' ↦ ‖yBar i P''‖)) := le_csSup (hbdd i) ⟨P', rfl⟩
      _ ≤ ∑ j : Fin m, sSup (range (fun P'' ↦ ‖yBar j P''‖)) :=
          Finset.single_le_sum (fun j _ ↦
            (norm_nonneg (yBar j P₀)).trans (le_csSup (hbdd j) ⟨P₀, rfl⟩)) (Finset.mem_univ i)
      _ ≤ M_y := by dsimp [M_y]; linarith
  have hMy_nn : 0 ≤ M_y := (abs_nonneg _).trans (hMy_bound ⟨0, hm⟩ P₀ ⟨0, ⟨le_rfl, hT.le⟩⟩)
  obtain ⟨C_abs, hC_abs⟩ := (Metric.isBounded_range_of_tendsto _ hω_abs).exists_norm_le
  have hC_nn : 0 ≤ C_abs := (norm_nonneg _).trans (hC_abs _ ⟨0, rfl⟩)
  have hF_equi : Equicontinuous F_emp := by
    intro P
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let K_lip := 2 * C_abs + 4 * M_y + 1
    have hK_pos : 0 < K_lip := by linarith
    have hcont_diff : Continuous (fun P' : LevyProkhorov (ProbabilityMeasure Q) ↦
        ∑ i : Fin m, ‖yBar i P' - yBar i P‖) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_norm.comp ((yBar i).continuous.sub continuous_const)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_diff.continuousAt
      (ε / K_lip) (by positivity)
    refine ⟨δ, hδ_pos, fun P' hP' n ↦ ?_⟩
    have hdiff_sum_lt : ∑ i : Fin m, ‖yBar i P' - yBar i P‖ < ε / K_lip := by
      simpa [Real.dist_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using hδ hP'
    by_cases hn0 : n = 0
    · subst hn0; simp [F_emp, hε]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
      have hmn_inv_nn : (0 : ℝ) ≤ ((m : ℝ) * (n : ℝ))⁻¹ :=
        inv_nonneg.2 (mul_pos hm_real_pos hn_pos).le
      have havg_e_le : ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω| ≤ C_abs := by
        have hnonneg : 0 ≤ ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω| :=
          mul_nonneg hmn_inv_nn
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have h1 := hC_abs _ ⟨n, rfl⟩
        rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg] at h1
      have hsum_le : |∑ i : Fin m,
          ((∑ k : Fin n, (gridExpectedOutput yBar hT.le n i k P₀ + e i k.val ω -
            gridExpectedOutput yBar hT.le n i k P) ^ 2) -
          (∑ k : Fin n, (gridExpectedOutput yBar hT.le n i k P₀ + e i k.val ω -
            gridExpectedOutput yBar hT.le n i k P') ^ 2))| ≤
          (∑ j : Fin m, ‖yBar j P' - yBar j P‖) *
            ∑ i : Fin m, ∑ k : Fin n, (2 * |e i k.val ω| + 4 * M_y) := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        have hsq_id : (gridExpectedOutput yBar hT.le n i k P₀ + e i k.val ω -
            gridExpectedOutput yBar hT.le n i k P) ^ 2 -
          (gridExpectedOutput yBar hT.le n i k P₀ + e i k.val ω -
            gridExpectedOutput yBar hT.le n i k P') ^ 2 =
          (2 * e i k.val ω + (gridExpectedOutput yBar hT.le n i k P₀ -
            gridExpectedOutput yBar hT.le n i k P) +
            (gridExpectedOutput yBar hT.le n i k P₀ -
              gridExpectedOutput yBar hT.le n i k P')) *
          (gridExpectedOutput yBar hT.le n i k P' -
            gridExpectedOutput yBar hT.le n i k P) := by ring
        rw [hsq_id, abs_mul]
        have hfac1 : |2 * e i k.val ω + (gridExpectedOutput yBar hT.le n i k P₀ -
            gridExpectedOutput yBar hT.le n i k P) +
            (gridExpectedOutput yBar hT.le n i k P₀ -
              gridExpectedOutput yBar hT.le n i k P')| ≤ 2 * |e i k.val ω| + 4 * M_y := by
          have hb0 := hMy_bound i P₀ (uniformTimeGridPoint hT.le n k)
          have hbP := hMy_bound i P (uniformTimeGridPoint hT.le n k)
          have hbP' := hMy_bound i P' (uniformTimeGridPoint hT.le n k)
          simp only [gridExpectedOutput_apply] at hb0 hbP hbP' ⊢
          have htri := abs_add_three (2 * e i k.val ω)
            (yBar i P₀ (uniformTimeGridPoint hT.le n k) -
              yBar i P (uniformTimeGridPoint hT.le n k))
            (yBar i P₀ (uniformTimeGridPoint hT.le n k) -
              yBar i P' (uniformTimeGridPoint hT.le n k))
          have hs1 := abs_sub_le (yBar i P₀ (uniformTimeGridPoint hT.le n k)) 0
            (yBar i P (uniformTimeGridPoint hT.le n k))
          have hs2 := abs_sub_le (yBar i P₀ (uniformTimeGridPoint hT.le n k)) 0
            (yBar i P' (uniformTimeGridPoint hT.le n k))
          simp only [sub_zero, zero_sub, abs_neg, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri hs1 hs2
          linarith
        have hfac2 : |gridExpectedOutput yBar hT.le n i k P' -
            gridExpectedOutput yBar hT.le n i k P| ≤ ∑ j : Fin m, ‖yBar j P' - yBar j P‖ :=
          ((yBar i P' - yBar i P).norm_coe_le_norm _).trans (Finset.single_le_sum
            (fun j _ ↦ norm_nonneg (yBar j P' - yBar j P)) (Finset.mem_univ i))
        rw [mul_comm (∑ j : Fin m, ‖yBar j P' - yBar j P‖)]
        exact mul_le_mul hfac1 hfac2 (abs_nonneg _)
          (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (mul_nonneg (by norm_num) hMy_nn))
      have havg_4My : ((m : ℝ) * (n : ℝ))⁻¹ *
          ∑ i : Fin m, ∑ k : Fin n, (2 * |e i k.val ω| + 4 * M_y) =
          2 * (((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ k : Fin n, |e i k.val ω|) + 4 * M_y := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_real_pos.ne', hn_pos.ne']
      have hlip_bound : |F_emp n P - F_emp n P'| ≤
          K_lip * ∑ j : Fin m, ‖yBar j P' - yBar j P‖ := by
        simp only [F_emp, uniformGridLoss_apply, noisyObservation_apply]
        rw [← mul_sub, abs_mul, abs_of_nonneg hmn_inv_nn, ← Finset.sum_sub_distrib]
        have h1 := mul_le_mul_of_nonneg_left hsum_le hmn_inv_nn
        have h2 : (((m : ℝ) * (n : ℝ))⁻¹ *
            ∑ i : Fin m, ∑ k : Fin n, (2 * |e i k.val ω| + 4 * M_y)) *
            ∑ j : Fin m, ‖yBar j P' - yBar j P‖ ≤
            K_lip * ∑ j : Fin m, ‖yBar j P' - yBar j P‖ := by
          rw [havg_4My]
          exact mul_le_mul_of_nonneg_right (by dsimp [K_lip]; linarith)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        linarith [show ((m : ℝ) * (n : ℝ))⁻¹ * ((∑ j : Fin m, ‖yBar j P' - yBar j P‖) *
            ∑ i : Fin m, ∑ k : Fin n, (2 * |e i k.val ω| + 4 * M_y)) =
          (((m : ℝ) * (n : ℝ))⁻¹ *
            ∑ i : Fin m, ∑ k : Fin n, (2 * |e i k.val ω| + 4 * M_y)) *
            ∑ j : Fin m, ‖yBar j P' - yBar j P‖ by ring]
      rw [Real.dist_eq]
      exact hlip_bound.trans_lt
        ((mul_lt_mul_of_pos_left hdiff_sum_lt hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))
  exact ⟨hpointwise,
    tendstoUniformly_of_equicontinuous_dense hD_dense hF_equi
      (continuous_asymptoticObjective hT μ σ yBar P₀ hA4) (fun P _ ↦ hpointwise P)⟩

/-- **Theorem 3.3 (`main.tex:456-497`)**: Under Assumptions **A0–A5** (including uniqueness of the
true distribution `P_0` as global minimizer of `J_0`), any sequence of least-squares estimators
`P_{n,m}(ω) ∈ \arg\min_{P ∈ \mathcal{P}(Q)} J_{n,m}(Y(ω); P)` converges to `P_0` in the
Prohorov metric with probability one as `n → ∞`. -/
theorem estimator_tendsto_true_ae {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [CompactSpace Q] [SeparableSpace Q] [Nonempty Q]
    {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {m : ℕ} (hm : 0 < m) {T : ℝ} (hT : 0 < T)
    (μ : Measure (Set.Icc 0 T)) (σ : ℝ)
    (yBar : Fin m → C(LevyProkhorov (ProbabilityMeasure Q), C(Set.Icc 0 T, ℝ)))
    (P₀ : LevyProkhorov (ProbabilityMeasure Q))
    (e : Fin m → ℕ → Ω → ℝ)
    (he_lp : MemLp (e ⟨0, hm⟩ 0) 2 P_Ω)
    (he_mean : ∫ ω, e ⟨0, hm⟩ 0 ω ∂P_Ω = 0)
    (he_var : ∫ ω, (e ⟨0, hm⟩ 0 ω) ^ 2 ∂P_Ω = σ ^ 2)
    (hindep : Pairwise ((· ⟂ᵢ[P_Ω] ·) on Function.uncurry e))
    (hident : ∀ i k, IdentDistrib (e i k) (e ⟨0, hm⟩ 0) P_Ω P_Ω)
    (hA4 : ∀ f : C(Set.Icc 0 T, ℝ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (uniformTimeGridPoint hT.le n k))
        atTop (𝓝 (∫ t : Set.Icc 0 T, f t ∂μ)))
    (hA5 : ∀ P : LevyProkhorov (ProbabilityMeasure Q),
      P ≠ P₀ → asymptoticObjective μ σ yBar P₀ P₀ < asymptoticObjective μ σ yBar P₀ P)
    (P_est : ℕ → Ω → LevyProkhorov (ProbabilityMeasure Q))
    (hP_est : ∀ n ω,
      IsMinOn
        (uniformGridLoss
          (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
          (gridExpectedOutput yBar hT.le n))
        Set.univ (P_est n ω)) :
    ∀ᵐ ω ∂P_Ω, Tendsto (fun n : ℕ ↦ dist (P_est n ω) P₀) atTop (𝓝 0) := by
  have hComp : CompactSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
    (compactSpace_iff_compactSpace_levyProkhorov (Q := Q)).mp inferInstance
  have hJ0_cont := continuous_asymptoticObjective hT μ σ yBar P₀ hA4
  obtain ⟨A, hA_meas, hA_prob, hA_prop⟩ := uniformGridLoss_tendstoUniformly_ae hm hT μ σ yBar P₀ e
    he_lp he_mean he_var hindep hident hA4
  have hA_ae : ∀ᵐ ω ∂P_Ω, ω ∈ A := by
    rw [ae_iff]; change P_Ω Aᶜ = 0; rw [prob_compl_eq_one_sub hA_meas, hA_prob]; norm_num
  filter_upwards [hA_ae] with ω hωA
  obtain ⟨_, hunif⟩ := hA_prop ω hωA
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let K : Set (LevyProkhorov (ProbabilityMeasure Q)) := (Metric.ball P₀ δ)ᶜ
  have hK_comp : IsCompact K := (isClosed_compl_iff.mpr Metric.isOpen_ball).isCompact
  by_cases hK_ne : K.Nonempty
  · obtain ⟨P_min, hP_min_mem, hP_min_isMin⟩ :=
      hK_comp.exists_isMinOn hK_ne hJ0_cont.continuousOn
    have hP_min_ne : P_min ≠ P₀ := fun heq ↦ hP_min_mem (heq ▸ Metric.mem_ball_self hδ)
    have hgap_pos : 0 < asymptoticObjective μ σ yBar P₀ P_min -
        asymptoticObjective μ σ yBar P₀ P₀ := sub_pos.2 (hA5 P_min hP_min_ne)
    set ε := (asymptoticObjective μ σ yBar P₀ P_min - asymptoticObjective μ σ yBar P₀ P₀) / 2
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos (half_pos hgap_pos)))
    refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
    simp only [ge_iff_le, max_le_iff] at hn
    have hscale_pos : (0 : ℝ) < ((m : ℝ) * (n : ℝ))⁻¹ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hn.1)
      positivity
    by_contra hnot_lt
    push Not at hnot_lt
    have hest_K : P_est n ω ∈ K := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hnot_lt
      simpa [K, Metric.mem_ball] using hnot_lt
    have hJ0_ge : asymptoticObjective μ σ yBar P₀ P_min ≤
        asymptoticObjective μ σ yBar P₀ (P_est n ω) := hP_min_isMin hest_K
    have herr_est := hN₀ n hn.2 (P_est n ω)
    have herr_0 := hN₀ n hn.2 P₀
    rw [Real.dist_eq, abs_lt] at herr_est herr_0
    have hscaled_gt : ((m : ℝ) * (n : ℝ))⁻¹ *
        uniformGridLoss
          (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
          (gridExpectedOutput yBar hT.le n) P₀ <
        ((m : ℝ) * (n : ℝ))⁻¹ *
        uniformGridLoss
          (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
          (gridExpectedOutput yBar hT.le n) (P_est n ω) := by
      linarith [herr_est.1, herr_0.2,
        show 2 * ε = asymptoticObjective μ σ yBar P₀ P_min -
          asymptoticObjective μ σ yBar P₀ P₀ by dsimp [ε]; ring]
    have hunscaled_gt := lt_of_mul_lt_mul_left hscaled_gt hscale_pos.le
    have hmin_le : uniformGridLoss
        (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
        (gridExpectedOutput yBar hT.le n) (P_est n ω) ≤
      uniformGridLoss
        (fun i k ↦ noisyObservation (gridExpectedOutput yBar hT.le n i k P₀) (e i k.val) ω)
        (gridExpectedOutput yBar hT.le n) P₀ := hP_est n ω (Set.mem_univ P₀)
    linarith
  · rw [not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨0, fun n _ ↦ ?_⟩
    have hnot : P_est n ω ∉ K := by simp [hK_ne]
    simp only [K, mem_compl_iff, Metric.mem_ball, not_not] at hnot
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hnot
end StrongConsistency
end Papers.arxiv_2304_11806
