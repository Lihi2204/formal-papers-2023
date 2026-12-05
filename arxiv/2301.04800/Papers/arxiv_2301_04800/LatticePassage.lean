module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2301_04800.LatticePaths

import Papers.arxiv_2301_04800.PivotalVariance
import TauCeti.Probability.Moments.Basic

/-!
# Scaling, Variance, and Truncation Bounds for Constrained Lattice Passage Times

This module formalizes the probabilistic deviation, variance, expectation, and constraint-truncation
estimates for edge-constrained and unconstrained minimum passage times on the integer lattice
$\mathbb{Z}^d$ ($d \ge 1$) from Section 3 of Ghurumuruhan Ganesan,
*Minimum Weight Random Graphs with Edge Constraints* (`arXiv:2301.04800`).

Given mutually independent random edge passage times $t(e)$ on `SimpleGraph.intLatticeGraph d`
satisfying the uniform non-atomicity and nonnegativity condition
$\sup_e \mathbb{P}(t(e) \le \varepsilon) \to 0$ as $\varepsilon \downarrow 0$ together with bounded
second moments $\sup_e \mathbb{E}[t(e)^2] < \infty$, we establish:

1. **Almost-sure positivity and $L^p$ integrability**: simultaneous almost-sure strict positivity
   $t(e) > 0$ across all lattice edges, uniform positive bounds on first and second edge moments,
   and `MemLp` / `Integrable` regularity of both $T_n(k)$ and $T_n$.
2. **Exponential lower-tail bounds for self-avoiding paths**: Chernoff lower-tail estimates
   $\mathbb{P}(T(\pi) \le \beta m) \le e^{-\alpha m}$ (and in particular $e^{-d m}$) for every
   self-avoiding path $\pi$ of length $m$, together with an exponential union bound over all long
   self-avoiding paths starting at the origin.
3. **Horizontal-axis Chebyshev bounds**: variance-based upper-tail bounds for sums of independent
   passage times along horizontal axis edges `Papers.arxiv_2301_04800.horizEdge`.
4. **Linear scaling and variance bounds for $T_n(k)$ and $T_n$**: existence of constants
   $C_1, C_2 > 0$ such that for all $1 \le n \le k$,
   $\mathbb{P}(C_1 n \le T_n \le T_n(k) \le C_2 n) \ge 1 - C_2 / n$,
   $\mathrm{Var}(T_n(k)) \le C_2 n$, and
   $C_1 n \le \mathbb{E}[T_n] \le \mathbb{E}[T_n(k)] \le C_2 n$.
5. **Constraint-truncation tail bound**: existence of a constant $C_3 > 0$ such that whenever
   $k \ge 1$ and $k \ge C_3 n$, $\mathbb{P}(T_n \ne T_n(k)) \le C_3 / k$.

## Main declarations

- **Positivity and integrability**:
  `Papers.arxiv_2301_04800.ae_forall_pos_of_tendsto_iSup_le`,
  `Papers.arxiv_2301_04800.ae_forall_nonneg_of_tendsto_iSup_le`,
  `Papers.arxiv_2301_04800.measurable_constrainedPassageTime_comp`,
  `Papers.arxiv_2301_04800.measurable_unconstrainedPassageTime_comp`,
  `Papers.arxiv_2301_04800.memLp_constrainedPassageTime`,
  `Papers.arxiv_2301_04800.integrable_constrainedPassageTime`,
  `Papers.arxiv_2301_04800.memLp_unconstrainedPassageTime`,
  `Papers.arxiv_2301_04800.integrable_unconstrainedPassageTime`.
- **Path Chernoff and union bounds**:
  `Papers.arxiv_2301_04800.exists_walkPassageTime_le_exp_of_isPath`,
  `Papers.arxiv_2301_04800.exists_walkPassageTime_le_exp_dim`,
  `Papers.arxiv_2301_04800.exists_rootedPath_lower_tail_le_exp`.
- **Horizontal-axis Chebyshev bounds**:
  `Papers.arxiv_2301_04800.measureReal_horizEdge_sum_ge_le`,
  `Papers.arxiv_2301_04800.measureReal_horizSum_ge_two_mul_le`.
- **Linear scaling, variance, and truncation bounds**:
  `Papers.arxiv_2301_04800.exists_variance_constrainedPassageTime_le`,
  `Papers.arxiv_2301_04800.exists_passageTime_linear_bounds`,
  `Papers.arxiv_2301_04800.exists_measureReal_unconstrained_ne_constrained_le`.

## Source correspondence

- `main.tex`:
  - Standing passage-time hypotheses (`\label{sup_i}`, lines 344–347):
    `Papers.arxiv_2301_04800.ae_forall_pos_of_tendsto_iSup_le`,
    `Papers.arxiv_2301_04800.ae_forall_nonneg_of_tendsto_iSup_le`.
  - Self-avoiding path Chernoff lower tail (`\label{t_pi_ax}`, lines 358–372):
    `Papers.arxiv_2301_04800.exists_walkPassageTime_le_exp_of_isPath`,
    `Papers.arxiv_2301_04800.exists_walkPassageTime_le_exp_dim`.
  - Long rooted-path event estimate (`\label{e_k_def}`, lines 374–383):
    `Papers.arxiv_2301_04800.exists_rootedPath_lower_tail_le_exp`.
  - Horizontal path Chebyshev estimate (`\label{fm_est}`, lines 384–387 and
    399–403): `Papers.arxiv_2301_04800.measureReal_horizEdge_sum_ge_le`,
    `Papers.arxiv_2301_04800.measureReal_horizSum_ge_two_mul_le`.
  - Deviation, variance, and expectation bounds (`\label{thm1}`(a), lines 348–352 and 388–407):
    `Papers.arxiv_2301_04800.exists_variance_constrainedPassageTime_le`,
    `Papers.arxiv_2301_04800.exists_passageTime_linear_bounds`.
  - Coincidence of constrained and unconstrained passage times (`\label{thm1}`(b) first assertion,
    lines 353 and 409):
    `Papers.arxiv_2301_04800.exists_measureReal_unconstrained_ne_constrained_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04800

open Combinatorics.Grid SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal

/-! ### Section 1: Almost-Sure Positivity, Moment Bounds, and Integrability -/

section PositivityAndIntegrability

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) :
    P.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ A)).trans (by simp)

private lemma measureReal_add_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    P.real A + P.real Aᶜ = 1 := by
  rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    measure_add_measure_compl hA, measure_univ, ENNReal.toReal_one]

private lemma measureReal_le_add_of_subset_null_union {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A N B C : Set Ω}
    (hsub : A ⊆ N ∪ B ∪ C) (hN : P N = 0) :
    P.real A ≤ P.real B + P.real C := by
  have h1 : P A ≤ P N + P B + P C :=
    (measure_mono hsub).trans ((measure_union_le (N ∪ B) C).trans
      (by gcongr; exact measure_union_le N B))
  rw [hN, zero_add] at h1
  rw [Measure.real, Measure.real, Measure.real,
    ← ENNReal.toReal_add (measure_ne_top P B) (measure_ne_top P C)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P B, measure_ne_top P C⟩) h1

private lemma bddAbove_range_measureReal {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ι → Set Ω) :
    BddAbove (Set.range fun i ↦ P.real (A i)) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact measureReal_le_one P (A i)⟩

private lemma ae_pos_single_of_tendsto_iSup_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (e : (intLatticeGraph d).edgeSet) :
    ∀ᵐ ω ∂P, 0 < t e ω := by
  have hbot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hle_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      P.real {ω | t e ω ≤ 0} ≤ ⨆ e' : (intLatticeGraph d).edgeSet, P.real {ω | t e' ω ≤ ε} := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsub : {ω | t e ω ≤ 0} ⊆ {ω | t e ω ≤ ε} := fun ω (hω : t e ω ≤ 0) ↦ hω.trans hε.le
    exact (measureReal_mono hsub).trans
      (le_ciSup (bddAbove_range_measureReal P fun e' ↦ {ω | t e' ω ≤ ε}) e)
  have hle0 : P.real {ω | t e ω ≤ 0} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht_pos hle_ev
  have heq0 : P.real {ω | t e ω ≤ 0} = 0 := le_antisymm hle0 measureReal_nonneg
  have hmeas0 : P {ω | t e ω ≤ 0} = 0 := (measureReal_eq_zero_iff).mp heq0
  rw [ae_iff]
  convert hmeas0 using 2
  ext ω
  simp

/-- If $\sup_e \mathbb{P}(t(e) \le \varepsilon) \to 0$ as $\varepsilon \downarrow 0$, then almost
surely every edge of `SimpleGraph.intLatticeGraph d` has strictly positive passage time. -/
theorem ae_forall_pos_of_tendsto_iSup_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ᵐ ω ∂P, ∀ e : (intLatticeGraph d).edgeSet, 0 < t e ω := by
  have : Countable (intLatticeGraph d).edgeSet := countable_intLatticeEdgeSet d
  exact ae_all_iff.mpr (ae_pos_single_of_tendsto_iSup_le ht_pos)

/-- If $\sup_e \mathbb{P}(t(e) \le \varepsilon) \to 0$ as $\varepsilon \downarrow 0$, then almost
surely every edge of `SimpleGraph.intLatticeGraph d` has nonnegative passage time. -/
theorem ae_forall_nonneg_of_tendsto_iSup_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ᵐ ω ∂P, ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω := by
  filter_upwards [ae_forall_pos_of_tendsto_iSup_le ht_pos] with ω hω e using (hω e).le

/-- Measurability of the $k$-constrained minimum passage time $\omega \mapsto T_n(k)(\omega)$ for
measurable edge passage times. -/
theorem measurable_constrainedPassageTime_comp {d : ℕ} (hd : 0 < d) (n k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) :
    Measurable (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) :=
  (measurable_constrainedPassageTime d hd n k).comp (Measurable.of_eval ht_meas)

/-- Measurability of the unconstrained minimum passage time $\omega \mapsto T_n(\omega)$ for
measurable edge passage times. -/
theorem measurable_unconstrainedPassageTime_comp {d : ℕ} (hd : 0 < d) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) :
    Measurable (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) :=
  (measurable_unconstrainedPassageTime d hd n).comp (Measurable.of_eval ht_meas)

/-- If every edge passage time lies in $L^p(P)$, then the $k$-constrained minimum passage time
$T_n(k)$ lies in $L^p(P)$. -/
theorem memLp_constrainedPassageTime {d : ℕ} (hd : 0 < d) (n k : ℕ) {p : ℝ≥0∞}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_lp : ∀ e, MemLp (t e) p P) :
    MemLp (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) p P := by
  by_cases hnk : n ≤ k
  · have hsum_lp : MemLp (fun ω ↦ ∑ e ∈ boxEdgeFinset d k, |t e ω|) p P := by
      have h := memLp_finsetSum' (boxEdgeFinset d k) fun e _ ↦ (ht_lp e).abs
      convert h using 1
      ext ω
      simp only [Finset.sum_apply, Pi.abs_apply]
    refine hsum_lp.mono (measurable_constrainedPassageTime_comp hd n k ht_meas).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    obtain ⟨q, hq, hq_eq⟩ := exists_mem_constrainedPathFinset_eq d hd hnk (fun e ↦ t e ω)
    obtain ⟨hq_path, hq_len⟩ := mem_constrainedPathFinset.mp hq
    have hsub := walkEdgeFinset_subset_boxEdgeFinset q hq_len
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← hq_eq,
      walkPassageTime_eq_sum_walkEdgeFinset _ hq_path]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)
  · have hzero : (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) = (0 : Ω → ℝ) := by
      ext ω
      simp [constrainedPassageTime_def, hnk]
    rw [hzero]
    exact MemLp.zero

/-- If every edge passage time is integrable under $P$, then $T_n(k)$ is integrable under $P$. -/
theorem integrable_constrainedPassageTime {d : ℕ} (hd : 0 < d) (n k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_int : ∀ e, Integrable (t e) P) :
    Integrable (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) P := by
  rw [← memLp_one_iff_integrable]
  exact memLp_constrainedPassageTime hd n k ht_meas
    fun e ↦ (memLp_one_iff_integrable).mpr (ht_int e)

/-- If edge passage times are almost surely nonnegative and lie in $L^p(P)$, then the unconstrained
minimum passage time $T_n$ lies in $L^p(P)$. -/
theorem memLp_unconstrainedPassageTime {d : ℕ} (hd : 0 < d) (n : ℕ) {p : ℝ≥0∞}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_nonneg : ∀ e, ∀ᵐ ω ∂P, 0 ≤ t e ω)
    (ht_lp : ∀ e, MemLp (t e) p P) :
    MemLp (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) p P := by
  have : Countable (intLatticeGraph d).edgeSet := countable_intLatticeEdgeSet d
  have hae0 : ∀ᵐ ω ∂P, ∀ e, 0 ≤ t e ω := ae_all_iff.mpr ht_nonneg
  have hsum_lp : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, |t (horizEdge d hd i) ω|) p P := by
    have h := memLp_finsetSum' (Finset.range n) fun i _ ↦ (ht_lp (horizEdge d hd i)).abs
    convert h using 1
    ext ω
    simp only [Finset.sum_apply, Pi.abs_apply]
  refine hsum_lp.mono
    (measurable_unconstrainedPassageTime_comp hd n ht_meas).aestronglyMeasurable ?_
  filter_upwards [hae0] with ω hω
  have h0 : 0 ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) :=
    unconstrainedPassageTime_nonneg d hd n hω
  have hle : unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
      ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω :=
    unconstrainedPassageTime_le_horizSum d hd n hω
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact hle.trans (Finset.sum_le_sum fun i _ ↦ le_abs_self _)

/-- If edge passage times are almost surely nonnegative and integrable under $P$, then $T_n$ is
integrable under $P$. -/
theorem integrable_unconstrainedPassageTime {d : ℕ} (hd : 0 < d) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e)) (ht_nonneg : ∀ e, ∀ᵐ ω ∂P, 0 ≤ t e ω)
    (ht_int : ∀ e, Integrable (t e) P) :
    Integrable (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P := by
  rw [← memLp_one_iff_integrable]
  exact memLp_unconstrainedPassageTime hd n ht_meas ht_nonneg
    fun e ↦ (memLp_one_iff_integrable).mpr (ht_int e)

private lemma bddAbove_and_pos_iSup_moment {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, t e ω ∂P) ∧
      0 < (⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P) ∧
      0 < (⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P) := by
  obtain ⟨M, hM⟩ := hμ₂
  have hsq_ge : ∀ e, (∫ ω, t e ω ∂P) ^ 2 ≤ ∫ ω, (t e ω) ^ 2 ∂P := fun e ↦ by
    have hv := variance_eq_sub (ht_sq e)
    have hv0 : 0 ≤ variance (t e) P := variance_nonneg _ _
    simp only [Pi.pow_apply] at hv
    linarith
  have hbdd₁ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, t e ω ∂P) := by
    refine ⟨1 + max M 0, ?_⟩
    rintro _ ⟨e, rfl⟩
    have h1 : ∫ ω, t e ω ∂P ≤ 1 + (∫ ω, t e ω ∂P) ^ 2 := by
      nlinarith [sq_nonneg (∫ ω, t e ω ∂P - 1 / 2)]
    have h2 : ∫ ω, (t e ω) ^ 2 ∂P ≤ max M 0 := (hM ⟨e, rfl⟩).trans (le_max_left M 0)
    linarith [hsq_ge e]
  set e₀ : (intLatticeGraph d).edgeSet := horizEdge d hd 0
  have hbot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε}) < 1 / 2 :=
    ht_pos.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η, hη_lt, hη_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have he₀_le : P.real {ω | t e₀ ω ≤ η} ≤ 1 / 2 :=
    (le_ciSup (bddAbove_range_measureReal P fun e ↦ {ω | t e ω ≤ η}) e₀).trans hη_lt.le
  set A : Set Ω := {ω | t e₀ ω ≤ η}
  have hA_meas : MeasurableSet A := ht_meas e₀ measurableSet_Iic
  have hcompl : 1 / 2 ≤ P.real Aᶜ := by
    linarith [measureReal_add_compl P hA_meas]
  have hae0 : ∀ᵐ ω ∂P, 0 ≤ t e₀ ω :=
    (ae_pos_single_of_tendsto_iSup_le ht_pos e₀).mono fun _ h ↦ h.le
  have hind_le : ∀ᵐ ω ∂P, Aᶜ.indicator (fun _ ↦ η) ω ≤ t e₀ ω := by
    filter_upwards [hae0] with ω hω
    by_cases hmem : ω ∈ Aᶜ
    · rw [Set.indicator_of_mem hmem]
      exact le_of_not_ge hmem
    · rw [Set.indicator_of_notMem hmem]
      exact hω
  have he₀_int : Integrable (t e₀) P := (ht_sq e₀).integrable one_le_two
  have hind_int : Integrable (Aᶜ.indicator (fun _ ↦ η)) P :=
    (integrable_const η).indicator hA_meas.compl
  have he₀_pos : 0 < ∫ ω, t e₀ ω ∂P := by
    have hle := integral_mono_ae hind_int he₀_int hind_le
    rw [integral_indicator_const _ hA_meas.compl, smul_eq_mul] at hle
    have : 0 < η / 2 := by positivity
    nlinarith
  have hμ_pos : 0 < ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P :=
    he₀_pos.trans_le (le_ciSup hbdd₁ e₀)
  have hμ₂_pos : 0 < ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P := by
    have hsq_pos : 0 < ∫ ω, (t e₀ ω) ^ 2 ∂P := by nlinarith [hsq_ge e₀]
    exact hsq_pos.trans_le (le_ciSup ⟨M, hM⟩ e₀)
  exact ⟨hbdd₁, hμ_pos, hμ₂_pos⟩

end PositivityAndIntegrability

/-! ### Section 2: Exponential Lower-Tail Bounds for Self-Avoiding Paths -/

section PathLowerTail

/-- **Chernoff lower-tail bound for self-avoiding lattice paths**: for any rate $\alpha > 0$, there
exists $\beta \in (0, \sup_e \mathbb{E}[t(e)]]$ depending only on $(d, P, t, \alpha)$ such that
every self-avoiding path $p$ in `SimpleGraph.intLatticeGraph d` satisfies
$\mathbb{P}(T(p) \le \beta \, \mathrm{length}(p)) \le \exp(-\alpha \, \mathrm{length}(p))$. -/
theorem exists_walkPassageTime_le_exp_of_isPath {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P))
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, β ≤ (⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P) ∧
      ∀ {u v : Fin d → ℤ} {p : (intLatticeGraph d).Walk u v}, p.IsPath →
        P.real {ω | walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)} ≤
          Real.exp (-α * (p.length : ℝ)) := by
  obtain ⟨_, hμ_pos, _⟩ := bddAbove_and_pos_iSup_moment hd ht_meas ht_pos ht_sq hμ₂
  set μ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P
  set q : ℝ := Real.exp (-2 * α) / 2
  have hq_pos : 0 < q := by positivity
  have hbot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨η, hη_lt, hη_pos⟩ :=
    ((ht_pos.eventually (gt_mem_nhds hq_pos)).and self_mem_nhdsWithin).exists
  set s : ℝ := 1 / (q * η)
  have hs_pos : 0 < s := by positivity
  have hexp_sη : Real.exp (-s * η) ≤ q := by
    have hsη : s * η = 1 / q := by
      dsimp only [s]
      field_simp
    have h1 : 1 / q ≤ Real.exp (s * η) := by
      rw [hsη]
      linarith [Real.add_one_le_exp (1 / q)]
    rw [neg_mul, Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : 0 < 1 / q) h1
    simpa using hinv
  have hmgf_le : ∀ e : (intLatticeGraph d).edgeSet,
      Integrable (fun ω ↦ Real.exp (-s * t e ω)) P ∧ mgf (t e) P (-s) ≤ Real.exp (-2 * α) := by
    intro e
    have hae0 : ∀ᵐ ω ∂P, 0 ≤ t e ω :=
      (ae_pos_single_of_tendsto_iSup_le ht_pos e).mono fun _ h ↦ h.le
    have h01 : ∀ᵐ ω ∂P, Real.exp (-s * t e ω) ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hae0] with ω hω
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    have hint : Integrable (fun ω ↦ Real.exp (-s * t e ω)) P :=
      Integrable.of_mem_Icc 0 1
        (Real.continuous_exp.measurable.comp ((ht_meas e).const_mul (-s))).aemeasurable h01
    set A : Set Ω := {ω | t e ω ≤ η}
    have hA_meas : MeasurableSet A := ht_meas e measurableSet_Iic
    have hA_le : P.real A ≤ q :=
      (le_ciSup (bddAbove_range_measureReal P fun e' ↦ {ω | t e' ω ≤ η}) e).trans hη_lt.le
    have hpt : ∀ᵐ ω ∂P, Real.exp (-s * t e ω) ≤ A.indicator (fun _ ↦ (1 : ℝ)) ω + q := by
      filter_upwards [hae0] with ω hω
      by_cases hmem : ω ∈ A
      · rw [Set.indicator_of_mem hmem]
        have : Real.exp (-s * t e ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      · rw [Set.indicator_of_notMem hmem, zero_add]
        have hgt : η < t e ω := lt_of_not_ge hmem
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans hexp_sη
    have hrhs_int : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω + q) P :=
      ((integrable_const (1 : ℝ)).indicator hA_meas).add (integrable_const q)
    have hmgf : mgf (t e) P (-s) ≤ Real.exp (-2 * α) := by
      calc mgf (t e) P (-s)
          = ∫ ω, Real.exp (-s * t e ω) ∂P := rfl
        _ ≤ ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω + q) ∂P := integral_mono_ae hint hrhs_int hpt
        _ = P.real A + q := by
            rw [integral_add ((integrable_const (1 : ℝ)).indicator hA_meas) (integrable_const q),
              integral_indicator_const _ hA_meas, integral_const, probReal_univ, smul_eq_mul,
              smul_eq_mul, mul_one, one_mul]
        _ ≤ q + q := by linarith
        _ = Real.exp (-2 * α) := by dsimp only [q]; ring
    exact ⟨hint, hmgf⟩
  set β : ℝ := min μ (α / s)
  have hβ_pos : 0 < β := lt_min hμ_pos (div_pos hα hs_pos)
  have hβ_le : β ≤ μ := min_le_left _ _
  have hsβ : s * β ≤ α := by
    have hle : β ≤ α / s := min_le_right _ _
    calc s * β ≤ s * (α / s) := mul_le_mul_of_nonneg_left hle hs_pos.le
      _ = α := mul_div_cancel₀ α hs_pos.ne'
  refine ⟨β, hβ_pos, hβ_le, ?_⟩
  intro u v p hp
  set S := walkEdgeFinset p
  have hcard : S.card = p.length := card_walkEdgeFinset_of_isPath hp
  have hwalk_eq : ∀ ω, walkPassageTime (fun e ↦ t e ω) p = ∑ e ∈ S, t e ω :=
    fun ω ↦ walkPassageTime_eq_sum_walkEdgeFinset (fun e ↦ t e ω) hp
  simp_rw [hwalk_eq]
  have haem : ∀ e ∈ S, AEMeasurable (t e) P := fun e _ ↦ (ht_meas e).aemeasurable
  have hint_sum : Integrable (fun ω ↦ Real.exp (-s * ∑ e ∈ S, t e ω)) P :=
    ht_indep.integrable_exp_mul_sum_of_aemeasurable haem fun e _ ↦ (hmgf_le e).1
  have hprod_le : mgf (fun ω ↦ ∑ e ∈ S, t e ω) P (-s) ≤ Real.exp (-2 * α * (p.length : ℝ)) := by
    rw [ht_indep.mgf_sum_of_aemeasurable haem]
    calc ∏ e ∈ S, mgf (t e) P (-s)
        ≤ ∏ _e ∈ S, Real.exp (-2 * α) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun e _ ↦ (hmgf_le e).2
      _ = (Real.exp (-2 * α)) ^ S.card := Finset.prod_const _
      _ = Real.exp (-2 * α * (p.length : ℝ)) := by
          rw [hcard, ← Real.exp_nat_mul]
          ring_nf
  calc P.real {ω | ∑ e ∈ S, t e ω ≤ β * (p.length : ℝ)}
      ≤ Real.exp (-(-s) * (β * (p.length : ℝ))) * mgf (fun ω ↦ ∑ e ∈ S, t e ω) P (-s) :=
        measure_le_le_exp_mul_mgf (β * (p.length : ℝ)) (neg_nonpos.mpr hs_pos.le) hint_sum
    _ ≤ Real.exp (s * β * (p.length : ℝ)) * Real.exp (-2 * α * (p.length : ℝ)) := by
        have hEq : -(-s) * (β * (p.length : ℝ)) = s * β * (p.length : ℝ) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp ((s * β - 2 * α) * (p.length : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-α * (p.length : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hm0 : (0 : ℝ) ≤ (p.length : ℝ) := Nat.cast_nonneg _
        nlinarith

/-- **Dimension-rate lower-tail bound for self-avoiding paths**: there exists
$\beta \in (0, \sup_e \mathbb{E}[t(e)]]$ depending only on $(d, P, t)$ such that every self-avoiding
path $p$ in `SimpleGraph.intLatticeGraph d` satisfies
$\mathbb{P}(T(p) \le \beta \, \mathrm{length}(p)) \le \exp(-d \, \mathrm{length}(p))$. -/
theorem exists_walkPassageTime_le_exp_dim {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    ∃ β > 0, β ≤ (⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P) ∧
      ∀ {u v : Fin d → ℤ} {p : (intLatticeGraph d).Walk u v}, p.IsPath →
        P.real {ω | walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)} ≤
          Real.exp (-(d : ℝ) * (p.length : ℝ)) :=
  exists_walkPassageTime_le_exp_of_isPath hd ht_meas ht_indep ht_pos ht_sq hμ₂
    (Nat.cast_pos.mpr hd)

private lemma two_mul_dim_mul_exp_neg_dim_le {d : ℕ} (hd : 0 < d) :
    (2 * (d : ℝ)) * Real.exp (-(d : ℝ)) ≤ 3 / 4 := by
  set x : ℝ := (d : ℝ)
  have hx0 : 0 ≤ x := Nat.cast_nonneg d
  have htaylor : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h
    convert h using 1
    norm_num
  have hpoly : 8 * x ≤ 3 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
    · have hx1 : x = 1 := by simp [x, ← hd1]
      rw [hx1]
      norm_num
    · have hx2 : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (show 2 ≤ d by omega)
      have hfac : 3 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - 8 * x =
          (x - 1) * (x ^ 2 + 4 * x - 6) / 2 := by ring
      have hpos1 : 0 ≤ x - 1 := by linarith
      have hpos2 : 0 ≤ x ^ 2 + 4 * x - 6 := by nlinarith
      linarith [div_nonneg (mul_nonneg hpos1 hpos2) (by norm_num : (0 : ℝ) ≤ 2)]
  have h8 : 8 * x ≤ 3 * Real.exp x := hpoly.trans (by linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  linarith

private lemma rootedLongPath_measureReal_le_of_path_bound {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ} {β : ℝ}
    (hpath : ∀ {u v : Fin d → ℤ} {p : (intLatticeGraph d).Walk u v}, p.IsPath →
      P.real {ω | walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)} ≤
        Real.exp (-(d : ℝ) * (p.length : ℝ)))
    (R : ℕ) :
    P.real {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
      p.IsPath ∧ R ≤ p.length ∧
        walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)} ≤
      4 * (3 / 4 : ℝ) ^ R := by
  set E : Set Ω := {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
    p.IsPath ∧ R ≤ p.length ∧ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)}
  have hEq : E = ⋃ n : ℕ, ⋃ q ∈ rootedPathFinset d 0 (R + n),
      {ω | walkPassageTime (fun e ↦ t e ω) q.2 ≤ β * ((R + n : ℕ) : ℝ)} := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_rootedPathFinset]
    constructor
    · rintro ⟨v, p, hp, hR, hle⟩
      refine ⟨p.length - R, ⟨v, p⟩, ⟨Nat.add_sub_of_le hR |>.symm, hp⟩, ?_⟩
      rwa [Nat.add_sub_of_le hR]
    · rintro ⟨n, ⟨v, p⟩, ⟨hlen, hp⟩, hle⟩
      dsimp only at hlen hle
      refine ⟨v, p, hp, by omega, ?_⟩
      rwa [hlen]
  have hstep : ∀ r : ℕ,
      P (⋃ q ∈ rootedPathFinset d 0 r,
        {ω | walkPassageTime (fun e ↦ t e ω) q.2 ≤ β * (r : ℝ)}) ≤
        ENNReal.ofReal ((3 / 4 : ℝ) ^ r) := by
    intro r
    calc P (⋃ q ∈ rootedPathFinset d 0 r,
            {ω | walkPassageTime (fun e ↦ t e ω) q.2 ≤ β * (r : ℝ)})
        ≤ ∑ q ∈ rootedPathFinset d 0 r,
            P {ω | walkPassageTime (fun e ↦ t e ω) q.2 ≤ β * (r : ℝ)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ rootedPathFinset d 0 r, ENNReal.ofReal (Real.exp (-(d : ℝ) * (r : ℝ))) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          obtain ⟨hlen, hp⟩ := mem_rootedPathFinset.mp hq
          rw [← ofReal_measureReal]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [hlen] using hpath hp
      _ = ((rootedPathFinset d 0 r).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(d : ℝ) * (r : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * d) ^ r : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(d : ℝ) * (r : ℝ))) := by
          gcongr
          exact_mod_cast card_rootedPathFinset_le d 0 r
      _ = ENNReal.ofReal (((2 * (d : ℝ)) * Real.exp (-(d : ℝ))) ^ r) := by
          have hcast : (((2 * d) ^ r : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 * (d : ℝ)) ^ r) := by
            rw [ENNReal.ofReal_pow (by positivity)]
            norm_cast
          rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow (2 * (d : ℝ)) (Real.exp (-(d : ℝ))) r, mul_pow 2 (d : ℝ) r,
            ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact pow_le_pow_left₀ (by positivity) (two_mul_dim_mul_exp_neg_dim_le hd) r
  have hsum_real : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (R + n)) := by
    simp_rw [pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_eq : ∑' n : ℕ, (3 / 4 : ℝ) ^ (R + n) = 4 * (3 / 4 : ℝ) ^ R := by
    simp_rw [pow_add]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hP_le : P E ≤ ENNReal.ofReal (4 * (3 / 4 : ℝ) ^ R) := by
    rw [hEq]
    calc P (⋃ n : ℕ, ⋃ q ∈ rootedPathFinset d 0 (R + n),
            {ω | walkPassageTime (fun e ↦ t e ω) q.2 ≤ β * ((R + n : ℕ) : ℝ)})
        ≤ ∑' n : ℕ, P (⋃ q ∈ rootedPathFinset d 0 (R + n),
            {ω | walkPassageTime (fun e ↦ t e ω) q.2 ≤ β * ((R + n : ℕ) : ℝ)}) :=
          measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ (R + n)) :=
          tsum_le_tsum fun n ↦ hstep (R + n)
      _ = ENNReal.ofReal (∑' n : ℕ, (3 / 4 : ℝ) ^ (R + n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real).symm
      _ = ENNReal.ofReal (4 * (3 / 4 : ℝ) ^ R) := by rw [htsum_eq]
  rw [Measure.real]
  calc (P E).toReal ≤ (ENNReal.ofReal (4 * (3 / 4 : ℝ) ^ R)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
    _ = 4 * (3 / 4 : ℝ) ^ R := ENNReal.toReal_ofReal (by positivity)

private lemma three_quarters_pow_le_exp (R : ℕ) :
    (3 / 4 : ℝ) ^ R ≤ Real.exp (-(1 / 4 : ℝ) * (R : ℝ)) := by
  have hbase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  calc (3 / 4 : ℝ) ^ R ≤ (Real.exp (-(1 / 4 : ℝ))) ^ R :=
        pow_le_pow_left₀ (by norm_num) hbase R
    _ = Real.exp (-(1 / 4 : ℝ) * (R : ℝ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- **Exponential union bound over long rooted self-avoiding paths**: there exists
$\beta \in (0, \sup_e \mathbb{E}[t(e)]]$ depending only on $(d, P, t)$ such that for every length
threshold $R \in \mathbb{N}$, the probability that some self-avoiding path starting at the origin
of length $r \ge R$ has passage time at most $\beta r$ is bounded above by
$4 \exp(-R / 4)$. -/
theorem exists_rootedPath_lower_tail_le_exp {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    ∃ β > 0, β ≤ (⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P) ∧
      ∀ R : ℕ,
        P.real {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
          p.IsPath ∧ R ≤ p.length ∧
            walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)} ≤
          4 * Real.exp (-(1 / 4 : ℝ) * (R : ℝ)) := by
  obtain ⟨β, hβ_pos, hβ_le, hpath⟩ :=
    exists_walkPassageTime_le_exp_dim hd ht_meas ht_indep ht_pos ht_sq hμ₂
  refine ⟨β, hβ_pos, hβ_le, fun R ↦ ?_⟩
  exact (rootedLongPath_measureReal_le_of_path_bound hd hpath R).trans
    (mul_le_mul_of_nonneg_left (three_quarters_pow_le_exp R) (by norm_num))

end PathLowerTail

/-! ### Section 3: Horizontal-Axis Chebyshev Bounds -/

section HorizontalChebyshev

/-- **Chebyshev upper-tail bound along horizontal axis edges**: if the independent edge passage
times satisfy $\mathbb{E}[t(e)^2] \le M_2$ for all $e$, then for any finite index set $I \subseteq
\mathbb{N}$ and any $z > 0$,
$\mathbb{P}(\sum_{i \in I} t(f_i) \ge \sum_{i \in I} \mathbb{E}[t(f_i)] + z) \le |I| M_2 / z^2$. -/
theorem measureReal_horizEdge_sum_ge_le {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_indep : iIndepFun t P)
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂)
    (I : Finset ℕ) {z : ℝ} (hz : 0 < z) :
    P.real {ω | (∑ i ∈ I, ∫ ω', t (horizEdge d hd i) ω' ∂P) + z ≤
        ∑ i ∈ I, t (horizEdge d hd i) ω} ≤
      (I.card : ℝ) * M₂ / z ^ 2 := by
  set Y : ℕ → Ω → ℝ := fun i ω ↦ t (horizEdge d hd i) ω
  have hY_indep : iIndepFun Y P := ht_indep.precomp (horizEdge_injective d hd)
  have hY_sq : ∀ i ∈ I, MemLp (Y i) 2 P := fun i _ ↦ ht_sq (horizEdge d hd i)
  have hS_sq : MemLp (∑ i ∈ I, Y i) 2 P := memLp_finsetSum' I hY_sq
  have hpair : Set.Pairwise (I : Set ℕ) fun i j ↦ Y i ⟂ᵢ[P] Y j :=
    fun i _ j _ hij ↦ hY_indep.indepFun hij
  have hvar_le : variance (∑ i ∈ I, Y i) P ≤ (I.card : ℝ) * M₂ := by
    rw [IndepFun.variance_sum hY_sq hpair]
    calc ∑ i ∈ I, variance (Y i) P
        ≤ ∑ i ∈ I, ∫ ω, (Y i ω) ^ 2 ∂P := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simpa only [Pi.pow_apply] using
            variance_le_expectation_sq (hY_sq i hi).aestronglyMeasurable
      _ ≤ ∑ _i ∈ I, M₂ := Finset.sum_le_sum fun i _ ↦ hM₂ (horizEdge d hd i)
      _ = (I.card : ℝ) * M₂ := by rw [Finset.sum_const, nsmul_eq_mul]
  set S : Ω → ℝ := ∑ i ∈ I, Y i
  have hmean_eq : P[S] = ∑ i ∈ I, ∫ ω', Y i ω' ∂P := by
    have hcongr : S = fun ω ↦ ∑ i ∈ I, Y i ω := by ext ω; simp [S]
    rw [hcongr, integral_finsetSum I fun i hi ↦ (hY_sq i hi).integrable one_le_two]
  have hsub : {ω | (∑ i ∈ I, ∫ ω', Y i ω' ∂P) + z ≤ ∑ i ∈ I, Y i ω} ⊆
      {ω | z ≤ |S ω - P[S]|} := by
    intro ω hω
    have hSw : S ω = ∑ i ∈ I, Y i ω := by simp [S]
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hSw, hmean_eq]
    exact (by linarith : z ≤ (∑ i ∈ I, Y i ω) - ∑ i ∈ I, ∫ ω', Y i ω' ∂P).trans (le_abs_self _)
  have hcheb : P {ω | z ≤ |S ω - P[S]|} ≤ ENNReal.ofReal (variance S P / z ^ 2) :=
    meas_ge_le_variance_div_sq hS_sq hz
  have hP_le : P {ω | (∑ i ∈ I, ∫ ω', Y i ω' ∂P) + z ≤ ∑ i ∈ I, Y i ω} ≤
      ENNReal.ofReal ((I.card : ℝ) * M₂ / z ^ 2) := by
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    exact div_le_div_of_nonneg_right hvar_le (sq_nonneg z)
  have hM₂_nonneg : 0 ≤ M₂ :=
    (integral_nonneg fun ω ↦ sq_nonneg (t (horizEdge d hd 0) ω)).trans (hM₂ (horizEdge d hd 0))
  rw [Measure.real]
  calc (P {ω | (∑ i ∈ I, ∫ ω', Y i ω' ∂P) + z ≤ ∑ i ∈ I, Y i ω}).toReal
      ≤ (ENNReal.ofReal ((I.card : ℝ) * M₂ / z ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
    _ = (I.card : ℝ) * M₂ / z ^ 2 := ENNReal.toReal_ofReal (by positivity)

/-- **Horizontal path deviation estimate**: if $\mathbb{E}[t(e)] \le \mu$ and
$\mathbb{E}[t(e)^2] \le M_2$ for all edges $e$ with $\mu > 0$, then for every $m \ge 1$,
$\mathbb{P}(\sum_{i=0}^{m-1} t(f_i) \ge 2 \mu m) \le (M_2 / \mu^2) / m$. -/
theorem measureReal_horizSum_ge_two_mul_le {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_indep : iIndepFun t P)
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    {μ M₂ : ℝ} (hμ_pos : 0 < μ) (hμ : ∀ e, ∫ ω, t e ω ∂P ≤ μ)
    (hM₂ : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂)
    {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | 2 * μ * (m : ℝ) ≤ ∑ i ∈ Finset.range m, t (horizEdge d hd i) ω} ≤
      (M₂ / μ ^ 2) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hmean_le : ∑ i ∈ Finset.range m, ∫ ω', t (horizEdge d hd i) ω' ∂P ≤ μ * (m : ℝ) := by
    calc ∑ i ∈ Finset.range m, ∫ ω', t (horizEdge d hd i) ω' ∂P
        ≤ ∑ _i ∈ Finset.range m, μ := Finset.sum_le_sum fun i _ ↦ hμ (horizEdge d hd i)
      _ = μ * (m : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsub : {ω | 2 * μ * (m : ℝ) ≤ ∑ i ∈ Finset.range m, t (horizEdge d hd i) ω} ⊆
      {ω | (∑ i ∈ Finset.range m, ∫ ω', t (horizEdge d hd i) ω' ∂P) + μ * (m : ℝ) ≤
        ∑ i ∈ Finset.range m, t (horizEdge d hd i) ω} := by
    intro ω (hω : 2 * μ * (m : ℝ) ≤ _)
    exact (by linarith : _ ≤ 2 * μ * (m : ℝ)).trans hω
  calc P.real {ω | 2 * μ * (m : ℝ) ≤ ∑ i ∈ Finset.range m, t (horizEdge d hd i) ω}
      ≤ P.real {ω | (∑ i ∈ Finset.range m, ∫ ω', t (horizEdge d hd i) ω' ∂P) + μ * (m : ℝ) ≤
          ∑ i ∈ Finset.range m, t (horizEdge d hd i) ω} := measureReal_mono hsub
    _ ≤ ((Finset.range m).card : ℝ) * M₂ / (μ * (m : ℝ)) ^ 2 :=
        measureReal_horizEdge_sum_ge_le hd ht_indep ht_sq hM₂ (Finset.range m)
          (mul_pos hμ_pos hm_pos)
    _ = (M₂ / μ ^ 2) / (m : ℝ) := by
        rw [Finset.card_range]
        field_simp

end HorizontalChebyshev

/-! ### Section 4: Linear Scaling, Variance, and Truncation Bounds -/

section ScalingVarianceAndTruncation

private lemma sum_inv_sq_Ioc_le {R₀ k : ℕ} (hR₀ : 1 ≤ R₀) :
    ∑ r ∈ Finset.Ioc R₀ k, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (R₀ : ℝ) := by
  by_cases hk : R₀ ≤ k
  · set m : ℕ := k - R₀
    have hIoc : Finset.Ioc R₀ k = (Finset.range m).image (fun i ↦ R₀ + i + 1) := by
      ext r
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr
        exact ⟨r - R₀ - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hIoc, Finset.sum_image (fun i _ j _ hij ↦ by omega)]
    let f : ℕ → ℝ := fun i ↦ 1 / ((R₀ + i : ℕ) : ℝ)
    calc ∑ i ∈ Finset.range m, (1 : ℝ) / ((R₀ + i + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ i ∈ Finset.range m, (f i - f (i + 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have ha : (0 : ℝ) < ((R₀ + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hb : (0 : ℝ) < ((R₀ + i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hab : ((R₀ + i + 1 : ℕ) : ℝ) = ((R₀ + i : ℕ) : ℝ) + 1 := by push_cast; ring
          have hstep : f i - f (i + 1) =
              1 / (((R₀ + i : ℕ) : ℝ) * ((R₀ + i + 1 : ℕ) : ℝ)) := by
            dsimp only [f]
            have hcast : ((R₀ + (i + 1) : ℕ) : ℝ) = ((R₀ + i + 1 : ℕ) : ℝ) := rfl
            rw [hcast, hab]
            field_simp
            ring
          rw [hstep]
          refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
          nlinarith
      _ = f 0 - f m := Finset.sum_range_sub' f m
      _ ≤ f 0 := sub_le_self _ (by dsimp only [f]; positivity)
      _ = 1 / (R₀ : ℝ) := by simp [f]
  · have hEmpty : Finset.Ioc R₀ k = ∅ := by
      ext r
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hEmpty, Finset.sum_empty]
    positivity

private lemma exp_neg_quarter_le_sixteen_div {m : ℕ} (hm : 1 ≤ m) :
    4 * Real.exp (-(1 / 4 : ℝ) * (m : ℝ)) ≤ 16 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (m : ℝ) / 4 ≤ Real.exp ((1 / 4 : ℝ) * (m : ℝ)) := by
    linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * (m : ℝ))]
  have hneg : -(1 / 4 : ℝ) * (m : ℝ) = -((1 / 4 : ℝ) * (m : ℝ)) := by ring
  rw [hneg, Real.exp_neg]
  have hinv : (Real.exp ((1 / 4 : ℝ) * (m : ℝ)))⁻¹ ≤ 4 / (m : ℝ) := by
    have h := inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) / 4) h1
    simpa [inv_div] using h
  calc 4 * (Real.exp ((1 / 4 : ℝ) * (m : ℝ)))⁻¹ ≤ 4 * (4 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 16 / (m : ℝ) := by ring

private lemma integral_nat_card_eq_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℕ} {k : ℕ} (hN_le : ∀ ω, N ω ≤ k)
    (hN_meas : Measurable (fun ω ↦ (N ω : ℝ))) :
    ∫ ω, (N ω : ℝ) ∂P = ∑ r ∈ Finset.Icc 1 k, P.real {ω | r ≤ N ω} := by
  have hset_meas : ∀ r : ℕ, MeasurableSet {ω | r ≤ N ω} := fun r ↦ by
    have : {ω | r ≤ N ω} = {ω | (r : ℝ) ≤ (N ω : ℝ)} := by ext ω; simp
    rw [this]
    exact measurableSet_le measurable_const hN_meas
  have hlayer_pt : ∀ ω, (N ω : ℝ) =
      ∑ r ∈ Finset.Icc 1 k, {ω' | r ≤ N ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    have hboole : ∀ r : ℕ, {ω' | r ≤ N ω'}.indicator (fun _ ↦ (1 : ℝ)) ω =
        if r ≤ N ω then 1 else 0 := fun r ↦ by
      by_cases h : r ≤ N ω <;> simp [h]
    simp_rw [hboole, Finset.sum_boole]
    have hfilt : (Finset.Icc 1 k).filter (fun r ↦ r ≤ N ω) = Finset.Icc 1 (N ω) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hN_le ω
      omega
    rw [hfilt, Nat.card_Icc]
    have : N ω + 1 - 1 = N ω := by omega
    rw [this]
  rw [funext hlayer_pt, integral_finsetSum _ fun r _ ↦
    (integrable_const (1 : ℝ)).indicator (hset_meas r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_indicator_const _ (hset_meas r), smul_eq_mul, mul_one]

private lemma sum_Icc_le_linear_of_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℕ} {L₀ n k : ℕ} (hn1 : 1 ≤ n) (hL₀ : 1 ≤ L₀)
    {K : ℝ} (hK : 0 ≤ K)
    (htail : ∀ r ∈ Finset.Ioc (L₀ * n) k,
      P.real {ω | r ≤ N ω} ≤ 4 * (3 / 4 : ℝ) ^ r + K * (n : ℝ) / (r : ℝ) ^ 2) :
    ∑ r ∈ Finset.Icc 1 k, P.real {ω | r ≤ N ω} ≤ ((L₀ : ℝ) + 16 + K) * (n : ℝ) := by
  set R₀ : ℕ := L₀ * n
  have hR₀_ge_n : n ≤ R₀ := Nat.le_mul_of_pos_left n hL₀
  have hR₀_ge_1 : 1 ≤ R₀ := hn1.trans hR₀_ge_n
  have hsub_union : Finset.Icc 1 k ⊆ Finset.Icc 1 R₀ ∪ Finset.Ioc R₀ k := fun r hr ↦ by
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hr ⊢
    omega
  have hdisj : Disjoint (Finset.Icc 1 R₀) (Finset.Ioc R₀ k) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
  have hsplit : ∑ r ∈ Finset.Icc 1 k, P.real {ω | r ≤ N ω} ≤
      (R₀ : ℝ) + ∑ r ∈ Finset.Ioc R₀ k, P.real {ω | r ≤ N ω} := by
    calc ∑ r ∈ Finset.Icc 1 k, P.real {ω | r ≤ N ω}
        ≤ ∑ r ∈ Finset.Icc 1 R₀ ∪ Finset.Ioc R₀ k, P.real {ω | r ≤ N ω} :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ measureReal_nonneg
      _ = (∑ r ∈ Finset.Icc 1 R₀, P.real {ω | r ≤ N ω}) +
            ∑ r ∈ Finset.Ioc R₀ k, P.real {ω | r ≤ N ω} := Finset.sum_union hdisj
      _ ≤ (∑ _r ∈ Finset.Icc 1 R₀, (1 : ℝ)) +
            ∑ r ∈ Finset.Ioc R₀ k, P.real {ω | r ≤ N ω} := by
          gcongr with r _
          exact measureReal_le_one P _
      _ = (R₀ : ℝ) + ∑ r ∈ Finset.Ioc R₀ k, P.real {ω | r ≤ N ω} := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : R₀ + 1 - 1 = R₀ := by omega
          rw [this]
  have hgeom_sum : ∑ r ∈ Finset.Ioc R₀ k, 4 * (3 / 4 : ℝ) ^ r ≤ 16 := by
    have hsum_all : Summable (fun r : ℕ ↦ 4 * (3 / 4 : ℝ) ^ r) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    calc ∑ r ∈ Finset.Ioc R₀ k, 4 * (3 / 4 : ℝ) ^ r
        ≤ ∑' r : ℕ, 4 * (3 / 4 : ℝ) ^ r :=
          hsum_all.sum_le_tsum (Finset.Ioc R₀ k) fun _ _ ↦ by positivity
      _ = 16 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hquad_sum : ∑ r ∈ Finset.Ioc R₀ k, K * (n : ℝ) / (r : ℝ) ^ 2 ≤ K := by
    have hrew : ∀ r : ℕ, K * (n : ℝ) / (r : ℝ) ^ 2 = K * (n : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) :=
      fun _ ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1_le : 1 / (R₀ : ℝ) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (Nat.cast_le.mpr hR₀_ge_n)
    calc K * (n : ℝ) * ∑ r ∈ Finset.Ioc R₀ k, (1 : ℝ) / (r : ℝ) ^ 2
        ≤ K * (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left ((sum_inv_sq_Ioc_le hR₀_ge_1).trans h1_le)
            (mul_nonneg hK hn_pos.le)
      _ = K := by field_simp
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  calc ∑ r ∈ Finset.Icc 1 k, P.real {ω | r ≤ N ω}
      ≤ (R₀ : ℝ) + ∑ r ∈ Finset.Ioc R₀ k,
          (4 * (3 / 4 : ℝ) ^ r + K * (n : ℝ) / (r : ℝ) ^ 2) :=
        hsplit.trans (by gcongr with r hr; exact htail r hr)
    _ = (L₀ : ℝ) * (n : ℝ) + (∑ r ∈ Finset.Ioc R₀ k, 4 * (3 / 4 : ℝ) ^ r) +
          ∑ r ∈ Finset.Ioc R₀ k, K * (n : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib]; dsimp only [R₀]; push_cast; ring
    _ ≤ (L₀ : ℝ) * (n : ℝ) + 16 + K := by linarith
    _ ≤ ((L₀ : ℝ) + 16 + K) * (n : ℝ) := by nlinarith

/-- **Linear variance bound for $k$-constrained passage times**: under uniform non-atomicity at $0$
and uniformly bounded second moments, there exists $C > 0$ depending only on $(d, P, t)$ such that
$\mathrm{Var}(T_n(k)) \le C n$ for all $n \le k$. -/
theorem exists_variance_constrainedPassageTime_le {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    ∃ C > 0, ∀ ⦃n k : ℕ⦄, n ≤ k →
      variance (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) P ≤ C * (n : ℝ) := by
  obtain ⟨hbdd₁, hμ_pos, hμ₂_pos⟩ := bddAbove_and_pos_iSup_moment hd ht_meas ht_pos ht_sq hμ₂
  set μ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P
  set M₂ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P
  have hμ_le : ∀ e, ∫ ω, t e ω ∂P ≤ μ := le_ciSup hbdd₁
  have hM₂_le : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂ := le_ciSup hμ₂
  obtain ⟨β, hβ_pos, _, hpath⟩ :=
    exists_walkPassageTime_le_exp_dim hd ht_meas ht_indep ht_pos ht_sq hμ₂
  set L₀ : ℕ := ⌈3 * μ / β⌉₊ + 1
  set C_N : ℝ := (L₀ : ℝ) + 16 + 9 * M₂ / (4 * β ^ 2)
  refine ⟨M₂ * C_N, mul_pos hμ₂_pos (by positivity), ?_⟩
  intro n k hnk
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hae_zero : (fun ω ↦ constrainedPassageTime d hd 0 k (fun e ↦ t e ω)) =ᵐ[P] 0 := by
      filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
      have h0 := constrainedPassageTime_nonneg d hd 0 k hω
      have hle := constrainedPassageTime_le_horizSum d hd hnk (fun e ↦ t e ω)
      simp only [Finset.range_zero, Finset.sum_empty] at hle
      exact le_antisymm hle h0
    rw [variance_congr hae_zero, variance_zero]
    simp
  · let ι := boxEdgeFinset d k
    set 𝒮 := constrainedPathEdgeSets d hd n k
    have h𝒮 : 𝒮.Nonempty := constrainedPathEdgeSets_nonempty d hd hnk
    set w : ι → Ω → ℝ := fun e ω ↦ t e.1 ω
    have hw_meas : ∀ e : ι, Measurable (w e) := fun e ↦ ht_meas e.1
    have hw_indep : iIndepFun w P := ht_indep.precomp Subtype.val_injective
    have hw0 : ∀ e : ι, ∀ᵐ ω ∂P, 0 ≤ w e ω := fun e ↦
      (ae_pos_single_of_tendsto_iSup_le ht_pos e.1).mono fun _ h ↦ h.le
    have hw2 : ∀ e : ι, MemLp (w e) 2 P := fun e ↦ ht_sq e.1
    have hM₂_sub : ∀ e : ι, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂ := fun e ↦ hM₂_le e.1
    have hfun_eq : (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) =
        fun ω ↦ minWeightSum 𝒮 h𝒮 (fun e ↦ w e ω) := by
      ext ω
      rw [constrainedPassageTime_eq_min'_edgeSets d hd hnk, ← minWeightSum_def]
    rw [hfun_eq]
    refine (variance_minWeightSum_le_of_iIndepFun hw_meas hw_indep hw0 hw2 hμ₂_pos.le
      hM₂_sub 𝒮 h𝒮).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hμ₂_pos.le
    set N_nk : Ω → ℕ := fun ω ↦ (argMinWeightSum 𝒮 h𝒮 (fun e ↦ w e ω)).card
    have hcard_le_k : ∀ S ∈ 𝒮, S.card ≤ k := fun S hS ↦ by
      obtain ⟨p, hp, hScard, _⟩ := exists_path_of_mem_constrainedPathEdgeSets hS
      exact hScard ▸ (mem_constrainedPathFinset.mp hp).2
    have hN_le_k : ∀ ω, N_nk ω ≤ k := fun ω ↦ argMinWeightSum_card_le h𝒮 hcard_le_k _
    have hN_meas : Measurable (fun ω ↦ (N_nk ω : ℝ)) :=
      (measurable_card_argMinWeightSum 𝒮 h𝒮).comp (Measurable.of_eval hw_meas)
    rw [integral_nat_card_eq_sum_Icc hN_le_k hN_meas]
    refine sum_Icc_le_linear_of_tail_bound hn_pos (by omega) (by positivity) fun r hr ↦ ?_
    have hr_gt : L₀ * n < r := (Finset.mem_Ioc.mp hr).1
    have hβr_ge : 3 * μ * (n : ℝ) ≤ β * (r : ℝ) := by
      have hL₀_ge : 3 * μ / β ≤ (L₀ : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [L₀]; push_cast; linarith)
      have hmul : 3 * μ ≤ (L₀ : ℝ) * β := (div_le_iff₀ hβ_pos).mp hL₀_ge
      have hr_ge : (L₀ : ℝ) * (n : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_gt.le
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    set Bad_r : Set Ω := {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
      p.IsPath ∧ r ≤ p.length ∧ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)}
    set Horiz_r : Set Ω := {ω | β * (r : ℝ) ≤ ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω}
    set Null0 : Set Ω := {ω | ¬ ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω}
    have hNull0 : P Null0 = 0 := (ae_iff).mp (ae_forall_nonneg_of_tendsto_iSup_le ht_pos)
    have hinc : {ω | r ≤ N_nk ω} ⊆ Null0 ∪ Bad_r ∪ Horiz_r := by
      intro ω (hω : r ≤ N_nk ω)
      by_cases h0 : ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω
      · obtain ⟨p, hp, hScard, hSsum⟩ :=
          exists_path_of_mem_constrainedPathEdgeSets (argMinWeightSum_mem 𝒮 h𝒮 (fun e ↦ w e ω))
        have hp_path : p.IsPath := (mem_constrainedPathFinset.mp hp).1
        have hp_len : r ≤ p.length := by rwa [← hScard]
        have hp_wt : walkPassageTime (fun e ↦ t e ω) p =
            constrainedPassageTime d hd n k (fun e ↦ t e ω) := by
          rw [← hSsum (fun e ↦ t e ω), sum_argMinWeightSum_eq_minWeightSum, ← congr_fun hfun_eq ω]
        by_cases hlt : walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)
        · exact Or.inl (Or.inr ⟨axisTarget d hd n, p, hp_path, hp_len, hlt⟩)
        · refine Or.inr ?_
          have h1 : β * (r : ℝ) ≤ β * (p.length : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp_len) hβ_pos.le
          exact (h1.trans (le_of_not_ge hlt)).trans
            (hp_wt.le.trans (constrainedPassageTime_le_horizSum d hd hnk (fun e ↦ t e ω)))
      · exact Or.inl (Or.inl h0)
    have hHoriz_le : P.real Horiz_r ≤ (9 * M₂ / (4 * β ^ 2)) * (n : ℝ) / (r : ℝ) ^ 2 := by
      set z : ℝ := (2 / 3 : ℝ) * β * (r : ℝ)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hz_pos : 0 < z := by positivity
      have hmean_le : ∑ i ∈ Finset.range n, ∫ ω', t (horizEdge d hd i) ω' ∂P ≤ μ * (n : ℝ) := by
        calc ∑ i ∈ Finset.range n, ∫ ω', t (horizEdge d hd i) ω' ∂P
            ≤ ∑ _i ∈ Finset.range n, μ := Finset.sum_le_sum fun i _ ↦ hμ_le (horizEdge d hd i)
          _ = μ * (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      have hsub_z : Horiz_r ⊆
          {ω | (∑ i ∈ Finset.range n, ∫ ω', t (horizEdge d hd i) ω' ∂P) + z ≤
            ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω} :=
        fun _ (hω : β * (r : ℝ) ≤ _) ↦ (by dsimp only [z]; linarith : _ ≤ β * (r : ℝ)).trans hω
      calc P.real Horiz_r
          ≤ P.real {ω | (∑ i ∈ Finset.range n, ∫ ω', t (horizEdge d hd i) ω' ∂P) + z ≤
              ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω} := measureReal_mono hsub_z
        _ ≤ ((Finset.range n).card : ℝ) * M₂ / z ^ 2 :=
            measureReal_horizEdge_sum_ge_le hd ht_indep ht_sq hM₂_le (Finset.range n) hz_pos
        _ = (9 * M₂ / (4 * β ^ 2)) * (n : ℝ) / (r : ℝ) ^ 2 := by
            rw [Finset.card_range]; dsimp only [z]; field_simp; ring
    exact (measureReal_le_add_of_subset_null_union hinc hNull0).trans
      (add_le_add (rootedLongPath_measureReal_le_of_path_bound hd hpath r) hHoriz_le)

private lemma measureReal_two_sided_raw {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    {μ M₂ β : ℝ} (hμ_pos : 0 < μ) (hβ_pos : 0 < β)
    (hμ_le : ∀ e, ∫ ω, t e ω ∂P ≤ μ) (hM₂_le : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂)
    (hpath_exp : ∀ R : ℕ,
      P.real {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
        p.IsPath ∧ R ≤ p.length ∧
          walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)} ≤
        4 * Real.exp (-(1 / 4 : ℝ) * (R : ℝ)))
    {n k : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    1 - (16 + M₂ / μ ^ 2) / (n : ℝ) ≤
      P.real {ω | β * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∧
        unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
          constrainedPassageTime d hd n k (fun e ↦ t e ω) ∧
        constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ 2 * μ * (n : ℝ)} := by
  set Good : Set Ω := {ω | β * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∧
    unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
      constrainedPassageTime d hd n k (fun e ↦ t e ω) ∧
    constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ 2 * μ * (n : ℝ)}
  have hGood_meas : MeasurableSet Good := by
    have hm_u := measurable_unconstrainedPassageTime_comp hd n ht_meas
    have hm_c := measurable_constrainedPassageTime_comp hd n k ht_meas
    exact (measurableSet_le measurable_const hm_u).inter
      ((measurableSet_le hm_u hm_c).inter (measurableSet_le hm_c measurable_const))
  set Null0 : Set Ω := {ω | ¬ ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω}
  set Bad_n : Set Ω := {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
    p.IsPath ∧ n ≤ p.length ∧ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)}
  set Horiz_n : Set Ω := {ω | 2 * μ * (n : ℝ) ≤ ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω}
  have hNull0 : P Null0 = 0 := (ae_iff).mp (ae_forall_nonneg_of_tendsto_iSup_le ht_pos)
  have hcompl_sub : Goodᶜ ⊆ Null0 ∪ Bad_n ∪ Horiz_n := by
    intro ω hω
    by_cases h0 : ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω
    · by_cases hbad : ω ∈ Bad_n
      · exact Or.inl (Or.inr hbad)
      · refine Or.inr ?_
        by_contra hnot_h
        apply hω
        refine ⟨?_, unconstrainedPassageTime_le_constrainedPassageTime d hd hnk h0, ?_⟩
        · refine le_unconstrainedPassageTime_of_forall_path_ge d hd n h0 fun p hp ↦ ?_
          have hlen : n ≤ p.length := le_length_of_walk_axisTarget p
          have hgt : ¬ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ) :=
            fun hle ↦ hbad ⟨axisTarget d hd n, p, hp, hlen, hle⟩
          exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) hβ_pos.le).trans
            (le_of_not_ge hgt)
        · exact (constrainedPassageTime_le_horizSum d hd hnk (fun e ↦ t e ω)).trans
            (le_of_not_ge hnot_h)
    · exact Or.inl (Or.inl h0)
  have hP_compl : P.real Goodᶜ ≤ (16 + M₂ / μ ^ 2) / (n : ℝ) := by
    have hreal := measureReal_le_add_of_subset_null_union hcompl_sub hNull0
    have hBad_le : P.real Bad_n ≤ 16 / (n : ℝ) :=
      (hpath_exp n).trans (exp_neg_quarter_le_sixteen_div hn1)
    have hHoriz_le : P.real Horiz_n ≤ (M₂ / μ ^ 2) / (n : ℝ) :=
      measureReal_horizSum_ge_two_mul_le hd ht_indep ht_sq hμ_pos hμ_le hM₂_le hn1
    calc P.real Goodᶜ ≤ 16 / (n : ℝ) + (M₂ / μ ^ 2) / (n : ℝ) :=
          hreal.trans (add_le_add hBad_le hHoriz_le)
      _ = (16 + M₂ / μ ^ 2) / (n : ℝ) := by ring
  linarith [measureReal_add_compl P hGood_meas]

private lemma exists_const_le_integral_unconstrainedPassageTime {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    {β : ℝ} (hβ_pos : 0 < β)
    (hpath_exp : ∀ R : ℕ,
      P.real {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
        p.IsPath ∧ R ≤ p.length ∧
          walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)} ≤
        4 * Real.exp (-(1 / 4 : ℝ) * (R : ℝ))) :
    ∃ c₀ > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₀ ≤ ∫ ω, unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∂P := by
  set B64 : ℕ := (boxEdgeFinset d 64).card
  have hbot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hq64_pos : (0 : ℝ) < 1 / (4 * ((B64 : ℝ) + 1)) := by positivity
  obtain ⟨η₁, hη₁_lt, hη₁_pos⟩ :=
    ((ht_pos.eventually (gt_mem_nhds hq64_pos)).and self_mem_nhdsWithin).exists
  set γ₀ : ℝ := min β η₁
  have hγ₀_pos : 0 < γ₀ := lt_min hβ_pos hη₁_pos
  refine ⟨γ₀ / 2, by positivity, fun {n} hn1 ↦ ?_⟩
  set Ev : Set Ω := {ω | γ₀ ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω)}
  have hEv_meas : MeasurableSet Ev :=
    measurableSet_le measurable_const (measurable_unconstrainedPassageTime_comp hd n ht_meas)
  set Null0 : Set Ω := {ω | ¬ ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω}
  set Bad64 : Set Ω := {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
    p.IsPath ∧ 64 ≤ p.length ∧ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)}
  set SmallBox : Set Ω := ⋃ e ∈ boxEdgeFinset d 64, {ω | t e ω ≤ η₁}
  have hNull0 : P Null0 = 0 := (ae_iff).mp (ae_forall_nonneg_of_tendsto_iSup_le ht_pos)
  have hEv_compl : Evᶜ ⊆ Null0 ∪ Bad64 ∪ SmallBox := by
    intro ω hω
    by_cases h0 : ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω
    · by_cases hbad : ω ∈ Bad64
      · exact Or.inl (Or.inr hbad)
      · refine Or.inr ?_
        by_contra hnot_box
        apply hω
        refine le_unconstrainedPassageTime_of_forall_path_ge d hd n h0 fun p hp ↦ ?_
        by_cases hlen64 : 64 ≤ p.length
        · have hgt : ¬ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ) :=
            fun hle ↦ hbad ⟨axisTarget d hd n, p, hp, hlen64, hle⟩
          have h1 : γ₀ ≤ β * (p.length : ℝ) :=
            (min_le_left _ _).trans
              (le_mul_of_one_le_right hβ_pos.le (Nat.one_le_cast.mpr (by omega)))
          exact h1.trans (le_of_not_ge hgt)
        · have hsub_box := walkEdgeFinset_subset_boxEdgeFinset p (by omega : p.length ≤ 64)
          have hcard_pos : 0 < (walkEdgeFinset p).card := by
            rw [card_walkEdgeFinset_of_isPath hp]
            exact lt_of_lt_of_le Nat.zero_lt_one (hn1.trans (le_length_of_walk_axisTarget p))
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hcard_pos
          have he₀_gt : η₁ < t e₀ ω := by
            by_contra hle
            exact hnot_box (Set.mem_biUnion (hsub_box he₀) (not_lt.mp hle))
          rw [walkPassageTime_eq_sum_walkEdgeFinset _ hp]
          exact (min_le_right _ _).trans
            (he₀_gt.le.trans (Finset.single_le_sum (fun e _ ↦ h0 e) he₀))
    · exact Or.inl (Or.inl h0)
  have hSmall_le : P SmallBox ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    calc P SmallBox
        ≤ ∑ e ∈ boxEdgeFinset d 64, P {ω | t e ω ≤ η₁} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _e ∈ boxEdgeFinset d 64, ENNReal.ofReal (1 / (4 * ((B64 : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal
            ((le_ciSup (bddAbove_range_measureReal P fun e' ↦ {ω | t e' ω ≤ η₁}) e).trans
              hη₁_lt.le)
      _ = ENNReal.ofReal ((B64 : ℝ) / (4 * ((B64 : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast B64,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg B64)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) B64]
  have hP_Ev_compl : P.real Evᶜ ≤ 1 / 2 := by
    have hreal := measureReal_le_add_of_subset_null_union hEv_compl hNull0
    have hBad64_le : P.real Bad64 ≤ 1 / 4 := by
      have h := (hpath_exp 64).trans (exp_neg_quarter_le_sixteen_div (by norm_num : 1 ≤ 64))
      norm_num at h
      exact h
    have hSmall_real : P.real SmallBox ≤ 1 / 4 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSmall_le).trans (by norm_num)
    linarith
  have hP_Ev : 1 / 2 ≤ P.real Ev := by linarith [measureReal_add_compl P hEv_meas]
  have hu_int : Integrable (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P :=
    integrable_unconstrainedPassageTime hd n ht_meas
      (fun e ↦ (ae_pos_single_of_tendsto_iSup_le ht_pos e).mono fun _ h ↦ h.le)
      (fun e ↦ (ht_sq e).integrable one_le_two)
  have hind_int : Integrable (Ev.indicator (fun _ ↦ γ₀)) P :=
    (integrable_const γ₀).indicator hEv_meas
  have hind_le : ∀ᵐ ω ∂P,
      Ev.indicator (fun _ ↦ γ₀) ω ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) := by
    filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
    by_cases hmem : ω ∈ Ev
    · rw [Set.indicator_of_mem hmem]; exact hmem
    · rw [Set.indicator_of_notMem hmem]; exact unconstrainedPassageTime_nonneg d hd n hω
  have hint_le := integral_mono_ae hind_int hu_int hind_le
  rw [integral_indicator_const _ hEv_meas, smul_eq_mul] at hint_le
  nlinarith

/-- **Linear scaling and variance bounds for $T_n$ and $T_n(k)$**: under uniform non-atomicity at
$0$ and uniformly bounded second moments, there exist constants $C_1, C_2 > 0$ depending only on
$(d, P, t)$ such that for every $n \ge 1$ and $k \ge n$:
1. $\mathbb{P}(C_1 n \le T_n \le T_n(k) \le C_2 n) \ge 1 - C_2 / n$,
2. $\mathrm{Var}(T_n(k)) \le C_2 n$, and
3. $C_1 n \le \mathbb{E}[T_n] \le \mathbb{E}[T_n(k)] \le C_2 n$. -/
theorem exists_passageTime_linear_bounds {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃n k : ℕ⦄, 1 ≤ n → n ≤ k →
      (1 - C₂ / (n : ℝ) ≤
        P.real {ω | C₁ * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∧
          unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
            constrainedPassageTime d hd n k (fun e ↦ t e ω) ∧
          constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ C₂ * (n : ℝ)}) ∧
      variance (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) P ≤ C₂ * (n : ℝ) ∧
      (C₁ * (n : ℝ) ≤ ∫ ω, unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∂P ∧
        ∫ ω, unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∂P ≤
          ∫ ω, constrainedPassageTime d hd n k (fun e ↦ t e ω) ∂P ∧
        ∫ ω, constrainedPassageTime d hd n k (fun e ↦ t e ω) ∂P ≤ C₂ * (n : ℝ)) := by
  obtain ⟨hbdd₁, hμ_pos, _⟩ := bddAbove_and_pos_iSup_moment hd ht_meas ht_pos ht_sq hμ₂
  set μ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P
  set M₂ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P
  have hμ_le : ∀ e, ∫ ω, t e ω ∂P ≤ μ := le_ciSup hbdd₁
  have hM₂_le : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂ := le_ciSup hμ₂
  obtain ⟨β, hβ_pos, _, hpath_exp⟩ :=
    exists_rootedPath_lower_tail_le_exp hd ht_meas ht_indep ht_pos ht_sq hμ₂
  obtain ⟨C_var, hC_var_pos, hvar_bound⟩ :=
    exists_variance_constrainedPassageTime_le hd ht_meas ht_indep ht_pos ht_sq hμ₂
  obtain ⟨c₀, hc₀_pos, hexp_ge_const⟩ :=
    exists_const_le_integral_unconstrainedPassageTime hd ht_meas ht_pos ht_sq hβ_pos hpath_exp
  set D_dev : ℝ := 16 + M₂ / μ ^ 2
  have hM₂_nonneg : 0 ≤ M₂ :=
    (integral_nonneg fun ω ↦ sq_nonneg (t (horizEdge d hd 0) ω)).trans (hM₂_le (horizEdge d hd 0))
  have hD_dev_pos : 0 < D_dev := by positivity
  set N₀ : ℕ := 2 * ⌈D_dev⌉₊ + 1
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by positivity)
  set C₁ : ℝ := min (β / 2) (c₀ / (N₀ : ℝ))
  set C₂ : ℝ := max (max D_dev (2 * μ)) C_var
  have hC₁_pos : 0 < C₁ := lt_min (by positivity) (by positivity)
  have hC₂_pos : 0 < C₂ := lt_max_of_lt_left (lt_max_of_lt_left hD_dev_pos)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, ?_⟩
  intro n k hn1 hnk
  have hC₁_le_β : C₁ ≤ β := (min_le_left _ _).trans (by linarith)
  have h2μ_le_C₂ : 2 * μ ≤ C₂ := (le_max_right D_dev (2 * μ)).trans (le_max_left _ _)
  have hD_le_C₂ : D_dev ≤ C₂ := (le_max_left D_dev (2 * μ)).trans (le_max_left _ _)
  have hvar_le_C₂ : C_var ≤ C₂ := le_max_right _ _
  have hdev_n :=
    measureReal_two_sided_raw hd ht_meas ht_indep ht_pos ht_sq hμ_pos hβ_pos hμ_le hM₂_le
      hpath_exp hn1 hnk
  refine ⟨?_, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdiv_le : D_dev / (n : ℝ) ≤ C₂ / (n : ℝ) :=
      div_le_div_of_nonneg_right hD_le_C₂ hn_pos.le
    have hsub_ev :
        {ω | β * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∧
          unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
            constrainedPassageTime d hd n k (fun e ↦ t e ω) ∧
          constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ 2 * μ * (n : ℝ)} ⊆
        {ω | C₁ * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∧
          unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
            constrainedPassageTime d hd n k (fun e ↦ t e ω) ∧
          constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ C₂ * (n : ℝ)} := by
      rintro ω ⟨h1, h2, h3⟩
      exact ⟨(mul_le_mul_of_nonneg_right hC₁_le_β hn_pos.le).trans h1, h2,
        h3.trans (mul_le_mul_of_nonneg_right h2μ_le_C₂ hn_pos.le)⟩
    have hmono : P.real {ω | β * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∧
          unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
            constrainedPassageTime d hd n k (fun e ↦ t e ω) ∧
          constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ 2 * μ * (n : ℝ)} ≤
        P.real {ω | C₁ * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∧
          unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
            constrainedPassageTime d hd n k (fun e ↦ t e ω) ∧
          constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ C₂ * (n : ℝ)} :=
      measureReal_mono hsub_ev
    dsimp only [D_dev] at hdiv_le
    linarith
  · exact (hvar_bound hnk).trans (mul_le_mul_of_nonneg_right hvar_le_C₂ (Nat.cast_nonneg n))
  · have hu_int : Integrable (fun ω ↦ unconstrainedPassageTime d hd n (fun e ↦ t e ω)) P :=
      integrable_unconstrainedPassageTime hd n ht_meas
        (fun e ↦ (ae_pos_single_of_tendsto_iSup_le ht_pos e).mono fun _ h ↦ h.le)
        (fun e ↦ (ht_sq e).integrable one_le_two)
    have hc_int : Integrable (fun ω ↦ constrainedPassageTime d hd n k (fun e ↦ t e ω)) P :=
      integrable_constrainedPassageTime hd n k ht_meas
        (fun e ↦ (ht_sq e).integrable one_le_two)
    have huc_ae : ∀ᵐ ω ∂P,
        unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≤
          constrainedPassageTime d hd n k (fun e ↦ t e ω) := by
      filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
      exact unconstrainedPassageTime_le_constrainedPassageTime d hd hnk hω
    refine ⟨?_, integral_mono_ae hu_int hc_int huc_ae, ?_⟩
    · by_cases hnN : N₀ ≤ n
      · set Ev_n : Set Ω := {ω | β * (n : ℝ) ≤ unconstrainedPassageTime d hd n (fun e ↦ t e ω)}
        have hEv_meas : MeasurableSet Ev_n :=
          measurableSet_le measurable_const (measurable_unconstrainedPassageTime_comp hd n ht_meas)
        have hEv_prob : 1 / 2 ≤ P.real Ev_n := by
          have hprob : 1 - D_dev / (n : ℝ) ≤ P.real Ev_n :=
            hdev_n.trans (measureReal_mono fun _ h ↦ h.1)
          have hD_le_N₀ : 2 * D_dev ≤ (N₀ : ℝ) := by
            have hc : D_dev ≤ (⌈D_dev⌉₊ : ℝ) := Nat.le_ceil _
            dsimp only [N₀]; push_cast; linarith
          have hn_ge : 2 * D_dev ≤ (n : ℝ) := hD_le_N₀.trans (Nat.cast_le.mpr hnN)
          have hdiv_half : D_dev / (n : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn1) (by norm_num)]
            linarith
          linarith
        have hind_int : Integrable (Ev_n.indicator (fun _ ↦ β * (n : ℝ))) P :=
          (integrable_const _).indicator hEv_meas
        have hind_le : ∀ᵐ ω ∂P,
            Ev_n.indicator (fun _ ↦ β * (n : ℝ)) ω ≤
              unconstrainedPassageTime d hd n (fun e ↦ t e ω) := by
          filter_upwards [ae_forall_nonneg_of_tendsto_iSup_le ht_pos] with ω hω
          by_cases hmem : ω ∈ Ev_n
          · rw [Set.indicator_of_mem hmem]; exact hmem
          · rw [Set.indicator_of_notMem hmem]; exact unconstrainedPassageTime_nonneg d hd n hω
        have hint_le := integral_mono_ae hind_int hu_int hind_le
        rw [integral_indicator_const _ hEv_meas, smul_eq_mul] at hint_le
        have hβn0 : 0 ≤ β * (n : ℝ) := by positivity
        have hhalf : (1 / 2) * (β * (n : ℝ)) ≤ P.real Ev_n * (β * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hEv_prob hβn0
        have hC₁_le : C₁ * (n : ℝ) ≤ (β / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
        linarith
      · have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (by omega)
        have hC₁_le : C₁ ≤ c₀ / (N₀ : ℝ) := min_le_right _ _
        calc C₁ * (n : ℝ) ≤ (c₀ / (N₀ : ℝ)) * (N₀ : ℝ) :=
              mul_le_mul hC₁_le hn_le (Nat.cast_nonneg n) (by positivity)
          _ = c₀ := div_mul_cancel₀ c₀ hN₀_pos.ne'
          _ ≤ ∫ ω, unconstrainedPassageTime d hd n (fun e ↦ t e ω) ∂P := hexp_ge_const hn1
    · have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω) P :=
        integrable_finsetSum _ fun i _ ↦ (ht_sq (horizEdge d hd i)).integrable one_le_two
      have hle_sum : ∫ ω, constrainedPassageTime d hd n k (fun e ↦ t e ω) ∂P ≤
          ∫ ω, (∑ i ∈ Finset.range n, t (horizEdge d hd i) ω) ∂P :=
        integral_mono hc_int hsum_int fun ω ↦
          constrainedPassageTime_le_horizSum d hd hnk (fun e ↦ t e ω)
      rw [integral_finsetSum _ fun i _ ↦ (ht_sq (horizEdge d hd i)).integrable one_le_two]
        at hle_sum
      have hsum_μ : ∑ i ∈ Finset.range n, ∫ ω, t (horizEdge d hd i) ω ∂P ≤ μ * (n : ℝ) := by
        calc ∑ i ∈ Finset.range n, ∫ ω, t (horizEdge d hd i) ω ∂P
            ≤ ∑ _i ∈ Finset.range n, μ := Finset.sum_le_sum fun i _ ↦ hμ_le (horizEdge d hd i)
          _ = μ * (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      have hμ_le_C₂ : μ ≤ C₂ := (by linarith : μ ≤ 2 * μ).trans h2μ_le_C₂
      exact hle_sum.trans (hsum_μ.trans (mul_le_mul_of_nonneg_right hμ_le_C₂ (Nat.cast_nonneg n)))

/-- **Constraint-truncation tail bound**: under uniform non-atomicity at $0$ and uniformly bounded
second moments, there exists $C_3 > 0$ depending only on $(d, P, t)$ such that whenever $k \ge 1$
and $k \ge C_3 n$,
$\mathbb{P}(T_n \ne T_n(k)) \le C_3 / k$. -/
theorem exists_measureReal_unconstrained_ne_constrained_le {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : (intLatticeGraph d).edgeSet → Ω → ℝ}
    (ht_meas : ∀ e, Measurable (t e))
    (ht_indep : iIndepFun t P)
    (ht_pos : Tendsto (fun ε : ℝ ↦ ⨆ e : (intLatticeGraph d).edgeSet, P.real {ω | t e ω ≤ ε})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ht_sq : ∀ e, MemLp (t e) 2 P)
    (hμ₂ : BddAbove (Set.range fun e : (intLatticeGraph d).edgeSet ↦ ∫ ω, (t e ω) ^ 2 ∂P)) :
    ∃ C₃ > 0, ∀ ⦃n k : ℕ⦄, 1 ≤ k → C₃ * (n : ℝ) ≤ (k : ℝ) →
      P.real {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
        constrainedPassageTime d hd n k (fun e ↦ t e ω)} ≤ C₃ / (k : ℝ) := by
  obtain ⟨hbdd₁, hμ_pos, _⟩ := bddAbove_and_pos_iSup_moment hd ht_meas ht_pos ht_sq hμ₂
  set μ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, t e ω ∂P
  set M₂ : ℝ := ⨆ e : (intLatticeGraph d).edgeSet, ∫ ω, (t e ω) ^ 2 ∂P
  have hμ_le : ∀ e, ∫ ω, t e ω ∂P ≤ μ := le_ciSup hbdd₁
  have hM₂_le : ∀ e, ∫ ω, (t e ω) ^ 2 ∂P ≤ M₂ := le_ciSup hμ₂
  obtain ⟨β, hβ_pos, hβ_le_μ, hpath_exp⟩ :=
    exists_rootedPath_lower_tail_le_exp hd ht_meas ht_indep ht_pos ht_sq hμ₂
  set L : ℕ := ⌈3 * μ / β⌉₊ + 1
  have hL_ge_4 : 4 ≤ L := by
    have hdiv3 : (3 : ℝ) ≤ 3 * μ / β := by
      rw [le_div_iff₀ hβ_pos]
      linarith
    have hceil3 : 3 ≤ ⌈3 * μ / β⌉₊ := by exact_mod_cast hdiv3.trans (Nat.le_ceil _)
    omega
  set C₃ : ℝ := max (L : ℝ) (16 + 2 * (L : ℝ) * (M₂ / μ ^ 2))
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC₃_pos : 0 < C₃ := lt_max_of_lt_left hL_pos_real
  refine ⟨C₃, hC₃_pos, ?_⟩
  intro n k hk1 hkC
  set Diff : Set Ω := {ω | unconstrainedPassageTime d hd n (fun e ↦ t e ω) ≠
    constrainedPassageTime d hd n k (fun e ↦ t e ω)}
  set Null0 : Set Ω := {ω | ¬ ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω}
  have hNull0 : P Null0 = 0 := (ae_iff).mp (ae_forall_nonneg_of_tendsto_iSup_le ht_pos)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hsub0 : Diff ⊆ Null0 := by
      intro ω hω h0
      apply hω
      have hu0 := unconstrainedPassageTime_nonneg d hd 0 h0
      have hle_c := unconstrainedPassageTime_le_constrainedPassageTime d hd (Nat.zero_le k) h0
      have hc_le := constrainedPassageTime_le_horizSum d hd (Nat.zero_le k) (fun e ↦ t e ω)
      simp only [Finset.range_zero, Finset.sum_empty] at hc_le
      linarith
    have hP0 : P Diff = 0 := measure_mono_null hsub0 hNull0
    rw [Measure.real, hP0, ENNReal.toReal_zero]
    positivity
  · have hL_le_C₃ : (L : ℝ) ≤ C₃ := le_max_left _ _
    have hLn_real : (L : ℝ) * (n : ℝ) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_right hL_le_C₃ (Nat.cast_nonneg n)).trans hkC
    have hLn : L * n ≤ k := by exact_mod_cast hLn_real
    have hnk : n ≤ k := (Nat.le_mul_of_pos_left n (by omega : 0 < L)).trans hLn
    set m : ℕ := k / L
    have hnm : n ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by linarith [hLn])
    have hm1 : 1 ≤ m := (Nat.succ_le_of_lt hn_pos).trans hnm
    have hLm_le_k : L * m ≤ k := Nat.mul_div_le k L
    have hk_lt : k < 2 * L * m := by
      have hdiv := Nat.div_add_mod k L
      have hmod := Nat.mod_lt k (by omega : 0 < L)
      calc k = L * m + k % L := by dsimp only [m]; omega
        _ < L * m + L := by omega
        _ ≤ L * m + L * m := by nlinarith
        _ = 2 * L * m := by ring
    set Bad_k : Set Ω := {ω | ∃ (v : Fin d → ℤ) (p : (intLatticeGraph d).Walk 0 v),
      p.IsPath ∧ k ≤ p.length ∧ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ)}
    set Horiz_m : Set Ω := {ω | 2 * μ * (m : ℝ) ≤ ∑ i ∈ Finset.range m, t (horizEdge d hd i) ω}
    have hDiff_sub : Diff ⊆ Null0 ∪ Bad_k ∪ Horiz_m := by
      intro ω hω
      by_cases h0 : ∀ e : (intLatticeGraph d).edgeSet, 0 ≤ t e ω
      · by_cases hbad : ω ∈ Bad_k
        · exact Or.inl (Or.inr hbad)
        · refine Or.inr ?_
          by_contra hnot_h
          apply hω
          refine unconstrainedPassageTime_eq_constrainedPassageTime_of_forall_long_ge
            d hd hnk h0 fun p hp hlen_gt ↦ ?_
          have hlen_ge : k ≤ p.length := hlen_gt.le
          have hgt : ¬ walkPassageTime (fun e ↦ t e ω) p ≤ β * (p.length : ℝ) :=
            fun hle ↦ hbad ⟨axisTarget d hd n, p, hp, hlen_ge, hle⟩
          have hc_le_m : constrainedPassageTime d hd n k (fun e ↦ t e ω) ≤ 2 * μ * (m : ℝ) := by
            have hc1 := constrainedPassageTime_le_horizSum d hd hnk (fun e ↦ t e ω)
            have hc2 : ∑ i ∈ Finset.range n, t (horizEdge d hd i) ω ≤
                ∑ i ∈ Finset.range m, t (horizEdge d hd i) ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun i _ _ ↦ h0 _
            exact (hc1.trans hc2).trans (le_of_not_ge hnot_h)
          have hL_ge : 3 * μ / β ≤ (L : ℝ) :=
            (Nat.le_ceil _).trans (by dsimp only [L]; push_cast; linarith)
          have h3μ : 3 * μ ≤ (L : ℝ) * β := (div_le_iff₀ hβ_pos).mp hL_ge
          have hLm_le_p : (L : ℝ) * (m : ℝ) ≤ (p.length : ℝ) := by
            exact_mod_cast hLm_le_k.trans hlen_ge
          have h2μm_le : 2 * μ * (m : ℝ) ≤ β * (p.length : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          exact hc_le_m.trans (h2μm_le.trans (le_of_not_ge hgt))
      · exact Or.inl (Or.inl h0)
    have hP_Diff : P.real Diff ≤ P.real Bad_k + P.real Horiz_m :=
      measureReal_le_add_of_subset_null_union hDiff_sub hNull0
    have hBad_le : P.real Bad_k ≤ 16 / (k : ℝ) :=
      (hpath_exp k).trans (exp_neg_quarter_le_sixteen_div hk1)
    have hHoriz_le : P.real Horiz_m ≤ (2 * (L : ℝ) * (M₂ / μ ^ 2)) / (k : ℝ) := by
      have hm_le : P.real Horiz_m ≤ (M₂ / μ ^ 2) / (m : ℝ) :=
        measureReal_horizSum_ge_two_mul_le hd ht_indep ht_sq hμ_pos hμ_le hM₂_le hm1
      have hk_le_real : (k : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by exact_mod_cast hk_lt.le
      have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hM₂_nonneg : 0 ≤ M₂ / μ ^ 2 := by
        have : 0 ≤ M₂ := (integral_nonneg fun ω ↦ sq_nonneg (t (horizEdge d hd 0) ω)).trans
          (hM₂_le (horizEdge d hd 0))
        positivity
      refine hm_le.trans ?_
      rw [div_le_div_iff₀ hm_pos_real hk_pos_real]
      nlinarith
    have hC₃_ge : 16 + 2 * (L : ℝ) * (M₂ / μ ^ 2) ≤ C₃ := le_max_right _ _
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    calc P.real Diff
        ≤ 16 / (k : ℝ) + (2 * (L : ℝ) * (M₂ / μ ^ 2)) / (k : ℝ) :=
          hP_Diff.trans (add_le_add hBad_le hHoriz_le)
      _ = (16 + 2 * (L : ℝ) * (M₂ / μ ^ 2)) / (k : ℝ) := by ring
      _ ≤ C₃ / (k : ℝ) := div_le_div_of_nonneg_right hC₃_ge hk_pos_real.le

end ScalingVarianceAndTruncation

end Papers.arxiv_2301_04800
