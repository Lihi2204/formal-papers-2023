module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Erb, "Bounds on Mixing Time for
   Time-Inhomogeneous Markov Chains", arXiv:2309.14790, https://arxiv.org/abs/2309.14790v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.InhomogeneousMixing
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_14790.EvolvingSetsMixing

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Independence.InfinitePi

/-!
# Random Environment: Almost Sure Target Existence and High-Probability Mixing

This module formalizes Section 4 of Raphael Erb, *"Bounds on Mixing Time for Time-Inhomogeneous
Markov Chains"* (`arXiv:2309.14790v1`,
`markovMixingBounds.tex`, lines 540–594) under standard Lean
axioms:

1. **Space of stochastic matrices and measurable target limit**: `stochasticMatrixSet`
   ($\mathcal{S}_V$), its measurability (`measurableSet_stochasticMatrixSet`), measurability of
   multi-step propagators (`measurable_inhomogTransition`), the canonical `Filter.limUnder` target
   distribution extractor `targetDistAt`, agreement with `HasRankOneLimitAt`
   (`targetDistAt_eq_of_hasRankOneLimitAt`), and measurability (`measurable_targetDistAt`).
2. **Almost sure existence of target distributions in a shift-invariant random environment**:
   `piExistencePropRandom` (and its pushforward convenience form `piExistencePropRandom_of_map`),
   together with shift-invariance of two-sided i.i.d. product laws
   (`measurePreserving_shift_infinitePi`).
3. **High-probability logarithmic mixing bound**: `probabilisticMainThCor`, showing that under
   w.h.p. lower bounds $\pi_t^{\mathrm{min}} \ge n^{-\beta}$ and $\Theta_t \ge \kappa$ for
   $0 \le t \le n$, the mixing time satisfies
   $t_{\mathrm{mix}}(\varepsilon, 0) \le 1 + \frac{2}{\kappa}[\log(n^\beta / 2) +
   \log(\varepsilon^{-1})]$ with high probability.
4. **Non-vacuity witnesses**: `exists_randomEnvironment_witness` (an i.i.d. two-state lazy
   random environment flipping between a contracting asymmetric matrix and the identity matrix)
   and `exists_probabilisticMainThCor_witness` (an i.i.d. lazy random environment sequence on
   `Fin n` exercising `probabilisticMainThCor`).

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 4, Eq. for $\mathcal{S}_n$: `stochasticMatrixSet`, `targetDistAt`,
    `targetDistAt_eq_of_hasRankOneLimitAt`.
  * Section 4, Proposition 4.1 (`piExistencePropRandom`): `piExistencePropRandom`,
    `piExistencePropRandom_of_map`.
  * Section 4, Corollary 4.2 (`probabilisticMainThCor`): `probabilisticMainThCor`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Space of Stochastic Matrices and Measurable Target Limit -/

section StochasticMatrixSpace

/-- The space $\mathcal{S}_V$ of row-stochastic matrices indexed by a finite state space $V$. -/
def stochasticMatrixSet (V : Type*) [Fintype V] : Set (Matrix V V ℝ) :=
  {M | IsStochasticMatrix M}

/-- Definitional unfolding of `stochasticMatrixSet`. -/
theorem stochasticMatrixSet_def (V : Type*) [Fintype V] :
    stochasticMatrixSet V = {M | IsStochasticMatrix M} := by rfl

/-- Membership characterization of `stochasticMatrixSet`. -/
@[simp, grind =]
theorem mem_stochasticMatrixSet_iff {V : Type*} [Fintype V] {M : Matrix V V ℝ} :
    M ∈ stochasticMatrixSet V ↔ IsStochasticMatrix M := Iff.rfl

/-- The set `stochasticMatrixSet V` of row-stochastic matrices is Borel measurable in
`Matrix V V ℝ`. -/
theorem measurableSet_stochasticMatrixSet (V : Type*) [Fintype V] :
    MeasurableSet (stochasticMatrixSet V) := by
  have heq : stochasticMatrixSet V =
      (⋂ i : V, ⋂ j : V, {M : Matrix V V ℝ | 0 ≤ M i j}) ∩
        ⋂ i : V, {M : Matrix V V ℝ | ∑ j : V, M i j = 1} := by
    ext M
    simp only [mem_stochasticMatrixSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.nonneg, h.row_sum⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_Ici.preimage Matrix.measurable_apply).inter
    (MeasurableSet.iInter fun i ↦ (measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦ Matrix.measurable_apply))

private lemma measurable_matrix_mul {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {A B : Ω → Matrix V V ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    simpa [Matrix.mul_apply] using
      Finset.measurable_sum Finset.univ fun z _ ↦ hA.eval_matrix.mul hB.eval_matrix

/-- The multi-step transition propagator $P \mapsto P^{s, t}$ is measurable on
$\mathbb{Z} \to \mathrm{Matrix}\,V\,V\,\mathbb{R}$. -/
theorem measurable_inhomogTransition {V : Type*} [Fintype V] [DecidableEq V] (s t : ℤ) :
    Measurable (fun P : ℤ → Matrix V V ℝ ↦ inhomogTransition P s t) := by
  by_cases hst : s ≤ t
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩
    subst hk
    induction k with
    | zero =>
      simp only [CharP.cast_eq_zero, add_zero, inhomogTransition_self]
      exact measurable_const
    | succ k ih =>
      have hsk : s ≤ s + (k : ℤ) := by omega
      have heq : (fun P : ℤ → Matrix V V ℝ ↦ inhomogTransition P s (s + ((k + 1 : ℕ) : ℤ))) =
          fun P ↦ inhomogTransition P s (s + (k : ℤ)) * P (s + (k : ℤ) + 1) := by
        ext P
        rw [show s + ((k + 1 : ℕ) : ℤ) = (s + (k : ℤ)) + 1 by omega,
          inhomogTransition_succ_right P hsk]
      rw [heq]
      exact measurable_matrix_mul (ih hsk) (measurable_pi_apply (s + (k : ℤ) + 1))
  · have heq : (fun P : ℤ → Matrix V V ℝ ↦ inhomogTransition P s t) = fun _ ↦ 1 := by
      ext P; rw [inhomogTransition_def, ite_eq_right hst]
    rw [heq]
    exact measurable_const

/-- Canonical backward limiting target distribution $\pi_t(y) = \lim_{k \to \infty}
P^{t - k, t}(x_0, y)$ extracted via `Filter.limUnder` from an arbitrary starting state $x_0 \in V$.
-/
noncomputable def targetDistAt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (t : ℤ) (y : V) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun k : ℕ ↦ inhomogTransition P (t - k) t (Classical.arbitrary V) y)

/-- Definitional unfolding of `targetDistAt`. -/
theorem targetDistAt_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (t : ℤ) (y : V) :
    targetDistAt P t y =
      Filter.limUnder Filter.atTop
        (fun k : ℕ ↦ inhomogTransition P (t - k) t (Classical.arbitrary V) y) := by rfl

/-- Whenever a transition sequence $P$ admits a backward rank-1 limiting target distribution
$\pi_t$ at time $t$, `targetDistAt P t` coincides with $\pi_t$. -/
theorem targetDistAt_eq_of_hasRankOneLimitAt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} {t : ℤ} {πt : V → ℝ} (hπ : HasRankOneLimitAt P t πt) :
    targetDistAt P t = πt := by
  ext y
  rw [targetDistAt_def]
  exact (hπ.2 (Classical.arbitrary V) y).limUnder_eq

/-- For fixed $t \in \mathbb{Z}$ and $y \in V$, the target-distribution coordinate
$P \mapsto \text{targetDistAt}\,P\,t\,y$ is measurable on
$\mathbb{Z} \to \mathrm{Matrix}\,V\,V\,\mathbb{R}$. -/
theorem measurable_targetDistAt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (t : ℤ) (y : V) :
    Measurable (fun P : ℤ → Matrix V V ℝ ↦ targetDistAt P t y) := by
  have heq : (fun P : ℤ → Matrix V V ℝ ↦ targetDistAt P t y) =
      fun P ↦ Filter.limUnder Filter.atTop
        (fun k : ℕ ↦ inhomogTransition P (t - k) t (Classical.arbitrary V) y) := by
    ext P; rw [targetDistAt_def]
  rw [heq]
  exact (StronglyMeasurable.limUnder fun k : ℕ ↦
    ((measurable_inhomogTransition (V := V) (t - k) t).eval_matrix).stronglyMeasurable).measurable

/-- For fixed $t \in \mathbb{Z}$, the target-distribution map $P \mapsto \text{targetDistAt}\,P\,t$
is measurable into $V \to \mathbb{R}$. -/
theorem measurable_targetDistAt_vec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : ℤ) :
    Measurable (fun P : ℤ → Matrix V V ℝ ↦ targetDistAt P t) :=
  measurable_pi_iff.mpr fun y ↦ measurable_targetDistAt t y

end StochasticMatrixSpace

/-! ### 2. Almost Sure Target Existence in a Shift-Invariant Random Environment -/

section RandomEnvironmentExistence

/-- Shift-invariance of a two-sided i.i.d. product probability measure on $\mathbb{Z} \to \alpha$.
-/
theorem measurePreserving_shift_infinitePi {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (r : ℤ) :
    MeasurePreserving (fun (ω : ℤ → α) (s : ℤ) ↦ ω (s + r))
      (Measure.infinitePi fun _ : ℤ ↦ ρ) (Measure.infinitePi fun _ : ℤ ↦ ρ) :=
  ⟨Measurable.of_eval fun s ↦ measurable_pi_apply (s + r),
    Measure.map_infinitePi_infinitePi_of_inj (add_left_injective r)⟩

private noncomputable def hitCount {V : Type*} (A : Set (Matrix V V ℝ)) (a : ℤ) (T : ℕ)
    (ω : ℤ → Matrix V V ℝ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 T, A.indicator (fun _ ↦ (1 : ℕ)) (ω (a + (k : ℤ)))

private lemma hitCount_zero {V : Type*} (A : Set (Matrix V V ℝ)) (a : ℤ)
    (ω : ℤ → Matrix V V ℝ) :
    hitCount A a 0 ω = 0 := by
  simp [hitCount]

private lemma hitCount_succ {V : Type*} (A : Set (Matrix V V ℝ)) (a : ℤ) (T : ℕ)
    (ω : ℤ → Matrix V V ℝ) :
    hitCount A a (T + 1) ω =
      A.indicator (fun _ ↦ (1 : ℕ)) (ω (a + ((T + 1 : ℕ) : ℤ))) + hitCount A a T ω := by
  have hins : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : T + 1 ∉ Finset.Icc 1 T := by simp
  simp only [hitCount, hins, Finset.sum_insert hnot]

private lemma hitCount_mono {V : Type*} (A : Set (Matrix V V ℝ)) (a : ℤ)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (ω : ℤ → Matrix V V ℝ) :
    hitCount A a T₁ ω ≤ hitCount A a T₂ ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hT) fun _ _ _ ↦ Nat.zero_le _

private lemma measurable_hitCount {V : Type*} {A : Set (Matrix V V ℝ)}
    (hA : MeasurableSet A) (a : ℤ) (T : ℕ) :
    Measurable (hitCount A a T) :=
  Finset.measurable_sum (Finset.Icc 1 T) fun k _ ↦
    (measurable_const.indicator hA).comp (measurable_pi_apply (a + (k : ℤ)))

private lemma sum_indicator_range_eq_hitCount {V : Type*} (A : Set (Matrix V V ℝ)) (T : ℕ)
    (ω : ℤ → Matrix V V ℝ) :
    ∑ k ∈ Finset.range T, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) =
      (hitCount A 0 T ω : ℝ≥0∞) := by
  induction T with
  | zero => simp [hitCount_zero]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, hitCount_succ, zero_add, add_comm, Nat.cast_add (R := ℝ≥0∞)]
    congr 1
    by_cases h : ω ((T + 1 : ℕ) : ℤ) ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Nat.cast_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Nat.cast_zero]

private lemma dobrushinErgodicCoeff_inhomogTransition_le_pow_hitCount
    {V : Type*} [Fintype V] [DecidableEq V] {P : ℤ → Matrix V V ℝ}
    (hP : ∀ s, IsStochasticMatrix (P s)) {A : Set (Matrix V V ℝ)} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hA_le : ∀ M ∈ A, M.dobrushinErgodicCoeff ≤ ε) (a : ℤ) (T : ℕ) :
    (inhomogTransition P a (a + (T : ℤ))).dobrushinErgodicCoeff ≤ ε ^ hitCount A a T P := by
  induction T with
  | zero =>
    rw [CharP.cast_eq_zero, add_zero, inhomogTransition_self, hitCount_zero, pow_zero]
    exact Matrix.dobrushinErgodicCoeff_le_one isStochasticMatrix_one
  | succ T ih =>
    have haT : a ≤ a + (T : ℤ) := by omega
    rw [show a + ((T + 1 : ℕ) : ℤ) = (a + (T : ℤ)) + 1 by omega,
      inhomogTransition_succ_right P haT, hitCount_succ]
    have hmul := Matrix.dobrushinErgodicCoeff_mul_le
      (isStochasticMatrix_inhomogTransition hP a (a + (T : ℤ))) (P (a + (T : ℤ) + 1))
    by_cases hmem : P (a + ((T + 1 : ℕ) : ℤ)) ∈ A
    · rw [Set.indicator_of_mem hmem, add_comm 1, pow_succ]
      have hstep : (P (a + (T : ℤ) + 1)).dobrushinErgodicCoeff ≤ ε := by
        rw [show a + (T : ℤ) + 1 = a + ((T + 1 : ℕ) : ℤ) by omega]
        exact hA_le _ hmem
      exact hmul.trans (mul_le_mul ih hstep (Matrix.dobrushinErgodicCoeff_nonneg _)
        (pow_nonneg hε0 _))
    · rw [Set.indicator_of_notMem hmem, zero_add]
      have hstep : (P (a + (T : ℤ) + 1)).dobrushinErgodicCoeff ≤ 1 :=
        Matrix.dobrushinErgodicCoeff_le_one (hP _)
      exact hmul.trans ((mul_le_of_le_one_right (Matrix.dobrushinErgodicCoeff_nonneg _) hstep).trans
        ih)

private lemma ae_tendsto_dobrushin_zero_of_shift_invariant
    {V : Type*} [Fintype V] [DecidableEq V]
    {μ : Measure (ℤ → Matrix V V ℝ)} [IsProbabilityMeasure μ]
    (hstoch : ∀ᵐ ω ∂μ, ∀ s : ℤ, IsStochasticMatrix (ω s))
    (hshift : ∀ r : ℤ,
      MeasurePreserving (fun (ω : ℤ → Matrix V V ℝ) (s : ℤ) ↦ ω (s + r)) μ μ)
    {A : Set (Matrix V V ℝ)} (hA_sub : A ⊆ stochasticMatrixSet V) (hA : MeasurableSet A)
    (hε : sSup (Matrix.dobrushinErgodicCoeff '' A) < 1)
    (hinf : μ {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤} = 1)
    (t : ℤ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (inhomogTransition ω (t - k) t).dobrushinErgodicCoeff)
      atTop (𝓝 0) := by
  let S_inf : Set (ℤ → Matrix V V ℝ) :=
    {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤}
  have hS_ne : S_inf.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : μ S_inf = 0 := by rw [hemp, measure_empty]
    exact one_ne_zero (hinf.symm.trans h0)
  have hA_ne : A.Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := hS_ne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp only [S_inf, Set.mem_ofPred_eq, hemp, Set.indicator_empty, tsum_zero] at hω₀
    exact ENNReal.zero_ne_top hω₀
  set ε : ℝ := sSup (Matrix.dobrushinErgodicCoeff '' A)
  have hbdd : BddAbove (Matrix.dobrushinErgodicCoeff '' A) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact Matrix.dobrushinErgodicCoeff_le_one (hA_sub hM)
  have hA_le : ∀ M ∈ A, M.dobrushinErgodicCoeff ≤ ε := fun M hM ↦
    le_csSup hbdd ⟨M, hM, rfl⟩
  have hε0 : 0 ≤ ε := by
    obtain ⟨M₀, hM₀⟩ := hA_ne
    exact (Matrix.dobrushinErgodicCoeff_nonneg M₀).trans (hA_le M₀ hM₀)
  have hex_T : ∀ m : ℕ, ∃ T : ℕ, 1 - (2 : ℝ)⁻¹ ^ m ≤ μ.real {ω | m ≤ hitCount A 0 T ω} := by
    intro m
    let E : ℕ → Set (ℤ → Matrix V V ℝ) := fun T ↦ {ω | m ≤ hitCount A 0 T ω}
    have hE_mono : Monotone E := fun T₁ T₂ hT ω hω ↦ hω.trans (hitCount_mono A 0 hT ω)
    have hsub : S_inf ⊆ ⋃ T : ℕ, E T := by
      intro ω hω
      rw [Set.mem_iUnion]
      by_contra hnot
      push Not at hnot
      have hle_m : ∀ T : ℕ,
          ∑ k ∈ Finset.range T, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) ≤
            (m : ℝ≥0∞) := fun T ↦ by
        rw [sum_indicator_range_eq_hitCount]
        exact Nat.cast_le.mpr (le_of_lt (lt_of_not_ge (hnot T)))
      have htsum_le :
          ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) ≤ (m : ℝ≥0∞) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact iSup_le hle_m
      have htop : (⊤ : ℝ≥0∞) ≤ (m : ℝ≥0∞) := hω ▸ htsum_le
      exact (ENNReal.natCast_lt_top m).not_ge htop
    have hU_one : μ (⋃ T : ℕ, E T) = 1 :=
      le_antisymm prob_le_one (hinf ▸ measure_mono hsub)
    have htend_enn : Tendsto (fun T : ℕ ↦ μ (E T)) atTop (𝓝 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) hE_mono
      rw [hU_one] at h
      exact h
    have htend : Tendsto (fun T : ℕ ↦ μ.real (E T)) atTop (𝓝 1) := by
      have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_enn
      rw [ENNReal.toReal_one] at h
      exact h
    have hlt : 1 - (2 : ℝ)⁻¹ ^ m < 1 := by
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
      linarith
    obtain ⟨T, hT⟩ := (htend.eventually (Ici_mem_nhds hlt)).exists
    exact ⟨T, hT⟩
  choose Tseq hTseq using hex_T
  let B : ℕ → Set (ℤ → Matrix V V ℝ) := fun m ↦ {ω | m ≤ hitCount A (t - (Tseq m : ℤ)) (Tseq m) ω}
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦
    measurableSet_Ici.preimage (measurable_hitCount hA (t - (Tseq m : ℤ)) (Tseq m))
  have hB_prob : ∀ m : ℕ, 1 - (2 : ℝ)⁻¹ ^ m ≤ μ.real (B m) := by
    intro m
    let r : ℤ := t - (Tseq m : ℤ)
    have hE_meas : MeasurableSet {ω : ℤ → Matrix V V ℝ | m ≤ hitCount A 0 (Tseq m) ω} :=
      measurableSet_Ici.preimage (measurable_hitCount hA 0 (Tseq m))
    have hpre : (fun (ω : ℤ → Matrix V V ℝ) (s : ℤ) ↦ ω (s + r)) ⁻¹'
        {ω | m ≤ hitCount A 0 (Tseq m) ω} = B m := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, hitCount, zero_add]
      have hsum :
          (∑ k ∈ Finset.Icc 1 (Tseq m), A.indicator (fun _ ↦ (1 : ℕ)) (ω ((k : ℤ) + r))) =
            ∑ k ∈ Finset.Icc 1 (Tseq m), A.indicator (fun _ ↦ (1 : ℕ)) (ω (r + (k : ℤ))) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [add_comm (k : ℤ) r]
      rw [hsum]
    have hmeas_eq : μ (B m) = μ {ω | m ≤ hitCount A 0 (Tseq m) ω} := by
      rw [← hpre, (hshift r).measure_preimage hE_meas.nullMeasurableSet]
    rw [measureReal_def, hmeas_eq, ← measureReal_def]
    exact hTseq m
  have hae_tail : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ m ≥ n, ω ∈ B m := by
    intro n
    let U : Set (ℤ → Matrix V V ℝ) := ⋃ m ∈ Set.Ici n, B m
    have hU_meas : MeasurableSet U :=
      MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hB_meas m
    have hU_ge : ∀ m ≥ n, 1 - (2 : ℝ)⁻¹ ^ m ≤ μ.real U := fun m hm ↦
      (hB_prob m).trans (measureReal_mono (Set.subset_biUnion_of_mem hm) (measure_ne_top μ U))
    have htend_lb : Tendsto (fun m : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ m) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    have h1_le : (1 : ℝ) ≤ μ.real U :=
      le_of_tendsto htend_lb (eventually_atTop.mpr ⟨n, hU_ge⟩)
    have hU_real : μ.real U = 1 := le_antisymm measureReal_le_one h1_le
    have hU_one : μ U = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ U), ← measureReal_def, hU_real,
        ENNReal.ofReal_one]
    have hUc : μ Uᶜ = 0 := by
      rw [measure_compl hU_meas (measure_ne_top μ U), measure_univ, hU_one, tsub_self]
    rw [ae_iff]
    simpa [U, Set.compl_def, Set.mem_iUnion] using hUc
  have hae_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ m ≥ n, ω ∈ B m := ae_all_iff.mpr hae_tail
  filter_upwards [hstoch, hae_all] with ω hω hgood
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη hε
  obtain ⟨m, hmn, hmB⟩ := hgood n
  refine ⟨Tseq m, fun k hk ↦ ?_⟩
  have hle_Tm : (inhomogTransition ω (t - (Tseq m : ℤ)) t).dobrushinErgodicCoeff ≤ ε ^ m := by
    have hpow := dobrushinErgodicCoeff_inhomogTransition_le_pow_hitCount hω hε0 hA_le
      (t - (Tseq m : ℤ)) (Tseq m)
    rw [sub_add_cancel] at hpow
    exact hpow.trans (pow_le_pow_of_le_one hε0 hε.le hmB)
  have hle_k : (inhomogTransition ω (t - (k : ℤ)) t).dobrushinErgodicCoeff ≤
      (inhomogTransition ω (t - (Tseq m : ℤ)) t).dobrushinErgodicCoeff :=
    dobrushinErgodicCoeff_inhomogTransition_anti_left hω (by omega) (by omega)
  have hpow_le : ε ^ m ≤ ε ^ n := pow_le_pow_of_le_one hε0 hε.le hmn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.dobrushinErgodicCoeff_nonneg _)]
  exact (hle_k.trans (hle_Tm.trans hpow_le)).trans_lt hn

/-- Almost sure existence of backward rank-1 target distributions $\pi_t$ for a shift-invariant
random sequence of row-stochastic matrices hitting a measurable uniformly contracting subset
$A \subseteq \mathcal{S}_V$ infinitely often almost surely. -/
theorem piExistencePropRandom
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {μ : Measure (ℤ → Matrix V V ℝ)} [IsProbabilityMeasure μ]
    (hstoch : ∀ᵐ ω ∂μ, ∀ s : ℤ, IsStochasticMatrix (ω s))
    (hshift : ∀ r : ℤ,
      MeasurePreserving (fun (ω : ℤ → Matrix V V ℝ) (s : ℤ) ↦ ω (s + r)) μ μ)
    {A : Set (Matrix V V ℝ)} (hA_sub : A ⊆ stochasticMatrixSet V) (hA : MeasurableSet A)
    (hε : sSup (Matrix.dobrushinErgodicCoeff '' A) < 1)
    (hinf : μ {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤} = 1) :
    (∀ t : ℤ, ∀ᵐ ω ∂μ, ∃ πt : V → ℝ, HasRankOneLimitAt ω t πt) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℤ, ∃ πt : V → ℝ, HasRankOneLimitAt ω t πt) := by
  have hpt : ∀ t : ℤ, ∀ᵐ ω ∂μ, ∃ πt : V → ℝ, HasRankOneLimitAt ω t πt := by
    intro t
    filter_upwards [hstoch,
      ae_tendsto_dobrushin_zero_of_shift_invariant hstoch hshift hA_sub hA hε hinf t] with
      ω hω hlim
    obtain ⟨πt, hπt, _⟩ := exists_hasRankOneLimitAt_of_tendsto_dobrushin hω t hlim
    exact ⟨πt, hπt⟩
  exact ⟨hpt, ae_all_iff.mpr hpt⟩

/-- Pushforward form of `piExistencePropRandom` for a measurable process
$P : \Omega \to \mathbb{Z} \to \mathrm{Matrix}\,V\,V\,\mathbb{R}$ on an abstract probability space
$(\Omega, \nu)$ whose law $\nu.\mathrm{map}\,P$ is shift-invariant. -/
theorem piExistencePropRandom_of_map
    {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : Ω → ℤ → Matrix V V ℝ} (hP_meas : Measurable P)
    (hstoch : ∀ᵐ ω ∂ν, ∀ s : ℤ, IsStochasticMatrix (P ω s))
    (hshift : ∀ r : ℤ,
      MeasurePreserving (fun (x : ℤ → Matrix V V ℝ) (s : ℤ) ↦ x (s + r)) (ν.map P) (ν.map P))
    {A : Set (Matrix V V ℝ)} (hA_sub : A ⊆ stochasticMatrixSet V) (hA : MeasurableSet A)
    (hε : sSup (Matrix.dobrushinErgodicCoeff '' A) < 1)
    (hinf : ν {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P ω ((k + 1 : ℕ) : ℤ)) = ⊤} = 1) :
    (∀ t : ℤ, ∀ᵐ ω ∂ν, ∃ πt : V → ℝ, HasRankOneLimitAt (P ω) t πt) ∧
      (∀ᵐ ω ∂ν, ∀ t : ℤ, ∃ πt : V → ℝ, HasRankOneLimitAt (P ω) t πt) := by
  have : IsProbabilityMeasure (ν.map P) := isProbabilityMeasure_iff.mpr <| by
    rw [Measure.map_apply hP_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hmeas_stoch : MeasurableSet {x : ℤ → Matrix V V ℝ | ∀ s : ℤ, IsStochasticMatrix (x s)} := by
    have heq : {x : ℤ → Matrix V V ℝ | ∀ s : ℤ, IsStochasticMatrix (x s)} =
        ⋂ s : ℤ, (fun x : ℤ → Matrix V V ℝ ↦ x s) ⁻¹' stochasticMatrixSet V := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      (measurableSet_stochasticMatrixSet V).preimage (measurable_pi_apply s)
  have hstoch_map : ∀ᵐ x ∂ν.map P, ∀ s : ℤ, IsStochasticMatrix (x s) :=
    (ae_map_iff hP_meas.aemeasurable hmeas_stoch).mpr hstoch
  have hmeas_inf : MeasurableSet
      {x : ℤ → Matrix V V ℝ |
        ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ((k + 1 : ℕ) : ℤ)) = ⊤} := by
    refine (measurableSet_singleton (⊤ : ℝ≥0∞)).preimage ?_
    exact Measurable.tsum fun k : ℕ ↦
      (measurable_const.indicator hA).comp (measurable_pi_apply ((k + 1 : ℕ) : ℤ))
  have hinf_map :
      (ν.map P) {x | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ((k + 1 : ℕ) : ℤ)) = ⊤} = 1 := by
    rw [Measure.map_apply hP_meas hmeas_inf]
    exact hinf
  have hres := piExistencePropRandom hstoch_map hshift hA_sub hA hε hinf_map
  have hqmp : QuasiMeasurePreserving P ν (ν.map P) :=
    (⟨hP_meas, rfl⟩ : MeasurePreserving P ν (ν.map P)).quasiMeasurePreserving
  exact ⟨fun t ↦ hqmp.ae (hres.1 t), hqmp.ae hres.2⟩

end RandomEnvironmentExistence

/-! ### 3. High-Probability Logarithmic Mixing Bound -/

section HighProbabilityMixing

private lemma eventually_mixingBound_le_nat {β κ ε : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      0 < n ∧
      0 < (2 / κ) * (Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹) ∧
      (2 / κ) * (Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹) ≤ (n : ℝ) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hrpow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ β :=
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.rpow_one]
    exact h2.comp tendsto_natCast_atTop_atTop
  have hconst_div : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := fun c ↦ by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦
      (2 / κ) * (β * (Real.log (n : ℝ) / (n : ℝ)) +
        (Real.log ε⁻¹ - Real.log 2) / (n : ℝ))) atTop (𝓝 0) := by
    have h0 : (2 / κ) * (β * 0 + 0) = 0 := by ring
    rw [← h0]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hlog_div).add (hconst_div (Real.log ε⁻¹ - Real.log 2)))
  have hle_one : ∀ᶠ n : ℕ in atTop,
      (2 / κ) * (β * (Real.log (n : ℝ) / (n : ℝ)) +
        (Real.log ε⁻¹ - Real.log 2) / (n : ℝ)) ≤ 1 :=
    hratio.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hpos, hrpow, hle_one] with n hn hrpow_n hle_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_ε : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hlog_n : 0 ≤ Real.log ((n : ℝ) ^ β / 2) :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) ^ β / 2)
  have hM_pos : 0 < (2 / κ) * (Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹) :=
    mul_pos (div_pos two_pos hκ) (by linarith)
  have hlog_eq : Real.log ((n : ℝ) ^ β / 2) = β * Real.log (n : ℝ) - Real.log 2 := by
    rw [Real.log_div (Real.rpow_pos_of_pos hn_pos β).ne' two_ne_zero, Real.log_rpow hn_pos]
  have hM_le : (2 / κ) * (Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹) ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hle_n hn_pos.le
    rw [one_mul] at h1
    have h2 : (2 / κ) * (β * (Real.log (n : ℝ) / (n : ℝ)) +
        (Real.log ε⁻¹ - Real.log 2) / (n : ℝ)) * (n : ℝ) =
        (2 / κ) * (Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹) := by
      rw [hlog_eq]
      field_simp [hn_pos.ne']
      ring
    linarith
  exact ⟨hn, hM_pos, hM_le⟩

private lemma measureReal_inter_ge_add_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {A B : Set Ω}
    (hA : NullMeasurableSet A ν) (hB : NullMeasurableSet B ν) :
    ν.real A + ν.real B - 1 ≤ ν.real (A ∩ B) := by
  have h1 : ν.real (A ∩ B)ᶜ = 1 - ν.real (A ∩ B) := by
    rw [measureReal_compl₀ (hA.inter hB), probReal_univ]
  have h2 : ν.real Aᶜ = 1 - ν.real A := by
    rw [measureReal_compl₀ hA, probReal_univ]
  have h3 : ν.real Bᶜ = 1 - ν.real B := by
    rw [measureReal_compl₀ hB, probReal_univ]
  have h4 : ν.real (A ∩ B)ᶜ ≤ ν.real Aᶜ + ν.real Bᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le Aᶜ Bᶜ
  linarith

private lemma measureReal_inter_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {E S : Set Ω} (hS : ∀ᵐ ω ∂ν, ω ∈ S) :
    ν.real (E ∩ S) = ν.real E := by
  have hSc : ν Sᶜ = 0 := ae_iff.mp hS
  have hle : ν E ≤ ν (E ∩ S) := by
    calc ν E ≤ ν ((E ∩ S) ∪ Sᶜ) := measure_mono fun ω hω ↦ by
          by_cases hs : ω ∈ S
          · exact Or.inl ⟨hω, hs⟩
          · exact Or.inr hs
      _ ≤ ν (E ∩ S) + ν Sᶜ := measure_union_le _ _
      _ = ν (E ∩ S) := by rw [hSc, add_zero]
  rw [measureReal_def, measureReal_def, le_antisymm (measure_mono Set.inter_subset_left) hle]

/-- High-probability logarithmic mixing-time upper bound for a sequence of random environments on
`Fin n`: if $\pi_t^{\mathrm{min}} \ge n^{-\beta}$ and $\Theta_t \ge \kappa$ hold uniformly over
$0 \le t \le n$ with high probability for constants $\beta, \kappa > 0$, then for every
$\varepsilon \in (0, 1)$,
$t_{\mathrm{mix}}(\varepsilon, 0) \le 1 + \frac{2}{\kappa}[\log(n^\beta / 2) +
\log(\varepsilon^{-1})]$ holds with high probability as $n \to \infty$. -/
theorem probabilisticMainThCor
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (P : ∀ n, Ω n → ℤ → Matrix (Fin n) (Fin n) ℝ)
    (π : ∀ n, Ω n → ℤ → Fin n → ℝ)
    (hstoch : ∀ᶠ n in Filter.atTop, ∀ᵐ ω ∂μ n, ∀ s : ℤ, IsStochasticMatrix (P n ω s))
    (hlazy : ∀ᶠ n in Filter.atTop, ∀ᵐ ω ∂μ n,
      ∀ s : ℤ, ∀ x : Fin n, (1 / 2 : ℝ) ≤ P n ω s x x)
    (hπ : ∀ᶠ n in Filter.atTop, ∀ᵐ ω ∂μ n,
      ∀ u : ℤ, HasRankOneLimitAt (P n ω) u (π n ω u))
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hmeas_pi : ∀ᶠ n in Filter.atTop, NullMeasurableSet
      {ω : Ω n | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        (n : ℝ) ^ (-β) ≤ piMin (π n ω) t} (μ n))
    (hmeas_theta : ∀ᶠ n in Filter.atTop, NullMeasurableSet
      {ω : Ω n | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        κ ≤ thetaSeq (P n ω) (π n ω) t} (μ n))
    (hpiMin : Filter.Tendsto (fun n : ℕ ↦ (μ n).real
      {ω : Ω n | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        (n : ℝ) ^ (-β) ≤ piMin (π n ω) t}) Filter.atTop (nhds 1))
    (hTheta : Filter.Tendsto (fun n : ℕ ↦ (μ n).real
      {ω : Ω n | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        κ ≤ thetaSeq (P n ω) (π n ω) t}) Filter.atTop (nhds 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (μ n).real
      {ω : Ω n | (inhomogMixingTime (P n ω) (π n ω) ε 0 : ℝ) ≤
        1 + (2 / κ) * (Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹)})
      Filter.atTop (nhds 1) := by
  let A : ∀ n, Set (Ω n) := fun n ↦
    {ω : Ω n | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n → (n : ℝ) ^ (-β) ≤ piMin (π n ω) t}
  let B : ∀ n, Set (Ω n) := fun n ↦
    {ω : Ω n | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n → κ ≤ thetaSeq (P n ω) (π n ω) t}
  let M : ℕ → ℝ := fun n ↦ (2 / κ) * (Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹)
  let E : ∀ n, Set (Ω n) := fun n ↦
    {ω : Ω n | (inhomogMixingTime (P n ω) (π n ω) ε 0 : ℝ) ≤ 1 + M n}
  have hlb_tend : Tendsto (fun n : ℕ ↦ (μ n).real (A n) + (μ n).real (B n) - 1) atTop (𝓝 1) := by
    have h := (hpiMin.add hTheta).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ measureReal_le_one)
  filter_upwards [eventually_mixingBound_le_nat hβ hκ hε0 hε1, hstoch, hlazy, hπ,
    hmeas_pi, hmeas_theta] with n ⟨hn_pos, hM_pos, hM_le⟩ hstoch_n hlazy_n hπ_n hmA hmB
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let S : Set (Ω n) := {ω : Ω n |
    (∀ s : ℤ, IsStochasticMatrix (P n ω s)) ∧
    (∀ s : ℤ, ∀ x : Fin n, (1 / 2 : ℝ) ≤ P n ω s x x) ∧
    (∀ u : ℤ, HasRankOneLimitAt (P n ω) u (π n ω u))}
  have hS_ae : ∀ᵐ ω ∂μ n, ω ∈ S := by
    filter_upwards [hstoch_n, hlazy_n, hπ_n] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let t : ℕ := Nat.ceil (M n)
  have ht_pos : 0 < t := Nat.ceil_pos.mpr hM_pos
  have ht_le_n : t ≤ n := Nat.ceil_le.mpr hM_le
  have hM_le_t : M n ≤ (t : ℝ) := Nat.le_ceil (M n)
  have ht_le_one_add : (t : ℝ) ≤ 1 + M n := by
    linarith [Nat.ceil_lt_add_one hM_pos.le]
  have hsub : (A n ∩ B n) ∩ S ⊆ E n := by
    rintro ω ⟨⟨hAω, hBω⟩, hPω, hlazyω, hπω⟩
    have hpi0_min : (n : ℝ) ^ (-β) ≤ piMin (π n ω) 0 := hAω 0 (Nat.zero_le n)
    have hpit_min : (n : ℝ) ^ (-β) ≤ piMin (π n ω) t := hAω t ht_le_n
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (-β) := Real.rpow_pos_of_pos hn_rpos (-β)
    have hpi0_pos : ∀ x : Fin n, 0 < π n ω 0 x := fun x ↦
      lt_of_lt_of_le hrpow_pos (hpi0_min.trans (piMin_le (π n ω) 0 x))
    have hθ_ge : κ ≤ thetaSeq (P n ω) (π n ω) t := hBω t ht_le_n
    have hθ_pos : 0 < thetaSeq (P n ω) (π n ω) t := hκ.trans_le hθ_ge
    have hsqrt_ge : (n : ℝ) ^ (-β) ≤ Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t) := by
      have hsq : ((n : ℝ) ^ (-β)) ^ 2 ≤ piMin (π n ω) 0 * piMin (π n ω) t := by
        rw [sq]
        exact mul_le_mul hpi0_min hpit_min hrpow_pos.le (hrpow_pos.le.trans hpi0_min)
      calc (n : ℝ) ^ (-β) = Real.sqrt (((n : ℝ) ^ (-β)) ^ 2) :=
            (Real.sqrt_sq hrpow_pos.le).symm
        _ ≤ Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t) := Real.sqrt_le_sqrt hsq
    have harg_pos : 0 < 1 / (2 * Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t)) :=
      one_div_pos.mpr (mul_pos two_pos (hrpow_pos.trans_le hsqrt_ge))
    have harg_le :
        1 / (2 * Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t)) ≤ (n : ℝ) ^ β / 2 := by
      have h1 : 1 / (2 * Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t)) ≤
          1 / (2 * (n : ℝ) ^ (-β)) :=
        one_div_le_one_div_of_le (mul_pos two_pos hrpow_pos)
          (mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num))
      have h2 : 1 / (2 * (n : ℝ) ^ (-β)) = (n : ℝ) ^ β / 2 := by
        rw [Real.rpow_neg hn_rpos.le]
        field_simp [(Real.rpow_pos_of_pos hn_rpos β).ne']
      linarith
    have hlog_le :
        Real.log (1 / (2 * Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t))) + Real.log ε⁻¹ ≤
          Real.log ((n : ℝ) ^ β / 2) + Real.log ε⁻¹ :=
      add_le_add (Real.log_le_log harg_pos harg_le) le_rfl
    have ht_bound :
        (t : ℝ) ≥ (2 / thetaSeq (P n ω) (π n ω) t) *
          (Real.log (1 / (2 * Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t))) + Real.log ε⁻¹) := by
      set L : ℝ :=
        Real.log (1 / (2 * Real.sqrt (piMin (π n ω) 0 * piMin (π n ω) t))) + Real.log ε⁻¹
      rcases le_or_gt L 0 with hL | hL
      · have hnonpos : (2 / thetaSeq (P n ω) (π n ω) t) * L ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_pos two_pos hθ_pos).le hL
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
      · have hdiv : 2 / thetaSeq (P n ω) (π n ω) t ≤ 2 / κ :=
          div_le_div_of_nonneg_left (by norm_num) hκ hθ_ge
        have hprod : (2 / thetaSeq (P n ω) (π n ω) t) * L ≤ M n :=
          mul_le_mul hdiv hlog_le hL.le (div_pos two_pos hκ).le
        exact hprod.trans hM_le_t
    have hdist : inhomogMixingDist (P n ω) (π n ω) 0 t ≤ ε :=
      MainThCor hPω hlazyω hπω hpi0_pos hε0 ht_pos hθ_pos ht_bound
    have hmix_le : inhomogMixingTime (P n ω) (π n ω) ε 0 ≤ t :=
      inhomogMixingTime_le_of_le (P n ω) (π n ω) (by simpa using hdist)
    exact (Nat.cast_le.mpr hmix_le).trans ht_le_one_add
  calc (μ n).real (A n) + (μ n).real (B n) - 1
      ≤ (μ n).real (A n ∩ B n) := measureReal_inter_ge_add_sub_one hmA hmB
    _ = (μ n).real ((A n ∩ B n) ∩ S) := (measureReal_inter_of_ae hS_ae).symm
    _ ≤ (μ n).real (E n) := measureReal_mono hsub (measure_ne_top (μ n) (E n))

end HighProbabilityMixing

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def randEnvMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) else (1 / 2 : ℝ)

private noncomputable def randEnvMatB : Matrix (Fin 2) (Fin 2) ℝ := 1

private lemma isStochasticMatrix_randEnvMatA : IsStochasticMatrix randEnvMatA :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [randEnvMatA],
   fun i ↦ by fin_cases i <;> norm_num [randEnvMatA, Fin.sum_univ_two]⟩

private lemma randEnvMatA_ne_randEnvMatB : randEnvMatA ≠ randEnvMatB := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [randEnvMatA, randEnvMatB] at h00

private lemma dobrushinCoeff_randEnvMatA : randEnvMatA.dobrushinErgodicCoeff ≤ 1 / 4 := by
  refine (Matrix.dobrushinErgodicCoeff_le_iff randEnvMatA (by norm_num)).mpr fun x y ↦ ?_
  fin_cases x <;> fin_cases y <;>
    norm_num [tvDistVec_apply, Fin.sum_univ_two, randEnvMatA]

private noncomputable def twoStateEnvStep : Measure (Matrix (Fin 2) (Fin 2) ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac randEnvMatA + (1 / 2 : ℝ≥0∞) • Measure.dirac randEnvMatB

private lemma isProbabilityMeasure_twoStateEnvStep : IsProbabilityMeasure twoStateEnvStep :=
  isProbabilityMeasure_iff.mpr <| by
    simp only [twoStateEnvStep, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      one_div, ENNReal.inv_two_add_inv_two]

private lemma infinitePi_ae_tsum_indicator_eq_top {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {A : Set α} (hA : MeasurableSet A)
    (hρA : 0 < ρ A) :
    (Measure.infinitePi fun _ : ℤ ↦ ρ)
      {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤} = 1 := by
  let μ : Measure (ℤ → α) := Measure.infinitePi fun _ : ℤ ↦ ρ
  let S : Set (ℤ → α) :=
    {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
      (Measurable.tsum fun k : ℕ ↦
        (measurable_const.indicator hA).comp (measurable_pi_apply ((k + 1 : ℕ) : ℤ)))
  let F : ℕ → Set (ℤ → α) := fun N ↦ {ω | ∀ k ≥ N, ω ((k + 1 : ℕ) : ℤ) ∉ A}
  have hcompl_sub : Sᶜ ⊆ ⋃ N : ℕ, F N := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, F, Set.mem_ofPred_eq, not_exists, not_forall, not_not] at hnot
    have hinf_hits : ∀ m : ℕ, ∃ T : ℕ,
        (m : ℝ≥0∞) ≤
          ∑ k ∈ Finset.range T, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨T, hT⟩ := ih
        obtain ⟨k, hkT, hkA⟩ := hnot T
        refine ⟨k + 1, ?_⟩
        have hsub : Finset.range T ⊆ Finset.range k := Finset.range_mono hkT
        calc ((m + 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) + 1 := by rw [Nat.cast_add, Nat.cast_one]
          _ ≤ (∑ j ∈ Finset.range T, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((j + 1 : ℕ) : ℤ))) +
                A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) := by
              rw [Set.indicator_of_mem hkA]
              exact add_le_add hT le_rfl
          _ ≤ (∑ j ∈ Finset.range k, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((j + 1 : ℕ) : ℤ))) +
                A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) :=
              add_le_add (Finset.sum_le_sum_of_subset hsub) le_rfl
          _ = ∑ j ∈ Finset.range (k + 1),
                A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((j + 1 : ℕ) : ℤ)) :=
              (Finset.sum_range_succ _ k).symm
    have htsum_eq : ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤ := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine top_unique (le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top
        tendsto_const_nhds fun m ↦ ?_)
      obtain ⟨T, hT⟩ := hinf_hits m
      exact hT.trans
        (le_iSup (fun n : ℕ ↦
          ∑ k ∈ Finset.range n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ))) T)
    exact hω htsum_eq
  have hρAc_lt : ρ Aᶜ < 1 := by
    rw [measure_compl hA (measure_ne_top ρ A), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hρA.ne'
  have hF_zero : ∀ N : ℕ, μ (F N) = 0 := by
    intro N
    have hle_pow : ∀ m : ℕ, μ (F N) ≤ (ρ Aᶜ) ^ m := by
      intro m
      let s : Finset ℤ := (Finset.range m).image fun j : ℕ ↦ ((N + j + 1 : ℕ) : ℤ)
      have hcard : s.card = m := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
      have hsub : F N ⊆ (s : Set ℤ).pi fun _ ↦ Aᶜ := by
        intro ω hω i hi
        simp only [Finset.mem_coe, s, Finset.mem_image, Finset.mem_range] at hi
        obtain ⟨j, _, rfl⟩ := hi
        exact hω (N + j) (Nat.le_add_right N j)
      calc μ (F N) ≤ μ ((s : Set ℤ).pi fun _ ↦ Aᶜ) := measure_mono hsub
        _ = ∏ _i ∈ s, ρ Aᶜ := Measure.infinitePi_pi (fun _ : ℤ ↦ ρ) fun _ _ ↦ hA.compl
        _ = (ρ Aᶜ) ^ m := by rw [Finset.prod_const, hcard]
    have htend : Tendsto (fun m : ℕ ↦ (ρ Aᶜ) ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρAc_lt
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_pow)) bot_le
  have hSc_zero : μ Sᶜ = 0 :=
    le_antisymm ((measure_mono hcompl_sub).trans (measure_iUnion_null hF_zero).le) bot_le
  have hS_add := measure_add_measure_compl hS_meas (μ := μ)
  rw [hSc_zero, add_zero, measure_univ] at hS_add
  exact hS_add

/-- Concrete non-vacuity witness on `Fin 2`: a shift-invariant i.i.d. random environment flipping
fairly between two distinct lazy stochastic matrices (one asymmetric with Dobrushin coefficient at
most $1/4$, one the identity matrix with Dobrushin coefficient $1$) that satisfies all hypotheses
and conclusions of `piExistencePropRandom`. -/
theorem exists_randomEnvironment_witness :
    ∃ (μ : Measure (ℤ → Matrix (Fin 2) (Fin 2) ℝ)) (A : Set (Matrix (Fin 2) (Fin 2) ℝ))
      (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁ ≠ M₂ ∧
      IsProbabilityMeasure μ ∧
      (∀ᵐ ω ∂μ, ∀ s : ℤ, IsStochasticMatrix (ω s)) ∧
      (∀ᵐ ω ∂μ, ∀ s : ℤ, ∀ x : Fin 2, (1 / 2 : ℝ) ≤ ω s x x) ∧
      (∀ r : ℤ,
        MeasurePreserving (fun (ω : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℤ) ↦ ω (s + r)) μ μ) ∧
      A ⊆ stochasticMatrixSet (Fin 2) ∧
      MeasurableSet A ∧
      sSup (Matrix.dobrushinErgodicCoeff '' A) < 1 ∧
      μ {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤} = 1 ∧
      μ {ω | ω 0 = M₁} = 1 / 2 ∧
      μ {ω | ω 0 = M₂} = 1 / 2 ∧
      (∀ᵐ ω ∂μ, ∀ t : ℤ, HasRankOneLimitAt ω t (targetDistAt ω t)) := by
  have : IsProbabilityMeasure twoStateEnvStep := isProbabilityMeasure_twoStateEnvStep
  let μ : Measure (ℤ → Matrix (Fin 2) (Fin 2) ℝ) := Measure.infinitePi fun _ : ℤ ↦ twoStateEnvStep
  let A : Set (Matrix (Fin 2) (Fin 2) ℝ) := {randEnvMatA}
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hshift : ∀ r : ℤ,
      MeasurePreserving (fun (ω : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℤ) ↦ ω (s + r)) μ μ :=
    fun r ↦ measurePreserving_shift_infinitePi twoStateEnvStep r
  have hstep_ae_stoch : ∀ᵐ M ∂twoStateEnvStep, IsStochasticMatrix M := by
    rw [ae_iff]
    have hcomp : {M : Matrix (Fin 2) (Fin 2) ℝ | ¬ IsStochasticMatrix M} =
        (stochasticMatrixSet (Fin 2))ᶜ := rfl
    rw [hcomp, twoStateEnvStep, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_stochasticMatrixSet (Fin 2)).compl,
      Measure.dirac_apply' _ (measurableSet_stochasticMatrixSet (Fin 2)).compl]
    have hA_in : randEnvMatA ∉ (stochasticMatrixSet (Fin 2))ᶜ :=
      Set.notMem_compl_iff.mpr isStochasticMatrix_randEnvMatA
    have hB_in : randEnvMatB ∉ (stochasticMatrixSet (Fin 2))ᶜ :=
      Set.notMem_compl_iff.mpr (isStochasticMatrix_one (S := Fin 2))
    rw [Set.indicator_of_notMem hA_in, Set.indicator_of_notMem hB_in]
    simp
  have hstoch : ∀ᵐ ω ∂μ, ∀ s : ℤ, IsStochasticMatrix (ω s) :=
    ae_all_iff.mpr fun s ↦
      (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ twoStateEnvStep) s).quasiMeasurePreserving.ae
        hstep_ae_stoch
  have hstep_ae_lazy : ∀ᵐ M ∂twoStateEnvStep, ∀ x : Fin 2, (1 / 2 : ℝ) ≤ M x x := by
    rw [ae_iff]
    let L : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | ∀ x : Fin 2, (1 / 2 : ℝ) ≤ M x x}
    have hL_eq : L = ⋂ x : Fin 2, {M : Matrix (Fin 2) (Fin 2) ℝ | (1 / 2 : ℝ) ≤ M x x} := by
      ext M; simp [L]
    have hL_meas : MeasurableSet L := by
      rw [hL_eq]
      exact MeasurableSet.iInter fun x : Fin 2 ↦ measurableSet_Ici.preimage Matrix.measurable_apply
    have hA_lazy : randEnvMatA ∈ L := fun x ↦ by fin_cases x <;> norm_num [randEnvMatA]
    have hB_lazy : randEnvMatB ∈ L := fun x ↦ by fin_cases x <;> norm_num [randEnvMatB]
    change twoStateEnvStep Lᶜ = 0
    rw [twoStateEnvStep, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hL_meas.compl, Measure.dirac_apply' _ hL_meas.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hA_lazy),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hB_lazy)]
    simp
  have hlazy : ∀ᵐ ω ∂μ, ∀ s : ℤ, ∀ x : Fin 2, (1 / 2 : ℝ) ≤ ω s x x :=
    ae_all_iff.mpr fun s ↦
      (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ twoStateEnvStep) s).quasiMeasurePreserving.ae
        hstep_ae_lazy
  have hA_sub : A ⊆ stochasticMatrixSet (Fin 2) := fun M hM ↦ by
    rw [Set.mem_singleton_iff.mp hM]; exact isStochasticMatrix_randEnvMatA
  have hA_meas : MeasurableSet A := measurableSet_singleton randEnvMatA
  have hε : sSup (Matrix.dobrushinErgodicCoeff '' A) < 1 := by
    rw [Set.image_singleton, csSup_singleton]
    linarith [dobrushinCoeff_randEnvMatA]
  have hρA : twoStateEnvStep A = 1 / 2 := by
    rw [twoStateEnvStep, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hA_meas, Measure.dirac_apply' _ hA_meas,
      Set.indicator_of_mem (Set.mem_singleton randEnvMatA),
      Set.indicator_of_notMem (by simpa [A] using randEnvMatA_ne_randEnvMatB.symm)]
    simp
  have hρB : twoStateEnvStep {randEnvMatB} = 1 / 2 := by
    rw [twoStateEnvStep, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton randEnvMatB),
      Measure.dirac_apply' _ (measurableSet_singleton randEnvMatB),
      Set.indicator_of_notMem (by simpa using randEnvMatA_ne_randEnvMatB),
      Set.indicator_of_mem (Set.mem_singleton randEnvMatB)]
    simp
  have hinf : μ {ω | ∑' k : ℕ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω ((k + 1 : ℕ) : ℤ)) = ⊤} = 1 :=
    infinitePi_ae_tsum_indicator_eq_top twoStateEnvStep hA_meas
      (by rw [hρA]; exact ENNReal.half_pos one_ne_zero)
  have h0A : μ {ω | ω 0 = randEnvMatA} = 1 / 2 := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ twoStateEnvStep) (0 : ℤ)
    change μ (Function.eval (0 : ℤ) ⁻¹' A) = 1 / 2
    rw [hmp.measure_preimage hA_meas.nullMeasurableSet, hρA]
  have h0B : μ {ω | ω 0 = randEnvMatB} = 1 / 2 := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ twoStateEnvStep) (0 : ℤ)
    change μ (Function.eval (0 : ℤ) ⁻¹' {randEnvMatB}) = 1 / 2
    rw [hmp.measure_preimage (measurableSet_singleton randEnvMatB).nullMeasurableSet, hρB]
  have hlim := (piExistencePropRandom hstoch hshift hA_sub hA_meas hε hinf).2
  have htarget : ∀ᵐ ω ∂μ, ∀ t : ℤ, HasRankOneLimitAt ω t (targetDistAt ω t) := by
    filter_upwards [hlim] with ω hω t
    obtain ⟨πt, hπt⟩ := hω t
    rwa [targetDistAt_eq_of_hasRankOneLimitAt hπt]
  exact ⟨μ, A, randEnvMatA, randEnvMatB, randEnvMatA_ne_randEnvMatB, hprob, hstoch, hlazy, hshift,
    hA_sub, hA_meas, hε, hinf, h0A, h0B, htarget⟩

private noncomputable def lazyUniformMat (n : ℕ) (b : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if b then (3 / 4 : ℝ) else (1 / 2 : ℝ)) * (if i = j then 1 else 0) +
      (if b then (1 / 4 : ℝ) else (1 / 2 : ℝ)) * (n : ℝ)⁻¹

private lemma isStochasticMatrix_lazyUniformMat (n : ℕ) (b : Bool) :
    IsStochasticMatrix (lazyUniformMat n b) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [lazyUniformMat, Matrix.of_apply]
    cases b <;> split_ifs <;> positivity
  · have hn : (n : ℝ) ≠ 0 := by
      have : 0 < n := Fin.pos i
      positivity
    simp only [lazyUniformMat, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn]
    cases b <;> norm_num

private lemma lazyUniformMat_lazy (n : ℕ) (b : Bool) (x : Fin n) :
    (1 / 2 : ℝ) ≤ lazyUniformMat n b x x := by
  simp only [lazyUniformMat, Matrix.of_apply, ↓reduceIte, mul_one]
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [↓reduceIte]; linarith

private lemma lazyUniformMat_dobrushin_le (n : ℕ) (b : Bool) :
    (lazyUniformMat n b).dobrushinErgodicCoeff ≤ 3 / 4 := by
  refine (Matrix.dobrushinErgodicCoeff_le_iff _ (by norm_num)).mpr fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; rw [tvDistVec_self]; norm_num
  · rw [tvDistVec_apply]
    set c : ℝ := if b then (3 / 4 : ℝ) else (1 / 2 : ℝ)
    have hc0 : 0 ≤ c := by dsimp [c]; cases b <;> norm_num
    have hc_le : c ≤ 3 / 4 := by dsimp [c]; cases b <;> norm_num
    have hterm : ∀ z : Fin n,
        |lazyUniformMat n b x z - lazyUniformMat n b y z| =
          (if z = x then c else 0) + (if z = y then c else 0) := fun z ↦ by
      simp only [lazyUniformMat, Matrix.of_apply]
      have hdiff :
          (c * (if x = z then (1 : ℝ) else 0) +
            (if b then (1 / 4 : ℝ) else (1 / 2 : ℝ)) * (n : ℝ)⁻¹) -
          (c * (if y = z then (1 : ℝ) else 0) +
            (if b then (1 / 4 : ℝ) else (1 / 2 : ℝ)) * (n : ℝ)⁻¹) =
          c * ((if x = z then (1 : ℝ) else 0) - (if y = z then (1 : ℝ) else 0)) := by ring
      change |(c * (if x = z then (1 : ℝ) else 0) + _) -
        (c * (if y = z then (1 : ℝ) else 0) + _)| = _
      rw [hdiff]
      by_cases hzx : z = x
      · subst hzx
        have hzy : z ≠ y := hxy
        simp [hzy, Ne.symm hzy, abs_of_nonneg hc0]
      · by_cases hzy : z = y
        · subst hzy
          simp [hzx, Ne.symm hzx, abs_neg, abs_of_nonneg hc0]
        · simp [hzx, hzy, Ne.symm hzx, Ne.symm hzy]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith

private lemma hasRankOneLimitAt_lazyUniformChain {n : ℕ} (hn : 0 < n) (ω : ℤ → Bool) (u : ℤ) :
    HasRankOneLimitAt (fun s ↦ lazyUniformMat n (ω s)) u (fun _ ↦ (n : ℝ)⁻¹) := by
  have hn_r : (n : ℝ) ≠ 0 := by positivity
  have hprob : IsProbDist (fun _ : Fin n ↦ (n : ℝ)⁻¹) :=
    ⟨fun _ ↦ by positivity, by simp [mul_inv_cancel₀ hn_r]⟩
  have hstep : ∀ s : ℤ, (fun _ : Fin n ↦ (n : ℝ)⁻¹) ᵥ* lazyUniformMat n (ω s) =
      fun _ ↦ (n : ℝ)⁻¹ := by
    intro s; ext y
    simp only [Matrix.vecMul, dotProduct, lazyUniformMat, Matrix.of_apply, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ x : Fin n, (n : ℝ)⁻¹ *
        ((if ω s then (3 / 4 : ℝ) else (1 / 2 : ℝ)) * (if x = y then 1 else 0)) =
        (n : ℝ)⁻¹ * (if ω s then (3 / 4 : ℝ) else (1 / 2 : ℝ)) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [hxy]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    have h2 : ∑ _x : Fin n, (n : ℝ)⁻¹ *
        ((if ω s then (1 / 4 : ℝ) else (1 / 2 : ℝ)) * (n : ℝ)⁻¹) =
        (n : ℝ)⁻¹ * (if ω s then (1 / 4 : ℝ) else (1 / 2 : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_r]
    rw [h1, h2]
    cases ω s <;> simp <;> ring
  have hinv : ∀ r v : ℤ, r ≤ v →
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) =
        (fun _ : Fin n ↦ (n : ℝ)⁻¹) ᵥ* inhomogTransition (fun s ↦ lazyUniformMat n (ω s)) r v := by
    intro r v hrv
    obtain ⟨k, hk⟩ : ∃ k : ℕ, v = r + k := ⟨(v - r).toNat, by omega⟩
    subst hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hrk : r ≤ r + (k : ℤ) := by omega
      rw [show r + ((k + 1 : ℕ) : ℤ) = (r + (k : ℤ)) + 1 by omega,
        inhomogTransition_succ_right _ hrk, ← Matrix.vecMul_vecMul, ← ih hrk]
      exact (hstep _).symm
  have hpow : ∀ k : ℕ,
      (inhomogTransition (fun s ↦ lazyUniformMat n (ω s)) (u - k) u).dobrushinErgodicCoeff ≤
        (3 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [Matrix.dobrushinErgodicCoeff_le_one isStochasticMatrix_one]
    | succ k ih =>
      rw [show u - ((k + 1 : ℕ) : ℤ) = (u - k) - 1 by omega,
        inhomogTransition_succ_left _ (by omega : u - (k : ℤ) ≤ u), pow_succ']
      exact (Matrix.dobrushinErgodicCoeff_mul_le (isStochasticMatrix_lazyUniformMat n _) _).trans
        (mul_le_mul (lazyUniformMat_dobrushin_le n _) ih (Matrix.dobrushinErgodicCoeff_nonneg _)
          (by norm_num))
  refine ⟨hprob, fun x y ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨K, fun k hk ↦ ?_⟩
  let Pω : ℤ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ lazyUniformMat n (ω s)
  let πω : ℤ → Fin n → ℝ := fun _ _ ↦ (n : ℝ)⁻¹
  have htv := (tvDistVec_inhomogTransition_le_inhomogMixingDist Pω πω (u - k) u x).trans
    ((inhomogMixingDist_le_dobrushinErgodicCoeff (fun _ ↦ hprob) hinv
      (by omega : u - (k : ℤ) ≤ u)).trans (hpow k))
  have hsingle : |inhomogTransition Pω (u - k) u x y - πω u y| ≤
      2 * tvDistVec (inhomogTransition Pω (u - k) u x) (πω u) := by
    rw [tvDistVec_apply]
    have h1 := Finset.single_le_sum
      (f := fun z : Fin n ↦ |inhomogTransition Pω (u - k) u x z - πω u z|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
    linarith
  have hpow_le : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  rw [Real.dist_eq]
  linarith

private lemma thetaSeq_lazyUniformChain_ge {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n)
    (ω : ℤ → Bool) (t : ℕ) :
    (1 / 64 : ℝ) ≤ thetaSeq (fun s ↦ lazyUniformMat n (ω s)) (fun _ _ ↦ (n : ℝ)⁻¹) t := by
  let Pω : ℤ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ lazyUniformMat n (ω s)
  let πω : ℤ → Fin n → ℝ := fun _ _ ↦ (n : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [thetaSeq_def, Finset.le_inf'_iff]
  intro s _
  have hroc : rateOfChange Pω πω s = 1 := by
    rw [rateOfChange_def]
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun z _ ↦ by
      simp [πω, div_self (inv_ne_zero hn_pos.ne')])
    exact (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary (Fin n)))).trans_eq (by
      simp [πω, div_self (inv_ne_zero hn_pos.ne')])
  have hbot : (1 / 8 : ℝ) ≤ bottleneckRatio Pω πω s := by
    rw [bottleneckRatio_def]
    dsimp only
    split_ifs with hv
    · rw [Finset.le_inf'_iff]
      intro S hS
      obtain ⟨_, hSne, hSpi⟩ := Finset.mem_filter.mp hS
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have hsumS : ∑ z ∈ S, πω ((s : ℤ) - 1) z = (S.card : ℝ) * (n : ℝ)⁻¹ := by simp [πω]
      have hS_le : (S.card : ℝ) ≤ (n : ℝ) / 2 := by
        rw [hsumS] at hSpi
        have h1 := mul_le_mul_of_nonneg_right hSpi hn_pos.le
        rw [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one] at h1
        linarith
      have hSc_ge : (n : ℝ) / 2 ≤ (Sᶜ.card : ℝ) := by
        have hcard := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at hcard
        have hadd : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard
        linarith
      have hflow : ∀ (X Y : Finset (Fin n)),
          (X.card : ℝ) * (Y.card : ℝ) / (4 * (n : ℝ) ^ 2) ≤
            stationaryFlowSet Pω πω ((s : ℤ) - 1) X Y := fun X Y ↦ by
        simp only [stationaryFlowSet_apply, stationaryFlowPt_apply, πω]
        have hpt : ∀ y ∈ Y, ∀ x ∈ X,
            (n : ℝ)⁻¹ * ((1 / 4 : ℝ) * (n : ℝ)⁻¹) ≤
              (n : ℝ)⁻¹ * Pω ((s : ℤ) - 1 + 1) x y := fun y _ x _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
          simp only [Pω, lazyUniformMat, Matrix.of_apply]
          have h1 : 0 ≤ (if ω ((s : ℤ) - 1 + 1) then (3 / 4 : ℝ) else (1 / 2 : ℝ)) *
              (if x = y then 1 else 0) := by
            cases ω ((s : ℤ) - 1 + 1) <;> split_ifs <;> positivity
          have h2 : (1 / 4 : ℝ) * (n : ℝ)⁻¹ ≤
              (if ω ((s : ℤ) - 1 + 1) then (1 / 4 : ℝ) else (1 / 2 : ℝ)) * (n : ℝ)⁻¹ := by
            have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
            cases ω ((s : ℤ) - 1 + 1)
            · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
            · simp only [↓reduceIte]; linarith
          linarith
        calc (X.card : ℝ) * (Y.card : ℝ) / (4 * (n : ℝ) ^ 2)
            = ∑ _y ∈ Y, ∑ _x ∈ X, (n : ℝ)⁻¹ * ((1 / 4 : ℝ) * (n : ℝ)⁻¹) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
                field_simp [hn_pos.ne']
          _ ≤ ∑ y ∈ Y, ∑ x ∈ X, (n : ℝ)⁻¹ * Pω ((s : ℤ) - 1 + 1) x y :=
              Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun x hx ↦ hpt y hy x hx
      have hq1 := hflow S Sᶜ
      have hq2 := hflow Sᶜ S
      rw [evoPhi_def, hsumS, le_div_iff₀ (by positivity)]
      have hprod : (S.card : ℝ) * ((n : ℝ) / 2) ≤ (S.card : ℝ) * (Sᶜ.card : ℝ) :=
        mul_le_mul_of_nonneg_left hSc_ge hS_pos.le
      have h1 : (1 / 8 : ℝ) * (2 * ((S.card : ℝ) * (n : ℝ)⁻¹)) =
          2 * ((S.card : ℝ) * ((n : ℝ) / 2) / (4 * (n : ℝ) ^ 2)) := by
        field_simp [hn_pos.ne']
        ring
      have h2 : (S.card : ℝ) * ((n : ℝ) / 2) / (4 * (n : ℝ) ^ 2) ≤
          (S.card : ℝ) * (Sᶜ.card : ℝ) / (4 * (n : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hprod (by positivity)
      have h3 : (S.card : ℝ) * (Sᶜ.card : ℝ) / (4 * (n : ℝ) ^ 2) =
          (Sᶜ.card : ℝ) * (S.card : ℝ) / (4 * (n : ℝ) ^ 2) := by ring
      linarith
    · norm_num
  rw [hroc]
  have hsimp : (1 / 2 : ℝ) * (1 / (1 - (1 / 2 : ℝ) * 1)) = 1 := by norm_num
  rw [hsimp, one_mul]
  nlinarith

/-- Concrete non-vacuity witness for `probabilisticMainThCor`: a sequence of i.i.d. lazy random
environments on `Fin n` with uniform target distribution $\pi_t \equiv 1/n$ ($\beta = 1$) and
uniform bottleneck lower bound $\Theta_t \ge 1/64$ ($\kappa = 1/64$), establishing the w.h.p.
logarithmic mixing-time upper bound for $\varepsilon = 1/4$. -/
theorem exists_probabilisticMainThCor_witness :
    ∃ (μ : ℕ → Measure (ℤ → Bool))
      (P : ∀ n : ℕ, (ℤ → Bool) → ℤ → Matrix (Fin n) (Fin n) ℝ)
      (π : ∀ n : ℕ, (ℤ → Bool) → ℤ → Fin n → ℝ),
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ n ω s, IsStochasticMatrix (P n ω s)) ∧
      (∀ n ω s x, (1 / 2 : ℝ) ≤ P n ω s x x) ∧
      (∀ᶠ n in Filter.atTop, ∀ ω u, HasRankOneLimitAt (P n ω) u (π n ω u)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (μ n).real
        {ω : ℤ → Bool | (inhomogMixingTime (P n ω) (π n ω) (1 / 4 : ℝ) 0 : ℝ) ≤
          1 + (2 / (1 / 64 : ℝ)) * (Real.log ((n : ℝ) ^ (1 : ℝ) / 2) + Real.log (1 / 4 : ℝ)⁻¹)})
        Filter.atTop (nhds 1) := by
  let ρ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_iff.mpr <| by
    simp only [ρ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      one_div, ENNReal.inv_two_add_inv_two]
  let μ : ℕ → Measure (ℤ → Bool) := fun _ ↦ Measure.infinitePi fun _ : ℤ ↦ ρ
  let P : ∀ n : ℕ, (ℤ → Bool) → ℤ → Matrix (Fin n) (Fin n) ℝ := fun n ω s ↦ lazyUniformMat n (ω s)
  let π : ∀ n : ℕ, (ℤ → Bool) → ℤ → Fin n → ℝ := fun n _ _ _ ↦ (n : ℝ)⁻¹
  have hπ_lim : ∀ᶠ n in atTop, ∀ ω : ℤ → Bool, ∀ u : ℤ, HasRankOneLimitAt (P n ω) u (π n ω u) :=
    (eventually_gt_atTop 0).mono fun _ hn ω u ↦ hasRankOneLimitAt_lazyUniformChain hn ω u
  have hpiMin_eq : ∀ n : ℕ,
      {ω : ℤ → Bool | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        (n : ℝ) ^ (-(1 : ℝ)) ≤ piMin (π n ω) t} = Set.univ := fun n ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro _ t _
    rw [piMin_def, Finset.le_inf'_iff]
    intro z _
    simp [π, Real.rpow_neg_one]
  have hTheta_eq : ∀ᶠ n in atTop,
      {ω : ℤ → Bool | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        (1 / 64 : ℝ) ≤ thetaSeq (P n ω) (π n ω) t} = Set.univ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro _ t _
    exact thetaSeq_lazyUniformChain_ge hn ω t
  refine ⟨μ, P, π, fun _ ↦ inferInstance, fun n ω s ↦ isStochasticMatrix_lazyUniformMat n (ω s),
    fun n ω s x ↦ lazyUniformMat_lazy n (ω s) x, hπ_lim, ?_⟩
  exact probabilisticMainThCor μ P π
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω s ↦ isStochasticMatrix_lazyUniformMat n (ω s))
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω s x ↦ lazyUniformMat_lazy n (ω s) x)
    (hπ_lim.mono fun n h ↦ ae_of_all _ h)
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 64)
    (Eventually.of_forall fun n ↦ by rw [hpiMin_eq n]; exact nullMeasurableSet_univ)
    (hTheta_eq.mono fun n h ↦ by rw [h]; exact nullMeasurableSet_univ)
    (by simp_rw [hpiMin_eq, probReal_univ]; exact tendsto_const_nhds)
    (tendsto_const_nhds.congr' (hTheta_eq.mono fun n h ↦ by dsimp only; rw [h, probReal_univ]))
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)

end Witnesses

end

end Papers.arxiv_2309_14790
