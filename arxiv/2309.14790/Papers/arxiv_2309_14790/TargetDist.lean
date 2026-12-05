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
public import Mathlib.Data.Set.Restrict
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Target Distributions and Mixing Time for Time-Inhomogeneous Markov Chains

This module formalizes Section 2 and Appendix A of Raphael Erb, *"Bounds on Mixing Time for
Time-Inhomogeneous Markov Chains"* (`arXiv:2309.14790v1`,
`markovMixingBounds.tex`, lines 108–194 and 1121–1164):

1. **Dobrushin's ergodic coefficient**: positive-part representation
   $\delta(M) = \sup_{x, y} \sum_z [M(x, z) - M(y, z)]^+ \in [0, 1]$
   (`dobrushinCoeff_eq_sSup_sum_posPart`), submultiplicativity $\delta(MN) \le \delta(M)\delta(N)$
   (`deltasubmult`), and variational attainment over probability distributions
   (`distProbSup`, `convexityLemma`).
2. **Backward ergodicity and time-dependent target distributions**: the iterative
   block-contraction sequence (`nextBlockTime`, `blockTimeSeq`) in `WithBot ℤ`, strict
   antitonicity and infinitude equivalence (`blockTimeSeq_strictAnti_of_ne_bot`,
   `infinite_blockTimeSeq_iff_forall_ne_bot`), the Cauchy convergence lemma when
   $\lim_{k \to \infty} \delta(P^{t - k, t}) = 0$ (`Lemmaexist`), the block-contraction
   existence theorem (`deterministicExistenceProp`), and the time-dependent invariance identity
   $\pi_t = \pi_r P^{r, t}$ (`matrixMultProp`).
3. **Law of the stationary chain**: Kolmogorov projective-limit realization on $\mathbb{Z} \to V$
   (`stationaryChainLaw`) with time-$t$ marginals $\pi_t$ (`stationaryChainLaw_eval_singleton`),
   stationary flow weights (`stationaryChainLaw_mem_pair_singleton`), and forward-ray restriction
   compatibility (`stationaryChainLaw_restrict_Ici_compat`).
4. **Time-inhomogeneous mixing distance and mixing time**: $d(s, t)$ and
   $t_{\mathrm{mix}}^P(\varepsilon, s)$ (`mixingDist`, `mixingTime`), monotonicity in both time
   arguments, and the comparison bounds $d(s, t) \le \delta(P^{s, t}) \le 2\,d(s, t)$ (`lemma3`).
5. **Non-vacuity witness on `Fin 2`**: an explicit inhomogeneous two-state chain with
   genuinely time-dependent target distributions exercising `deterministicExistenceProp`,
   `matrixMultProp`, `stationaryChainLaw`, and `lemma3`.

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 2.1, Eq. (2.2): `dobrushinCoeff_eq_sSup_sum_posPart`.
  * Section 2.1, Proposition 2.1: `nextBlockTime`, `blockTimeSeq`,
    `blockTimeSeq_strictAnti_of_ne_bot`, `infinite_blockTimeSeq_iff_forall_ne_bot`,
    `deterministicExistenceProp`.
  * Section 2.1, Lemma 2.2: `deltasubmult`.
  * Section 2.1 & Appendix A, Lemma 2.3: `Lemmaexist`.
  * Appendix A, Lemma A.1: `distProbSup`, `convexityLemma`.
  * Section 2.1, Lemma 2.4 & Eq. (2.6)–(2.7): `matrixMultProp`, `matrixMultProp_of_le`,
    `stationaryChainLaw`, `stationaryChainLaw_eval_singleton`,
    `stationaryChainLaw_mem_pair_singleton`, `stationaryChainLaw_restrict_Ici_compat`.
  * Section 2.2, Definition 2.5 & Lemma 2.6: `mixingDist`, `mixingTime`, `lemma3`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Dobrushin's Ergodic Coefficient and Variational Attainment -/

section DobrushinCharacterizations

private lemma sum_posPart_sub_eq_tvDistVec {V : Type*} [Fintype V] {μ ν : V → ℝ}
    (hsum : ∑ z : V, μ z = ∑ z : V, ν z) :
    ∑ z : V, max (μ z - ν z) 0 = tvDistVec μ ν := by
  have hmax : ∀ a : ℝ, max a 0 = (1 / 2 : ℝ) * (a + |a|) := fun a ↦ by
    rcases le_total a 0 with h | h
    · simp [h, abs_of_nonpos h]
    · simp [h, abs_of_nonneg h]; ring
  simp_rw [hmax, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, sub_self,
    zero_add, tvDistVec_apply]

/-- Positive-part characterization and unit-interval bounds for Dobrushin's ergodic coefficient
$\delta(M) = \sup_{x, y \in V} \sum_{z \in V} \max(M(x, z) - M(y, z), 0) \in [0, 1]$ of a
row-stochastic matrix $M$. -/
theorem dobrushinCoeff_eq_sSup_sum_posPart {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    M.dobrushinErgodicCoeff =
        sSup {r : ℝ | ∃ x y : V, r = ∑ z : V, max (M x z - M y z) 0} ∧
      0 ≤ M.dobrushinErgodicCoeff ∧ M.dobrushinErgodicCoeff ≤ 1 := by
  refine ⟨?_, Matrix.dobrushinErgodicCoeff_nonneg M, Matrix.dobrushinErgodicCoeff_le_one hM⟩
  rw [Matrix.dobrushinErgodicCoeff_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ exists_congr fun y ↦ ?_
  rw [sum_posPart_sub_eq_tvDistVec ((hM.row_sum x).trans (hM.row_sum y).symm)]

/-- Dobrushin's ergodic coefficient of a row-stochastic matrix lies in $[0, 1]$. -/
theorem dobrushinCoeff_mem_Icc {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    M.dobrushinErgodicCoeff ∈ Set.Icc 0 1 :=
  ⟨Matrix.dobrushinErgodicCoeff_nonneg M, Matrix.dobrushinErgodicCoeff_le_one hM⟩

/-- Submultiplicativity of Dobrushin's ergodic coefficient:
$\delta(M N) \le \delta(M)\,\delta(N)$ whenever $M$ is row-stochastic. -/
theorem deltasubmult {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (N : Matrix V V ℝ) :
    (M * N).dobrushinErgodicCoeff ≤ M.dobrushinErgodicCoeff * N.dobrushinErgodicCoeff :=
  Matrix.dobrushinErgodicCoeff_mul_le hM N

/-- Supremum of the total-variation distance $\|\mu P^{s, t} - \nu P^{s, t}\|_{\mathrm{TV}}$
over all pairs of probability distributions $\mu, \nu$ on $V$. -/
noncomputable def distProbSup {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (s t : ℤ) : ℝ :=
  sSup {r : ℝ | ∃ μ ν : V → ℝ, IsProbDist μ ∧ IsProbDist ν ∧
    r = tvDistVec (μ ᵥ* inhomogTransition P s t) (ν ᵥ* inhomogTransition P s t)}

/-- Definitional unfolding of `distProbSup`. -/
theorem distProbSup_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (s t : ℤ) :
    distProbSup P s t = sSup {r : ℝ | ∃ μ ν : V → ℝ, IsProbDist μ ∧ IsProbDist ν ∧
      r = tvDistVec (μ ᵥ* inhomogTransition P s t) (ν ᵥ* inhomogTransition P s t)} :=
  rfl

/-- Equality of the variational supremum `distProbSup P s t` and $\delta(P^{s, t})$. -/
theorem distProbSup_eq_dobrushinCoeff {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (s t : ℤ) :
    distProbSup P s t = (inhomogTransition P s t).dobrushinErgodicCoeff :=
  (Matrix.dobrushinErgodicCoeff_eq_sSup_tvDistVec (inhomogTransition P s t)).symm

/-- Variational attainment and equality $\hat{d}(s, t) = \delta(P^{s, t})$ over probability
distributions on a nonempty finite state space $V$. -/
theorem convexityLemma {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (s t : ℤ) :
    (∃ μ ν : V → ℝ, IsProbDist μ ∧ IsProbDist ν ∧
      tvDistVec (μ ᵥ* inhomogTransition P s t) (ν ᵥ* inhomogTransition P s t) =
        distProbSup P s t) ∧
    distProbSup P s t = (inhomogTransition P s t).dobrushinErgodicCoeff := by
  have heq := distProbSup_eq_dobrushinCoeff P s t
  obtain ⟨μ, ν, hμ, hν, hatt⟩ :=
    Matrix.exists_isProbDist_tvDistVec_vecMul_eq_dobrushinErgodicCoeff (inhomogTransition P s t)
  exact ⟨⟨μ, ν, hμ, hν, hatt.trans heq.symm⟩, heq⟩

end DobrushinCharacterizations

/-! ### 2. Backward Block-Contraction Sequence and Target Distributions -/

section BlockContractionAndExistence

/-- One step of the backward block-contraction sequence in `WithBot ℤ`: for an integer time $m$,
returns the largest integer $s < m$ with $\delta(P^{s, m}) \le 1 - \varepsilon$ if nonempty, and
`⊥` otherwise; maps `⊥` to `⊥`. -/
noncomputable def nextBlockTime {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (ε : ℝ) (u : WithBot ℤ) : WithBot ℤ := by
  classical
  exact WithBot.recBotCoe ⊥ (fun m : ℤ ↦
    let S : Set ℤ := {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε}
    if h : S.Nonempty then ((sSup S : ℤ) : WithBot ℤ) else ⊥) u

/-- Applying `nextBlockTime` at `⊥` returns `⊥`. -/
@[simp, grind =]
theorem nextBlockTime_bot {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (ε : ℝ) :
    nextBlockTime P ε ⊥ = ⊥ :=
  rfl

/-- Evaluation of `nextBlockTime` at an integer time $m \in \mathbb{Z}$ when the contracting
predecessor set is nonempty. -/
theorem nextBlockTime_coe_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (ε : ℝ) {m : ℤ}
    (h : {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε}.Nonempty) :
    nextBlockTime P ε (m : ℤ) =
      ((sSup {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε} : ℤ) :
        WithBot ℤ) := by
  classical
  change (if h' : {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε}.Nonempty
    then ((sSup {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε} : ℤ) :
      WithBot ℤ)
    else ⊥) = _
  rw [dite_eq_left h]

/-- Evaluation of `nextBlockTime` at an integer time $m \in \mathbb{Z}$ when no contracting
predecessor exists. -/
theorem nextBlockTime_coe_of_not_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (ε : ℝ) {m : ℤ}
    (h : ¬ {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε}.Nonempty) :
    nextBlockTime P ε (m : ℤ) = ⊥ := by
  classical
  change (if h' : {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε}.Nonempty
    then ((sSup {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε} : ℤ) :
      WithBot ℤ)
    else ⊥) = _
  rw [dite_eq_right h]

/-- Iterative backward block-contraction sequence in `WithBot ℤ` starting at $t_0 = t$ and
advancing via `nextBlockTime P ε`. -/
noncomputable def blockTimeSeq {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (t : ℤ) (ε : ℝ) : ℕ → WithBot ℤ
  | 0 => (t : WithBot ℤ)
  | k + 1 => nextBlockTime P ε (blockTimeSeq P t ε k)

/-- Initial term of `blockTimeSeq`. -/
@[simp, grind =]
theorem blockTimeSeq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (t : ℤ) (ε : ℝ) :
    blockTimeSeq P t ε 0 = (t : WithBot ℤ) :=
  rfl

/-- Recurrence step of `blockTimeSeq`. -/
@[simp, grind =]
theorem blockTimeSeq_succ {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (t : ℤ) (ε : ℝ) (k : ℕ) :
    blockTimeSeq P t ε (k + 1) = nextBlockTime P ε (blockTimeSeq P t ε k) :=
  rfl

private lemma nextBlockTime_lt_and_dobrushin_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (ε : ℝ) (m : ℤ)
    (hne : nextBlockTime P ε (m : ℤ) ≠ ⊥) :
    ∃ s : ℤ, nextBlockTime P ε (m : ℤ) = (s : ℤ) ∧ s < m ∧
      (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε := by
  let S : Set ℤ := {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - ε}
  by_cases hS : S.Nonempty
  · have hbdd : BddAbove S := ⟨m, fun _ hs ↦ hs.1.le⟩
    have hmem : sSup S ∈ S := Int.csSup_mem hS hbdd
    exact ⟨sSup S, nextBlockTime_coe_of_nonempty P ε hS, hmem.1, hmem.2⟩
  · exact (hne (nextBlockTime_coe_of_not_nonempty P ε hS)).elim

private lemma nextBlockTime_lt_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (ε : ℝ) (u : WithBot ℤ) (hne : nextBlockTime P ε u ≠ ⊥) :
    nextBlockTime P ε u < u := by
  induction u using WithBot.recBotCoe with
  | bot => exact (hne rfl).elim
  | coe m =>
    obtain ⟨s, hs_eq, hsm, _⟩ := nextBlockTime_lt_and_dobrushin_le P ε m hne
    rw [hs_eq]
    exact WithBot.coe_lt_coe.mpr hsm

private lemma blockTimeSeq_eq_bot_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (t : ℤ) (ε : ℝ) {j k : ℕ} (hjk : j ≤ k)
    (hj : blockTimeSeq P t ε j = ⊥) :
    blockTimeSeq P t ε k = ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction m with
  | zero => simpa using hj
  | succ m ih => rw [← add_assoc, blockTimeSeq_succ, ih (by omega), nextBlockTime_bot]

/-- When `blockTimeSeq P t ε` never reaches `⊥`, it is strictly decreasing on $\mathbb{N}$. -/
theorem blockTimeSeq_strictAnti_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} {t : ℤ} {ε : ℝ}
    (hne : ∀ k, blockTimeSeq P t ε k ≠ ⊥) :
    StrictAnti (blockTimeSeq P t ε) :=
  strictAnti_nat_of_succ_lt fun k ↦
    nextBlockTime_lt_of_ne_bot P ε (blockTimeSeq P t ε k) (hne (k + 1))

/-- The set of integer times visited by `blockTimeSeq P t ε` at steps $k \ge 1$ is infinite if
and only if `blockTimeSeq P t ε k ≠ ⊥` for every $k \in \mathbb{N}$. -/
theorem infinite_blockTimeSeq_iff_forall_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (t : ℤ) (ε : ℝ) :
    Set.Infinite {z : ℤ | ∃ k ≥ 1, blockTimeSeq P t ε k = (z : ℤ)} ↔
      ∀ k, blockTimeSeq P t ε k ≠ ⊥ := by
  constructor
  · intro hinf
    by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    have hsub : {z : ℤ | ∃ k ≥ 1, blockTimeSeq P t ε k = (z : ℤ)} ⊆
        Set.range (fun k : Fin k₀ ↦ (blockTimeSeq P t ε k).unbotD 0) := by
      rintro z ⟨k, _, hkz⟩
      have hlt : k < k₀ := by
        by_contra hge
        have hbot := blockTimeSeq_eq_bot_of_le P t ε (not_lt.mp hge) hk₀
        rw [hkz] at hbot
        exact WithBot.coe_ne_bot hbot
      refine ⟨⟨k, hlt⟩, ?_⟩
      dsimp only
      rw [hkz]
      rfl
    exact hinf ((Set.finite_range _).subset hsub)
  · intro hne
    let f : ℕ → ℤ := fun n ↦ (blockTimeSeq P t ε (n + 1)).unbot (hne (n + 1))
    have hcoe : ∀ n : ℕ, ((f n : ℤ) : WithBot ℤ) = blockTimeSeq P t ε (n + 1) :=
      fun n ↦ WithBot.coe_unbot _ (hne (n + 1))
    have hinj : Function.Injective f := by
      intro m n hmn
      have hseq : blockTimeSeq P t ε (m + 1) = blockTimeSeq P t ε (n + 1) := by
        rw [← hcoe m, ← hcoe n, hmn]
      exact Nat.succ_injective ((blockTimeSeq_strictAnti_of_ne_bot hne).injective hseq)
    have hmem : ∀ n : ℕ, f n ∈ {z : ℤ | ∃ k ≥ 1, blockTimeSeq P t ε k = (z : ℤ)} :=
      fun n ↦ ⟨n + 1, Nat.succ_pos n, (hcoe n).symm⟩
    exact Set.infinite_of_injective_forall_mem hinj hmem

/-- Existence of a rank-1 limiting matrix $Q$ when $\lim_{k \to \infty} \delta(P^{t - k, t}) = 0$.
-/
theorem Lemmaexist {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u)) (t : ℤ)
    (hlim : Tendsto (fun k : ℕ ↦ (inhomogTransition P (t - k) t).dobrushinErgodicCoeff)
      atTop (𝓝 0)) :
    ∃ (Q : Matrix V V ℝ) (π : V → ℝ),
      IsProbDist π ∧
      Q.dobrushinErgodicCoeff = 0 ∧
      (∀ x y : V, Q x y = π y) ∧
      (∀ x y : V, Tendsto (fun k : ℕ ↦ inhomogTransition P (t - k) t x y) atTop (𝓝 (Q x y))) := by
  obtain ⟨π, hπ, _⟩ := exists_hasRankOneLimitAt_of_tendsto_dobrushin hP t hlim
  refine ⟨fun _ y ↦ π y, π, hπ.1, (Matrix.dobrushinErgodicCoeff_eq_zero_iff _).mpr fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, hπ.2⟩

/-- Existence of backward rank-1 limiting matrices $Q^t$ and time-dependent target distributions
$\pi_t$ under infinite backward block-contraction sequences. -/
theorem deterministicExistenceProp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hinf : ∀ t : ℤ, ∃ ε > 0,
      Set.Infinite {z : ℤ | ∃ k ≥ 1, blockTimeSeq P t ε k = (z : ℤ)}) :
    ∃ (Q : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ),
      (∀ t x y, Tendsto (fun k : ℕ ↦ inhomogTransition P (t - k) t x y) atTop (𝓝 (Q t x y))) ∧
      (∀ t, (Q t).dobrushinErgodicCoeff = 0) ∧
      (∀ t, HasRankOneLimitAt P t (π t)) ∧
      (∀ t x y, Q t x y = π t y) := by
  have hex : ∀ t : ℤ, ∃ πt : V → ℝ, HasRankOneLimitAt P t πt := by
    intro t
    obtain ⟨ε, hε, ht_inf⟩ := hinf t
    have hne : ∀ k : ℕ, blockTimeSeq P t ε k ≠ ⊥ :=
      (infinite_blockTimeSeq_iff_forall_ne_bot P t ε).mp ht_inf
    let tSeq : ℕ → ℤ := fun k ↦ (blockTimeSeq P t ε k).unbot (hne k)
    have hcoe : ∀ k : ℕ, ((tSeq k : ℤ) : WithBot ℤ) = blockTimeSeq P t ε k :=
      fun k ↦ WithBot.coe_unbot _ (hne k)
    have ht0 : tSeq 0 = t := by
      apply WithBot.coe_injective
      rw [hcoe 0, blockTimeSeq_zero]
    have ht_strict : ∀ k : ℕ, tSeq (k + 1) < tSeq k := by
      intro k
      rw [← WithBot.coe_lt_coe, hcoe (k + 1), hcoe k]
      exact blockTimeSeq_strictAnti_of_ne_bot hne (Nat.lt_succ_self k)
    have hblock : ∀ k : ℕ,
        (inhomogTransition P (tSeq (k + 1)) (tSeq k)).dobrushinErgodicCoeff ≤ 1 - ε := by
      intro k
      have hstep : nextBlockTime P ε ((tSeq k : ℤ) : WithBot ℤ) ≠ ⊥ := by
        rw [hcoe k, ← blockTimeSeq_succ]
        exact hne (k + 1)
      obtain ⟨s, hs_eq, _, hs_le⟩ := nextBlockTime_lt_and_dobrushin_le P ε (tSeq k) hstep
      have hs_tSeq : tSeq (k + 1) = s := by
        apply WithBot.coe_injective
        rw [hcoe (k + 1), blockTimeSeq_succ, ← hcoe k, hs_eq]
      rwa [hs_tSeq]
    obtain ⟨πt, hπt, _⟩ :=
      (exists_hasRankOneLimitAt_of_block_dobrushin hP t hε tSeq ht0 ht_strict hblock).2
    exact ⟨πt, hπt⟩
  choose π hπ using hex
  refine ⟨fun t _ y ↦ π t y, π, fun t x y ↦ (hπ t).2 x y,
    fun t ↦ (Matrix.dobrushinErgodicCoeff_eq_zero_iff _).mpr fun _ _ ↦ rfl, hπ, fun _ _ _ ↦ rfl⟩

/-- Time-dependent invariance of the target distributions: $\pi_t = \pi_r P^{r, t}$ for all
$r < t$ in $\mathbb{Z}$. -/
theorem matrixMultProp {V : Type*} [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) {r t : ℤ} (hrt : r < t) :
    π t = π r ᵥ* inhomogTransition P r t :=
  hasRankOneLimitAt_vecMul_inhomogTransition hrt.le (hπ r) (hπ t)

/-- Time-dependent invariance of the target distributions for all $r \le t$ in $\mathbb{Z}$. -/
theorem matrixMultProp_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) {r t : ℤ} (hrt : r ≤ t) :
    π t = π r ᵥ* inhomogTransition P r t :=
  hasRankOneLimitAt_vecMul_inhomogTransition hrt (hπ r) (hπ t)

end BlockContractionAndExistence

/-! ### 3. Law of the Stationary Chain -/

section StationaryChain

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
  {π : ℤ → V → ℝ} (hπ : ∀ t, IsProbDist (π t))
  (hπ_inv : ∀ r t, r ≤ t → π t = π r ᵥ* inhomogTransition P r t)

/-- Law of the stationary time-inhomogeneous Markov chain on $\mathbb{Z} \to V$ realized via
Kolmogorov's extension theorem. -/
noncomputable def stationaryChainLaw : Measure (ℤ → V) :=
  inhomogStationaryLaw hP hπ hπ_inv

/-- Definitional unfolding of `stationaryChainLaw`. -/
theorem stationaryChainLaw_def :
    stationaryChainLaw hP hπ hπ_inv = inhomogStationaryLaw hP hπ hπ_inv :=
  rfl

/-- `stationaryChainLaw` is a probability measure on $\mathbb{Z} \to V$. -/
instance instIsProbabilityMeasureStationaryChainLaw :
    IsProbabilityMeasure (stationaryChainLaw hP hπ hπ_inv) :=
  instIsProbabilityMeasureInhomogStationaryLaw hP hπ hπ_inv

/-- Time-$t$ marginal distribution of `stationaryChainLaw`:
$\mathbb{P}^P(X_t = y) = \pi_t(y)$. -/
theorem stationaryChainLaw_eval_singleton (t : ℤ) (y : V) :
    (stationaryChainLaw hP hπ hπ_inv).real {ω : ℤ → V | ω t = y} = π t y :=
  inhomogStationaryLaw_eval_singleton hP hπ hπ_inv t y

/-- Two-time consecutive joint mass under `stationaryChainLaw`:
$\mathbb{P}^P(X_t = x, X_{t + 1} = y) = \pi_t(x)\,P_{t + 1}(x, y)$. -/
theorem stationaryChainLaw_pair_singleton (t : ℤ) (x y : V) :
    (stationaryChainLaw hP hπ hπ_inv).real {ω : ℤ → V | ω t = x ∧ ω (t + 1) = y} =
      π t x * P (t + 1) x y :=
  inhomogStationaryLaw_pair_singleton hP hπ hπ_inv t x y

/-- Stationary flow identity from a subset $A \subseteq V$ to a state $y \in V$:
$\mathbb{P}^P(X_t \in A, X_{t + 1} = y) = \sum_{x \in A} \pi_t(x)\,P_{t + 1}(x, y)$. -/
theorem stationaryChainLaw_mem_pair_singleton (t : ℤ) (A : Finset V) (y : V) :
    (stationaryChainLaw hP hπ hπ_inv).real {ω : ℤ → V | ω t ∈ A ∧ ω (t + 1) = y} =
      ∑ x ∈ A, π t x * P (t + 1) x y :=
  inhomogStationaryLaw_mem_pair_singleton hP hπ hπ_inv t A y

/-- Forward-ray restriction compatibility: restricting `stationaryChainLaw` to $[t, \infty)$
agrees with pushing forward its restriction on $[t - 1, \infty)$ along coordinate restriction. -/
theorem stationaryChainLaw_restrict_Ici_compat (t : ℤ) :
    (stationaryChainLaw hP hπ hπ_inv).map (Set.Ici t).domRestrict =
      ((stationaryChainLaw hP hπ hπ_inv).map ({u : ℤ | t - 1 ≤ u}).domRestrict).map
        (Set.domRestrict₂ (π := fun _ ↦ V) (s := Set.Ici t) (t := {u : ℤ | t - 1 ≤ u})
          fun _ hu ↦ (sub_one_lt t).le.trans hu) := by
  have hsub : Set.Ici t ⊆ {u : ℤ | t - 1 ≤ u} := fun _ hu ↦ (sub_one_lt t).le.trans hu
  have hmeas₁ : Measurable (({u : ℤ | t - 1 ≤ u} : Set ℤ).domRestrict (π := fun _ ↦ V)) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply u.1
  have hmeas₂ : Measurable (Set.domRestrict₂ (π := fun _ ↦ V) hsub) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (⟨u.1, hsub u.2⟩ : {u : ℤ | t - 1 ≤ u})
  rw [Measure.map_map hmeas₂ hmeas₁]
  rfl

end StationaryChain

/-! ### 4. Time-Inhomogeneous Mixing Distance and Mixing Time -/

section MixingTime

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Worst-case total-variation distance at time $t$ starting from time $s$:
$d(s, t) = \sup_{x \in V} \|P^{s, t}(x, \cdot) - \pi_t(\cdot)\|_{\mathrm{TV}}$. -/
noncomputable def mixingDist (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (s t : ℤ) : ℝ :=
  inhomogMixingDist P π s t

/-- Definitional unfolding of `mixingDist`. -/
theorem mixingDist_def (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (s t : ℤ) :
    mixingDist P π s t = inhomogMixingDist P π s t :=
  rfl

/-- Time-inhomogeneous $\varepsilon$-mixing time starting at time $s \in \mathbb{Z}$:
$t_{\mathrm{mix}}^P(\varepsilon, s) = \inf \{t \ge 0 : d(s, s + t) \le \varepsilon\}$. -/
noncomputable def mixingTime (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (ε : ℝ) (s : ℤ) : ℕ :=
  inhomogMixingTime P π ε s

/-- Definitional unfolding of `mixingTime`. -/
theorem mixingTime_def (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (ε : ℝ) (s : ℤ) :
    mixingTime P π ε s = inhomogMixingTime P π ε s :=
  rfl

/-- Upper bound on `mixingTime P π ε s` from an explicit horizon $t \in \mathbb{N}$ satisfying
$d(s, s + t) \le \varepsilon$. -/
theorem mixingTime_le_of_le (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    {ε : ℝ} {s : ℤ} {t : ℕ} (ht : mixingDist P π s (s + (t : ℤ)) ≤ ε) :
    mixingTime P π ε s ≤ t :=
  inhomogMixingTime_le_of_le P π ht

/-- Guarded attainment of the threshold $\varepsilon$ at `mixingTime P π ε s`. -/
theorem mixingDist_mixingTime_le (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    {ε : ℝ} {s : ℤ} (h : ∃ t : ℕ, mixingDist P π s (s + (t : ℤ)) ≤ ε) :
    mixingDist P π s (s + (mixingTime P π ε s : ℤ)) ≤ ε :=
  inhomogMixingDist_inhomogMixingTime_le P π h

/-- Right-endpoint antitonicity of the mixing distance: $d(u, t) \le d(u, s)$ for
$u \le s \le t$. -/
theorem mixingDist_antitone_right {P : ℤ → Matrix V V ℝ}
    (hP : ∀ v, IsStochasticMatrix (P v)) {π : ℤ → V → ℝ}
    (hπ : ∀ v, HasRankOneLimitAt P v (π v)) {u s t : ℤ} (hus : u ≤ s) (hst : s ≤ t) :
    mixingDist P π u t ≤ mixingDist P π u s :=
  inhomogMixingDist_antitone_right hP (fun v ↦ (hπ v).1)
    (fun _ _ hrv ↦ matrixMultProp_of_le hπ hrv) hus hst

/-- Left-endpoint antitonicity of the mixing distance: $d(u, t) \le d(s, t)$ for
$u \le s \le t$. -/
theorem mixingDist_antitone_left {P : ℤ → Matrix V V ℝ}
    (hP : ∀ v, IsStochasticMatrix (P v)) (π : ℤ → V → ℝ)
    {u s t : ℤ} (hus : u ≤ s) (hst : s ≤ t) :
    mixingDist P π u t ≤ mixingDist P π s t :=
  inhomogMixingDist_antitone_left hP π hus hst

/-- Upper bound $d(s, t) \le \delta(P^{s, t})$ for $s \le t$. -/
theorem mixingDist_le_dobrushinCoeff {P : ℤ → Matrix V V ℝ}
    {π : ℤ → V → ℝ} (hπ : ∀ v, HasRankOneLimitAt P v (π v))
    {s t : ℤ} (hst : s ≤ t) :
    mixingDist P π s t ≤ (inhomogTransition P s t).dobrushinErgodicCoeff :=
  inhomogMixingDist_le_dobrushinErgodicCoeff (fun v ↦ (hπ v).1)
    (fun _ _ hrv ↦ matrixMultProp_of_le hπ hrv) hst

/-- Lower bound $\delta(P^{s, t}) \le 2\,d(s, t)$ for all $s, t \in \mathbb{Z}$. -/
theorem dobrushinCoeff_le_two_mul_mixingDist (P : ℤ → Matrix V V ℝ)
    (π : ℤ → V → ℝ) (s t : ℤ) :
    (inhomogTransition P s t).dobrushinErgodicCoeff ≤ 2 * mixingDist P π s t :=
  dobrushinErgodicCoeff_le_two_mul_inhomogMixingDist P π s t

/-- Monotonicity and Dobrushin comparison for the time-inhomogeneous mixing distance:
for $u \le s \le t$, $d(u, t) \le d(u, s)$, $d(u, t) \le d(s, t)$, and
$d(s, t) \le \delta(P^{s, t}) \le 2\,d(s, t)$. -/
theorem lemma3 {P : ℤ → Matrix V V ℝ} (hP : ∀ v, IsStochasticMatrix (P v))
    {π : ℤ → V → ℝ} (hπ : ∀ v, HasRankOneLimitAt P v (π v))
    {u s t : ℤ} (hus : u ≤ s) (hst : s ≤ t) :
    mixingDist P π u t ≤ mixingDist P π u s ∧
      mixingDist P π u t ≤ mixingDist P π s t ∧
      (mixingDist P π s t ≤ (inhomogTransition P s t).dobrushinErgodicCoeff ∧
        (inhomogTransition P s t).dobrushinErgodicCoeff ≤ 2 * mixingDist P π s t) :=
  ⟨mixingDist_antitone_right hP hπ hus hst,
    mixingDist_antitone_left hP π hus hst,
    mixingDist_le_dobrushinCoeff hπ hst,
    dobrushinCoeff_le_two_mul_mixingDist P π s t⟩

end MixingTime

/-! ### 5. Non-Vacuity Witness on `Fin 2` -/

section Witness

private noncomputable def twoStateEvenStep : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4

private noncomputable def twoStateOddStep : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1 / 2

private noncomputable def twoStateInhomogChain (u : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even u then twoStateEvenStep else twoStateOddStep

private lemma isStochasticMatrix_twoStateEvenStep : IsStochasticMatrix twoStateEvenStep :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [twoStateEvenStep],
   fun i ↦ by fin_cases i <;> norm_num [twoStateEvenStep, Fin.sum_univ_two]⟩

private lemma isStochasticMatrix_twoStateOddStep : IsStochasticMatrix twoStateOddStep :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [twoStateOddStep],
   fun i ↦ by fin_cases i <;> norm_num [twoStateOddStep, Fin.sum_univ_two]⟩

private lemma isStochasticMatrix_twoStateInhomogChain (u : ℤ) :
    IsStochasticMatrix (twoStateInhomogChain u) := by
  unfold twoStateInhomogChain
  split_ifs
  · exact isStochasticMatrix_twoStateEvenStep
  · exact isStochasticMatrix_twoStateOddStep

private lemma dobrushinCoeff_twoStateInhomogChain (u : ℤ) :
    (twoStateInhomogChain u).dobrushinErgodicCoeff ≤ 1 / 2 := by
  refine (Matrix.dobrushinErgodicCoeff_le_iff (twoStateInhomogChain u) (by norm_num)).mpr
    fun x y ↦ ?_
  unfold twoStateInhomogChain
  split_ifs <;> fin_cases x <;> fin_cases y <;>
    norm_num [tvDistVec_apply, Fin.sum_univ_two, twoStateEvenStep, twoStateOddStep]

/-- Non-vacuity witness on `Fin 2`: a genuinely time-inhomogeneous, non-symmetric two-state
Markov chain admitting non-constant backward rank-1 target distributions $\pi_t$ via
`deterministicExistenceProp`, satisfying the invariance law (`matrixMultProp`), the stationary
chain realization (`stationaryChainLaw`), and the mixing-distance monotonicity and Dobrushin
bounds (`lemma3`). -/
theorem exists_inhomogTargetDist_fin_two_witness :
    ∃ (P : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (Q : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
      (π : ℤ → Fin 2 → ℝ),
      (∀ u, IsStochasticMatrix (P u)) ∧
      (∀ t, HasRankOneLimitAt P t (π t)) ∧
      (∀ t x y, Q t x y = π t y) ∧
      π 0 ≠ π 1 ∧
      (∀ r t, r < t → π t = π r ᵥ* inhomogTransition P r t) ∧
      (∀ (hP : ∀ u, IsStochasticMatrix (P u))
        (hπ_prob : ∀ t, IsProbDist (π t))
        (hπ_inv : ∀ r t, r ≤ t → π t = π r ᵥ* inhomogTransition P r t)
        (t : ℤ) (A : Finset (Fin 2)) (y : Fin 2),
        (stationaryChainLaw hP hπ_prob hπ_inv).real {ω : ℤ → Fin 2 | ω t = y} = π t y ∧
        (stationaryChainLaw hP hπ_prob hπ_inv).real
            {ω : ℤ → Fin 2 | ω t ∈ A ∧ ω (t + 1) = y} =
          ∑ x ∈ A, π t x * P (t + 1) x y ∧
        (stationaryChainLaw hP hπ_prob hπ_inv).map (Set.Ici t).domRestrict =
          ((stationaryChainLaw hP hπ_prob hπ_inv).map ({u : ℤ | t - 1 ≤ u}).domRestrict).map
            (Set.domRestrict₂ (π := fun _ ↦ Fin 2) (s := Set.Ici t) (t := {u : ℤ | t - 1 ≤ u})
              fun _ hu ↦ (sub_one_lt t).le.trans hu)) ∧
      (∀ u s t : ℤ, u ≤ s → s ≤ t →
        mixingDist P π u t ≤ mixingDist P π u s ∧
          mixingDist P π u t ≤ mixingDist P π s t ∧
          (mixingDist P π s t ≤ (inhomogTransition P s t).dobrushinErgodicCoeff ∧
            (inhomogTransition P s t).dobrushinErgodicCoeff ≤ 2 * mixingDist P π s t)) := by
  let P := twoStateInhomogChain
  have hP := isStochasticMatrix_twoStateInhomogChain
  have hinf : ∀ t : ℤ, ∃ ε > 0,
      Set.Infinite {z : ℤ | ∃ k ≥ 1, blockTimeSeq P t ε k = (z : ℤ)} := by
    intro t
    refine ⟨1 / 2, by norm_num, (infinite_blockTimeSeq_iff_forall_ne_bot P t (1 / 2)).mpr ?_⟩
    have hstep : ∀ m : ℤ, nextBlockTime P (1 / 2) (m : ℤ) = ((m - 1 : ℤ) : WithBot ℤ) := by
      intro m
      let S : Set ℤ := {s : ℤ | s < m ∧ (inhomogTransition P s m).dobrushinErgodicCoeff ≤ 1 - 1 / 2}
      have hm1 : m - 1 ∈ S := by
        refine ⟨by omega, ?_⟩
        have hm_eq : inhomogTransition P (m - 1) m = P m := by
          simpa [sub_add_cancel] using inhomogTransition_add_one P (m - 1)
        rw [hm_eq]
        exact (dobrushinCoeff_twoStateInhomogChain m).trans (by norm_num)
      have hneS : S.Nonempty := ⟨m - 1, hm1⟩
      have hbdd : BddAbove S := ⟨m - 1, fun s hs ↦ by have := hs.1; omega⟩
      have hsup : sSup S = m - 1 :=
        le_antisymm (csSup_le hneS fun s hs ↦ by have := hs.1; omega) (le_csSup hbdd hm1)
      rw [nextBlockTime_coe_of_nonempty P (1 / 2) hneS, hsup]
    have hseq : ∀ k : ℕ, blockTimeSeq P t (1 / 2) k = ((t - (k : ℤ) : ℤ) : WithBot ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [blockTimeSeq_succ, ih, hstep (t - (k : ℤ))]
        congr 1
        omega
    intro k
    rw [hseq k]
    exact WithBot.coe_ne_bot
  obtain ⟨Q, π, _, _, hπ, hQπ⟩ := deterministicExistenceProp hP hinf
  have hne01 : π 0 ≠ π 1 := by
    intro heq
    have h01 : π 1 = π 0 ᵥ* inhomogTransition P 0 1 := matrixMultProp hπ (by omega)
    rw [← heq, show (1 : ℤ) = 0 + 1 from rfl, inhomogTransition_add_one] at h01
    have hP1 : P 1 = twoStateOddStep := by simp [P, twoStateInhomogChain]
    have h1_val : π 0 1 = 0 := by
      have h := congrFun h01 1
      rw [show (0 + 1 : ℤ) = 1 from rfl, hP1, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
      simp [twoStateOddStep] at h
      linarith
    have h0_val : π 0 0 = 1 := by
      have hsum := (hπ 0).1.sum_eq_one
      rw [Fin.sum_univ_two, h1_val, add_zero] at hsum
      exact hsum
    have hm10 : π 0 = π (-1) ᵥ* inhomogTransition P (-1) 0 := matrixMultProp hπ (by omega)
    rw [show (0 : ℤ) = (-1) + 1 from rfl, inhomogTransition_add_one] at hm10
    have hP0 : P 0 = twoStateEvenStep := by simp [P, twoStateInhomogChain]
    have h0_le : π 0 0 ≤ 3 / 4 := by
      have h := congrFun hm10 0
      rw [show (-1 + 1 : ℤ) = 0 from rfl, hP0, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
      simp [twoStateEvenStep] at h
      have hn0 : 0 ≤ π (-1) 0 := (hπ (-1)).1.nonneg 0
      have hn1 : 0 ≤ π (-1) 1 := (hπ (-1)).1.nonneg 1
      have hsum : π (-1) 0 + π (-1) 1 = 1 := by
        simpa [Fin.sum_univ_two] using (hπ (-1)).1.sum_eq_one
      linarith
    linarith
  refine ⟨P, Q, π, hP, hπ, hQπ, hne01, fun r t hrt ↦ matrixMultProp hπ hrt,
    fun hP' hπ_prob hπ_inv t A y ↦
      ⟨stationaryChainLaw_eval_singleton hP' hπ_prob hπ_inv t y,
        stationaryChainLaw_mem_pair_singleton hP' hπ_prob hπ_inv t A y,
        stationaryChainLaw_restrict_Ici_compat hP' hπ_prob hπ_inv t⟩,
    fun u s t hus hst ↦ lemma3 hP hπ hus hst⟩

end Witness

end

end Papers.arxiv_2309_14790
