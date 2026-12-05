module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_00123.QLearningDefs
import Mathlib.Analysis.PSeries

/-!
# Q-Learning Convergence under Non-Markovian Environments

This module formalizes the asymptotic ergodicity and empirical-average assumptions, the main
almost-sure convergence theorem for asynchronous Q-learning under non-Markovian environments,
and its specialization to finite Markov decision processes (MDPs).

## Main declarations

- `Papers.arxiv_2311_00123.IsAsymptoticallyErgodic`,
  `Papers.arxiv_2311_00123.HasQLearningAssumptions`,
  `Papers.arxiv_2311_00123.ergodicLimitCost`,
  `Papers.arxiv_2311_00123.ergodicLimitKernel`,
  `Papers.arxiv_2311_00123.hasQLearningAssumptions_of_isAsymptoticallyErgodic`:
  asymptotic ergodicity and empirical-average conditions, and the implication from asymptotic
  ergodicity to the empirical-average assumptions.
- `Papers.arxiv_2311_00123.tendsto_qLearningIter_of_pathwise`,
  `Papers.arxiv_2311_00123.tendsto_qLearningIter_ae`,
  `Papers.arxiv_2311_00123.tendsto_qLearningIter_ae_of_isAsymptoticallyErgodic`,
  `Papers.arxiv_2311_00123.tendsto_qLearningIter_finiteMDP_ae`:
  deterministic pathwise convergence, almost sure convergence of Q-learning under non-Markovian
  environments, and the finite-MDP corollary with optimal discounted cost characterization.
- `Papers.arxiv_2311_00123.witness_bool_qLearning_converges`:
  intended-domain non-vacuity witness on `Bool × Bool`.

## Source correspondence

Formalizes Section 2 and
Section 3.1 (Finite MDPs corollary) of Ali Devran Kara and Serdar Yüksel, *Q-Learning for
Stochastic Control under General Information Structures and Non-Markovian Environments*,
`arXiv:2311.00123` (`NonMarkov_arxiv2.tex`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_00123

public section

/-! ### Section 3: Asymptotic Ergodicity and Empirical-Average Assumptions -/

section Assumptions

variable {Ω S U : Type*}

private def qSupNorm [Fintype S] [Nonempty S] [Fintype U] [Nonempty U] (Q : S → U → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : S × U ↦ |Q p.1 p.2|)

private lemma qSupNorm_nonneg [Fintype S] [Nonempty S] [Fintype U] [Nonempty U] (Q : S → U → ℝ) :
    0 ≤ qSupNorm Q := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨u⟩ := ‹Nonempty U›
  let f : S × U → ℝ := fun p ↦ |Q p.1 p.2|
  exact le_trans (abs_nonneg _) (Finset.le_sup' f (Finset.mem_univ (s, u)))

private lemma abs_le_qSupNorm [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (Q : S → U → ℝ) (s : S) (u : U) : |Q s u| ≤ qSupNorm Q :=
  Finset.le_sup' (fun p : S × U ↦ |Q p.1 p.2|) (Finset.mem_univ (s, u))

private lemma qSupNorm_le_iff [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (Q : S → U → ℝ) {c : ℝ} : qSupNorm Q ≤ c ↔ ∀ s u, |Q s u| ≤ c := by
  rw [qSupNorm, Finset.sup'_le_iff]
  exact ⟨fun h s u ↦ h (s, u) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

private lemma sum_qLearningRate_eq_harmonic (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) :
    ∀ n : ℕ, ∑ t ∈ Finset.range n, qLearningRate Sseq Useq s u t =
      ∑ j ∈ Finset.range (if n = 0 then 0 else visitCount Sseq Useq s u (n - 1)),
        ((j + 2 : ℕ) : ℝ)⁻¹
  | 0 => by simp
  | 1 => by
      classical
      simp only [Finset.sum_range_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, visitCount_zero,
        qLearningRate_def]
      split_ifs with h
      · norm_num
      · simp
  | n + 2 => by
      classical
      rw [Finset.sum_range_succ, sum_qLearningRate_eq_harmonic Sseq Useq s u (n + 1)]
      simp only [↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
      rw [qLearningRate_def]
      split_ifs with h
      · have hvc : visitCount Sseq Useq s u (n + 1) = visitCount Sseq Useq s u n + 1 := by
          simp [visitCount_succ, h]
        have hsum : ∑ j ∈ Finset.range (visitCount Sseq Useq s u n + 1), ((j + 2 : ℕ) : ℝ)⁻¹ =
            ∑ j ∈ Finset.range (visitCount Sseq Useq s u n), ((j + 2 : ℕ) : ℝ)⁻¹ +
              ((visitCount Sseq Useq s u n + 2 : ℕ) : ℝ)⁻¹ := Finset.sum_range_succ _ _
        have hvc' : visitCount Sseq Useq s u (n + 2 - 1) = visitCount Sseq Useq s u n + 1 := by
          simpa using hvc
        rw [hvc', hsum]
        congr 1
        rw [hvc]
        push_cast
        ring
      · have hvc : visitCount Sseq Useq s u (n + 2 - 1) = visitCount Sseq Useq s u n := by
          simp [visitCount_succ, h]
        rw [hvc, add_zero]

/-- Equivalence of infinite learning-rate sum and unbounded visit count for a single sample path
`(Sseq, Useq)` and state-action pair `(s, u)`. -/
theorem tendsto_sum_qLearningRate_iff (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) :
    Tendsto (fun n ↦ ∑ t ∈ Finset.range n, qLearningRate Sseq Useq s u t) atTop atTop ↔
      Tendsto (visitCount Sseq Useq s u) atTop atTop := by
  have hharm : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, ((j + 2 : ℕ) : ℝ)⁻¹) atTop atTop := by
    have hshift : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, ((j + 2 : ℕ) : ℝ)⁻¹ =
          (∑ i ∈ Finset.range (m + 1), (1 / ((i : ℝ) + 1))) + (-1 : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k + 1)]
          have hterm : ((k + 2 : ℕ) : ℝ)⁻¹ = 1 / ((↑(k + 1) : ℝ) + 1) := by push_cast; ring
          rw [hterm]
          ring
    have hbase : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (m + 1), (1 / ((i : ℝ) + 1)))
        atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
    have hsub := hbase.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    exact hsub.congr fun m ↦ (hshift m).symm
  have heq : ∀ᶠ n in atTop,
      ∑ t ∈ Finset.range n, qLearningRate Sseq Useq s u t =
        ∑ j ∈ Finset.range (visitCount Sseq Useq s u (n - 1)), ((j + 2 : ℕ) : ℝ)⁻¹ := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    rw [sum_qLearningRate_eq_harmonic, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]
  rw [tendsto_congr' heq]
  constructor
  · intro h
    by_contra hnot
    have hbdd : ∃ M : ℕ, ∀ t, visitCount Sseq Useq s u t ≤ M := by
      by_contra hunb
      push Not at hunb
      apply hnot
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨t₀, ht₀⟩ := hunb M
      exact ⟨t₀, fun t ht ↦ le_trans (le_of_lt ht₀) (visitCount_mono Sseq Useq s u ht)⟩
    obtain ⟨M, hM⟩ := hbdd
    have hle : ∀ n : ℕ,
        ∑ j ∈ Finset.range (visitCount Sseq Useq s u (n - 1)), ((j + 2 : ℕ) : ℝ)⁻¹ ≤
          ∑ j ∈ Finset.range M, ((j + 2 : ℕ) : ℝ)⁻¹ := fun n ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hM (n - 1)))
        (fun _ _ _ ↦ by positivity)
    obtain ⟨n, hn⟩ :=
      (tendsto_atTop.mp h (∑ j ∈ Finset.range M, ((j + 2 : ℕ) : ℝ)⁻¹ + 1)).exists
    linarith [hle n]
  · intro h
    exact hharm.comp (h.comp (tendsto_sub_atTop_nat 1))

/-- Equivalence of infinite learning-rate sum and non-summability of `qLearningRate`. -/
theorem tendsto_sum_qLearningRate_iff_not_summable (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U) :
    Tendsto (fun n ↦ ∑ t ∈ Finset.range n, qLearningRate Sseq Useq s u t) atTop atTop ↔
      ¬Summable (qLearningRate Sseq Useq s u) :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (qLearningRate_nonneg Sseq Useq s u)).symm

/-- Asymptotic ergodicity of `(S_{t+1}, S_t, U_t, C_t)` with limit probability measure `π`
having strictly positive marginal mass on every state-action pair `(s, u)`. -/
structure IsAsymptoticallyErgodic [MeasurableSpace Ω] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace U] [DiscreteMeasurableSpace U] (P : Measure Ω)
    [IsProbabilityMeasure P] (Sproc : ℕ → Ω → S) (Uproc : ℕ → Ω → U) (Cproc : ℕ → Ω → ℝ)
    (π : Measure (S × S × U × ℝ)) [IsProbabilityMeasure π] : Prop where
  /-- The cost coordinate is `π`-integrable. -/
  integrable_cost : Integrable (fun z : S × S × U × ℝ ↦ z.2.2.2) π
  /-- Time averages of every measurable `π`-integrable observable converge `P`-a.s. to its
  `π`-integral. -/
  ae_tendsto_average : ∀ f : S × S × U × ℝ → ℝ, Measurable f → Integrable f π →
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, f (Sproc (t + 1) ω, Sproc t ω, Uproc t ω, Cproc t ω))
      atTop (𝓝 (∫ z, f z ∂π))
  /-- Every state-action pair `(s, u)` receives strictly positive marginal `π`-probability. -/
  pos_marginal : ∀ s u, 0 < π (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ)

/-- Empirical-average Q-learning assumptions: (i) divergent learning-rate
sums at every `(s, u)`, (ii) empirical conditional cost convergence to `Cstar`, and (iii) empirical
transition average convergence to `Pstar`. -/
structure HasQLearningAssumptions [MeasurableSpace Ω] [Fintype S] (P : Measure Ω)
    [IsProbabilityMeasure P] (Sproc : ℕ → Ω → S) (Uproc : ℕ → Ω → U) (Cproc : ℕ → Ω → ℝ)
    (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) : Prop where
  /-- Almost surely, the harmonic learning rates sum to infinity at every state-action pair. -/
  ae_sum_rate_atTop : ∀ᵐ ω ∂P, ∀ s u,
    Tendsto (fun n ↦ ∑ t ∈ Finset.range n,
      qLearningRate (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t) atTop atTop
  /-- Almost surely, empirical average costs at `(s, u)` converge to `Cstar s u`. -/
  ae_tendsto_cost : ∀ᵐ ω ∂P, ∀ s u,
    Tendsto (fun t ↦
      (by classical
        exact ∑ k ∈ Finset.range (t + 1), if Sproc k ω = s ∧ Uproc k ω = u then Cproc k ω else 0) /
      (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ))
      atTop (𝓝 (Cstar s u))
  /-- Almost surely, empirical transition averages at `(s, u)` converge to expectations under
  `Pstar s u`. -/
  ae_tendsto_kernel : ∀ᵐ ω ∂P, ∀ s u (f : S → ℝ),
    Tendsto (fun t ↦
      (by classical
        exact ∑ k ∈ Finset.range (t + 1),
          if Sproc k ω = s ∧ Uproc k ω = u then f (Sproc (k + 1) ω) else 0) /
      (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ))
      atTop (𝓝 (∑ s₁ : S, f s₁ * (Pstar s u s₁).toReal))

section ErgodicImplication

private def stateActionSet (s : S) (u : U) : Set (S × S × U × ℝ) :=
  Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ

private def nextStateActionSet (s₁ s : S) (u : U) : Set (S × S × U × ℝ) :=
  ({s₁} : Set S) ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ

private lemma measurableSet_stateActionSet [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] (s : S) (u : U) :
    MeasurableSet (stateActionSet s u) :=
  MeasurableSet.univ.prod <| (MeasurableSet.singleton s).prod <|
    (MeasurableSet.singleton u).prod MeasurableSet.univ

private lemma measurableSet_nextStateActionSet [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] (s₁ s : S) (u : U) :
    MeasurableSet (nextStateActionSet s₁ s u) :=
  (MeasurableSet.singleton s₁).prod <| (MeasurableSet.singleton s).prod <|
    (MeasurableSet.singleton u).prod MeasurableSet.univ

/-- Conditional limit cost `C^*(s, u) = E_π[C | S = s, U = u]` induced by an ergodic limit
probability measure `π`. -/
@[expose] noncomputable def ergodicLimitCost [MeasurableSpace S] [MeasurableSpace U]
    (π : Measure (S × S × U × ℝ)) (s : S) (u : U) : ℝ :=
  (∫ z, (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ).indicator (fun w ↦ w.2.2.2) z ∂π) /
    (π (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ)).toReal

/-- Definitional unfolding of `ergodicLimitCost`. -/
theorem ergodicLimitCost_def [MeasurableSpace S] [MeasurableSpace U]
    (π : Measure (S × S × U × ℝ)) (s : S) (u : U) :
    ergodicLimitCost π s u =
      (∫ z, (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ).indicator
        (fun w ↦ w.2.2.2) z ∂π) /
        (π (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ)).toReal :=
  rfl

/-- Conditional transition `PMF` `P^*(s₁ | s, u) = π(S₁ = s₁, S = s, U = u) / π(S = s, U = u)`
induced by an ergodic limit probability measure `π` with positive state-action marginals. -/
noncomputable def ergodicLimitKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype S]
    (π : Measure (S × S × U × ℝ)) [IsProbabilityMeasure π]
    (hpos : ∀ s u, 0 < π (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ))
    (s : S) (u : U) : PMF S :=
  PMF.ofFintype (fun s₁ ↦ π (({s₁} : Set S) ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ) /
      π (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ)) (by
    have hdisj : Pairwise (fun s₁ s₂ ↦
        Disjoint (nextStateActionSet s₁ s u) (nextStateActionSet s₂ s u)) := by
      intro s₁ s₂ hne
      rw [Set.disjoint_left]
      rintro ⟨x, y, v, c⟩ hx₁ hx₂
      exact hne (Eq.trans hx₁.1.symm hx₂.1)
    have hunion : (⋃ s₁ : S, nextStateActionSet s₁ s u) = stateActionSet s u := by
      ext ⟨x, y, v, c⟩
      simp [nextStateActionSet, stateActionSet]
    have hsum : ∑ s₁ : S, π (nextStateActionSet s₁ s u) = π (stateActionSet s u) := by
      rw [← measure_biUnion_finset (s := Finset.univ)
        (fun a _ b _ hab ↦ hdisj hab) (fun a _ ↦ measurableSet_nextStateActionSet a s u)]
      have : (⋃ a ∈ (Finset.univ : Finset S), nextStateActionSet a s u) = stateActionSet s u := by
        simpa using hunion
      rw [this]
    have hne0 : π (stateActionSet s u) ≠ 0 := (hpos s u).ne'
    have hnetop : π (stateActionSet s u) ≠ ⊤ := measure_ne_top π _
    calc
      ∑ s₁ : S, π (nextStateActionSet s₁ s u) / π (stateActionSet s u)
          = (∑ s₁ : S, π (nextStateActionSet s₁ s u)) / π (stateActionSet s u) := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = π (stateActionSet s u) / π (stateActionSet s u) := by rw [hsum]
      _ = 1 := ENNReal.div_self hne0 hnetop)

/-- Evaluation formula for `ergodicLimitKernel`. -/
@[simp, grind =]
theorem ergodicLimitKernel_apply [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype S]
    (π : Measure (S × S × U × ℝ)) [IsProbabilityMeasure π]
    (hpos : ∀ s u, 0 < π (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ))
    (s : S) (u : U) (s₁ : S) :
    ergodicLimitKernel π hpos s u s₁ =
      π (({s₁} : Set S) ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ) /
        π (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ) :=
  PMF.ofFintype_apply _ s₁

/-- Asymptotic ergodicity implies the empirical-average Q-learning assumptions with
`ergodicLimitCost π` and `ergodicLimitKernel π`. -/
theorem hasQLearningAssumptions_of_isAsymptoticallyErgodic [MeasurableSpace Ω] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype S]
    [Finite U] (P : Measure Ω) [IsProbabilityMeasure P] (Sproc : ℕ → Ω → S) (Uproc : ℕ → Ω → U)
    (Cproc : ℕ → Ω → ℝ) (π : Measure (S × S × U × ℝ)) [IsProbabilityMeasure π]
    (hErg : IsAsymptoticallyErgodic P Sproc Uproc Cproc π) :
    HasQLearningAssumptions P Sproc Uproc Cproc
      (ergodicLimitCost π) (ergodicLimitKernel π hErg.pos_marginal) := by
  classical
  have hfreq : ∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ t ∈ Finset.range N, (if Sproc t ω = s ∧ Uproc t ω = u then (1 : ℝ) else 0))
        atTop (𝓝 (π (stateActionSet s u)).toReal) := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro u
    let f : S × S × U × ℝ → ℝ := (stateActionSet s u).indicator (fun _ ↦ (1 : ℝ))
    have hint : ∫ z, f z ∂π = (π (stateActionSet s u)).toReal := by
      rw [integral_indicator_const (1 : ℝ) (measurableSet_stateActionSet s u), smul_eq_mul, mul_one]
      rfl
    filter_upwards [hErg.ae_tendsto_average f
      (measurable_const.indicator (measurableSet_stateActionSet s u))
      (Integrable.indicator (integrable_const (1 : ℝ)) (measurableSet_stateActionSet s u))]
      with ω hω
    rw [hint] at hω; refine hω.congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [f, stateActionSet, Set.indicator]
  have hcost_num : ∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ t ∈ Finset.range N, (if Sproc t ω = s ∧ Uproc t ω = u then Cproc t ω else 0))
        atTop (𝓝 (∫ z, (stateActionSet s u).indicator (fun w ↦ w.2.2.2) z ∂π)) := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro u
    let f : S × S × U × ℝ → ℝ := (stateActionSet s u).indicator (fun w ↦ w.2.2.2)
    filter_upwards [hErg.ae_tendsto_average f
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).indicator
        (measurableSet_stateActionSet s u))
      (Integrable.indicator hErg.integrable_cost (measurableSet_stateActionSet s u))] with ω hω
    refine hω.congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [f, stateActionSet, Set.indicator]
  have htrans_num : ∀ᵐ ω ∂P, ∀ s₁ s u,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ t ∈ Finset.range N,
          (if Sproc (t + 1) ω = s₁ ∧ Sproc t ω = s ∧ Uproc t ω = u then (1 : ℝ) else 0))
        atTop (𝓝 (π (nextStateActionSet s₁ s u)).toReal) := by
    rw [ae_all_iff]; intro s₁; rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro u
    let f : S × S × U × ℝ → ℝ := (nextStateActionSet s₁ s u).indicator (fun _ ↦ (1 : ℝ))
    have hint : ∫ z, f z ∂π = (π (nextStateActionSet s₁ s u)).toReal := by
      rw [integral_indicator_const (1 : ℝ) (measurableSet_nextStateActionSet s₁ s u), smul_eq_mul,
        mul_one]; rfl
    filter_upwards [hErg.ae_tendsto_average f
      (measurable_const.indicator (measurableSet_nextStateActionSet s₁ s u))
      (Integrable.indicator (integrable_const (1 : ℝ)) (measurableSet_nextStateActionSet s₁ s u))]
      with ω hω
    rw [hint] at hω; refine hω.congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [f, nextStateActionSet, Set.indicator]
  have hden_pos : ∀ s u, 0 < (π (stateActionSet s u)).toReal := fun s u ↦
    ENNReal.toReal_pos (hErg.pos_marginal s u).ne' (measure_ne_top π _)
  have hden_ne : ∀ s u, (π (stateActionSet s u)).toReal ≠ 0 := fun s u ↦ (hden_pos s u).ne'
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hfreq] with ω hω s u
    rw [tendsto_sum_qLearningRate_iff]
    have hlim' : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)⁻¹ *
        (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ))
        atTop (𝓝 (π (stateActionSet s u)).toReal) :=
      ((hω s u).comp (tendsto_add_atTop_nat 1)).congr fun t ↦ by simp [visitCount_def]
    have hmul : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ)⁻¹ *
        (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ))) atTop atTop :=
      Filter.Tendsto.atTop_mul_pos (hden_pos s u)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) hlim'
    have hreal : Tendsto (fun t : ℕ ↦
        (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ)) atTop atTop :=
      hmul.congr fun t ↦ by
        have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
    rw [tendsto_atTop_atTop] at hreal ⊢
    intro b; obtain ⟨t₀, ht₀⟩ := hreal (b : ℝ)
    exact ⟨t₀, fun t ht ↦ Nat.cast_le.mp (ht₀ t ht)⟩
  · filter_upwards [hfreq, hcost_num] with ω hωf hωc s u
    refine (((hωc s u).comp (tendsto_add_atTop_nat 1)).div
      ((hωf s u).comp (tendsto_add_atTop_nat 1)) (hden_ne s u)).congr fun t ↦ ?_
    have hcount_eq :
        (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ) =
          ∑ k ∈ Finset.range (t + 1), if Sproc k ω = s ∧ Uproc k ω = u then (1 : ℝ) else 0 := by
      simp [visitCount_def]
    have hne : ((t + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    rw [hcount_eq]
    change ((↑(t + 1) : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1),
        if Sproc k ω = s ∧ Uproc k ω = u then Cproc k ω else 0) /
      ((↑(t + 1) : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1),
        if Sproc k ω = s ∧ Uproc k ω = u then (1 : ℝ) else 0) = _
    rw [mul_div_mul_left _ _ hne]
  · filter_upwards [hfreq, htrans_num] with ω hωf hωt s u f
    have hpoint : ∀ s₁ : S,
        Tendsto (fun t : ℕ ↦
          (∑ k ∈ Finset.range (t + 1),
            if Sproc (k + 1) ω = s₁ ∧ Sproc k ω = s ∧ Uproc k ω = u then (1 : ℝ) else 0) /
          (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ))
          atTop (𝓝 ((ergodicLimitKernel π hErg.pos_marginal s u s₁).toReal)) := fun s₁ ↦ by
      have hdiv := ((hωt s₁ s u).comp (tendsto_add_atTop_nat 1)).div
        ((hωf s u).comp (tendsto_add_atTop_nat 1)) (hden_ne s u)
      have hlim_eq : (π (nextStateActionSet s₁ s u)).toReal / (π (stateActionSet s u)).toReal =
          (ergodicLimitKernel π hErg.pos_marginal s u s₁).toReal := by
        rw [ergodicLimitKernel_apply, ENNReal.toReal_div]; rfl
      rw [hlim_eq] at hdiv
      refine hdiv.congr fun t ↦ ?_
      have hcount_eq :
          (visitCount (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ) =
            ∑ k ∈ Finset.range (t + 1), if Sproc k ω = s ∧ Uproc k ω = u then (1 : ℝ) else 0 := by
        simp [visitCount_def]
      have hne : ((t + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      rw [hcount_eq]
      change ((↑(t + 1) : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1),
          if Sproc (k + 1) ω = s₁ ∧ Sproc k ω = s ∧ Uproc k ω = u then (1 : ℝ) else 0) /
        ((↑(t + 1) : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1),
          if Sproc k ω = s ∧ Uproc k ω = u then (1 : ℝ) else 0) = _
      rw [mul_div_mul_left _ _ hne]
    refine (tendsto_finsetSum Finset.univ fun s₁ _ ↦ (hpoint s₁).const_mul (f s₁)).congr fun t ↦ ?_
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hku : Sproc k ω = s ∧ Uproc k ω = u
    · simp only [hku, and_true, ↓reduceIte]
      rw [Finset.sum_eq_single (Sproc (k + 1) ω)]
      · simp
      · intro s₁ _ hs₁; simp [hs₁.symm]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · simp [hku]

end ErgodicImplication

end Assumptions

/-! ### Section 4: Main Q-Learning Convergence Theorem and Finite MDP Corollary -/

section Convergence

variable {Ω S U : Type*}

private lemma qRate_averaging_formula (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U)
    (g : ℕ → ℝ) (v₀ : ℝ) :
    let v : ℕ → ℝ := Nat.rec v₀ fun t vt ↦
      (1 - qLearningRate Sseq Useq s u t) * vt + qLearningRate Sseq Useq s u t * g t
    ∀ t : ℕ, (1 + (visitCount Sseq Useq s u t : ℝ)) * v (t + 1) =
      v₀ + ∑ k ∈ Finset.range (t + 1),
        (by classical exact if Sseq k = s ∧ Useq k = u then g k else 0) := by
  classical
  intro v t
  induction t with
  | zero =>
      dsimp only [v]; rw [visitCount_zero, qLearningRate_def, Finset.sum_range_one]
      split_ifs with h
      · simp only [visitCount_zero, h, and_self, ↓reduceIte, Nat.cast_one]; norm_num; ring
      · simp
  | succ t ih =>
      have hstep : v (t + 2) = (1 - qLearningRate Sseq Useq s u (t + 1)) * v (t + 1) +
          qLearningRate Sseq Useq s u (t + 1) * g (t + 1) := rfl
      rw [hstep, visitCount_succ, Finset.sum_range_succ, qLearningRate_def]
      split_ifs with h
      · have hpos : (1 : ℝ) + (visitCount Sseq Useq s u t : ℝ) + 1 ≠ 0 := by positivity
        have hvc : (1 : ℝ) + (visitCount Sseq Useq s u (t + 1) : ℝ) =
            1 + (visitCount Sseq Useq s u t : ℝ) + 1 := by
          simp only [visitCount_succ, h, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
        rw [hvc]
        calc
          (1 + ((visitCount Sseq Useq s u t + 1 : ℕ) : ℝ)) *
              ((1 - (1 + (visitCount Sseq Useq s u t : ℝ) + 1)⁻¹) * v (t + 1) +
                (1 + (visitCount Sseq Useq s u t : ℝ) + 1)⁻¹ * g (t + 1))
              = (1 + (visitCount Sseq Useq s u t : ℝ)) * v (t + 1) + g (t + 1) := by
                push_cast; field_simp [hpos]; ring
          _ = v₀ + ((∑ k ∈ Finset.range (t + 1),
                if Sseq k = s ∧ Useq k = u then g k else 0) + g (t + 1)) := by rw [ih]; ring
      · simp only [add_zero, sub_zero, one_mul, zero_mul]; exact ih

private lemma qRate_const_averaging_tendsto (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U)
    (hinf : Tendsto (visitCount Sseq Useq s u) atTop atTop) (t₀ : ℕ) (z₀ B : ℝ) :
    let ζ : ℕ → ℝ := Nat.rec z₀ fun m zm ↦
      (1 - qLearningRate Sseq Useq s u (t₀ + m)) * zm +
        qLearningRate Sseq Useq s u (t₀ + m) * B
    Tendsto ζ atTop (𝓝 B) := by
  classical
  intro ζ
  have hformula : ∀ m : ℕ,
      (1 + (visitCount Sseq Useq s u (t₀ + m) : ℝ)) * (ζ (m + 1) - B) =
        (1 + (if t₀ = 0 then (0 : ℝ) else (visitCount Sseq Useq s u (t₀ - 1) : ℝ))) * (z₀ - B) := by
    intro m
    induction m with
    | zero =>
        have hstep : ζ (0 + 1) = (1 - qLearningRate Sseq Useq s u t₀) * z₀ +
            qLearningRate Sseq Useq s u t₀ * B := rfl
        rw [Nat.add_zero, hstep, qLearningRate_def]
        by_cases h : Sseq t₀ = s ∧ Useq t₀ = u
        · simp only [h, and_self, ↓reduceIte]
          rcases eq_or_ne t₀ 0 with rfl | ht₀
          · simp only [visitCount_zero, h, and_self, ↓reduceIte, Nat.cast_one]; ring
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht₀
            have hk' : t₀ - 1 = k := by omega
            have hpred : visitCount Sseq Useq s u t₀ = visitCount Sseq Useq s u (t₀ - 1) + 1 := by
              rw [hk', hk, Nat.succ_eq_add_one, visitCount_succ]
              have h' : Sseq (k + 1) = s ∧ Useq (k + 1) = u := by simpa [hk] using h
              simp [h']
            have hne : (1 : ℝ) + (visitCount Sseq Useq s u t₀ : ℝ) ≠ 0 := by positivity
            simp only [ht₀, ↓reduceIte]; rw [hpred] at hne ⊢; push_cast at hne ⊢
            field_simp [hne]; ring
        · simp only [h, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
          rcases eq_or_ne t₀ 0 with rfl | ht₀
          · simp [visitCount_zero, h]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht₀
            have hk' : t₀ - 1 = k := by omega
            have hpred : visitCount Sseq Useq s u t₀ = visitCount Sseq Useq s u (t₀ - 1) := by
              rw [hk', hk, Nat.succ_eq_add_one, visitCount_succ]
              have h' : ¬(Sseq (k + 1) = s ∧ Useq (k + 1) = u) := by simpa [hk] using h
              simp [h']
            simp [ht₀, hpred]
    | succ m ih =>
        have hstep : ζ (m + 2) = (1 - qLearningRate Sseq Useq s u (t₀ + (m + 1))) * ζ (m + 1) +
            qLearningRate Sseq Useq s u (t₀ + (m + 1)) * B := rfl
        have hidx : t₀ + (m + 1) = (t₀ + m) + 1 := by omega
        rw [hstep, hidx, qLearningRate_def]
        by_cases h : Sseq (t₀ + m + 1) = s ∧ Useq (t₀ + m + 1) = u
        · have hvc : visitCount Sseq Useq s u (t₀ + m + 1) =
              visitCount Sseq Useq s u (t₀ + m) + 1 := by simp [visitCount_succ, h]
          have hne : (1 : ℝ) + (visitCount Sseq Useq s u (t₀ + m + 1) : ℝ) ≠ 0 := by positivity
          have halg : (1 + (visitCount Sseq Useq s u (t₀ + m + 1) : ℝ)) *
              ((1 - (1 + (visitCount Sseq Useq s u (t₀ + m + 1) : ℝ))⁻¹) * ζ (m + 1) +
                (1 + (visitCount Sseq Useq s u (t₀ + m + 1) : ℝ))⁻¹ * B - B) =
              (1 + (visitCount Sseq Useq s u (t₀ + m) : ℝ)) * (ζ (m + 1) - B) := by
            rw [hvc] at hne ⊢; push_cast at hne ⊢; field_simp [hne]; ring
          simp only [h, and_self, ↓reduceIte]; rw [halg]; exact ih
        · have hvc : visitCount Sseq Useq s u (t₀ + m + 1) = visitCount Sseq Useq s u (t₀ + m) := by
            simp [visitCount_succ, h]
          simp only [h, ↓reduceIte, hvc, sub_zero, one_mul, zero_mul, add_zero]; exact ih
  let c : ℝ := (1 + (if t₀ = 0 then (0 : ℝ) else (visitCount Sseq Useq s u (t₀ - 1) : ℝ))) *
    (z₀ - B)
  have hadd : Tendsto (fun m : ℕ ↦ t₀ + m) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat t₀
  have hden : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (visitCount Sseq Useq s u (t₀ + m) : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp (hinf.comp hadd))
  have hzero : Tendsto (fun m : ℕ ↦ c * (1 + (visitCount Sseq Useq s u (t₀ + m) : ℝ))⁻¹)
      atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp hden).const_mul c
  have hdiff : Tendsto (fun m : ℕ ↦ ζ (m + 1) - B) atTop (𝓝 0) :=
    hzero.congr fun m ↦ by
      have hne : (1 : ℝ) + (visitCount Sseq Useq s u (t₀ + m) : ℝ) ≠ 0 := by positivity
      have hf := hformula m
      change (1 + (visitCount Sseq Useq s u (t₀ + m) : ℝ)) * (ζ (m + 1) - B) = c at hf
      rw [← hf]; field_simp [hne]
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa using hdiff.add (tendsto_const_nhds (x := B)))

private lemma qRate_abs_le_const_averaging (Sseq : ℕ → S) (Useq : ℕ → U) (s : S) (u : U)
    (y : ℕ → ℝ) (t₀ : ℕ) (B : ℝ)
    (hstep : ∀ t ≥ t₀, |y (t + 1)| ≤
      (1 - qLearningRate Sseq Useq s u t) * |y t| + qLearningRate Sseq Useq s u t * B) :
    let ζ : ℕ → ℝ := Nat.rec |y t₀| fun m zm ↦
      (1 - qLearningRate Sseq Useq s u (t₀ + m)) * zm +
        qLearningRate Sseq Useq s u (t₀ + m) * B
    ∀ m : ℕ, |y (t₀ + m)| ≤ ζ m := by
  intro ζ m
  induction m with
  | zero => simp [ζ]
  | succ m ih =>
      have hα0 := qLearningRate_nonneg Sseq Useq s u (t₀ + m)
      have hα1 := qLearningRate_le_one Sseq Useq s u (t₀ + m)
      have h1 := hstep (t₀ + m) (Nat.le_add_right t₀ m)
      have h2 := mul_le_mul_of_nonneg_left ih
        (by linarith : 0 ≤ 1 - qLearningRate Sseq Useq s u (t₀ + m))
      change |y (t₀ + m + 1)| ≤ _
      linarith [h1, h2]

private lemma qRate_residual_tendsto [Fintype S] (Sseq : ℕ → S) (Useq : ℕ → U) (Cseq : ℕ → ℝ)
    (Cstar : S → U → ℝ) (Pstar : S → U → PMF S) (β : ℝ) (Vstar : S → ℝ) (s : S) (u : U)
    (hinf : Tendsto (visitCount Sseq Useq s u) atTop atTop)
    (hcost : Tendsto (fun t ↦ (∑ k ∈ Finset.range (t + 1),
        (by classical exact if Sseq k = s ∧ Useq k = u then Cseq k else 0)) /
      (visitCount Sseq Useq s u t : ℝ)) atTop (𝓝 (Cstar s u)))
    (hkernel : Tendsto (fun t ↦ (∑ k ∈ Finset.range (t + 1),
        (by classical exact if Sseq k = s ∧ Useq k = u then Vstar (Sseq (k + 1)) else 0)) /
      (visitCount Sseq Useq s u t : ℝ)) atTop (𝓝 (∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal))) :
    let rstar : ℕ → ℝ := fun t ↦
      β * Vstar (Sseq (t + 1)) - β * ∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal +
        (Cseq t - Cstar s u)
    let v : ℕ → ℝ := Nat.rec 0 fun k vk ↦
      (1 - qLearningRate Sseq Useq s u k) * vk + qLearningRate Sseq Useq s u k * rstar k
    Tendsto v atTop (𝓝 0) := by
  classical
  intro rstar v
  have hform := fun t ↦ qRate_averaging_formula Sseq Useq s u rstar 0 t
  have hN_real : Tendsto (fun t ↦ (visitCount Sseq Useq s u t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hinf
  have hratio : Tendsto (fun t ↦
      (visitCount Sseq Useq s u t : ℝ) / (1 + (visitCount Sseq Useq s u t : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t ↦ (1 : ℝ) + ((visitCount Sseq Useq s u t : ℝ))⁻¹)
        atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hN_real)
    have h1 : Tendsto (fun t ↦ ((1 : ℝ) + ((visitCount Sseq Useq s u t : ℝ))⁻¹)⁻¹)
        atTop (𝓝 1) := by
      simpa using hinv.inv₀ (by norm_num)
    refine h1.congr' ?_
    filter_upwards [hN_real.eventually_gt_atTop 0] with t ht
    have hne : (visitCount Sseq Useq s u t : ℝ) ≠ 0 := ht.ne'
    have hne1 : 1 + (visitCount Sseq Useq s u t : ℝ) ≠ 0 := by positivity
    field_simp [hne, hne1]; ring
  have havg : Tendsto (fun t ↦
      (∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then rstar k else 0) /
        (visitCount Sseq Useq s u t : ℝ)) atTop (𝓝 0) := by
    have hcomb : Tendsto (fun t ↦
        β * ((∑ k ∈ Finset.range (t + 1),
              if Sseq k = s ∧ Useq k = u then Vstar (Sseq (k + 1)) else 0) /
            (visitCount Sseq Useq s u t : ℝ) - ∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal) +
        ((∑ k ∈ Finset.range (t + 1),
              if Sseq k = s ∧ Useq k = u then Cseq k else 0) /
            (visitCount Sseq Useq s u t : ℝ) - Cstar s u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦
          β * ((∑ k ∈ Finset.range (t + 1),
                if Sseq k = s ∧ Useq k = u then Vstar (Sseq (k + 1)) else 0) /
              (visitCount Sseq Useq s u t : ℝ) - ∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal))
          atTop (𝓝 0) := by
        let L : ℝ := ∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal
        have hsub := hkernel.sub (tendsto_const_nhds (x := L))
        have hmul := hsub.const_mul β
        rw [sub_self, mul_zero] at hmul
        exact hmul
      have h2 : Tendsto (fun t ↦
          (∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then Cseq k else 0) /
              (visitCount Sseq Useq s u t : ℝ) - Cstar s u) atTop (𝓝 0) := by
        simpa using hcost.sub (tendsto_const_nhds (x := Cstar s u))
      simpa using h1.add h2
    refine hcomb.congr' ?_
    filter_upwards [hN_real.eventually_gt_atTop 0] with t ht
    have hne : (visitCount Sseq Useq s u t : ℝ) ≠ 0 := ht.ne'
    have hcount : (visitCount Sseq Useq s u t : ℝ) =
        ∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then (1 : ℝ) else 0 := by
      simp [visitCount]
    have hsum_split :
        (∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then rstar k else 0) =
          β * (∑ k ∈ Finset.range (t + 1),
                if Sseq k = s ∧ Useq k = u then Vstar (Sseq (k + 1)) else 0) -
          (β * ∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal) *
            (visitCount Sseq Useq s u t : ℝ) +
          (∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then Cseq k else 0) -
          Cstar s u * (visitCount Sseq Useq s u t : ℝ) := by
      rw [hcount]
      simp only [rstar, Finset.mul_sum]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_split]; field_simp [hne]; ring
  have hv_succ : Tendsto (fun t ↦ v (t + 1)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun t ↦
        ((visitCount Sseq Useq s u t : ℝ) / (1 + (visitCount Sseq Useq s u t : ℝ))) *
        ((∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then rstar k else 0) /
          (visitCount Sseq Useq s u t : ℝ))) atTop (𝓝 (1 * 0)) := hratio.mul havg
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hN_real.eventually_gt_atTop 0] with t ht
    have hne : (visitCount Sseq Useq s u t : ℝ) ≠ 0 := ht.ne'
    have hne1 : 1 + (visitCount Sseq Useq s u t : ℝ) ≠ 0 := by positivity
    have hft := hform t
    change (1 + (visitCount Sseq Useq s u t : ℝ)) * v (t + 1) =
      0 + ∑ k ∈ Finset.range (t + 1), if Sseq k = s ∧ Useq k = u then rstar k else 0 at hft
    rw [zero_add] at hft; rw [← hft]; field_simp [hne, hne1]
  exact (tendsto_add_atTop_iff_nat 1).mp hv_succ

private lemma qSupNorm_tendsto_zero_of_contraction [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (Sseq : ℕ → S) (Useq : ℕ → U) (hinf : ∀ s u, Tendsto (visitCount Sseq Useq s u) atTop atTop)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (y v : ℕ → S → U → ℝ)
    (hv_norm : Tendsto (fun t ↦ qSupNorm (v t)) atTop (𝓝 0))
    (hy_abs : ∀ t s u, |y (t + 1) s u| ≤ (1 - qLearningRate Sseq Useq s u t) * |y t s u| +
      qLearningRate Sseq Useq s u t * (β * (qSupNorm (y t) + qSupNorm (v t)))) :
    Tendsto (fun t ↦ qSupNorm (y t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let βhat : ℝ := (1 + β) / 2
  have hβ_lt_hat : β < βhat := by dsimp only [βhat]; linarith
  have hβhat_lt_one : βhat < 1 := by dsimp only [βhat]; linarith
  let C : ℝ := 2 / (1 - β)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_eq : β * (C + 1) ≤ βhat * C := by
    dsimp only [C, βhat]
    have h1 : 0 < 1 - β := by linarith
    field_simp [h1.ne']
    nlinarith
  let ε : ℝ := η / (2 * C)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hCε_lt : C * ε < η := by
    dsimp only [ε]
    have hne : C ≠ 0 := hC_pos.ne'
    have hhalf : C * (η / (2 * C)) = η / 2 := by field_simp [hne]
    linarith [hhalf]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hv_norm ε hε_pos
  have hv_le : ∀ t ≥ N₀, qSupNorm (v t) ≤ ε := fun t ht ↦ by
    have h := hN₀ t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (qSupNorm_nonneg (v t))] at h; exact le_of_lt h
  have hβK_bound : ∀ K, C * ε ≤ K → β * (K + ε) ≤ βhat * K := fun K hK ↦ by
    have h1' : β * ε ≤ (βhat - β) * (C * ε) := by nlinarith
    have h2' : (βhat - β) * (C * ε) ≤ (βhat - β) * K := mul_le_mul_of_nonneg_left hK (by linarith)
    linarith
  have hinv : ∀ K : ℝ, C * ε ≤ K → ∀ t ≥ N₀, qSupNorm (y t) ≤ K → qSupNorm (y (t + 1)) ≤ K := by
    intro K hK t ht hyK
    rw [qSupNorm_le_iff]; intro s u
    have hα0 := qLearningRate_nonneg Sseq Useq s u t
    have hα1 := qLearningRate_le_one Sseq Useq s u t
    have h1 := hy_abs t s u
    have h2 : |y t s u| ≤ K := le_trans (abs_le_qSupNorm (y t) s u) hyK
    have h3 : β * (qSupNorm (y t) + qSupNorm (v t)) ≤ βhat * K :=
      le_trans (mul_le_mul_of_nonneg_left (add_le_add hyK (hv_le t ht)) hβ₀) (hβK_bound K hK)
    have h4 : βhat * K ≤ K := by have hK0 : 0 ≤ K := le_trans (by positivity) hK; nlinarith
    nlinarith
  have hstay : ∀ K : ℝ, C * ε ≤ K → ∀ t₀ ≥ N₀, qSupNorm (y t₀) ≤ K →
      ∀ t ≥ t₀, qSupNorm (y t) ≤ K := by
    intro K hK t₀ ht₀ hy₀ t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction m with
    | zero => simpa using hy₀
    | succ m ih => rw [← Nat.add_assoc]; exact hinv K hK (t₀ + m) (by omega) (ih (by omega))
  let γ : ℝ := (βhat + 1) / 2
  have hγ_lt_one : γ < 1 := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := by dsimp only [γ, βhat]; linarith
  have hcontract_step : ∀ K : ℝ, C * ε ≤ K → ∀ t₀ ≥ N₀, qSupNorm (y t₀) ≤ K →
      ∃ t₁ ≥ t₀, qSupNorm (y t₁) ≤ max (C * ε) (γ * K) := by
    intro K hK t₀ ht₀ hy₀
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK
    have hstayK : ∀ t ≥ t₀, qSupNorm (y t) ≤ K := hstay K hK t₀ ht₀ hy₀
    have hstep_B : ∀ s u, ∀ t ≥ t₀,
        |y (t + 1) s u| ≤ (1 - qLearningRate Sseq Useq s u t) * |y t s u| +
          qLearningRate Sseq Useq s u t * (βhat * K) := fun s u t ht ↦ by
      have hα0 := qLearningRate_nonneg Sseq Useq s u t
      have h3 : β * (qSupNorm (y t) + qSupNorm (v t)) ≤ βhat * K :=
        le_trans (mul_le_mul_of_nonneg_left
          (add_le_add (hstayK t ht) (hv_le t (le_trans ht₀ ht))) hβ₀) (hβK_bound K hK)
      exact le_trans (hy_abs t s u) (by gcongr)
    have hgap : 0 < (γ - βhat) * K := mul_pos (by dsimp only [γ]; linarith) hK_pos
    have hfor : ∀ p : S × U, ∃ M : ℕ, ∀ m ≥ M, |y (t₀ + m) p.1 p.2| ≤ γ * K := fun p ↦ by
      have hlim := qRate_const_averaging_tendsto Sseq Useq p.1 p.2 (hinf p.1 p.2) t₀
        |y t₀ p.1 p.2| (βhat * K)
      have hdom := qRate_abs_le_const_averaging Sseq Useq p.1 p.2 (fun t ↦ y t p.1 p.2) t₀
        (βhat * K) (hstep_B p.1 p.2)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ((γ - βhat) * K) hgap
      refine ⟨M, fun m hm ↦ ?_⟩
      have hdist := hM m hm; rw [Real.dist_eq] at hdist
      linarith [hdom m, (abs_lt.mp hdist).2]
    choose M hM using hfor
    refine ⟨t₀ + Finset.univ.sup M, Nat.le_add_right _ _, ?_⟩
    rw [qSupNorm_le_iff]; intro s u
    exact le_trans (hM (s, u) _ (Finset.le_sup (f := M) (Finset.mem_univ (s, u))))
      (le_max_right _ _)
  let K₀ : ℝ := max (C * ε) (qSupNorm (y N₀))
  have hiter : ∀ n : ℕ, ∃ t ≥ N₀, qSupNorm (y t) ≤ max (C * ε) (γ ^ n * K₀) := by
    intro n
    induction n with
    | zero => refine ⟨N₀, le_rfl, ?_⟩; simp [K₀]
    | succ n ih =>
        obtain ⟨t, ht, hyt⟩ := ih
        obtain ⟨t₁, ht₁, hyt₁⟩ := hcontract_step (max (C * ε) (γ ^ n * K₀))
          (le_max_left _ _) t ht hyt
        refine ⟨t₁, le_trans ht ht₁, le_trans hyt₁ (max_le (le_max_left _ _) ?_)⟩
        rw [pow_succ']
        rcases le_total (C * ε) (γ ^ n * K₀) with hle | hle
        · rw [max_eq_right hle, mul_assoc]; exact le_max_right _ _
        · rw [max_eq_left hle]
          exact le_trans (mul_le_of_le_one_left (by positivity) hγ_lt_one.le) (le_max_left _ _)
  have hpow : Tendsto (fun n : ℕ ↦ γ ^ n * K₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_pos.le hγ_lt_one).mul_const K₀
  obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < C * ε))).exists
  obtain ⟨t₁, ht₁, hyt₁⟩ := hiter n
  have hyt₁_le : qSupNorm (y t₁) ≤ C * ε := by rw [max_eq_left (le_of_lt hn)] at hyt₁; exact hyt₁
  refine ⟨t₁, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (qSupNorm_nonneg (y t))]
  exact lt_of_le_of_lt (hstay (C * ε) le_rfl t₁ ht₁ hyt₁_le t ht) hCε_lt

/-- Deterministic pathwise convergence of the asynchronous Q-learning recursion `qLearningIter`
to the unique Bellman fixed point `qStar` for `0 ≤ β < 1` and any initialization `Q₀`. -/
theorem tendsto_qLearningIter_of_pathwise [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (Sseq : ℕ → S) (Useq : ℕ → U) (Cseq : ℕ → ℝ) (Cstar : S → U → ℝ) (Pstar : S → U → PMF S)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (Q₀ : S → U → ℝ)
    (hrate : ∀ s u,
      Tendsto (fun n ↦ ∑ t ∈ Finset.range n, qLearningRate Sseq Useq s u t) atTop atTop)
    (hcost : ∀ s u,
      Tendsto (fun t ↦
        (∑ k ∈ Finset.range (t + 1),
          (by classical exact if Sseq k = s ∧ Useq k = u then Cseq k else 0)) /
        (visitCount Sseq Useq s u t : ℝ)) atTop (𝓝 (Cstar s u)))
    (hkernel : ∀ s u (f : S → ℝ),
      Tendsto (fun t ↦
        (∑ k ∈ Finset.range (t + 1),
          (by classical exact if Sseq k = s ∧ Useq k = u then f (Sseq (k + 1)) else 0)) /
        (visitCount Sseq Useq s u t : ℝ)) atTop (𝓝 (∑ s₁ : S, f s₁ * (Pstar s u s₁).toReal))) :
    ∀ s u, Tendsto (fun t ↦ qLearningIter Sseq Useq Cseq β
      (fun k s' u' ↦ qLearningRate Sseq Useq s' u' k) Q₀ t s u)
      atTop (𝓝 (qStar Cstar Pstar hβ₀ hβ₁ s u)) := by
  classical
  let Qstar := qStar Cstar Pstar hβ₀ hβ₁
  let Vstar := qStarValue Cstar Pstar hβ₀ hβ₁
  let α : ℕ → S → U → ℝ := fun t s u ↦ qLearningRate Sseq Useq s u t
  let Q := qLearningIter Sseq Useq Cseq β α Q₀
  have hinf : ∀ s u, Tendsto (visitCount Sseq Useq s u) atTop atTop :=
    fun s u ↦ (tendsto_sum_qLearningRate_iff Sseq Useq s u).mp (hrate s u)
  let rstar : ℕ → S → U → ℝ := fun t s u ↦
    β * Vstar (Sseq (t + 1)) - β * ∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal +
      (Cseq t - Cstar s u)
  let v : ℕ → S → U → ℝ := fun t s u ↦
    Nat.rec (0 : ℝ) (fun k vk ↦ (1 - α k s u) * vk + α k s u * rstar k s u) t
  have hv_tendsto : ∀ s u, Tendsto (fun t ↦ v t s u) atTop (𝓝 0) := fun s u ↦
    qRate_residual_tendsto Sseq Useq Cseq Cstar Pstar β Vstar s u (hinf s u) (hcost s u)
      (hkernel s u Vstar)
  let Δ : ℕ → S → U → ℝ := fun t s u ↦ Q t s u - Qstar s u
  let y : ℕ → S → U → ℝ := fun t s u ↦ Δ t s u - v t s u
  have hy_rec : ∀ t s u,
      y (t + 1) s u = (1 - α t s u) * y t s u +
        α t s u * (β * (qValueMin (Q t) (Sseq (t + 1)) - Vstar (Sseq (t + 1)))) := by
    intro t s u
    have hQfix : Qstar s u = Cstar s u + β * ∑ s₁ : S, Vstar s₁ * (Pstar s u s₁).toReal :=
      isQFixedPoint_qStar Cstar Pstar hβ₀ hβ₁ s u
    have hΔ : Δ (t + 1) s u = (1 - α t s u) * Δ t s u +
        α t s u * (Cseq t + β * qValueMin (Q t) (Sseq (t + 1)) - Qstar s u) := by
      dsimp only [Δ, Q]; rw [qLearningIter_succ]; ring
    have hv_step : v (t + 1) s u = (1 - α t s u) * v t s u + α t s u * rstar t s u := rfl
    have hdiff : Cseq t + β * qValueMin (Q t) (Sseq (t + 1)) - Qstar s u - rstar t s u =
        β * (qValueMin (Q t) (Sseq (t + 1)) - Vstar (Sseq (t + 1))) := by
      dsimp only [rstar]; rw [hQfix]; ring
    calc
      y (t + 1) s u = Δ (t + 1) s u - v (t + 1) s u := rfl
      _ = (1 - α t s u) * (Δ t s u - v t s u) +
            α t s u * (Cseq t + β * qValueMin (Q t) (Sseq (t + 1)) - Qstar s u - rstar t s u) := by
          rw [hΔ, hv_step]; ring
      _ = (1 - α t s u) * y t s u +
            α t s u * (β * (qValueMin (Q t) (Sseq (t + 1)) - Vstar (Sseq (t + 1)))) := by rw [hdiff]
  have hy_abs_step : ∀ t s u,
      |y (t + 1) s u| ≤ (1 - α t s u) * |y t s u| +
        α t s u * (β * (qSupNorm (y t) + qSupNorm (v t))) := by
    intro t s u
    have hα0 := qLearningRate_nonneg Sseq Useq s u t
    have hα1 := qLearningRate_le_one Sseq Useq s u t
    have hVbound : |qValueMin (Q t) (Sseq (t + 1)) - Vstar (Sseq (t + 1))| ≤
        qSupNorm (y t) + qSupNorm (v t) := by
      refine abs_qValueMin_sub_le (Q t) Qstar (Sseq (t + 1)) fun u' ↦ ?_
      have hdecomp : Q t (Sseq (t + 1)) u' - Qstar (Sseq (t + 1)) u' =
          y t (Sseq (t + 1)) u' + v t (Sseq (t + 1)) u' := by dsimp only [y, Δ]; ring
      rw [hdecomp]
      exact le_trans (abs_add_le _ _)
        (add_le_add (abs_le_qSupNorm (y t) _ _) (abs_le_qSupNorm (v t) _ _))
    calc
      |y (t + 1) s u| = |(1 - α t s u) * y t s u +
            α t s u * (β * (qValueMin (Q t) (Sseq (t + 1)) - Vstar (Sseq (t + 1))))| := by
          rw [hy_rec]
      _ ≤ |(1 - α t s u) * y t s u| +
            |α t s u * (β * (qValueMin (Q t) (Sseq (t + 1)) - Vstar (Sseq (t + 1))))| :=
          abs_add_le _ _
      _ = (1 - α t s u) * |y t s u| +
            α t s u * (β * |qValueMin (Q t) (Sseq (t + 1)) - Vstar (Sseq (t + 1))|) := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg hα0,
            abs_mul, abs_of_nonneg hβ₀]
      _ ≤ (1 - α t s u) * |y t s u| + α t s u * (β * (qSupNorm (y t) + qSupNorm (v t))) := by
          gcongr
  have hv_norm_tendsto : Tendsto (fun t ↦ qSupNorm (v t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hfor : ∀ p : S × U, ∃ N : ℕ, ∀ t ≥ N, |v t p.1 p.2| < ε := fun p ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_atTop.mp (hv_tendsto p.1 p.2) ε hε
    choose N hN using hfor
    refine ⟨Finset.univ.sup N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (qSupNorm_nonneg (v t)), qSupNorm, Finset.sup'_lt_iff]
    intro p _; exact hN p t (le_trans (Finset.le_sup (f := N) (Finset.mem_univ p)) ht)
  have hy_norm_tendsto : Tendsto (fun t ↦ qSupNorm (y t)) atTop (𝓝 0) :=
    qSupNorm_tendsto_zero_of_contraction Sseq Useq hinf hβ₀ hβ₁ y v hv_norm_tendsto hy_abs_step
  intro s u
  have hy_su : Tendsto (fun t ↦ y t s u) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hy_norm_tendsto ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hy_norm_tendsto ε hε; refine ⟨N, fun t ht ↦ ?_⟩
    have h := hN t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (qSupNorm_nonneg (y t))] at h
    rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (abs_le_qSupNorm (y t) s u) h
  have hΔ_su : Tendsto (fun t ↦ Δ t s u) atTop (𝓝 0) := by
    have hsum := hy_su.add (hv_tendsto s u); rw [add_zero] at hsum
    refine hsum.congr fun t ↦ ?_; dsimp only [y, Δ]; ring
  have hQ_su := hΔ_su.add (tendsto_const_nhds (x := Qstar s u)); rw [zero_add] at hQ_su
  refine hQ_su.congr fun t ↦ ?_; dsimp only [Δ]; ring

/-- Almost sure convergence of asynchronous Q-learning `qLearningIter` under
`HasQLearningAssumptions` for `0 ≤ β < 1` and any initialization `Q₀`. -/
theorem tendsto_qLearningIter_ae [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Sproc : ℕ → Ω → S)
    (Uproc : ℕ → Ω → U) (Cproc : ℕ → Ω → ℝ) (Cstar : S → U → ℝ) (Pstar : S → U → PMF S)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (Q₀ : S → U → ℝ)
    (hAssmp : HasQLearningAssumptions P Sproc Uproc Cproc Cstar Pstar) :
    ∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun t ↦ qLearningIter (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) (fun k ↦ Cproc k ω) β
        (fun t s u ↦ qLearningRate (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t) Q₀ t s u)
        atTop (𝓝 (qStar Cstar Pstar hβ₀ hβ₁ s u)) := by
  filter_upwards [hAssmp.ae_sum_rate_atTop, hAssmp.ae_tendsto_cost, hAssmp.ae_tendsto_kernel]
    with ω hrate hcost hkernel
  exact tendsto_qLearningIter_of_pathwise (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω)
    (fun k ↦ Cproc k ω) Cstar Pstar hβ₀ hβ₁ Q₀ hrate hcost hkernel

/-- Almost sure convergence of asynchronous Q-learning under asymptotic ergodicity
`IsAsymptoticallyErgodic` for `0 ≤ β < 1` and any initialization `Q₀`. -/
theorem tendsto_qLearningIter_ae_of_isAsymptoticallyErgodic [Fintype S] [Nonempty S]
    [Fintype U] [Nonempty U] [MeasurableSpace Ω] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Sproc : ℕ → Ω → S) (Uproc : ℕ → Ω → U) (Cproc : ℕ → Ω → ℝ)
    (π : Measure (S × S × U × ℝ)) [IsProbabilityMeasure π]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (Q₀ : S → U → ℝ)
    (hErg : IsAsymptoticallyErgodic P Sproc Uproc Cproc π) :
    ∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun t ↦ qLearningIter (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) (fun k ↦ Cproc k ω) β
        (fun t s u ↦ qLearningRate (fun k ↦ Sproc k ω) (fun k ↦ Uproc k ω) s u t) Q₀ t s u)
        atTop (𝓝 (qStar (ergodicLimitCost π) (ergodicLimitKernel π hErg.pos_marginal)
          hβ₀ hβ₁ s u)) :=
  tendsto_qLearningIter_ae P Sproc Uproc Cproc (ergodicLimitCost π)
    (ergodicLimitKernel π hErg.pos_marginal) hβ₀ hβ₁ Q₀
    (hasQLearningAssumptions_of_isAsymptoticallyErgodic P Sproc Uproc Cproc π hErg)

/-- Finite MDP specialization (Section 3.1): when `S_t = X_t` and `C_t = c(X_t, U_t)` satisfy
divergent harmonic learning-rate sums and empirical transition convergence to `Pstar`, Q-learning
converges a.s. to `qStar c Pstar`, whose state-minimum `qStarValue` is the minimum discounted cost
over all stationary policies. -/
theorem tendsto_qLearningIter_finiteMDP_ae [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Xproc : ℕ → Ω → S)
    (Uproc : ℕ → Ω → U) (c : S → U → ℝ) (Pstar : S → U → PMF S) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (Q₀ : S → U → ℝ)
    (hrate : ∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun n ↦ ∑ t ∈ Finset.range n,
        qLearningRate (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t) atTop atTop)
    (hkernel : ∀ᵐ ω ∂P, ∀ s u (f : S → ℝ),
      Tendsto (fun t ↦
        (∑ k ∈ Finset.range (t + 1),
          (by classical exact if Xproc k ω = s ∧ Uproc k ω = u then f (Xproc (k + 1) ω) else 0)) /
        (visitCount (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ))
        atTop (𝓝 (∑ s₁ : S, f s₁ * (Pstar s u s₁).toReal))) :
    (∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun t ↦ qLearningIter (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω)
        (fun k ↦ c (Xproc k ω) (Uproc k ω)) β
        (fun t s u ↦ qLearningRate (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t) Q₀ t s u)
        atTop (𝓝 (qStar c Pstar hβ₀ hβ₁ s u))) ∧
    (∀ s, IsLeast {v : ℝ | ∃ π : S → U, v = finiteMdpPolicyValue c Pstar hβ₀ hβ₁ π s}
      (qStarValue c Pstar hβ₀ hβ₁ s)) := by
  classical
  have hcost : ∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun t ↦
        (∑ k ∈ Finset.range (t + 1),
          if Xproc k ω = s ∧ Uproc k ω = u then c (Xproc k ω) (Uproc k ω) else 0) /
        (visitCount (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ))
        atTop (𝓝 (c s u)) := by
    filter_upwards [hrate] with ω hω s u
    have hN_real : Tendsto (fun t ↦
        (visitCount (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_sum_qLearningRate_iff _ _ s u).mp (hω s u))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN_real.eventually_gt_atTop 0] with t ht
    have hcount : (visitCount (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ) =
        ∑ k ∈ Finset.range (t + 1), if Xproc k ω = s ∧ Uproc k ω = u then (1 : ℝ) else 0 := by
      simp [visitCount_def]
    have hnum : (∑ k ∈ Finset.range (t + 1),
          if Xproc k ω = s ∧ Uproc k ω = u then c (Xproc k ω) (Uproc k ω) else 0) =
        c s u * (visitCount (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t : ℝ) := by
      rw [hcount, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rw [h.1, h.2, mul_one]
      · rw [mul_zero]
    rw [hnum, mul_div_cancel_right₀ _ ht.ne']
  exact ⟨tendsto_qLearningIter_ae P Xproc Uproc (fun k ω ↦ c (Xproc k ω) (Uproc k ω))
      c Pstar hβ₀ hβ₁ Q₀ ⟨hrate, hcost, hkernel⟩,
    fun s ↦ isLeast_qStarValue_finiteMdpPolicyValue c Pstar hβ₀ hβ₁ s⟩

end Convergence

/-! ### Section 5: Non-Vacuity Witness on `Bool × Bool` -/

section Witness

/-- Deterministic periodic state sequence on `Bool` with period `4`: `F, F, T, T`. -/
def witnessState (t : ℕ) : Bool := (t % 4) ≥ 2

/-- Deterministic periodic action sequence on `Bool` with period `4`: `F, T, F, T`. -/
def witnessAction (t : ℕ) : Bool := (t % 4) % 2 = 1

/-- Deterministic transition map `xor s u` on `Bool × Bool`. -/
def witnessNext (s u : Bool) : Bool := xor s u

/-- Stage-wise cost on `Bool × Bool` for the concrete finite-MDP witness. -/
def witnessCost (s u : Bool) : ℝ := (if s then 2 else 1) + (if u then 0 else 1)

/-- Deterministic transition kernel `P^*(· | s, u) = δ_{xor s u}` on `Bool`. -/
noncomputable def witnessKernel (s u : Bool) : PMF Bool := PMF.pure (witnessNext s u)

private lemma witnessNext_eq (t : ℕ) :
    witnessState (t + 1) = witnessNext (witnessState t) (witnessAction t) := by
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
    simp [witnessState, witnessAction, witnessNext, Nat.add_mod, h]

private lemma witnessPair_period (t : ℕ) (s u : Bool) :
    (witnessState t = s ∧ witnessAction t = u) ↔
      t % 4 = (if s then 2 else 0) + (if u then 1 else 0) := by
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  cases s <;> cases u <;> rcases hmod with h | h | h | h <;>
    simp [witnessState, witnessAction, h]

private lemma witnessVisitCount_ge (s u : Bool) (t : ℕ) :
    t / 4 ≤ visitCount witnessState witnessAction s u t := by
  classical
  let r : ℕ := (if s then 2 else 0) + (if u then 1 else 0)
  have hr : r ≤ 3 := by cases s <;> cases u <;> simp [r]
  have hsub : Finset.image (fun j : ℕ ↦ 4 * j + r) (Finset.range (t / 4)) ⊆
      (Finset.range (t + 1)).filter (fun k ↦ witnessState k = s ∧ witnessAction k = u) := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range, witnessPair_period]
    have hdiv : 4 * (t / 4) ≤ t := Nat.mul_div_le t 4
    exact ⟨by omega, by dsimp only [r]; omega⟩
  have hinj : Set.InjOn (fun j : ℕ ↦ 4 * j + r) (Finset.range (t / 4)) := fun a _ b _ hab ↦
    Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel hab)
  have hcard : t / 4 ≤
      ((Finset.range (t + 1)).filter (fun k ↦ witnessState k = s ∧ witnessAction k = u)).card := by
    rw [← Finset.card_range (t / 4), ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hvc : visitCount witnessState witnessAction s u t =
      ((Finset.range (t + 1)).filter (fun k ↦ witnessState k = s ∧ witnessAction k = u)).card := by
    rw [visitCount_def, Finset.card_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> rfl
  omega

/-- Non-vacuity witness on `Bool × Bool`: all hypotheses of `HasQLearningAssumptions` and the
finite-MDP convergence corollary hold simultaneously on a concrete probability space with `β = 1/2`,
and `qLearningIter` converges to `qStar` while `qStarValue` attains the minimum policy cost. -/
theorem witness_bool_qLearning_converges (Q₀ : Bool → Bool → ℝ) :
    let P : Measure Unit := Measure.dirac ()
    let Xproc : ℕ → Unit → Bool := fun t _ ↦ witnessState t
    let Uproc : ℕ → Unit → Bool := fun t _ ↦ witnessAction t
    let Cproc : ℕ → Unit → ℝ := fun t _ ↦ witnessCost (witnessState t) (witnessAction t)
    HasQLearningAssumptions P Xproc Uproc Cproc witnessCost witnessKernel ∧
    (∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun t ↦ qLearningIter (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) (fun k ↦ Cproc k ω)
        (1 / 2 : ℝ) (fun t s u ↦ qLearningRate (fun k ↦ Xproc k ω) (fun k ↦ Uproc k ω) s u t)
        Q₀ t s u)
        atTop (𝓝 (qStar witnessCost witnessKernel (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) s u))) ∧
    (∀ s, IsLeast {v : ℝ | ∃ π : Bool → Bool,
        v = finiteMdpPolicyValue witnessCost witnessKernel (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) π s}
      (qStarValue witnessCost witnessKernel (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) s)) := by
  classical
  dsimp only
  have hinf : ∀ s u, Tendsto (visitCount witnessState witnessAction s u) atTop atTop := by
    intro s u; rw [tendsto_atTop_atTop]; intro b; refine ⟨4 * b, fun t ht ↦ ?_⟩
    exact le_trans (by omega : b ≤ t / 4) (witnessVisitCount_ge s u t)
  have hrate : ∀ᵐ ω ∂(Measure.dirac ()), ∀ s u,
      Tendsto (fun n ↦ ∑ t ∈ Finset.range n,
        qLearningRate (fun k ↦ witnessState k) (fun k ↦ witnessAction k) s u t) atTop atTop := by
    filter_upwards with _ s u
    exact (tendsto_sum_qLearningRate_iff witnessState witnessAction s u).mpr (hinf s u)
  have hN_real : ∀ s u, Tendsto (fun t ↦ (visitCount witnessState witnessAction s u t : ℝ))
      atTop atTop := fun s u ↦ tendsto_natCast_atTop_atTop.comp (hinf s u)
  have hkernel : ∀ᵐ ω ∂(Measure.dirac ()), ∀ s u (f : Bool → ℝ),
      Tendsto (fun t ↦
        (∑ k ∈ Finset.range (t + 1),
          (by classical exact
            if witnessState k = s ∧ witnessAction k = u then f (witnessState (k + 1)) else 0)) /
        (visitCount (fun k ↦ witnessState k) (fun k ↦ witnessAction k) s u t : ℝ))
        atTop (𝓝 (∑ s₁ : Bool, f s₁ * (witnessKernel s u s₁).toReal)) := by
    filter_upwards with _ s u f
    have htarget : ∑ s₁ : Bool, f s₁ * (witnessKernel s u s₁).toReal = f (witnessNext s u) := by
      rw [Finset.sum_eq_single (witnessNext s u)]
      · simp [witnessKernel]
      · intro s₁ _ hs₁
        have hzero : (witnessKernel s u s₁) = 0 := by simp [witnessKernel, PMF.pure_apply, hs₁]
        simp [hzero]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [htarget]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hN_real s u).eventually_gt_atTop 0] with t ht
    have hcount : (visitCount witnessState witnessAction s u t : ℝ) =
        ∑ k ∈ Finset.range (t + 1),
          (by classical exact if witnessState k = s ∧ witnessAction k = u then (1 : ℝ) else 0) := by
      simp [visitCount_def]
    have hnum : (∑ k ∈ Finset.range (t + 1),
          (by classical exact
            if witnessState k = s ∧ witnessAction k = u then f (witnessState (k + 1)) else 0)) =
        f (witnessNext s u) * (visitCount witnessState witnessAction s u t : ℝ) := by
      rw [hcount, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rw [witnessNext_eq, h.1, h.2, mul_one]
      · rw [mul_zero]
    rw [hnum, mul_div_cancel_right₀ _ ht.ne']
  have hcost : ∀ᵐ ω ∂(Measure.dirac ()), ∀ s u,
      Tendsto (fun t ↦
        (∑ k ∈ Finset.range (t + 1),
          (by classical exact if witnessState k = s ∧ witnessAction k = u
            then witnessCost (witnessState k) (witnessAction k) else 0)) /
        (visitCount (fun k ↦ witnessState k) (fun k ↦ witnessAction k) s u t : ℝ))
        atTop (𝓝 (witnessCost s u)) := by
    filter_upwards with _ s u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hN_real s u).eventually_gt_atTop 0] with t ht
    have hcount : (visitCount witnessState witnessAction s u t : ℝ) =
        ∑ k ∈ Finset.range (t + 1),
          (by classical exact if witnessState k = s ∧ witnessAction k = u then (1 : ℝ) else 0) := by
      simp [visitCount_def]
    have hnum : (∑ k ∈ Finset.range (t + 1),
          (by classical exact if witnessState k = s ∧ witnessAction k = u
            then witnessCost (witnessState k) (witnessAction k) else 0)) =
        witnessCost s u * (visitCount witnessState witnessAction s u t : ℝ) := by
      rw [hcount, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rw [h.1, h.2, mul_one]
      · rw [mul_zero]
    rw [hnum, mul_div_cancel_right₀ _ ht.ne']
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hmain := tendsto_qLearningIter_finiteMDP_ae (Measure.dirac ())
    (fun t _ ↦ witnessState t) (fun t _ ↦ witnessAction t)
    witnessCost witnessKernel hβ₀ hβ₁ Q₀ hrate (by convert hkernel)
  exact ⟨⟨hrate, by convert hcost, by convert hkernel⟩, hmain.1, hmain.2⟩

end Witness

end

end Papers.arxiv_2311_00123
