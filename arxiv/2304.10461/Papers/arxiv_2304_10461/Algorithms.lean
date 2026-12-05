module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Alexeenko, Vasileios Charisopoulos,
   "Reducing Aggregate Electric Vehicle Battery Capacity through Sharing", arXiv:2304.10461
   (v1), https://arxiv.org/abs/2304.10461. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10461.Defs

/-!
# Conservatism-Reduction Algorithms and Empirical Reliability

Formalization of the empirical reliability estimator and the two-level heuristic algorithms for
reducing scenario-approximation conservatism:
- Client-level empirical satisfaction `S_i^m` and worst-client empirical reliability
  `\hat{\alpha} = \min_{i \in [N]} S_i^m` (`appendix.tex:80-98`, `results.tex:154-162`).
- Binary search step and loop (`\label{alg:binary-search}`, `results.tex:135-172`) with ceiling
  midpoint `\lceil (m_{\mathrm{lo}} + m_{\mathrm{hi}}) / 2 \rceil`, bracket-bounds preservation,
  and termination guarantee `m_{\mathrm{hi}} - m_{\mathrm{lo}} \le 1`.
- Multi-trial conservatism reduction (`\label{alg:conservatism-reduction}`, `results.tex:105-133`),
  selecting a trial minimizing empirical reliability `\hat{\alpha}_t`.

## Main declarations

- `clientEmpiricalSatisfaction`, `empiricalReliability`: empirical satisfaction per driver and
  minimum empirical reliability across drivers.
- `empiricalReliability_mem_Icc`, `empiricalReliability_le_client`,
  `empiricalReliability_aggregateShortfall_eq`: range `[0, 1]`, per-client upper bound, and
  aggregate shortfall formula for `empiricalReliability`.
- `sharedRuleConstraint`, `sharedRuleConstraint_nonneg_iff`: client-level constraint function
  for shared-problem feasibility under an allocation rule `f`.
- `binarySearchMid`, `binarySearchStep`, `binarySearchRun`: ceiling midpoint, single iteration,
  and recursive binary search loop (`\label{alg:binary-search}`, using `BinarySearchState` from
  `Defs`).
- `binarySearchRun_invariant`, `binarySearchRun_terminates`: bracket invariant and termination
  guarantee for `binarySearchRun`.
- `selectMinReliabilityTrial`, `selectMinReliabilityTrial_le`, `conservatismReductionResult`:
  trial selection minimizing `\hat{\alpha}_s`.
- `prefixSamples`, `prefixSamples_apply`, `prefixSamples_self`: prefix subsampling of scenario
  data arrays.
- `binarySearchConcrete`, `binarySearchConcrete_invariant`, `binarySearchConcrete_terminates`,
  `binarySearchConcrete_solves_prefix`, `conservatismReductionConcrete`,
  `conservatismReductionConcrete_reliability_le`, `conservatismReductionConcrete_solves_prefix`:
  end-to-end wiring of Algorithms 1 and 2 to a prefix scenario solver and `empiricalReliability`.

## Source correspondence

- `results.tex:90-103` (conservatism reduction heuristic overview)
- `results.tex:105-133`
- `results.tex:135-172`
- `appendix.tex:80-98` (`\label{sec:app-rel}` estimator)

## Formalization notes

None in this module; see `Papers/arxiv_2304_10461/README.md`.
-/

namespace Papers.arxiv_2304_10461

public section

/-- Client-level empirical constraint satisfaction `S_i^m` over `m` sampled trip energy vectors
for constraint function `g` at capacity configuration `(x, s)`. -/
noncomputable def clientEmpiricalSatisfaction {N m : ℕ}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) (i : Fin N) : ℝ :=
  ((Finset.univ.filter fun j : Fin m ↦ 0 ≤ g i x (samples j) s).card : ℝ) / (m : ℝ)

theorem clientEmpiricalSatisfaction_def {N m : ℕ}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) (i : Fin N) :
    clientEmpiricalSatisfaction g samples x s i =
      ((Finset.univ.filter fun j : Fin m ↦ 0 ≤ g i x (samples j) s).card : ℝ) / (m : ℝ) := by
  rfl

/-- Client-level empirical satisfaction is always nonnegative. -/
theorem clientEmpiricalSatisfaction_nonneg {N m : ℕ}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) (i : Fin N) :
    0 ≤ clientEmpiricalSatisfaction g samples x s i := by
  rw [clientEmpiricalSatisfaction_def]
  positivity

/-- Client-level empirical satisfaction never exceeds `1`. -/
theorem clientEmpiricalSatisfaction_le_one {N m : ℕ}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) (i : Fin N) :
    clientEmpiricalSatisfaction g samples x s i ≤ 1 := by
  rw [clientEmpiricalSatisfaction_def]
  by_cases hm : m = 0
  · simp [hm]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [div_le_one hm_pos]
    have hcard : (Finset.univ.filter fun j : Fin m ↦ 0 ≤ g i x (samples j) s).card ≤ m := by
      simpa using (Finset.univ.filter fun j : Fin m ↦ 0 ≤ g i x (samples j) s).card_le_univ
    exact Nat.cast_le.mpr hcard

/-- Worst-client empirical reliability `\hat{\alpha} := \min_{i \in [N]} S_i^m` across `N`
clients over `m` sampled trip energy vectors. -/
noncomputable def empiricalReliability {N m : ℕ} [NeZero N]
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (clientEmpiricalSatisfaction g samples x s)

theorem empiricalReliability_def {N m : ℕ} [NeZero N]
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) :
    empiricalReliability g samples x s =
      Finset.univ.inf' Finset.univ_nonempty (clientEmpiricalSatisfaction g samples x s) := by
  rfl

/-- Empirical reliability is bounded above by every client's individual empirical
satisfaction. -/
theorem empiricalReliability_le_client {N m : ℕ} [NeZero N]
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) (i : Fin N) :
    empiricalReliability g samples x s ≤ clientEmpiricalSatisfaction g samples x s i := by
  rw [empiricalReliability_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Empirical reliability always lies in `[0, 1]`. -/
theorem empiricalReliability_mem_Icc {N m : ℕ} [NeZero N]
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) :
    empiricalReliability g samples x s ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [empiricalReliability_def, Finset.le_inf'_iff]
    intro i _
    exact clientEmpiricalSatisfaction_nonneg g samples x s i
  · obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin N))
    exact (empiricalReliability_le_client g samples x s i₀).trans
      (clientEmpiricalSatisfaction_le_one g samples x s i₀)

/-- For the single aggregate shortfall constraint `s' - totalShortfall x' ξ ≥ 0`
(`results.tex:156-162`), worst-client empirical reliability reduces to the fraction of
evaluation samples satisfying `totalShortfall x (samples j) ≤ s`. -/
theorem empiricalReliability_aggregateShortfall_eq {N m : ℕ} [NeZero N]
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) :
    empiricalReliability
        (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
        samples x s =
      ((Finset.univ.filter fun j : Fin m ↦ totalShortfall x (samples j) ≤ s).card : ℝ) /
        (m : ℝ) := by
  rw [empiricalReliability_def]
  have hconst :
      clientEmpiricalSatisfaction
          (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
          samples x s =
        fun _ : Fin N ↦
          ((Finset.univ.filter fun j : Fin m ↦ totalShortfall x (samples j) ≤ s).card : ℝ) /
            (m : ℝ) := by
    ext i
    simp only [clientEmpiricalSatisfaction_def, sub_nonneg]
  rw [hconst, Finset.inf'_const]

/-- Empirical reliability for the aggregate shortfall constraint `s - totalShortfall x ξ ≥ 0`
equals `1` if and only if `(x, s)` is scenario-feasible on `samples` (when `0 < m`). -/
theorem empiricalReliability_shortfall_eq_one_iff {N m : ℕ} [NeZero N]
    (samples : Fin m → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) (hm : 0 < m) :
    empiricalReliability (fun _ x' ξ s' ↦ s' - totalShortfall x' ξ) samples x s = 1 ↔
      IsFeasibleScenario samples x s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [empiricalReliability_def, isFeasibleScenario_iff]
  constructor
  · intro h j
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin N))
    have hle : (1 : ℝ) ≤
        clientEmpiricalSatisfaction (fun _ x' ξ s' ↦ s' - totalShortfall x' ξ)
          samples x s i₀ :=
      h ▸ Finset.inf'_le _ (Finset.mem_univ i₀)
    rw [clientEmpiricalSatisfaction_def, one_le_div hm_pos, Nat.cast_le] at hle
    have heq : Finset.univ.filter (fun j' : Fin m ↦ 0 ≤ s - totalShortfall x (samples j')) =
        Finset.univ := by
      refine Finset.eq_univ_of_card
        (s := Finset.univ.filter fun j' : Fin m ↦ 0 ≤ s - totalShortfall x (samples j')) ?_
      have hle' :
          (Finset.univ.filter fun j' : Fin m ↦ 0 ≤ s - totalShortfall x (samples j')).card ≤ m := by
        simpa using
          (Finset.univ.filter fun j' : Fin m ↦ 0 ≤ s - totalShortfall x (samples j')).card_le_univ
      simp only [Fintype.card_fin]
      omega
    have hj : j ∈ Finset.univ.filter (fun j' : Fin m ↦ 0 ≤ s - totalShortfall x (samples j')) := by
      rw [heq]
      exact Finset.mem_univ j
    rw [Finset.mem_filter] at hj
    linarith [hj.2]
  · intro hscen
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin N))
      exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
        (clientEmpiricalSatisfaction_le_one _ samples x s i₀)
    · rw [Finset.le_inf'_iff]
      intro i _
      rw [clientEmpiricalSatisfaction_def, one_le_div hm_pos, Nat.cast_le]
      have heq : Finset.univ.filter (fun j' : Fin m ↦ 0 ≤ s - totalShortfall x (samples j')) =
          Finset.univ := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        linarith [hscen j']
      rw [heq]
      simp

/-- Client-level constraint function `g_i(x, ξ, s) = x_i + f_i(x, ξ, s) - ξ_i` for
shared-problem feasibility under an allocation rule `f` (`appendix.tex:80-98`,
`results.tex:154-162`). -/
def sharedRuleConstraint {N : ℕ} (f : AllocationRule (Fin N)) :
    Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ :=
  fun i x ξ s ↦ x i + f x ξ s i - ξ i

theorem sharedRuleConstraint_def {N : ℕ} (f : AllocationRule (Fin N)) :
    sharedRuleConstraint f = fun i x ξ s ↦ x i + f x ξ s i - ξ i := by
  rfl

@[simp]
theorem sharedRuleConstraint_apply {N : ℕ} (f : AllocationRule (Fin N))
    (i : Fin N) (x ξ : Fin N → ℝ) (s : ℝ) :
    sharedRuleConstraint f i x ξ s = x i + f x ξ s i - ξ i := by
  rfl

/-- Nonnegativity of `sharedRuleConstraint f` at `(i, x, ξ, s)` is equivalent to driver `i`'s
demand `ξ_i` being satisfied by `x_i + f_i(x, ξ, s)`. -/
theorem sharedRuleConstraint_nonneg_iff {N : ℕ} (f : AllocationRule (Fin N))
    (i : Fin N) (x ξ : Fin N → ℝ) (s : ℝ) :
    0 ≤ sharedRuleConstraint f i x ξ s ↔ ξ i ≤ x i + f x ξ s i := by
  rw [sharedRuleConstraint_apply, sub_nonneg]

/-- Integer ceiling midpoint `\lceil (m_{\mathrm{lo}} + m_{\mathrm{hi}}) / 2 \rceil` used in
Algorithm 2. -/
def binarySearchMid (mLo mHi : ℕ) : ℕ :=
  (mLo + mHi + 1) / 2

theorem binarySearchMid_def (mLo mHi : ℕ) :
    binarySearchMid mLo mHi = (mLo + mHi + 1) / 2 := by
  rfl

/-- Whenever the bracket width exceeds `1`, the ceiling midpoint strictly exceeds `mLo`. -/
theorem lt_binarySearchMid {mLo mHi : ℕ} (h : 1 < mHi - mLo) :
    mLo < binarySearchMid mLo mHi := by
  rw [binarySearchMid_def]
  omega

/-- Whenever the bracket width exceeds `1`, the ceiling midpoint is strictly below `mHi`. -/
theorem binarySearchMid_lt {mLo mHi : ℕ} (h : 1 < mHi - mLo) :
    binarySearchMid mLo mHi < mHi := by
  rw [binarySearchMid_def]
  omega

private theorem binarySearchMid_sub_lt {mLo mHi : ℕ} (h : 1 < mHi - mLo) :
    binarySearchMid mLo mHi - mLo < mHi - mLo := by
  rw [binarySearchMid_def]
  omega

private theorem sub_binarySearchMid_lt {mLo mHi : ℕ} (h : 1 < mHi - mLo) :
    mHi - binarySearchMid mLo mHi < mHi - mLo := by
  rw [binarySearchMid_def]
  omega

/-- One iteration of the binary search loop (`\label{alg:binary-search}`, `results.tex:148-167`):
evaluates the scenario solver and empirical reliability at `mMid = binarySearchMid st.mLo st.mHi`,
tightening `mHi := mMid` when `alpha < alphaHat` and `mLo := mMid` otherwise. -/
noncomputable def binarySearchStep {N : ℕ}
    (solve : ℕ → (Fin N → ℝ) × ℝ × ℝ) (alpha : ℝ)
    (st : BinarySearchState N) : BinarySearchState N :=
  let mMid := binarySearchMid st.mLo st.mHi
  let res := solve mMid
  if alpha < res.2.2 then
    { mLo := st.mLo, mHi := mMid, x := res.1, s := res.2.1, alphaHat := res.2.2 }
  else
    { mLo := mMid, mHi := st.mHi, x := res.1, s := res.2.1, alphaHat := res.2.2 }

/-- A single binary search step preserves `1 ≤ mLo < mHi ≤ M` whenever `1 < st.mHi - st.mLo`. -/
theorem binarySearchStep_invariant {N M : ℕ}
    (solve : ℕ → (Fin N → ℝ) × ℝ × ℝ) (alpha : ℝ)
    (st : BinarySearchState N)
    (hinv : 1 ≤ st.mLo ∧ st.mLo < st.mHi ∧ st.mHi ≤ M)
    (hstep : 1 < st.mHi - st.mLo) :
    let st' := binarySearchStep solve alpha st
    1 ≤ st'.mLo ∧ st'.mLo < st'.mHi ∧ st'.mHi ≤ M := by
  rcases hinv with ⟨h1, h2, h3⟩
  have hlt1 := lt_binarySearchMid hstep
  have hlt2 := binarySearchMid_lt hstep
  dsimp only [binarySearchStep]
  split_ifs <;> dsimp only <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Recursive execution of the binary search loop (`\label{alg:binary-search}`,
`results.tex:147-169`) terminating once `st.mHi - st.mLo ≤ 1`. -/
noncomputable def binarySearchRun {N : ℕ}
    (solve : ℕ → (Fin N → ℝ) × ℝ × ℝ) (alpha : ℝ)
    (st : BinarySearchState N) : BinarySearchState N :=
  if 1 < st.mHi - st.mLo then
    binarySearchRun solve alpha (binarySearchStep solve alpha st)
  else
    st
termination_by st.mHi - st.mLo
decreasing_by
  rename_i h
  dsimp [binarySearchStep]
  split_ifs
  · exact binarySearchMid_sub_lt h
  · exact sub_binarySearchMid_lt h

/-- `binarySearchRun` preserves the bracket invariant `1 ≤ mLo < mHi ≤ M` from initial state
`st` to termination. -/
theorem binarySearchRun_invariant {N M : ℕ}
    (solve : ℕ → (Fin N → ℝ) × ℝ × ℝ) (alpha : ℝ)
    (st : BinarySearchState N)
    (hinv : 1 ≤ st.mLo ∧ st.mLo < st.mHi ∧ st.mHi ≤ M) :
    let st' := binarySearchRun solve alpha st
    1 ≤ st'.mLo ∧ st'.mLo < st'.mHi ∧ st'.mHi ≤ M := by
  induction st using binarySearchRun.induct solve alpha with
  | case1 st hstep ih =>
    rw [binarySearchRun]
    simp only [hstep, ↓reduceIte]
    exact ih (binarySearchStep_invariant solve alpha st hinv hstep)
  | case2 st hnot =>
    rw [binarySearchRun]
    simp only [hnot, ↓reduceIte]
    exact hinv

/-- `binarySearchRun` terminates with bracket width `mHi - mLo ≤ 1`. -/
theorem binarySearchRun_terminates {N : ℕ}
    (solve : ℕ → (Fin N → ℝ) × ℝ × ℝ) (alpha : ℝ)
    (st : BinarySearchState N) :
    (binarySearchRun solve alpha st).mHi - (binarySearchRun solve alpha st).mLo ≤ 1 := by
  induction st using binarySearchRun.induct solve alpha with
  | case1 st hstep ih =>
    rw [binarySearchRun]
    simp only [hstep, ↓reduceIte]
    exact ih
  | case2 st hnot =>
    rw [binarySearchRun]
    simp only [hnot, ↓reduceIte]
    omega

/-- Any step-preserved predicate `P` on `BinarySearchState N` holds at the output of
`binarySearchRun` whenever it holds initially. -/
theorem binarySearchRun_spec {N : ℕ}
    (solve : ℕ → (Fin N → ℝ) × ℝ × ℝ) (alpha : ℝ)
    (P : BinarySearchState N → Prop)
    (hstep_pres : ∀ st, 1 < st.mHi - st.mLo → P st → P (binarySearchStep solve alpha st))
    (st : BinarySearchState N) (h0 : P st) :
    P (binarySearchRun solve alpha st) := by
  induction st using binarySearchRun.induct solve alpha with
  | case1 st hstep ih =>
    rw [binarySearchRun]
    simp only [hstep, ↓reduceIte]
    exact ih (hstep_pres st hstep h0)
  | case2 st hnot =>
    rw [binarySearchRun]
    simp only [hnot, ↓reduceIte]
    exact h0

/-- Trial index `t \in \mathrm{Fin}\,T` minimizing the estimated empirical reliability
`\hat{\alpha}_t` across `T` independent trials (`\label{alg:conservatism-reduction}`,
`results.tex:130`). -/
noncomputable def selectMinReliabilityTrial {N T : ℕ} [NeZero T]
    (trials : Fin T → (Fin N → ℝ) × ℝ × ℝ) : Fin T :=
  (Finset.exists_min_image Finset.univ (fun t : Fin T ↦ (trials t).2.2)
    Finset.univ_nonempty).choose

/-- The selected trial achieves empirical reliability no larger than any other trial
`s \in \mathrm{Fin}\,T`. -/
theorem selectMinReliabilityTrial_le {N T : ℕ} [NeZero T]
    (trials : Fin T → (Fin N → ℝ) × ℝ × ℝ) (s : Fin T) :
    (trials (selectMinReliabilityTrial trials)).2.2 ≤ (trials s).2.2 :=
  (Finset.exists_min_image Finset.univ (fun t : Fin T ↦ (trials t).2.2)
    Finset.univ_nonempty).choose_spec.2 s (Finset.mem_univ s)

/-- Capacity pair `(x_t, s_t)` returned by the conservatism-reduction heuristic
(`\label{alg:conservatism-reduction}`, `results.tex:129-130`) at the trial `t` minimizing
`\hat{\alpha}_t`. -/
noncomputable def conservatismReductionResult {N T : ℕ} [NeZero T]
    (trials : Fin T → (Fin N → ℝ) × ℝ × ℝ) : (Fin N → ℝ) × ℝ :=
  let t := selectMinReliabilityTrial trials
  ((trials t).1, (trials t).2.1)

theorem conservatismReductionResult_eq {N T : ℕ} [NeZero T]
    (trials : Fin T → (Fin N → ℝ) × ℝ × ℝ) :
    conservatismReductionResult trials =
      ((trials (selectMinReliabilityTrial trials)).1,
       (trials (selectMinReliabilityTrial trials)).2.1) := by
  rfl

/-- Length-`k` prefix of a scenario sample array `Dsc : Fin Msc → Fin N → ℝ`, padded with `0` for
indices `k ≤ i` when `Msc < k`. -/
def prefixSamples {N Msc : ℕ} (Dsc : Fin Msc → Fin N → ℝ) (k : ℕ) :
    Fin k → Fin N → ℝ :=
  fun i ↦ if h : i.1 < Msc then Dsc ⟨i.1, h⟩ else 0

theorem prefixSamples_def {N Msc : ℕ} (Dsc : Fin Msc → Fin N → ℝ) (k : ℕ) :
    prefixSamples Dsc k = fun i ↦ if h : i.1 < Msc then Dsc ⟨i.1, h⟩ else 0 := by
  rfl

@[simp]
theorem prefixSamples_apply {N Msc k : ℕ} (Dsc : Fin Msc → Fin N → ℝ) (i : Fin k) :
    prefixSamples Dsc k i = if h : i.1 < Msc then Dsc ⟨i.1, h⟩ else 0 := by
  rfl

/-- Taking the full length-`Msc` prefix of `Dsc : Fin Msc → Fin N → ℝ` recovers `Dsc`. -/
theorem prefixSamples_self {N Msc : ℕ} (Dsc : Fin Msc → Fin N → ℝ) :
    prefixSamples Dsc Msc = Dsc := by
  funext i
  simp [i.isLt]

private noncomputable def concreteCandidateEval {N Msc Meval : ℕ} [NeZero N]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ)
    (k : ℕ) : (Fin N → ℝ) × ℝ × ℝ :=
  let sol := solveScenario k (prefixSamples Dsc k)
  (sol.1, sol.2,
    empiricalReliability
      (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
      Deval sol.1 sol.2)

/-- End-to-end binary search conservatism-reduction loop (`\label{alg:binary-search}`,
`results.tex:135-172`), starting from `solveScenario Msc Dsc` on bracket `[1, Msc]` and
repeatedly solving on `{D_sc^{(i)} | i ∈ [m_mid]}` and evaluating empirical reliability on
`Deval`. -/
noncomputable def binarySearchConcrete {N Msc Meval : ℕ} [NeZero N]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ)
    (alpha : ℝ) : BinarySearchState N :=
  let initSol := solveScenario Msc Dsc
  let initAlpha :=
    empiricalReliability
      (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
      Deval initSol.1 initSol.2
  binarySearchRun (concreteCandidateEval solveScenario Dsc Deval) alpha
    { mLo := 1, mHi := Msc, x := initSol.1, s := initSol.2, alphaHat := initAlpha }

/-- `binarySearchConcrete` preserves the sample-count bracket invariant `1 ≤ mLo < mHi ≤ Msc`
whenever `1 < Msc` (`\label{alg:binary-search}`, `results.tex:146-168`). -/
theorem binarySearchConcrete_invariant {N Msc Meval : ℕ} [NeZero N]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ)
    (hM : 1 < Msc) :
    let st' := binarySearchConcrete solveScenario Dsc Deval alpha
    1 ≤ st'.mLo ∧ st'.mLo < st'.mHi ∧ st'.mHi ≤ Msc := by
  exact binarySearchRun_invariant _ alpha _ ⟨le_rfl, hM, le_rfl⟩

/-- `binarySearchConcrete` terminates with final bracket width `mHi - mLo ≤ 1`
(`\label{alg:binary-search}`, `results.tex:147-168`). -/
theorem binarySearchConcrete_terminates {N Msc Meval : ℕ} [NeZero N]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ) :
    (binarySearchConcrete solveScenario Dsc Deval alpha).mHi -
      (binarySearchConcrete solveScenario Dsc Deval alpha).mLo ≤ 1 := by
  exact binarySearchRun_terminates _ alpha _

/-- At termination of `binarySearchConcrete`, `alphaHat` equals the empirical reliability of
`(x, s)` evaluated on `Deval`. -/
theorem binarySearchConcrete_alphaHat_eq {N Msc Meval : ℕ} [NeZero N]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ) :
    let st := binarySearchConcrete solveScenario Dsc Deval alpha
    st.alphaHat =
      empiricalReliability
        (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
        Deval st.x st.s := by
  refine binarySearchRun_spec (concreteCandidateEval solveScenario Dsc Deval) alpha
    (fun st ↦ st.alphaHat =
      empiricalReliability
        (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
        Deval st.x st.s) ?_ _ rfl
  intro st _ _
  dsimp only [binarySearchStep, concreteCandidateEval]
  split_ifs with h <;> simp only [h, ↓reduceIte]

/-- Whenever `solveScenario k D` satisfies `Pscen k D` for every `1 ≤ k ≤ Msc`, the final
capacity pair `(st.x, st.s)` produced by `binarySearchConcrete` solves `solveScenario k` on
`prefixSamples Dsc k` for some endpoint `k ∈ {st.mLo, st.mHi}` in `[1, Msc]`, and hence
satisfies `Pscen k (prefixSamples Dsc k) (st.x, st.s)`. -/
theorem binarySearchConcrete_solves_prefix {N Msc Meval : ℕ} [NeZero N]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin Msc → Fin N → ℝ) (Deval : Fin Meval → Fin N → ℝ) (alpha : ℝ)
    (hM : 1 ≤ Msc)
    (Pscen : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ → Prop)
    (hsolve : ∀ k D, 1 ≤ k → k ≤ Msc → Pscen k D (solveScenario k D)) :
    let st := binarySearchConcrete solveScenario Dsc Deval alpha
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Msc ∧ (k = st.mLo ∨ k = st.mHi) ∧
      (st.x, st.s) = solveScenario k (prefixSamples Dsc k) ∧
      Pscen k (prefixSamples Dsc k) (st.x, st.s) := by
  let Inv : BinarySearchState N → Prop := fun st ↦
    1 ≤ st.mLo ∧ st.mLo ≤ st.mHi ∧ st.mHi ≤ Msc ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ Msc ∧ (k = st.mLo ∨ k = st.mHi) ∧
        (st.x, st.s) = solveScenario k (prefixSamples Dsc k)
  have hstep : ∀ st, 1 < st.mHi - st.mLo → Inv st →
      Inv (binarySearchStep (concreteCandidateEval solveScenario Dsc Deval) alpha st) := by
    intro st hwidth ⟨h1, _, h3, _⟩
    have hlt1 : st.mLo < binarySearchMid st.mLo st.mHi := lt_binarySearchMid hwidth
    have hlt2 : binarySearchMid st.mLo st.mHi < st.mHi := binarySearchMid_lt hwidth
    by_cases hcmp :
        alpha <
          (concreteCandidateEval solveScenario Dsc Deval (binarySearchMid st.mLo st.mHi)).2.2
    · dsimp only [Inv, binarySearchStep]
      simp only [hcmp, ↓reduceIte]
      dsimp only [concreteCandidateEval]
      exact ⟨h1, le_of_lt hlt1, (le_of_lt hlt2).trans h3,
        ⟨binarySearchMid st.mLo st.mHi, h1.trans (le_of_lt hlt1),
          (le_of_lt hlt2).trans h3, Or.inr rfl, rfl⟩⟩
    · dsimp only [Inv, binarySearchStep]
      simp only [hcmp, ↓reduceIte]
      dsimp only [concreteCandidateEval]
      exact ⟨h1.trans (le_of_lt hlt1), le_of_lt hlt2, h3,
        ⟨binarySearchMid st.mLo st.mHi, h1.trans (le_of_lt hlt1),
          (le_of_lt hlt2).trans h3, Or.inl rfl, rfl⟩⟩
  have h0 : Inv
      { mLo := 1
        mHi := Msc
        x := (solveScenario Msc Dsc).1
        s := (solveScenario Msc Dsc).2
        alphaHat := empiricalReliability
          (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
          Deval (solveScenario Msc Dsc).1 (solveScenario Msc Dsc).2 } := by
    refine ⟨le_rfl, hM, le_rfl, ⟨Msc, hM, le_rfl, Or.inr rfl, ?_⟩⟩
    rw [prefixSamples_self Dsc]
  have hfin : Inv (binarySearchConcrete solveScenario Dsc Deval alpha) :=
    binarySearchRun_spec (concreteCandidateEval solveScenario Dsc Deval) alpha Inv hstep _ h0
  rcases hfin with ⟨_, _, _, k, hk1, hkM, hkend, hsol⟩
  refine ⟨k, hk1, hkM, hkend, hsol, ?_⟩
  rw [hsol]
  exact hsolve k (prefixSamples Dsc k) hk1 hkM

/-- End-to-end multi-trial conservatism reduction (`\label{alg:conservatism-reduction}`,
`results.tex:105-133`), running `binarySearchConcrete` on each of `T` independent sample draws
`(Dsc t, Deval t)` and returning the capacity pair `(x_t, s_t)` minimizing `\hat{\alpha}_t`. -/
noncomputable def conservatismReductionConcrete {N Msc Meval T : ℕ} [NeZero N] [NeZero T]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin T → Fin Msc → Fin N → ℝ)
    (Deval : Fin T → Fin Meval → Fin N → ℝ) (alpha : ℝ) : (Fin N → ℝ) × ℝ :=
  conservatismReductionResult fun t : Fin T ↦
    let st := binarySearchConcrete solveScenario (Dsc t) (Deval t) alpha
    (st.x, st.s, st.alphaHat)

/-- The capacity configuration selected by `conservatismReductionConcrete` achieves empirical
reliability (on its trial's evaluation sample) no greater than that of any trial `t : Fin T`. -/
theorem conservatismReductionConcrete_reliability_le {N Msc Meval T : ℕ} [NeZero N] [NeZero T]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin T → Fin Msc → Fin N → ℝ)
    (Deval : Fin T → Fin Meval → Fin N → ℝ) (alpha : ℝ) (t : Fin T) :
    let trials : Fin T → (Fin N → ℝ) × ℝ × ℝ := fun s ↦
      let st := binarySearchConcrete solveScenario (Dsc s) (Deval s) alpha
      (st.x, st.s, st.alphaHat)
    let tStar := selectMinReliabilityTrial trials
    let res := conservatismReductionConcrete solveScenario Dsc Deval alpha
    empiricalReliability
        (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
        (Deval tStar) res.1 res.2 ≤
      empiricalReliability
        (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
        (Deval t) (binarySearchConcrete solveScenario (Dsc t) (Deval t) alpha).x
        (binarySearchConcrete solveScenario (Dsc t) (Deval t) alpha).s := by
  dsimp only [conservatismReductionConcrete]
  have h1 := binarySearchConcrete_alphaHat_eq solveScenario
    (Dsc (selectMinReliabilityTrial fun s ↦
      let st := binarySearchConcrete solveScenario (Dsc s) (Deval s) alpha
      (st.x, st.s, st.alphaHat)))
    (Deval (selectMinReliabilityTrial fun s ↦
      let st := binarySearchConcrete solveScenario (Dsc s) (Deval s) alpha
      (st.x, st.s, st.alphaHat))) alpha
  have h2 := binarySearchConcrete_alphaHat_eq solveScenario (Dsc t) (Deval t) alpha
  dsimp only at h1 h2
  rw [conservatismReductionResult_eq]
  dsimp only
  rw [← h1, ← h2]
  exact selectMinReliabilityTrial_le (fun s ↦
    let st := binarySearchConcrete solveScenario (Dsc s) (Deval s) alpha
    (st.x, st.s, st.alphaHat)) t

/-- The capacity pair `res = (x*, s*)` returned by `conservatismReductionConcrete` both
minimizes empirical reliability across all trials `t : Fin T` and solves `solveScenario k` on a
leading prefix sample `prefixSamples (Dsc tStar) k` (satisfying `Pscen`) for `1 ≤ k ≤ Msc`. -/
theorem conservatismReductionConcrete_solves_prefix {N Msc Meval T : ℕ} [NeZero N] [NeZero T]
    (solveScenario : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ)
    (Dsc : Fin T → Fin Msc → Fin N → ℝ)
    (Deval : Fin T → Fin Meval → Fin N → ℝ) (alpha : ℝ)
    (hM : 1 ≤ Msc)
    (Pscen : ∀ k : ℕ, (Fin k → Fin N → ℝ) → (Fin N → ℝ) × ℝ → Prop)
    (hsolve : ∀ k D, 1 ≤ k → k ≤ Msc → Pscen k D (solveScenario k D)) :
    let trials : Fin T → (Fin N → ℝ) × ℝ × ℝ := fun s ↦
      let st := binarySearchConcrete solveScenario (Dsc s) (Deval s) alpha
      (st.x, st.s, st.alphaHat)
    let tStar := selectMinReliabilityTrial trials
    let res := conservatismReductionConcrete solveScenario Dsc Deval alpha
    (∀ t : Fin T,
      empiricalReliability
          (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
          (Deval tStar) res.1 res.2 ≤
        empiricalReliability
          (fun (_ : Fin N) (x' ξ : Fin N → ℝ) (s' : ℝ) ↦ s' - totalShortfall x' ξ)
          (Deval t) (binarySearchConcrete solveScenario (Dsc t) (Deval t) alpha).x
          (binarySearchConcrete solveScenario (Dsc t) (Deval t) alpha).s) ∧
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ Msc ∧
      res = solveScenario k (prefixSamples (Dsc tStar) k) ∧
      Pscen k (prefixSamples (Dsc tStar) k) res) := by
  refine ⟨fun t ↦ conservatismReductionConcrete_reliability_le solveScenario Dsc Deval alpha t, ?_⟩
  let trials : Fin T → (Fin N → ℝ) × ℝ × ℝ := fun s ↦
    let st := binarySearchConcrete solveScenario (Dsc s) (Deval s) alpha
    (st.x, st.s, st.alphaHat)
  let tStar := selectMinReliabilityTrial trials
  obtain ⟨k, hk1, hkM, _, hsol, hP⟩ :=
    binarySearchConcrete_solves_prefix solveScenario (Dsc tStar) (Deval tStar) alpha hM Pscen
      hsolve
  have hres : conservatismReductionConcrete solveScenario Dsc Deval alpha =
      ((binarySearchConcrete solveScenario (Dsc tStar) (Deval tStar) alpha).x,
       (binarySearchConcrete solveScenario (Dsc tStar) (Deval tStar) alpha).s) := by
    rw [conservatismReductionConcrete, conservatismReductionResult_eq]
  refine ⟨k, hk1, hkM, ?_, ?_⟩
  · rw [hres]
    exact hsol
  · rw [hres]
    exact hP

end

end Papers.arxiv_2304_10461
