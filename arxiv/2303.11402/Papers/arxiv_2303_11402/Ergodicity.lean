module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11402.Automaton
public import Papers.arxiv_2303_11402.PhaseTransition

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Zero-Draw Probability and Ergodicity of the Bond Percolation Tree Automaton

This module establishes the equivalence between having zero draw probability in the bond
percolation game on the rooted $d$-regular tree $T_d$ and ergodicity of the probabilistic tree
automaton $B_{p,q}$ (Theorem 5.2), together with the explicit regular-tree ergodicity phase
transition and concrete binary-tree benchmarks, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11402.regDegSeq`, `Papers.arxiv_2303_11402.regEdgeMeasure`,
  `Papers.arxiv_2303_11402.bondOutcomeAt`, `Papers.arxiv_2303_11402.bondRootLaw`,
  `Papers.arxiv_2303_11402.bondStepOutcome`: deterministic degree sequence of $T_d$, i.i.d.
  edge-label product measure, infinite-horizon vertex outcome random variable $X(u)$, root law
  $\mu$, and local one-step outcome rule.
- `Papers.arxiv_2303_11402.bondRootLaw_eq_bind_stepMeasure`,
  `Papers.arxiv_2303_11402.bondGamePTA_mixtureRootLaw_bondRootLaw`: stationarity of the root
  law $\mu$ under $B_{p,q}$, yielding $\mu_{B_{p,q}}(\nu^{(n)}) = \mu$ for all $n$.
- `Papers.arxiv_2303_11402.coupledLayerStep`, `Papers.arxiv_2303_11402.coupledGenConfig`,
  `Papers.arxiv_2303_11402.coupledRoot`: level-by-level coupling of `bondGamePTA` with the
  infinite-horizon edge-label process, matching $B_{p,q}$ marginals and agreeing with the root
  outcome outside the finite-horizon continuation set $D_n$.
- `Papers.arxiv_2303_11402.bondDrawProb_eq_zero_iff_isErgodic`,
  `Papers.arxiv_2303_11402.bondGamePTA_isErgodic_iff`,
  `Papers.arxiv_2303_11402.bondGamePTA_isErgodic_of_le_one`: Theorem 5.2 and the sharp
  ergodicity threshold on $T_d$.
- `Papers.arxiv_2303_11402.binaryTree_bondGamePTA_isErgodic_example`,
  `Papers.arxiv_2303_11402.binaryTree_bondGamePTA_not_isErgodic_example`: concrete $T_2$
  witnesses for ergodic and non-ergodic regimes.

## Source correspondence

- `Paper_draft_4.tex`:
  - §5.2: `mem_bondWin_one_step_iff`, `mem_bondLose_one_step_iff`,
    `bondStepOutcome`, `map_bondStepOutcome_eq_stepMeasure`.
  - §5.3:
    `bondRootLaw_eq_bind_stepMeasure`, `bondGamePTA_mixtureRootLaw_bondRootLaw`,
    `coupledGenConfig`, `coupledRoot`, `bondDrawProb_eq_zero_iff_isErgodic`,
    `bondGamePTA_isErgodic_iff`, `bondGamePTA_isErgodic_of_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Regular-tree measure, infinite-horizon outcome process, and one-step semantics -/

/-- Constant degree sequence `fun _ ↦ d` representing the rooted $d$-regular tree $T_d$ in
Ulam–Harris coordinates. -/
def regDegSeq (d : ℕ) : List ℕ → ℕ := fun _ ↦ d

/-- Definitional unfolding of `regDegSeq`. -/
theorem regDegSeq_def (d : ℕ) : regDegSeq d = fun _ ↦ d := by rfl

/-- Evaluation of `regDegSeq`. -/
@[simp, grind =]
theorem regDegSeq_apply (d : ℕ) (u : List ℕ) : regDegSeq d u = d := by rfl

/-- Product probability measure of i.i.d. edge labels on directed Ulam–Harris edges. -/
noncomputable def regEdgeMeasure (p q : ℝ) : Measure (List ℕ × ℕ → PercolationLabel) :=
  Measure.infinitePi fun _ : List ℕ × ℕ ↦ labelMeasure p q

/-- Definitional unfolding of `regEdgeMeasure`. -/
theorem regEdgeMeasure_def (p q : ℝ) :
    regEdgeMeasure p q = Measure.infinitePi fun _ : List ℕ × ℕ ↦ labelMeasure p q := by rfl

/-- `regEdgeMeasure p q` is a probability measure for all `(p, q)` satisfying `MemGameParams`. -/
theorem isProbabilityMeasure_regEdgeMeasure {p q : ℝ} (hpq : MemGameParams p q) :
    IsProbabilityMeasure (regEdgeMeasure p q) := by
  have := hpq.isProbabilityMeasure_labelMeasure
  rw [regEdgeMeasure_def]
  infer_instance

/-- On `Measure.dirac d`, `gwTreeMeasure` concentrates on the constant degree sequence
`regDegSeq d`. -/
theorem gwTreeMeasure_dirac (d : ℕ) :
    ProbabilityTheory.gwTreeMeasure (Measure.dirac d) = Measure.dirac (regDegSeq d) := by
  rw [ProbabilityTheory.gwTreeMeasure_def]
  exact Measure.infinitePi_dirac (regDegSeq d)

private lemma measurable_pair_regDegSeq (d : ℕ) :
    Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦ (regDegSeq d, ω) :=
  measurable_const.prodMk measurable_id

/-- Embedding the i.i.d. edge-label space into the $d$-regular bond game product space is measure
preserving. -/
theorem measurePreserving_regEdge (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    MeasurePreserving (fun ω : List ℕ × ℕ → PercolationLabel ↦ (regDegSeq d, ω))
      (regEdgeMeasure p q) (bondGameMeasure (Measure.dirac d) p q) := by
  have := isProbabilityMeasure_regEdgeMeasure hpq
  refine ⟨measurable_pair_regDegSeq d, ?_⟩
  rw [bondGameMeasure_def, gwTreeMeasure_dirac, ← regEdgeMeasure_def]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (measurable_pair_regDegSeq d) (hs.prod ht)]
  by_cases hmem : regDegSeq d ∈ s
  · have hpre : (fun ω ↦ (regDegSeq d, ω)) ⁻¹' (s ×ˢ t) = t := by ext ω; simp [hmem]
    rw [hpre, Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
  · have hpre : (fun ω ↦ (regDegSeq d, ω)) ⁻¹' (s ×ˢ t) = ∅ := by ext ω; simp [hmem]
    rw [hpre, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem, zero_mul]

/-- Infinite-horizon outcome $X(u) \in \{W, L, D\}$ of the bond percolation game starting from
vertex $u$ on tree $\tau$ under edge labels $\omega$. -/
noncomputable def bondOutcomeAt (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (u : List ℕ) : GameOutcome := by
  classical
  exact if u ∈ bondWin τ ω then .win else if u ∈ bondLose τ ω then .lose else .draw

/-- Definitional unfolding of `bondOutcomeAt`. -/
theorem bondOutcomeAt_def (τ : List ℕ → ℕ) (ω : List ℕ × ℕ → PercolationLabel) (u : List ℕ) :
    bondOutcomeAt τ ω u =
      @ite _ (u ∈ bondWin τ ω) (Classical.propDecidable _) .win
        (@ite _ (u ∈ bondLose τ ω) (Classical.propDecidable _) .lose .draw) := by rfl

/-- `bondOutcomeAt τ ω u = .win` if and only if $u \in W(\tau, \omega)$. -/
theorem bondOutcomeAt_eq_win_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {u : List ℕ} : bondOutcomeAt τ ω u = .win ↔ u ∈ bondWin τ ω := by
  simp only [bondOutcomeAt]
  split_ifs with hW hL <;> simp [hW]

/-- `bondOutcomeAt τ ω u = .lose` if and only if $u \in L(\tau, \omega)$. -/
theorem bondOutcomeAt_eq_lose_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {u : List ℕ} : bondOutcomeAt τ ω u = .lose ↔ u ∈ bondLose τ ω := by
  simp only [bondOutcomeAt]
  split_ifs with hW hL
  · exact ⟨fun h ↦ (nomatch h),
      fun hL' ↦ (Set.disjoint_left.mp (disjoint_bondWin_bondLose τ ω) hW hL').elim⟩
  · simp [hL]
  · simp [hL]

/-- `bondOutcomeAt τ ω u = .draw` if and only if $u \in D(\tau, \omega)$. -/
theorem bondOutcomeAt_eq_draw_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {u : List ℕ} : bondOutcomeAt τ ω u = .draw ↔ u ∈ bondDraw τ ω := by
  simp only [bondOutcomeAt, bondDraw_eq_compl, mem_compl_iff, mem_union, not_or]
  split_ifs with hW hL
  · simp [hW]
  · simp [hL]
  · simp [hW, hL]

/-- Measurability of `ω ↦ bondOutcomeAt τ ω u` on the edge-label space. -/
theorem measurable_bondOutcomeAt (τ : List ℕ → ℕ) (u : List ℕ) :
    Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦ bondOutcomeAt τ ω u := by
  have hm : Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦ (τ, ω) :=
    measurable_const.prodMk measurable_id
  have hW : MeasurableSet {ω : List ℕ × ℕ → PercolationLabel | u ∈ bondWin τ ω} :=
    (measurableSet_bondWin u).preimage hm
  have hL : MeasurableSet {ω : List ℕ × ℕ → PercolationLabel | u ∈ bondLose τ ω} :=
    (measurableSet_bondLose u).preimage hm
  classical
  simp only [bondOutcomeAt]
  exact Measurable.ite hW measurable_const (Measurable.ite hL measurable_const measurable_const)

/-- Stationary root outcome distribution $\mu$ of the bond percolation game on $T_d$. -/
noncomputable def bondRootLaw (d : ℕ) (p q : ℝ) : Measure GameOutcome :=
  (regEdgeMeasure p q).map fun ω ↦ bondOutcomeAt (regDegSeq d) ω []

/-- Definitional unfolding of `bondRootLaw`. -/
theorem bondRootLaw_def (d : ℕ) (p q : ℝ) :
    bondRootLaw d p q = (regEdgeMeasure p q).map fun ω ↦ bondOutcomeAt (regDegSeq d) ω [] := by rfl

/-- `bondRootLaw d p q` is a probability measure when `MemGameParams p q`. -/
theorem isProbabilityMeasure_bondRootLaw (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    IsProbabilityMeasure (bondRootLaw d p q) := by
  have := isProbabilityMeasure_regEdgeMeasure hpq
  rw [bondRootLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_bondOutcomeAt _ _).aemeasurable).mpr
    inferInstance

/-- Real-valued probability mass of `{.win}` under `bondRootLaw` equals `bondWinProb`. -/
theorem bondRootLaw_real_win (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    (bondRootLaw d p q).real {.win} = bondWinProb (Measure.dirac d) p q := by
  rw [bondRootLaw_def, bondWinProb_def, ← (measurePreserving_regEdge d hpq).map_eq,
    Measure.real, Measure.real, Measure.map_apply (measurable_bondOutcomeAt _ _)
      (measurableSet_singleton .win),
    Measure.map_apply (measurable_pair_regDegSeq d) (measurableSet_bondWin [])]
  congr 2
  ext ω
  simp [bondOutcomeAt_eq_win_iff]

/-- Real-valued probability mass of `{.lose}` under `bondRootLaw` equals `bondLoseProb`. -/
theorem bondRootLaw_real_lose (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    (bondRootLaw d p q).real {.lose} = bondLoseProb (Measure.dirac d) p q := by
  rw [bondRootLaw_def, bondLoseProb_def, ← (measurePreserving_regEdge d hpq).map_eq,
    Measure.real, Measure.real, Measure.map_apply (measurable_bondOutcomeAt _ _)
      (measurableSet_singleton .lose),
    Measure.map_apply (measurable_pair_regDegSeq d) (measurableSet_bondLose [])]
  congr 2
  ext ω
  simp [bondOutcomeAt_eq_lose_iff]

/-- Real-valued probability mass of `{.draw}` under `bondRootLaw` equals `bondDrawProb`. -/
theorem bondRootLaw_real_draw (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    (bondRootLaw d p q).real {.draw} = bondDrawProb (Measure.dirac d) p q := by
  rw [bondRootLaw_def, bondDrawProb_def, ← (measurePreserving_regEdge d hpq).map_eq,
    Measure.real, Measure.real, Measure.map_apply (measurable_bondOutcomeAt _ _)
      (measurableSet_singleton .draw),
    Measure.map_apply (measurable_pair_regDegSeq d) (measurableSet_bondDraw [])]
  congr 2
  ext ω
  simp [bondOutcomeAt_eq_draw_iff]

/-- Infinite-horizon one-step characterization of `bondWin`: $u \in W$ iff either some outgoing edge
from $u$ is `.target` or some `.safe` outgoing edge leads into $L$. -/
theorem mem_bondWin_one_step_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {u : List ℕ} :
    u ∈ bondWin τ ω ↔
      (∃ k : Fin (τ u), ω (u, k.val) = .target) ∨
        (∃ k : Fin (τ u), ω (u, k.val) = .safe ∧ u ++ [k.val] ∈ bondLose τ ω) := by
  rw [← iUnion_bondWinBy_eq_bondWin, ← iUnion_bondLoseBy_eq_bondLose]
  constructor
  · intro hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    cases n with
    | zero => simp at hn
    | succ m =>
      rcases mem_bondWinBy_succ_iff.mp hn with htar | ⟨k, hsafe, hl⟩
      · exact Or.inl htar
      · exact Or.inr ⟨k, hsafe, mem_iUnion.mpr ⟨m, hl⟩⟩
  · rintro (⟨k, htar⟩ | ⟨k, hsafe, hl⟩)
    · exact mem_iUnion.mpr ⟨1, mem_bondWinBy_one_iff.mpr ⟨k, htar⟩⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hl
      exact mem_iUnion.mpr ⟨m + 1, mem_bondWinBy_succ_iff.mpr (Or.inr ⟨k, hsafe, hm⟩)⟩

/-- Infinite-horizon one-step characterization of `bondLose`: $u \in L$ iff no outgoing edge from
$u$ is `.target` and every `.safe` outgoing edge leads into $W$. -/
theorem mem_bondLose_one_step_iff {τ : List ℕ → ℕ} {ω : List ℕ × ℕ → PercolationLabel}
    {u : List ℕ} :
    u ∈ bondLose τ ω ↔
      (∀ k : Fin (τ u), ω (u, k.val) ≠ .target) ∧
        (∀ k : Fin (τ u), ω (u, k.val) = .safe → u ++ [k.val] ∈ bondWin τ ω) := by
  rw [← iUnion_bondLoseBy_eq_bondLose, ← iUnion_bondWinBy_eq_bondWin]
  constructor
  · intro hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    cases n with
    | zero => simp at hn
    | succ m =>
      obtain ⟨hnt, hsafe⟩ := mem_bondLoseBy_succ_iff.mp hn
      exact ⟨hnt, fun k hk ↦ mem_iUnion.mpr ⟨m, hsafe k hk⟩⟩
  · rintro ⟨hnt, hsafe⟩
    classical
    have hfin : ∀ k : Fin (τ u), ∃ n : ℕ, ω (u, k.val) = .safe →
        u ++ [k.val] ∈ bondWinBy τ ω n := fun k ↦ by
      by_cases hs : ω (u, k.val) = .safe
      · obtain ⟨n, hn⟩ := mem_iUnion.mp (hsafe k hs)
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h ↦ (hs h).elim⟩
    choose fn hfn using hfin
    let N := (Finset.univ : Finset (Fin (τ u))).sup fn
    refine mem_iUnion.mpr ⟨N + 1, mem_bondLoseBy_succ_iff.mpr ⟨hnt, fun k hk ↦ ?_⟩⟩
    exact bondWinBy_mono (Finset.le_sup (Finset.mem_univ k)) (hfn k hk)

/-- Deterministic local one-step update rule for the bond percolation game on $T_d$ given edge
labels `e` and child states `a`. -/
def bondStepOutcome {d : ℕ} (e : Fin d → PercolationLabel) (a : Fin d → GameOutcome) :
    GameOutcome :=
  if (∃ k : Fin d, e k = .target) ∨ (∃ k : Fin d, e k = .safe ∧ a k = .lose) then .win
  else if ∃ k : Fin d, e k = .safe ∧ a k = .draw then .draw
  else .lose

/-- Definitional unfolding of `bondStepOutcome`. -/
theorem bondStepOutcome_def {d : ℕ} (e : Fin d → PercolationLabel) (a : Fin d → GameOutcome) :
    bondStepOutcome e a =
      if (∃ k : Fin d, e k = .target) ∨ (∃ k : Fin d, e k = .safe ∧ a k = .lose) then .win
      else if ∃ k : Fin d, e k = .safe ∧ a k = .draw then .draw
      else .lose := by rfl

/-- Infinite-horizon outcomes on $T_d$ satisfy the deterministic one-step update
`bondStepOutcome`. -/
theorem bondOutcomeAt_eq_bondStepOutcome (d : ℕ) (ω : List ℕ × ℕ → PercolationLabel) (u : List ℕ) :
    bondOutcomeAt (regDegSeq d) ω u =
      bondStepOutcome (fun k : Fin d ↦ ω (u, k.val))
        (fun k : Fin d ↦ bondOutcomeAt (regDegSeq d) ω (u ++ [k.val])) := by
  cases hstep : bondStepOutcome (fun k : Fin d ↦ ω (u, k.val))
      (fun k : Fin d ↦ bondOutcomeAt (regDegSeq d) ω (u ++ [k.val])) with
  | win =>
    rw [bondOutcomeAt_eq_win_iff, mem_bondWin_one_step_iff]
    simp only [bondStepOutcome] at hstep
    split_ifs at hstep with h1 h2
    rcases h1 with ⟨k, htar⟩ | ⟨k, hsafe, hl⟩
    · exact Or.inl ⟨k, htar⟩
    · exact Or.inr ⟨k, hsafe, bondOutcomeAt_eq_lose_iff.mp hl⟩
  | draw =>
    rw [bondOutcomeAt_eq_draw_iff, bondDraw_eq_compl, mem_compl_iff, mem_union, not_or]
    simp only [bondStepOutcome] at hstep
    split_ifs at hstep with h1 h2
    push Not at h1
    refine ⟨?_, ?_⟩
    · rw [mem_bondWin_one_step_iff]
      rintro (⟨k, htar⟩ | ⟨k, hsafe, hl⟩)
      · exact h1.1 k htar
      · exact h1.2 k hsafe (bondOutcomeAt_eq_lose_iff.mpr hl)
    · rw [mem_bondLose_one_step_iff]
      rintro ⟨_, hsw⟩
      obtain ⟨k, hsafe, hd⟩ := h2
      have hw : u ++ [k.val] ∈ bondWin (regDegSeq d) ω := hsw k hsafe
      rw [← bondOutcomeAt_eq_win_iff] at hw
      rw [hw] at hd
      cases hd
  | lose =>
    rw [bondOutcomeAt_eq_lose_iff, mem_bondLose_one_step_iff]
    simp only [bondStepOutcome] at hstep
    split_ifs at hstep with h1 h2
    push Not at h1 h2
    refine ⟨h1.1, fun k hsafe ↦ ?_⟩
    rw [← bondOutcomeAt_eq_win_iff]
    have hnl : bondOutcomeAt (regDegSeq d) ω (u ++ [k.val]) ≠ .lose := h1.2 k hsafe
    have hnd : bondOutcomeAt (regDegSeq d) ω (u ++ [k.val]) ≠ .draw := h2 k hsafe
    cases hc : bondOutcomeAt (regDegSeq d) ω (u ++ [k.val]) with
    | win => rfl
    | lose => exact (hnl hc).elim
    | draw => exact (hnd hc).elim

private lemma labelMeasure_compl_target {p q : ℝ} (hpq : MemGameParams p q) :
    labelMeasure p q ({.target}ᶜ) = ENNReal.ofReal (1 - q) := by
  have hset : ({.target}ᶜ : Set PercolationLabel) = {.trap} ∪ {.safe} := by
    ext x; cases x <;> simp
  rw [hset, measure_union (by simp) (measurableSet_singleton _),
    labelMeasure_singleton_trap, labelMeasure_singleton_safe,
    ← ENNReal.ofReal_add hpq.p_nonneg hpq.safe_nonneg]
  congr 1
  ring

private lemma prod_ite_const {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (c₁ c₂ : ℝ≥0∞) :
    (∏ k ∈ s, if P k then c₁ else c₂) =
      c₁ ^ (s.filter P).card * c₂ ^ (s.filter fun k ↦ ¬ P k).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]

/-- Applying `bondStepOutcome` to i.i.d. `labelMeasure p q` edge labels reproduces the stochastic
transition distribution `(bondGamePTA d p q hpq).stepMeasure a`. -/
theorem map_bondStepOutcome_eq_stepMeasure {d : ℕ} {p q : ℝ} (hpq : MemGameParams p q)
    (a : Fin d → GameOutcome) :
    (Measure.pi fun _ : Fin d ↦ labelMeasure p q).map (fun e ↦ bondStepOutcome e a) =
      (bondGamePTA d p q hpq).stepMeasure a := by
  have := hpq.isProbabilityMeasure_labelMeasure
  let π := Measure.pi fun _ : Fin d ↦ labelMeasure p q
  have hm : Measurable fun e : Fin d → PercolationLabel ↦ bondStepOutcome e a :=
    measurable_of_countable _
  have hwin_compl : (π.map fun e ↦ bondStepOutcome e a) ({.win}ᶜ) =
      ENNReal.ofReal (p ^ countOutcome d a .lose * (1 - q) ^ (d - countOutcome d a .lose)) := by
    rw [Measure.map_apply hm (measurableSet_singleton .win).compl]
    have hpre : (fun e : Fin d → PercolationLabel ↦ bondStepOutcome e a) ⁻¹' ({.win}ᶜ) =
        Set.univ.pi fun k : Fin d ↦ if a k = .lose then {.trap} else ({.target}ᶜ) := by
      ext e
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, Set.mem_pi, mem_univ,
        true_implies, bondStepOutcome]
      constructor
      · intro hne k
        have hnot : ¬ ((∃ j : Fin d, e j = .target) ∨
            (∃ j : Fin d, e j = .safe ∧ a j = .lose)) := by
          intro h; simp [h] at hne
        push Not at hnot
        by_cases ha : a k = .lose
        · simp only [ha, ↓reduceIte, mem_singleton_iff]
          cases he : e k with
          | trap => rfl
          | target => exact (hnot.1 k he).elim
          | safe => exact (hnot.2 k he ha).elim
        · simp only [ha, ↓reduceIte, mem_compl_iff, mem_singleton_iff]
          exact hnot.1 k
      · intro hpi
        have hnot : ¬ ((∃ j : Fin d, e j = .target) ∨
            (∃ j : Fin d, e j = .safe ∧ a j = .lose)) := by
          rintro (⟨j, hj⟩ | ⟨j, hj, ha⟩)
          · have hmem := hpi j
            by_cases haj : a j = .lose
            · simp [haj, hj] at hmem
            · simp [haj, hj] at hmem
          · have hmem := hpi j
            simp [ha, hj] at hmem
        simp only [hnot, ↓reduceIte]
        split_ifs <;> simp
    rw [hpre, Measure.pi_pi]
    have hterm : ∀ k : Fin d,
        labelMeasure p q (if a k = .lose then {.trap} else ({.target}ᶜ)) =
          if a k = .lose then ENNReal.ofReal p else ENNReal.ofReal (1 - q) := fun k ↦ by
      split_ifs
      · exact labelMeasure_singleton_trap p q
      · exact labelMeasure_compl_target hpq
    simp_rw [hterm]
    classical
    rw [prod_ite_const]
    have hcard : (Finset.univ.filter fun k : Fin d ↦ ¬ a k = .lose).card =
        d - countOutcome d a .lose := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (fun k : Fin d ↦ a k = .lose)
      rw [Finset.card_fin] at hsum
      rw [countOutcome_def]
      omega
    rw [hcard, ← countOutcome_def, ← ENNReal.ofReal_pow hpq.p_nonneg,
      ← ENNReal.ofReal_pow hpq.one_sub_q_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hpq.p_nonneg _)]
  have hwin : (π.map fun e ↦ bondStepOutcome e a) {.win} =
      (bondGamePTA d p q hpq).stepMeasure a {.win} := by
    have hprob : IsProbabilityMeasure (π.map fun e ↦ bondStepOutcome e a) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have hsum := measure_add_measure_compl (μ := π.map fun e ↦ bondStepOutcome e a)
      (measurableSet_singleton .win)
    rw [measure_univ, hwin_compl] at hsum
    have hnonneg : 0 ≤ p ^ countOutcome d a .lose * (1 - q) ^ (d - countOutcome d a .lose) :=
      mul_nonneg (pow_nonneg hpq.p_nonneg _) (pow_nonneg hpq.one_sub_q_pos.le _)
    have hle1 : ENNReal.ofReal (p ^ countOutcome d a .lose *
        (1 - q) ^ (d - countOutcome d a .lose)) ≤ 1 := by
      rw [← hwin_compl, ← measure_univ (μ := π.map fun e ↦ bondStepOutcome e a)]
      exact measure_mono (subset_univ _)
    rw [ENNReal.eq_sub_of_add_eq (by simp) hsum, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ hnonneg]
    simp [ProbTreeAutomaton.stepMeasure_singleton]
  have hlose : (π.map fun e ↦ bondStepOutcome e a) {.lose} =
      (bondGamePTA d p q hpq).stepMeasure a {.lose} := by
    rw [Measure.map_apply hm (measurableSet_singleton .lose)]
    have hpre : (fun e : Fin d → PercolationLabel ↦ bondStepOutcome e a) ⁻¹' {.lose} =
        Set.univ.pi fun k : Fin d ↦
          if a k = .lose ∨ a k = .draw then {.trap} else ({.target}ᶜ) := by
      ext e
      simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, true_implies,
        bondStepOutcome]
      constructor
      · intro hl k
        have hnot1 : ¬ ((∃ j : Fin d, e j = .target) ∨
            (∃ j : Fin d, e j = .safe ∧ a j = .lose)) := by
          intro h; simp [h] at hl
        have hnot2 : ¬ ∃ j : Fin d, e j = .safe ∧ a j = .draw := by
          intro h; split_ifs at hl
        push Not at hnot1 hnot2
        by_cases ha : a k = .lose ∨ a k = .draw
        · simp only [ha, ↓reduceIte, mem_singleton_iff]
          cases he : e k with
          | trap => rfl
          | target => exact (hnot1.1 k he).elim
          | safe =>
            rcases ha with hl' | hd'
            · exact (hnot1.2 k he hl').elim
            · exact (hnot2 k he hd').elim
        · simp only [ha, ↓reduceIte, mem_compl_iff, mem_singleton_iff]
          exact hnot1.1 k
      · intro hpi
        have hnot1 : ¬ ((∃ j : Fin d, e j = .target) ∨
            (∃ j : Fin d, e j = .safe ∧ a j = .lose)) := by
          rintro (⟨j, hj⟩ | ⟨j, hj, ha⟩)
          · have hmem := hpi j
            by_cases haj : a j = .lose ∨ a j = .draw
            · simp [haj, hj] at hmem
            · simp [haj, hj] at hmem
          · have hmem := hpi j
            simp [ha, hj] at hmem
        have hnot2 : ¬ ∃ j : Fin d, e j = .safe ∧ a j = .draw := by
          rintro ⟨j, hj, ha⟩
          have hmem := hpi j
          simp [ha, hj] at hmem
        simp [hnot1, hnot2]
    rw [hpre, Measure.pi_pi]
    have hterm : ∀ k : Fin d,
        labelMeasure p q (if a k = .lose ∨ a k = .draw then {.trap} else ({.target}ᶜ)) =
          if a k = .lose ∨ a k = .draw then ENNReal.ofReal p else ENNReal.ofReal (1 - q) :=
      fun k ↦ by
        split_ifs
        · exact labelMeasure_singleton_trap p q
        · exact labelMeasure_compl_target hpq
    simp_rw [hterm]
    classical
    rw [prod_ite_const]
    have hcard_or : (Finset.univ.filter fun k : Fin d ↦ a k = .lose ∨ a k = .draw).card =
        countOutcome d a .lose + countOutcome d a .draw := by
      have hdisj : Disjoint (Finset.univ.filter fun k : Fin d ↦ a k = .lose)
          (Finset.univ.filter fun k : Fin d ↦ a k = .draw) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        rw [hk1] at hk2; cases hk2
      rw [Finset.filter_or, Finset.card_union_of_disjoint hdisj, countOutcome_def, countOutcome_def]
    have hcard_neg : (Finset.univ.filter fun k : Fin d ↦ ¬ (a k = .lose ∨ a k = .draw)).card =
        d - countOutcome d a .lose - countOutcome d a .draw := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (fun k : Fin d ↦ a k = .lose ∨ a k = .draw)
      rw [Finset.card_fin, hcard_or] at hsum
      omega
    rw [hcard_or, hcard_neg, ← ENNReal.ofReal_pow hpq.p_nonneg,
      ← ENNReal.ofReal_pow hpq.one_sub_q_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg hpq.p_nonneg _), ProbTreeAutomaton.stepMeasure_singleton,
      bondGamePTA_transition, bondGameTransition_lose]
  have hdraw : (π.map fun e ↦ bondStepOutcome e a) {.draw} =
      (bondGamePTA d p q hpq).stepMeasure a {.draw} := by
    have hsum_prob : ∀ ν : Measure GameOutcome, IsProbabilityMeasure ν →
        (ν {.win} + ν {.lose}) + ν {.draw} = 1 := fun ν _ ↦ by
      have hu12 : ν ({.win} ∪ {.lose}) = ν {.win} + ν {.lose} :=
        measure_union (by simp) (measurableSet_singleton GameOutcome.lose)
      have hu123 : ν (({.win} ∪ {.lose}) ∪ {.draw}) = ν ({.win} ∪ {.lose}) + ν {.draw} :=
        measure_union (by simp) (measurableSet_singleton GameOutcome.draw)
      have huniv : ({.win} : Set GameOutcome) ∪ {.lose} ∪ {.draw} = Set.univ := by
        ext x; cases x <;> simp
      rw [← hu12, ← hu123, huniv, measure_univ]
    have h1 := hsum_prob (π.map fun e ↦ bondStepOutcome e a)
      ((Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance)
    have h2 := hsum_prob ((bondGamePTA d p q hpq).stepMeasure a) inferInstance
    rw [hwin, hlose, ← h2] at h1
    exact WithTop.add_left_cancel
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  refine Measure.ext_of_singleton fun b ↦ ?_
  cases b with
  | win => exact hwin
  | lose => exact hlose
  | draw => exact hdraw

/-! ### 2. Splitting `Measure.infinitePi`, stationarity, and ergodicity → zero draw -/

section InfinitePiSplit

private lemma measurePreserving_infinitePi_sumEquiv_from {α β ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : α ⊕ β ≃ ι) :
    MeasurePreserving (fun p : (α → X) × (β → X) ↦ fun i : ι ↦ Sum.elim p.1 p.2 (e.symm i))
      ((Measure.infinitePi fun _ : α ↦ μ).prod (Measure.infinitePi fun _ : β ↦ μ))
      (Measure.infinitePi fun _ : ι ↦ μ) := by
  let fromSplit : (α → X) × (β → X) → (ι → X) := fun p i ↦ Sum.elim p.1 p.2 (e.symm i)
  have hfrom : Measurable fromSplit := measurable_pi_iff.mpr fun i ↦ by
    cases h : e.symm i with
    | inl a => simp only [fromSplit, h]; exact (measurable_pi_apply a).comp measurable_fst
    | inr b => simp only [fromSplit, h]; exact (measurable_pi_apply b).comp measurable_snd
  refine ⟨hfrom, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  classical
  let sA : Finset α := s.preimage (fun a ↦ e (.inl a)) (e.injective.comp Sum.inl_injective).injOn
  let sB : Finset β := s.preimage (fun b ↦ e (.inr b)) (e.injective.comp Sum.inr_injective).injOn
  have hpre : fromSplit ⁻¹' Set.pi (s : Set ι) t =
      (Set.pi (sA : Set α) fun a ↦ t (e (.inl a))) ×ˢ
        (Set.pi (sB : Set β) fun b ↦ t (e (.inr b))) := by
    ext ⟨fa, fb⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_preimage,
      sA, sB, fromSplit]
    refine ⟨fun h ↦ ⟨fun a ha ↦ by simpa using h _ ha, fun b hb ↦ by simpa using h _ hb⟩,
      fun ⟨ha, hb⟩ i hi ↦ ?_⟩
    cases he : e.symm i with
    | inl a =>
      have hi_eq : e (.inl a) = i := (e.symm_apply_eq.mp he).symm
      simpa [← hi_eq] using ha a (hi_eq.symm ▸ hi)
    | inr b =>
      have hi_eq : e (.inr b) = i := (e.symm_apply_eq.mp he).symm
      simpa [← hi_eq] using hb b (hi_eq.symm ▸ hi)
  have hsU : s = sA.image (fun a ↦ e (.inl a)) ∪ sB.image (fun b ↦ e (.inr b)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_preimage, sA, sB]
    refine ⟨fun hi ↦ ?_, by rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption⟩
    cases he : e.symm i with
    | inl a =>
      have hi_eq : e (.inl a) = i := (e.symm_apply_eq.mp he).symm
      exact Or.inl ⟨a, hi_eq.symm ▸ hi, hi_eq⟩
    | inr b =>
      have hi_eq : e (.inr b) = i := (e.symm_apply_eq.mp he).symm
      exact Or.inr ⟨b, hi_eq.symm ▸ hi, hi_eq⟩
  have hdisj : Disjoint (sA.image fun a ↦ e (.inl a)) (sB.image fun b ↦ e (.inr b)) := by
    rw [Finset.disjoint_left]
    rintro _ ha hb
    rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b, _, heq⟩
    cases e.injective heq
  rw [Measure.map_apply hfrom (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun a _ ↦ ht _),
    Measure.infinitePi_pi _ (fun b _ ↦ ht _)]
  conv_rhs => rw [hsU]
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun a₁ _ a₂ _ heq ↦ Sum.inl.inj (e.injective heq)),
    Finset.prod_image (fun b₁ _ b₂ _ heq ↦ Sum.inr.inj (e.injective heq))]

private lemma measurePreserving_infinitePi_sumEquiv {α β ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : α ⊕ β ≃ ι) :
    MeasurePreserving (fun f : ι → X ↦ (fun a ↦ f (e (.inl a)), fun b ↦ f (e (.inr b))))
      (Measure.infinitePi fun _ : ι ↦ μ)
      ((Measure.infinitePi fun _ : α ↦ μ).prod (Measure.infinitePi fun _ : β ↦ μ)) := by
  let toSplit : (ι → X) → (α → X) × (β → X) := fun f ↦
    (fun a ↦ f (e (.inl a)), fun b ↦ f (e (.inr b)))
  have hto : Measurable toSplit :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  refine ⟨hto, ?_⟩
  have hfrom := (measurePreserving_infinitePi_sumEquiv_from μ e).map_eq
  have hid : toSplit ∘ (fun p : (α → X) × (β → X) ↦ fun i : ι ↦ Sum.elim p.1 p.2 (e.symm i)) =
      id := by
    ext ⟨fa, fb⟩ x <;> simp [toSplit]
  rw [← hfrom, Measure.map_map hto (measurePreserving_infinitePi_sumEquiv_from μ e).measurable,
    hid, Measure.map_id]

private lemma measurePreserving_regRootEdgeSplit (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    MeasurePreserving (fun ω : List ℕ × ℕ → PercolationLabel ↦
        (fun k : Fin d ↦ ω ([], k.val), fun k : Fin d ↦ bondEdgeShift [k.val] ω))
      (regEdgeMeasure p q)
      ((Measure.pi fun _ : Fin d ↦ labelMeasure p q).prod
        (Measure.pi fun _ : Fin d ↦ regEdgeMeasure p q)) := by
  have := hpq.isProbabilityMeasure_labelMeasure
  have := isProbabilityMeasure_regEdgeMeasure hpq
  let inj : Fin d ⊕ (Fin d × (List ℕ × ℕ)) → List ℕ × ℕ :=
    Sum.elim (fun k ↦ ([], k.val)) fun p ↦ (p.1.val :: p.2.1, p.2.2)
  have hinj : Function.Injective inj := by
    rintro (k₁ | ⟨k₁, w₁, j₁⟩) (k₂ | ⟨k₂, w₂, j₂⟩) h
    · exact congrArg Sum.inl (Fin.ext (Prod.mk.inj h).2)
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · obtain ⟨hw, hj⟩ := Prod.mk.inj h
      obtain ⟨hk, hw'⟩ := List.cons.inj hw
      exact congrArg Sum.inr (Prod.ext (Fin.ext hk) (Prod.ext hw' hj))
  have h1 : MeasurePreserving (fun ω : List ℕ × ℕ → PercolationLabel ↦ fun x ↦ ω (inj x))
      (regEdgeMeasure p q)
      (Measure.infinitePi fun _ : Fin d ⊕ (Fin d × (List ℕ × ℕ)) ↦ labelMeasure p q) := by
    refine ⟨measurable_pi_iff.mpr fun x ↦ measurable_pi_apply _, ?_⟩
    rw [regEdgeMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj hinj
  have h2 := measurePreserving_infinitePi_sumEquiv (labelMeasure p q)
    (Equiv.refl (Fin d ⊕ (Fin d × (List ℕ × ℕ))))
  have h3a : MeasurePreserving (id : (Fin d → PercolationLabel) → Fin d → PercolationLabel)
      (Measure.infinitePi fun _ : Fin d ↦ labelMeasure p q)
      (Measure.pi fun _ : Fin d ↦ labelMeasure p q) :=
    ⟨measurable_id, by rw [Measure.map_id, Measure.infinitePi_eq_pi]⟩
  have h3b : MeasurePreserving
      (MeasurableEquiv.curry (Fin d) (List ℕ × ℕ) PercolationLabel)
      (Measure.infinitePi fun _ : Fin d × (List ℕ × ℕ) ↦ labelMeasure p q)
      (Measure.pi fun _ : Fin d ↦ regEdgeMeasure p q) := by
    refine ⟨(MeasurableEquiv.curry (Fin d) (List ℕ × ℕ) PercolationLabel).measurable, ?_⟩
    rw [Measure.infinitePi_map_curry (μ := fun (_ : Fin d) (_ : List ℕ × ℕ) ↦ labelMeasure p q),
      Measure.infinitePi_eq_pi]
    rfl
  exact (h3a.prod h3b).comp (h2.comp h1)

end InfinitePiSplit

/-- Stationarity of the root outcome law $\mu$ on $T_d$: pushing $\mu^{\otimes d}$ through the
local transition kernel of `bondGamePTA` returns $\mu$. -/
theorem bondRootLaw_eq_bind_stepMeasure (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    bondRootLaw d p q =
      (Measure.pi fun _ : Fin d ↦ bondRootLaw d p q).bind (bondGamePTA d p q hpq).stepMeasure := by
  have := hpq.isProbabilityMeasure_labelMeasure
  have := isProbabilityMeasure_regEdgeMeasure hpq
  have := isProbabilityMeasure_bondRootLaw d hpq
  let πE := Measure.pi fun _ : Fin d ↦ labelMeasure p q
  let πR := Measure.pi fun _ : Fin d ↦ regEdgeMeasure p q
  let πμ := Measure.pi fun _ : Fin d ↦ bondRootLaw d p q
  let ψ : (Fin d → List ℕ × ℕ → PercolationLabel) → (Fin d → GameOutcome) :=
    fun η k ↦ bondOutcomeAt (regDegSeq d) (η k) []
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_bondOutcomeAt (regDegSeq d) []).comp (measurable_pi_apply k)
  have hsplit := (measurePreserving_regRootEdgeSplit d hpq).map_eq
  have hroot_fn : (fun ω : List ℕ × ℕ → PercolationLabel ↦ bondOutcomeAt (regDegSeq d) ω []) =
      (fun q : (Fin d → PercolationLabel) × (Fin d → List ℕ × ℕ → PercolationLabel) ↦
        bondStepOutcome q.1 (ψ q.2)) ∘
      (fun ω ↦ (fun k : Fin d ↦ ω ([], k.val), fun k : Fin d ↦ bondEdgeShift [k.val] ω)) := by
    ext ω
    rw [Function.comp_apply, bondOutcomeAt_eq_bondStepOutcome d ω []]
    congr 1
    ext k
    change bondOutcomeAt (regDegSeq d) ω [k.val] =
      bondOutcomeAt (regDegSeq d) (bondEdgeShift [k.val] ω) []
    cases hc : bondOutcomeAt (regDegSeq d) (bondEdgeShift [k.val] ω) [] with
    | win =>
      rw [bondOutcomeAt_eq_win_iff] at hc ⊢
      exact (mem_bondWin_iff_root_shift (regDegSeq d) ω [k.val]).mpr hc
    | lose =>
      rw [bondOutcomeAt_eq_lose_iff] at hc ⊢
      exact (mem_bondLose_iff_root_shift (regDegSeq d) ω [k.val]).mpr hc
    | draw =>
      rw [bondOutcomeAt_eq_draw_iff] at hc ⊢
      exact (mem_bondDraw_iff_root_shift (regDegSeq d) ω [k.val]).mpr hc
  have hmap_ψ : πR.map ψ = πμ := by
    dsimp only [πR, πμ]
    rw [← Measure.infinitePi_eq_pi,
      Measure.infinitePi_map_pi (μ := fun _ : Fin d ↦ regEdgeMeasure p q)
        (hf := fun _ ↦ measurable_bondOutcomeAt _ _),
      Measure.infinitePi_eq_pi]
    rfl
  have hm_step : Measurable fun p : (Fin d → PercolationLabel) × (Fin d → GameOutcome) ↦
      bondStepOutcome p.1 p.2 := measurable_of_countable _
  have hm_pair : Measurable fun q : (Fin d → PercolationLabel) ×
      (Fin d → List ℕ × ℕ → PercolationLabel) ↦ bondStepOutcome q.1 (ψ q.2) :=
    hm_step.comp (measurable_fst.prodMk (hψ.comp measurable_snd))
  have hstep1 : bondRootLaw d p q =
      (πE.prod πμ).map fun p : (Fin d → PercolationLabel) × (Fin d → GameOutcome) ↦
        bondStepOutcome p.1 p.2 := by
    rw [bondRootLaw_def, hroot_fn, ← Measure.map_map hm_pair
      (measurePreserving_regRootEdgeSplit d hpq).measurable, hsplit,
      show (fun q : (Fin d → PercolationLabel) × (Fin d → List ℕ × ℕ → PercolationLabel) ↦
        bondStepOutcome q.1 (ψ q.2)) =
        (fun p : (Fin d → PercolationLabel) × (Fin d → GameOutcome) ↦
          bondStepOutcome p.1 p.2) ∘ Prod.map id ψ from rfl,
      ← Measure.map_map hm_step (measurable_id.prodMap hψ)]
    have hprod_map : (πE.prod πR).map (Prod.map id ψ) = πE.prod πμ := by
      rw [← Measure.map_prod_map πE πR measurable_id hψ, Measure.map_id, hmap_ψ]
    rw [hprod_map]
  conv_lhs => rw [hstep1]
  refine Measure.ext fun s hs ↦ ?_
  rw [← (Measure.measurePreserving_swap (μ := πμ) (ν := πE)).map_eq,
    Measure.map_map hm_step measurable_swap,
    Measure.map_apply (hm_step.comp measurable_swap) hs,
    Measure.prod_apply (hs.preimage (hm_step.comp measurable_swap)),
    Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have hset : Prod.mk a ⁻¹' ((fun p ↦ bondStepOutcome p.1 p.2) ∘ Prod.swap ⁻¹' s) =
      (fun e ↦ bondStepOutcome e a) ⁻¹' s := rfl
  rw [hset, ← Measure.map_apply (measurable_of_countable _) hs,
    map_bondStepOutcome_eq_stepMeasure hpq a]

private noncomputable def regConfigChildrenEquiv (d i : ℕ) (S : Type*) :
    (RegTreeGen d (i + 1) → S) ≃ (RegTreeGen d i → Fin d → S) where
  toFun τ u k := τ (regChild u k)
  invFun f v := f ((regChildEquiv d i).symm v).1 ((regChildEquiv d i).symm v).2
  left_inv τ := funext fun v ↦ congrArg τ ((regChildEquiv d i).apply_symm_apply v)
  right_inv f := funext fun u ↦ funext fun k ↦ by
    have huk : (regChildEquiv d i).symm (regChild u k) = (u, k) :=
      (regChildEquiv d i).symm_apply_apply (u, k)
    dsimp only
    rw [huk]

private lemma bind_genStepMeasure_pi_const {d : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (A : ProbTreeAutomaton d S) (i : ℕ) (μ : Measure S)
    [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : RegTreeGen d (i + 1) ↦ μ).bind (A.genStepMeasure i) =
      Measure.pi fun _ : RegTreeGen d i ↦ (Measure.pi fun _ : Fin d ↦ μ).bind A.stepMeasure := by
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin d ↦ μ).bind A.stepMeasure) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  refine Measure.ext_of_singleton fun η ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton η) (measurable_of_countable _).aemeasurable,
    lintegral_fintype, Measure.pi_singleton]
  simp only [A.genStepMeasure_singleton, Measure.pi_singleton]
  have hprod_split : ∀ τ : RegTreeGen d (i + 1) → S,
      (∏ v : RegTreeGen d (i + 1), μ {τ v}) =
        ∏ u : RegTreeGen d i, ∏ k : Fin d, μ {τ (regChild u k)} := fun τ ↦ by
    rw [← Fintype.prod_equiv (regChildEquiv d i)
      (fun p : RegTreeGen d i × Fin d ↦ μ {τ (regChild p.1 p.2)})
      (fun v ↦ μ {τ v}) (fun _ ↦ rfl), Fintype.prod_prod_type]
  simp_rw [hprod_split, ← Finset.prod_mul_distrib]
  have hsum_eq :
      (∑ τ : RegTreeGen d (i + 1) → S, ∏ u : RegTreeGen d i,
        (ENNReal.ofReal (A.transition (fun k ↦ τ (regChild u k)) (η u)) *
          ∏ k : Fin d, μ {τ (regChild u k)})) =
      ∑ f : RegTreeGen d i → Fin d → S, ∏ u : RegTreeGen d i,
        (ENNReal.ofReal (A.transition (f u) (η u)) * ∏ k : Fin d, μ {f u k}) :=
    Fintype.sum_equiv (regConfigChildrenEquiv d i S) _ _ fun _ ↦ rfl
  have hprod_sum :
      (∑ f : RegTreeGen d i → Fin d → S, ∏ u : RegTreeGen d i,
        (ENNReal.ofReal (A.transition (f u) (η u)) * ∏ k : Fin d, μ {f u k})) =
      ∏ u : RegTreeGen d i, ∑ a : Fin d → S,
        (ENNReal.ofReal (A.transition a (η u)) * ∏ k : Fin d, μ {a k}) :=
    (Fintype.prod_sum fun (u : RegTreeGen d i) (a : Fin d → S) ↦
      ENNReal.ofReal (A.transition a (η u)) * ∏ k : Fin d, μ {a k}).symm
  rw [hsum_eq, hprod_sum]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton (η u)) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.stepMeasure_singleton, Measure.pi_singleton]

/-- Assigning i.i.d. `bondRootLaw d p q` random states to generation $L_n$ induces root law
`bondRootLaw d p q` under `bondGamePTA`: $\mu_{B_{p,q}}(\nu^{(n)}) = \mu$. -/
theorem bondGamePTA_mixtureRootLaw_bondRootLaw (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    (n : ℕ) :
    (bondGamePTA d p q hpq).mixtureRootLaw n
        (Measure.pi fun _ : RegTreeGen d n ↦ bondRootLaw d p q) =
      bondRootLaw d p q := by
  have := isProbabilityMeasure_bondRootLaw d hpq
  let A := bondGamePTA d p q hpq
  induction n with
  | zero =>
    have h0 : A.rootLaw 0 = fun σ ↦ Measure.dirac (σ (regRoot d)) :=
      funext fun σ ↦ A.rootLaw_zero σ
    rw [ProbTreeAutomaton.mixtureRootLaw_def, h0,
      Measure.bind_dirac_eq_map _ (measurable_pi_apply (regRoot d))]
    exact (measurePreserving_eval (fun _ : RegTreeGen d 0 ↦ bondRootLaw d p q) (regRoot d)).map_eq
  | succ n ih =>
    have hs : A.rootLaw (n + 1) = fun σ ↦ (A.genStepMeasure n σ).bind (A.rootLaw n) :=
      funext fun σ ↦ A.rootLaw_succ_eq_bind n σ
    rw [ProbTreeAutomaton.mixtureRootLaw_def, hs]
    rw [← Measure.bind_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable,
      bind_genStepMeasure_pi_const A n (bondRootLaw d p q), ← bondRootLaw_eq_bind_stepMeasure d hpq]
    exact ih

/-- Forward implication $(\Leftarrow)$ of Theorem 5.2: if `bondGamePTA` is ergodic, then the bond
percolation game on $T_d$ ends in a draw with probability $0$. -/
theorem bondDrawProb_eq_zero_of_isErgodic (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    (hErg : (bondGamePTA d p q hpq).IsErgodic) :
    bondDrawProb (Measure.dirac d) p q = 0 := by
  have := isProbabilityMeasure_bondRootLaw d hpq
  let A := bondGamePTA d p q hpq
  have hle : ∀ n : ℕ, bondDrawProb (Measure.dirac d) p q ≤
      ⨆ (σ : RegTreeGen d n → GameOutcome) (τ : RegTreeGen d n → GameOutcome),
        tvNorm (A.rootLaw n σ) (A.rootLaw n τ) := fun n ↦ by
    let ν : Measure (RegTreeGen d n → GameOutcome) :=
      Measure.pi fun _ : RegTreeGen d n ↦ bondRootLaw d p q
    have hmix : (A.mixtureRootLaw n ν).real {.draw} = bondDrawProb (Measure.dirac d) p q := by
      rw [bondGamePTA_mixtureRootLaw_bondRootLaw d hpq n, bondRootLaw_real_draw d hpq]
    have hconst : (A.rootLaw n (constLoseConfig d n)).real {.draw} = 0 :=
      bondGamePTA_rootLaw_constLose_draw_eq_zero d hpq n
    calc bondDrawProb (Measure.dirac d) p q
        ≤ |(A.mixtureRootLaw n ν).real {.draw} -
            (A.rootLaw n (constLoseConfig d n)).real {.draw}| := by
          rw [hmix, hconst, sub_zero]
          exact le_abs_self _
      _ ≤ tvNorm (A.mixtureRootLaw n ν) (A.rootLaw n (constLoseConfig d n)) :=
          abs_measureReal_sub_le_tvNorm (measurableSet_singleton GameOutcome.draw)
      _ ≤ ⨆ (σ : RegTreeGen d n → GameOutcome) (τ : RegTreeGen d n → GameOutcome),
            tvNorm (A.rootLaw n σ) (A.rootLaw n τ) :=
          A.tvNorm_mixtureRootLaw_le_iSup n ν (constLoseConfig d n)
  have ht := (A.isErgodic_iff_tendsto).mp hErg
  have hle0 : bondDrawProb (Measure.dirac d) p q ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle
  have hnn : 0 ≤ bondDrawProb (Measure.dirac d) p q := by
    rw [bondDrawProb_def]; exact measureReal_nonneg
  exact le_antisymm hle0 hnn

/-! ### 3. Level-by-level coupling and zero draw → ergodicity -/

/-- One-step coupled upward evolution of `GameOutcome` configurations from generation `i + 1` to
generation `i` using the edge labels `ω` at generation `i`. -/
def coupledLayerStep (d i : ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (τ : RegTreeGen d (i + 1) → GameOutcome) : RegTreeGen d i → GameOutcome :=
  fun u ↦ bondStepOutcome (fun k : Fin d ↦ ω (regToUlamHarris u, k.val))
    (fun k : Fin d ↦ τ (regChild u k))

/-- Definitional unfolding of `coupledLayerStep`. -/
theorem coupledLayerStep_def (d i : ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (τ : RegTreeGen d (i + 1) → GameOutcome) :
    coupledLayerStep d i ω τ =
      fun u ↦ bondStepOutcome (fun k : Fin d ↦ ω (regToUlamHarris u, k.val))
        (fun k : Fin d ↦ τ (regChild u k)) := by rfl

/-- Evaluation of `coupledLayerStep`. -/
@[simp, grind =]
theorem coupledLayerStep_apply (d i : ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (τ : RegTreeGen d (i + 1) → GameOutcome) (u : RegTreeGen d i) :
    coupledLayerStep d i ω τ u =
      bondStepOutcome (fun k : Fin d ↦ ω (regToUlamHarris u, k.val))
        (fun k : Fin d ↦ τ (regChild u k)) := by rfl

/-- Coupled generation-$i$ configuration $B_{p,q}(\sigma, \cdot)(\omega)$ obtained by starting from
boundary configuration $\sigma$ on $L_n$ and applying `coupledLayerStep` iteratively down to
generation $i \le n$. -/
def coupledGenConfig (d : ℕ) (ω : List ℕ × ℕ → PercolationLabel) :
    ∀ (n : ℕ), (RegTreeGen d n → GameOutcome) → ∀ (i : ℕ), i ≤ n →
      (RegTreeGen d i → GameOutcome)
  | 0, σ, _, hi => fun u ↦ σ ⟨u.1, u.2.trans (Nat.le_zero.mp hi)⟩
  | n + 1, σ, i, hi =>
      if h : i = n + 1 then
        fun u ↦ σ ⟨u.1, u.2.trans h⟩
      else
        coupledGenConfig d ω n (coupledLayerStep d n ω σ) i
          (Nat.le_of_lt_succ (lt_of_le_of_ne hi h))

/-- At generation $i = n$, `coupledGenConfig` returns the boundary configuration $\sigma$. -/
@[simp, grind =]
theorem coupledGenConfig_self (d : ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ)
    (σ : RegTreeGen d n → GameOutcome) :
    coupledGenConfig d ω n σ n le_rfl = σ := by
  cases n <;> simp [coupledGenConfig]

/-- Peeling off the bottom layer $n + 1 \to n$ in `coupledGenConfig`. -/
theorem coupledGenConfig_succ (d : ℕ) (ω : List ℕ × ℕ → PercolationLabel) (n : ℕ)
    (σ : RegTreeGen d (n + 1) → GameOutcome) {i : ℕ} (hi : i ≤ n) :
    coupledGenConfig d ω (n + 1) σ i (Nat.le_succ_of_le hi) =
      coupledGenConfig d ω n (coupledLayerStep d n ω σ) i hi := by
  have hne : i ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hi)
  simp [coupledGenConfig, hne]

/-- One-step downward recurrence for `coupledGenConfig` from generation $i + 1$ to $i$. -/
theorem coupledGenConfig_step (d : ℕ) (ω : List ℕ × ℕ → PercolationLabel) {n i : ℕ}
    (σ : RegTreeGen d n → GameOutcome) (hi : i < n) :
    coupledGenConfig d ω n σ i hi.le =
      coupledLayerStep d i ω (coupledGenConfig d ω n σ (i + 1) hi) := by
  induction n generalizing i with
  | zero => cases hi
  | succ n ih =>
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
    rw [coupledGenConfig_succ d ω n σ hi_le]
    by_cases hin : i = n
    · subst hin
      rw [coupledGenConfig_self, coupledGenConfig_self]
    · have hi' : i < n := lt_of_le_of_ne hi_le hin
      rw [coupledGenConfig_succ d ω n σ hi', ih (coupledLayerStep d n ω σ) hi']

/-- Coupled root outcome $B_{p,q}(\sigma, \phi)(\omega)$ obtained from boundary configuration
$\sigma$ on $L_n$. -/
def coupledRoot (d n : ℕ) (σ : RegTreeGen d n → GameOutcome)
    (ω : List ℕ × ℕ → PercolationLabel) : GameOutcome :=
  coupledGenConfig d ω n σ 0 (Nat.zero_le n) (regRoot d)

/-- Definitional unfolding of `coupledRoot`. -/
theorem coupledRoot_def (d n : ℕ) (σ : RegTreeGen d n → GameOutcome)
    (ω : List ℕ × ℕ → PercolationLabel) :
    coupledRoot d n σ ω = coupledGenConfig d ω n σ 0 (Nat.zero_le n) (regRoot d) := by rfl

private lemma measurable_coupledLayerStep (d i : ℕ) (σ : RegTreeGen d (i + 1) → GameOutcome) :
    Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦ coupledLayerStep d i ω σ := by
  refine measurable_pi_iff.mpr fun u ↦ ?_
  have he : Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦
      fun k : Fin d ↦ ω (regToUlamHarris u, k.val) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (regToUlamHarris u, k.val)
  exact (measurable_of_countable (fun e ↦ bondStepOutcome e fun k ↦ σ (regChild u k))).comp he

private lemma measurable_coupledGenConfig (d n : ℕ) (σ : RegTreeGen d n → GameOutcome)
    (i : ℕ) (hi : i ≤ n) :
    Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦ coupledGenConfig d ω n σ i hi := by
  induction n generalizing i with
  | zero => simp [coupledGenConfig]
  | succ n ih =>
    by_cases h : i = n + 1
    · subst h; simp only [coupledGenConfig_self]; exact measurable_const
    · have hi' : i ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hi h)
      rw [show (fun ω ↦ coupledGenConfig d ω (n + 1) σ i hi) =
          fun ω ↦ coupledGenConfig d ω n (coupledLayerStep d n ω σ) i hi' from
        funext fun ω ↦ coupledGenConfig_succ d ω n σ hi']
      have hpair : Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦
          (ω, coupledLayerStep d n ω σ) :=
        measurable_id.prodMk (measurable_coupledLayerStep d n σ)
      have hun : Measurable fun p : (List ℕ × ℕ → PercolationLabel) ×
          (RegTreeGen d n → GameOutcome) ↦ coupledGenConfig d p.1 n p.2 i hi' :=
        measurable_from_prod_countable_left fun τ ↦ ih τ i hi'
      exact hun.comp hpair

private lemma coupledGenConfig_congr_lt (d : ℕ) {ω₁ ω₂ : List ℕ × ℕ → PercolationLabel}
    (n : ℕ) (σ : RegTreeGen d n → GameOutcome) (i : ℕ) (hi : i ≤ n)
    (h : ∀ e : List ℕ × ℕ, e.1.length < n → ω₁ e = ω₂ e) :
    coupledGenConfig d ω₁ n σ i hi = coupledGenConfig d ω₂ n σ i hi := by
  induction n generalizing i with
  | zero => simp [coupledGenConfig]
  | succ n ih =>
    by_cases hni : i = n + 1
    · subst hni; simp
    · have hi' : i ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hi hni)
      rw [coupledGenConfig_succ d ω₁ n σ hi', coupledGenConfig_succ d ω₂ n σ hi']
      have hlayer : coupledLayerStep d n ω₁ σ = coupledLayerStep d n ω₂ σ := by
        ext u
        simp only [coupledLayerStep_apply]
        congr 1
        ext k
        exact h (regToUlamHarris u, k.val) (by simp)
      rw [hlayer]
      exact ih (coupledLayerStep d n ω₂ σ) i hi' fun e he ↦ h e (Nat.lt_succ_of_lt he)

private def edgeLevelEquiv (n : ℕ) :
    {e : List ℕ × ℕ // e.1.length = n} ⊕ {e : List ℕ × ℕ // e.1.length ≠ n} ≃ List ℕ × ℕ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun e := if h : e.1.length = n then .inl ⟨e, h⟩ else .inr ⟨e, h⟩
  left_inv := by rintro (⟨e, h⟩ | ⟨e, h⟩) <;> simp [h]
  right_inv e := by by_cases h : e.1.length = n <;> simp [h]

private lemma map_coupledLayerStep {d n : ℕ} {p q : ℝ} (hpq : MemGameParams p q)
    (σ : RegTreeGen d (n + 1) → GameOutcome) :
    (Measure.infinitePi fun _ : {e : List ℕ × ℕ // e.1.length = n} ↦ labelMeasure p q).map
        (fun ω₁ ↦ coupledLayerStep d n
          (fun e ↦ if h : e.1.length = n then ω₁ ⟨e, h⟩ else .safe) σ) =
      (bondGamePTA d p q hpq).genStepMeasure n σ := by
  have := hpq.isProbabilityMeasure_labelMeasure
  let P_n := Measure.infinitePi fun _ : {e : List ℕ × ℕ // e.1.length = n} ↦ labelMeasure p q
  let inj : RegTreeGen d n × Fin d → {e : List ℕ × ℕ // e.1.length = n} :=
    fun p ↦ ⟨(regToUlamHarris p.1, p.2.val), by simp⟩
  have hinj : Function.Injective inj := by
    rintro ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
    exact Prod.ext (regToUlamHarris_injective d n h1) (Fin.ext h2)
  have hm_inj : Measurable fun (ω₁ : {e : List ℕ × ℕ // e.1.length = n} → PercolationLabel)
      (p : RegTreeGen d n × Fin d) ↦ ω₁ (inj p) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hmap_inj : P_n.map (fun ω₁ p ↦ ω₁ (inj p)) =
      Measure.infinitePi fun _ : RegTreeGen d n × Fin d ↦ labelMeasure p q :=
    Measure.map_infinitePi_infinitePi_of_inj hinj
  have hm_curry : Measurable (MeasurableEquiv.curry (RegTreeGen d n) (Fin d) PercolationLabel) :=
    (MeasurableEquiv.curry _ _ _).measurable
  let toGrid : ({e : List ℕ × ℕ // e.1.length = n} → PercolationLabel) →
      RegTreeGen d n → Fin d → PercolationLabel :=
    fun ω₁ u k ↦ ω₁ (inj (u, k))
  have hm_toGrid : Measurable toGrid :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (inj (u, k))
  have htoGrid_eq : toGrid =
      (MeasurableEquiv.curry (RegTreeGen d n) (Fin d) PercolationLabel) ∘
        (fun ω₁ p ↦ ω₁ (inj p)) := rfl
  have hmap_curry :
      P_n.map toGrid =
        Measure.pi fun _ : RegTreeGen d n ↦ Measure.pi fun _ : Fin d ↦ labelMeasure p q := by
    have hpi_inner :
        (fun (_ : RegTreeGen d n) ↦ Measure.infinitePi fun _ : Fin d ↦ labelMeasure p q) =
          fun _ ↦ Measure.pi fun _ : Fin d ↦ labelMeasure p q :=
      funext fun _ ↦ Measure.infinitePi_eq_pi (fun _ : Fin d ↦ labelMeasure p q)
    rw [htoGrid_eq, ← Measure.map_map hm_curry hm_inj, hmap_inj,
      Measure.infinitePi_map_curry (μ := fun (_ : RegTreeGen d n) (_ : Fin d) ↦ labelMeasure p q),
      Measure.infinitePi_eq_pi, hpi_inner]
  let φ : (RegTreeGen d n → Fin d → PercolationLabel) → (RegTreeGen d n → GameOutcome) :=
    fun g u ↦ bondStepOutcome (g u) (fun k ↦ σ (regChild u k))
  have hm_φ : Measurable φ :=
    measurable_pi_iff.mpr fun u ↦
      (measurable_of_countable (fun e ↦ bondStepOutcome e fun k ↦ σ (regChild u k))).comp
        (measurable_pi_apply u)
  have hcomp :
      (fun ω₁ : {e : List ℕ × ℕ // e.1.length = n} → PercolationLabel ↦
        coupledLayerStep d n (fun e ↦ if h : e.1.length = n then ω₁ ⟨e, h⟩ else .safe) σ) =
      φ ∘ toGrid := by
    ext ω₁ u
    simp [coupledLayerStep_apply, φ, toGrid, inj]
  have hm_pi : Measure.pi (fun _ : RegTreeGen d n ↦ Measure.pi fun _ : Fin d ↦ labelMeasure p q) =
      Measure.infinitePi fun _ : RegTreeGen d n ↦ Measure.pi fun _ : Fin d ↦ labelMeasure p q :=
    (Measure.infinitePi_eq_pi
      (fun _ : RegTreeGen d n ↦ Measure.pi fun _ : Fin d ↦ labelMeasure p q)).symm
  have hstep_fn :
      (fun u : RegTreeGen d n ↦
        (Measure.pi fun _ : Fin d ↦ labelMeasure p q).map
          fun e ↦ bondStepOutcome e fun k ↦ σ (regChild u k)) =
        fun u ↦ (bondGamePTA d p q hpq).stepMeasure fun k ↦ σ (regChild u k) :=
    funext fun u ↦ map_bondStepOutcome_eq_stepMeasure hpq fun k ↦ σ (regChild u k)
  rw [hcomp, ← Measure.map_map hm_φ hm_toGrid, hmap_curry, hm_pi,
    Measure.infinitePi_map_pi
      (μ := fun _ : RegTreeGen d n ↦ Measure.pi fun _ : Fin d ↦ labelMeasure p q)
      (hf := fun u ↦ measurable_of_countable (fun e ↦ bondStepOutcome e fun k ↦ σ (regChild u k))),
    Measure.infinitePi_eq_pi, ProbTreeAutomaton.genStepMeasure_def, hstep_fn]

/-- Law of `coupledGenConfig` under `regEdgeMeasure` equals
`(bondGamePTA d p q hpq).genConfigLaw`. -/
theorem map_coupledGenConfig_eq_genConfigLaw (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    (n : ℕ) (σ : RegTreeGen d n → GameOutcome) (i : ℕ) (hi : i ≤ n) :
    (regEdgeMeasure p q).map (fun ω ↦ coupledGenConfig d ω n σ i hi) =
      (bondGamePTA d p q hpq).genConfigLaw n σ i hi := by
  have := hpq.isProbabilityMeasure_labelMeasure
  have := isProbabilityMeasure_regEdgeMeasure hpq
  let A := bondGamePTA d p q hpq
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp [coupledGenConfig_self]
  | succ n ih =>
    by_cases h : i = n + 1
    · subst h
      simp [coupledGenConfig_self]
    · have hi' : i ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hi h)
      rw [A.genConfigLaw_succ_eq_bind n σ hi']
      let P := regEdgeMeasure p q
      let P_n := Measure.infinitePi fun _ : {e : List ℕ × ℕ // e.1.length = n} ↦ labelMeasure p q
      let P_o := Measure.infinitePi fun _ : {e : List ℕ × ℕ // e.1.length ≠ n} ↦ labelMeasure p q
      let fromS : ({e : List ℕ × ℕ // e.1.length = n} → PercolationLabel) ×
          ({e : List ℕ × ℕ // e.1.length ≠ n} → PercolationLabel) →
          (List ℕ × ℕ → PercolationLabel) :=
        fun q e ↦ Sum.elim q.1 q.2 ((edgeLevelEquiv n).symm e)
      have hfromS := measurePreserving_infinitePi_sumEquiv_from (labelMeasure p q)
        (edgeLevelEquiv n)
      have hfromS_map : (P_n.prod P_o).map fromS = P := hfromS.map_eq
      let τ : ({e : List ℕ × ℕ // e.1.length = n} → PercolationLabel) →
          (RegTreeGen d n → GameOutcome) :=
        fun ω₁ ↦ coupledLayerStep d n
          (fun e ↦ if h : e.1.length = n then ω₁ ⟨e, h⟩ else .safe) σ
      let F : ({e : List ℕ × ℕ // e.1.length ≠ n} → PercolationLabel) →
          (RegTreeGen d n → GameOutcome) → (RegTreeGen d i → GameOutcome) :=
        fun ω₂ t ↦ coupledGenConfig d (fromS (fun _ ↦ .safe, ω₂)) n t i hi'
      have hcongr_eq : ∀ q : ({e : List ℕ × ℕ // e.1.length = n} → PercolationLabel) ×
          ({e : List ℕ × ℕ // e.1.length ≠ n} → PercolationLabel),
          coupledGenConfig d (fromS q) (n + 1) σ i hi = F q.2 (τ q.1) := fun ⟨ω₁, ω₂⟩ ↦ by
        rw [coupledGenConfig_succ d (fromS (ω₁, ω₂)) n σ hi']
        have hstep_eq : coupledLayerStep d n (fromS (ω₁, ω₂)) σ = τ ω₁ := by
          ext u
          simp only [coupledLayerStep_apply, τ, fromS, edgeLevelEquiv]
          congr 1
          ext k
          have hlen : (regToUlamHarris u, k.val).1.length = n := by simp
          simp [hlen]
        rw [hstep_eq]
        refine coupledGenConfig_congr_lt d n (τ ω₁) i hi' fun e he ↦ ?_
        have hne : e.1.length ≠ n := Nat.ne_of_lt he
        simp [fromS, edgeLevelEquiv, hne]
      have hm_τ : Measurable τ :=
        measurable_pi_iff.mpr fun u ↦
          (measurable_of_countable (fun g ↦ bondStepOutcome g fun k ↦ σ (regChild u k))).comp
            (measurable_pi_iff.mpr fun k ↦ by
              have hlen : (regToUlamHarris u, k.val).1.length = n := by simp
              simpa [hlen] using measurable_pi_apply
                (⟨(regToUlamHarris u, k.val), hlen⟩ : {e : List ℕ × ℕ // e.1.length = n}))
      have hm_F : ∀ t : RegTreeGen d n → GameOutcome, Measurable fun ω₂ ↦ F ω₂ t := fun t ↦
        (measurable_coupledGenConfig d n t i hi').comp
          (hfromS.measurable.comp (measurable_const.prodMk measurable_id))
      have hm_un : Measurable fun p : ({e : List ℕ × ℕ // e.1.length ≠ n} → PercolationLabel) ×
          (RegTreeGen d n → GameOutcome) ↦ F p.1 p.2 :=
        measurable_from_prod_countable_left hm_F
      have hm_prod : Measurable fun q :
          ({e : List ℕ × ℕ // e.1.length = n} → PercolationLabel) ×
          ({e : List ℕ × ℕ // e.1.length ≠ n} → PercolationLabel) ↦ F q.2 (τ q.1) :=
        hm_un.comp (measurable_snd.prodMk (hm_τ.comp measurable_fst))
      have hprob_lhs : IsProbabilityMeasure (P.map fun ω ↦ coupledGenConfig d ω (n + 1) σ i hi) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_coupledGenConfig d (n + 1) σ i hi).aemeasurable).mpr inferInstance
      have hprob_rhs : IsProbabilityMeasure ((A.genStepMeasure n σ).bind
          fun t ↦ A.genConfigLaw n t i hi') := ⟨by
        rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
      refine Measure.ext_of_singleton fun η ↦ ?_
      change (P.map fun ω ↦ coupledGenConfig d ω (n + 1) σ i hi) {η} =
        ((A.genStepMeasure n σ).bind fun t ↦ A.genConfigLaw n t i hi') {η}
      rw [← hfromS_map, Measure.map_map (measurable_coupledGenConfig d (n + 1) σ i hi)
        hfromS.measurable]
      have hcomp_eq : (fun ω ↦ coupledGenConfig d ω (n + 1) σ i hi) ∘ fromS =
          fun q ↦ F q.2 (τ q.1) := funext hcongr_eq
      rw [hcomp_eq, Measure.map_apply hm_prod (measurableSet_singleton η),
        Measure.prod_apply (hm_prod (measurableSet_singleton η))]
      have hslice : ∀ t : RegTreeGen d n → GameOutcome,
          P_o {ω₂ | F ω₂ t = η} = (A.genConfigLaw n t i hi') {η} := fun t ↦ by
        have hslice_eq : P_o {ω₂ | F ω₂ t = η} =
            (P_n.prod P_o) (((fun ω ↦ coupledGenConfig d ω n t i hi') ∘ fromS) ⁻¹' {η}) := by
          have hs_eq : ((fun ω ↦ coupledGenConfig d ω n t i hi') ∘ fromS) ⁻¹' {η} =
              Set.univ ×ˢ {ω₂ | F ω₂ t = η} := by
            ext ⟨ω₁, ω₂⟩
            simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_prod, mem_univ,
              true_and, mem_ofPred_eq, F]
            rw [coupledGenConfig_congr_lt d n t i hi' fun e he ↦ ?_]
            have hne : e.1.length ≠ n := Nat.ne_of_lt he
            simp [fromS, edgeLevelEquiv, hne]
          rw [hs_eq, Measure.prod_prod, measure_univ, one_mul]
        rw [hslice_eq, ← Measure.map_apply ((measurable_coupledGenConfig d n t i hi').comp
            hfromS.measurable) (measurableSet_singleton η),
          ← Measure.map_map (measurable_coupledGenConfig d n t i hi') hfromS.measurable,
          hfromS_map, ih t i hi']
      have hpre_eq : ∀ ω₁, Prod.mk ω₁ ⁻¹' ((fun q ↦ F q.2 (τ q.1)) ⁻¹' {η}) =
          {ω₂ | F ω₂ (τ ω₁) = η} := fun _ ↦ rfl
      simp_rw [hpre_eq, hslice]
      rw [← MeasureTheory.lintegral_map (f := fun t : RegTreeGen d n → GameOutcome ↦
            (A.genConfigLaw n t i hi') {η})
          (measurable_of_countable _) hm_τ (μ := P_n),
        map_coupledLayerStep hpq σ,
        Measure.bind_apply (measurableSet_singleton η) (measurable_of_countable _).aemeasurable]

/-- Pushing `regEdgeMeasure p q` through `coupledRoot d n σ` yields `(bondGamePTA d p q hpq).rootLaw
n σ`. -/
theorem map_coupledRoot_eq_rootLaw (d n : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    (σ : RegTreeGen d n → GameOutcome) :
    (regEdgeMeasure p q).map (coupledRoot d n σ) = (bondGamePTA d p q hpq).rootLaw n σ := by
  have hm : Measurable fun τ : RegTreeGen d 0 → GameOutcome ↦ τ (regRoot d) :=
    measurable_pi_apply _
  rw [show coupledRoot d n σ = (fun τ : RegTreeGen d 0 → GameOutcome ↦ τ (regRoot d)) ∘
      fun ω ↦ coupledGenConfig d ω n σ 0 (Nat.zero_le n) from rfl,
    ← Measure.map_map hm (measurable_coupledGenConfig d n σ 0 (Nat.zero_le n)),
    map_coupledGenConfig_eq_genConfigLaw d hpq n σ 0 (Nat.zero_le n),
    ProbTreeAutomaton.rootLaw_def, ProbTreeAutomaton.nodeLaw_eq_map_genConfigLaw]

private lemma coupledGenConfig_eq_of_bondWinBy_LoseBy (d : ℕ) (ω : List ℕ × ℕ → PercolationLabel)
    (n : ℕ) (σ : RegTreeGen d n → GameOutcome) :
    ∀ (k i : ℕ) (hik : i + k ≤ n) (u : RegTreeGen d i),
      (regToUlamHarris u ∈ bondWinBy (regDegSeq d) ω k →
        coupledGenConfig d ω n σ i (by omega) u = .win) ∧
      (regToUlamHarris u ∈ bondLoseBy (regDegSeq d) ω k →
        coupledGenConfig d ω n σ i (by omega) u = .lose) := by
  intro k
  induction k with
  | zero =>
    intro i hik u
    simp [bondWinBy_zero, bondLoseBy_zero]
  | succ k ih =>
    intro i hik u
    have hi_lt : i < n := by omega
    refine ⟨fun hw ↦ ?_, fun hl ↦ ?_⟩
    · rw [coupledGenConfig_step d ω σ hi_lt, coupledLayerStep_apply, bondStepOutcome]
      rcases mem_bondWinBy_succ_iff.mp hw with ⟨j, htar⟩ | ⟨j, hsafe, hl_sub⟩
      · have hj : j.val < d := by simpa using j.isLt
        have hcond : (∃ m : Fin d, ω (regToUlamHarris u, m.val) = .target) ∨
            (∃ m : Fin d, ω (regToUlamHarris u, m.val) = .safe ∧
              coupledGenConfig d ω n σ (i + 1) hi_lt (regChild u m) = .lose) :=
          Or.inl ⟨⟨j.val, hj⟩, htar⟩
        simp [hcond]
      · have hj : j.val < d := by simpa using j.isLt
        have hl_eq : coupledGenConfig d ω n σ (i + 1) hi_lt (regChild u ⟨j.val, hj⟩) = .lose := by
          refine (ih (i + 1) (by omega) (regChild u ⟨j.val, hj⟩)).2 ?_
          simpa [regToUlamHarris_regChild] using hl_sub
        have hcond : (∃ m : Fin d, ω (regToUlamHarris u, m.val) = .target) ∨
            (∃ m : Fin d, ω (regToUlamHarris u, m.val) = .safe ∧
              coupledGenConfig d ω n σ (i + 1) hi_lt (regChild u m) = .lose) :=
          Or.inr ⟨⟨j.val, hj⟩, hsafe, hl_eq⟩
        simp [hcond]
    · rw [coupledGenConfig_step d ω σ hi_lt, coupledLayerStep_apply, bondStepOutcome]
      obtain ⟨hnt, hsw⟩ := mem_bondLoseBy_succ_iff.mp hl
      have hnot1 : ¬ ((∃ m : Fin d, ω (regToUlamHarris u, m.val) = .target) ∨
          (∃ m : Fin d, ω (regToUlamHarris u, m.val) = .safe ∧
            coupledGenConfig d ω n σ (i + 1) hi_lt (regChild u m) = .lose)) := by
        rintro (⟨m, htar⟩ | ⟨m, hsafe, hml⟩)
        · exact hnt ⟨m.val, m.isLt⟩ htar
        · have hw_sub : regToUlamHarris (regChild u m) ∈ bondWinBy (regDegSeq d) ω k := by
            rw [regToUlamHarris_regChild]
            exact hsw ⟨m.val, m.isLt⟩ hsafe
          have hwin_eq := (ih (i + 1) (by omega) (regChild u m)).1 hw_sub
          rw [hwin_eq] at hml
          cases hml
      have hnot2 : ¬ ∃ m : Fin d, ω (regToUlamHarris u, m.val) = .safe ∧
          coupledGenConfig d ω n σ (i + 1) hi_lt (regChild u m) = .draw := by
        rintro ⟨m, hsafe, hmd⟩
        have hw_sub : regToUlamHarris (regChild u m) ∈ bondWinBy (regDegSeq d) ω k := by
          rw [regToUlamHarris_regChild]
          exact hsw ⟨m.val, m.isLt⟩ hsafe
        have hwin_eq := (ih (i + 1) (by omega) (regChild u m)).1 hw_sub
        rw [hwin_eq] at hmd
        cases hmd
      simp only [hnot1, hnot2, ↓reduceIte]

/-- If the root game finishes within `n` rounds (`[] ∉ bondDrawBy (regDegSeq d) ω n`), then the
coupled automaton output `coupledRoot d n σ ω` agrees with `bondOutcomeAt (regDegSeq d) ω []` for
every boundary configuration $\sigma$. -/
theorem coupledRoot_eq_bondOutcomeAt_of_not_mem_bondDrawBy (d n : ℕ)
    (σ : RegTreeGen d n → GameOutcome) {ω : List ℕ × ℕ → PercolationLabel}
    (hnot : [] ∉ bondDrawBy (regDegSeq d) ω n) :
    coupledRoot d n σ ω = bondOutcomeAt (regDegSeq d) ω [] := by
  have hor : [] ∈ bondWinBy (regDegSeq d) ω n ∨ [] ∈ bondLoseBy (regDegSeq d) ω n := by
    by_contra h
    exact hnot (mem_bondDrawBy_iff.mpr (not_or.mp h))
  rcases hor with hw | hl
  · have hcr : coupledRoot d n σ ω = .win := by
      rw [coupledRoot_def]
      refine (coupledGenConfig_eq_of_bondWinBy_LoseBy d ω n σ n 0 (by omega) (regRoot d)).1 ?_
      simpa using hw
    have hbo : bondOutcomeAt (regDegSeq d) ω [] = .win :=
      bondOutcomeAt_eq_win_iff.mpr (bondWinBy_subset_bondWin _ _ n hw)
    rw [hcr, hbo]
  · have hcr : coupledRoot d n σ ω = .lose := by
      rw [coupledRoot_def]
      refine (coupledGenConfig_eq_of_bondWinBy_LoseBy d ω n σ n 0 (by omega) (regRoot d)).2 ?_
      simpa using hl
    have hbo : bondOutcomeAt (regDegSeq d) ω [] = .lose :=
      bondOutcomeAt_eq_lose_iff.mpr (bondLoseBy_subset_bondLose _ _ n hl)
    rw [hcr, hbo]

/-- Reverse implication $(\Rightarrow)$ of Theorem 5.2: if the bond percolation game on $T_d$
results in a draw with probability $0$, then `bondGamePTA` is ergodic. -/
theorem isErgodic_of_bondDrawProb_eq_zero (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb (Measure.dirac d) p q = 0) :
    (bondGamePTA d p q hpq).IsErgodic := by
  have := isProbabilityMeasure_regEdgeMeasure hpq
  have := isProbabilityMeasure_bondRootLaw d hpq
  let P := regEdgeMeasure p q
  let A := bondGamePTA d p q hpq
  have hsup_le : ∀ n : ℕ,
      (⨆ (σ : RegTreeGen d n → GameOutcome) (τ : RegTreeGen d n → GameOutcome),
        tvNorm (A.rootLaw n σ) (A.rootLaw n τ)) ≤
      2 * P.real {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n} := by
    intro n
    have hpair : ∀ σ τ : RegTreeGen d n → GameOutcome,
        tvNorm (A.rootLaw n σ) (A.rootLaw n τ) ≤
          2 * P.real {ω | [] ∈ bondDrawBy (regDegSeq d) ω n} := fun σ τ ↦ by
      have hmσ : Measurable (coupledRoot d n σ) :=
        (measurable_pi_apply (regRoot d)).comp (measurable_coupledGenConfig d n σ 0 (Nat.zero_le n))
      have hmτ : Measurable (coupledRoot d n τ) :=
        (measurable_pi_apply (regRoot d)).comp (measurable_coupledGenConfig d n τ 0 (Nat.zero_le n))
      have hm0 : Measurable fun ω : List ℕ × ℕ → PercolationLabel ↦
          bondOutcomeAt (regDegSeq d) ω [] := measurable_bondOutcomeAt _ _
      have h1 : tvNorm (A.rootLaw n σ) (bondRootLaw d p q) ≤
          P.real {ω | [] ∈ bondDrawBy (regDegSeq d) ω n} := by
        rw [← map_coupledRoot_eq_rootLaw d n hpq σ, bondRootLaw_def]
        refine (tvNorm_map_le_measureReal_ne hmσ hm0).trans (measureReal_mono (fun ω hne ↦ ?_)
          (measure_ne_top _ _))
        by_contra hnot
        exact hne (coupledRoot_eq_bondOutcomeAt_of_not_mem_bondDrawBy d n σ hnot)
      have h2 : tvNorm (bondRootLaw d p q) (A.rootLaw n τ) ≤
          P.real {ω | [] ∈ bondDrawBy (regDegSeq d) ω n} := by
        rw [tvNorm_comm, ← map_coupledRoot_eq_rootLaw d n hpq τ, bondRootLaw_def]
        refine (tvNorm_map_le_measureReal_ne hmτ hm0).trans (measureReal_mono (fun ω hne ↦ ?_)
          (measure_ne_top _ _))
        by_contra hnot
        exact hne (coupledRoot_eq_bondOutcomeAt_of_not_mem_bondDrawBy d n τ hnot)
      calc tvNorm (A.rootLaw n σ) (A.rootLaw n τ)
          ≤ tvNorm (A.rootLaw n σ) (bondRootLaw d p q) +
              tvNorm (bondRootLaw d p q) (A.rootLaw n τ) :=
            tvNorm_triangle (A.rootLaw n σ) (bondRootLaw d p q) (A.rootLaw n τ)
        _ ≤ P.real {ω | [] ∈ bondDrawBy (regDegSeq d) ω n} +
              P.real {ω | [] ∈ bondDrawBy (regDegSeq d) ω n} := add_le_add h1 h2
        _ = 2 * P.real {ω | [] ∈ bondDrawBy (regDegSeq d) ω n} := by ring
    exact ciSup_le fun σ ↦ ciSup_le fun τ ↦ hpair σ τ
  have hm_drawBy : ∀ n : ℕ, MeasurableSet
      {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n} := fun n ↦
    (measurableSet_bondDrawBy [] n).preimage (measurable_pair_regDegSeq d)
  have hanti : Antitone fun n ↦
      {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n} :=
    fun _ _ hmn _ h ↦ bondDrawBy_anti hmn h
  have hinter : (⋂ n : ℕ, {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n}) =
      {ω | [] ∈ bondDraw (regDegSeq d) ω} := by
    ext ω; simp [← iInter_bondDrawBy_eq_bondDraw]
  have ht_enn : Filter.Tendsto (fun n ↦
      P {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n})
      Filter.atTop (𝓝 (P {ω | [] ∈ bondDraw (regDegSeq d) ω})) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hm_drawBy n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hP_draw : P.real {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDraw (regDegSeq d) ω} =
      0 := by
    rw [← hdraw, bondDrawProb_def, ← (measurePreserving_regEdge d hpq).map_eq, Measure.real,
      Measure.real, Measure.map_apply (measurable_pair_regDegSeq d) (measurableSet_bondDraw [])]
    rfl
  have hcont : ContinuousAt ENNReal.toReal (P {ω | [] ∈ bondDraw (regDegSeq d) ω}) :=
    ENNReal.continuousAt_toReal (measure_ne_top _ _)
  have ht_real : Filter.Tendsto (fun n ↦
      2 * P.real {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n})
      Filter.atTop (𝓝 0) := by
    have hlim_raw : Filter.Tendsto (fun n ↦
        (P {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n}).toReal)
        Filter.atTop (𝓝 (P {ω | [] ∈ bondDraw (regDegSeq d) ω}).toReal) :=
      hcont.tendsto.comp ht_enn
    have hlim : Filter.Tendsto (fun n ↦
        P.real {ω : List ℕ × ℕ → PercolationLabel | [] ∈ bondDrawBy (regDegSeq d) ω n})
        Filter.atTop (𝓝 0) := by
      simpa only [Measure.real] using hP_draw ▸ hlim_raw
    simpa using hlim.const_mul (2 : ℝ)
  have ht_sup : Filter.Tendsto (fun n : ℕ ↦
      ⨆ (σ : RegTreeGen d n → GameOutcome) (τ : RegTreeGen d n → GameOutcome),
        tvNorm (A.rootLaw n σ) (A.rootLaw n τ)) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_real
      (fun n ↦ A.iSup_tvNorm_rootLaw_nonneg n) hsup_le
  exact (A.isErgodic_iff_tendsto).mpr ht_sup

/-! ### 4. Main theorems (Theorem 5.2, regular-tree criterion, and $T_2$ benchmarks) -/

/-- **Theorem 5.2** (`thm:draw_ergodicity_bond`): in the bond percolation game on the rooted
$d$-regular tree $T_d$, the probability of a draw is $0$ if and only if the probabilistic tree
automaton $B_{p,q}$ is ergodic. -/
theorem bondDrawProb_eq_zero_iff_isErgodic (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q) :
    bondDrawProb (Measure.dirac d) p q = 0 ↔ (bondGamePTA d p q hpq).IsErgodic :=
  ⟨isErgodic_of_bondDrawProb_eq_zero d hpq, bondDrawProb_eq_zero_of_isErgodic d hpq⟩

/-- Sharp ergodicity phase transition for the bond percolation PTA $B_{p,q}$ on $T_d$ ($d \ge 2$):
$B_{p,q}$ is ergodic if and only if $(1 - p - q)(1 - q)^{d - 1} \le \frac{(d + 1)^{d - 1}}{d^d}$. -/
theorem bondGamePTA_isErgodic_iff (d : ℕ) (hd : 2 ≤ d) {p q : ℝ} (hpq : MemGameParams p q) :
    (bondGamePTA d p q hpq).IsErgodic ↔
      (1 - p - q) * (1 - q) ^ (d - 1) ≤ (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d :=
  (bondDrawProb_eq_zero_iff_isErgodic d hpq).symm.trans (regular_bondDrawProb_eq_zero_iff d hd hpq)

/-- For degenerate branching degrees $d \le 1$, the bond percolation PTA $B_{p,q}$ is always
ergodic for every admissible parameter pair $(p, q)$. -/
theorem bondGamePTA_isErgodic_of_le_one {d : ℕ} (hd : d ≤ 1) {p q : ℝ}
    (hpq : MemGameParams p q) : (bondGamePTA d p q hpq).IsErgodic :=
  (bondDrawProb_eq_zero_iff_isErgodic d hpq).mp (regular_bondDrawProb_eq_zero_of_le_one hd hpq)

/-- On the binary tree $T_2$, the automaton $B_{1/2, 1/4}$ is ergodic. -/
theorem binaryTree_bondGamePTA_isErgodic_example :
    (bondGamePTA 2 (1 / 2) (1 / 4) (by norm_num [memGameParams_iff])).IsErgodic :=
  (bondDrawProb_eq_zero_iff_isErgodic 2 (by norm_num [memGameParams_iff])).mp
    binaryTree_bondDrawProb_zero_example

/-- On the binary tree $T_2$, the automaton $B_{1/8, 0}$ is not ergodic. -/
theorem binaryTree_bondGamePTA_not_isErgodic_example :
    ¬ (bondGamePTA 2 (1 / 8) 0 (by norm_num [memGameParams_iff])).IsErgodic := by
  intro hErg
  have h0 : bondDrawProb (Measure.dirac 2) (1 / 8) 0 = 0 :=
    (bondDrawProb_eq_zero_iff_isErgodic 2 (by norm_num [memGameParams_iff])).mpr hErg
  exact binaryTree_bondDrawProb_pos_example.ne' h0

end Papers.arxiv_2303_11402
