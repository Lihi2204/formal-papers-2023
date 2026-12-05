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

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2303_11402.SiteGame
public import TauCeti.Probability.GeneratingFunction

/-!
# Galton–Watson Percolation Probability Spaces, Measurability, and Root Probabilities

This module formalizes the Galton–Watson product probability spaces for the bond and site
percolation games, measurability of finite- and infinite-horizon winning/losing/draw events,
root outcome probabilities, the generating-function recurrence map `gwGameMap`, and the
probabilistic compactness limits (Lemma 2.1 and its site-game analogue), in Lean under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11402.bondGameMeasure`, `Papers.arxiv_2303_11402.siteGameMeasure`:
  joint Galton–Watson tree and i.i.d. label product probability spaces.
- `Papers.arxiv_2303_11402.measurableSet_bondWinBy`,
  `Papers.arxiv_2303_11402.measurableSet_bondLoseBy`,
  `Papers.arxiv_2303_11402.measurableSet_bondWin`,
  `Papers.arxiv_2303_11402.measurableSet_bondLose`,
  `Papers.arxiv_2303_11402.measurableSet_bondDraw`,
  `Papers.arxiv_2303_11402.measurableSet_siteWinBy`,
  `Papers.arxiv_2303_11402.measurableSet_siteLoseBy`,
  `Papers.arxiv_2303_11402.measurableSet_siteWin`,
  `Papers.arxiv_2303_11402.measurableSet_siteLose`,
  `Papers.arxiv_2303_11402.measurableSet_siteDraw`: measurability of all finite- and
  infinite-horizon bond and site game events.
- `Papers.arxiv_2303_11402.bondWinByProb`, `Papers.arxiv_2303_11402.bondLoseByProb`,
  `Papers.arxiv_2303_11402.bondWinProb`, `Papers.arxiv_2303_11402.bondLoseProb`,
  `Papers.arxiv_2303_11402.bondDrawProb`, `Papers.arxiv_2303_11402.bondWinByTrans`,
  `Papers.arxiv_2303_11402.bondLoseByTrans`, `Papers.arxiv_2303_11402.bondWinTrans`,
  `Papers.arxiv_2303_11402.bondLoseTrans`, `Papers.arxiv_2303_11402.siteWinByProb`,
  `Papers.arxiv_2303_11402.siteLoseByProb`, `Papers.arxiv_2303_11402.siteWinProb`,
  `Papers.arxiv_2303_11402.siteLoseProb`, `Papers.arxiv_2303_11402.siteDrawProb`,
  `Papers.arxiv_2303_11402.gwGameMap`: root probabilities, transformed variables, generating
  function map $g_{p,q}$, and monotone convergence (`bondWinByProb_tendsto`,
  `siteWinByProb_tendsto`).

## Source correspondence

- `Paper_draft_4.tex`:
  - §1.2: `bondGameMeasure`, `siteGameMeasure`.
  - §1.3: `gwGameMap`, `bondWinProb`,
    `bondLoseProb`, `bondDrawProb`, `bondWinTrans`, `bondLoseTrans`, `siteWinProb`,
    `siteLoseProb`, `siteDrawProb`.
  - §2, Lemma 2.1: `bondWinByProb_tendsto`.
  - §3: `siteWinByProb_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 4. Galton–Watson percolation probability spaces, measurability, and `gwGameMap` -/

/-- Joint probability space for the bond percolation game on $T_\chi$: product of the Galton–Watson
tree measure `gwTreeMeasure χ` on `List ℕ → ℕ` and the i.i.d. edge-label product measure
`Measure.infinitePi (fun _ : List ℕ × ℕ ↦ labelMeasure p q)`. -/
noncomputable def bondGameMeasure (χ : Measure ℕ) (p q : ℝ) :
    Measure ((List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel)) :=
  (ProbabilityTheory.gwTreeMeasure χ).prod
    (Measure.infinitePi (fun _ : List ℕ × ℕ ↦ labelMeasure p q))

/-- Definitional unfolding of `bondGameMeasure`. -/
theorem bondGameMeasure_def (χ : Measure ℕ) (p q : ℝ) :
    bondGameMeasure χ p q =
      (ProbabilityTheory.gwTreeMeasure χ).prod
        (Measure.infinitePi (fun _ : List ℕ × ℕ ↦ labelMeasure p q)) := rfl

/-- `bondGameMeasure χ p q` is a probability measure whenever `χ` is a probability measure and
`MemGameParams p q`. -/
theorem isProbabilityMeasure_bondGameMeasure (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) : IsProbabilityMeasure (bondGameMeasure χ p q) := by
  have := hpq.isProbabilityMeasure_labelMeasure
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Joint probability space for the site percolation game on $T_\chi$: product of the Galton–Watson
tree measure `gwTreeMeasure χ` on `List ℕ → ℕ` and the i.i.d. vertex-label product measure
`Measure.infinitePi (fun _ : List ℕ ↦ labelMeasure p q)`. -/
noncomputable def siteGameMeasure (χ : Measure ℕ) (p q : ℝ) :
    Measure ((List ℕ → ℕ) × (List ℕ → PercolationLabel)) :=
  (ProbabilityTheory.gwTreeMeasure χ).prod
    (Measure.infinitePi (fun _ : List ℕ ↦ labelMeasure p q))

/-- Definitional unfolding of `siteGameMeasure`. -/
theorem siteGameMeasure_def (χ : Measure ℕ) (p q : ℝ) :
    siteGameMeasure χ p q =
      (ProbabilityTheory.gwTreeMeasure χ).prod
        (Measure.infinitePi (fun _ : List ℕ ↦ labelMeasure p q)) := rfl

/-- `siteGameMeasure χ p q` is a probability measure whenever `χ` is a probability measure and
`MemGameParams p q`. -/
theorem isProbabilityMeasure_siteGameMeasure (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) : IsProbabilityMeasure (siteGameMeasure χ p q) := by
  have := hpq.isProbabilityMeasure_labelMeasure
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Measurability of the event $\{(\tau, \omega) \mid v \in W_n(\tau, \omega)\}$ and
$\{(\tau, \omega) \mid v \in L_n(\tau, \omega)\}$ on the bond percolation probability space. -/
theorem measurableSet_bondWinBy_and_bondLoseBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
        v ∈ bondWinBy x.1 x.2 n} ∧
      MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
        v ∈ bondLoseBy x.1 x.2 n} := by
  induction n generalizing v with
  | zero =>
    simp only [bondWinBy_zero, bondLoseBy_zero, mem_empty_iff_false, ofPred_false]
    exact ⟨MeasurableSet.empty, MeasurableSet.empty⟩
  | succ n ih =>
    have hdeg : ∀ k : ℕ,
        MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | x.1 v = k} :=
      fun k ↦ (measurableSet_singleton k).preimage ((measurable_pi_apply v).comp measurable_fst)
    have hlbl : ∀ i : ℕ, ∀ c : PercolationLabel,
        MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | x.2 (v, i) = c} :=
      fun i c ↦ (measurableSet_singleton c).preimage
        ((measurable_pi_apply (v, i)).comp measurable_snd)
    refine ⟨?_, ?_⟩
    · have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
          v ∈ bondWinBy x.1 x.2 (n + 1)} =
          ⋃ k : ℕ, {x | x.1 v = k} ∩
            ((⋃ i : Fin k, {x | x.2 (v, i.val) = .target}) ∪
              (⋃ i : Fin k, {x | x.2 (v, i.val) = .safe} ∩
                {x | v ++ [i.val] ∈ bondLoseBy x.1 x.2 n})) := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_union, exists_eq_left']
        rw [mem_bondWinBy_succ_iff]
      rw [hset]
      refine MeasurableSet.iUnion fun k ↦ (hdeg k).inter (MeasurableSet.union
        (MeasurableSet.iUnion fun i ↦ hlbl i.val .target)
        (MeasurableSet.iUnion fun i ↦ (hlbl i.val .safe).inter (ih (v ++ [i.val])).2))
    · have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
          v ∈ bondLoseBy x.1 x.2 (n + 1)} =
          ⋃ k : ℕ, {x | x.1 v = k} ∩
            ((⋂ i : Fin k, {x | x.2 (v, i.val) ≠ .target}) ∩
              (⋂ i : Fin k, {x | x.2 (v, i.val) = .safe}ᶜ ∪
                {x | v ++ [i.val] ∈ bondWinBy x.1 x.2 n})) := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
          exists_eq_left']
        rw [mem_bondLoseBy_succ_iff]
        simp only [imp_iff_not_or]
      rw [hset]
      refine MeasurableSet.iUnion fun k ↦ (hdeg k).inter (MeasurableSet.inter
        (MeasurableSet.iInter fun i ↦ (hlbl i.val .target).compl)
        (MeasurableSet.iInter fun i ↦ (hlbl i.val .safe).compl.union (ih (v ++ [i.val])).1))

/-- Measurability of $\{(\tau, \omega) \mid v \in W_n(\tau, \omega)\}$. -/
theorem measurableSet_bondWinBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      v ∈ bondWinBy x.1 x.2 n} :=
  (measurableSet_bondWinBy_and_bondLoseBy v n).1

/-- Measurability of $\{(\tau, \omega) \mid v \in L_n(\tau, \omega)\}$. -/
theorem measurableSet_bondLoseBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      v ∈ bondLoseBy x.1 x.2 n} :=
  (measurableSet_bondWinBy_and_bondLoseBy v n).2

/-- Measurability of $\{(\tau, \omega) \mid v \in D_n(\tau, \omega)\}$. -/
theorem measurableSet_bondDrawBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      v ∈ bondDrawBy x.1 x.2 n} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | v ∈ bondDrawBy x.1 x.2 n} =
      ({x | v ∈ bondWinBy x.1 x.2 n} ∪ {x | v ∈ bondLoseBy x.1 x.2 n})ᶜ := by
    ext x; simp [mem_bondDrawBy_iff]
  rw [hset]
  exact ((measurableSet_bondWinBy v n).union (measurableSet_bondLoseBy v n)).compl

/-- Measurability of $\{(\tau, \omega) \mid v \in W(\tau, \omega)\}$. -/
theorem measurableSet_bondWin (v : List ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      v ∈ bondWin x.1 x.2} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | v ∈ bondWin x.1 x.2} =
      ⋃ n : ℕ, {x | v ∈ bondWinBy x.1 x.2 n} := by
    ext x; simp [← iUnion_bondWinBy_eq_bondWin]
  rw [hset]
  exact MeasurableSet.iUnion (measurableSet_bondWinBy v)

/-- Measurability of $\{(\tau, \omega) \mid v \in L(\tau, \omega)\}$. -/
theorem measurableSet_bondLose (v : List ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      v ∈ bondLose x.1 x.2} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | v ∈ bondLose x.1 x.2} =
      ⋃ n : ℕ, {x | v ∈ bondLoseBy x.1 x.2 n} := by
    ext x; simp [← iUnion_bondLoseBy_eq_bondLose]
  rw [hset]
  exact MeasurableSet.iUnion (measurableSet_bondLoseBy v)

/-- Measurability of $\{(\tau, \omega) \mid v \in D(\tau, \omega)\}$. -/
theorem measurableSet_bondDraw (v : List ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      v ∈ bondDraw x.1 x.2} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | v ∈ bondDraw x.1 x.2} =
      ({x | v ∈ bondWin x.1 x.2} ∪ {x | v ∈ bondLose x.1 x.2})ᶜ := by
    ext x; simp [bondDraw_eq_compl]
  rw [hset]
  exact ((measurableSet_bondWin v).union (measurableSet_bondLose v)).compl

/-- Simultaneous measurability of the finite-horizon site winning and losing sets
$\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{W}_n(\tau, \widetilde{\omega})\}$ and
$\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{L}_n(\tau, \widetilde{\omega})\}$. -/
theorem measurableSet_siteWinBy_and_siteLoseBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
        v ∈ siteWinBy x.1 x.2 n} ∧
      MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
        v ∈ siteLoseBy x.1 x.2 n} := by
  induction n generalizing v with
  | zero =>
    simp only [siteWinBy_zero, siteLoseBy_zero, mem_empty_iff_false, ofPred_false]
    exact ⟨MeasurableSet.empty, MeasurableSet.empty⟩
  | succ n ih =>
    have hdeg : ∀ k : ℕ,
        MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | x.1 v = k} :=
      fun k ↦ (measurableSet_singleton k).preimage ((measurable_pi_apply v).comp measurable_fst)
    have hlbl : ∀ c : PercolationLabel,
        MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | x.2 v = c} :=
      fun c ↦ (measurableSet_singleton c).preimage ((measurable_pi_apply v).comp measurable_snd)
    refine ⟨?_, ?_⟩
    · have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
          v ∈ siteWinBy x.1 x.2 (n + 1)} =
          {x | x.2 v = .trap} ∪ ({x | x.2 v = .safe} ∩
            ⋃ k : ℕ, {x | x.1 v = k} ∩
              ⋃ i : Fin k, {x | v ++ [i.val] ∈ siteLoseBy x.1 x.2 n}) := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion, exists_eq_left']
        rw [mem_siteWinBy_succ_iff]
      rw [hset]
      exact (hlbl .trap).union ((hlbl .safe).inter
        (MeasurableSet.iUnion fun k ↦ (hdeg k).inter
          (MeasurableSet.iUnion fun i ↦ (ih (v ++ [i.val])).2)))
    · have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
          v ∈ siteLoseBy x.1 x.2 (n + 1)} =
          {x | x.2 v = .target} ∪ ({x | x.2 v = .safe} ∩
            ⋃ k : ℕ, {x | x.1 v = k} ∩
              ⋂ i : Fin k, {x | v ++ [i.val] ∈ siteWinBy x.1 x.2 n}) := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion, mem_iInter,
          exists_eq_left']
        rw [mem_siteLoseBy_succ_iff]
      rw [hset]
      exact (hlbl .target).union ((hlbl .safe).inter
        (MeasurableSet.iUnion fun k ↦ (hdeg k).inter
          (MeasurableSet.iInter fun i ↦ (ih (v ++ [i.val])).1)))

/-- Measurability of the finite-horizon site winning set
$\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{W}_n(\tau, \widetilde{\omega})\}$. -/
theorem measurableSet_siteWinBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      v ∈ siteWinBy x.1 x.2 n} :=
  (measurableSet_siteWinBy_and_siteLoseBy v n).1

/-- Measurability of the finite-horizon site losing set
$\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{L}_n(\tau, \widetilde{\omega})\}$. -/
theorem measurableSet_siteLoseBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      v ∈ siteLoseBy x.1 x.2 n} :=
  (measurableSet_siteWinBy_and_siteLoseBy v n).2

/-- Measurability of $\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{D}_n(\tau,
\widetilde{\omega})\}$. -/
theorem measurableSet_siteDrawBy (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      v ∈ siteDrawBy x.1 x.2 n} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | v ∈ siteDrawBy x.1 x.2 n} =
      ({x | v ∈ siteWinBy x.1 x.2 n} ∪ {x | v ∈ siteLoseBy x.1 x.2 n})ᶜ := by
    ext x; simp [mem_siteDrawBy_iff]
  rw [hset]
  exact ((measurableSet_siteWinBy v n).union (measurableSet_siteLoseBy v n)).compl

/-- Measurability of $\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{W}(\tau,
\widetilde{\omega})\}$. -/
theorem measurableSet_siteWin (v : List ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      v ∈ siteWin x.1 x.2} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | v ∈ siteWin x.1 x.2} =
      ⋃ n : ℕ, {x | v ∈ siteWinBy x.1 x.2 n} := by
    ext x; simp [← iUnion_siteWinBy_eq_siteWin]
  rw [hset]
  exact MeasurableSet.iUnion (measurableSet_siteWinBy v)

/-- Measurability of $\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{L}(\tau,
\widetilde{\omega})\}$. -/
theorem measurableSet_siteLose (v : List ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      v ∈ siteLose x.1 x.2} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | v ∈ siteLose x.1 x.2} =
      ⋃ n : ℕ, {x | v ∈ siteLoseBy x.1 x.2 n} := by
    ext x; simp [← iUnion_siteLoseBy_eq_siteLose]
  rw [hset]
  exact MeasurableSet.iUnion (measurableSet_siteLoseBy v)

/-- Measurability of $\{(\tau, \widetilde{\omega}) \mid v \in \widetilde{D}(\tau,
\widetilde{\omega})\}$. -/
theorem measurableSet_siteDraw (v : List ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      v ∈ siteDraw x.1 x.2} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | v ∈ siteDraw x.1 x.2} =
      ({x | v ∈ siteWin x.1 x.2} ∪ {x | v ∈ siteLose x.1 x.2})ᶜ := by
    ext x; simp [siteDraw_eq_compl]
  rw [hset]
  exact ((measurableSet_siteWin v).union (measurableSet_siteLose v)).compl

/-- Real-valued probability $w_n = \mathbb{P}(\phi \in W_n)$ of the root winning within $n$ rounds
in the bond percolation game on $T_\chi$. -/
noncomputable def bondWinByProb (χ : Measure ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (bondGameMeasure χ p q).real {x | [] ∈ bondWinBy x.1 x.2 n}

/-- Definitional unfolding of `bondWinByProb`. -/
theorem bondWinByProb_def (χ : Measure ℕ) (p q : ℝ) (n : ℕ) :
    bondWinByProb χ p q n = (bondGameMeasure χ p q).real {x | [] ∈ bondWinBy x.1 x.2 n} := rfl

/-- Real-valued probability $\ell_n = \mathbb{P}(\phi \in L_n)$ of the root losing within $n$ rounds
in the bond percolation game on $T_\chi$. -/
noncomputable def bondLoseByProb (χ : Measure ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (bondGameMeasure χ p q).real {x | [] ∈ bondLoseBy x.1 x.2 n}

/-- Definitional unfolding of `bondLoseByProb`. -/
theorem bondLoseByProb_def (χ : Measure ℕ) (p q : ℝ) (n : ℕ) :
    bondLoseByProb χ p q n = (bondGameMeasure χ p q).real {x | [] ∈ bondLoseBy x.1 x.2 n} := rfl

/-- Real-valued probability $w = \mathbb{P}(\phi \in W)$ of $A$ winning from the root in the bond
percolation game on $T_\chi$. -/
noncomputable def bondWinProb (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  (bondGameMeasure χ p q).real {x | [] ∈ bondWin x.1 x.2}

/-- Definitional unfolding of `bondWinProb`. -/
theorem bondWinProb_def (χ : Measure ℕ) (p q : ℝ) :
    bondWinProb χ p q = (bondGameMeasure χ p q).real {x | [] ∈ bondWin x.1 x.2} := rfl

/-- Real-valued probability $\ell = \mathbb{P}(\phi \in L)$ of $A$ losing from the root in the bond
percolation game on $T_\chi$. -/
noncomputable def bondLoseProb (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  (bondGameMeasure χ p q).real {x | [] ∈ bondLose x.1 x.2}

/-- Definitional unfolding of `bondLoseProb`. -/
theorem bondLoseProb_def (χ : Measure ℕ) (p q : ℝ) :
    bondLoseProb χ p q = (bondGameMeasure χ p q).real {x | [] ∈ bondLose x.1 x.2} := rfl

/-- Real-valued probability $\mathbb{P}(\phi \in D)$ of a draw from the root in the bond
percolation game on $T_\chi$. -/
noncomputable def bondDrawProb (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  (bondGameMeasure χ p q).real {x | [] ∈ bondDraw x.1 x.2}

/-- Definitional unfolding of `bondDrawProb`. -/
theorem bondDrawProb_def (χ : Measure ℕ) (p q : ℝ) :
    bondDrawProb χ p q = (bondGameMeasure χ p q).real {x | [] ∈ bondDraw x.1 x.2} := rfl

/-- Transformed $n$-round winning variable $w'_n = p + (1 - p - q) w_n$. -/
noncomputable def bondWinByTrans (χ : Measure ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  p + (1 - p - q) * bondWinByProb χ p q n

/-- Definitional unfolding of `bondWinByTrans`. -/
theorem bondWinByTrans_def (χ : Measure ℕ) (p q : ℝ) (n : ℕ) :
    bondWinByTrans χ p q n = p + (1 - p - q) * bondWinByProb χ p q n := rfl

/-- Transformed $n$-round losing variable $\ell'_n = (1 - p - q) \ell_n$. -/
noncomputable def bondLoseByTrans (χ : Measure ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (1 - p - q) * bondLoseByProb χ p q n

/-- Definitional unfolding of `bondLoseByTrans`. -/
theorem bondLoseByTrans_def (χ : Measure ℕ) (p q : ℝ) (n : ℕ) :
    bondLoseByTrans χ p q n = (1 - p - q) * bondLoseByProb χ p q n := rfl

/-- Transformed winning probability $w' = p + (1 - p - q) w$. -/
noncomputable def bondWinTrans (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  p + (1 - p - q) * bondWinProb χ p q

/-- Definitional unfolding of `bondWinTrans`. -/
theorem bondWinTrans_def (χ : Measure ℕ) (p q : ℝ) :
    bondWinTrans χ p q = p + (1 - p - q) * bondWinProb χ p q := rfl

/-- Transformed losing probability $\ell' = (1 - p - q) \ell$. -/
noncomputable def bondLoseTrans (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  (1 - p - q) * bondLoseProb χ p q

/-- Definitional unfolding of `bondLoseTrans`. -/
theorem bondLoseTrans_def (χ : Measure ℕ) (p q : ℝ) :
    bondLoseTrans χ p q = (1 - p - q) * bondLoseProb χ p q := rfl

/-- Real-valued probability $\widetilde{w}_n = \mathbb{P}(\phi \in \widetilde{W}_n)$ in the site
percolation game on $T_\chi$. -/
noncomputable def siteWinByProb (χ : Measure ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (siteGameMeasure χ p q).real {x | [] ∈ siteWinBy x.1 x.2 n}

/-- Definitional unfolding of `siteWinByProb`. -/
theorem siteWinByProb_def (χ : Measure ℕ) (p q : ℝ) (n : ℕ) :
    siteWinByProb χ p q n = (siteGameMeasure χ p q).real {x | [] ∈ siteWinBy x.1 x.2 n} := rfl

/-- Real-valued probability $\widetilde{\ell}_n = \mathbb{P}(\phi \in \widetilde{L}_n)$ in the site
percolation game on $T_\chi$. -/
noncomputable def siteLoseByProb (χ : Measure ℕ) (p q : ℝ) (n : ℕ) : ℝ :=
  (siteGameMeasure χ p q).real {x | [] ∈ siteLoseBy x.1 x.2 n}

/-- Definitional unfolding of `siteLoseByProb`. -/
theorem siteLoseByProb_def (χ : Measure ℕ) (p q : ℝ) (n : ℕ) :
    siteLoseByProb χ p q n = (siteGameMeasure χ p q).real {x | [] ∈ siteLoseBy x.1 x.2 n} := rfl

/-- Real-valued probability $\widetilde{w} = \mathbb{P}(\phi \in \widetilde{W})$ of $A$ winning
from the root in the site percolation game on $T_\chi$. -/
noncomputable def siteWinProb (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  (siteGameMeasure χ p q).real {x | [] ∈ siteWin x.1 x.2}

/-- Definitional unfolding of `siteWinProb`. -/
theorem siteWinProb_def (χ : Measure ℕ) (p q : ℝ) :
    siteWinProb χ p q = (siteGameMeasure χ p q).real {x | [] ∈ siteWin x.1 x.2} := rfl

/-- Real-valued probability $\widetilde{\ell} = \mathbb{P}(\phi \in \widetilde{L})$ of $A$ losing
from the root in the site percolation game on $T_\chi$. -/
noncomputable def siteLoseProb (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  (siteGameMeasure χ p q).real {x | [] ∈ siteLose x.1 x.2}

/-- Definitional unfolding of `siteLoseProb`. -/
theorem siteLoseProb_def (χ : Measure ℕ) (p q : ℝ) :
    siteLoseProb χ p q = (siteGameMeasure χ p q).real {x | [] ∈ siteLose x.1 x.2} := rfl

/-- Real-valued probability $\mathbb{P}(\phi \in \widetilde{D})$ of a draw from the root in the
site percolation game on $T_\chi$. -/
noncomputable def siteDrawProb (χ : Measure ℕ) (p q : ℝ) : ℝ :=
  (siteGameMeasure χ p q).real {x | [] ∈ siteDraw x.1 x.2}

/-- Definitional unfolding of `siteDrawProb`. -/
theorem siteDrawProb_def (χ : Measure ℕ) (p q : ℝ) :
    siteDrawProb χ p q = (siteGameMeasure χ p q).real {x | [] ∈ siteDraw x.1 x.2} := rfl

/-- The generating-function recurrence map
$g_{p,q}(x) = (1 - q) - (1 - p - q) G_\chi(x)$, where $G_\chi$ is the probability generating
function `TauCeti.Probability.pgf id χ`. -/
noncomputable def gwGameMap (χ : Measure ℕ) (p q x : ℝ) : ℝ :=
  (1 - q) - (1 - p - q) * TauCeti.Probability.pgf id χ x

/-- Definitional unfolding of `gwGameMap`. -/
theorem gwGameMap_def (χ : Measure ℕ) (p q x : ℝ) :
    gwGameMap χ p q x = (1 - q) - (1 - p - q) * TauCeti.Probability.pgf id χ x := rfl

/-- Pointwise evaluation of `gwGameMap`. -/
@[simp, grind =]
theorem gwGameMap_apply (χ : Measure ℕ) (p q x : ℝ) :
    gwGameMap χ p q x = (1 - q) - (1 - p - q) * TauCeti.Probability.pgf id χ x := rfl

/-- At $n = 0$, $w_0 = 0$. -/
@[simp, grind =]
theorem bondWinByProb_zero (χ : Measure ℕ) (p q : ℝ) : bondWinByProb χ p q 0 = 0 := by
  simp [bondWinByProb]

/-- At $n = 0$, $\ell_0 = 0$. -/
@[simp, grind =]
theorem bondLoseByProb_zero (χ : Measure ℕ) (p q : ℝ) : bondLoseByProb χ p q 0 = 0 := by
  simp [bondLoseByProb]

/-- At $n = 0$, $w'_0 = p$. -/
@[simp, grind =]
theorem bondWinByTrans_zero (χ : Measure ℕ) (p q : ℝ) : bondWinByTrans χ p q 0 = p := by
  simp [bondWinByTrans]

/-- At $n = 0$, $\ell'_0 = 0$. -/
@[simp, grind =]
theorem bondLoseByTrans_zero (χ : Measure ℕ) (p q : ℝ) : bondLoseByTrans χ p q 0 = 0 := by
  simp [bondLoseByTrans]

/-- At $n = 0$, $\widetilde{w}_0 = 0$. -/
@[simp, grind =]
theorem siteWinByProb_zero (χ : Measure ℕ) (p q : ℝ) : siteWinByProb χ p q 0 = 0 := by
  simp [siteWinByProb]

/-- At $n = 0$, $\widetilde{\ell}_0 = 0$. -/
@[simp, grind =]
theorem siteLoseByProb_zero (χ : Measure ℕ) (p q : ℝ) : siteLoseByProb χ p q 0 = 0 := by
  simp [siteLoseByProb]

/-- Compactness limit for the bond percolation game: $w_n \uparrow w$, $\ell_n \uparrow \ell$,
$w'_n \uparrow w'$, $\ell'_n \uparrow \ell'$, $w, \ell \in [0, 1]$, $w + \ell \le 1$, and
$\mathbb{P}(\phi \in D) = 1 - w - \ell$. -/
theorem bondWinByProb_tendsto (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) :
    Monotone (bondWinByProb χ p q) ∧ Monotone (bondLoseByProb χ p q) ∧
      Filter.Tendsto (bondWinByProb χ p q) Filter.atTop (𝓝 (bondWinProb χ p q)) ∧
      Filter.Tendsto (bondLoseByProb χ p q) Filter.atTop (𝓝 (bondLoseProb χ p q)) ∧
      Filter.Tendsto (bondWinByTrans χ p q) Filter.atTop (𝓝 (bondWinTrans χ p q)) ∧
      Filter.Tendsto (bondLoseByTrans χ p q) Filter.atTop (𝓝 (bondLoseTrans χ p q)) ∧
      bondWinProb χ p q ∈ Icc 0 1 ∧ bondLoseProb χ p q ∈ Icc 0 1 ∧
      bondWinProb χ p q + bondLoseProb χ p q ≤ 1 ∧
      bondDrawProb χ p q = 1 - bondWinProb χ p q - bondLoseProb χ p q := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have hWmono : Monotone fun n ↦ {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      [] ∈ bondWinBy x.1 x.2 n} :=
    fun _ _ hmn _ hx ↦ bondWinBy_mono hmn hx
  have hLmono : Monotone fun n ↦ {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      [] ∈ bondLoseBy x.1 x.2 n} :=
    fun _ _ hmn _ hx ↦ bondLoseBy_mono hmn hx
  have hW_iUnion : (⋃ n, {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      [] ∈ bondWinBy x.1 x.2 n}) = {x | [] ∈ bondWin x.1 x.2} := by
    ext x; simp [← iUnion_bondWinBy_eq_bondWin]
  have hL_iUnion : (⋃ n, {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      [] ∈ bondLoseBy x.1 x.2 n}) = {x | [] ∈ bondLose x.1 x.2} := by
    ext x; simp [← iUnion_bondLoseBy_eq_bondLose]
  have hWt : Filter.Tendsto (bondWinByProb χ p q) Filter.atTop (𝓝 (bondWinProb χ p q)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := bondGameMeasure χ p q) hWmono
    have hcont : ContinuousAt ENNReal.toReal
        ((bondGameMeasure χ p q) (⋃ n, {x | [] ∈ bondWinBy x.1 x.2 n})) :=
      ENNReal.continuousAt_toReal (measure_ne_top _ _)
    have hlim := hcont.tendsto.comp ht
    change Filter.Tendsto (bondWinByProb χ p q) Filter.atTop
      (𝓝 ((bondGameMeasure χ p q).real (⋃ n, {x | [] ∈ bondWinBy x.1 x.2 n}))) at hlim
    rwa [hW_iUnion] at hlim
  have hLt : Filter.Tendsto (bondLoseByProb χ p q) Filter.atTop (𝓝 (bondLoseProb χ p q)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := bondGameMeasure χ p q) hLmono
    have hcont : ContinuousAt ENNReal.toReal
        ((bondGameMeasure χ p q) (⋃ n, {x | [] ∈ bondLoseBy x.1 x.2 n})) :=
      ENNReal.continuousAt_toReal (measure_ne_top _ _)
    have hlim := hcont.tendsto.comp ht
    change Filter.Tendsto (bondLoseByProb χ p q) Filter.atTop
      (𝓝 ((bondGameMeasure χ p q).real (⋃ n, {x | [] ∈ bondLoseBy x.1 x.2 n}))) at hlim
    rwa [hL_iUnion] at hlim
  have hdisj : Disjoint
      {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | [] ∈ bondWin x.1 x.2}
      {x | [] ∈ bondLose x.1 x.2} := by
    rw [Set.disjoint_left]
    intro x hW hL
    exact Set.disjoint_left.mp (disjoint_bondWin_bondLose x.1 x.2) hW hL
  have hUnion_le : (bondGameMeasure χ p q).real
      ({x | [] ∈ bondWin x.1 x.2} ∪ {x | [] ∈ bondLose x.1 x.2}) ≤ 1 :=
    (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)
  have hAdd : bondWinProb χ p q + bondLoseProb χ p q =
      (bondGameMeasure χ p q).real
        ({x | [] ∈ bondWin x.1 x.2} ∪ {x | [] ∈ bondLose x.1 x.2}) := by
    rw [bondWinProb, bondLoseProb, measureReal_union hdisj (measurableSet_bondLose [])]
  have hDraw : bondDrawProb χ p q = 1 - bondWinProb χ p q - bondLoseProb χ p q := by
    have hcompl : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | [] ∈ bondDraw x.1 x.2} =
        ({x | [] ∈ bondWin x.1 x.2} ∪ {x | [] ∈ bondLose x.1 x.2})ᶜ := by
      ext x; simp [bondDraw_eq_compl]
    rw [bondDrawProb, hcompl, measureReal_compl ((measurableSet_bondWin []).union
      (measurableSet_bondLose [])), ← hAdd]
    simp; ring
  refine ⟨fun _ _ hmn ↦ measureReal_mono (hWmono hmn), fun _ _ hmn ↦ measureReal_mono (hLmono hmn),
    hWt, hLt, tendsto_const_nhds.add (tendsto_const_nhds.mul hWt),
    tendsto_const_nhds.mul hLt,
    ⟨measureReal_nonneg, measureReal_le_one⟩, ⟨measureReal_nonneg, measureReal_le_one⟩,
    hAdd ▸ hUnion_le, hDraw⟩

/-- Compactness limit for the site percolation game: $\widetilde{w}_n \uparrow \widetilde{w}$,
$\widetilde{\ell}_n \uparrow \widetilde{\ell}$, $\widetilde{w}, \widetilde{\ell} \in [0, 1]$,
$\widetilde{w} + \widetilde{\ell} \le 1$, and
$\mathbb{P}(\phi \in \widetilde{D}) = 1 - \widetilde{w} - \widetilde{\ell}$. -/
theorem siteWinByProb_tendsto (χ : Measure ℕ) [IsProbabilityMeasure χ] {p q : ℝ}
    (hpq : MemGameParams p q) :
    Monotone (siteWinByProb χ p q) ∧ Monotone (siteLoseByProb χ p q) ∧
      Filter.Tendsto (siteWinByProb χ p q) Filter.atTop (𝓝 (siteWinProb χ p q)) ∧
      Filter.Tendsto (siteLoseByProb χ p q) Filter.atTop (𝓝 (siteLoseProb χ p q)) ∧
      siteWinProb χ p q ∈ Icc 0 1 ∧ siteLoseProb χ p q ∈ Icc 0 1 ∧
      siteWinProb χ p q + siteLoseProb χ p q ≤ 1 ∧
      siteDrawProb χ p q = 1 - siteWinProb χ p q - siteLoseProb χ p q := by
  have := isProbabilityMeasure_siteGameMeasure χ hpq
  have hWmono : Monotone fun n ↦ {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      [] ∈ siteWinBy x.1 x.2 n} :=
    fun _ _ hmn _ hx ↦ siteWinBy_mono hmn hx
  have hLmono : Monotone fun n ↦ {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      [] ∈ siteLoseBy x.1 x.2 n} :=
    fun _ _ hmn _ hx ↦ siteLoseBy_mono hmn hx
  have hW_iUnion : (⋃ n, {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      [] ∈ siteWinBy x.1 x.2 n}) = {x | [] ∈ siteWin x.1 x.2} := by
    ext x; simp [← iUnion_siteWinBy_eq_siteWin]
  have hL_iUnion : (⋃ n, {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) |
      [] ∈ siteLoseBy x.1 x.2 n}) = {x | [] ∈ siteLose x.1 x.2} := by
    ext x; simp [← iUnion_siteLoseBy_eq_siteLose]
  have hWt : Filter.Tendsto (siteWinByProb χ p q) Filter.atTop (𝓝 (siteWinProb χ p q)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := siteGameMeasure χ p q) hWmono
    have hcont : ContinuousAt ENNReal.toReal
        ((siteGameMeasure χ p q) (⋃ n, {x | [] ∈ siteWinBy x.1 x.2 n})) :=
      ENNReal.continuousAt_toReal (measure_ne_top _ _)
    have hlim := hcont.tendsto.comp ht
    change Filter.Tendsto (siteWinByProb χ p q) Filter.atTop
      (𝓝 ((siteGameMeasure χ p q).real (⋃ n, {x | [] ∈ siteWinBy x.1 x.2 n}))) at hlim
    rwa [hW_iUnion] at hlim
  have hLt : Filter.Tendsto (siteLoseByProb χ p q) Filter.atTop (𝓝 (siteLoseProb χ p q)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := siteGameMeasure χ p q) hLmono
    have hcont : ContinuousAt ENNReal.toReal
        ((siteGameMeasure χ p q) (⋃ n, {x | [] ∈ siteLoseBy x.1 x.2 n})) :=
      ENNReal.continuousAt_toReal (measure_ne_top _ _)
    have hlim := hcont.tendsto.comp ht
    change Filter.Tendsto (siteLoseByProb χ p q) Filter.atTop
      (𝓝 ((siteGameMeasure χ p q).real (⋃ n, {x | [] ∈ siteLoseBy x.1 x.2 n}))) at hlim
    rwa [hL_iUnion] at hlim
  have hdisj : Disjoint
      {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | [] ∈ siteWin x.1 x.2}
      {x | [] ∈ siteLose x.1 x.2} := by
    rw [Set.disjoint_left]
    intro x hW hL
    exact Set.disjoint_left.mp (disjoint_siteWin_siteLose x.1 x.2) hW hL
  have hUnion_le : (siteGameMeasure χ p q).real
      ({x | [] ∈ siteWin x.1 x.2} ∪ {x | [] ∈ siteLose x.1 x.2}) ≤ 1 :=
    (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)
  have hAdd : siteWinProb χ p q + siteLoseProb χ p q =
      (siteGameMeasure χ p q).real
        ({x | [] ∈ siteWin x.1 x.2} ∪ {x | [] ∈ siteLose x.1 x.2}) := by
    rw [siteWinProb, siteLoseProb, measureReal_union hdisj (measurableSet_siteLose [])]
  have hDraw : siteDrawProb χ p q = 1 - siteWinProb χ p q - siteLoseProb χ p q := by
    have hcompl : {x : (List ℕ → ℕ) × (List ℕ → PercolationLabel) | [] ∈ siteDraw x.1 x.2} =
        ({x | [] ∈ siteWin x.1 x.2} ∪ {x | [] ∈ siteLose x.1 x.2})ᶜ := by
      ext x; simp [siteDraw_eq_compl]
    rw [siteDrawProb, hcompl, measureReal_compl ((measurableSet_siteWin []).union
      (measurableSet_siteLose [])), ← hAdd]
    simp; ring
  refine ⟨fun _ _ hmn ↦ measureReal_mono (hWmono hmn), fun _ _ hmn ↦ measureReal_mono (hLmono hmn),
    hWt, hLt, ⟨measureReal_nonneg, measureReal_le_one⟩, ⟨measureReal_nonneg, measureReal_le_one⟩,
    hAdd ▸ hUnion_le, hDraw⟩

end Papers.arxiv_2303_11402
