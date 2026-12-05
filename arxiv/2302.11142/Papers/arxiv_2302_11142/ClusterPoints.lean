module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal and Nesar Hossain, "Rough
   Statistical Convergence of Double Sequences in Probabilistic Normed Spaces", arXiv:2302.11142
   (2023-02-21), https://arxiv.org/abs/2302.11142. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors or licensors
   is implied. See README.md.
-/

public import Papers.arxiv_2302_11142.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Rough Statistical Cluster Points of Double Sequences in Probabilistic Normed Spaces

Topological and geometric relations between statistical cluster points `pnsStatClusterSet`, rough
statistical cluster points `pnsRoughStatClusterSet`, and rough statistical double limit sets
`pnsRoughStatDoubleLimSet` for Mondal–Hossain, *Rough statistical convergence of double sequences
in probabilistic normed spaces* (`arXiv:2302.11142`, Section 3):

1. Closedness of `pnsRoughStatClusterSet ϑ x r` under `PnsDoubleTendsto` and in `pnsTopology ϑ`.
2. Neighborhood inclusion from `pnsStatClusterSet ϑ x` into `pnsRoughStatClusterSet ϑ x r`, and
   exact representation of `pnsRoughStatClusterSet (heavisideProbNorm E) x r` as a union of metric
   closed balls on finite-dimensional real normed spaces.
3. Containment of `pnsRoughStatDoubleLimSet ϑ x r` inside `{y | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1}`
   for every statistical cluster point `x₀`, symmetry of closed-ball intersections, and exact
   representation of `pnsRoughStatDoubleLimSet (heavisideProbNorm E) x r` as an intersection of
   metric closed balls for statistically bounded double sequences on finite-dimensional real normed
   spaces.
4. Exact descriptions of `pnsRoughStatDoubleLimSet ϑ x r` and `pnsStatClusterSet ϑ x` for double
   statistically convergent sequences, and unconditional equality
   `pnsRoughStatClusterSet ϑ x r = pnsRoughStatDoubleLimSet ϑ x r` under `PnsStatDoubleTendsto`.

## Main declarations (`namespace Papers.arxiv_2302_11142`)

- `pnsDoubleTendsto_mem_pnsRoughStatClusterSet`, `isClosed_pnsRoughStatClusterSet`.
- `mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_pos_eq_one`,
  `mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_lt`.
- `iUnion_forall_pos_eq_one_subset_pnsRoughStatClusterSet`,
  `pnsRoughStatClusterSet_heaviside_eq_iUnion`.
- `pnsRoughStatDoubleLimSet_subset_forall_pos_eq_one`,
  `pnsRoughStatDoubleLimSet_subset_pnsClosedBall_add`,
  `iInter_pnsClosedBall_eq_setOf_subset`, `iInter_forall_pos_eq_one_eq_setOf_subset`,
  `pnsRoughStatDoubleLimSet_subset_iInter_forall_pos_eq_one`,
  `pnsRoughStatDoubleLimSet_heaviside_eq_iInter`.
- `pnsRoughStatDoubleLimSet_eq_of_pnsStatDoubleTendsto`,
  `pnsRoughStatDoubleLimSet_heaviside_eq_closedBall_of_pnsStatDoubleTendsto`.
- `pnsStatClusterSet_eq_singleton_of_pnsStatDoubleTendsto`,
  `pnsRoughStatClusterSet_eq_pnsRoughStatDoubleLimSet_of_pnsStatDoubleTendsto`.

## Source correspondence

From `main.tex` (`arXiv:2302.11142`):

- Section 3 unlabelled closedness theorem (`main.tex` line 281):
  `pnsDoubleTendsto_mem_pnsRoughStatClusterSet`, `isClosed_pnsRoughStatClusterSet`.
-  (`main.tex` line 289):
  `mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_pos_eq_one`,
  `mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_lt`.
-  (`main.tex` line 298):
  `iUnion_forall_pos_eq_one_subset_pnsRoughStatClusterSet`,
  `pnsRoughStatClusterSet_heaviside_eq_iUnion`.
-  (`main.tex` line 308):
  `pnsRoughStatDoubleLimSet_subset_forall_pos_eq_one`,
  `pnsRoughStatDoubleLimSet_subset_pnsClosedBall_add`,
  `iInter_pnsClosedBall_eq_setOf_subset`, `iInter_forall_pos_eq_one_eq_setOf_subset`,
  `pnsRoughStatDoubleLimSet_subset_iInter_forall_pos_eq_one`,
  `pnsRoughStatDoubleLimSet_heaviside_eq_iInter`.
-  (`main.tex` line 324):
  `pnsRoughStatDoubleLimSet_eq_of_pnsStatDoubleTendsto`,
  `pnsRoughStatDoubleLimSet_heaviside_eq_closedBall_of_pnsStatDoubleTendsto`.
- Section 3 unlabelled cluster-set/limit-set equality theorem (`main.tex` line 333):
  `pnsStatClusterSet_eq_singleton_of_pnsStatDoubleTendsto`,
  `pnsRoughStatClusterSet_eq_pnsRoughStatDoubleLimSet_of_pnsStatDoubleTendsto`.

## Formalization notes

- **Proof of closedness of $\Lambda_{(x_{mn})}^r(st_2^\vartheta)$ (`main.tex` line 286)**: prints
  the level-set inclusion in the reverse direction; the valid inclusion
  $K \subseteq \{(i, j) \mid \vartheta(x_{ij} - \zeta; r + \varepsilon) > 1 - \lambda\}$ yields
  closedness directly in `pnsDoubleTendsto_mem_pnsRoughStatClusterSet`.
- **Statement discrepancy in  (`main.tex` line 289)**: universally quantifying
  $\vartheta(\gamma - \zeta; r) > 1 - \lambda$ over all $\zeta \in \Lambda$ and
  $\gamma \in \Lambda^r$ does not hold for sequences with multiple statistical cluster points or
  boundary points under left-continuous distribution functions; the argument in lines 293–296
  instead shows that points $\gamma$ within probabilistic radius $r$ of a statistical cluster
  point $\zeta$ belong to $\Lambda^r$, formalized in
  `mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_pos_eq_one` and
  `mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_lt`.
- **Statement discrepancies in , , and
  (`main.tex` lines 298–331)**: closed probabilistic balls $\overline{B(x_0, \lambda, r)}$ depend
  on $\lambda$ and need not capture $r + \varepsilon$ boundary limits under left-continuous
  distribution functions (for instance under `heavisideProbNorm`), while extracting ordinary
  statistical cluster points from positive-upper-density subsets requires compactness and
  statistical boundedness. The unconditional inclusions and identities are formalized via
  `{y | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1}`, accompanied by exact metric closed-ball
  characterizations for `heavisideProbNorm` on finite-dimensional real normed spaces.
-/

@[expose] public section

namespace Papers.arxiv_2302_11142

open PaperLib
open Filter Set ProbabilisticNorm
open scoped Topology

/-! ### Closedness of the Rough Statistical Cluster Set -/

section Closedness

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- If a double sequence `y` in `pnsRoughStatClusterSet ϑ x r` converges to `ζ` with respect to
`PnsDoubleTendsto ϑ`, then `ζ ∈ pnsRoughStatClusterSet ϑ x r`. -/
theorem pnsDoubleTendsto_mem_pnsRoughStatClusterSet (hϑ : IsProbabilisticNorm ϑ T)
    {x y : ℕ → ℕ → X} {r : ℝ} {ζ : X} (hy : ∀ m n, y m n ∈ pnsRoughStatClusterSet ϑ x r)
    (hlim : PnsDoubleTendsto ϑ y ζ) : ζ ∈ pnsRoughStatClusterSet ϑ x r := by
  rw [mem_pnsRoughStatClusterSet_iff]
  intro ε hε lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε₂ : 0 < ε / 2 := half_pos hε
  rcases (pnsDoubleTendsto_iff.mp hlim) (ε / 2) hε₂ s hs with ⟨n₀, hn₀⟩
  have hy₀ : 1 - s < ϑ (y n₀ n₀ - ζ) (ε / 2) := hn₀ n₀ n₀ le_rfl le_rfl
  have hK : ¬ DoubleSequence.HasDoubleDensity
      {p : ℕ × ℕ | 1 - s < ϑ (x p.1 p.2 - y n₀ n₀) (r + ε / 2)} 0 :=
    (mem_pnsRoughStatClusterSet_iff.mp (hy n₀ n₀)) (ε / 2) hε₂ s hs
  by_cases hrε : r + ε / 2 ≤ 0
  · refine False.elim (hK ?_)
    have hempty : {p : ℕ × ℕ | 1 - s < ϑ (x p.1 p.2 - y n₀ n₀) (r + ε / 2)} = ∅ := by
      ext p
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        hϑ.eq_zero_of_nonpos _ hrε]
      linarith [hs.2]
    rw [hempty]
    exact DoubleSequence.hasDoubleDensity_empty
  · have hrε_pos : 0 ≤ r + ε / 2 := (lt_of_not_ge hrε).le
    intro hd
    refine hK (hd.zero_of_subset fun p hp ↦ ?_)
    rw [Set.mem_ofPred_eq] at hp ⊢
    have hsum := htri (x p.1 p.2 - y n₀ n₀) (y n₀ n₀ - ζ) hrε_pos hε₂.le hp hy₀
    have hvec : (x p.1 p.2 - y n₀ n₀) + (y n₀ n₀ - ζ) = x p.1 p.2 - ζ := by abel
    have hrad : (r + ε / 2) + ε / 2 = r + ε := by ring
    rwa [hvec, hrad] at hsum

/-- In a probabilistic normed space, `pnsRoughStatClusterSet ϑ x r` is closed in `pnsTopology ϑ`.
-/
theorem isClosed_pnsRoughStatClusterSet (hϑ : IsProbabilisticNorm ϑ T) (x : ℕ → ℕ → X)
    (r : ℝ) : @IsClosed X (pnsTopology ϑ) (pnsRoughStatClusterSet ϑ x r) := by
  rw [isClosed_iff_doubleSeq_tendsto hϑ]
  intro y ζ hy hlim
  have hpns : PnsDoubleTendsto ϑ y ζ :=
    (pnsDoubleTendsto_iff_pringsheimTendsto hϑ).mpr
      ((@DoubleSequence.pringsheimTendsto_iff X (pnsTopology ϑ) y ζ).mpr hlim)
  exact pnsDoubleTendsto_mem_pnsRoughStatClusterSet hϑ hy hpns

end Closedness

/-! ### Neighborhoods of Statistical Cluster Points Inside the Rough Cluster Set -/

section StatClusterNeighborhood

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- For `r ≥ 0`, if `ζ ∈ pnsStatClusterSet ϑ x` and `ϑ (γ - ζ) (r + ε) = 1` for every `ε > 0`,
then `γ ∈ pnsRoughStatClusterSet ϑ x r`. -/
theorem mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_pos_eq_one
    (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {ζ γ : X}
    (hζ : ζ ∈ pnsStatClusterSet ϑ x) (hγζ : ∀ ε > 0, ϑ (γ - ζ) (r + ε) = 1) :
    γ ∈ pnsRoughStatClusterSet ϑ x r := by
  rw [mem_pnsRoughStatClusterSet_iff]
  intro ε hε lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hM : ¬ DoubleSequence.HasDoubleDensity
      {p : ℕ × ℕ | 1 - s < ϑ (x p.1 p.2 - ζ) (ε / 2)} 0 :=
    (mem_pnsStatClusterSet_iff.mp hζ) (ε / 2) hε₂ s hs
  have hζγ : 1 - s < ϑ (ζ - γ) (r + ε / 2) := by
    rw [hϑ.sub_comm, hγζ (ε / 2) hε₂]
    linarith [hs.1]
  intro hd
  refine hM (hd.zero_of_subset fun p hp ↦ ?_)
  rw [Set.mem_ofPred_eq] at hp ⊢
  have hsum := htri (x p.1 p.2 - ζ) (ζ - γ) hε₂.le (by linarith) hp hζγ
  have hvec : (x p.1 p.2 - ζ) + (ζ - γ) = x p.1 p.2 - γ := by abel
  have hrad : ε / 2 + (r + ε / 2) = r + ε := by ring
  rwa [hvec, hrad] at hsum

/-- If `ζ ∈ pnsStatClusterSet ϑ x` and `1 - lam < ϑ (γ - ζ) r` for every `lam ∈ (0, 1)`, then
`γ ∈ pnsRoughStatClusterSet ϑ x r`. -/
theorem mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_lt
    (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → X} {r : ℝ} {ζ γ : X}
    (hζ : ζ ∈ pnsStatClusterSet ϑ x)
    (hγζ : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, 1 - lam < ϑ (γ - ζ) r) :
    γ ∈ pnsRoughStatClusterSet ϑ x r := by
  have hr : 0 ≤ r := by
    by_contra! hr_neg
    have hhalf : 1 - (1 / 2 : ℝ) < ϑ (γ - ζ) r := hγζ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hϑ.eq_zero_of_nonpos _ hr_neg.le] at hhalf
    norm_num at hhalf
  have h_eq_one : ϑ (γ - ζ) r = 1 := by
    refine le_antisymm (hϑ.le_one (γ - ζ) r) ?_
    by_contra! hlt
    set lam : ℝ := (1 - ϑ (γ - ζ) r) / 2
    have hnonneg : 0 ≤ ϑ (γ - ζ) r := hϑ.nonneg (γ - ζ) r
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [lam]
      exact ⟨by linarith, by linarith⟩
    have hlt' := hγζ lam hlam
    dsimp only [lam] at hlt'
    linarith
  refine mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_pos_eq_one hϑ hr hζ
    fun ε hε ↦ le_antisymm (hϑ.le_one (γ - ζ) (r + ε)) ?_
  calc
    (1 : ℝ) = ϑ (γ - ζ) r := h_eq_one.symm
    _ ≤ ϑ (γ - ζ) (r + ε) := hϑ.monotone (γ - ζ) (by linarith)

/-- For `r ≥ 0`, the union over `x₀ ∈ pnsStatClusterSet ϑ x` of
`{y | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1}` is contained in `pnsRoughStatClusterSet ϑ x r`. -/
theorem iUnion_forall_pos_eq_one_subset_pnsRoughStatClusterSet
    (hϑ : IsProbabilisticNorm ϑ T) (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    (⋃ x₀ ∈ pnsStatClusterSet ϑ x, {y : X | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1}) ⊆
      pnsRoughStatClusterSet ϑ x r := by
  refine Set.iUnion₂_subset fun x₀ hx₀ y hy ↦ ?_
  exact mem_pnsRoughStatClusterSet_of_mem_pnsStatClusterSet_of_forall_pos_eq_one hϑ hr hx₀ hy

end StatClusterNeighborhood

/-! ### Private Helpers for Heaviside Probabilistic Norms and Compactness -/

section HeavisideHelpers

private lemma setOf_forall_pos_heavisideProbNorm_eq_one {E : Type*} [SeminormedAddCommGroup E]
    (x₀ : E) (r : ℝ) :
    {y : E | ∀ ε > 0, heavisideProbNorm E (y - x₀) (r + ε) = 1} = Metric.closedBall x₀ r := by
  ext y
  rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_contra! hlt
    have h1 := h ε hε
    rw [heavisideProbNorm_of_le hlt.le] at h1
    norm_num at h1
  · intro h ε hε
    exact heavisideProbNorm_of_lt (by linarith)

private lemma mem_pnsRoughStatClusterSet_heaviside_iff {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → ℕ → E} {r : ℝ} {ξ : E} :
    ξ ∈ pnsRoughStatClusterSet (heavisideProbNorm E) x r ↔
      ∀ ε > 0, 0 < DoubleSequence.upperDoubleDensity
        {p : ℕ × ℕ | ‖x p.1 p.2 - ξ‖ < r + ε} := by
  rw [mem_pnsRoughStatClusterSet_iff_pos_upperDoubleDensity]
  constructor
  · intro h ε hε
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hpos := h ε hε (1 / 2) hhalf
    have heq : {p : ℕ × ℕ | 1 - (1 / 2 : ℝ) < heavisideProbNorm E (x p.1 p.2 - ξ) (r + ε)} =
        {p : ℕ × ℕ | ‖x p.1 p.2 - ξ‖ < r + ε} := by
      ext p
      exact one_sub_lt_heavisideProbNorm_iff hhalf
    rwa [heq] at hpos
  · intro h ε hε lam hlam
    have heq : {p : ℕ × ℕ | 1 - lam < heavisideProbNorm E (x p.1 p.2 - ξ) (r + ε)} =
        {p : ℕ × ℕ | ‖x p.1 p.2 - ξ‖ < r + ε} := by
      ext p
      exact one_sub_lt_heavisideProbNorm_iff hlam
    rw [heq]
    exact h ε hε

private lemma mem_pnsStatClusterSet_heaviside_iff {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → ℕ → E} {ξ : E} :
    ξ ∈ pnsStatClusterSet (heavisideProbNorm E) x ↔
      ∀ ε > 0, 0 < DoubleSequence.upperDoubleDensity {p : ℕ × ℕ | ‖x p.1 p.2 - ξ‖ < ε} := by
  rw [← pnsRoughStatClusterSet_zero, mem_pnsRoughStatClusterSet_heaviside_iff]
  simp only [zero_add]

private lemma mem_pnsRoughStatDoubleLimSet_heaviside_iff {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → ℕ → E} {r : ℝ} {β : E} :
    β ∈ pnsRoughStatDoubleLimSet (heavisideProbNorm E) x r ↔
      ∀ ε > 0, DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | r + ε ≤ ‖x p.1 p.2 - β‖} 0 := by
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff]
  constructor
  · intro h ε hε
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hden := h ε hε (1 / 2) hhalf
    have heq : {p : ℕ × ℕ | heavisideProbNorm E (x p.1 p.2 - β) (r + ε) ≤ 1 - (1 / 2 : ℝ)} =
        {p : ℕ × ℕ | r + ε ≤ ‖x p.1 p.2 - β‖} := by
      ext p
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← not_lt,
        one_sub_lt_heavisideProbNorm_iff hhalf, not_lt]
    rwa [heq] at hden
  · intro h ε hε lam hlam
    have heq : {p : ℕ × ℕ | heavisideProbNorm E (x p.1 p.2 - β) (r + ε) ≤ 1 - lam} =
        {p : ℕ × ℕ | r + ε ≤ ‖x p.1 p.2 - β‖} := by
      ext p
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← not_lt,
        one_sub_lt_heavisideProbNorm_iff hlam, not_lt]
    rw [heq]
    exact h ε hε

private lemma exists_mem_pnsStatClusterSet_of_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → ℕ → E} {S : Set E} (hS : IsCompact S)
    (hpos : 0 < DoubleSequence.upperDoubleDensity {p : ℕ × ℕ | x p.1 p.2 ∈ S}) :
    ∃ x₀ ∈ S, x₀ ∈ pnsStatClusterSet (heavisideProbNorm E) x := by
  have hstep : ∀ k : ℕ, ∃ z ∈ S, 0 < DoubleSequence.upperDoubleDensity
      {p : ℕ × ℕ | ‖x p.1 p.2 - z‖ < 1 / ((k : ℝ) + 1)} := fun k ↦ by
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    rcases hS.elim_finite_subcover_image (fun z _ ↦ Metric.isOpen_ball (x := z) (ε := δ))
      (fun z hz ↦ Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self hδ⟩) with
      ⟨t, htS, ht_fin, hcov⟩
    let tf : Finset E := ht_fin.toFinset
    have hsub : {p : ℕ × ℕ | x p.1 p.2 ∈ S} ⊆
        ⋃ z ∈ tf, {p : ℕ × ℕ | ‖x p.1 p.2 - z‖ < δ} := by
      intro p hp
      rcases Set.mem_iUnion₂.mp (hcov hp) with ⟨z, hzt, hball⟩
      refine Set.mem_iUnion₂.mpr ⟨z, ht_fin.mem_toFinset.mpr hzt, ?_⟩
      simpa only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm] using hball
    have hsum_pos : 0 < ∑ z ∈ tf,
        DoubleSequence.upperDoubleDensity {p : ℕ × ℕ | ‖x p.1 p.2 - z‖ < δ} :=
      hpos.trans_le ((DoubleSequence.upperDoubleDensity_mono hsub).trans
        (DoubleSequence.upperDoubleDensity_biUnion_le tf _))
    by_contra! hall
    have hsum_le : ∑ z ∈ tf,
        DoubleSequence.upperDoubleDensity {p : ℕ × ℕ | ‖x p.1 p.2 - z‖ < δ} ≤ 0 :=
      Finset.sum_nonpos fun z hzt ↦ hall z (htS (ht_fin.mem_toFinset.mp hzt))
    exact absurd hsum_pos (not_lt.mpr hsum_le)
  choose c hcS hc_pos using hstep
  rcases hS.isSeqCompact hcS with ⟨x₀, hx₀S, φ, hφ, hlim⟩
  refine ⟨x₀, hx₀S, mem_pnsStatClusterSet_heaviside_iff.mpr fun ε hε ↦ ?_⟩
  have hε₂ : 0 < ε / 2 := half_pos hε
  rcases Metric.tendsto_atTop.mp hlim (ε / 2) hε₂ with ⟨k₁, hk₁⟩
  rcases exists_nat_one_div_lt hε₂ with ⟨k₂, hk₂⟩
  set k : ℕ := max k₁ k₂
  have hdist : ‖c (φ k) - x₀‖ < ε / 2 := by
    simpa only [Function.comp_apply, dist_eq_norm] using hk₁ k (le_max_left k₁ k₂)
  have hrad_le : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k₂ : ℝ) + 1) := by
    have hk₂_le : k₂ ≤ φ k := (le_max_right k₁ k₂).trans (hφ.id_le k)
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk₂_le 1)
  have hrad_lt : (1 : ℝ) / ((φ k : ℝ) + 1) < ε / 2 := hrad_le.trans_lt hk₂
  refine (hc_pos (φ k)).trans_le (DoubleSequence.upperDoubleDensity_mono fun p hp ↦ ?_)
  rw [Set.mem_ofPred_eq] at hp ⊢
  calc
    ‖x p.1 p.2 - x₀‖ = ‖(x p.1 p.2 - c (φ k)) + (c (φ k) - x₀)‖ := by congr 1; abel
    _ ≤ ‖x p.1 p.2 - c (φ k)‖ + ‖c (φ k) - x₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hp.trans hrad_lt) hdist
    _ = ε := add_halves ε

end HeavisideHelpers

/-! ### Finite-Dimensional Heaviside Union Characterization of the Rough Cluster Set -/

/-- On a finite-dimensional real normed space `E` equipped with `heavisideProbNorm E`, for `r ≥ 0`,
the `r`-rough statistical cluster set equals the union of metric closed balls of radius `r` around
ordinary statistical cluster points. -/
theorem pnsRoughStatClusterSet_heaviside_eq_iUnion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x : ℕ → ℕ → E) {r : ℝ} (hr : 0 ≤ r) :
    pnsRoughStatClusterSet (heavisideProbNorm E) x r =
      ⋃ x₀ ∈ pnsStatClusterSet (heavisideProbNorm E) x, Metric.closedBall x₀ r := by
  refine Set.Subset.antisymm ?_ ?_
  · intro γ hγ
    have hstep : ∀ k : ℕ, ∃ z ∈ Metric.closedBall γ (r + 1 / ((k : ℝ) + 1)),
        z ∈ pnsStatClusterSet (heavisideProbNorm E) x := fun k ↦ by
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hpos := (mem_pnsRoughStatClusterSet_heaviside_iff.mp hγ) (1 / ((k : ℝ) + 1)) hk_pos
      have hsub : {p : ℕ × ℕ | ‖x p.1 p.2 - γ‖ < r + 1 / ((k : ℝ) + 1)} ⊆
          {p : ℕ × ℕ | x p.1 p.2 ∈ Metric.closedBall γ (r + 1 / ((k : ℝ) + 1))} := by
        intro p hp
        rw [Set.mem_ofPred_eq] at hp
        simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm] using hp.le
      exact exists_mem_pnsStatClusterSet_of_isCompact
        (isCompact_closedBall γ (r + 1 / ((k : ℝ) + 1)))
        (hpos.trans_le (DoubleSequence.upperDoubleDensity_mono hsub))
    choose z hz_ball hz_cl using hstep
    have hz_bdd : ∀ k : ℕ, z k ∈ Metric.closedBall γ (r + 1) := fun k ↦ by
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact Metric.closedBall_subset_closedBall (by linarith) (hz_ball k)
    rcases (isCompact_closedBall γ (r + 1)).isSeqCompact hz_bdd with ⟨x₀, -, φ, hφ, hlim⟩
    have hclosed : IsClosed (pnsStatClusterSet (heavisideProbNorm E) x) := by
      have hc := isClosed_pnsRoughStatClusterSet
        (instIsProbabilisticNormHeavisideProbNormGodel E) x 0
      rwa [pnsTopology_heavisideProbNorm_eq E, pnsRoughStatClusterSet_zero] at hc
    have hx₀_cl : x₀ ∈ pnsStatClusterSet (heavisideProbNorm E) x :=
      hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hz_cl (φ k))
    have hinv_zero : Filter.Tendsto (fun k : ℕ ↦ r + 1 / ((φ k : ℝ) + 1))
        Filter.atTop (𝓝 (r + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      exact Filter.tendsto_atTop_add_const_right Filter.atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    rw [add_zero] at hinv_zero
    have hdist_lim : Filter.Tendsto (fun k : ℕ ↦ dist (z (φ k)) γ)
        Filter.atTop (𝓝 (dist x₀ γ)) :=
      hlim.dist tendsto_const_nhds
    have hdist_le : dist x₀ γ ≤ r :=
      le_of_tendsto_of_tendsto' hdist_lim hinv_zero fun k ↦
        Metric.mem_closedBall.mp (hz_ball (φ k))
    exact Set.mem_iUnion₂.mpr ⟨x₀, hx₀_cl, Metric.mem_closedBall'.mpr hdist_le⟩
  · have hsub := iUnion_forall_pos_eq_one_subset_pnsRoughStatClusterSet
      (instIsProbabilisticNormHeavisideProbNormGodel E) x hr
    refine Set.Subset.trans ?_ hsub
    refine Set.iUnion₂_mono fun x₀ _ ↦ ?_
    rw [setOf_forall_pos_heavisideProbNorm_eq_one]

/-! ### Rough Statistical Double Limit Set vs Statistical Cluster Points -/

section RoughLimitVsCluster

private lemma eq_one_of_mem_limSet_of_mem_clusterSet {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ϑ : X → ℝ → ℝ} {T : TNorm} (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {y z : X}
    (hy : y ∈ pnsRoughStatDoubleLimSet ϑ x r₁) (hz : z ∈ pnsRoughStatClusterSet ϑ x r₂)
    {ε : ℝ} (hε : 0 < ε) : ϑ (y - z) (r₁ + r₂ + ε) = 1 := by
  refine le_antisymm (hϑ.le_one (y - z) (r₁ + r₂ + ε)) ?_
  by_contra! hlt
  set lam : ℝ := (1 - ϑ (y - z) (r₁ + r₂ + ε)) / 2
  have hnonneg : 0 ≤ ϑ (y - z) (r₁ + r₂ + ε) := hϑ.nonneg (y - z) (r₁ + r₂ + ε)
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [lam]
    exact ⟨by linarith, by linarith⟩
  have hlt_lam : ϑ (y - z) (r₁ + r₂ + ε) < 1 - lam := by
    dsimp only [lam]
    linarith
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hK₁ : DoubleSequence.HasDoubleDensity
      {p : ℕ × ℕ | ϑ (x p.1 p.2 - y) (r₁ + ε / 2) ≤ 1 - s} 0 :=
    (pnsRoughStatDoubleTendsto_iff.mp (mem_pnsRoughStatDoubleLimSet_iff.mp hy)) (ε / 2) hε₂ s hs
  have hK₂ : 0 < DoubleSequence.upperDoubleDensity
      {p : ℕ × ℕ | 1 - s < ϑ (x p.1 p.2 - z) (r₂ + ε / 2)} :=
    (mem_pnsRoughStatClusterSet_iff_pos_upperDoubleDensity.mp hz) (ε / 2) hε₂ s hs
  obtain ⟨p, hp₂, hp₁⟩ :=
    DoubleSequence.exists_mem_not_mem_of_pos_upperDoubleDensity_of_zero hK₂ hK₁
  rw [Set.mem_ofPred_eq] at hp₂
  rw [Set.mem_ofPred_eq, not_le] at hp₁
  have hp₁' : 1 - s < ϑ (y - x p.1 p.2) (r₁ + ε / 2) := by
    rwa [hϑ.sub_comm]
  have hsum := htri (y - x p.1 p.2) (x p.1 p.2 - z) (by linarith) (by linarith) hp₁' hp₂
  have hvec : (y - x p.1 p.2) + (x p.1 p.2 - z) = y - z := by abel
  have hrad : (r₁ + ε / 2) + (r₂ + ε / 2) = r₁ + r₂ + ε := by ring
  rw [hvec, hrad] at hsum
  exact absurd hsum (not_lt.mpr hlt_lam.le)

/-- Symmetry of set-indexed intersections of `{y | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1}` over
`pnsStatClusterSet ϑ x`. -/
theorem iInter_forall_pos_eq_one_eq_setOf_subset {X : Type*} [Sub X] (ϑ : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) :
    (⋂ x₀ ∈ pnsStatClusterSet ϑ x, {y : X | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1}) =
      {y₀ : X | pnsStatClusterSet ϑ x ⊆ {x₀ : X | ∀ ε > 0, ϑ (y₀ - x₀) (r + ε) = 1}} := by
  ext y₀
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.subset_def]

section ProbabilisticNormedSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- For `r ≥ 0` and any statistical cluster point `x₀ ∈ pnsStatClusterSet ϑ x`, every `r`-rough
statistical double limit `y` satisfies `ϑ (y - x₀) (r + ε) = 1` for all `ε > 0`. -/
theorem pnsRoughStatDoubleLimSet_subset_forall_pos_eq_one (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {x₀ : X} (hx₀ : x₀ ∈ pnsStatClusterSet ϑ x) :
    pnsRoughStatDoubleLimSet ϑ x r ⊆ {y : X | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1} := by
  intro y hy ε hε
  have hx₀' : x₀ ∈ pnsRoughStatClusterSet ϑ x 0 := by
    rwa [pnsRoughStatClusterSet_zero]
  simpa only [add_zero] using eq_one_of_mem_limSet_of_mem_clusterSet hϑ hr le_rfl hy hx₀' hε

/-- For `r ≥ 0`, `x₀ ∈ pnsStatClusterSet ϑ x`, `ε > 0`, and `lam ∈ (0, 1)`, the `r`-rough
statistical double limit set is contained in `pnsClosedBall ϑ x₀ lam (r + ε)`. -/
theorem pnsRoughStatDoubleLimSet_subset_pnsClosedBall_add (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {x₀ : X} (hx₀ : x₀ ∈ pnsStatClusterSet ϑ x)
    {ε : ℝ} (hε : 0 < ε) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    pnsRoughStatDoubleLimSet ϑ x r ⊆ pnsClosedBall ϑ x₀ lam (r + ε) := by
  intro y hy
  rw [mem_pnsClosedBall_iff, pnsRoughStatDoubleLimSet_subset_forall_pos_eq_one hϑ hr hx₀ hy ε hε]
  linarith [hlam.1]

/-- In a probabilistic normed space, the intersection of closed balls `pnsClosedBall ϑ x₀ lam r`
over `x₀ ∈ pnsStatClusterSet ϑ x` equals `{y₀ | pnsStatClusterSet ϑ x ⊆ pnsClosedBall ϑ y₀ lam r}`.
-/
theorem iInter_pnsClosedBall_eq_setOf_subset (hϑ : IsProbabilisticNorm ϑ T)
    (x : ℕ → ℕ → X) (lam r : ℝ) :
    (⋂ x₀ ∈ pnsStatClusterSet ϑ x, pnsClosedBall ϑ x₀ lam r) =
      {y₀ : X | pnsStatClusterSet ϑ x ⊆ pnsClosedBall ϑ y₀ lam r} := by
  ext y₀
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.subset_def, mem_pnsClosedBall_comm hϑ _ y₀]

/-- For `r ≥ 0`, the `r`-rough statistical double limit set is contained in the intersection over
`x₀ ∈ pnsStatClusterSet ϑ x` of `{y | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1}`. -/
theorem pnsRoughStatDoubleLimSet_subset_iInter_forall_pos_eq_one
    (hϑ : IsProbabilisticNorm ϑ T) (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    pnsRoughStatDoubleLimSet ϑ x r ⊆
      ⋂ x₀ ∈ pnsStatClusterSet ϑ x, {y : X | ∀ ε > 0, ϑ (y - x₀) (r + ε) = 1} :=
  Set.subset_iInter₂ fun _ hx₀ ↦ pnsRoughStatDoubleLimSet_subset_forall_pos_eq_one hϑ hr hx₀

end ProbabilisticNormedSpace

/-- On a finite-dimensional real normed space `E` equipped with `heavisideProbNorm E`, for `r ≥ 0`
and any statistically bounded double sequence `x`, the `r`-rough statistical double limit set equals
the intersection of metric closed balls `Metric.closedBall x₀ r` over
`x₀ ∈ pnsStatClusterSet (heavisideProbNorm E) x`. -/
theorem pnsRoughStatDoubleLimSet_heaviside_eq_iInter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : ℕ → ℕ → E} {r : ℝ} (hr : 0 ≤ r)
    (hx : IsPnsStatBounded (heavisideProbNorm E) x) :
    pnsRoughStatDoubleLimSet (heavisideProbNorm E) x r =
      ⋂ x₀ ∈ pnsStatClusterSet (heavisideProbNorm E) x, Metric.closedBall x₀ r := by
  refine Set.Subset.antisymm ?_ ?_
  · refine (pnsRoughStatDoubleLimSet_subset_iInter_forall_pos_eq_one
      (instIsProbabilisticNormHeavisideProbNormGodel E) x hr).trans ?_
    refine Set.iInter₂_mono fun x₀ _ ↦ ?_
    rw [setOf_forall_pos_heavisideProbNorm_eq_one]
  · intro γ hγ
    by_contra hnot
    rw [mem_pnsRoughStatDoubleLimSet_heaviside_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε, h_not_zero⟩
    have hA : 0 < DoubleSequence.upperDoubleDensity {p : ℕ × ℕ | r + ε ≤ ‖x p.1 p.2 - γ‖} :=
      DoubleSequence.not_hasDoubleDensity_zero_iff_pos_upperDoubleDensity.mp h_not_zero
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases (isPnsStatBounded_iff.mp hx) (1 / 2) hhalf with ⟨G, hG, hB_raw⟩
    have hB : DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | G ≤ ‖x p.1 p.2‖} 0 := by
      have heq : {p : ℕ × ℕ | heavisideProbNorm E (x p.1 p.2) G ≤ 1 - (1 / 2 : ℝ)} =
          {p : ℕ × ℕ | G ≤ ‖x p.1 p.2‖} := by
        ext p
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← not_lt,
          one_sub_lt_heavisideProbNorm_iff hhalf, not_lt]
      rwa [heq] at hB_raw
    have hsdiff := DoubleSequence.pos_upperDoubleDensity_sdiff_of_zero hA hB
    set S : Set E := Metric.closedBall (0 : E) G \ Metric.ball γ (r + ε)
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : E) G).diff Metric.isOpen_ball
    have hsub : {p : ℕ × ℕ | r + ε ≤ ‖x p.1 p.2 - γ‖} \ {p : ℕ × ℕ | G ≤ ‖x p.1 p.2‖} ⊆
        {p : ℕ × ℕ | x p.1 p.2 ∈ S} := by
      rintro p ⟨hpA, hpB⟩
      rw [Set.mem_ofPred_eq] at hpA
      rw [Set.mem_ofPred_eq, not_le] at hpB
      refine ⟨?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hpB.le
      · rw [Metric.mem_ball, dist_eq_norm, not_lt]
        exact hpA
    rcases exists_mem_pnsStatClusterSet_of_isCompact hS_compact
      (hsdiff.trans_le (DoubleSequence.upperDoubleDensity_mono hsub)) with ⟨x₀, hx₀S, hx₀_cl⟩
    have hγ_ball : γ ∈ Metric.closedBall x₀ r := Set.mem_iInter₂.mp hγ x₀ hx₀_cl
    have hx₀_ball : x₀ ∈ Metric.ball γ (r + ε) := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall'.mp hγ_ball).trans_lt (by linarith)
    exact hx₀S.2 hx₀_ball

end RoughLimitVsCluster

/-! ### Statistically Convergent Double Sequences -/

section StatConvergent

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- For `r ≥ 0`, if `x` converges statistically to `ζ`, then `pnsRoughStatDoubleLimSet ϑ x r`
equals `{y | ∀ ε > 0, ϑ (y - ζ) (r + ε) = 1}`. -/
theorem pnsRoughStatDoubleLimSet_eq_of_pnsStatDoubleTendsto (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {ζ : X} (hx : PnsStatDoubleTendsto ϑ x ζ) :
    pnsRoughStatDoubleLimSet ϑ x r = {y : X | ∀ ε > 0, ϑ (y - ζ) (r + ε) = 1} := by
  refine Set.Subset.antisymm
    (pnsRoughStatDoubleLimSet_subset_forall_pos_eq_one hϑ hr hx.mem_pnsStatClusterSet) ?_
  intro y hy
  rw [Set.mem_ofPred_eq] at hy
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff]
  intro ε hε lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hY : DoubleSequence.HasDoubleDensity
      {p : ℕ × ℕ | ϑ (x p.1 p.2 - ζ) (ε / 2) ≤ 1 - s} 0 :=
    (pnsStatDoubleTendsto_iff.mp hx) (ε / 2) hε₂ s hs
  have hζy : 1 - s < ϑ (ζ - y) (r + ε / 2) := by
    rw [hϑ.sub_comm, hy (ε / 2) hε₂]
    linarith [hs.1]
  refine hY.zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  by_contra! hgt
  have hsum := htri (x p.1 p.2 - ζ) (ζ - y) hε₂.le (by linarith) hgt hζy
  have hvec : (x p.1 p.2 - ζ) + (ζ - y) = x p.1 p.2 - y := by abel
  have hrad : ε / 2 + (r + ε / 2) = r + ε := by ring
  rw [hvec, hrad] at hsum
  exact absurd hsum (not_lt.mpr hp)

/-- If a double sequence `x` converges statistically to `η` in a probabilistic normed space, then
its ordinary statistical cluster point set is `{η}`. -/
theorem pnsStatClusterSet_eq_singleton_of_pnsStatDoubleTendsto
    (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → X} {η : X}
    (hx : PnsStatDoubleTendsto ϑ x η) :
    pnsStatClusterSet ϑ x = {η} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hx.mem_pnsStatClusterSet)
  intro ξ hξ
  have hη : η ∈ pnsRoughStatDoubleLimSet ϑ x 0 :=
    mem_pnsRoughStatDoubleLimSet_iff.mpr (pnsRoughStatDoubleTendsto_zero_iff.mpr hx)
  have hall := pnsRoughStatDoubleLimSet_subset_forall_pos_eq_one hϑ le_rfl hξ hη
  rw [Set.mem_ofPred_eq] at hall
  have hzero : η - ξ = 0 := (hϑ.forall_pos_eq_one_iff (η - ξ)).mp fun t ht ↦ by
    simpa only [zero_add] using hall t ht
  exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hzero).symm

/-- For `r ≥ 0`, if a double sequence `x` converges statistically to `η` in a probabilistic normed
space, then `pnsRoughStatClusterSet ϑ x r = pnsRoughStatDoubleLimSet ϑ x r`. -/
theorem pnsRoughStatClusterSet_eq_pnsRoughStatDoubleLimSet_of_pnsStatDoubleTendsto
    (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {η : X}
    (hx : PnsStatDoubleTendsto ϑ x η) :
    pnsRoughStatClusterSet ϑ x r = pnsRoughStatDoubleLimSet ϑ x r := by
  refine Set.Subset.antisymm ?_ (pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet ϑ x r)
  rw [pnsRoughStatDoubleLimSet_eq_of_pnsStatDoubleTendsto hϑ hr hx]
  intro γ hγ
  rw [Set.mem_ofPred_eq]
  intro ε hε
  have hη : η ∈ pnsRoughStatDoubleLimSet ϑ x 0 :=
    mem_pnsRoughStatDoubleLimSet_iff.mpr (pnsRoughStatDoubleTendsto_zero_iff.mpr hx)
  rw [hϑ.sub_comm]
  simpa only [zero_add] using eq_one_of_mem_limSet_of_mem_clusterSet hϑ le_rfl hr hη hγ hε

end StatConvergent

/-- For `r ≥ 0`, if `x` converges statistically to `ζ` with respect to `heavisideProbNorm E`, then
`pnsRoughStatDoubleLimSet (heavisideProbNorm E) x r = Metric.closedBall ζ r`. -/
theorem pnsRoughStatDoubleLimSet_heaviside_eq_closedBall_of_pnsStatDoubleTendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → ℕ → E} {r : ℝ}
    (hr : 0 ≤ r) {ζ : E} (hx : PnsStatDoubleTendsto (heavisideProbNorm E) x ζ) :
    pnsRoughStatDoubleLimSet (heavisideProbNorm E) x r = Metric.closedBall ζ r := by
  rw [pnsRoughStatDoubleLimSet_eq_of_pnsStatDoubleTendsto
    (instIsProbabilisticNormHeavisideProbNormGodel E) hr hx,
    setOf_forall_pos_heavisideProbNorm_eq_one]

end Papers.arxiv_2302_11142
