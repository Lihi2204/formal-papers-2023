module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahel Torkamani, Javad B. Ebrahimi,
   Parastoo Sadeghi, Rafael G. L. D'Oliveira, Muriel Médard, "Optimal Binary Differential
   Privacy via Graphs", arXiv:2310.20486 (v1), https://arxiv.org/abs/2310.20486. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20486.OptimalExtensions

/-!
# Worked Examples and Compiled-Source Discrepancy Counterexamples

This module formalizes Examples 1, 2, and 3 from Torkamani, Ebrahimi, Sadeghi, D'Oliveira, and
Médard, *Optimal Binary Differential Privacy via Graphs* (`arXiv:2310.20486v1`), together with
machine-checked counterexamples on genuine carriers for the three mathematical errata present in
the compiled LaTeX source (`JSAIT_Running_File.tex`).

## Main declarations

- `Papers.arxiv_2310_20486.exampleOneGraph`,
  `Papers.arxiv_2310_20486.exampleOneColoring`,
  `Papers.arxiv_2310_20486.exampleOneMech₁`,
  `Papers.arxiv_2310_20486.exampleOneMech₂`,
  `Papers.arxiv_2310_20486.exampleOne_incomparable`: Example 1 (Section II.A, p. 3) exhibiting
  two $(\ln 2, 0.1)$-DP mechanisms on $P_2$ that are incomparable under utility dominance and
  separated by two reasonable utility functions.
- `Papers.arxiv_2310_20486.figTwoGraph`, `Papers.arxiv_2310_20486.figTwoColoring`,
  `Papers.arxiv_2310_20486.exampleTwoNonHittingSet`,
  `Papers.arxiv_2310_20486.exampleTwoPartial`,
  `Papers.arxiv_2310_20486.exampleTwoMech₁`,
  `Papers.arxiv_2310_20486.exampleTwoMech₂`,
  `Papers.arxiv_2310_20486.not_isBoundaryHittingSet_exampleTwo`,
  `Papers.arxiv_2310_20486.exampleTwo_incomparable_and_maximal`: Example 2
  (`\label{ex: counter}`, Figure 2) showing that when $A = \{v_3\}$ is not a boundary-hitting set
  on $P_4$, a partial mechanism can admit two distinct globally optimal (hence maximal)
  $(\ln 2, 0)$-DP extensions.
- `Papers.arxiv_2310_20486.exampleThreeHittingSet`,
  `Papers.arxiv_2310_20486.exampleThreePartial`,
  `Papers.arxiv_2310_20486.exampleThreeHittingSet_isBoundaryHittingSet`,
  `Papers.arxiv_2310_20486.exampleThree_dpUpperBound_values`,
  `Papers.arxiv_2310_20486.exampleThree_optimalExtension`: Example 3
  (`\label{ex: algorithm}`, Figure 2) tracing `optimalExtensionAlg` and `singleVertexExtensionAlg`
  on $P_4$ with $\mathcal{H}_T = \{v_1, v_4\}$.
- `Papers.arxiv_2310_20486.unclampedBalancedOptimalProb`,
  `Papers.arxiv_2310_20486.erratum_corBalanced_unclamped_counterexample`: counterexample on
  $P_4$ showing that Corollary `\ref{cor:balanced}` requires an outer $\min(1, \cdot)$ clamp.
- `Papers.arxiv_2310_20486.rawSwitchStep`, `Papers.arxiv_2310_20486.rawDpUpperBound`,
  `Papers.arxiv_2310_20486.erratum_propSingle_unclampedTau_counterexample`: counterexample on
  $P_2$ showing that `\eqref{eq:tau0}` in Definition `\ref{def:UB}` and Proposition
  `\ref{prop: single}` requires clamping $\tau \ge 0$.
- `Papers.arxiv_2310_20486.erratum_lemUBsufficient_reversed_counterexample`: counterexample on
  $(L_{\mathrm{DP}}, U_{\mathrm{DP}})$ at $(\ln 2, 0)$ refuting the reversed inequalities in
  Lemma `\ref{lem:UBsufficient}`.

## Source correspondence

Corresponds to `JSAIT_Running_File.tex` (`arXiv:2310.20486v1`):
- Section II.A, Example 1 (p. 3): `exampleOneGraph`–`exampleOne_incomparable`.
- Section II.B, Definition `\ref{def:UB}` (`\eqref{eq:tau0}`) & Proposition `\ref{prop: single}`:
  `rawSwitchStep`, `rawDpUpperBound`, `erratum_propSingle_unclampedTau_counterexample`.
- Section II.C, Example `\ref{ex: counter}` (Figure 2): `figTwoGraph`–
  `exampleTwo_incomparable_and_maximal`.
- Section II.C, Corollary `\ref{cor:balanced}`: `unclampedBalancedOptimalProb`,
  `erratum_corBalanced_unclamped_counterexample`.
- Section II.D, Example `\ref{ex: algorithm}` (Figure 2): `exampleThreeHittingSet`–
  `exampleThree_optimalExtension`.
- Section III.A, Lemma `\ref{lem:UBsufficient}`:
  `erratum_lemUBsufficient_reversed_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations of the three source
errata verified in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_20486

open InformationTheory ProbabilityTheory SimpleGraph

private lemma natAbs_val_sub_le_pathWalk_length {n : ℕ} :
    ∀ {u v : Fin n} (p : (pathGraph n).Walk u v),
      Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ p.length
  | _, _, .nil => by simp
  | _, _, @Walk.cons _ _ _ w _ hadj q => by
      rw [pathGraph_adj] at hadj
      rw [Walk.length_cons]
      have ih := natAbs_val_sub_le_pathWalk_length q
      omega

private lemma pathGraph_four_dist_0_3 : (pathGraph 4).dist 0 3 = 3 := by
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have hle : (pathGraph 4).dist 0 3 ≤ 3 := by
    simpa using dist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)))
  have hge : 3 ≤ (pathGraph 4).dist 0 3 := by
    obtain ⟨p, hp⟩ := (connected_pathGraph_add_one 3).exists_walk_length_eq_dist 0 3
    have hnat := natAbs_val_sub_le_pathWalk_length p
    rw [hp] at hnat
    simpa using hnat
  omega

private lemma pathGraph_four_dist_0_2 : (pathGraph 4).dist 0 2 = 2 := by
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have hle : (pathGraph 4).dist 0 2 ≤ 2 := by
    simpa using dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  have hge : 2 ≤ (pathGraph 4).dist 0 2 := by
    obtain ⟨p, hp⟩ := (connected_pathGraph_add_one 3).exists_walk_length_eq_dist 0 2
    have hnat := natAbs_val_sub_le_pathWalk_length p
    rw [hp] at hnat
    simpa using hnat
  omega

private lemma pathGraph_four_dist_1_3 : (pathGraph 4).dist 1 3 = 2 := by
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have hle : (pathGraph 4).dist 1 3 ≤ 2 := by
    simpa using dist_le (Walk.cons h12 (Walk.cons h23 Walk.nil))
  have hge : 2 ≤ (pathGraph 4).dist 1 3 := by
    obtain ⟨p, hp⟩ := (connected_pathGraph_add_one 3).exists_walk_length_eq_dist 1 3
    have hnat := natAbs_val_sub_le_pathWalk_length p
    rw [hp] at hnat
    simpa using hnat
  omega

/-! ### Incomparable Mechanisms and Reasonable Utilities on $P_2$ -/

/-- Two-vertex path graph $P_2$ (`V = {0, 1}` indexed as `Fin 2`). -/
def exampleOneGraph : SimpleGraph (Fin 2) := pathGraph 2

/-- True query coloring $T(0) = \texttt{blue}$, $T(1) = \texttt{red}$ on $P_2$. -/
def exampleOneColoring (i : Fin 2) : BinaryColor :=
  if i.1 = 0 then .blue else .red

/-- First $(\ln 2, 0.1)$-DP mechanism $\mathcal{M}_1$ on $P_2$:
$\Pr[\mathcal{M}_1(0) = \texttt{blue}] = 0.58$ and $\Pr[\mathcal{M}_1(1) = \texttt{red}] = 0.76$. -/
noncomputable def exampleOneMech₁ (i : Fin 2) (c : BinaryColor) : ℝ :=
  if i.1 = 0 then (if c = .blue then 29 / 50 else 21 / 50)
  else (if c = .red then 19 / 25 else 6 / 25)

/-- Second $(\ln 2, 0.1)$-DP mechanism $\mathcal{M}_2$ on $P_2$:
$\Pr[\mathcal{M}_2(0) = \texttt{blue}] = 0.64$ and $\Pr[\mathcal{M}_2(1) = \texttt{red}] = 0.73$. -/
noncomputable def exampleOneMech₂ (i : Fin 2) (c : BinaryColor) : ℝ :=
  if i.1 = 0 then (if c = .blue then 16 / 25 else 9 / 25)
  else (if c = .red then 73 / 100 else 27 / 100)

/-- Witness pair of valid $(\ln 2, 1/10)$-DP mechanisms on $P_2$ that are mutually incomparable
under `UtilityDominates` and are ranked oppositely by the two reasonable utility functions
$\mathcal{U}_1[\mathcal{M}] = \Pr[\mathcal{M}(0) = \texttt{blue}]$ and
$\mathcal{U}_2[\mathcal{M}] = \Pr[\mathcal{M}(1) = \texttt{red}]$. -/
theorem exampleOne_incomparable :
    ∃ (h₁ : IsDiscreteMarkovKernel exampleOneMech₁ ∧
          IsApproxDP exampleOneGraph.Adj exampleOneMech₁ (Real.log 2) (1 / 10))
      (h₂ : IsDiscreteMarkovKernel exampleOneMech₂ ∧
          IsApproxDP exampleOneGraph.Adj exampleOneMech₂ (Real.log 2) (1 / 10)),
      ¬ UtilityDominates exampleOneColoring exampleOneMech₁ exampleOneMech₂ ∧
      ¬ UtilityDominates exampleOneColoring exampleOneMech₂ exampleOneMech₁ ∧
      ∃ U₁ U₂ : dpMechanisms BinaryColor exampleOneGraph (Real.log 2) (1 / 10) → ℝ,
        IsReasonableUtility exampleOneGraph exampleOneColoring (Real.log 2) (1 / 10) U₁ ∧
        IsReasonableUtility exampleOneGraph exampleOneColoring (Real.log 2) (1 / 10) U₂ ∧
        U₁ ⟨exampleOneMech₁, h₁⟩ < U₁ ⟨exampleOneMech₂, h₂⟩ ∧
        U₂ ⟨exampleOneMech₂, h₂⟩ < U₂ ⟨exampleOneMech₁, h₁⟩ := by
  have hM₁ : IsDiscreteMarkovKernel exampleOneMech₁ := fun i ↦ by
    rw [isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · fin_cases i <;> cases c <;> simp [exampleOneMech₁] <;> norm_num
    · rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)]
      fin_cases i <;> simp [exampleOneMech₁] <;> norm_num
  have hM₂ : IsDiscreteMarkovKernel exampleOneMech₂ := fun i ↦ by
    rw [isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · fin_cases i <;> cases c <;> simp [exampleOneMech₂] <;> norm_num
    · rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)]
      fin_cases i <;> simp [exampleOneMech₂] <;> norm_num
  have hε : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hδ : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hDP₁ : IsApproxDP exampleOneGraph.Adj exampleOneMech₁ (Real.log 2) (1 / 10) := by
    rw [isApproxDP_binary_iff exampleOneGraph exampleOneMech₁ hM₁ hε hδ]
    intro u v hadj
    rw [exampleOneGraph, pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj ⊢ <;>
      simp [exampleOneMech₁, hexp] <;> norm_num
  have hDP₂ : IsApproxDP exampleOneGraph.Adj exampleOneMech₂ (Real.log 2) (1 / 10) := by
    rw [isApproxDP_binary_iff exampleOneGraph exampleOneMech₂ hM₂ hε hδ]
    intro u v hadj
    rw [exampleOneGraph, pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj ⊢ <;>
      simp [exampleOneMech₂, hexp] <;> norm_num
  have hndom₁₂ : ¬ UtilityDominates exampleOneColoring exampleOneMech₁ exampleOneMech₂ := by
    intro hdom
    have h0 := hdom 0
    simp [exampleOneColoring, exampleOneMech₁, exampleOneMech₂] at h0
    norm_num at h0
  have hndom₂₁ : ¬ UtilityDominates exampleOneColoring exampleOneMech₂ exampleOneMech₁ := by
    intro hdom
    have h1 := hdom 1
    simp [exampleOneColoring, exampleOneMech₁, exampleOneMech₂] at h1
    norm_num at h1
  refine ⟨⟨hM₁, hDP₁⟩, ⟨hM₂, hDP₂⟩, hndom₁₂, hndom₂₁,
    fun M ↦ M.1 0 .blue, fun M ↦ M.1 1 .red, ?_, ?_, ?_, ?_⟩
  · intro M₁ M₂ hdom
    simpa [exampleOneColoring] using hdom 0
  · intro M₁ M₂ hdom
    simpa [exampleOneColoring] using hdom 1
  · simp [exampleOneMech₁, exampleOneMech₂]
    norm_num
  · simp [exampleOneMech₁, exampleOneMech₂]
    norm_num

/-! ### Non-Boundary-Hitting Set Counterexample on $P_4$ -/

/-- Four-vertex path graph $P_4$ (`v₁..v₄` indexed as `Fin 4`). -/
def figTwoGraph : SimpleGraph (Fin 4) := pathGraph 4

/-- True query coloring on `figTwoGraph`: `T 0 = T 3 = red` and `T 1 = T 2 = blue`. -/
def figTwoColoring (i : Fin 4) : BinaryColor :=
  if i.1 = 1 ∨ i.1 = 2 then .blue else .red

/-- Singleton vertex set $A = \{v_3\} = \{2\}$ on `figTwoGraph`. -/
def exampleTwoNonHittingSet : Set (Fin 4) := {2}

/-- Uniform partial mechanism $\mathcal{M}'$ on $\{v_3\}$ assigning probability $1/2$ to both
colors. -/
noncomputable def exampleTwoPartial (_ : exampleTwoNonHittingSet) (_ : BinaryColor) : ℝ := 1 / 2

/-- First maximal $(\ln 2, 0)$-DP extension $\mathcal{M}_1$ on $P_4$, with $\texttt{blue}$
probabilities $(1/2, 3/4, 1/2, 1/4)$. -/
noncomputable def exampleTwoMech₁ (i : Fin 4) (c : BinaryColor) : ℝ :=
  let p : ℝ :=
    if i.1 = 0 then 1 / 2 else if i.1 = 1 then 3 / 4 else if i.1 = 2 then 1 / 2 else 1 / 4
  if c = .blue then p else 1 - p

/-- Second maximal $(\ln 2, 0)$-DP extension $\mathcal{M}_2$ on $P_4$, with $\texttt{blue}$
probabilities $(1/8, 1/4, 1/2, 1/4)$. -/
noncomputable def exampleTwoMech₂ (i : Fin 4) (c : BinaryColor) : ℝ :=
  let p : ℝ :=
    if i.1 = 0 then 1 / 8 else if i.1 = 1 then 1 / 4 else if i.1 = 2 then 1 / 2 else 1 / 4
  if c = .blue then p else 1 - p

/-- Witness showing that $A = \{v_3\}$ is not a boundary-hitting set of `figTwoGraph` because it
misses both endpoints of the boundary edge $(v_1, v_2) = (0, 1)$. -/
theorem not_isBoundaryHittingSet_exampleTwo :
    ¬ figTwoGraph.IsBoundaryHittingSet figTwoColoring exampleTwoNonHittingSet := by
  intro hH
  have hadj : figTwoGraph.Adj 0 1 := by simp [figTwoGraph, pathGraph_adj]
  have hT : figTwoColoring 0 ≠ figTwoColoring 1 := by decide
  rcases hH hadj hT with h | h <;> simp [exampleTwoNonHittingSet] at h

/-- Witness showing that `exampleTwoMech₁` and `exampleTwoMech₂` are both $(\ln 2, 0)$-DP
extensions of `exampleTwoPartial` on $A = \{v_3\}$ that are mutually incomparable under
`UtilityDominates`, and each is a globally optimal (maximal) mechanism in
`dpMechanisms BinaryColor figTwoGraph (Real.log 2) 0`. -/
theorem exampleTwo_incomparable_and_maximal :
    IsDiscreteMarkovKernel exampleTwoMech₁ ∧
      IsDiscreteMarkovKernel exampleTwoMech₂ ∧
      restrictKernel exampleTwoMech₁ exampleTwoNonHittingSet = exampleTwoPartial ∧
      restrictKernel exampleTwoMech₂ exampleTwoNonHittingSet = exampleTwoPartial ∧
      ¬ UtilityDominates figTwoColoring exampleTwoMech₁ exampleTwoMech₂ ∧
      ¬ UtilityDominates figTwoColoring exampleTwoMech₂ exampleTwoMech₁ ∧
      IsGlobalOptimalMechanism figTwoGraph figTwoColoring (Real.log 2) 0 exampleTwoMech₁ ∧
      IsGlobalOptimalMechanism figTwoGraph figTwoColoring (Real.log 2) 0 exampleTwoMech₂ := by
  have hM₁ : IsDiscreteMarkovKernel exampleTwoMech₁ := fun i ↦ by
    rw [isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · fin_cases i <;> cases c <;> simp [exampleTwoMech₁] <;> norm_num
    · rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)]
      fin_cases i <;> simp [exampleTwoMech₁]
  have hM₂ : IsDiscreteMarkovKernel exampleTwoMech₂ := fun i ↦ by
    rw [isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · fin_cases i <;> cases c <;> simp [exampleTwoMech₂] <;> norm_num
    · rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)]
      fin_cases i <;> simp [exampleTwoMech₂]
  have hε : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hDP₁ : IsApproxDP figTwoGraph.Adj exampleTwoMech₁ (Real.log 2) 0 := by
    rw [isApproxDP_binary_iff figTwoGraph exampleTwoMech₁ hM₁ hε le_rfl]
    intro u v hadj
    rw [figTwoGraph, pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj ⊢ <;>
      simp [exampleTwoMech₁, hexp] <;> norm_num
  have hDP₂ : IsApproxDP figTwoGraph.Adj exampleTwoMech₂ (Real.log 2) 0 := by
    rw [isApproxDP_binary_iff figTwoGraph exampleTwoMech₂ hM₂ hε le_rfl]
    intro u v hadj
    rw [figTwoGraph, pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj ⊢ <;>
      simp [exampleTwoMech₂, hexp] <;> norm_num
  have hres₁ : restrictKernel exampleTwoMech₁ exampleTwoNonHittingSet = exampleTwoPartial := by
    ext ⟨u, hu⟩ c
    rw [exampleTwoNonHittingSet, Set.mem_singleton_iff] at hu
    subst hu
    cases c
    · simp [restrictKernel_apply, exampleTwoMech₁, exampleTwoPartial]
    · simp [restrictKernel_apply, exampleTwoMech₁, exampleTwoPartial]
      norm_num
  have hres₂ : restrictKernel exampleTwoMech₂ exampleTwoNonHittingSet = exampleTwoPartial := by
    ext ⟨u, hu⟩ c
    rw [exampleTwoNonHittingSet, Set.mem_singleton_iff] at hu
    subst hu
    cases c
    · simp [restrictKernel_apply, exampleTwoMech₂, exampleTwoPartial]
    · simp [restrictKernel_apply, exampleTwoMech₂, exampleTwoPartial]
      norm_num
  have hndom₁₂ : ¬ UtilityDominates figTwoColoring exampleTwoMech₁ exampleTwoMech₂ := by
    intro hdom
    have h0 := hdom 0
    simp [figTwoColoring, exampleTwoMech₁, exampleTwoMech₂] at h0
    norm_num at h0
  have hndom₂₁ : ¬ UtilityDominates figTwoColoring exampleTwoMech₂ exampleTwoMech₁ := by
    intro hdom
    have h1 := hdom 1
    simp [figTwoColoring, exampleTwoMech₁, exampleTwoMech₂] at h1
    norm_num at h1
  have hopt₁ : IsGlobalOptimalMechanism figTwoGraph figTwoColoring (Real.log 2) 0
      exampleTwoMech₁ := by
    refine ⟨hM₁, hDP₁, fun M hM hDP hdom ↦ ?_⟩
    rw [isApproxDP_binary_iff figTwoGraph M hM hε le_rfl] at hDP
    have h01 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 0 1)
    have h21 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 2 1)
    have h23 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 2 3)
    have h32 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 3 2)
    rw [hexp] at h01 h21 h23 h32
    have d0 : 1 / 2 ≤ M 0 .red := by
      have h := hdom 0
      simp [figTwoColoring, exampleTwoMech₁] at h
      linarith
    have d1 : 3 / 4 ≤ M 1 .blue := by
      have h := hdom 1
      simp [figTwoColoring, exampleTwoMech₁] at h
      linarith
    have d2 : 1 / 2 ≤ M 2 .blue := by
      have h := hdom 2
      simp [figTwoColoring, exampleTwoMech₁] at h
      linarith
    have d3 : 3 / 4 ≤ M 3 .red := by
      have h := hdom 3
      simp [figTwoColoring, exampleTwoMech₁] at h
      linarith
    have hred : ∀ i : Fin 4, M i .red = 1 - M i .blue := fun i ↦ by
      have hsum := (hM i).sum_eq_one
      rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)] at hsum
      linarith
    rw [hred 0] at d0
    rw [hred 3] at d3
    have e0 : M 0 .blue = 1 / 2 := by linarith [h01.2, d0, d1]
    have e3 : M 3 .blue = 1 / 4 := by linarith [h23.1, d2, d3]
    have e2 : M 2 .blue = 1 / 2 := by linarith [h32.1, e3, d2]
    have e1 : M 1 .blue = 3 / 4 := by linarith [h21.2, e2, d1]
    intro i
    fin_cases i <;> simp [figTwoColoring, exampleTwoMech₁, hred, e0, e1, e2, e3]
  have hopt₂ : IsGlobalOptimalMechanism figTwoGraph figTwoColoring (Real.log 2) 0
      exampleTwoMech₂ := by
    refine ⟨hM₂, hDP₂, fun M hM hDP hdom ↦ ?_⟩
    rw [isApproxDP_binary_iff figTwoGraph M hM hε le_rfl] at hDP
    have h01 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 0 1)
    have h10 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 1 0)
    have h21 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 2 1)
    have h23 := hDP (by simp [figTwoGraph, pathGraph_adj] : figTwoGraph.Adj 2 3)
    rw [hexp] at h01 h10 h21 h23
    have d0 : 7 / 8 ≤ M 0 .red := by
      have h := hdom 0
      simp [figTwoColoring, exampleTwoMech₂] at h
      linarith
    have d1 : 1 / 4 ≤ M 1 .blue := by
      have h := hdom 1
      simp [figTwoColoring, exampleTwoMech₂] at h
      linarith
    have d2 : 1 / 2 ≤ M 2 .blue := by
      have h := hdom 2
      simp [figTwoColoring, exampleTwoMech₂] at h
      linarith
    have d3 : 3 / 4 ≤ M 3 .red := by
      have h := hdom 3
      simp [figTwoColoring, exampleTwoMech₂] at h
      linarith
    have hred : ∀ i : Fin 4, M i .red = 1 - M i .blue := fun i ↦ by
      have hsum := (hM i).sum_eq_one
      rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)] at hsum
      linarith
    rw [hred 0] at d0
    rw [hred 3] at d3
    have e0 : M 0 .blue = 1 / 8 := by linarith [h10.1, d0, d1]
    have e1 : M 1 .blue = 1 / 4 := by linarith [h01.1, e0, d1]
    have e2 : M 2 .blue = 1 / 2 := by linarith [h10.2, h21.1, e1, d2]
    have e3 : M 3 .blue = 1 / 4 := by linarith [h23.1, e2, d3]
    intro i
    fin_cases i <;> simp [figTwoColoring, exampleTwoMech₂, hred, e0, e1, e2, e3]
  exact ⟨hM₁, hM₂, hres₁, hres₂, hndom₁₂, hndom₂₁, hopt₁, hopt₂⟩

/-! ### Optimal Extension Computation on $P_4$ -/

/-- Boundary-hitting set $\mathcal{H}_T = \{v_1, v_4\} = \{0, 3\}$ on `figTwoGraph`. -/
def exampleThreeHittingSet : Set (Fin 4) := {0, 3}

/-- Partial mechanism $\mathcal{M}'$ on $\{v_1, v_4\}$ with
$\Pr[\mathcal{M}'(v_1) = \texttt{blue}] = 0.3$ and
$\Pr[\mathcal{M}'(v_4) = \texttt{blue}] = 0.1$. -/
noncomputable def exampleThreePartial (u : exampleThreeHittingSet) (c : BinaryColor) : ℝ :=
  if u.1 = 0 then (if c = .blue then 3 / 10 else 7 / 10)
  else (if c = .blue then 1 / 10 else 9 / 10)

/-- Verification that $\mathcal{H}_T = \{v_1, v_4\} = \{0, 3\}$ is a boundary-hitting set of
`figTwoGraph` with respect to `figTwoColoring`. -/
theorem exampleThreeHittingSet_isBoundaryHittingSet :
    figTwoGraph.IsBoundaryHittingSet figTwoColoring exampleThreeHittingSet := by
  intro u v hadj hT
  rw [figTwoGraph, pathGraph_adj] at hadj
  fin_cases u <;> fin_cases v <;> simp at hadj <;>
    simp [figTwoColoring, exampleThreeHittingSet] at hT ⊢

private lemma dpUpperFn_log2_zero_eval (x : ℝ) :
    dpUpperFn (Real.log 2) 0 x = min (2 * x) (min ((1 + x) / 2) 1) := by
  rw [dpUpperFn_apply, Real.exp_log (by norm_num)]
  congr 1
  · ring
  · congr 1
    ring

/-- Closed-form `dpUpperBound (Real.log 2) 0` evaluations on $P_4$:
$p(3, 0.1) = 0.7$, $p(3, 0.3) = 0.9$, $p(1, 0.3) = 0.6$, $p(2, 0.1) = 0.4$, $p(2, 0.3) = 0.8$,
and $p(1, 0.1) = 0.2$. -/
theorem exampleThree_dpUpperBound_values :
    dpUpperBound (Real.log 2) 0 3 (1 / 10) = 7 / 10 ∧
      dpUpperBound (Real.log 2) 0 3 (3 / 10) = 9 / 10 ∧
      dpUpperBound (Real.log 2) 0 1 (3 / 10) = 3 / 5 ∧
      dpUpperBound (Real.log 2) 0 2 (1 / 10) = 2 / 5 ∧
      dpUpperBound (Real.log 2) 0 2 (3 / 10) = 4 / 5 ∧
      dpUpperBound (Real.log 2) 0 1 (1 / 10) = 1 / 5 := by
  have hε : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep : ∀ (d : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      dpUpperBound (Real.log 2) 0 d α = (dpUpperFn (Real.log 2) 0)^[d] α :=
    fun d α hα ↦ (dpUpperFn_iterate_eq_dpUpperBound hε le_rfl zero_lt_one hα d).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hstep _ _ (by norm_num)] <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      dpUpperFn_log2_zero_eval] <;>
    norm_num

/-- Optimal extension witness on $P_4$: `optimalExtensionAlg` succeeds on `exampleThreePartial`,
returning the unique optimal $(\ln 2, 0)$-DP extension $M$ with $M(v_2, \texttt{blue}) = 2/5$ and
$M(v_3, \texttt{blue}) = 1/5$, and `singleVertexExtensionAlg` produces the same single-vertex
distributions at $v_2$ and $v_3$. -/
theorem exampleThree_optimalExtension :
    ∃ M : Fin 4 → BinaryColor → ℝ,
      optimalExtensionAlg figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
        exampleThreeHittingSet exampleThreePartial .blue = some M ∧
      IsOptimalDPExtension figTwoGraph figTwoColoring (Real.log 2) 0
        exampleThreeHittingSet exampleThreePartial M ∧
      M 1 .blue = 2 / 5 ∧
      M 2 .blue = 1 / 5 ∧
      (∃ P₁ : BinaryColor → ℝ,
        singleVertexExtensionAlg figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
          exampleThreeHittingSet exampleThreePartial .blue 1 = some P₁ ∧
        P₁ .blue = 2 / 5) ∧
      (∃ P₂ : BinaryColor → ℝ,
        singleVertexExtensionAlg figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
          exampleThreeHittingSet exampleThreePartial .blue 2 = some P₂ ∧
        P₂ .blue = 1 / 5) := by
  classical
  have hQ : Fintype.card BinaryColor = 2 := BinaryColor.card_eq_two
  have hconn : figTwoGraph.Connected := connected_pathGraph_add_one 3
  have hε : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLU := isSuitablePair_dp hε le_rfl zero_lt_one
  have hH : figTwoGraph.IsBoundaryHittingSet figTwoColoring exampleThreeHittingSet :=
    exampleThreeHittingSet_isBoundaryHittingSet
  have hHne : exampleThreeHittingSet.Nonempty := ⟨0, by simp [exampleThreeHittingSet]⟩
  have hM' : IsDiscreteMarkovKernel exampleThreePartial := fun ⟨u, hu⟩ ↦ by
    rw [isProbDist_iff]
    rcases hu with rfl | rfl
    · refine ⟨fun c ↦ ?_, ?_⟩
      · cases c <;> simp [exampleThreePartial] <;> norm_num
      · rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)]
        simp [exampleThreePartial]
        norm_num
    · refine ⟨fun c ↦ ?_, ?_⟩
      · cases c
        · simp [exampleThreePartial]
        · simp [exampleThreePartial]
          norm_num
      · rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)]
        simp [exampleThreePartial]
        norm_num
  obtain ⟨h31, h33, h13, h21, h23, h11⟩ := exampleThree_dpUpperBound_values
  have hstep : ∀ (d : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      (dpUpperFn (Real.log 2) 0)^[d] α = dpUpperBound (Real.log 2) 0 d α :=
    fun d α hα ↦ dpUpperFn_iterate_eq_dpUpperBound hε le_rfl zero_lt_one hα d
  have hcond : ∀ u v : exampleThreeHittingSet,
      exampleThreePartial u .blue ≤
        (dpUpperFn (Real.log 2) 0)^[figTwoGraph.dist u.1 v.1] (exampleThreePartial v .blue) ∧
      exampleThreePartial v .blue ≤
        (dpUpperFn (Real.log 2) 0)^[figTwoGraph.dist u.1 v.1] (exampleThreePartial u .blue) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [figTwoGraph.dist_self, Function.iterate_zero_apply]
      exact ⟨le_rfl, le_rfl⟩
    · have h03 : figTwoGraph.dist 0 3 = 3 := pathGraph_four_dist_0_3
      have hu_val : exampleThreePartial ⟨0, by simp [exampleThreeHittingSet]⟩ .blue = 3 / 10 := by
        simp [exampleThreePartial]
      have hv_val : exampleThreePartial ⟨3, by simp [exampleThreeHittingSet]⟩ .blue = 1 / 10 := by
        simp [exampleThreePartial]
      rw [h03, hu_val, hv_val, hstep 3 (1 / 10) (by norm_num),
        hstep 3 (3 / 10) (by norm_num), h31, h33]
      norm_num
    · have h30 : figTwoGraph.dist 3 0 = 3 := by
        rw [figTwoGraph.dist_comm]
        exact pathGraph_four_dist_0_3
      have hu_val : exampleThreePartial ⟨3, by simp [exampleThreeHittingSet]⟩ .blue = 1 / 10 := by
        simp [exampleThreePartial]
      have hv_val : exampleThreePartial ⟨0, by simp [exampleThreeHittingSet]⟩ .blue = 3 / 10 := by
        simp [exampleThreePartial]
      rw [h30, hu_val, hv_val, hstep 3 (3 / 10) (by norm_num),
        hstep 3 (1 / 10) (by norm_num), h33, h31]
      norm_num
    · rw [figTwoGraph.dist_self, Function.iterate_zero_apply]
      exact ⟨le_rfl, le_rfl⟩
  let M := optimalLUExtension figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
    exampleThreeHittingSet exampleThreePartial
  have halg : optimalExtensionAlg figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial .blue = some M :=
    (optimalExtensionAlg_eq_some_iff figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial .blue).mpr hcond
  have hsingle1 : singleVertexExtensionAlg figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial .blue 1 = some (M 1) :=
    (singleVertexExtensionAlg_eq_some_iff figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial .blue 1).mpr hcond
  have hsingle2 : singleVertexExtensionAlg figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial .blue 2 = some (M 2) :=
    (singleVertexExtensionAlg_eq_some_iff figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial .blue 2).mpr hcond
  have hopt_lu :=
    ((optimalExtensionAlg_spec hQ hconn figTwoColoring hLU hH hHne hM' .blue).1 M halg).1
  have hopt_dp : IsOptimalDPExtension figTwoGraph figTwoColoring (Real.log 2) 0
      exampleThreeHittingSet exampleThreePartial M := by
    refine ⟨hopt_lu.1, (isLUPrivate_dp_iff_isApproxDP hQ figTwoGraph M hopt_lu.1 hε le_rfl).mp
      hopt_lu.2.1, hopt_lu.2.2.1, fun M₂ hM₂ hDP₂ hres₂ ↦ hopt_lu.2.2.2 hM₂
      ((isLUPrivate_dp_iff_isApproxDP hQ figTwoGraph M₂ hM₂ hε le_rfl).mpr hDP₂) hres₂⟩
  have hM1_val : M 1 .blue = 2 / 5 := by
    have h1_notMem : (1 : Fin 4) ∉ exampleThreeHittingSet := by simp [exampleThreeHittingSet]
    have hT1 : figTwoColoring 1 = .blue := by decide
    change optimalLUExtension figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial 1 .blue = 2 / 5
    rw [← hT1, optimalLUExtension_self_of_notMem _ _ _ _ h1_notMem, hT1]
    have hS : {y : ℝ | ∃ u : exampleThreeHittingSet,
        (dpUpperFn (Real.log 2) 0)^[figTwoGraph.dist 1 u.1]
          (exampleThreePartial u .blue) = y} = {3 / 5, 2 / 5} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases hu with rfl | rfl
        · left
          have hd : figTwoGraph.dist 1 0 = 1 := by
            rw [dist_eq_one_iff_adj]
            simp [figTwoGraph, pathGraph_adj]
          have hv : exampleThreePartial ⟨0, by simp [exampleThreeHittingSet]⟩ .blue = 3 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 1 (3 / 10) (by norm_num), h13]
        · right
          have hd : figTwoGraph.dist 1 3 = 2 := pathGraph_four_dist_1_3
          have hv : exampleThreePartial ⟨3, by simp [exampleThreeHittingSet]⟩ .blue = 1 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 2 (1 / 10) (by norm_num), h21]
      · rintro (rfl | rfl)
        · refine ⟨0, by simp [exampleThreeHittingSet], ?_⟩
          have hd : figTwoGraph.dist 1 0 = 1 := by
            rw [dist_eq_one_iff_adj]
            simp [figTwoGraph, pathGraph_adj]
          have hv : exampleThreePartial ⟨0, by simp [exampleThreeHittingSet]⟩ .blue = 3 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 1 (3 / 10) (by norm_num), h13]
        · refine ⟨3, by simp [exampleThreeHittingSet], ?_⟩
          have hd : figTwoGraph.dist 1 3 = 2 := pathGraph_four_dist_1_3
          have hv : exampleThreePartial ⟨3, by simp [exampleThreeHittingSet]⟩ .blue = 1 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 2 (1 / 10) (by norm_num), h21]
    rw [hS, csInf_pair]
    norm_num
  have hM2_val : M 2 .blue = 1 / 5 := by
    have h2_notMem : (2 : Fin 4) ∉ exampleThreeHittingSet := by simp [exampleThreeHittingSet]
    have hT2 : figTwoColoring 2 = .blue := by decide
    change optimalLUExtension figTwoGraph figTwoColoring (dpUpperFn (Real.log 2) 0)
      exampleThreeHittingSet exampleThreePartial 2 .blue = 1 / 5
    rw [← hT2, optimalLUExtension_self_of_notMem _ _ _ _ h2_notMem, hT2]
    have hS : {y : ℝ | ∃ u : exampleThreeHittingSet,
        (dpUpperFn (Real.log 2) 0)^[figTwoGraph.dist 2 u.1]
          (exampleThreePartial u .blue) = y} = {4 / 5, 1 / 5} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases hu with rfl | rfl
        · left
          have hd : figTwoGraph.dist 2 0 = 2 := by
            rw [figTwoGraph.dist_comm]
            exact pathGraph_four_dist_0_2
          have hv : exampleThreePartial ⟨0, by simp [exampleThreeHittingSet]⟩ .blue = 3 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 2 (3 / 10) (by norm_num), h23]
        · right
          have hd : figTwoGraph.dist 2 3 = 1 := by
            rw [dist_eq_one_iff_adj]
            simp [figTwoGraph, pathGraph_adj]
          have hv : exampleThreePartial ⟨3, by simp [exampleThreeHittingSet]⟩ .blue = 1 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 1 (1 / 10) (by norm_num), h11]
      · rintro (rfl | rfl)
        · refine ⟨0, by simp [exampleThreeHittingSet], ?_⟩
          have hd : figTwoGraph.dist 2 0 = 2 := by
            rw [figTwoGraph.dist_comm]
            exact pathGraph_four_dist_0_2
          have hv : exampleThreePartial ⟨0, by simp [exampleThreeHittingSet]⟩ .blue = 3 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 2 (3 / 10) (by norm_num), h23]
        · refine ⟨3, by simp [exampleThreeHittingSet], ?_⟩
          have hd : figTwoGraph.dist 2 3 = 1 := by
            rw [dist_eq_one_iff_adj]
            simp [figTwoGraph, pathGraph_adj]
          have hv : exampleThreePartial ⟨3, by simp [exampleThreeHittingSet]⟩ .blue = 1 / 10 := by
            simp [exampleThreePartial]
          rw [hd, hv, hstep 1 (1 / 10) (by norm_num), h11]
    rw [hS, csInf_pair]
    norm_num
  exact ⟨M, halg, hopt_dp, hM1_val, hM2_val,
    ⟨M 1, hsingle1, hM1_val⟩, ⟨M 2, hsingle2, hM2_val⟩⟩

/-! ### Discrepancy Counterexamples -/

/-- Unclamped closed-form balanced-boundary probability expression without the outer
$\min(1, \cdot)$ saturation clamp. -/
noncomputable def unclampedBalancedOptimalProb (ε δ : ℝ) (d : ℕ) : ℝ :=
  1 - (Real.exp ε - 1 - δ * (Real.exp (ε * (d + 1)) + Real.exp (d * ε) - 2)) /
    (Real.exp (d * ε) * (Real.exp ε + 1) * (Real.exp ε - 1))

/-- Counterexample on the connected graph $P_4$ with coloring $T(0)=T(1)=T(2)=\texttt{blue}$,
$T(3)=\texttt{red}$ and privacy parameters $\varepsilon = \ln 2 > 0$, $\delta = 1/4 \in [0, 1)$: the
unique globally optimal balanced $(\varepsilon, \delta)$-DP mechanism $M$ achieves true-output
probability $1$ at vertex $0$ (distance $d = 2$ from $\partial_T(P_4, V) = \{2, 3\}$), whereas
`unclampedBalancedOptimalProb` evaluates to $9/8 > 1$, violating $M(0)(T(0)) \le 1$. -/
theorem erratum_corBalanced_unclamped_counterexample :
    let G : SimpleGraph (Fin 4) := pathGraph 4
    let T : Fin 4 → BinaryColor := fun i ↦ if i.1 < 3 then .blue else .red
    let ε : ℝ := Real.log 2
    let δ : ℝ := 1 / 4
    ∃ M : Fin 4 → BinaryColor → ℝ,
      IsGlobalOptimalMechanism G T ε δ M ∧
      (∃ α : ℝ, ∀ v ∈ G.boundaryVertices T, M v (T v) = α) ∧
      (0 : Fin 4) ∉ G.boundaryVertices T ∧
      G.setDist {0} (G.boundaryVertices T) = 2 ∧
      M 0 (T 0) = 1 ∧
      unclampedBalancedOptimalProb ε δ 2 = 9 / 8 ∧
      1 < unclampedBalancedOptimalProb ε δ 2 ∧
      M 0 (T 0) ≠ unclampedBalancedOptimalProb ε δ 2 := by
  intro G T ε δ
  have hQ : Fintype.card BinaryColor = 2 := BinaryColor.card_eq_two
  have hconn : G.Connected := connected_pathGraph_add_one 3
  have hε : 0 ≤ ε := Real.log_nonneg (by norm_num)
  have hδ0 : (0 : ℝ) ≤ δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  have hB_eq : G.boundaryVertices T = {2, 3} := by
    ext v
    rw [mem_boundaryVertices_iff]
    constructor
    · rintro ⟨w, hadj, hT⟩
      rw [pathGraph_adj] at hadj
      fin_cases v <;> fin_cases w <;> simp at hadj <;> simp [T] at hT ⊢
    · rintro (rfl | rfl)
      · exact ⟨3, by simp [G, pathGraph_adj], by decide⟩
      · exact ⟨2, by simp [G, pathGraph_adj], by decide⟩
  have hBne : (G.boundaryVertices T).Nonempty := ⟨2, by rw [hB_eq]; simp⟩
  obtain ⟨M, ⟨hopt, hbal⟩, _⟩ :=
    existsUnique_globalOptimal_balanced hQ hconn T hε hδ0 hδ1 hBne
  have h0_notMem : (0 : Fin 4) ∉ G.boundaryVertices T := by
    rw [hB_eq]
    simp
  have h2_mem : (2 : Fin 4) ∈ G.boundaryVerticesOf T (T 0) :=
    (mem_boundaryVerticesOf_iff T (T 0) 2).mpr ⟨by rw [hB_eq]; simp, by decide⟩
  have hmin2 : ∀ w' ∈ G.boundaryVerticesOf T (T 0), G.dist 0 w' ≥ G.dist 0 2 := fun w' hw' ↦ by
    have hwB : w' ∈ G.boundaryVertices T := hw'.1
    rw [hB_eq] at hwB
    rcases hwB with rfl | rfl
    · exact le_rfl
    · rw [pathGraph_four_dist_0_2, pathGraph_four_dist_0_3]
      omega
  have hsdist : G.setDist {0} (G.boundaryVertices T) = 2 := by
    rw [hconn.setDist_boundaryVertices_eq_of_mem_boundaryVerticesOf T h2_mem hmin2]
    exact pathGraph_four_dist_0_2
  have hexp1 : Real.exp ε = 2 := Real.exp_log (by norm_num)
  have hexp2 : Real.exp ((2 : ℕ) * ε) = 4 := by
    have hmul : (((2 : ℕ) : ℝ) * ε) = ε + ε := by ring
    rw [hmul, Real.exp_add, hexp1]
    norm_num
  have hexp3 : Real.exp (ε * ((2 : ℕ) + 1)) = 8 := by
    have hmul : ε * (((2 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) * ε + ε := by ring
    rw [hmul, Real.exp_add, hexp2, hexp1]
    norm_num
  have hM0 : M 0 (T 0) = 1 := by
    rw [balanced_optimalDPExtension hQ hconn T hε hδ0 hδ1 hopt hBne hbal h0_notMem, hsdist,
      balancedOptimalProb_def]
    have hε0 : ε ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hε0), hexp1, hexp2, hexp3]
    norm_num [δ]
  have hunclamped : unclampedBalancedOptimalProb ε δ 2 = 9 / 8 := by
    rw [unclampedBalancedOptimalProb, hexp1, hexp2, hexp3]
    norm_num [δ]
  refine ⟨M, hopt, hbal, h0_notMem, hsdist, hM0, hunclamped, ?_, ?_⟩
  · rw [hunclamped]
    norm_num
  · rw [hM0, hunclamped]
    norm_num

/-- Unclamped integer ceiling threshold $\tau$ without the $\max(0, \cdot)$ clamp when
$\tau < 0$. -/
noncomputable def rawSwitchStep (ε δ α : ℝ) : ℤ :=
  ⌈(1 / ε) * Real.log
    ((Real.exp ε + 2 * δ - 1) / ((Real.exp ε + 1) * (Real.exp ε * α - α + δ)))⌉

/-- Unclamped $p(d, \alpha)$ formula using `rawSwitchStep` directly without clamping
$\tau \ge 0$. -/
noncomputable def rawDpUpperBound (ε δ : ℝ) (d : ℕ) (α : ℝ) : ℝ :=
  if (d : ℤ) ≤ rawSwitchStep ε δ α then
    Real.exp (d * ε) * α + δ * (Real.exp (d * ε) - 1) / (Real.exp ε - 1)
  else
    min 1 (Real.exp ((2 * (rawSwitchStep ε δ α : ℝ) - d) * ε) * α + 1 -
      1 / Real.exp ((d - (rawSwitchStep ε δ α : ℝ)) * ε) +
      δ * (Real.exp ((rawSwitchStep ε δ α : ℝ) * ε) +
        Real.exp ((d - (rawSwitchStep ε δ α : ℝ)) * ε) - 2) /
      (Real.exp ((d - (rawSwitchStep ε δ α : ℝ)) * ε) * (Real.exp ε - 1)))

/-- Counterexample for unclamped switching step: for $\varepsilon = \ln 2 > 0$, $\delta = 0$, and
$\alpha = 1 \in [0, 1]$, `rawSwitchStep` evaluates to $\tau = -1$. Consequently, on the connected
graph $P_2$ ($0 \sim 1$, $\dist(0, 1) = 1$), the constant $(\ln 2, 0)$-DP mechanism
$M(0) = M(1) = (\texttt{blue} \mapsto 1, \texttt{red} \mapsto 0)$ satisfies
$\Pr[M(1) = \texttt{blue}] = 1 > 7/8 = p_{\mathrm{raw}}(1, 1)$, refuting the shortest-path upper
bound unless $\tau$ is clamped via $\max(0, \cdot)$. -/
theorem erratum_propSingle_unclampedTau_counterexample :
    let G : SimpleGraph (Fin 2) := pathGraph 2
    let ε : ℝ := Real.log 2
    let δ : ℝ := 0
    let M : Fin 2 → BinaryColor → ℝ := fun _ c ↦ if c = .blue then 1 else 0
    IsDiscreteMarkovKernel M ∧
      IsApproxDP G.Adj M ε δ ∧
      G.dist 0 1 = 1 ∧
      rawSwitchStep ε δ (M 0 .blue) = -1 ∧
      rawDpUpperBound ε δ (G.dist 0 1) (M 0 .blue) = 7 / 8 ∧
      rawDpUpperBound ε δ (G.dist 0 1) (M 0 .blue) < M 1 .blue := by
  intro G ε δ M
  have hM : IsDiscreteMarkovKernel M := fun i ↦ by
    rw [isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · cases c <;> simp [M]
    · rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)]
      simp [M]
  have hε : 0 ≤ ε := Real.log_nonneg (by norm_num)
  have hexp : Real.exp ε = 2 := Real.exp_log (by norm_num)
  have hDP : IsApproxDP G.Adj M ε δ := by
    rw [isApproxDP_binary_iff G M hM hε le_rfl]
    intro u v _
    simp [M, hexp]
  have hdist : G.dist 0 1 = 1 := by
    rw [dist_eq_one_iff_adj]
    simp [G, pathGraph_adj]
  have htau : rawSwitchStep ε δ (M 0 .blue) = -1 := by
    have hM0 : M 0 .blue = 1 := by simp [M]
    rw [rawSwitchStep, hM0, hexp]
    have harg : ((2 : ℝ) + 2 * 0 - 1) / ((2 + 1) * (2 * 1 - 1 + 0)) = 1 / 3 := by norm_num
    rw [harg, Int.ceil_eq_iff]
    have hlog2_pos : 0 < ε := Real.log_pos (by norm_num)
    have hlt : ((-1 : ℤ) : ℝ) - 1 < (1 / ε) * Real.log (1 / 3) := by
      have h1 : ((-1 : ℤ) : ℝ) - 1 = -2 := by norm_num
      rw [h1, one_div_mul_eq_div, lt_div_iff₀ hlog2_pos]
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have hexp_neg2 : Real.exp (-2 * ε) = 1 / 4 := by
        calc
          Real.exp (-2 * ε) = Real.exp (-(ε + ε)) := by
            congr 1
            ring
          _ = 1 / (Real.exp ε * Real.exp ε) := by rw [Real.exp_neg, Real.exp_add, one_div]
          _ = 1 / 4 := by
            rw [hexp]
            norm_num
      rw [hexp_neg2]
      norm_num
    have hle : (1 / ε) * Real.log (1 / 3) ≤ ((-1 : ℤ) : ℝ) := by
      have h1 : ((-1 : ℤ) : ℝ) = -1 := by norm_num
      rw [h1, one_div_mul_eq_div, div_le_iff₀ hlog2_pos]
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      have hexp_neg1 : Real.exp (-1 * ε) = 1 / 2 := by
        rw [neg_one_mul, Real.exp_neg, hexp]
        norm_num
      rw [hexp_neg1]
      norm_num
    exact ⟨hlt, hle⟩
  have hraw : rawDpUpperBound ε δ (G.dist 0 1) (M 0 .blue) = 7 / 8 := by
    have hM0 : M 0 .blue = 1 := by simp [M]
    rw [rawDpUpperBound, hdist, htau, hM0]
    rw [ite_eq_right_iff.mpr (by decide)]
    have hexp_neg3 : Real.exp ((2 * ((-1 : ℤ) : ℝ) - (1 : ℕ)) * ε) = 1 / 8 := by
      have harg : (2 * ((-1 : ℤ) : ℝ) - (1 : ℕ)) * ε = -((ε + ε) + ε) := by
        norm_num
        ring
      rw [harg, Real.exp_neg, Real.exp_add, Real.exp_add, hexp]
      norm_num
    have hexp_pos2 : Real.exp (((1 : ℕ) - ((-1 : ℤ) : ℝ)) * ε) = 4 := by
      have harg : ((1 : ℕ) - ((-1 : ℤ) : ℝ)) * ε = ε + ε := by
        norm_num
        ring
      rw [harg, Real.exp_add, hexp]
      norm_num
    rw [hexp_neg3, hexp_pos2, hexp]
    norm_num [δ]
  refine ⟨hM, hDP, hdist, htau, hraw, ?_⟩
  have hM1 : M 1 .blue = 1 := by simp [M]
  rw [hraw, hM1]
  norm_num

/-- Counterexample for reversed lower-bound inequalities: for the DP suitable pair
$(L, U) = (L_{\mathrm{DP}}(\ln 2, 0), U_{\mathrm{DP}}(\ln 2, 0))$, distance $d = 1 \ge 1$, and
probabilities $\alpha = 1/2, \beta = 1/3 \in [0, 1]$, the hypotheses $\alpha \le U^d(\beta)$ and
$\beta \le U^d(\alpha)$ hold, yet both reversed inequalities $\alpha \le L^d(\beta)$ and
$\beta \le L^d(\alpha)$ fail (the valid inequalities being $L^d(\beta) \le \alpha$ and
$L^d(\alpha) \le \beta$, proved in `InformationTheory.IsSuitablePair.sufficient_of_upper`). -/
theorem erratum_lemUBsufficient_reversed_counterexample :
    let L : ℝ → ℝ := dpLowerFn (Real.log 2) 0
    let U : ℝ → ℝ := dpUpperFn (Real.log 2) 0
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 3
    IsSuitablePair L U ∧
      α ∈ Set.Icc (0 : ℝ) 1 ∧
      β ∈ Set.Icc (0 : ℝ) 1 ∧
      α ≤ U^[1] β ∧
      β ≤ U^[1] α ∧
      ¬ (α ≤ L^[1] β) ∧
      ¬ (β ≤ L^[1] α) := by
  intro L U α β
  have hε : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hLU : IsSuitablePair L U := isSuitablePair_dp hε le_rfl zero_lt_one
  have hU_eval : ∀ x : ℝ, U^[1] x = min (2 * x) (min ((1 + x) / 2) 1) := fun x ↦ by
    rw [Function.iterate_one]
    exact dpUpperFn_log2_zero_eval x
  have hL_eval : ∀ x : ℝ, L^[1] x = max (2 * x - 1) (max (x / 2) 0) := fun x ↦ by
    simp only [Function.iterate_one, L, dpLowerFn_apply, hexp]
    congr 1
    · ring
    · congr 1
      ring
  refine ⟨hLU, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hU_eval]
    norm_num [α, β]
  · rw [hU_eval]
    norm_num [α, β]
  · rw [hL_eval]
    norm_num [α, β]
  · rw [hL_eval]
    norm_num [α, β]

end Papers.arxiv_2310_20486
