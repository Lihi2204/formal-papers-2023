module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir and Sergei Silvestrov,
   "Generalized Iterated Function System and Common Attractors of Generalized Hutchinson Operators
   in Dislocated Metric Spaces", arXiv:2306.00729 (v1), https://arxiv.org/abs/2306.00729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/
public import Papers.arxiv_2306_00729.GIFS

import Mathlib.Tactic

/-!
# Common Attractors of GIFSs, Singleton Hyperspaces, Rational Contractions, and Collage Bounds

This module formalizes Section 3 of Talat Nazir and Sergei Silvestrov, *Generalized Iterated
Function System and Common Attractors of Generalized Hutchinson Operators in Dislocated Metric
Spaces* (`arXiv:2306.00729v1`, `main.tex`, lines 624–1315), covering:
(1) existence, uniqueness, and alternating iteration convergence of common compact attractors for
generalized iterated function systems under both $0$-completeness and self-completeness; (2) the
singleton hyperspace $\mathcal{S}(X)$ and induced singleton operators; (3) complete finite
counterexamples refuting standalone one-sided rational contraction and positive-self-distance
rational contraction claims; (4) sharp repaired uniqueness, symmetric rational contraction, and
singleton fixed-point theorems; and (5) generalized collage bounds.

## Main declarations

- `Papers.arxiv_2306_00729.thm31_gifs_isCommonAttractor`,
  `Papers.arxiv_2306_00729.thm31_gifs_existsUnique_commonAttractor`,
  `Papers.arxiv_2306_00729.thm31_gifs_altIterate_tendsto`,
  `Papers.arxiv_2306_00729.cor34_gifs_unique_commonAttractor`,
  `Papers.arxiv_2306_00729.thm31_of_isSelfComplete`,
  `Papers.arxiv_2306_00729.thm31_gifs_isClosedBoundedCommonAttractor`,
  `Papers.arxiv_2306_00729.thm31_gifs_existsUnique_closedBoundedCommonAttractor`,
  `Papers.arxiv_2306_00729.thm31_gifs_closedBoundedBasin_eq_univ`.
- `Papers.arxiv_2306_00729.IsSingletonSubset`, `Papers.arxiv_2306_00729.SingletonSubsets`,
  `Papers.arxiv_2306_00729.singletonMap`,
  `Papers.arxiv_2306_00729.hausdorffDist_singletonMap`.
- `Papers.arxiv_2306_00729.ratCounterDist`,
  `Papers.arxiv_2306_00729.erratum6_cor33_counterexample_compactSubsets`,
  `Papers.arxiv_2306_00729.symRatCounterDist`,
  `Papers.arxiv_2306_00729.erratum6_symRational_posSelfDist_counterexample`,
  `Papers.arxiv_2306_00729.metricRatCounterDist`,
  `Papers.arxiv_2306_00729.erratum6_metric_singleton_counterexample`.
- `Papers.arxiv_2306_00729.self_eq_zero_of_isGenRationalContraction_fixed`,
  `Papers.arxiv_2306_00729.cor33_atMostOne_commonFixedPt`,
  `Papers.arxiv_2306_00729.IsSymGenRationalContraction`,
  `Papers.arxiv_2306_00729.existsUnique_commonFixedPt_of_isSymGenRationalContraction`,
  `Papers.arxiv_2306_00729.cor33_repaired_symRational`,
  `Papers.arxiv_2306_00729.cor33_repaired_genContractionPair`.
- `Papers.arxiv_2306_00729.thm35_generalized_collage_of_commonFixedPt`,
  `Papers.arxiv_2306_00729.thm35_generalized_collage_gifs_of_commonAttractor`,
  `Papers.arxiv_2306_00729.thm35_generalized_collage_gifs`.

## Source correspondence

- `main.tex`, Section 3 (`lines 624–1315`):
  - Theorem 3.1 (`lines 632–659`): `Papers.arxiv_2306_00729.thm31_gifs_left`,
    `Papers.arxiv_2306_00729.thm31_gifs_right`,
    `Papers.arxiv_2306_00729.thm31_gifs_isCommonAttractor`,
    `Papers.arxiv_2306_00729.thm31_gifs_existsUnique_commonAttractor`,
    `Papers.arxiv_2306_00729.thm31_gifs_altIterate_tendsto`,
    `Papers.arxiv_2306_00729.thm31_of_isSelfComplete`,
    `Papers.arxiv_2306_00729.thm31_gifs_isClosedBoundedCommonAttractor`,
    `Papers.arxiv_2306_00729.thm31_gifs_existsUnique_closedBoundedCommonAttractor`,
    `Papers.arxiv_2306_00729.thm31_gifs_closedBoundedBasin_eq_univ`,
    `Papers.arxiv_2306_00729.existsUnique_commonFixedPt_of_isSymGenRationalContraction`.
  - Remark 3.2 (`lines 1183–1195`): `Papers.arxiv_2306_00729.IsSingletonSubset`,
    `Papers.arxiv_2306_00729.SingletonSubsets`, `Papers.arxiv_2306_00729.singletonMap`,
    `Papers.arxiv_2306_00729.remark32_hutchinsonOp_const_eq_singletonMap`,
    `Papers.arxiv_2306_00729.hausdorffDist_singletonMap`.
  - Corollary 3.3 (`lines 1197–1228`):
    `Papers.arxiv_2306_00729.erratum6_cor33_counterexample_compactSubsets`,
    `Papers.arxiv_2306_00729.erratum6_symRational_posSelfDist_counterexample`,
    `Papers.arxiv_2306_00729.erratum6_metric_singleton_counterexample`,
    `Papers.arxiv_2306_00729.self_eq_zero_of_isGenRationalContraction_fixed`,
    `Papers.arxiv_2306_00729.cor33_atMostOne_commonFixedPt`,
    `Papers.arxiv_2306_00729.isSymGenRationalContraction_of_isGenContractionPair`,
    `Papers.arxiv_2306_00729.cor33_repaired_symRational`,
    `Papers.arxiv_2306_00729.cor33_repaired_symRational_of_compactSubsets`,
    `Papers.arxiv_2306_00729.cor33_repaired_genContractionPair`.
  - Corollary 3.4 (`lines 1230–1242`):
    `Papers.arxiv_2306_00729.cor34_gifs_unique_commonAttractor`.
  - Theorem 3.5 (`lines 1244–1314`):
    `Papers.arxiv_2306_00729.thm35_generalized_collage_of_commonFixedPt`,
    `Papers.arxiv_2306_00729.thm35_generalized_collage_gifs_of_commonAttractor`,
    `Papers.arxiv_2306_00729.thm35_generalized_collage_gifs`.

## Formalization notes

1. **Standalone generalized rational contractions and Corollary 3.3 (`lines 670–745`,
   `lines 1197–1228`)**: Theorem 3.1 holds because $(X; f_1, \dots, f_N; g_1, \dots, g_N)$ is a
   GIFS, whereas its proof sketch (`lines 693–745`) and Corollary 3.3 (`lines 1197–1228`) invoke
   only one-sided $H_\delta(T(U), S(V)) \le \alpha\,M_{T, S}(U, V)$ while treating
   $H_\delta(B_{2n+1}, B_{2n+1})$ as zero and writing $H_\delta(T(B_{2n+1}), S(B_{2n+2}))$ for
   $H_\delta(S(B_{2n+1}), T(B_{2n+2}))$. Finite complete counterexamples refute standalone
   one-sided existence on $\mathcal{C}(X)$ and $\mathcal{S}(X)$, symmetric existence with positive
   self-distances, and one-sided existence on an ordinary metric space; at-most-one uniqueness
   (with automatic vanishing self-distance at any common fixed point) holds unconditionally under
   one-sided `IsGenRationalContraction`, while existence and alternating convergence hold under
   symmetric rational contractions with vanishing self-distances or generalized contraction pairs.
2. **Notation in Theorem 3.5 (`lines 1244–1275`)**: line 1259 writes $H_\delta(T(A), S(A)) \le
   \alpha\,H_\delta(A, B)$ for $H_\delta(T(A), S(B)) \le \alpha\,H_\delta(A, B)$; both the
   common-fixed-point collage bound and the GIFS specialization are proved here.
-/

public section

namespace Papers.arxiv_2306_00729

open PaperLib.DislocatedMetric Filter Set

/-! ### Common Attractors and Alternating Convergence for GIFSs -/

section GIFSCommonAttractor

variable {X : Type*} {δ : X → X → ℝ} {N : ℕ}

private lemma hutchinsonLeft_eq_compactHutchinsonOp [NeZero N] (hd : IsDislocatedMetric δ)
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    hutchinsonLeft hd hgifs = compactHutchinsonOp f
      (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hgifs i)) :=
  funext fun U ↦ (hutchinsonLeft_def hd hgifs U).trans (hutchinsonOp_def f _ U)

private lemma hutchinsonRight_eq_compactHutchinsonOp [NeZero N] (hd : IsDislocatedMetric δ)
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    hutchinsonRight hd hgifs = compactHutchinsonOp g
      (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hgifs i)) :=
  funext fun U ↦ (hutchinsonRight_def hd hgifs U).trans (hutchinsonOp_def g _ U)

/-- Left invariance $T(A^*) = A^*$ of `hutchinsonAttractor` for a nonempty GIFS. -/
theorem thm31_gifs_left [Nonempty X] [NeZero N] (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    hutchinsonLeft hd hgifs (hutchinsonAttractor hd hcomp hgifs) =
      hutchinsonAttractor hd hcomp hgifs := by
  rw [hutchinsonLeft_eq_compactHutchinsonOp]; exact hutchinsonAttractor_left hd hcomp hgifs

/-- Right invariance $S(A^*) = A^*$ of `hutchinsonAttractor` for a nonempty GIFS. -/
theorem thm31_gifs_right [Nonempty X] [NeZero N] (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    hutchinsonRight hd hgifs (hutchinsonAttractor hd hcomp hgifs) =
      hutchinsonAttractor hd hcomp hgifs := by
  rw [hutchinsonRight_eq_compactHutchinsonOp]; exact hutchinsonAttractor_right hd hcomp hgifs

/-- For any nonempty GIFS on a nonempty $0$-complete dislocated metric space $(X, \delta)$,
`hutchinsonAttractor hd hcomp hgifs` is a common attractor of `hutchinsonLeft` and
`hutchinsonRight` in $\mathcal{C}(X)$. -/
theorem thm31_gifs_isCommonAttractor [Nonempty X] [NeZero N] (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    IsCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs)
      (hutchinsonAttractor hd hcomp hgifs) := by
  refine IsCommonAttractor.of_global (thm31_gifs_left hd hcomp hgifs)
    (thm31_gifs_right hd hcomp hgifs) (fun B ↦ ?_) (fun B ↦ ?_)
  · rw [hutchinsonLeft_eq_compactHutchinsonOp]
    exact convergesToZero_iff.mp (tendsto_hutchinson_iterate_left hd hcomp hgifs B)
  · rw [hutchinsonRight_eq_compactHutchinsonOp]
    exact convergesToZero_iff.mp (tendsto_hutchinson_iterate_right hd hcomp hgifs B)

/-- Existence and uniqueness of a common attractor $A \in \mathcal{C}(X)$ for any nonempty GIFS on
a nonempty $0$-complete dislocated metric space. -/
theorem thm31_gifs_existsUnique_commonAttractor [Nonempty X] [NeZero N] (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    ∃! A : CompactSubsets δ,
      IsCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) A :=
  ⟨hutchinsonAttractor hd hcomp hgifs, thm31_gifs_isCommonAttractor hd hcomp hgifs,
    fun _ hB ↦ IsCommonAttractor.isGenContractionPair_unique hd
      (prop21_hutchinson_contraction hd hgifs) hB (thm31_gifs_isCommonAttractor hd hcomp hgifs)⟩

/-- From any initial $B_0 \in \mathcal{C}(X)$, the alternating Hutchinson sequence both
$0$-converges and self-converges in $(\mathcal{C}(X), H_\delta)$ to `hutchinsonAttractor`. -/
theorem thm31_gifs_altIterate_tendsto [Nonempty X] [NeZero N] (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α)
    (B₀ : CompactSubsets δ) :
    ConvergesToZero (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
      (altIterate (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) B₀)
      (hutchinsonAttractor hd hcomp hgifs) ∧
    ConvergesToSelf (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
      (altIterate (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) B₀)
      (hutchinsonAttractor hd hcomp hgifs) := by
  have h0 : ConvergesToZero (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
      (altIterate (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) B₀)
      (hutchinsonAttractor hd hcomp hgifs) := by
    rw [hutchinsonLeft_eq_compactHutchinsonOp, hutchinsonRight_eq_compactHutchinsonOp]
    exact tendsto_hutchinson_altIterate hd hcomp hgifs B₀
  exact ⟨h0,
    hd.isDislocatedMetric_hausdorffDist_compactSubsets.convergesToSelf_of_convergesToZero h0⟩

/-- Complete GIFS common attractor package: unique common attractor, $H_\delta(A^*, A^*) = 0$, and
global alternating $0$-convergence from every $B_0 \in \mathcal{C}(X)$. -/
theorem cor34_gifs_unique_commonAttractor [Nonempty X] [NeZero N] (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    (∃! A : CompactSubsets δ,
      IsCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) A) ∧
    hausdorffDist δ (hutchinsonAttractor hd hcomp hgifs)
      (hutchinsonAttractor hd hcomp hgifs) = 0 ∧
    ∀ B₀ : CompactSubsets δ,
      ConvergesToZero (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
        (altIterate (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) B₀)
        (hutchinsonAttractor hd hcomp hgifs) :=
  ⟨thm31_gifs_existsUnique_commonAttractor hd hcomp hgifs,
    hausdorffDist_hutchinsonAttractor_self hd hcomp hgifs,
    fun B₀ ↦ (thm31_gifs_altIterate_tendsto hd hcomp hgifs B₀).1⟩

/-- Self-completeness specialization (`IsSelfComplete δ`): any nonempty GIFS admits a unique common
attractor in $\mathcal{C}(X)$ with global alternating $0$-convergence and self-convergence. -/
theorem thm31_of_isSelfComplete [Nonempty X] [NeZero N] (hd : IsDislocatedMetric δ)
    (hself : IsSelfComplete δ) {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    (∃! A : CompactSubsets δ,
      IsCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) A) ∧
    ∀ B₀ : CompactSubsets δ,
      ConvergesToZero (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
        (altIterate (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) B₀)
        (hutchinsonAttractor hd (hself.isZeroComplete hd) hgifs) ∧
      ConvergesToSelf (fun A C : CompactSubsets δ ↦ hausdorffDist δ A C)
        (altIterate (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) B₀)
        (hutchinsonAttractor hd (hself.isZeroComplete hd) hgifs) :=
  ⟨thm31_gifs_existsUnique_commonAttractor hd (hself.isZeroComplete hd) hgifs,
    thm31_gifs_altIterate_tendsto hd (hself.isZeroComplete hd) hgifs⟩

private lemma tendsto_setHutchinsonOp_left_of_gifs [Nonempty X] [NeZero N]
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {f g : Fin N → X → X}
    {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) (B : ClosedBoundedSubsets δ) :
    Tendsto (fun k ↦ hausdorffDist δ ((setHutchinsonOp f)^[k] (B : Set X))
      ((hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd : Set X)) atTop (nhds 0) := by
  let Astar := hutchinsonAttractor hd hcomp hgifs
  have hTU : setHutchinsonOp f (Astar : Set X) = Astar := by
    have := congrArg (SetLike.coe : CompactSubsets δ → Set X)
      (hutchinsonAttractor_left hd hcomp hgifs)
    simpa [coe_compactHutchinsonOp] using this
  have hSU : setHutchinsonOp g (Astar : Set X) = Astar := by
    have := congrArg (SetLike.coe : CompactSubsets δ → Set X)
      (hutchinsonAttractor_right hd hcomp hgifs)
    simpa [coe_compactHutchinsonOp] using this
  have hpow : Tendsto (fun k ↦ (maxFactor α) ^ k * hausdorffDist δ (B : Set X) Astar)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hgifs.maxFactor_nonneg
      hgifs.maxFactor_lt_one).mul_const (hausdorffDist δ (B : Set X) Astar)
  refine squeeze_zero (fun k ↦ hd.hausdorffDist_nonneg
    (iterate_setHutchinsonOp_nonempty f B.nonempty k)
    (iterate_setHutchinsonOp_isBoundedSet hd hgifs B.nonempty B.isBoundedSet k)
    Astar.nonempty) (fun k ↦ ?_) hpow
  exact hausdorffDist_iterate_setHutchinsonOp_left_le hd hgifs Astar.nonempty
    (Astar.isClosedBoundedSet hd).isBoundedSet hSU B.nonempty B.isBoundedSet k

private lemma tendsto_setHutchinsonOp_right_of_gifs [Nonempty X] [NeZero N]
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {f g : Fin N → X → X}
    {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) (B : ClosedBoundedSubsets δ) :
    Tendsto (fun k ↦ hausdorffDist δ ((setHutchinsonOp g)^[k] (B : Set X))
      ((hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd : Set X)) atTop (nhds 0) := by
  let Astar := hutchinsonAttractor hd hcomp hgifs
  have hTU : setHutchinsonOp f (Astar : Set X) = Astar := by
    have := congrArg (SetLike.coe : CompactSubsets δ → Set X)
      (hutchinsonAttractor_left hd hcomp hgifs)
    simpa [coe_compactHutchinsonOp] using this
  have hpow : Tendsto (fun k ↦ (maxFactor α) ^ k * hausdorffDist δ (B : Set X) Astar)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hgifs.maxFactor_nonneg
      hgifs.maxFactor_lt_one).mul_const (hausdorffDist δ (B : Set X) Astar)
  refine squeeze_zero (fun k ↦ hd.hausdorffDist_nonneg
    (iterate_setHutchinsonOp_nonempty g B.nonempty k)
    (iterate_setHutchinsonOp_isBoundedSet hd (fun i ↦ (hgifs i).symm hd) B.nonempty
      B.isBoundedSet k) Astar.nonempty) (fun k ↦ ?_) hpow
  exact hausdorffDist_iterate_setHutchinsonOp_right_le hd hgifs Astar.nonempty
    (Astar.isClosedBoundedSet hd).isBoundedSet hTU B.nonempty B.isBoundedSet k

/-- Literal $\mathcal{B}(X)$ version of Theorem 3.1 / Definition 2.4: for any nonempty GIFS on
a nonempty $0$-complete dislocated metric space $(X, \delta)$, the compact attractor
`hutchinsonAttractor hd hcomp hgifs` viewed in `ClosedBoundedSubsets δ` is a closed-bounded
common attractor of `(setHutchinsonOp f, setHutchinsonOp g)`, attracting all $B \in \mathcal{B}(X)$
in $H_\delta$. -/
theorem thm31_gifs_isClosedBoundedCommonAttractor [Nonempty X] [NeZero N]
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {f g : Fin N → X → X}
    {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    IsClosedBoundedCommonAttractor δ (setHutchinsonOp f) (setHutchinsonOp g)
      ((hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd) := by
  have hTU : setHutchinsonOp f
      ((hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd : Set X) =
      (hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd := by
    have := congrArg (SetLike.coe : CompactSubsets δ → Set X)
      (hutchinsonAttractor_left hd hcomp hgifs)
    simpa [coe_compactHutchinsonOp] using this
  have hSU : setHutchinsonOp g
      ((hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd : Set X) =
      (hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd := by
    have := congrArg (SetLike.coe : CompactSubsets δ → Set X)
      (hutchinsonAttractor_right hd hcomp hgifs)
    simpa [coe_compactHutchinsonOp] using this
  exact IsClosedBoundedCommonAttractor.of_global hTU hSU
    (fun B k ↦ ⟨iterate_setHutchinsonOp_nonempty f B.nonempty k,
      iterate_setHutchinsonOp_isBoundedSet hd hgifs B.nonempty B.isBoundedSet k⟩)
    (fun B k ↦ ⟨iterate_setHutchinsonOp_nonempty g B.nonempty k,
      iterate_setHutchinsonOp_isBoundedSet hd (fun i ↦ (hgifs i).symm hd)
        B.nonempty B.isBoundedSet k⟩)
    (tendsto_setHutchinsonOp_left_of_gifs hd hcomp hgifs)
    (tendsto_setHutchinsonOp_right_of_gifs hd hcomp hgifs)

/-- Existence and uniqueness of the closed-bounded common attractor in $\mathcal{B}(X)$ for any
nonempty GIFS on a nonempty $0$-complete dislocated metric space. -/
theorem thm31_gifs_existsUnique_closedBoundedCommonAttractor [Nonempty X] [NeZero N]
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {f g : Fin N → X → X}
    {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    ∃! U : ClosedBoundedSubsets δ,
      IsClosedBoundedCommonAttractor δ (setHutchinsonOp f) (setHutchinsonOp g) U :=
  ⟨(hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd,
    thm31_gifs_isClosedBoundedCommonAttractor hd hcomp hgifs,
    fun _ hU ↦ IsClosedBoundedCommonAttractor.isGIFS_unique hd hgifs hU
      (thm31_gifs_isClosedBoundedCommonAttractor hd hcomp hgifs)⟩

/-- The closed-bounded basin of attraction of `hutchinsonAttractor hd hcomp hgifs` for a nonempty
GIFS on a nonempty $0$-complete dislocated metric space is the entire space `Set.univ`. -/
theorem thm31_gifs_closedBoundedBasin_eq_univ [Nonempty X] [NeZero N]
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {f g : Fin N → X → X}
    {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    closedBoundedBasinOfAttraction δ (setHutchinsonOp f) (setHutchinsonOp g)
      ((hutchinsonAttractor hd hcomp hgifs).toClosedBoundedSubsets hd) = Set.univ :=
  closedBoundedBasinOfAttraction_eq_univ_of_global
    (fun B k ↦ ⟨iterate_setHutchinsonOp_nonempty f B.nonempty k,
      iterate_setHutchinsonOp_isBoundedSet hd hgifs B.nonempty B.isBoundedSet k⟩)
    (fun B k ↦ ⟨iterate_setHutchinsonOp_nonempty g B.nonempty k,
      iterate_setHutchinsonOp_isBoundedSet hd (fun i ↦ (hgifs i).symm hd)
        B.nonempty B.isBoundedSet k⟩)
    (tendsto_setHutchinsonOp_left_of_gifs hd hcomp hgifs)
    (tendsto_setHutchinsonOp_right_of_gifs hd hcomp hgifs)

end GIFSCommonAttractor

/-! ### Singleton Hyperspace $\mathcal{S}(X)$ and Induced Singleton Operators -/

section SingletonHyperspace

variable {X : Type*} {δ : X → X → ℝ}

/-- A subset $A \subseteq X$ is a *singleton subset* ($A \in \mathcal{S}(X)$) if $A = \{x\}$ for
some $x \in X$. -/
def IsSingletonSubset (A : Set X) : Prop := ∃ x : X, A = {x}
lemma isSingletonSubset_def (A : Set X) : IsSingletonSubset A = (∃ x : X, A = {x}) := by
  unfold IsSingletonSubset; rfl
@[grind =]
lemma isSingletonSubset_iff {A : Set X} : IsSingletonSubset A ↔ ∃ x : X, A = {x} := Iff.rfl
@[simp] lemma isSingletonSubset_singleton (x : X) : IsSingletonSubset ({x} : Set X) := ⟨x, rfl⟩

/-- Every singleton subset belongs to $\mathcal{C}(X)$
($\mathcal{S}(X) \subseteq \mathcal{C}(X)$). -/
theorem IsSingletonSubset.isCompactNonemptySet (δ : X → X → ℝ) {A : Set X}
    (hA : IsSingletonSubset A) : IsCompactNonemptySet δ A := by
  rcases hA with ⟨x, rfl⟩; exact isCompactNonemptySet_singleton δ x

/-- The bundled singleton hyperspace $\mathcal{S}(X)$ of singleton subsets of $(X, \delta)$. -/
@[ext]
structure SingletonSubsets {X : Type*} (δ : X → X → ℝ) where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Proof that `carrier` is a singleton subset of $X$. -/
  isSingleton' : IsSingletonSubset carrier

namespace SingletonSubsets

/-- `SingletonSubsets δ` embeds into `Set X` via its underlying carrier. -/
instance instSetLike (δ : X → X → ℝ) : SetLike (SingletonSubsets δ) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

@[simp, norm_cast] lemma coe_mk (A : Set X) (hA : IsSingletonSubset A) :
    ((mk A hA : SingletonSubsets δ) : Set X) = A := rfl
lemma isSingleton (U : SingletonSubsets δ) : IsSingletonSubset (U : Set X) := U.isSingleton'

/-- Construct the singleton `{x}` in `SingletonSubsets δ`. -/
def singleton (x : X) : SingletonSubsets δ := ⟨{x}, isSingletonSubset_singleton x⟩
lemma singleton_def (x : X) :
    (singleton x : SingletonSubsets δ) = ⟨{x}, isSingletonSubset_singleton x⟩ := by
  unfold singleton; rfl
@[simp, grind =]
lemma coe_singleton (x : X) : ((singleton x : SingletonSubsets δ) : Set X) = {x} := by
  rw [singleton_def]; rfl

/-- Every nonempty space $X$ has a nonempty singleton hyperspace `SingletonSubsets δ`. -/
instance instNonempty [Nonempty X] (δ : X → X → ℝ) : Nonempty (SingletonSubsets δ) :=
  ⟨singleton (Classical.arbitrary X)⟩

/-- Canonical inclusion $\mathcal{S}(X) \hookrightarrow \mathcal{C}(X)$ from
`SingletonSubsets δ` into `DislocatedMetric.CompactSubsets δ`. -/
def toCompactSubsets (U : SingletonSubsets δ) : CompactSubsets δ :=
  ⟨(U : Set X), U.isSingleton.isCompactNonemptySet δ⟩

lemma toCompactSubsets_def (U : SingletonSubsets δ) :
    U.toCompactSubsets = ⟨(U : Set X), U.isSingleton.isCompactNonemptySet δ⟩ := by
  cases U; unfold toCompactSubsets; rfl

@[simp]
lemma coe_toCompactSubsets (U : SingletonSubsets δ) :
    ((U.toCompactSubsets : CompactSubsets δ) : Set X) = (U : Set X) := by
  rw [toCompactSubsets_def U]; rfl

@[simp]
lemma toCompactSubsets_singleton (x : X) :
    (singleton x : SingletonSubsets δ).toCompactSubsets = CompactSubsets.singleton x :=
  SetLike.coe_injective (by simp)

lemma toCompactSubsets_injective : Function.Injective (@toCompactSubsets X δ) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : CompactSubsets δ → Set X) h)

end SingletonSubsets

/-- Induced singleton-hyperspace operator $U \mapsto f(U)$ on
`Papers.arxiv_2306_00729.SingletonSubsets δ`, mapping $\{x\}$ to $\{f(x)\}$. -/
def singletonMap (f : X → X) (U : SingletonSubsets δ) : SingletonSubsets δ :=
  ⟨f '' (U : Set X), by rcases U.isSingleton with ⟨x, hx⟩; exact ⟨f x, by rw [hx, image_singleton]⟩⟩

lemma singletonMap_def (f : X → X) (U : SingletonSubsets δ) :
    singletonMap f U = ⟨f '' (U : Set X), by
      rcases U.isSingleton with ⟨x, hx⟩; exact ⟨f x, by rw [hx, image_singleton]⟩⟩ := by
  cases U; unfold singletonMap; rfl

@[simp, grind =]
lemma coe_singletonMap (f : X → X) (U : SingletonSubsets δ) :
    ((singletonMap f U : SingletonSubsets δ) : Set X) = f '' (U : Set X) := by
  rw [singletonMap_def f U]; rfl

@[simp]
lemma singletonMap_singleton (f : X → X) (x : X) :
    singletonMap f (SingletonSubsets.singleton x : SingletonSubsets δ) =
      SingletonSubsets.singleton (f x) :=
  SetLike.coe_injective image_singleton

/-- Compatibility of `Papers.arxiv_2306_00729.singletonMap` with `CompactSubsets.image` under
$\tau_\delta^{\mathrm{HS}}$-continuity. -/
theorem toCompactSubsets_singletonMap (f : X → X)
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f) (U : SingletonSubsets δ) :
    (singletonMap f U).toCompactSubsets = U.toCompactSubsets.image f hf := by
  cases U; exact SetLike.coe_injective rfl

/-- When all component maps of a finite family equal $f$,
`Papers.arxiv_2306_00729.hutchinsonOp` restricts on $\mathcal{S}(X)$ to
`Papers.arxiv_2306_00729.singletonMap f`. -/
theorem remark32_hutchinsonOp_const_eq_singletonMap {N : ℕ} [NeZero N] (f : X → X)
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f) (U : SingletonSubsets δ) :
    hutchinsonOp (fun _ : Fin N ↦ f) (fun _ ↦ hf) U.toCompactSubsets =
      (singletonMap f U).toCompactSubsets := by
  refine SetLike.coe_injective (Set.ext fun y ↦ ?_)
  simp only [coe_hutchinsonOp, mem_setHutchinsonOp_iff, SingletonSubsets.coe_toCompactSubsets,
    coe_singletonMap, mem_image]
  exact ⟨fun ⟨_, u, hu, hfu⟩ ↦ ⟨u, hu, hfu⟩, fun ⟨u, hu, hfu⟩ ↦ ⟨0, u, hu, hfu⟩⟩

/-- Dislocated Hausdorff distance between singleton-operator images equals the underlying distance:
when $U = \{x\}$ and $V = \{y\}$, $H_\delta(f(U), g(V)) = \delta(f(x), g(y))$. -/
theorem hausdorffDist_singletonMap (hd : IsDislocatedMetric δ) (f g : X → X)
    {U V : SingletonSubsets δ} {x y : X} (hU : (U : Set X) = {x}) (hV : (V : Set X) = {y}) :
    hausdorffDist δ (singletonMap f U) (singletonMap g V) = δ (f x) (g y) := by
  rw [coe_singletonMap, coe_singletonMap, hU, hV, image_singleton, image_singleton]
  exact hd.hausdorffDist_singleton (f x) (g y)

/-- The singleton hyperspace $(\mathcal{S}(X), H_\delta)$ of any dislocated metric space is a
dislocated metric space. -/
theorem isDislocatedMetric_hausdorffDist_singletonSubsets (hd : IsDislocatedMetric δ) :
    IsDislocatedMetric (fun A B : SingletonSubsets δ ↦ hausdorffDist δ A B) := by
  have hC := hd.isDislocatedMetric_hausdorffDist_compactSubsets
  exact isDislocatedMetric_iff.mpr ⟨fun A B ↦ hC.nonneg A.toCompactSubsets B.toCompactSubsets,
    fun A B h0 ↦ SingletonSubsets.toCompactSubsets_injective (hC.eq_of_zero h0),
    fun A B ↦ hausdorffDist_symm δ A B,
    fun A B C ↦ hC.triangle A.toCompactSubsets B.toCompactSubsets C.toCompactSubsets⟩

/-- If $(X, \delta)$ is a $0$-complete dislocated metric space, then its singleton hyperspace
$(\mathcal{S}(X), H_\delta)$ is $0$-complete. -/
theorem isZeroComplete_hausdorffDist_singletonSubsets (hd : IsDislocatedMetric δ)
    (hcomp : IsZeroComplete δ) :
    IsZeroComplete (fun A B : SingletonSubsets δ ↦ hausdorffDist δ A B) := by
  rw [isZeroComplete_iff]; intro U hU
  let pt : ℕ → X := fun n ↦ (U n).isSingleton.choose
  have hpt : ∀ n, (U n : Set X) = {pt n} := fun n ↦ (U n).isSingleton.choose_spec
  have hcauchy : IsZeroCauchySeq δ pt := by
    rw [isZeroCauchySeq_iff] at hU ⊢; intro ε hε
    rcases hU ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rwa [hpt m, hpt n, hd.hausdorffDist_singleton] at hmn
  rcases isZeroComplete_iff.mp hcomp pt hcauchy with ⟨l, hl⟩
  refine ⟨SingletonSubsets.singleton l, ?_⟩
  rw [convergesToZero_iff] at hl ⊢
  exact hl.congr fun n ↦ by
    rw [hpt n, SingletonSubsets.coe_singleton, hd.hausdorffDist_singleton]

private lemma restrict_isGenRationalContraction_singletonMap {α : ℝ} {F G : X → X}
    (hF : @Continuous X X (hsTopology δ) (hsTopology δ) F)
    (hG : @Continuous X X (hsTopology δ) (hsTopology δ) G)
    (hFG : IsGenRationalContraction (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α
      (CompactSubsets.image F hF) (CompactSubsets.image G hG)) :
    IsGenRationalContraction (fun A B : SingletonSubsets δ ↦ hausdorffDist δ A B) α
      (singletonMap F) (singletonMap G) := by
  refine isGenRationalContraction_iff.mpr ⟨hFG.nonneg, hFG.lt_one, fun U V ↦ ?_⟩
  have hle := hFG.le_mul U.toCompactSubsets V.toCompactSubsets
  have heqM : rationalMax (fun A B : SingletonSubsets δ ↦ hausdorffDist δ A B)
      (singletonMap F) (singletonMap G) U V =
    rationalMax (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B)
      (CompactSubsets.image F hF) (CompactSubsets.image G hG)
      U.toCompactSubsets V.toCompactSubsets := by
    simp only [rationalMax_def, ← toCompactSubsets_singletonMap F hF,
      ← toCompactSubsets_singletonMap G hG, SingletonSubsets.coe_toCompactSubsets]
  rw [heqM]
  simpa [← toCompactSubsets_singletonMap F hF, ← toCompactSubsets_singletonMap G hG] using hle

end SingletonHyperspace

/-! ### Counterexamples to Standalone Rational Contraction and Singleton Claims -/

section Counterexamples

private lemma isSelfComplete_of_sep {X : Type*} {δ : X → X → ℝ}
    {η : ℝ} (hη : 0 < η) (hsep : ∀ x y : X, x ≠ y → η ≤ |δ x y - δ x x|) : IsSelfComplete δ := by
  rw [isSelfComplete_iff]; intro x L hL
  rcases hL (η / 2) (half_pos hη) with ⟨N, hN⟩
  have hconst : ∀ n ≥ N, x n = x N := fun n hn ↦ by
    by_contra hne
    have htri : |δ (x N) (x n) - δ (x N) (x N)| ≤
        |δ (x N) (x n) - L| + |L - δ (x N) (x N)| := abs_sub_le _ _ _
    rw [abs_sub_comm L] at htri
    linarith [hN N le_rfl n hn, hN N le_rfl N le_rfl, hsep (x N) (x n) (Ne.symm hne)]
  have hLL : δ (x N) (x N) = L := by
    refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    rcases hL ε hε with ⟨M, hM⟩
    have hlt := hM (max N M) (le_max_right _ _) (max N M) (le_max_right _ _)
    rw [hconst _ (le_max_left _ _)] at hlt; linarith
  refine ⟨x N, convergesToSelf_iff.mpr (tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨N, fun n hn ↦ by dsimp only; rw [hconst n hn]⟩)), hLL⟩

private lemma eq_singleton_of_notMem_fin2 {A : Set (Fin 2)} (hAne : A.Nonempty)
    {i j : Fin 2} (hij : i ≠ j) (hi : i ∉ A) : A = {j} := by
  rcases hAne with ⟨a, ha⟩; ext x; rw [mem_singleton_iff]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases x <;> simp_all

private lemma image_const_eq_singleton {X : Type*} {δ : X → X → ℝ} (c : X) (U : CompactSubsets δ) :
    U.image (fun _ ↦ c) (@continuous_const X X (hsTopology δ) (hsTopology δ) c) =
      CompactSubsets.singleton c := SetLike.coe_injective (by simp [U.nonempty.image_const])

private lemma self_le_hausdorffDist_singleton {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (c : X) {A : CompactSubsets δ} (hc : c ∈ A) :
    δ c c ≤ hausdorffDist δ A ({c} : Set X) := by
  have hpt := hd.ptSetDist_le_hausdorffDist (A.isClosedBoundedSet hd).isBoundedSet
    (singleton_nonempty c) hc
  rwa [ptSetDist_singleton] at hpt

/-- Asymmetric counterexample dislocated metric on `Fin 2`:
$\delta(0, 0) = 1/2$, $\delta(1, 1) = 10$, and $\delta(0, 1) = \delta(1, 0) = 5$. -/
noncomputable def ratCounterDist (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 1 then 10 else 5

lemma ratCounterDist_def (i j : Fin 2) :
    ratCounterDist i j =
      (if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 1 then 10 else 5) := by
  unfold ratCounterDist; rfl

/-- `Papers.arxiv_2306_00729.ratCounterDist` is a dislocated metric on `Fin 2`. -/
theorem isDislocatedMetric_ratCounterDist : IsDislocatedMetric ratCounterDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [ratCounterDist_def],
    fun x y h0 ↦ by exfalso; fin_cases x <;> fin_cases y <;> norm_num [ratCounterDist_def] at h0,
    fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [ratCounterDist_def],
    fun x y z ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [ratCounterDist_def]⟩

/-- `Papers.arxiv_2306_00729.ratCounterDist` is self-complete on `Fin 2`. -/
theorem isSelfComplete_ratCounterDist : IsSelfComplete ratCounterDist :=
  isSelfComplete_of_sep (η := 1) zero_lt_one fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [ratCounterDist_def] <;> norm_num

/-- `Papers.arxiv_2306_00729.ratCounterDist` is $0$-complete on `Fin 2`. -/
theorem isZeroComplete_ratCounterDist : IsZeroComplete ratCounterDist :=
  isSelfComplete_ratCounterDist.isZeroComplete isDislocatedMetric_ratCounterDist

private lemma hausdorffDist_singleton_zero_ratCounterDist_le (V : CompactSubsets ratCounterDist) :
    hausdorffDist ratCounterDist ({0} : Set (Fin 2)) V ≤ 5 := by
  have hd := isDislocatedMetric_ratCounterDist
  rw [hd.hausdorffDist_le_iff (singleton_nonempty 0) (hd.isBoundedSet_singleton 0)
    V.nonempty (V.isClosedBoundedSet hd).isBoundedSet]
  refine ⟨fun a ha ↦ ?_, fun b _ ↦ by
    rw [ptSetDist_singleton]; fin_cases b <;> norm_num [ratCounterDist_def]⟩
  rw [mem_singleton_iff.mp ha]; rcases V.nonempty with ⟨v, hv⟩
  exact (hd.ptSetDist_le_of_mem 0 hv).trans (by fin_cases v <;> norm_num [ratCounterDist_def])

/-- Counterexample on $(\mathcal{C}(\mathrm{Fin}\,2), H_\delta)$ and
$(\mathcal{S}(\mathrm{Fin}\,2), H_\delta)$ for `Papers.arxiv_2306_00729.ratCounterDist`:
$f \equiv 1$ and $g \equiv 0$ induce $T(U) = \{1\}$ and $S(V) = \{0\}$ satisfying
`Papers.arxiv_2306_00729.IsGenRationalContraction` with $\alpha = 1/2$ on
$\mathcal{C}(\mathrm{Fin}\,2)$ and $\mathcal{S}(\mathrm{Fin}\,2)$, yet have no common fixed point
in either hyperspace. -/
theorem erratum6_cor33_counterexample_compactSubsets :
    let hf := @continuous_const (Fin 2) (Fin 2)
      (hsTopology ratCounterDist) (hsTopology ratCounterDist) 1
    let hg := @continuous_const (Fin 2) (Fin 2)
      (hsTopology ratCounterDist) (hsTopology ratCounterDist) 0
    let T := CompactSubsets.image (fun _ ↦ 1) hf
    let S := CompactSubsets.image (fun _ ↦ 0) hg
    IsDislocatedMetric ratCounterDist ∧
      IsSelfComplete ratCounterDist ∧
      IsZeroComplete ratCounterDist ∧
      IsGenRationalContraction
        (fun A B : CompactSubsets ratCounterDist ↦ hausdorffDist ratCounterDist A B) (1 / 2) T S ∧
      (∀ U : CompactSubsets ratCounterDist, ¬ (T U = U ∧ S U = U)) ∧
      IsGenRationalContraction
        (fun A B : SingletonSubsets ratCounterDist ↦ hausdorffDist ratCounterDist A B) (1 / 2)
        (singletonMap (fun _ ↦ 1)) (singletonMap (fun _ ↦ 0)) ∧
      ∀ U : SingletonSubsets ratCounterDist,
        ¬ (singletonMap (fun _ ↦ 1) U = U ∧ singletonMap (fun _ ↦ 0) U = U) := by
  intro hf hg T S
  have hd := isDislocatedMetric_ratCounterDist
  let ρ : CompactSubsets ratCounterDist → CompactSubsets ratCounterDist → ℝ :=
    fun A B ↦ hausdorffDist ratCounterDist A B
  have hT : ∀ U : CompactSubsets ratCounterDist, T U = CompactSubsets.singleton 1 :=
    image_const_eq_singleton 1
  have hS : ∀ V : CompactSubsets ratCounterDist, S V = CompactSubsets.singleton 0 :=
    image_const_eq_singleton 0
  have h10_self : (10 : ℝ) ≤ ratCounterDist 1 1 := by norm_num [ratCounterDist_def]
  have hratC : IsGenRationalContraction ρ (1 / 2) T S := by
    refine isGenRationalContraction_iff.mpr ⟨by norm_num, by norm_num, fun U V ↦ ?_⟩
    have hLHS : ρ (T U) (S V) = 5 := by
      dsimp only [ρ]; rw [hT U, hS V, CompactSubsets.coe_singleton, CompactSubsets.coe_singleton,
        hd.hausdorffDist_singleton]; norm_num [ratCounterDist_def]
    have hM : (10 : ℝ) ≤ rationalMax ρ T S U V := by
      by_cases h1U : (1 : Fin 2) ∈ U
      · refine (h10_self.trans (self_le_hausdorffDist_singleton hd 1 h1U)).trans ?_
        have h2 := le_rationalMax_2 ρ T S U V
        dsimp only [ρ] at h2; rwa [hT U, CompactSubsets.coe_singleton] at h2
      · have hU0 : (U : Set (Fin 2)) = {0} :=
          eq_singleton_of_notMem_fin2 U.nonempty (by decide) h1U
        have h7 := le_rationalMax_7 ρ T S U V
        dsimp only [ρ] at h7; rw [hT U, CompactSubsets.coe_singleton] at h7
        by_cases h1V : (1 : Fin 2) ∈ V
        · have hVT := h10_self.trans (self_le_hausdorffDist_singleton hd 1 h1V)
          have hUV : hausdorffDist ratCounterDist U V ≤ 5 := by
            rw [hU0]; exact hausdorffDist_singleton_zero_ratCounterDist_le V
          have hUV0 := hd.isDislocatedMetric_hausdorffDist_compactSubsets.nonneg U V
          refine (?_ : (10 : ℝ) ≤ _).trans h7; rw [le_div_iff₀ (by linarith)]; nlinarith
        · have hV0 : (V : Set (Fin 2)) = {0} :=
            eq_singleton_of_notMem_fin2 V.nonempty (by decide) h1V
          have hUV : hausdorffDist ratCounterDist U V = 1 / 2 := by
            rw [hU0, hV0, hd.hausdorffDist_singleton]; norm_num [ratCounterDist_def]
          have hVT : hausdorffDist ratCounterDist V ({1} : Set (Fin 2)) = 5 := by
            rw [hV0, hd.hausdorffDist_singleton]; norm_num [ratCounterDist_def]
          refine (?_ : (10 : ℝ) ≤ _).trans h7; rw [hUV, hVT]; norm_num
    linarith
  have hnoC : ∀ U : CompactSubsets ratCounterDist, ¬ (T U = U ∧ S U = U) := fun U hU ↦ by
    have h10 : (CompactSubsets.singleton 1 : CompactSubsets ratCounterDist) =
        CompactSubsets.singleton 0 := (hT U).symm.trans (hU.1.trans (hU.2.symm.trans (hS U)))
    exact absurd (singleton_eq_singleton_iff.mp (congrArg SetLike.coe h10)) (by decide)
  refine ⟨hd, isSelfComplete_ratCounterDist, isZeroComplete_ratCounterDist, hratC, hnoC,
    restrict_isGenRationalContraction_singletonMap hf hg hratC,
    fun U ⟨hU1, hU2⟩ ↦ hnoC U.toCompactSubsets
      ⟨(toCompactSubsets_singletonMap _ hf U).symm.trans
          (congrArg SingletonSubsets.toCompactSubsets hU1),
        (toCompactSubsets_singletonMap _ hg U).symm.trans
          (congrArg SingletonSubsets.toCompactSubsets hU2)⟩⟩

/-- Symmetric counterexample dislocated metric on `Fin 2` with positive self-distances:
$\delta(0, 0) = \delta(1, 1) = 4$ and $\delta(0, 1) = \delta(1, 0) = 2$. -/
def symRatCounterDist (i j : Fin 2) : ℝ := if i = j then 4 else 2

lemma symRatCounterDist_def (i j : Fin 2) :
    symRatCounterDist i j = (if i = j then 4 else 2) := by
  unfold symRatCounterDist; rfl

/-- `Papers.arxiv_2306_00729.symRatCounterDist` is a dislocated metric on `Fin 2`. -/
theorem isDislocatedMetric_symRatCounterDist : IsDislocatedMetric symRatCounterDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [symRatCounterDist_def],
    fun x y h0 ↦ by exfalso; fin_cases x <;> fin_cases y <;> norm_num [symRatCounterDist_def] at h0,
    fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [symRatCounterDist_def],
    fun x y z ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [symRatCounterDist_def]⟩

/-- `Papers.arxiv_2306_00729.symRatCounterDist` is self-complete on `Fin 2`. -/
theorem isSelfComplete_symRatCounterDist : IsSelfComplete symRatCounterDist :=
  isSelfComplete_of_sep (η := 1) zero_lt_one fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [symRatCounterDist_def] <;> norm_num

/-- `Papers.arxiv_2306_00729.symRatCounterDist` is $0$-complete on `Fin 2`. -/
theorem isZeroComplete_symRatCounterDist : IsZeroComplete symRatCounterDist :=
  isSelfComplete_symRatCounterDist.isZeroComplete isDislocatedMetric_symRatCounterDist

private lemma isGenRationalContraction_symRatCounterDist_const (a b : Fin 2) (hab : a ≠ b) :
    IsGenRationalContraction
      (fun A B : CompactSubsets symRatCounterDist ↦ hausdorffDist symRatCounterDist A B) (1 / 2)
      (CompactSubsets.image (fun _ ↦ a)
        (@continuous_const _ _ (hsTopology symRatCounterDist) (hsTopology symRatCounterDist) a))
      (CompactSubsets.image (fun _ ↦ b)
        (@continuous_const _ _ (hsTopology symRatCounterDist)
          (hsTopology symRatCounterDist) b)) := by
  have hd := isDislocatedMetric_symRatCounterDist
  let ρ : CompactSubsets symRatCounterDist → CompactSubsets symRatCounterDist → ℝ :=
    fun A B ↦ hausdorffDist symRatCounterDist A B
  let T := CompactSubsets.image (fun _ ↦ a)
    (@continuous_const _ _ (hsTopology symRatCounterDist) (hsTopology symRatCounterDist) a)
  let S := CompactSubsets.image (fun _ ↦ b)
    (@continuous_const _ _ (hsTopology symRatCounterDist) (hsTopology symRatCounterDist) b)
  have hT : ∀ U : CompactSubsets symRatCounterDist, T U = CompactSubsets.singleton a :=
    image_const_eq_singleton a
  have hS : ∀ V : CompactSubsets symRatCounterDist, S V = CompactSubsets.singleton b :=
    image_const_eq_singleton b
  have hab_val : symRatCounterDist a b = 2 := by
    fin_cases a <;> fin_cases b <;> simp_all [symRatCounterDist_def]
  have haa_val : symRatCounterDist a a = 4 := by norm_num [symRatCounterDist_def]
  have hbb_val : symRatCounterDist b b = 4 := by norm_num [symRatCounterDist_def]
  refine isGenRationalContraction_iff.mpr ⟨by norm_num, by norm_num, fun U V ↦ ?_⟩
  have hLHS : ρ (T U) (S V) = 2 := by
    dsimp only [ρ]
    rw [hT U, hS V, CompactSubsets.coe_singleton, CompactSubsets.coe_singleton,
      hd.hausdorffDist_singleton, hab_val]
  have hM : (4 : ℝ) ≤ rationalMax ρ T S U V := by
    by_cases haU : a ∈ U
    · refine (haa_val.symm.le.trans (self_le_hausdorffDist_singleton hd a haU)).trans ?_
      have h2 := le_rationalMax_2 ρ T S U V
      dsimp only [ρ] at h2; rwa [hT U, CompactSubsets.coe_singleton] at h2
    · by_cases hbV : b ∈ V
      · refine (hbb_val.symm.le.trans (self_le_hausdorffDist_singleton hd b hbV)).trans ?_
        have h3 := le_rationalMax_3 ρ T S U V
        dsimp only [ρ] at h3; rwa [hS V, CompactSubsets.coe_singleton] at h3
      · have hUb : (U : Set (Fin 2)) = {b} := eq_singleton_of_notMem_fin2 U.nonempty hab haU
        have hVa : (V : Set (Fin 2)) = {a} := eq_singleton_of_notMem_fin2 V.nonempty hab.symm hbV
        have h4 := le_rationalMax_4 ρ T S U V; dsimp only [ρ] at h4
        rw [hT U, hS V, CompactSubsets.coe_singleton, CompactSubsets.coe_singleton,
          hUb, hVa, hd.hausdorffDist_singleton, hd.hausdorffDist_singleton, hbb_val, haa_val] at h4
        linarith
  linarith

/-- Symmetric rational contraction counterexample with positive self-distances: on
$(\mathcal{C}(\mathrm{Fin}\,2), H_\delta)$ for `Papers.arxiv_2306_00729.symRatCounterDist`,
$T(U) = \{0\}$ and $S(V) = \{1\}$ satisfy `Papers.arxiv_2306_00729.IsGenRationalContraction`
in **both** directions $(T, S)$ and $(S, T)$ with $\alpha = 1/2$, yet have no common fixed
point. -/
theorem erratum6_symRational_posSelfDist_counterexample :
    let hf := @continuous_const (Fin 2) (Fin 2)
      (hsTopology symRatCounterDist) (hsTopology symRatCounterDist) 0
    let hg := @continuous_const (Fin 2) (Fin 2)
      (hsTopology symRatCounterDist) (hsTopology symRatCounterDist) 1
    let T := CompactSubsets.image (fun _ ↦ 0) hf
    let S := CompactSubsets.image (fun _ ↦ 1) hg
    IsDislocatedMetric symRatCounterDist ∧
      IsSelfComplete symRatCounterDist ∧
      IsZeroComplete symRatCounterDist ∧
      IsGenRationalContraction
        (fun A B : CompactSubsets symRatCounterDist ↦ hausdorffDist symRatCounterDist A B)
        (1 / 2) T S ∧
      IsGenRationalContraction
        (fun A B : CompactSubsets symRatCounterDist ↦ hausdorffDist symRatCounterDist A B)
        (1 / 2) S T ∧
      ∀ U : CompactSubsets symRatCounterDist, ¬ (T U = U ∧ S U = U) := by
  intro hf hg T S
  refine ⟨isDislocatedMetric_symRatCounterDist, isSelfComplete_symRatCounterDist,
    isZeroComplete_symRatCounterDist,
    isGenRationalContraction_symRatCounterDist_const 0 1 (by decide),
    isGenRationalContraction_symRatCounterDist_const 1 0 (by decide), fun U hU ↦ ?_⟩
  have h01 : (CompactSubsets.singleton 0 : CompactSubsets symRatCounterDist) =
      CompactSubsets.singleton 1 := (image_const_eq_singleton 0 U).symm.trans
    (hU.1.trans (hU.2.symm.trans (image_const_eq_singleton 1 U)))
  exact absurd (singleton_eq_singleton_iff.mp (congrArg SetLike.coe h01)) (by decide)

/-- Three-point ordinary metric on `Fin 3` induced by $![0, 2, 10] : \mathrm{Fin}\,3 \to
\mathbb{R}$, satisfying $\delta(i, i) = 0$ everywhere. -/
def metricRatCounterDist (i j : Fin 3) : ℝ :=
  |(![(0 : ℝ), 2, 10] i) - (![(0 : ℝ), 2, 10] j)|

lemma metricRatCounterDist_def (i j : Fin 3) :
    metricRatCounterDist i j = |(![(0 : ℝ), 2, 10] i) - (![(0 : ℝ), 2, 10] j)| := by
  unfold metricRatCounterDist; rfl

@[simp]
lemma metricRatCounterDist_self (i : Fin 3) : metricRatCounterDist i i = 0 := by
  simp [metricRatCounterDist_def]

/-- `Papers.arxiv_2306_00729.metricRatCounterDist` is a dislocated metric on `Fin 3`. -/
theorem isDislocatedMetric_metricRatCounterDist : IsDislocatedMetric metricRatCounterDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun x y ↦ abs_nonneg _, fun x y h0 ↦ ?_, fun x y ↦ abs_sub_comm _ _,
    fun x y z ↦ abs_sub_le _ _ _⟩
  fin_cases x <;> fin_cases y
  all_goals first | rfl | (exfalso; norm_num [metricRatCounterDist_def] at h0)

/-- `Papers.arxiv_2306_00729.metricRatCounterDist` is self-complete on `Fin 3`. -/
theorem isSelfComplete_metricRatCounterDist : IsSelfComplete metricRatCounterDist :=
  isSelfComplete_of_sep (η := 1) zero_lt_one fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [metricRatCounterDist_def] <;> norm_num

/-- `Papers.arxiv_2306_00729.metricRatCounterDist` is $0$-complete on `Fin 3`. -/
theorem isZeroComplete_metricRatCounterDist : IsZeroComplete metricRatCounterDist :=
  isSelfComplete_metricRatCounterDist.isZeroComplete isDislocatedMetric_metricRatCounterDist

/-- Ordinary metric space one-sided rational contraction counterexample: on
$(\mathrm{Fin}\,3, \delta)$ with $\delta(i, i) = 0$ everywhere, $f = ![1, 0, 0]$ and
$g = ![0, 1, 0]$ satisfy `Papers.arxiv_2306_00729.IsGenRationalContraction` with $\alpha = 1/3$
on both `Fin 3` and `SingletonSubsets metricRatCounterDist`, yet admit no common fixed point in
`Fin 3` (nor in `SingletonSubsets metricRatCounterDist`). -/
theorem erratum6_metric_singleton_counterexample :
    let f : Fin 3 → Fin 3 := ![1, 0, 0]
    let g : Fin 3 → Fin 3 := ![0, 1, 0]
    IsDislocatedMetric metricRatCounterDist ∧
      IsSelfComplete metricRatCounterDist ∧
      IsZeroComplete metricRatCounterDist ∧
      IsGenRationalContraction metricRatCounterDist (1 / 3) f g ∧
      IsGenRationalContraction
        (fun A B : SingletonSubsets metricRatCounterDist ↦ hausdorffDist metricRatCounterDist A B)
        (1 / 3) (singletonMap f) (singletonMap g) ∧
      (∀ x : Fin 3, ¬ (f x = x ∧ g x = x)) ∧
      ∀ U : SingletonSubsets metricRatCounterDist,
        ¬ (singletonMap f U = U ∧ singletonMap g U = U) := by
  intro f g
  have hd := isDislocatedMetric_metricRatCounterDist
  have hrat : IsGenRationalContraction metricRatCounterDist (1 / 3) f g :=
    isGenRationalContraction_iff.mpr ⟨by norm_num, by norm_num, fun u v ↦ by
      fin_cases u <;> fin_cases v <;> norm_num [rationalMax_def, metricRatCounterDist_def, f, g]⟩
  have hratS : IsGenRationalContraction
      (fun A B : SingletonSubsets metricRatCounterDist ↦ hausdorffDist metricRatCounterDist A B)
      (1 / 3) (singletonMap f) (singletonMap g) := by
    refine isGenRationalContraction_iff.mpr ⟨hrat.nonneg, hrat.lt_one, fun U V ↦ ?_⟩
    rcases U.isSingleton with ⟨u, hu⟩
    rcases V.isSingleton with ⟨v, hv⟩
    have heqM : rationalMax
        (fun A B : SingletonSubsets metricRatCounterDist ↦ hausdorffDist metricRatCounterDist A B)
        (singletonMap f) (singletonMap g) U V =
        rationalMax metricRatCounterDist f g u v := by
      simp only [rationalMax_def, coe_singletonMap, hu, hv, image_singleton,
        hd.hausdorffDist_singleton]
    rw [hausdorffDist_singletonMap hd f g hu hv, heqM]
    exact hrat.le_mul u v
  refine ⟨hd, isSelfComplete_metricRatCounterDist, isZeroComplete_metricRatCounterDist,
    hrat, hratS, fun x hx ↦ ?_, fun U ⟨hUf, _⟩ ↦ ?_⟩
  · fin_cases x <;> simp [f, g] at hx
  · rcases U.isSingleton with ⟨x, hx⟩
    have hfx : ({f x} : Set (Fin 3)) = {x} := by
      have hset := congrArg (SetLike.coe : SingletonSubsets metricRatCounterDist → Set (Fin 3)) hUf
      rwa [coe_singletonMap, hx, image_singleton] at hset
    have heq : f x = x := singleton_eq_singleton_iff.mp hfx
    fin_cases x <;> simp [f] at heq

end Counterexamples

/-! ### Sharp Repaired Rational Contraction Theorems and Repaired Singleton Corollaries -/

section RepairedRationalContraction

variable {Y : Type*} {ρ : Y → Y → ℝ}

/-- Every common fixed point of a one-sided generalized rational contraction on a dislocated metric
space $(Y, \rho)$ automatically has vanishing self-distance $\rho(u, u) = 0$. -/
theorem self_eq_zero_of_isGenRationalContraction_fixed (hρ : IsDislocatedMetric ρ) {α : ℝ}
    {T S : Y → Y} (hTS : IsGenRationalContraction ρ α T S) {u : Y} (hu : T u = u ∧ S u = u) :
    ρ u u = 0 := by
  have h1pos : (0 : ℝ) < 1 + ρ u u := by linarith [hρ.nonneg u u]
  have hM : rationalMax ρ T S u u ≤ ρ u u := by
    rw [rationalMax_le_iff, hu.1, hu.2]
    refine ⟨le_rfl, le_rfl, le_rfl, by linarith, ?_, ?_, ?_, ?_⟩
    all_goals exact (mul_div_cancel_right₀ (ρ u u) h1pos.ne').le
  have hle : ρ u u ≤ α * ρ u u := (le_of_eq (by rw [hu.1, hu.2])).trans
    ((hTS.le_mul u u).trans (mul_le_mul_of_nonneg_left hM hTS.nonneg))
  exact le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : (1 - α) * ρ u u ≤ 0) (sub_pos.mpr hTS.lt_one))
    (hρ.nonneg u u)

/-- Uniqueness under a one-sided generalized rational contraction: in any dislocated metric space
$(Y, \rho)$, at most one element $u \in Y$ satisfies $T(u) = u \land S(u) = u$. -/
theorem cor33_atMostOne_commonFixedPt (hρ : IsDislocatedMetric ρ) {α : ℝ} {T S : Y → Y}
    (hTS : IsGenRationalContraction ρ α T S) {u v : Y}
    (hu : T u = u ∧ S u = u) (hv : T v = v ∧ S v = v) : u = v := by
  have hu0 := self_eq_zero_of_isGenRationalContraction_fixed hρ hTS hu
  have hv0 := self_eq_zero_of_isGenRationalContraction_fixed hρ hTS hv
  have hnn : 0 ≤ ρ u v := hρ.nonneg u v; have h1pos : 0 < 1 + ρ u v := by linarith
  have hM : rationalMax ρ T S u v ≤ ρ u v := by
    rw [rationalMax_le_iff, hu.1, hv.2, hu0, hv0, hρ.symm v u]
    refine ⟨le_rfl, hnn, hnn, by linarith, by simp [hnn], by simp [hnn],
      by rw [mul_div_cancel_right₀ (ρ u v) h1pos.ne'],
      by rw [add_zero, mul_one]; exact div_le_self hnn (by linarith)⟩
  have hle : ρ u v ≤ α * ρ u v := (le_of_eq (by rw [hu.1, hv.2])).trans
    ((hTS.le_mul u v).trans (mul_le_mul_of_nonneg_left hM hTS.nonneg))
  exact hρ.eq_of_zero (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : (1 - α) * ρ u v ≤ 0) (sub_pos.mpr hTS.lt_one)) hnn)

/-- A pair of self-maps $(T, S)$ on $(Y, \rho)$ is a *symmetric generalized rational contraction*
with constant $\alpha \in [0, 1)$ if both $(T, S)$ and $(S, T)$ satisfy
`Papers.arxiv_2306_00729.IsGenRationalContraction ρ α`. -/
def IsSymGenRationalContraction (ρ : Y → Y → ℝ) (α : ℝ) (T S : Y → Y) : Prop :=
  IsGenRationalContraction ρ α T S ∧ IsGenRationalContraction ρ α S T

lemma isSymGenRationalContraction_def (ρ : Y → Y → ℝ) (α : ℝ) (T S : Y → Y) :
    IsSymGenRationalContraction ρ α T S =
      (IsGenRationalContraction ρ α T S ∧ IsGenRationalContraction ρ α S T) := by
  unfold IsSymGenRationalContraction; rfl

@[grind =]
lemma isSymGenRationalContraction_iff {α : ℝ} {T S : Y → Y} :
    IsSymGenRationalContraction ρ α T S ↔
      IsGenRationalContraction ρ α T S ∧ IsGenRationalContraction ρ α S T := Iff.rfl

lemma IsSymGenRationalContraction.symm {α : ℝ} {T S : Y → Y}
    (h : IsSymGenRationalContraction ρ α T S) : IsSymGenRationalContraction ρ α S T :=
  ⟨h.2, h.1⟩

/-- Every generalized contraction pair on a dislocated metric space is a symmetric generalized
rational contraction with the same constant $\alpha$. -/
theorem isSymGenRationalContraction_of_isGenContractionPair
    (hρ : IsDislocatedMetric ρ) {α : ℝ} {T S : Y → Y} (hTS : IsGenContractionPair ρ α T S) :
    IsSymGenRationalContraction ρ α T S :=
  ⟨isGenRationalContraction_of_isGenContractionPair hTS,
    isGenRationalContraction_of_isGenContractionPair (hTS.symm hρ)⟩

private lemma rational_step_le (hρ : IsDislocatedMetric ρ) (hzero : ∀ y : Y, ρ y y = 0)
    {α : ℝ} {F G : Y → Y} (hFG : IsGenRationalContraction ρ α F G) (x : Y) :
    ρ (F x) (G (F x)) ≤ α * ρ x (F x) := by
  set a := ρ x (F x); set b := ρ (F x) (G (F x))
  have ha : 0 ≤ a := hρ.nonneg x (F x)
  have hb : 0 ≤ b := hρ.nonneg (F x) (G (F x))
  have h1a : 0 < 1 + a := by linarith
  have hM : rationalMax ρ F G x (F x) ≤ max a b := by
    rw [rationalMax_le_iff]
    refine ⟨le_max_left a b, le_max_left a b, le_max_right a b, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hzero (F x), add_zero]
      linarith [hρ.triangle x (F x) (G (F x)), le_max_left a b, le_max_right a b]
    · rw [hzero (F x), add_zero, mul_one]
      exact (div_le_self hb (by linarith)).trans (le_max_right a b)
    · rw [mul_div_cancel_right₀ b h1a.ne']; exact le_max_right a b
    · rw [hzero (F x)]; simp [ha]
    · rw [hzero (F x)]; simp [ha]
  have hle : b ≤ α * max a b :=
    (hFG.le_mul x (F x)).trans (mul_le_mul_of_nonneg_left hM hFG.nonneg)
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab] at hle
    exact (nonpos_of_mul_nonpos_right (by linarith : (1 - α) * b ≤ 0)
      (sub_pos.mpr hFG.lt_one)).trans (mul_nonneg hFG.nonneg ha)
  · rwa [max_eq_left hba] at hle

private lemma rho_altIterate_succ_le_of_symRational (hρ : IsDislocatedMetric ρ)
    (hzero : ∀ y : Y, ρ y y = 0) {α : ℝ} {T S : Y → Y}
    (hTS : IsSymGenRationalContraction ρ α T S) (B₀ : Y) (k : ℕ) :
    ρ (altIterate T S B₀ k) (altIterate T S B₀ (k + 1)) ≤ α ^ k * ρ B₀ (T B₀) := by
  induction k with
  | zero => simp [altIterate_even_succ T S B₀ 0]
  | succ k ih =>
    have hstep : ρ (altIterate T S B₀ (k + 1)) (altIterate T S B₀ (k + 2)) ≤
        α * ρ (altIterate T S B₀ k) (altIterate T S B₀ (k + 1)) := by
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [altIterate_even_succ, altIterate_odd_succ, altIterate_even_succ]
        exact rational_step_le hρ hzero hTS.1 _
      · have h2 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by ring
        have h1 : 2 * n + 1 + 1 = 2 * n + 2 := by ring
        have h0 : 2 * (n + 1) = 2 * n + 2 := by ring
        rw [h1, h2, altIterate_even_succ, h0, altIterate_odd_succ]
        exact rational_step_le hρ hzero hTS.2 _
    exact hstep.trans
      ((mul_le_mul_of_nonneg_left ih hTS.1.nonneg).trans_eq (by rw [pow_succ']; ring))

private lemma zeroDiagDist_eq_of_self_zero (hzero : ∀ y : Y, ρ y y = 0) (x y : Y) :
    zeroDiagDist ρ x y = ρ x y := by
  by_cases hxy : x = y
  · subst hxy; simp [hzero x]
  · exact zeroDiagDist_of_ne hxy

private lemma isZeroCauchySeq_altIterate_of_symRational (hρ : IsDislocatedMetric ρ)
    (hzero : ∀ y : Y, ρ y y = 0) {α : ℝ} {T S : Y → Y}
    (hTS : IsSymGenRationalContraction ρ α T S) (B₀ : Y) :
    IsZeroCauchySeq ρ (altIterate T S B₀) := by
  let _ : MetricSpace Y := hρ.zeroDiagMetricSpace
  have hc : CauchySeq (altIterate T S B₀) :=
    cauchySeq_of_le_geometric α (ρ B₀ (T B₀)) hTS.1.lt_one fun k ↦ by
      rw [hρ.zeroDiagMetricSpace_dist, zeroDiagDist_eq_of_self_zero hzero, mul_comm]
      exact rho_altIterate_succ_le_of_symRational hρ hzero hTS B₀ k
  rw [isZeroCauchySeq_iff]; intro ε hε
  rcases Metric.cauchySeq_iff.mp hc ε hε with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  simpa [hρ.zeroDiagMetricSpace_dist, zeroDiagDist_eq_of_self_zero hzero] using hN m hm n hn

private lemma rationalMax_le_poly (hρ : IsDislocatedMetric ρ) (F G : Y → Y) (z u : Y) :
    rationalMax ρ F G z u ≤ ρ u (G u) + (ρ z u + ρ (F z) u) +
      ρ u (G u) * (ρ z u + ρ (F z) u) + ρ (F z) u * (1 + ρ z u + ρ (F z) u) := by
  rw [rationalMax_le_iff]; set a := ρ z u; set b := ρ (F z) u; set d := ρ u (G u)
  have ha : 0 ≤ a := hρ.nonneg z u; have hb : 0 ≤ b := hρ.nonneg (F z) u
  have hd : 0 ≤ d := hρ.nonneg u (G u); have hub : ρ u (F z) = b := hρ.symm u (F z)
  have hzF : ρ z (F z) ≤ a + b := by have htri := hρ.triangle z u (F z); rwa [hub] at htri
  have hzF0 : 0 ≤ ρ z (F z) := hρ.nonneg z (F z)
  have hzG : ρ z (G u) ≤ a + d := hρ.triangle z u (G u)
  have h1a : 1 ≤ 1 + a := by linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by rw [hub]; nlinarith,
    by rw [hub]; nlinarith [div_le_self (by positivity : 0 ≤ d * (1 + b)) h1a],
    by nlinarith [div_le_self (by nlinarith : 0 ≤ d * (1 + ρ z (F z))) h1a],
    by rw [hub]; nlinarith [div_le_self (by positivity : 0 ≤ b * (1 + b)) h1a],
    by rw [hub]; nlinarith [div_le_self (by nlinarith : 0 ≤ b * (1 + ρ z (F z))) h1a]⟩

private lemma fixedPt_of_tendsto_isGenRationalContraction (hρ : IsDislocatedMetric ρ)
    {α : ℝ} {F G : Y → Y} (hFG : IsGenRationalContraction ρ α F G) {x : ℕ → Y} {u : Y}
    (hx : Tendsto (fun n ↦ ρ (x n) u) atTop (nhds 0))
    (hFx : Tendsto (fun n ↦ ρ (F (x n)) u) atTop (nhds 0)) : G u = u := by
  set d := ρ u (G u)
  let poly : ℕ → ℝ := fun n ↦ d + (ρ (x n) u + ρ (F (x n)) u) +
    d * (ρ (x n) u + ρ (F (x n)) u) + ρ (F (x n)) u * (1 + ρ (x n) u + ρ (F (x n)) u)
  have hbound : ∀ n, d ≤ ρ (F (x n)) u + α * poly n := fun n ↦
    (hρ.triangle u (F (x n)) (G u)).trans <| by
      rw [hρ.symm u (F (x n))]
      exact add_le_add le_rfl ((hFG.le_mul (x n) u).trans
        (mul_le_mul_of_nonneg_left (rationalMax_le_poly hρ F G (x n) u) hFG.nonneg))
  have hab : Tendsto (fun n ↦ ρ (x n) u + ρ (F (x n)) u) atTop (nhds 0) := by
    simpa using hx.add hFx
  have h1ab : Tendsto (fun n ↦ 1 + ρ (x n) u + ρ (F (x n)) u) atTop (nhds 1) := by
    simpa [add_assoc] using tendsto_const_nhds.add hab
  have hpoly : Tendsto poly atTop (nhds d) := by
    simpa [poly] using ((tendsto_const_nhds.add hab).add (hab.const_mul d)).add (hFx.mul h1ab)
  have hrhs : Tendsto (fun n ↦ ρ (F (x n)) u + α * poly n) atTop (nhds (α * d)) := by
    simpa using hFx.add (hpoly.const_mul α)
  have hd_le : d ≤ α * d := le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs hbound
  exact (hρ.eq_of_zero (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : (1 - α) * d ≤ 0) (sub_pos.mpr hFG.lt_one))
    (hρ.nonneg u (G u)))).symm

private lemma commonFixedPt_of_altIterate_convergesToZero (hρ : IsDislocatedMetric ρ)
    {α : ℝ} {T S : Y → Y} (hTS : IsSymGenRationalContraction ρ α T S) {B₀ u : Y}
    (hconv : ConvergesToZero ρ (altIterate T S B₀) u) : T u = u ∧ S u = u := by
  rw [convergesToZero_iff] at hconv
  have heven0 : Tendsto (fun n ↦ ρ (altIterate T S B₀ (2 * n)) u) atTop (nhds 0) :=
    hconv.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  have hodd : Tendsto (fun n ↦ ρ (altIterate T S B₀ (2 * n + 1)) u) atTop (nhds 0) :=
    hconv.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  have heven2 : Tendsto (fun n ↦ ρ (altIterate T S B₀ (2 * n + 2)) u) atTop (nhds 0) :=
    hconv.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)
  exact ⟨fixedPt_of_tendsto_isGenRationalContraction hρ hTS.2 hodd
      (heven2.congr fun n ↦ by rw [altIterate_odd_succ]),
    fixedPt_of_tendsto_isGenRationalContraction hρ hTS.1 heven0
      (hodd.congr fun n ↦ by rw [altIterate_even_succ])⟩

/-- Existence, uniqueness, and global alternating iteration convergence for symmetric generalized
rational contractions on any nonempty $0$-complete dislocated metric space $(Y, \rho)$ with
vanishing self-distances ($\forall y,\; \rho(y, y) = 0$). -/
theorem existsUnique_commonFixedPt_of_isSymGenRationalContraction [Nonempty Y]
    (hρ : IsDislocatedMetric ρ) (hcomp : IsZeroComplete ρ)
    (hzero : ∀ y : Y, ρ y y = 0) {α : ℝ} {T S : Y → Y}
    (hTS : IsSymGenRationalContraction ρ α T S) :
    (∃! u : Y, T u = u ∧ S u = u) ∧
      ∀ (u B₀ : Y), T u = u ∧ S u = u → ConvergesToZero ρ (altIterate T S B₀) u := by
  have hex : ∀ B : Y, ∃ v : Y, (T v = v ∧ S v = v) ∧ ConvergesToZero ρ (altIterate T S B) v :=
    fun B ↦ by
      rcases isZeroComplete_iff.mp hcomp (altIterate T S B)
        (isZeroCauchySeq_altIterate_of_symRational hρ hzero hTS B) with ⟨v, hv⟩
      exact ⟨v, commonFixedPt_of_altIterate_convergesToZero hρ hTS hv, hv⟩
  rcases hex (Classical.arbitrary Y) with ⟨u, huf, _⟩
  refine ⟨⟨u, huf, fun v hvf ↦
    cor33_atMostOne_commonFixedPt hρ hTS.1 hvf huf⟩,
    fun w B hwf ↦ ?_⟩
  rcases hex B with ⟨v, hvf, hv⟩
  rwa [cor33_atMostOne_commonFixedPt hρ hTS.1 hvf hwf] at hv

/-- Restricting a symmetric generalized rational contraction of continuous image operators from
$\mathcal{C}(X)$ to $\mathcal{S}(X)$ yields a symmetric generalized rational contraction for
`Papers.arxiv_2306_00729.singletonMap`. -/
theorem isSymGenRationalContraction_singletonMap_of_compactSubsets
    {X : Type*} {δ : X → X → ℝ} {α : ℝ} {f g : X → X}
    (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f)
    (hg : @Continuous X X (hsTopology δ) (hsTopology δ) g)
    (hTS : IsSymGenRationalContraction (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α
      (CompactSubsets.image f hf) (CompactSubsets.image g hg)) :
    IsSymGenRationalContraction (fun A B : SingletonSubsets δ ↦ hausdorffDist δ A B) α
      (singletonMap f) (singletonMap g) :=
  ⟨restrict_isGenRationalContraction_singletonMap hf hg hTS.1,
    restrict_isGenRationalContraction_singletonMap hg hf hTS.2⟩

/-- Repaired singleton common fixed-point and alternating convergence theorem under symmetric
generalized rational contractions on $(\mathcal{S}(X), H_\delta)$ when $\delta(x, x) = 0$ for all
$x \in X$. -/
theorem cor33_repaired_symRational {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) (hzero : ∀ x : X, δ x x = 0)
    {α : ℝ} {f g : X → X}
    (hTS : IsSymGenRationalContraction (fun A B : SingletonSubsets δ ↦ hausdorffDist δ A B) α
      (singletonMap f) (singletonMap g)) :
    (∃! U : SingletonSubsets δ, singletonMap f U = U ∧ singletonMap g U = U) ∧
      ∀ (U B₀ : SingletonSubsets δ), singletonMap f U = U ∧ singletonMap g U = U →
        ConvergesToZero (fun A C : SingletonSubsets δ ↦ hausdorffDist δ A C)
          (altIterate (singletonMap f) (singletonMap g) B₀) U := by
  have hzeroS : ∀ U : SingletonSubsets δ, hausdorffDist δ U U = 0 := fun U ↦ by
    rcases U.isSingleton with ⟨x, hx⟩; rw [hx, hd.hausdorffDist_singleton, hzero x]
  exact existsUnique_commonFixedPt_of_isSymGenRationalContraction
    (isDislocatedMetric_hausdorffDist_singletonSubsets hd)
    (isZeroComplete_hausdorffDist_singletonSubsets hd hcomp) hzeroS hTS

/-- Repaired singleton common fixed-point and alternating convergence theorem when the symmetric
generalized rational contraction hypothesis is imposed on $(\mathcal{C}(X), H_\delta)$. -/
theorem cor33_repaired_symRational_of_compactSubsets {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) (hzero : ∀ x : X, δ x x = 0)
    {α : ℝ} {f g : X → X} (hf : @Continuous X X (hsTopology δ) (hsTopology δ) f)
    (hg : @Continuous X X (hsTopology δ) (hsTopology δ) g)
    (hTS : IsSymGenRationalContraction (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α
      (CompactSubsets.image f hf) (CompactSubsets.image g hg)) :
    (∃! U : SingletonSubsets δ, singletonMap f U = U ∧ singletonMap g U = U) ∧
      ∀ (U B₀ : SingletonSubsets δ), singletonMap f U = U ∧ singletonMap g U = U →
        ConvergesToZero (fun A C : SingletonSubsets δ ↦ hausdorffDist δ A C)
          (altIterate (singletonMap f) (singletonMap g) B₀) U :=
  cor33_repaired_symRational hd hcomp hzero
    (isSymGenRationalContraction_singletonMap_of_compactSubsets hf hg hTS)

/-- Repaired singleton common fixed-point and alternating convergence theorem on **arbitrary**
nonempty $0$-complete dislocated metric spaces (allowing $\delta(x, x) > 0$) when $(f, g)$ is a
generalized contraction pair on $(X, \delta)$. -/
theorem cor33_repaired_genContractionPair {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {α : ℝ} {f g : X → X}
    (hfg : IsGenContractionPair δ α f g) :
    (∃! U : SingletonSubsets δ, singletonMap f U = U ∧ singletonMap g U = U) ∧
      ∀ U : SingletonSubsets δ, singletonMap f U = U ∧ singletonMap g U = U →
        hausdorffDist δ U U = 0 ∧
        ∀ B₀ : SingletonSubsets δ,
          ConvergesToZero (fun A C : SingletonSubsets δ ↦ hausdorffDist δ A C)
            (altIterate (singletonMap f) (singletonMap g) B₀) U := by
  have hρ := isDislocatedMetric_hausdorffDist_singletonSubsets hd
  have hcompS := isZeroComplete_hausdorffDist_singletonSubsets hd hcomp
  have hpairS : IsGenContractionPair (fun A B : SingletonSubsets δ ↦ hausdorffDist δ A B) α
      (singletonMap f) (singletonMap g) := isGenContractionPair_iff.mpr
    ⟨hfg.nonneg, hfg.lt_one, fun U V ↦ by
      rcases U.isSingleton with ⟨x, hx⟩; rcases V.isSingleton with ⟨y, hy⟩
      rw [hausdorffDist_singletonMap hd f g hx hy, hx, hy, hd.hausdorffDist_singleton]
      exact hfg.le_mul x y⟩
  refine ⟨hρ.existsUnique_commonFixedPt_of_isGenContractionPair hcompS hpairS, fun U hUf ↦ ?_⟩
  rw [eq_commonFixedPt_of_left hρ hcompS hpairS hUf.1]
  exact ⟨commonFixedPt_self_eq_zero hρ hcompS hpairS, tendsto_altIterate hρ hcompS hpairS⟩

end RepairedRationalContraction

/-! ### Generalized Collage Theorem and Non-Metric Intended-Domain Witness -/

section GeneralizedCollage

/-- Generalized collage theorem on $(\mathcal{C}(X), H_\delta)$ for any generalized contraction
pair $(T, S)$ with constant $\alpha \in [0, 1)$ and any common fixed point $U \in \mathcal{C}(X)$:
if $H_\delta(A, T(A)) \le \varepsilon$ or $H_\delta(A, S(A)) \le \varepsilon$, then
$H_\delta(A, U) \le \varepsilon / (1 - \alpha)$. -/
theorem thm35_generalized_collage_of_commonFixedPt {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {T S : CompactSubsets δ → CompactSubsets δ}
    (hTS : IsGenContractionPair (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α T S)
    {U : CompactSubsets δ} (hTU : T U = U) (hSU : S U = U) (A : CompactSubsets δ) {ε : ℝ}
    (hε : hausdorffDist δ A (T A) ≤ ε ∨ hausdorffDist δ A (S A) ≤ ε) :
    hausdorffDist δ A U ≤ ε / (1 - α) :=
  hd.isDislocatedMetric_hausdorffDist_compactSubsets.dist_le_div_of_or hTS hTU hSU hε

/-- Completeness-free generalized collage theorem for a nonempty GIFS on a dislocated metric space
$(X, \delta)$ when $U \in \mathcal{C}(X)$ is a common attractor of `hutchinsonLeft` and
`hutchinsonRight`: if $H_\delta(A, T(A)) \le \varepsilon$ or $H_\delta(A, S(A)) \le \varepsilon$,
then $H_\delta(A, U) \le \varepsilon / (1 - \alpha_*)$. -/
theorem thm35_generalized_collage_gifs_of_commonAttractor {X : Type*} {δ : X → X → ℝ} {N : ℕ}
    [NeZero N] (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hgifs : IsGIFS δ f g α) {U : CompactSubsets δ}
    (hU : IsCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) U)
    (A : CompactSubsets δ) {ε : ℝ}
    (hε : hausdorffDist δ A (hutchinsonLeft hd hgifs A) ≤ ε ∨
      hausdorffDist δ A (hutchinsonRight hd hgifs A) ≤ ε) :
    hausdorffDist δ A U ≤ ε / (1 - maxFactor α) :=
  thm35_generalized_collage_of_commonFixedPt hd (prop21_hutchinson_contraction hd hgifs)
    hU.fixed_left hU.fixed_right A hε

/-- Generalized collage theorem for a nonempty GIFS on a nonempty $0$-complete dislocated metric
space $(X, \delta)$: if $H_\delta(A, T(A)) \le \varepsilon$ or $H_\delta(A, S(A)) \le \varepsilon$,
then $H_\delta(A, U) \le \varepsilon / (1 - \alpha_*)$. -/
theorem thm35_generalized_collage_gifs {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    {N : ℕ} [NeZero N] (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ)
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) (A : CompactSubsets δ) {ε : ℝ}
    (hε : hausdorffDist δ A (hutchinsonLeft hd hgifs A) ≤ ε ∨
      hausdorffDist δ A (hutchinsonRight hd hgifs A) ≤ ε) :
    hausdorffDist δ A (hutchinsonAttractor hd hcomp hgifs) ≤ ε / (1 - maxFactor α) :=
  thm35_generalized_collage_of_commonFixedPt hd (prop21_hutchinson_contraction hd hgifs)
    (thm31_gifs_left hd hcomp hgifs) (thm31_gifs_right hd hcomp hgifs) A hε

/-- Non-vacuity witness on $(\mathbb{R}, \delta_{3/2})$ instantiating
`Papers.arxiv_2306_00729.SingletonSubsets` and
`Papers.arxiv_2306_00729.thm35_generalized_collage_gifs`. -/
theorem exists_mainResults_witness_skewThreeHalvesDist :
    ∃ (f g : Fin 2 → ℝ → ℝ) (α : Fin 2 → ℝ) (hgifs : IsGIFS skewThreeHalvesDist f g α),
      (∃! U : SingletonSubsets skewThreeHalvesDist,
        singletonMap (f 0) U = U ∧ singletonMap (g 0) U = U) ∧
      hausdorffDist skewThreeHalvesDist (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1)
        (hutchinsonAttractor isDislocatedMetric_skewThreeHalvesDist
          isZeroComplete_skewThreeHalvesDist hgifs) ≤ (4 / 3 : ℝ) / (1 - maxFactor α) ∧
      hausdorffDist skewThreeHalvesDist (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1)
        (hutchinsonAttractor isDislocatedMetric_skewThreeHalvesDist
          isZeroComplete_skewThreeHalvesDist hgifs) ≤ (8 / 3 : ℝ) := by
  rcases hausdorffDist_singleton_one_hutchinsonAttractor_skewThreeHalvesDist_le with
    ⟨hfg, hcol_in, h83⟩
  have hd := isDislocatedMetric_skewThreeHalvesDist
  have hcomp := isZeroComplete_skewThreeHalvesDist
  have hleft : hausdorffDist skewThreeHalvesDist
      (CompactSubsets.singleton (δ := skewThreeHalvesDist) 1)
      (hutchinsonLeft hd hfg (CompactSubsets.singleton 1)) ≤ 4 / 3 := by rwa [coe_hutchinsonLeft]
  exact ⟨_, _, _, hfg, (cor33_repaired_genContractionPair hd hcomp (hfg 0)).1,
    thm35_generalized_collage_gifs hd hcomp hfg (CompactSubsets.singleton 1) (Or.inl hleft), h83⟩

end GeneralizedCollage

end Papers.arxiv_2306_00729
