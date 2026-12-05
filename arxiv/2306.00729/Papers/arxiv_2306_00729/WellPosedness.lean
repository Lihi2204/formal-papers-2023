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
# Well-Posedness of Attractors and Common Attractors of Generalized Hutchinson Operators

This module formalizes Section 4 of Talat Nazir and Sergei Silvestrov, *Generalized Iterated
Function System and Common Attractors of Generalized Hutchinson Operators in Dislocated Metric
Spaces* (`arXiv:2306.00729v1`, `main.tex`, lines 1316–1522).

1. **Single-operator attractors and well-posedness**:
   `Papers.arxiv_2306_00729.IsSingleAttractor`, equivalence with diagonal common attractors
   (`Papers.arxiv_2306_00729.isSingleAttractor_iff_isCommonAttractor_self`), automatic vanishing
   of self-distance at any single or common attractor
   (`Papers.arxiv_2306_00729.IsCommonAttractor.hausdorffDist_self_eq_zero`,
   `Papers.arxiv_2306_00729.IsSingleAttractor.hausdorffDist_self_eq_zero`), and
   `Papers.arxiv_2306_00729.IsWellPosedAttractor` together with its $0$-convergence consequence
   (`Papers.arxiv_2306_00729.IsWellPosedAttractor.convergesToZero`).
2. **Common-attractor well-posedness**: `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`,
   its $0$-convergence consequence
   (`Papers.arxiv_2306_00729.IsWellPosedCommonAttractor.convergesToZero`), and agreement with
   `Papers.arxiv_2306_00729.IsWellPosedAttractor` on diagonal pairs $(T, T)$
   (`Papers.arxiv_2306_00729.isWellPosedAttractor_iff_isWellPosedCommonAttractor_self`).
3. **Quantitative rational stability and well-posedness of GIFS Hutchinson pairs**: the uniform
   eight-branch rational stability inequalities
   `Papers.arxiv_2306_00729.rationalMax_le_add_of_fixed_left`,
   `Papers.arxiv_2306_00729.dist_le_of_isGenRationalContraction_fixed`, and
   `Papers.arxiv_2306_00729.hausdorffDist_le_of_isGenRationalContraction_fixed`, sequential
   stability `Papers.arxiv_2306_00729.tendsto_of_isGenRationalContraction_fixed`, abstract
   uniqueness-to-well-posedness transfer
   `Papers.arxiv_2306_00729.isWellPosedCommonAttractor_of_existsUnique`, well-posedness of
   every nonempty GIFS on a nonempty $0$-complete or self-complete dislocated metric space
   (`Papers.arxiv_2306_00729.thm43_gifs_isWellPosedCommonAttractor`,
   `Papers.arxiv_2306_00729.thm43_gifs_of_isSelfComplete`), single-IFS specialization
   (`Papers.arxiv_2306_00729.thm43_single_gifs_isWellPosedAttractor`), and a concrete
   non-metric, non-partial-metric witness on $(\mathbb{R}, \delta_{3/2})$
   (`Papers.arxiv_2306_00729.isWellPosedCommonAttractor_skewThreeHalvesDist`).

## Main declarations

- `Papers.arxiv_2306_00729.IsSingleAttractor`,
  `Papers.arxiv_2306_00729.isSingleAttractor_iff_isCommonAttractor_self`,
  `Papers.arxiv_2306_00729.IsCommonAttractor.hausdorffDist_self_eq_zero`,
  `Papers.arxiv_2306_00729.IsSingleAttractor.hausdorffDist_self_eq_zero`,
  `Papers.arxiv_2306_00729.IsWellPosedAttractor`,
  `Papers.arxiv_2306_00729.IsWellPosedAttractor.convergesToZero`.
- `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`,
  `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor.convergesToZero`,
  `Papers.arxiv_2306_00729.isWellPosedAttractor_iff_isWellPosedCommonAttractor_self`.
- `Papers.arxiv_2306_00729.rationalMax_le_add_of_fixed_left`,
  `Papers.arxiv_2306_00729.dist_le_of_isGenRationalContraction_fixed`,
  `Papers.arxiv_2306_00729.hausdorffDist_le_of_isGenRationalContraction_fixed`,
  `Papers.arxiv_2306_00729.tendsto_of_isGenRationalContraction_fixed`,
  `Papers.arxiv_2306_00729.isWellPosedCommonAttractor_of_existsUnique`.
- `Papers.arxiv_2306_00729.thm43_gifs_isWellPosedCommonAttractor`,
  `Papers.arxiv_2306_00729.thm43_gifs_of_isSelfComplete`,
  `Papers.arxiv_2306_00729.thm43_single_gifs_isWellPosedAttractor`,
  `Papers.arxiv_2306_00729.isWellPosedCommonAttractor_skewThreeHalvesDist`.

## Source correspondence

- `main.tex`, Section 4 (`lines 1316–1522`):
  - Definition 4.1 (`lines 1322–1328`): `Papers.arxiv_2306_00729.IsSingleAttractor`,
    `Papers.arxiv_2306_00729.isSingleAttractor_def`,
    `Papers.arxiv_2306_00729.isSingleAttractor_iff`,
    `Papers.arxiv_2306_00729.IsSingleAttractor.fixed`,
    `Papers.arxiv_2306_00729.IsSingleAttractor.of_global`,
    `Papers.arxiv_2306_00729.isSingleAttractor_iff_isCommonAttractor_self`,
    `Papers.arxiv_2306_00729.IsCommonAttractor.hausdorffDist_self_eq_zero`,
    `Papers.arxiv_2306_00729.IsSingleAttractor.hausdorffDist_self_eq_zero`,
    `Papers.arxiv_2306_00729.IsWellPosedAttractor`,
    `Papers.arxiv_2306_00729.isWellPosedAttractor_def`,
    `Papers.arxiv_2306_00729.isWellPosedAttractor_iff`,
    `Papers.arxiv_2306_00729.IsWellPosedAttractor.existsUnique`,
    `Papers.arxiv_2306_00729.IsWellPosedAttractor.convergesToSelf`,
    `Papers.arxiv_2306_00729.IsWellPosedAttractor.convergesToZero`.
  - Definition 4.2 (`lines 1330–1337`): `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`,
    `Papers.arxiv_2306_00729.isWellPosedCommonAttractor_def`,
    `Papers.arxiv_2306_00729.isWellPosedCommonAttractor_iff`,
    `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor.existsUnique`,
    `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor.convergesToSelf`,
    `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor.convergesToZero`,
    `Papers.arxiv_2306_00729.isWellPosedAttractor_iff_isWellPosedCommonAttractor_self`.
  - Theorem 4.3 (`lines 1339–1521`):
    `Papers.arxiv_2306_00729.rationalMax_le_add_of_fixed_left`,
    `Papers.arxiv_2306_00729.dist_le_of_isGenRationalContraction_fixed`,
    `Papers.arxiv_2306_00729.hausdorffDist_le_of_isGenRationalContraction_fixed`,
    `Papers.arxiv_2306_00729.tendsto_of_isGenRationalContraction_fixed`,
    `Papers.arxiv_2306_00729.isWellPosedCommonAttractor_of_existsUnique`,
    `Papers.arxiv_2306_00729.thm43_gifs_isWellPosedCommonAttractor`,
    `Papers.arxiv_2306_00729.thm43_gifs_of_isSelfComplete`,
    `Papers.arxiv_2306_00729.thm43_single_gifs_isWellPosedAttractor`,
    `Papers.arxiv_2306_00729.isWellPosedCommonAttractor_skewThreeHalvesDist`.

## Formalization notes

None in the statements of Section 4 (in the compiled proof of Theorem 4.3, `lines 1354–1520`
contain minor typographical slips such as writing $T(B_{2n})$ in place of $S(B_n)$ and repeating
the seventh branch of $M_{T, S}$ in case (v); the formalization establishes a uniform pointwise
stability inequality
`Papers.arxiv_2306_00729.hausdorffDist_le_of_isGenRationalContraction_fixed` covering all eight
branches simultaneously).
-/

public section

namespace Papers.arxiv_2306_00729

open PaperLib.DislocatedMetric

/-! ### Single-Operator Attractors and Well-Posedness -/

section SingleAttractor

/-- A compact subset $A \in \mathcal{C}(X)$ is an *attractor* of a single self-map
$T : \mathcal{C}(X) \to \mathcal{C}(X)$ if $T(A) = A$ and there exists an open basin
$V \supseteq A$ in $\tau_\delta^{\mathrm{HS}}$ such that $H_\delta(T^k(B), A) \to 0$ for every
$B \in \mathcal{C}(X)$ with $B \subseteq V$. -/
def IsSingleAttractor {X : Type*} (δ : X → X → ℝ)
    (T : CompactSubsets δ → CompactSubsets δ) (A : CompactSubsets δ) : Prop :=
  T A = A ∧
    ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (A : Set X) ⊆ V ∧
      ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
        Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) A) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Papers.arxiv_2306_00729.IsSingleAttractor`. -/
lemma isSingleAttractor_def {X : Type*} (δ : X → X → ℝ)
    (T : CompactSubsets δ → CompactSubsets δ) (A : CompactSubsets δ) :
    IsSingleAttractor δ T A =
      (T A = A ∧
        ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (A : Set X) ⊆ V ∧
          ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) A) Filter.atTop (nhds 0)) := by
  unfold IsSingleAttractor; rfl

/-- Unfolding characterization of `Papers.arxiv_2306_00729.IsSingleAttractor`. -/
@[grind =]
lemma isSingleAttractor_iff {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} {A : CompactSubsets δ} :
    IsSingleAttractor δ T A ↔
      T A = A ∧
        ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (A : Set X) ⊆ V ∧
          ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) A) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Fixed-point invariance $T(A) = A$ of a single-operator attractor. -/
lemma IsSingleAttractor.fixed {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} {A : CompactSubsets δ}
    (h : IsSingleAttractor δ T A) : T A = A := h.1

/-- Sufficient global-attraction criterion for `Papers.arxiv_2306_00729.IsSingleAttractor`,
taking the open basin to be `Set.univ`. -/
theorem IsSingleAttractor.of_global {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} {A : CompactSubsets δ}
    (hT : T A = A)
    (hconv : ∀ B : CompactSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) A) Filter.atTop (nhds 0)) :
    IsSingleAttractor δ T A :=
  ⟨hT, Set.univ, @isOpen_univ X (hsTopology δ), Set.subset_univ _, fun B _ ↦ hconv B⟩

/-- A compact subset $A \in \mathcal{C}(X)$ is a single-operator attractor of $T$ if and only if
it is a common attractor of the diagonal pair $(T, T)$. -/
theorem isSingleAttractor_iff_isCommonAttractor_self {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} {A : CompactSubsets δ} :
    IsSingleAttractor δ T A ↔ IsCommonAttractor δ T T A := by
  rw [isSingleAttractor_iff, isCommonAttractor_iff]
  exact ⟨fun ⟨hT, V, hV, hAV, hB⟩ ↦ ⟨hT, hT, V, hV, hAV, fun B hBV ↦ ⟨hB B hBV, hB B hBV⟩⟩,
    fun ⟨hT, _, V, hV, hAV, hB⟩ ↦ ⟨hT, V, hV, hAV, fun B hBV ↦ (hB B hBV).1⟩⟩

/-- Every common attractor $A \in \mathcal{C}(X)$ of $(T, S)$ has vanishing dislocated Hausdorff
self-distance $H_\delta(A, A) = 0$. -/
theorem IsCommonAttractor.hausdorffDist_self_eq_zero {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {A : CompactSubsets δ}
    (hA : IsCommonAttractor δ T S A) :
    hausdorffDist δ A A = 0 := by
  rcases isCommonAttractor_iff.mp hA with ⟨hT, _, V, _, hAV, hbasin⟩
  have hconv : Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) A) A) Filter.atTop (nhds 0) :=
    (hbasin A hAV).1
  have hconst : (fun k ↦ hausdorffDist δ ((T^[k]) A) A) = fun _ : ℕ ↦ hausdorffDist δ A A := by
    funext k
    rw [Function.iterate_fixed hT k]
  rw [hconst] at hconv
  exact tendsto_nhds_unique tendsto_const_nhds hconv

/-- Every single-operator attractor $A \in \mathcal{C}(X)$ of $T$ has vanishing dislocated
Hausdorff self-distance $H_\delta(A, A) = 0$. -/
theorem IsSingleAttractor.hausdorffDist_self_eq_zero {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} {A : CompactSubsets δ}
    (hA : IsSingleAttractor δ T A) :
    hausdorffDist δ A A = 0 :=
  (isSingleAttractor_iff_isCommonAttractor_self.mp hA).hausdorffDist_self_eq_zero

/-- The attractor problem for $T : \mathcal{C}(X) \to \mathcal{C}(X)$ is *well-posed* if $T$
admits a unique attractor $A^* \in \mathcal{C}(X)$ and every sequence $(B_n)$ in $\mathcal{C}(X)$
satisfying $\lim_{n \to \infty} H_\delta(T(B_n), B_n) = 0$ self-converges to $A^*$ with respect
to $H_\delta$. -/
def IsWellPosedAttractor {X : Type*} (δ : X → X → ℝ)
    (T : CompactSubsets δ → CompactSubsets δ) : Prop :=
  (∃! A : CompactSubsets δ, IsSingleAttractor δ T A) ∧
    ∀ (A : CompactSubsets δ), IsSingleAttractor δ T A →
      ∀ (B : ℕ → CompactSubsets δ),
        Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0) →
        ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A

/-- Definitional unfolding of `Papers.arxiv_2306_00729.IsWellPosedAttractor`. -/
lemma isWellPosedAttractor_def {X : Type*} (δ : X → X → ℝ)
    (T : CompactSubsets δ → CompactSubsets δ) :
    IsWellPosedAttractor δ T =
      ((∃! A : CompactSubsets δ, IsSingleAttractor δ T A) ∧
        ∀ (A : CompactSubsets δ), IsSingleAttractor δ T A →
          ∀ (B : ℕ → CompactSubsets δ),
            Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0) →
            ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A) := by
  unfold IsWellPosedAttractor; rfl

/-- Unfolding characterization of `Papers.arxiv_2306_00729.IsWellPosedAttractor`. -/
@[grind =]
lemma isWellPosedAttractor_iff {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} :
    IsWellPosedAttractor δ T ↔
      (∃! A : CompactSubsets δ, IsSingleAttractor δ T A) ∧
        ∀ (A : CompactSubsets δ), IsSingleAttractor δ T A →
          ∀ (B : ℕ → CompactSubsets δ),
            Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0) →
            ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A :=
  Iff.rfl

/-- Existence and uniqueness of the attractor for a well-posed single-operator attractor
problem. -/
lemma IsWellPosedAttractor.existsUnique {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} (hwp : IsWellPosedAttractor δ T) :
    ∃! A : CompactSubsets δ, IsSingleAttractor δ T A := hwp.1

/-- Self-convergence of asymptotic fixed-set sequences to the attractor under
`Papers.arxiv_2306_00729.IsWellPosedAttractor`. -/
lemma IsWellPosedAttractor.convergesToSelf {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} (hwp : IsWellPosedAttractor δ T)
    {A : CompactSubsets δ} (hA : IsSingleAttractor δ T A) {B : ℕ → CompactSubsets δ}
    (hB : Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0)) :
    ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A :=
  hwp.2 A hA B hB

/-- Under `Papers.arxiv_2306_00729.IsWellPosedAttractor`, every sequence $(B_n)$ in
$\mathcal{C}(X)$ with $H_\delta(T(B_n), B_n) \to 0$ also $0$-converges to the attractor $A$,
since $H_\delta(A, A) = 0$ holds automatically for every attractor. -/
theorem IsWellPosedAttractor.convergesToZero {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} (hwp : IsWellPosedAttractor δ T)
    {A : CompactSubsets δ} (hA : IsSingleAttractor δ T A) {B : ℕ → CompactSubsets δ}
    (hB : Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0)) :
    ConvergesToZero (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A := by
  have hself := hwp.convergesToSelf hA hB
  rwa [convergesToSelf_iff, hA.hausdorffDist_self_eq_zero, ← convergesToZero_iff] at hself

end SingleAttractor

/-! ### Common-Attractor Well-Posedness -/

section CommonWellPosedness

/-- The common attractor problem for $T, S : \mathcal{C}(X) \to \mathcal{C}(X)$ is *well-posed*
if $T$ and $S$ admit a unique common attractor $A^* \in \mathcal{C}(X)$ and every sequence
$(B_n)$ in $\mathcal{C}(X)$ satisfying $\lim_{n \to \infty} H_\delta(T(B_n), B_n) = 0$ and
$\lim_{n \to \infty} H_\delta(S(B_n), B_n) = 0$ self-converges to $A^*$ with respect to
$H_\delta$. -/
def IsWellPosedCommonAttractor {X : Type*} (δ : X → X → ℝ)
    (T S : CompactSubsets δ → CompactSubsets δ) : Prop :=
  (∃! A : CompactSubsets δ, IsCommonAttractor δ T S A) ∧
    ∀ (A : CompactSubsets δ), IsCommonAttractor δ T S A →
      ∀ (B : ℕ → CompactSubsets δ),
        Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n ↦ hausdorffDist δ (S (B n)) (B n)) Filter.atTop (nhds 0) →
        ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A

/-- Definitional unfolding of `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`. -/
lemma isWellPosedCommonAttractor_def {X : Type*} (δ : X → X → ℝ)
    (T S : CompactSubsets δ → CompactSubsets δ) :
    IsWellPosedCommonAttractor δ T S =
      ((∃! A : CompactSubsets δ, IsCommonAttractor δ T S A) ∧
        ∀ (A : CompactSubsets δ), IsCommonAttractor δ T S A →
          ∀ (B : ℕ → CompactSubsets δ),
            Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0) →
            Filter.Tendsto (fun n ↦ hausdorffDist δ (S (B n)) (B n)) Filter.atTop (nhds 0) →
            ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A) := by
  unfold IsWellPosedCommonAttractor; rfl

/-- Unfolding characterization of `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`. -/
@[grind =]
lemma isWellPosedCommonAttractor_iff {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} :
    IsWellPosedCommonAttractor δ T S ↔
      ((∃! A : CompactSubsets δ, IsCommonAttractor δ T S A) ∧
        ∀ (A : CompactSubsets δ), IsCommonAttractor δ T S A →
          ∀ (B : ℕ → CompactSubsets δ),
            Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0) →
            Filter.Tendsto (fun n ↦ hausdorffDist δ (S (B n)) (B n)) Filter.atTop (nhds 0) →
            ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A) :=
  Iff.rfl

/-- Existence and uniqueness of the common attractor for a well-posed common attractor problem. -/
lemma IsWellPosedCommonAttractor.existsUnique {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} (hwp : IsWellPosedCommonAttractor δ T S) :
    ∃! A : CompactSubsets δ, IsCommonAttractor δ T S A := hwp.1

/-- Self-convergence of joint asymptotic fixed-set sequences under
`Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`. -/
lemma IsWellPosedCommonAttractor.convergesToSelf {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} (hwp : IsWellPosedCommonAttractor δ T S)
    {A : CompactSubsets δ} (hA : IsCommonAttractor δ T S A) {B : ℕ → CompactSubsets δ}
    (hTB : Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0))
    (hSB : Filter.Tendsto (fun n ↦ hausdorffDist δ (S (B n)) (B n)) Filter.atTop (nhds 0)) :
    ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A :=
  hwp.2 A hA B hTB hSB

/-- Under `Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`, every sequence $(B_n)$ in
$\mathcal{C}(X)$ with $H_\delta(T(B_n), B_n) \to 0$ and $H_\delta(S(B_n), B_n) \to 0$ also
$0$-converges to the common attractor $A$, since $H_\delta(A, A) = 0$ holds automatically for
every common attractor. -/
theorem IsWellPosedCommonAttractor.convergesToZero {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} (hwp : IsWellPosedCommonAttractor δ T S)
    {A : CompactSubsets δ} (hA : IsCommonAttractor δ T S A) {B : ℕ → CompactSubsets δ}
    (hTB : Filter.Tendsto (fun n ↦ hausdorffDist δ (T (B n)) (B n)) Filter.atTop (nhds 0))
    (hSB : Filter.Tendsto (fun n ↦ hausdorffDist δ (S (B n)) (B n)) Filter.atTop (nhds 0)) :
    ConvergesToZero (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A := by
  have hself := hwp.convergesToSelf hA hTB hSB
  rwa [convergesToSelf_iff, hA.hausdorffDist_self_eq_zero, ← convergesToZero_iff] at hself

/-- Single-operator well-posedness of $T$ is equivalent to common-attractor well-posedness of the
diagonal pair $(T, T)$. -/
theorem isWellPosedAttractor_iff_isWellPosedCommonAttractor_self {X : Type*} {δ : X → X → ℝ}
    {T : CompactSubsets δ → CompactSubsets δ} :
    IsWellPosedAttractor δ T ↔ IsWellPosedCommonAttractor δ T T := by
  rw [isWellPosedAttractor_iff, isWellPosedCommonAttractor_iff]
  simp_rw [← isSingleAttractor_iff_isCommonAttractor_self]
  exact ⟨fun ⟨huniq, hconv⟩ ↦ ⟨huniq, fun A hA B hB _ ↦ hconv A hA B hB⟩,
    fun ⟨huniq, hconv⟩ ↦ ⟨huniq, fun A hA B hB ↦ hconv A hA B hB hB⟩⟩

end CommonWellPosedness

/-! ### Quantitative Rational Stability and Well-Posedness of GIFS Hutchinson Pairs -/

section QuantitativeStability

/-- Pointwise upper bound on the eight-term rational maximum $M_{T, S}(A, B)$ in any dislocated
metric space $(Y, \rho)$: whenever $T(A) = A$ and $\rho(A, A) = 0$, every $B \in Y$ satisfies
$M_{T, S}(A, B) \le \rho(A, B) + \rho(B, S(B))$. -/
theorem rationalMax_le_add_of_fixed_left {Y : Type*} {ρ : Y → Y → ℝ}
    (hρ : IsDislocatedMetric ρ) (T S : Y → Y) {A : Y} (hTA : T A = A) (hAA : ρ A A = 0)
    (B : Y) :
    rationalMax ρ T S A B ≤ ρ A B + ρ B (S B) := by
  have hab : 0 ≤ ρ A B := hρ.nonneg A B
  have hbs : 0 ≤ ρ B (S B) := hρ.nonneg B (S B)
  have hba : ρ B A = ρ A B := hρ.symm B A
  have hden : 0 < 1 + ρ A B := by linarith
  have htri : ρ A (S B) ≤ ρ A B + ρ B (S B) := hρ.triangle A B (S B)
  rw [rationalMax_le_iff, hTA, hAA, hba]
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ hden).mpr (by nlinarith)
  · exact (div_le_iff₀ hden).mpr (by nlinarith)
  · exact (div_le_iff₀ hden).mpr (by nlinarith)
  · exact (div_le_iff₀ hden).mpr (by nlinarith)

/-- Quantitative rational stability inequality on any dislocated metric space $(Y, \rho)$: if
$(T, S)$ is a generalized rational contraction with constant $\alpha \in [0, 1)$ and $A \in Y$
satisfies $T(A) = A$ and $\rho(A, A) = 0$, then
$\rho(A, B) \le \frac{1 + \alpha}{1 - \alpha}\,\rho(S(B), B)$ for every $B \in Y$. -/
theorem dist_le_of_isGenRationalContraction_fixed {Y : Type*} {ρ : Y → Y → ℝ}
    (hρ : IsDislocatedMetric ρ) {α : ℝ} {T S : Y → Y}
    (hTS : IsGenRationalContraction ρ α T S) {A : Y} (hTA : T A = A) (hAA : ρ A A = 0)
    (B : Y) :
    ρ A B ≤ (1 + α) / (1 - α) * ρ (S B) B := by
  have htri : ρ A B ≤ ρ (T A) (S B) + ρ (S B) B := by
    rw [hTA]
    exact hρ.triangle A (S B) B
  have hrat : ρ (T A) (S B) ≤ α * (ρ A B + ρ (S B) B) := by
    calc
      ρ (T A) (S B) ≤ α * rationalMax ρ T S A B := hTS.le_mul A B
      _ ≤ α * (ρ A B + ρ B (S B)) :=
        mul_le_mul_of_nonneg_left (rationalMax_le_add_of_fixed_left hρ T S hTA hAA B) hTS.nonneg
      _ = α * (ρ A B + ρ (S B) B) := by rw [hρ.symm B (S B)]
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hTS.lt_one)]
  linarith

/-- Quantitative rational stability inequality on the compact Hausdorff hyperspace
$(\mathcal{C}(X), H_\delta)$: for any generalized rational contraction pair $(T, S)$ with constant
$\alpha \in [0, 1)$ and any $A \in \mathcal{C}(X)$ satisfying $T(A) = A$ and $H_\delta(A, A) = 0$,
every $B \in \mathcal{C}(X)$ satisfies
$H_\delta(A, B) \le \frac{1 + \alpha}{1 - \alpha}\,H_\delta(S(B), B)$. -/
theorem hausdorffDist_le_of_isGenRationalContraction_fixed {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {T S : CompactSubsets δ → CompactSubsets δ}
    (hTS : IsGenRationalContraction (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) α T S)
    {A : CompactSubsets δ} (hTA : T A = A) (hAA : hausdorffDist δ A A = 0)
    (B : CompactSubsets δ) :
    hausdorffDist δ A B ≤ (1 + α) / (1 - α) * hausdorffDist δ (S B) B :=
  dist_le_of_isGenRationalContraction_fixed hd.isDislocatedMetric_hausdorffDist_compactSubsets
    hTS hTA hAA B

/-- Sequential stability of fixed sets of generalized rational contractions on
$(\mathcal{C}(X), H_\delta)$: if $(T, S)$ is a generalized rational contraction pair, $T(A) = A$,
and $H_\delta(A, A) = 0$, then every sequence $(B_n)$ in $\mathcal{C}(X)$ with
$H_\delta(S(B_n), B_n) \to 0$ both $0$-converges and self-converges to $A$. -/
theorem tendsto_of_isGenRationalContraction_fixed {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {T S : CompactSubsets δ → CompactSubsets δ}
    (hTS : IsGenRationalContraction (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) α T S)
    {A : CompactSubsets δ} (hTA : T A = A) (hAA : hausdorffDist δ A A = 0)
    {B : ℕ → CompactSubsets δ}
    (hSB : Filter.Tendsto (fun n ↦ hausdorffDist δ (S (B n)) (B n)) Filter.atTop (nhds 0)) :
    ConvergesToZero (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A ∧
      ConvergesToSelf (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A := by
  have hH := hd.isDislocatedMetric_hausdorffDist_compactSubsets
  have hupper : Filter.Tendsto
      (fun n ↦ (1 + α) / (1 - α) * hausdorffDist δ (S (B n)) (B n)) Filter.atTop (nhds 0) := by
    simpa using hSB.const_mul ((1 + α) / (1 - α))
  have hzero : ConvergesToZero (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) B A := by
    rw [convergesToZero_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hH.nonneg (B n) A) fun n ↦ ?_
    rw [hausdorffDist_symm δ (B n) A]
    exact hausdorffDist_le_of_isGenRationalContraction_fixed hd hTS hTA hAA (B n)
  exact ⟨hzero, hH.convergesToSelf_of_convergesToZero hzero⟩

/-- Any generalized rational contraction pair $(T, S)$ on $(\mathcal{C}(X), H_\delta)$ that admits
a unique common attractor has a well-posed common attractor problem. -/
theorem isWellPosedCommonAttractor_of_existsUnique {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {T S : CompactSubsets δ → CompactSubsets δ}
    (hTS : IsGenRationalContraction (fun U V : CompactSubsets δ ↦ hausdorffDist δ U V) α T S)
    (huniq : ∃! A : CompactSubsets δ, IsCommonAttractor δ T S A) :
    IsWellPosedCommonAttractor δ T S :=
  isWellPosedCommonAttractor_iff.mpr ⟨huniq, fun _ hA _ _ hSB ↦
    (tendsto_of_isGenRationalContraction_fixed hd hTS
      hA.fixed_left hA.hausdorffDist_self_eq_zero hSB).2⟩

private lemma existsUnique_isCommonAttractor_hutchinson {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {N : ℕ} [NeZero N]
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    ∃! A : CompactSubsets δ,
      IsCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) A := by
  let Astar := hutchinsonAttractor hd hcomp hgifs.isGenContractionPair
  have hleft_eq : hutchinsonLeft hd hgifs = compactHutchinsonOp f
      (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair
        (hgifs.isGenContractionPair i)) :=
    funext fun U ↦ (hutchinsonLeft_def hd hgifs U).trans (hutchinsonOp_def f _ U)
  have hright_eq : hutchinsonRight hd hgifs = compactHutchinsonOp g
      (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair
        (hgifs.isGenContractionPair i)) :=
    funext fun U ↦ (hutchinsonRight_def hd hgifs U).trans (hutchinsonOp_def g _ U)
  have hAstar : IsCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) Astar := by
    refine IsCommonAttractor.of_global ?_ ?_ (fun B ↦ ?_) (fun B ↦ ?_)
    · rw [hleft_eq]
      exact hutchinsonAttractor_left hd hcomp hgifs.isGenContractionPair
    · rw [hright_eq]
      exact hutchinsonAttractor_right hd hcomp hgifs.isGenContractionPair
    · rw [hleft_eq]
      exact convergesToZero_iff.mp
        (tendsto_hutchinson_iterate_left hd hcomp hgifs.isGenContractionPair B)
    · rw [hright_eq]
      exact convergesToZero_iff.mp
        (tendsto_hutchinson_iterate_right hd hcomp hgifs.isGenContractionPair B)
  exact ⟨Astar, hAstar, fun U hU ↦
    IsCommonAttractor.isGenContractionPair_unique hd (prop21_hutchinson_contraction hd hgifs)
      hU hAstar⟩

/-- On any nonempty $0$-complete dislocated metric space $(X, \delta)$, the common attractor
problem for the finite Hutchinson operators
(`Papers.arxiv_2306_00729.hutchinsonLeft`, `Papers.arxiv_2306_00729.hutchinsonRight`)
generated by any nonempty GIFS is well-posed. -/
theorem thm43_gifs_isWellPosedCommonAttractor {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {N : ℕ} [NeZero N]
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    IsWellPosedCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) :=
  isWellPosedCommonAttractor_of_existsUnique hd (hgifs.isGenRationalContraction hd)
    (existsUnique_isCommonAttractor_hutchinson hd hcomp hgifs)

/-- On any nonempty self-complete dislocated metric space $(X, \delta)$, the common attractor
problem for the finite Hutchinson operators generated by any nonempty GIFS is well-posed. -/
theorem thm43_gifs_of_isSelfComplete {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsSelfComplete δ) {N : ℕ} [NeZero N]
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    IsWellPosedCommonAttractor δ (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) :=
  thm43_gifs_isWellPosedCommonAttractor hd (hcomp.isZeroComplete hd) hgifs

/-- Single-operator specialization: for any nonempty family of contractions $f_1, \dots, f_N$
forming a diagonal GIFS $(f, f)$ on a nonempty $0$-complete dislocated metric space $(X, \delta)$,
the single-operator attractor problem for `Papers.arxiv_2306_00729.hutchinsonLeft` is
well-posed. -/
theorem thm43_single_gifs_isWellPosedAttractor {X : Type*} [Nonempty X] {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) {N : ℕ} [NeZero N]
    {f : Fin N → X → X} {α : Fin N → ℝ} (hf : IsGIFS δ f f α) :
    IsWellPosedAttractor δ (hutchinsonLeft hd hf) := by
  have heq : hutchinsonRight hd hf = hutchinsonLeft hd hf :=
    funext fun U ↦ (hutchinsonRight_def hd hf U).trans (hutchinsonLeft_def hd hf U).symm
  have hwp := thm43_gifs_isWellPosedCommonAttractor hd hcomp hf
  rw [heq] at hwp
  exact isWellPosedAttractor_iff_isWellPosedCommonAttractor_self.mpr hwp

end QuantitativeStability

/-! ### Concrete Non-Vacuity Witness on $(\mathbb{R}, \delta_{3/2})$ -/

section ConcreteWitness

/-- Joint satisfiability and well-posedness witness on the non-metric, non-partial-metric
dislocated metric space $(\mathbb{R}, \delta_{3/2})$: there exists a two-pair GIFS with contraction
factor $1/2$ admitting $\{0\}$ as its unique common attractor and satisfying
`Papers.arxiv_2306_00729.IsWellPosedCommonAttractor`. -/
theorem isWellPosedCommonAttractor_skewThreeHalvesDist :
    ∃ (f g : Fin 2 → ℝ → ℝ) (α : Fin 2 → ℝ) (hgifs : IsGIFS skewThreeHalvesDist f g α),
      maxFactor α = (1 / 2 : ℝ) ∧
        IsCommonAttractor skewThreeHalvesDist
          (hutchinsonLeft isDislocatedMetric_skewThreeHalvesDist hgifs)
          (hutchinsonRight isDislocatedMetric_skewThreeHalvesDist hgifs)
          (CompactSubsets.singleton 0) ∧
        IsWellPosedCommonAttractor skewThreeHalvesDist
          (hutchinsonLeft isDislocatedMetric_skewThreeHalvesDist hgifs)
          (hutchinsonRight isDislocatedMetric_skewThreeHalvesDist hgifs) := by
  rcases exists_isGIFS_isCommonAttractor_skewThreeHalvesDist with
    ⟨f, g, α, hgifs, hmax, _, hattr⟩
  exact ⟨f, g, α, hgifs, hmax, hattr,
    thm43_gifs_isWellPosedCommonAttractor isDislocatedMetric_skewThreeHalvesDist
      isZeroComplete_skewThreeHalvesDist hgifs⟩

end ConcreteWitness

end Papers.arxiv_2306_00729
