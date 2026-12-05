module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09174.Defs

/-!
# Mixed Frequency Index Sets, Superposition Bounds, and Non-Equidistant Mixed Matrix

Formalization of Section 3.2.1 (`\label{sec:3.2.1}`) and the non-equidistant mixed evaluation
matrix `\eqref{eq:16}` from Daniel Potts and Pascal Schröter, *ANOVA approximation with mixed
tensor product basis on scattered points* (`NFMT.tex`, lines
303–488 and 537–540), built on `Papers.«arxiv-2306.09174».Defs`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **Coordinate and full hypercube frequency sets**:
  * `coordHypercube`, `coordHypercube_def`, `mem_coordHypercube_exp_iff`,
    `mem_coordHypercube_cos_iff`, `mem_coordHypercube_alg_iff`, `card_coordHypercube`.
  * `hypercubeFreqSet`, `hypercubeFreqSet_def`, `mem_hypercubeFreqSet_iff`,
    `card_hypercubeFreqSet`.
  * `toExpIndex`, `mixedToExpIndex`, `toExpIndex_mem_coordHypercube_exp`,
    `mixedToExpIndex_mem_hypercubeFreqSet`, `map_mixedToExpIndex_hypercubeFreqSet_subset`.
* **Thinned and grouped frequency sets**:
  * `coordThinned`, `coordThinned_def`, `mem_coordThinned_iff`, `card_coordThinned`.
  * `thinnedFreqSet`, `thinnedFreqSet_def`, `mem_thinnedFreqSet_iff`, `card_thinnedFreqSet`,
    `coeffSupp_eq_of_mem_thinnedFreqSet`, `disjoint_thinnedFreqSet_of_ne`.
  * `groupedFreqSet`, `groupedFreqSet_def`, `mem_groupedFreqSet_iff`, `card_groupedFreqSet`,
    `coeffSupp_mem_of_mem_groupedFreqSet`.
* **Superposition sets, cardinality bounds, erratum witness, and Figure 1 witness**:
  * `superpositionSet`, `superpositionSet_def`, `mem_superpositionSet_iff`,
    `card_superpositionSet`, `card_superpositionSet_le`.
  * `erratum_lemma_s2_superpositionSet_card`.
  * `card_groupedFreqSet_superpositionSet_le`.
  * `groupedFreqSet_nfmt_figure1_witness`.
* **Non-equidistant mixed evaluation matrix**:
  * `mixedEvalMatrix`, `mixedEvalMatrix_def`, `mixedEvalMatrix_apply`,
    `mixedEvalMatrix_mulVec`, `mixedEvalMatrix_mulVec_attach`, `mixedEvalMatrix_mulVec_sum`,
    `mixedEvalMatrix_transpose_mulVec`, `mixedEvalMatrix_conjTranspose_mulVec`.

## Source correspondence

* `NFMT.tex`:
  * Section `\label{sec:3.2.1}` (lines 303–488):
    * Full hypercube frequency set `\eqref{eq:1}` and cardinality `\eqref{eq:12}` (lines 305–319):
      `coordHypercube`, `card_coordHypercube`, `hypercubeFreqSet`, `card_hypercubeFreqSet`.
    * Thinned frequency set `\eqref{eq:9}` and cardinality `\eqref{eq:20}` (lines 320–337):
      `coordThinned`, `card_coordThinned`, `thinnedFreqSet`, `card_thinnedFreqSet`,
      `coeffSupp_eq_of_mem_thinnedFreqSet`, `disjoint_thinnedFreqSet_of_ne`.
    * Grouped frequency set `\eqref{eq:10}` (lines 338–341):
      `groupedFreqSet`, `card_groupedFreqSet`, `coeffSupp_mem_of_mem_groupedFreqSet`.
    * Superposition set `\eqref{eq:21}` (lines 342–346):
      `superpositionSet`.
    * Lemma `\label{s:2}`, `\eqref{eq:31}` (lines 347–364):
      `card_superpositionSet_le`, `erratum_lemma_s2_superpositionSet_card`,
      `card_groupedFreqSet_superpositionSet_le`.
    * Figure `\ref{f:1}` and Example (lines 484–488):
      `groupedFreqSet_nfmt_figure1_witness`.
  * Section `\label{sec:4}` (lines 537–540), equation `\eqref{eq:16}`:
    * Non-equidistant mixed evaluation matrix:
      `mixedEvalMatrix`, `mixedEvalMatrix_mulVec`, `mixedEvalMatrix_transpose_mulVec`,
      `mixedEvalMatrix_conjTranspose_mulVec`.

## Formalization notes

* **Dropped `i = 0` (`∅`) summand in the proof of Lemma `\label{s:2}` (line 360)**:
  In `NFMT.tex`, line 360 estimates `|U_{d_s}| \le \sum_{i=1}^{d_s} \binom{d}{i} \le d_s d^{d_s}`,
  omitting the `i = 0` (`\emptyset`) term from `U_{d_s}`. For `d_s = 1`, this intermediate bound
  fails: `erratum_lemma_s2_superpositionSet_card` witnesses `|U_1| = 3 > 1 \cdot 2^1` on `Fin 2`.
  For `d_s \ge 2` and `2 d_s \le d`, `card_superpositionSet_le` proves that the full bound
  `|U_{d_s}| \le d_s d^{d_s}` still holds because `d_s! \ge 2` absorbs the extra `i = 0` term.
  Moreover, the main bound of Lemma `\label{s:2}`
  (`|\mathcal{I}(U_{d_s})| \le d_s (d N_{\max})^{d_s}`) holds for all `d_s \ge 1`
  (`card_groupedFreqSet_superpositionSet_le`), since for `d_s = 1` the `1` from `\emptyset`
  satisfies `1 + d (N_{\max} - 1) \le d N_{\max}`.
-/

public section

namespace Papers.arxiv_2306_09174

open scoped Matrix

/-! ### 1. Coordinate and Full Hypercube Frequency Sets -/

section HypercubeFrequencySets

/-- One-dimensional hypercube frequency index set for basis kind `k` and even bandwidth `N`:
`[-N/2, N/2) ∩ ℤ` for `.exp` and `[0, N/2) ∩ ℕ` for `.cos` and `.alg`. -/
def coordHypercube (k : BasisKind) (N : ℕ) : Finset k.Index :=
  match k with
  | .exp => Finset.Ico (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ)
  | .cos => Finset.range (N / 2)
  | .alg => Finset.range (N / 2)

/-- Defining equation for `coordHypercube`. -/
theorem coordHypercube_def (k : BasisKind) (N : ℕ) :
    coordHypercube k N =
      match k with
      | .exp => Finset.Ico (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ)
      | .cos => Finset.range (N / 2)
      | .alg => Finset.range (N / 2) := by
  unfold coordHypercube
  rfl

/-- Explicit description of `coordHypercube .exp N`. -/
theorem coordHypercube_exp (N : ℕ) :
    coordHypercube .exp N = Finset.Ico (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ) := by
  unfold coordHypercube
  rfl

/-- Explicit description of `coordHypercube .cos N`. -/
theorem coordHypercube_cos (N : ℕ) :
    coordHypercube .cos N = Finset.range (N / 2) := by
  unfold coordHypercube
  rfl

/-- Explicit description of `coordHypercube .alg N`. -/
theorem coordHypercube_alg (N : ℕ) :
    coordHypercube .alg N = Finset.range (N / 2) := by
  unfold coordHypercube
  rfl

/-- Membership characterization for `coordHypercube .exp N`. -/
@[simp, grind =]
theorem mem_coordHypercube_exp_iff (N : ℕ) (n : ℤ) :
    @Membership.mem ℤ (Finset ℤ) _ (coordHypercube .exp N) n ↔
      -((N / 2 : ℕ) : ℤ) ≤ n ∧ n < ((N / 2 : ℕ) : ℤ) := by
  rw [coordHypercube_exp, Finset.mem_Ico]

/-- Membership characterization for `coordHypercube .cos N`. -/
@[simp, grind =]
theorem mem_coordHypercube_cos_iff (N n : ℕ) :
    @Membership.mem ℕ (Finset ℕ) _ (coordHypercube .cos N) n ↔ n < N / 2 := by
  rw [coordHypercube_cos, Finset.mem_range]

/-- Membership characterization for `coordHypercube .alg N`. -/
@[simp, grind =]
theorem mem_coordHypercube_alg_iff (N n : ℕ) :
    @Membership.mem ℕ (Finset ℕ) _ (coordHypercube .alg N) n ↔ n < N / 2 := by
  rw [coordHypercube_alg, Finset.mem_range]

/-- The zero frequency index belongs to `coordHypercube k N` if and only if `2 ≤ N`. -/
theorem zero_mem_coordHypercube_iff (k : BasisKind) (N : ℕ) :
    (0 : k.Index) ∈ coordHypercube k N ↔ 2 ≤ N := by
  cases k
  · rw [mem_coordHypercube_exp_iff]
    omega
  · rw [mem_coordHypercube_cos_iff]
    omega
  · rw [mem_coordHypercube_alg_iff]
    omega

/-- Cardinality of `coordHypercube k N` for an even bandwidth `N`: `N` for `.exp` and `N / 2` for
`.cos` and `.alg`. -/
theorem card_coordHypercube (k : BasisKind) {N : ℕ} (hN : Even N) :
    (coordHypercube k N).card = if k = .exp then N else N / 2 := by
  obtain ⟨m, rfl⟩ := hN
  cases k
  · rw [coordHypercube_exp, Int.card_Ico]
    have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf]
    simp only [↓reduceIte]
    omega
  · rw [coordHypercube_cos, Finset.card_range]
    simp
  · rw [coordHypercube_alg, Finset.card_range]
    simp

/-- Full `ι`-dimensional hypercube frequency set for signature `sig` and bandwidth vector `N`. -/
noncomputable def hypercubeFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (N : ι → ℕ) : Finset (MixedIndex sig) :=
  let _ := Classical.decEq ι
  Fintype.piFinset fun j ↦ coordHypercube (sig j) (N j)

/-- Defining equation for `hypercubeFreqSet`. -/
theorem hypercubeFreqSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] (sig : ι → BasisKind)
    (N : ι → ℕ) :
    hypercubeFreqSet sig N = Fintype.piFinset fun j ↦ coordHypercube (sig j) (N j) := by
  unfold hypercubeFreqSet
  have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  dsimp only
  rw [hdec]

/-- Membership characterization for `hypercubeFreqSet`. -/
@[simp, grind =]
theorem mem_hypercubeFreqSet_iff {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (N : ι → ℕ) (k : MixedIndex sig) :
    k ∈ hypercubeFreqSet sig N ↔ ∀ j, k j ∈ coordHypercube (sig j) (N j) := by
  classical
  rw [hypercubeFreqSet_def, Fintype.mem_piFinset]

/-- Cardinality formula for `hypercubeFreqSet` when every bandwidth `N j` is
even. -/
theorem card_hypercubeFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind) {N : ι → ℕ}
    (hN : ∀ j, Even (N j)) :
    (hypercubeFreqSet sig N).card = ∏ j : ι, if sig j = .exp then N j else N j / 2 := by
  classical
  rw [hypercubeFreqSet_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact card_coordHypercube (sig j) (hN j)

/-- Coordinatewise embedding of `k.Index` into `ℤ`: the identity for `.exp` and `Int.ofNat` for
`.cos` and `.alg`. -/
def toExpIndex : (k : BasisKind) → k.Index → ℤ
  | .exp, n => n
  | .cos, n => Int.ofNat n
  | .alg, n => Int.ofNat n

/-- Defining equation for `toExpIndex`. -/
theorem toExpIndex_def (k : BasisKind) (n : k.Index) :
    toExpIndex k n =
      match k, n with
      | .exp, n => n
      | .cos, n => Int.ofNat n
      | .alg, n => Int.ofNat n := by
  cases k <;> rfl

/-- Evaluation of `toExpIndex` on `.exp` indices. -/
@[simp, grind =]
theorem toExpIndex_exp (n : ℤ) : toExpIndex .exp n = n := by
  unfold toExpIndex
  rfl

/-- Evaluation of `toExpIndex` on `.cos` indices. -/
@[simp, grind =]
theorem toExpIndex_cos (n : ℕ) : toExpIndex .cos n = (n : ℤ) := by
  unfold toExpIndex
  rfl

/-- Evaluation of `toExpIndex` on `.alg` indices. -/
@[simp, grind =]
theorem toExpIndex_alg (n : ℕ) : toExpIndex .alg n = (n : ℤ) := by
  unfold toExpIndex
  rfl

/-- `toExpIndex` sends zero to zero for every basis kind. -/
@[simp]
theorem toExpIndex_zero (k : BasisKind) : toExpIndex k 0 = 0 := by
  cases k <;> simp

/-- `toExpIndex k n = 0` holds if and only if `n = 0`. -/
@[simp]
theorem toExpIndex_eq_zero_iff (k : BasisKind) (n : k.Index) :
    toExpIndex k n = 0 ↔ n = 0 := by
  cases k
  · simp
  · simp
  · simp

/-- `toExpIndex k` is injective for every basis kind `k`. -/
theorem toExpIndex_injective (k : BasisKind) : Function.Injective (toExpIndex k) := by
  cases k
  · intro a b hab; exact hab
  · intro a b hab; exact Int.ofNat.inj hab
  · intro a b hab; exact Int.ofNat.inj hab

/-- `toExpIndex` embeds `coordHypercube k N` into `coordHypercube .exp N`. -/
theorem toExpIndex_mem_coordHypercube_exp {k : BasisKind} {N : ℕ} {n : k.Index}
    (hn : n ∈ coordHypercube k N) :
    toExpIndex k n ∈ coordHypercube .exp N := by
  cases k
  · simpa using hn
  · rw [mem_coordHypercube_cos_iff] at hn
    rw [toExpIndex_cos, mem_coordHypercube_exp_iff]
    omega
  · rw [mem_coordHypercube_alg_iff] at hn
    rw [toExpIndex_alg, mem_coordHypercube_exp_iff]
    omega

/-- Coordinatewise embedding of `MixedIndex sig` into exponential multi-indices `ι → ℤ`. -/
def mixedToExpIndex {ι : Type*} (sig : ι → BasisKind) (k : MixedIndex sig) :
    MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp) :=
  fun j ↦ toExpIndex (sig j) (k j)

/-- Defining equation for `mixedToExpIndex`. -/
theorem mixedToExpIndex_def {ι : Type*} (sig : ι → BasisKind) (k : MixedIndex sig) :
    mixedToExpIndex sig k = fun j ↦ toExpIndex (sig j) (k j) := by
  unfold mixedToExpIndex
  rfl

/-- Coordinate evaluation of `mixedToExpIndex`. -/
@[simp, grind =]
theorem mixedToExpIndex_apply {ι : Type*} (sig : ι → BasisKind) (k : MixedIndex sig) (j : ι) :
    mixedToExpIndex sig k j = toExpIndex (sig j) (k j) := by
  unfold mixedToExpIndex
  rfl

/-- `mixedToExpIndex` sends `0` to `0`. -/
@[simp]
theorem mixedToExpIndex_zero {ι : Type*} (sig : ι → BasisKind) :
    mixedToExpIndex sig 0 = 0 := by
  ext j
  simp

/-- `mixedToExpIndex sig` is injective. -/
theorem mixedToExpIndex_injective {ι : Type*} (sig : ι → BasisKind) :
    Function.Injective (mixedToExpIndex sig) := by
  intro k₁ k₂ h
  ext j
  exact toExpIndex_injective (sig j) (congrFun h j)

/-- `mixedToExpIndex sig` preserves `Function.coeffSupp`. -/
@[simp]
theorem coeffSupp_mixedToExpIndex {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (k : MixedIndex sig) :
    Function.coeffSupp (mixedToExpIndex sig k) = Function.coeffSupp k := by
  ext j
  simp

/-- `mixedToExpIndex` maps `hypercubeFreqSet sig N` into the pure `.exp` hypercube frequency
set with the same bandwidths `N`. -/
theorem mixedToExpIndex_mem_hypercubeFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {N : ι → ℕ} {k : MixedIndex sig} (hk : k ∈ hypercubeFreqSet sig N) :
    mixedToExpIndex sig k ∈ hypercubeFreqSet (fun _ ↦ BasisKind.exp) N := by
  rw [mem_hypercubeFreqSet_iff] at hk ⊢
  intro j
  exact toExpIndex_mem_coordHypercube_exp (hk j)

/-- Embedded image of `hypercubeFreqSet sig N` inside the pure `.exp` hypercube frequency set. -/
theorem map_mixedToExpIndex_hypercubeFreqSet_subset {ι : Type*} [Fintype ι]
    (sig : ι → BasisKind) (N : ι → ℕ) :
    (hypercubeFreqSet sig N).map ⟨mixedToExpIndex sig, mixedToExpIndex_injective sig⟩ ⊆
      hypercubeFreqSet (fun _ ↦ BasisKind.exp) N := by
  intro m hm
  rw [Finset.mem_map] at hm
  obtain ⟨k, hk, rfl⟩ := hm
  exact mixedToExpIndex_mem_hypercubeFreqSet sig hk

/-- Cardinality of `hypercubeFreqSet sig N` is bounded above by the cardinality of the pure `.exp`
hypercube frequency set with bandwidths `N`. -/
theorem card_hypercubeFreqSet_le_exp {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (N : ι → ℕ) :
    (hypercubeFreqSet sig N).card ≤ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).card := by
  calc
    (hypercubeFreqSet sig N).card =
        ((hypercubeFreqSet sig N).map
          ⟨mixedToExpIndex sig, mixedToExpIndex_injective sig⟩).card :=
      (Finset.card_map _).symm
    _ ≤ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).card :=
      Finset.card_le_card (map_mixedToExpIndex_hypercubeFreqSet_subset sig N)

end HypercubeFrequencySets

/-! ### 2. Thinned and Grouped Frequency Sets -/

section ThinnedAndGroupedFrequencySets

/-- One-dimensional thinned frequency set for basis kind `k` and bandwidth `N`: `{0}` when
`N = 0`, and `coordHypercube k N` with `0` removed when `N ≠ 0`. -/
def coordThinned (k : BasisKind) (N : ℕ) : Finset k.Index :=
  if N = 0 then {0} else (coordHypercube k N).erase 0

/-- Defining equation for `coordThinned`. -/
theorem coordThinned_def (k : BasisKind) (N : ℕ) :
    coordThinned k N = if N = 0 then {0} else (coordHypercube k N).erase 0 := by
  unfold coordThinned
  rfl

/-- Membership characterization for `coordThinned`. -/
@[simp, grind =]
theorem mem_coordThinned_iff (k : BasisKind) (N : ℕ) (n : k.Index) :
    n ∈ coordThinned k N ↔ (N = 0 ∧ n = 0) ∨ (N ≠ 0 ∧ n ≠ 0 ∧ n ∈ coordHypercube k N) := by
  rw [coordThinned_def]
  split_ifs with hN
  · simp [hN]
  · simp [hN, Finset.mem_erase]

/-- Zero belongs to `coordThinned k N` if and only if `N = 0`. -/
theorem zero_mem_coordThinned_iff (k : BasisKind) (N : ℕ) :
    (0 : k.Index) ∈ coordThinned k N ↔ N = 0 := by
  simp

/-- Every element of `coordThinned k N` is nonzero when `N ≠ 0`. -/
theorem ne_zero_of_mem_coordThinned {k : BasisKind} {N : ℕ} (hN : N ≠ 0) {n : k.Index}
    (hn : n ∈ coordThinned k N) :
    n ≠ 0 := by
  rw [mem_coordThinned_iff] at hn
  rcases hn with ⟨rfl, _⟩ | ⟨_, hne, _⟩
  · exact absurd rfl hN
  · exact hne

/-- `coordThinned k N` is contained in `coordHypercube k N` whenever `N ≠ 0`. -/
theorem coordThinned_subset_coordHypercube {k : BasisKind} {N : ℕ} (hN : N ≠ 0) :
    coordThinned k N ⊆ coordHypercube k N := by
  rw [coordThinned_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN]
  exact Finset.erase_subset 0 _

/-- Cardinality of `coordThinned k N` for an even bandwidth `N`: `1` when `N = 0`, `N - 1` when
`N ≠ 0` and `k = .exp`, and `N / 2 - 1` otherwise. -/
theorem card_coordThinned (k : BasisKind) {N : ℕ} (hN : Even N) :
    (coordThinned k N).card =
      if N = 0 then 1 else if k = .exp then N - 1 else N / 2 - 1 := by
  rw [coordThinned_def]
  by_cases h0 : N = 0
  · subst h0
    simp
  · have h2 : 2 ≤ N := by
      obtain ⟨m, rfl⟩ := hN
      omega
    have hzero : (0 : k.Index) ∈ coordHypercube k N :=
      (zero_mem_coordHypercube_iff k N).mpr h2
    simp only [h0, ↓reduceIte]
    rw [Finset.card_erase_of_mem hzero, card_coordHypercube k hN]
    cases k <;> simp

/-- `toExpIndex` maps `coordThinned k N` into `coordThinned .exp N`. -/
theorem toExpIndex_mem_coordThinned_exp {k : BasisKind} {N : ℕ} {n : k.Index}
    (hn : n ∈ coordThinned k N) :
    toExpIndex k n ∈ coordThinned .exp N := by
  rw [mem_coordThinned_iff] at hn ⊢
  rcases hn with ⟨rfl, rfl⟩ | ⟨hN, hne, hmem⟩
  · left
    exact ⟨rfl, toExpIndex_zero k⟩
  · right
    refine ⟨hN, ?_, toExpIndex_mem_coordHypercube_exp hmem⟩
    simpa [toExpIndex_eq_zero_iff] using hne

/-- Thinned `ι`-dimensional product frequency set for signature `sig` and bandwidth vector `N`:
coordinates with `N j = 0` are pinned to `0`, and coordinates with `N j ≠ 0` avoid `0`. -/
noncomputable def thinnedFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (N : ι → ℕ) : Finset (MixedIndex sig) :=
  let _ := Classical.decEq ι
  Fintype.piFinset fun j ↦ coordThinned (sig j) (N j)

/-- Defining equation for `thinnedFreqSet`. -/
theorem thinnedFreqSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] (sig : ι → BasisKind)
    (N : ι → ℕ) :
    thinnedFreqSet sig N = Fintype.piFinset fun j ↦ coordThinned (sig j) (N j) := by
  unfold thinnedFreqSet
  have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  dsimp only
  rw [hdec]

/-- Membership characterization for `thinnedFreqSet`. -/
@[simp, grind =]
theorem mem_thinnedFreqSet_iff {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (N : ι → ℕ) (k : MixedIndex sig) :
    k ∈ thinnedFreqSet sig N ↔ ∀ j, k j ∈ coordThinned (sig j) (N j) := by
  classical
  rw [thinnedFreqSet_def, Fintype.mem_piFinset]

/-- Cardinality formula for `thinnedFreqSet` when every bandwidth `N j` is
even. -/
theorem card_thinnedFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind) {N : ι → ℕ}
    (hN : ∀ j, Even (N j)) :
    (thinnedFreqSet sig N).card =
      ∏ j : ι, if N j = 0 then 1 else if sig j = .exp then N j - 1 else N j / 2 - 1 := by
  classical
  rw [thinnedFreqSet_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact card_coordThinned (sig j) (hN j)

/-- Every multi-index in `thinnedFreqSet sig N` has coordinate support `u` when `N` is supported
exactly on `u`. -/
theorem coeffSupp_eq_of_mem_thinnedFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {u : Finset ι} {N : ι → ℕ} (hN : ∀ j, j ∈ u ↔ N j ≠ 0) {k : MixedIndex sig}
    (hk : k ∈ thinnedFreqSet sig N) :
    Function.coeffSupp k = u := by
  rw [mem_thinnedFreqSet_iff] at hk
  ext j
  rw [Function.mem_coeffSupp_iff, hN j]
  have hmem := hk j
  rw [mem_coordThinned_iff] at hmem
  rcases hmem with ⟨h0, hk0⟩ | ⟨hne, hkne, _⟩
  · simp [h0, hk0]
  · simp [hne, hkne]

/-- Thinned frequency sets corresponding to distinct coordinate supports `u ≠ v` are disjoint. -/
theorem disjoint_thinnedFreqSet_of_ne {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {u v : Finset ι} (huv : u ≠ v) {Nu Nv : ι → ℕ} (hu : ∀ j, j ∈ u ↔ Nu j ≠ 0)
    (hv : ∀ j, j ∈ v ↔ Nv j ≠ 0) :
    Disjoint (thinnedFreqSet sig Nu) (thinnedFreqSet sig Nv) :=
  Finset.disjoint_left.mpr fun _ hk₁ hk₂ ↦
    huv ((coeffSupp_eq_of_mem_thinnedFreqSet sig hu hk₁).symm.trans
      (coeffSupp_eq_of_mem_thinnedFreqSet sig hv hk₂))

/-- Grouped frequency set `\mathcal{I}(U)` formed as the union of thinned frequency sets
`thinnedFreqSet sig (N u)` over `u ∈ U`. -/
noncomputable def groupedFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) : Finset (MixedIndex sig) :=
  U.biUnion fun u ↦ thinnedFreqSet sig (N u)

/-- Defining equation for `groupedFreqSet`. -/
theorem groupedFreqSet_def {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) :
    groupedFreqSet sig U N = U.biUnion fun u ↦ thinnedFreqSet sig (N u) := by
  unfold groupedFreqSet
  rfl

/-- Membership characterization for `groupedFreqSet`. -/
@[simp, grind =]
theorem mem_groupedFreqSet_iff {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ) (k : MixedIndex sig) :
    k ∈ groupedFreqSet sig U N ↔ ∃ u ∈ U, k ∈ thinnedFreqSet sig (N u) := by
  rw [groupedFreqSet_def, Finset.mem_biUnion]

/-- Cardinality of `groupedFreqSet sig U N` decomposes as the sum of the cardinalities of
`thinnedFreqSet sig (N u)` whenever each `N u` is supported on `u`. -/
theorem card_groupedFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (U : Finset (Finset ι)) {N : Finset ι → ι → ℕ} (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) :
    (groupedFreqSet sig U N).card = ∑ u ∈ U, (thinnedFreqSet sig (N u)).card := by
  rw [groupedFreqSet_def]
  refine Finset.card_biUnion fun u hu v hv huv ↦ ?_
  exact disjoint_thinnedFreqSet_of_ne sig huv (hN u hu) (hN v hv)

/-- Every multi-index in `groupedFreqSet sig U N` has coordinate support in `U` whenever each
`N u` is supported on `u`. -/
theorem coeffSupp_mem_of_mem_groupedFreqSet {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {U : Finset (Finset ι)} {N : Finset ι → ι → ℕ} (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0)
    {k : MixedIndex sig} (hk : k ∈ groupedFreqSet sig U N) :
    Function.coeffSupp k ∈ U := by
  rw [mem_groupedFreqSet_iff] at hk
  obtain ⟨u, hu, hku⟩ := hk
  rwa [coeffSupp_eq_of_mem_thinnedFreqSet sig (hN u hu) hku]

end ThinnedAndGroupedFrequencySets

/-! ### 3. Superposition Sets, Cardinality Bounds, Erratum Witness, and Figure 1 Witness -/

section SuperpositionSets

/-- The superposition index set `U_{d_s}` consisting of all coordinate subsets `u ⊆ ι` of
cardinality at most `ds`. -/
def superpositionSet (ι : Type*) [Fintype ι] (ds : ℕ) : Finset (Finset ι) :=
  Finset.univ.filter fun u ↦ u.card ≤ ds

/-- Defining equation for `superpositionSet`. -/
theorem superpositionSet_def (ι : Type*) [Fintype ι] (ds : ℕ) :
    superpositionSet ι ds = Finset.univ.filter fun u ↦ u.card ≤ ds := by
  unfold superpositionSet
  rfl

/-- Membership characterization for `superpositionSet`. -/
@[simp, grind =]
theorem mem_superpositionSet_iff (ι : Type*) [Fintype ι] (ds : ℕ) (u : Finset ι) :
    u ∈ superpositionSet ι ds ↔ u.card ≤ ds := by
  simp [superpositionSet_def]

/-- Exact binomial sum formula for `(superpositionSet ι ds).card`. -/
theorem card_superpositionSet (ι : Type*) [Fintype ι] (ds : ℕ) :
    (superpositionSet ι ds).card = ∑ i ∈ Finset.range (ds + 1), (Fintype.card ι).choose i := by
  classical
  have hpart :
      superpositionSet ι ds =
        (Finset.range (ds + 1)).biUnion fun i ↦ Finset.powersetCard i (Finset.univ : Finset ι) := by
    ext u
    simp only [mem_superpositionSet_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Nat.lt_succ_iff]
    exact ⟨fun hu ↦ ⟨u.card, hu, rfl⟩, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun u hui huj ↦ hij (by
      rw [Finset.mem_powersetCard] at hui huj
      exact hui.2.symm.trans huj.2)

private lemma choose_le_choose_of_le_half {d r ds : ℕ} (hr : r ≤ ds) (hd : 2 * ds ≤ d) :
    d.choose r ≤ d.choose ds := by
  have hstep : ∀ k : ℕ, r + k ≤ ds → d.choose r ≤ d.choose (r + k) := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hlt : r + k < d / 2 := by omega
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hlt)
  simpa [Nat.add_sub_of_le hr] using hstep (ds - r) (by omega)

/-- Upper bound `(superpositionSet ι ds).card ≤ ds * Fintype.card ι ^ ds` for `2 ≤ ds` and
`2 * ds ≤ Fintype.card ι`. -/
theorem card_superpositionSet_le (ι : Type*) [Fintype ι] {ds : ℕ} (hds : 2 ≤ ds)
    (hd : 2 * ds ≤ Fintype.card ι) :
    (superpositionSet ι ds).card ≤ ds * Fintype.card ι ^ ds := by
  rw [card_superpositionSet]
  set d := Fintype.card ι
  have hsum :
      ∑ i ∈ Finset.range (ds + 1), d.choose i ≤ ∑ _i ∈ Finset.range (ds + 1), d.choose ds :=
    Finset.sum_le_sum fun i hi ↦
      choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hd
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hfac : 2 ≤ Nat.factorial ds := by
    simpa [Nat.factorial_two] using Nat.factorial_le hds
  have hadd : ds + 1 ≤ 2 * ds := by omega
  have hmul : (ds + 1) * d.choose ds ≤ ds * (Nat.factorial ds * d.choose ds) := by
    calc
      (ds + 1) * d.choose ds ≤ (2 * ds) * d.choose ds := Nat.mul_le_mul_right _ hadd
      _ ≤ (Nat.factorial ds * ds) * d.choose ds :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)
      _ = ds * (Nat.factorial ds * d.choose ds) := by ring
  have hdesc : Nat.factorial ds * d.choose ds ≤ d ^ ds := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow d ds
  exact hsum.trans (hmul.trans (Nat.mul_le_mul_left ds hdesc))

/-- Explicit erratum witness for the intermediate cardinality step in the proof of the
superposition bound: when `d = 2` and `ds = 1`, `superpositionSet (Fin 2) 1` has cardinality `3`
(including `∅`), so `3 ≤ 1 * 2 ^ 1` fails. -/
theorem erratum_lemma_s2_superpositionSet_card :
    (superpositionSet (Fin 2) 1).card = 3 ∧ ¬ (3 ≤ 1 * 2 ^ 1) := by
  constructor
  · rw [card_superpositionSet, Fintype.card_fin]
    decide
  · decide

private lemma card_thinnedFreqSet_le_pow {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {u : Finset ι} {N : ι → ℕ} {ds Nmax : ℕ} (hu : u.card ≤ ds) (hNmax : 1 ≤ Nmax)
    (hN : ∀ j, Even (N j) ∧ (j ∈ u ↔ N j ≠ 0) ∧ N j ≤ Nmax) :
    (thinnedFreqSet sig N).card ≤ Nmax ^ ds := by
  classical
  rw [card_thinnedFreqSet sig (fun j ↦ (hN j).1)]
  have hprod :
      (∏ j : ι, if N j = 0 then 1 else if sig j = .exp then N j - 1 else N j / 2 - 1) =
        ∏ j ∈ u, if N j = 0 then 1 else if sig j = .exp then N j - 1 else N j / 2 - 1 := by
    refine (Finset.prod_subset (Finset.subset_univ u) fun j _ hj ↦ ?_).symm
    have h0 : N j = 0 := by
      by_contra hne
      exact hj ((hN j).2.1.mpr hne)
    simp [h0]
  rw [hprod]
  have hterm :
      ∏ j ∈ u, (if N j = 0 then 1 else if sig j = .exp then N j - 1 else N j / 2 - 1) ≤
        ∏ _j ∈ u, Nmax := by
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have hle := (hN j).2.2
    split_ifs <;> omega
  rw [Finset.prod_const] at hterm
  exact hterm.trans (Nat.pow_le_pow_right hNmax hu)

/-- Superposition cardinality bound for grouped frequency sets: whenever `0 < ds`,
`2 * ds ≤ Fintype.card ι`, and each bandwidth vector `N u` for `u ∈ superpositionSet ι ds` has
even entries bounded by `Nmax` with exact support `u`, the grouped frequency set has cardinality
at most `ds * (Fintype.card ι * Nmax) ^ ds`. -/
theorem card_groupedFreqSet_superpositionSet_le {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (ds : ℕ) (N : Finset ι → ι → ℕ) {Nmax : ℕ} (hds : 0 < ds)
    (hd : 2 * ds ≤ Fintype.card ι)
    (hN : ∀ u ∈ superpositionSet ι ds, ∀ j,
      Even (N u j) ∧ (j ∈ u ↔ N u j ≠ 0) ∧ N u j ≤ Nmax) :
    (groupedFreqSet sig (superpositionSet ι ds) N).card ≤ ds * (Fintype.card ι * Nmax) ^ ds := by
  classical
  have hsupp : ∀ u ∈ superpositionSet ι ds, ∀ j, j ∈ u ↔ N u j ≠ 0 :=
    fun u hu j ↦ (hN u hu j).2.1
  rw [card_groupedFreqSet sig (superpositionSet ι ds) hsupp]
  have hd_pos : 0 < Fintype.card ι := by omega
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hd_pos
  have hj₀_mem : ({j₀} : Finset ι) ∈ superpositionSet ι ds := by
    rw [mem_superpositionSet_iff, Finset.card_singleton]
    exact hds
  have hNmax : 1 ≤ Nmax := by
    have hspec := hN {j₀} hj₀_mem j₀
    have hne : N {j₀} j₀ ≠ 0 := hspec.2.1.mp (Finset.mem_singleton_self j₀)
    have hle : N {j₀} j₀ ≤ Nmax := hspec.2.2
    omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hds) with rfl | hds2
  · have hset :
        superpositionSet ι 1 = insert ∅ (Finset.univ.image fun j : ι ↦ ({j} : Finset ι)) := by
      ext u
      simp only [mem_superpositionSet_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · intro hu
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          exact Or.inr ⟨j, hj.symm⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · simp
        · simp
    have hnot : (∅ : Finset ι) ∉ Finset.univ.image fun j : ι ↦ ({j} : Finset ι) := by
      simp
    have hinj : Function.Injective (fun j : ι ↦ ({j} : Finset ι)) := by
      intro a b hab
      simpa using Finset.singleton_injective hab
    rw [hset, Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    have hempty : (thinnedFreqSet sig (N ∅)).card = 1 := by
      have hu0 : (∅ : Finset ι) ∈ superpositionSet ι 1 := by simp
      rw [card_thinnedFreqSet sig (fun j ↦ (hN ∅ hu0 j).1)]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have h0 : N ∅ j = 0 := by
        by_contra hne
        exact Finset.notMem_empty j ((hN ∅ hu0 j).2.1.mpr hne)
      simp [h0]
    have hsingle : ∀ j : ι, (thinnedFreqSet sig (N {j})).card ≤ Nmax - 1 := by
      intro j
      have huj : ({j} : Finset ι) ∈ superpositionSet ι 1 := by simp
      rw [card_thinnedFreqSet sig (fun i ↦ (hN {j} huj i).1)]
      rw [Finset.prod_eq_single j]
      · have hle := (hN {j} huj j).2.2
        have hne : N {j} j ≠ 0 := (hN {j} huj j).2.1.mp (Finset.mem_singleton_self j)
        split_ifs <;> omega
      · intro i _ hij
        have h0 : N {j} i = 0 := by
          by_contra hne
          exact hij (Finset.mem_singleton.mp ((hN {j} huj i).2.1.mpr hne))
        simp [h0]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    calc
      (thinnedFreqSet sig (N ∅)).card + ∑ j : ι, (thinnedFreqSet sig (N {j})).card
          ≤ 1 + ∑ _j : ι, (Nmax - 1) :=
        Nat.add_le_add (le_of_eq hempty) (Finset.sum_le_sum fun j _ ↦ hsingle j)
      _ = 1 + Fintype.card ι * (Nmax - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ Fintype.card ι * Nmax := by
        have hd1 : 1 ≤ Fintype.card ι := hd_pos
        nlinarith [Nat.sub_add_cancel hNmax]
      _ = 1 * (Fintype.card ι * Nmax) ^ 1 := by
        ring
  · have hsum :
        ∑ u ∈ superpositionSet ι ds, (thinnedFreqSet sig (N u)).card ≤
          ∑ _u ∈ superpositionSet ι ds, Nmax ^ ds := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      exact card_thinnedFreqSet_le_pow sig ((mem_superpositionSet_iff ι ds u).mp hu) hNmax
        (hN u hu)
    rw [Finset.sum_const, smul_eq_mul] at hsum
    have hcard := card_superpositionSet_le ι hds2 hd
    calc
      ∑ u ∈ superpositionSet ι ds, (thinnedFreqSet sig (N u)).card
          ≤ (superpositionSet ι ds).card * Nmax ^ ds := hsum
      _ ≤ (ds * Fintype.card ι ^ ds) * Nmax ^ ds := Nat.mul_le_mul_right _ hcard
      _ = ds * (Fintype.card ι * Nmax) ^ ds := by
        rw [mul_pow, mul_assoc]

/-- Concrete 3-dimensional cardinality witness for the grouped frequency set with
`sig = ![.exp, .alg, .cos]` and `U = {∅, {0}, {1}, {2}, {0, 1}, {1, 2}}`: the individual thinned
components have cardinalities `1`, `17`, `7`, `4`, `27`, and `6`, summing to `62`. -/
theorem groupedFreqSet_nfmt_figure1_witness :
    let sig : Fin 3 → BasisKind := ![.exp, .alg, .cos]
    let U : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 1}, {1, 2}}
    let N : Finset (Fin 3) → Fin 3 → ℕ := fun u ↦
      if u = {0} then ![18, 0, 0]
      else if u = {1} then ![0, 16, 0]
      else if u = {2} then ![0, 0, 10]
      else if u = {0, 1} then ![10, 8, 0]
      else if u = {1, 2} then ![0, 6, 8]
      else ![0, 0, 0]
    (thinnedFreqSet sig (N ∅)).card = 1 ∧
      (thinnedFreqSet sig (N {0})).card = 17 ∧
      (thinnedFreqSet sig (N {1})).card = 7 ∧
      (thinnedFreqSet sig (N {2})).card = 4 ∧
      (thinnedFreqSet sig (N {0, 1})).card = 27 ∧
      (thinnedFreqSet sig (N {1, 2})).card = 6 ∧
      (groupedFreqSet sig U N).card = 62 := by
  intro sig U N
  have hEven : ∀ u ∈ U, ∀ j, Even (N u j) := by
    intro u hu j
    dsimp only [U, N] at hu ⊢
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> decide
  have hSupp : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0 := by
    intro u hu j
    dsimp only [U, N] at hu ⊢
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> decide
  have hc0 : (thinnedFreqSet sig (N ∅)).card = 1 := by
    rw [card_thinnedFreqSet sig (hEven ∅ (by decide))]
    decide
  have hc1 : (thinnedFreqSet sig (N {0})).card = 17 := by
    rw [card_thinnedFreqSet sig (hEven {0} (by decide))]
    decide
  have hc2 : (thinnedFreqSet sig (N {1})).card = 7 := by
    rw [card_thinnedFreqSet sig (hEven {1} (by decide))]
    decide
  have hc3 : (thinnedFreqSet sig (N {2})).card = 4 := by
    rw [card_thinnedFreqSet sig (hEven {2} (by decide))]
    decide
  have hc12 : (thinnedFreqSet sig (N {0, 1})).card = 27 := by
    rw [card_thinnedFreqSet sig (hEven {0, 1} (by decide))]
    decide
  have hc23 : (thinnedFreqSet sig (N {1, 2})).card = 6 := by
    rw [card_thinnedFreqSet sig (hEven {1, 2} (by decide))]
    decide
  have htotal : (groupedFreqSet sig U N).card = 62 := by
    rw [card_groupedFreqSet sig U hSupp]
    have h0 : (∅ : Finset (Fin 3)) ∉ ({({0} : Finset (Fin 3)), {1}, {2}, {0, 1}, {1, 2}} :
        Finset (Finset (Fin 3))) := by decide
    have h1 : ({0} : Finset (Fin 3)) ∉ ({({1} : Finset (Fin 3)), {2}, {0, 1}, {1, 2}} :
        Finset (Finset (Fin 3))) := by decide
    have h2 : ({1} : Finset (Fin 3)) ∉ ({({2} : Finset (Fin 3)), {0, 1}, {1, 2}} :
        Finset (Finset (Fin 3))) := by decide
    have h3 : ({2} : Finset (Fin 3)) ∉ ({({0, 1} : Finset (Fin 3)), {1, 2}} :
        Finset (Finset (Fin 3))) := by decide
    have h4 : ({0, 1} : Finset (Fin 3)) ∉ ({({1, 2} : Finset (Fin 3))} :
        Finset (Finset (Fin 3))) := by decide
    dsimp only [U]
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_singleton,
      hc0, hc1, hc2, hc3, hc12, hc23]
    norm_num
  exact ⟨hc0, hc1, hc2, hc3, hc12, hc23, htotal⟩

end SuperpositionSets

/-! ### 4. Non-Equidistant Mixed Evaluation Matrix -/

section MixedEvalMatrix

/-- The non-equidistant mixed evaluation matrix `\Phi(\mathcal{X}, \mathcal{I})` with `(j, k)`
entry `\phi_{\mathbf{k}}^{\mathbf{d}}(\mathbf{x}_j)`. -/
noncomputable def mixedEvalMatrix {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) : Matrix ιX I ℂ :=
  Matrix.of fun j k ↦ mixedModeFun sig k.1 (X j)

/-- Defining equation for `mixedEvalMatrix`. -/
theorem mixedEvalMatrix_def {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) :
    mixedEvalMatrix sig X I = Matrix.of fun j k ↦ mixedModeFun sig k.1 (X j) := by
  unfold mixedEvalMatrix
  rfl

/-- Entrywise evaluation of `mixedEvalMatrix`. -/
@[simp, grind =]
theorem mixedEvalMatrix_apply {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) (j : ιX) (k : I) :
    mixedEvalMatrix sig X I j k = mixedModeFun sig k.1 (X j) := by
  unfold mixedEvalMatrix
  rfl

/-- Matrix-vector product `(mixedEvalMatrix sig X I *ᵥ c) j` expressed as a sum over `I`. -/
theorem mixedEvalMatrix_mulVec {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) (c : I → ℂ) (j : ιX) :
    (mixedEvalMatrix sig X I *ᵥ c) j = ∑ k : I, c k * mixedModeFun sig k.1 (X j) := by
  simp only [Matrix.mulVec, dotProduct, mixedEvalMatrix_apply, mul_comm]

/-- Matrix-vector product `(mixedEvalMatrix sig X I *ᵥ c) j` expressed using `I.attach`. -/
theorem mixedEvalMatrix_mulVec_attach {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) (c : I → ℂ) (j : ιX) :
    (mixedEvalMatrix sig X I *ᵥ c) j = ∑ k ∈ I.attach, c k * mixedModeFun sig k.1 (X j) := by
  rw [mixedEvalMatrix_mulVec, Finset.univ_eq_attach]

/-- Matrix-vector product `(mixedEvalMatrix sig X I *ᵥ fun k ↦ c k.1) j` for a global
coefficient function `c : MixedIndex sig → ℂ` expressed as a sum over `k ∈ I`. -/
theorem mixedEvalMatrix_mulVec_sum {ι ιX : Type*} [Fintype ι] (sig : ι → BasisKind)
    (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig)) (c : MixedIndex sig → ℂ)
    (j : ιX) :
    (mixedEvalMatrix sig X I *ᵥ fun k : I ↦ c k.1) j =
      ∑ k ∈ I, c k * mixedModeFun sig k (X j) := by
  rw [mixedEvalMatrix_mulVec]
  exact Finset.sum_coe_sort I fun k ↦ c k * mixedModeFun sig k (X j)

/-- Transpose matrix-vector product `((mixedEvalMatrix sig X I)ᵀ *ᵥ g) k` expressed as a sum over
nodes `j : ιX`. -/
theorem mixedEvalMatrix_transpose_mulVec {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (sig : ι → BasisKind) (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig))
    (g : ιX → ℂ) (k : I) :
    ((mixedEvalMatrix sig X I)ᵀ *ᵥ g) k = ∑ j : ιX, g j * mixedModeFun sig k.1 (X j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixedEvalMatrix_apply, mul_comm]

/-- Conjugate-transpose matrix-vector product `((mixedEvalMatrix sig X I)ᴴ *ᵥ g) k` expressed as
a sum over nodes `j : ιX`. -/
theorem mixedEvalMatrix_conjTranspose_mulVec {ι ιX : Type*} [Fintype ι] [Fintype ιX]
    (sig : ι → BasisKind) (X : ιX → MixedDomain sig) (I : Finset (MixedIndex sig))
    (g : ιX → ℂ) (k : I) :
    ((mixedEvalMatrix sig X I)ᴴ *ᵥ g) k =
      ∑ j : ιX, g j * star (mixedModeFun sig k.1 (X j)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mixedEvalMatrix_apply,
    mul_comm]

end MixedEvalMatrix

end Papers.arxiv_2306_09174
