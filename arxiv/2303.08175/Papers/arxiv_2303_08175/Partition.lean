module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Hua Chang, Po-Ning Chen, Fady Alajaji,
   "On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input",
   arXiv:2303.08175 (v2), https://arxiv.org/abs/2303.08175v2, DOI:
   https://doi.org/10.3390/e25040668. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08175.Basic

/-!
# First-Level Partition of Tie-Inducing and Tie-Free Error Sets

Formalizes Section 3.1 and Section 3.2 of Chang–Chen–Alajaji (`arXiv:2303.08175v2`):

* Competing tie indices $\mathcal{I}_i(y^n)$ (`competingTieIndices`) and their symmetry across tied
  codewords.
* Differing-coordinate sets $\mathcal{S}_{i,j}$ (`diffCoords`) between distinct codewords.
* First-level partition of $\mathcal{T}_i$ into flippable tie branches $\mathcal{T}_{j|i}$
  (`tieBranch`) and unflippable tie branches $\mathscr{T}_{j|i}$ (`unflippableTieBranch`),
  together with disjoint tie-free error branches $\mathcal{N}_{j|i}$ (`noTieBranch`).
* Verification that $\mathscr{T}_{j|i} = \emptyset$ under a uniform input distribution.
* Transfer of every element in $\mathscr{T}_{j|i}$ to some $\mathcal{T}_{\ell|h}$ with equal
  joint probability mass, yielding the bound $\delta_n \le 2 \sum_i \sum_{j \ne i}
  P_{X^n,Y^n}(\mathbf{c}_i, \mathcal{T}_{j|i})$.

## Main declarations

* `Papers.arxiv_2303_08175.competingTieIndices`: set $\mathcal{I}_i(y^n)$ of competing message
  indices achieving the maximal joint probability at received word `y`.
* `Papers.arxiv_2303_08175.diffCoords`: coordinate set $\mathcal{S}_{i,j}$ where codewords
  `c i` and `c j` differ.
* `Papers.arxiv_2303_08175.tieBranch`, `Papers.arxiv_2303_08175.unflippableTieBranch`,
  `Papers.arxiv_2303_08175.noTieBranch`: first-level subsets $\mathcal{T}_{j|i}$,
  $\mathscr{T}_{j|i}$, and $\mathcal{N}_{j|i}$.
* `Papers.arxiv_2303_08175.biUnion_tieBranch_union_unflippableTieBranch_eq`,
  `Papers.arxiv_2303_08175.noTieBranch_pairwiseDisjoint`: partition and disjointness properties.
* `Papers.arxiv_2303_08175.unflippableTieBranch_transfers_to_tieBranch`,
  `Papers.arxiv_2303_08175.sum_unflippableTieBranch_le_sum_tieBranch`,
  `Papers.arxiv_2303_08175.tieProb_le_two_mul_sum_tieBranch`: transfer lemma and factor-of-two
  reduction to flippable tie branches.

## Source correspondence

From `paper-revised.tex` (`arXiv:2303.08175v2`):

* Section 3.1, `\eqref{equal}` and Remark 2: `competingTieIndices`,
  `competingTieIndices_nonempty_iff`, `mem_competingTieIndices_iff_mem_tieSet`.
* Section 3.1, Definition 1 (`\label{D1}`, `\eqref{p2_a}`, `\eqref{p2_b}`), Definition 2
  (`\label{D2}`, `\eqref{p2_c}`), Proposition 1: `tieBranch`,
  `noTieBranch`, `unflippableTieBranch`, `tieBranch_pairwiseDisjoint`,
  `unflippableTieBranch_pairwiseDisjoint`, `disjoint_tieBranch_unflippableTieBranch`,
  `biUnion_tieBranch_union_unflippableTieBranch_eq`, `noTieBranch_pairwiseDisjoint`.
* Section 3.1, Remark 3 (`\eqref{empty}`): `unflippableTieBranch_uniform_eq_empty`.
* Section 3.2, Proposition 2 (`\label{Proposition2}`, `\eqref{29}`),
  `\eqref{28}`, `\eqref{tec3}`: `unflippableTieBranch_transfers_to_tieBranch`,
  `sum_unflippableTieBranch_le_sum_tieBranch`, `tieProb_le_two_mul_sum_tieBranch`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08175

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory ProbabilityTheory

/-! ### Competing tie indices and differing coordinates -/

section CompetingAndDiffCoords

/-- The set $\mathcal{I}_i(y^n)$ of competing message indices `h ≠ i` that tie with `i` at
received word `y` while maximizing `jointProb p hp0 hp1 c π · y`. -/
noncomputable def competingTieIndices {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) (y : Fin n → Bool) :
    Finset (Fin M) := by
  classical
  exact (Finset.univ.erase i).filter fun h ↦
    jointProb p hp0 hp1 c π i y = jointProb p hp0 hp1 c π h y ∧
      ∀ r : Fin M, r ≠ i → jointProb p hp0 hp1 c π r y ≤ jointProb p hp0 hp1 c π i y

/-- Membership characterization for `competingTieIndices`. -/
@[simp, grind =]
theorem mem_competingTieIndices_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i h : Fin M} {y : Fin n → Bool} :
    h ∈ competingTieIndices p hp0 hp1 c π i y ↔
      h ≠ i ∧ jointProb p hp0 hp1 c π i y = jointProb p hp0 hp1 c π h y ∧
        ∀ r : Fin M, r ≠ i → jointProb p hp0 hp1 c π r y ≤ jointProb p hp0 hp1 c π i y := by
  classical
  simp [competingTieIndices]

/-- `competingTieIndices` is nonempty if and only if `y ∈ tieSet ... i`. -/
theorem competingTieIndices_nonempty_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i : Fin M} {y : Fin n → Bool} :
    (competingTieIndices p hp0 hp1 c π i y).Nonempty ↔ y ∈ tieSet p hp0 hp1 c π i := by
  simp only [Finset.Nonempty, mem_competingTieIndices_iff, mem_tieSet_iff]
  constructor
  · rintro ⟨h, hhi, heq, hmax⟩
    exact ⟨⟨h, hhi, heq⟩, hmax⟩
  · rintro ⟨⟨h, hhi, heq⟩, hmax⟩
    exact ⟨h, hhi, heq, hmax⟩

/-- For `y ∈ tieSet ... i` and `h ≠ i`, `h ∈ competingTieIndices ... i y` iff
`y ∈ tieSet ... h`. -/
theorem mem_competingTieIndices_iff_mem_tieSet {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i h : Fin M} {y : Fin n → Bool}
    (hy : y ∈ tieSet p hp0 hp1 c π i) (hhi : h ≠ i) :
    h ∈ competingTieIndices p hp0 hp1 c π i y ↔ y ∈ tieSet p hp0 hp1 c π h := by
  rw [mem_competingTieIndices_iff, mem_tieSet_iff]
  obtain ⟨_, hmax_i⟩ := mem_tieSet_iff.mp hy
  refine ⟨fun ⟨_, heq, _⟩ ↦ ?_, fun ⟨_, hmax_h⟩ ↦ ⟨hhi, ?_, hmax_i⟩⟩
  · refine ⟨⟨i, hhi.symm, heq.symm⟩, fun r hrh ↦ ?_⟩
    rw [← heq]
    rcases eq_or_ne r i with rfl | hri
    · exact le_rfl
    · exact hmax_i r hri
  · exact le_antisymm (hmax_h i hhi.symm) (hmax_i h hhi)

/-- The set $\mathcal{S}_{i,j}$ of coordinate indices where codewords `c i` and `c j` differ. -/
def diffCoords {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun t ↦ c i t ≠ c j t

/-- Membership characterization for `diffCoords`. -/
@[simp, grind =]
theorem mem_diffCoords_iff {n M : ℕ} {c : Fin M → (Fin n → Bool)} {i j : Fin M} {t : Fin n} :
    t ∈ diffCoords c i j ↔ c i t ≠ c j t := by
  simp [diffCoords]

/-- Symmetry of `diffCoords`: `diffCoords c i j = diffCoords c j i`. -/
theorem diffCoords_comm {n M : ℕ} (c : Fin M → (Fin n → Bool)) (i j : Fin M) :
    diffCoords c i j = diffCoords c j i := by
  ext t
  simp [diffCoords, ne_comm]

/-- For injective `c` and `i ≠ j`, `diffCoords c i j` is nonempty. -/
theorem diffCoords_nonempty_of_injective {n M : ℕ} {c : Fin M → (Fin n → Bool)}
    (hc : Function.Injective c) {i j : Fin M} (hij : i ≠ j) :
    (diffCoords c i j).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply hij
  apply hc
  funext t
  by_contra hct
  have ht : t ∈ diffCoords c i j := mem_diffCoords_iff.mpr hct
  rw [hne] at ht
  exact Finset.notMem_empty t ht

/-- For injective `c` and `i ≠ j`, `0 < (diffCoords c i j).card`. -/
theorem zero_lt_card_diffCoords {n M : ℕ} {c : Fin M → (Fin n → Bool)}
    (hc : Function.Injective c) {i j : Fin M} (hij : i ≠ j) :
    0 < (diffCoords c i j).card :=
  Finset.card_pos.mpr (diffCoords_nonempty_of_injective hc hij)

/-- On `diffCoords c i j`, the restricted Hamming distances from `c i` and `c j` to `y` sum to
`(diffCoords c i j).card`. -/
theorem hammingDistOn_diffCoords_add_symm {n M : ℕ} (c : Fin M → (Fin n → Bool))
    (i j : Fin M) (y : Fin n → Bool) :
    hammingDistOn (diffCoords c i j) (c i) y + hammingDistOn (diffCoords c i j) (c j) y =
      (diffCoords c i j).card := by
  rw [hammingDistOn_def, hammingDistOn_def]
  have hcompl : (diffCoords c i j).filter (fun t ↦ c j t ≠ y t) =
      (diffCoords c i j).filter (fun t ↦ ¬(c i t ≠ y t)) := by
    refine Finset.filter_congr fun t ht ↦ ?_
    have hdiff : c i t ≠ c j t := mem_diffCoords_iff.mp ht
    cases hci : c i t <;> cases hcj : c j t <;> cases hy : y t <;> simp_all
  rw [hcompl]
  exact (diffCoords c i j).card_filter_add_card_filter_not (fun t ↦ c i t ≠ y t)

end CompetingAndDiffCoords

/-! ### First-level partition sets $\mathcal{T}_{j|i}$, $\mathscr{T}_{j|i}$, $\mathcal{N}_{j|i}$ -/

section FirstLevelPartition

/-- Flippable tie branch $\mathcal{T}_{j|i}$: outputs $y^n \in \mathcal{T}_i$ for which $j$ is
the smallest index $r \in \mathcal{I}_i(y^n)$ satisfying
$d(\mathbf{c}_i, y^n \mid \mathcal{S}_{i,r}) < |\mathcal{S}_{i,r}|$. -/
noncomputable def tieBranch {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) : Finset (Fin n → Bool) := by
  classical
  exact (tieSet p hp0 hp1 c π i).filter fun y ↦
    j ∈ competingTieIndices p hp0 hp1 c π i y ∧
      hammingDistOn (diffCoords c i j) (c i) y < (diffCoords c i j).card ∧
      ∀ r ∈ competingTieIndices p hp0 hp1 c π i y,
        hammingDistOn (diffCoords c i r) (c i) y < (diffCoords c i r).card → j ≤ r

/-- Membership characterization for `tieBranch`. -/
@[simp, grind =]
theorem mem_tieBranch_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} {y : Fin n → Bool} :
    y ∈ tieBranch p hp0 hp1 c π i j ↔
      y ∈ tieSet p hp0 hp1 c π i ∧
        j ∈ competingTieIndices p hp0 hp1 c π i y ∧
        hammingDistOn (diffCoords c i j) (c i) y < (diffCoords c i j).card ∧
        ∀ r ∈ competingTieIndices p hp0 hp1 c π i y,
          hammingDistOn (diffCoords c i r) (c i) y < (diffCoords c i r).card → j ≤ r := by
  classical
  simp [tieBranch]

/-- Unflippable tie branch $\mathscr{T}_{j|i}$: outputs $y^n \in \mathcal{T}_i$ for which every
$h \in \mathcal{I}_i(y^n)$ satisfies
$d(\mathbf{c}_i, y^n \mid \mathcal{S}_{i,h}) = |\mathcal{S}_{i,h}|$ and
$j = \min \mathcal{I}_i(y^n)$. -/
noncomputable def unflippableTieBranch {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) : Finset (Fin n → Bool) := by
  classical
  exact (tieSet p hp0 hp1 c π i).filter fun y ↦
    (∀ h ∈ competingTieIndices p hp0 hp1 c π i y,
      hammingDistOn (diffCoords c i h) (c i) y = (diffCoords c i h).card) ∧
    j ∈ competingTieIndices p hp0 hp1 c π i y ∧
    ∀ r ∈ competingTieIndices p hp0 hp1 c π i y, j ≤ r

/-- Membership characterization for `unflippableTieBranch`. -/
@[simp, grind =]
theorem mem_unflippableTieBranch_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} {y : Fin n → Bool} :
    y ∈ unflippableTieBranch p hp0 hp1 c π i j ↔
      y ∈ tieSet p hp0 hp1 c π i ∧
        (∀ h ∈ competingTieIndices p hp0 hp1 c π i y,
          hammingDistOn (diffCoords c i h) (c i) y = (diffCoords c i h).card) ∧
        j ∈ competingTieIndices p hp0 hp1 c π i y ∧
        ∀ r ∈ competingTieIndices p hp0 hp1 c π i y, j ≤ r := by
  classical
  simp [unflippableTieBranch]

/-- Tie-free error branch $\mathcal{N}_{j|i}$: outputs $y^n \in \mathcal{N}_i$ with $j \ne i$,
$P_{X^n, Y^n}(\mathbf{c}_i, y^n) \cdot q = P_{X^n, Y^n}(\mathbf{c}_j, y^n) \cdot q^{-1}$, and
$P_{X^n, Y^n}(\mathbf{c}_j, y^n) \ne P_{X^n, Y^n}(\mathbf{c}_r, y^n)$ for all $r < j$, $r \ne i$. -/
noncomputable def noTieBranch {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) : Finset (Fin n → Bool) := by
  classical
  exact (noTieErrSet p hp0 hp1 c π i).filter fun y ↦
    j ≠ i ∧
      jointProb p hp0 hp1 c π i y * bscRatio p =
        jointProb p hp0 hp1 c π j y * (bscRatio p)⁻¹ ∧
      ∀ r : Fin M, r < j → r ≠ i →
        jointProb p hp0 hp1 c π j y ≠ jointProb p hp0 hp1 c π r y

/-- Membership characterization for `noTieBranch`. -/
@[simp, grind =]
theorem mem_noTieBranch_iff {n M : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {c : Fin M → (Fin n → Bool)} {π : PMF (Fin M)} {i j : Fin M} {y : Fin n → Bool} :
    y ∈ noTieBranch p hp0 hp1 c π i j ↔
      y ∈ noTieErrSet p hp0 hp1 c π i ∧
        j ≠ i ∧
        jointProb p hp0 hp1 c π i y * bscRatio p =
          jointProb p hp0 hp1 c π j y * (bscRatio p)⁻¹ ∧
        ∀ r : Fin M, r < j → r ≠ i →
          jointProb p hp0 hp1 c π j y ≠ jointProb p hp0 hp1 c π r y := by
  classical
  simp [noTieBranch]

/-- Every element of `tieBranch p hp0 hp1 c π i j` lies in `tieSet p hp0 hp1 c π i`. -/
theorem tieBranch_subset_tieSet {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) :
    tieBranch p hp0 hp1 c π i j ⊆ tieSet p hp0 hp1 c π i :=
  Finset.filter_subset _ _

/-- Every element of `unflippableTieBranch p hp0 hp1 c π i j` lies in `tieSet p hp0 hp1 c π i`. -/
theorem unflippableTieBranch_subset_tieSet {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) :
    unflippableTieBranch p hp0 hp1 c π i j ⊆ tieSet p hp0 hp1 c π i :=
  Finset.filter_subset _ _

/-- Every element of `noTieBranch p hp0 hp1 c π i j` lies in `noTieErrSet p hp0 hp1 c π i`. -/
theorem noTieBranch_subset_noTieErrSet {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) :
    noTieBranch p hp0 hp1 c π i j ⊆ noTieErrSet p hp0 hp1 c π i :=
  Finset.filter_subset _ _

/-- For fixed `i`, `{tieBranch ... i j}_{j}` are pairwise disjoint. -/
theorem tieBranch_pairwiseDisjoint {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (tieBranch p hp0 hp1 c π i) := by
  intro j₁ _ j₂ _ hjne
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨_, hj1_mem, hj1_lt, hj1_min⟩ := mem_tieBranch_iff.mp hy1
  obtain ⟨_, hj2_mem, hj2_lt, hj2_min⟩ := mem_tieBranch_iff.mp hy2
  exact hjne (le_antisymm (hj1_min j₂ hj2_mem hj2_lt) (hj2_min j₁ hj1_mem hj1_lt))

/-- For fixed `i`, `{unflippableTieBranch ... i j}_{j}` are pairwise disjoint. -/
theorem unflippableTieBranch_pairwiseDisjoint {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (unflippableTieBranch p hp0 hp1 c π i) := by
  intro j₁ _ j₂ _ hjne
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨_, _, hj1_mem, hj1_min⟩ := mem_unflippableTieBranch_iff.mp hy1
  obtain ⟨_, _, hj2_mem, hj2_min⟩ := mem_unflippableTieBranch_iff.mp hy2
  exact hjne (le_antisymm (hj1_min j₂ hj2_mem) (hj2_min j₁ hj1_mem))

/-- For fixed `i` and any `j, h`, `tieBranch ... i j` and `unflippableTieBranch ... i h` are
disjoint. -/
theorem disjoint_tieBranch_unflippableTieBranch {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j h : Fin M) :
    Disjoint (tieBranch p hp0 hp1 c π i j) (unflippableTieBranch p hp0 hp1 c π i h) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨_, hj_mem, hj_lt, _⟩ := mem_tieBranch_iff.mp hy1
  obtain ⟨_, hall_eq, _, _⟩ := mem_unflippableTieBranch_iff.mp hy2
  exact Nat.ne_of_lt hj_lt (hall_eq j hj_mem)

/-- Equivalence of `unflippableTieBranch` with the set-difference formulation in Eq. `(20)` of
the paper. -/
theorem mem_unflippableTieBranch_iff_sdiff {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i j : Fin M) (y : Fin n → Bool) :
    y ∈ unflippableTieBranch p hp0 hp1 c π i j ↔
      y ∈ tieSet p hp0 hp1 c π i \
        (Finset.univ.erase i).biUnion (tieBranch p hp0 hp1 c π i) ∧
        j ∈ competingTieIndices p hp0 hp1 c π i y ∧
        ∀ r ∈ competingTieIndices p hp0 hp1 c π i y, j ≤ r := by
  rw [mem_unflippableTieBranch_iff, Finset.mem_sdiff, Finset.mem_biUnion]
  refine ⟨fun ⟨hyT, hall, hj, hmin⟩ ↦ ⟨⟨hyT, ?_⟩, hj, hmin⟩,
    fun ⟨⟨hyT, hnot⟩, hj, hmin⟩ ↦ ⟨hyT, ?_, hj, hmin⟩⟩
  · rintro ⟨h, _, hyh⟩
    obtain ⟨_, hh_mem, hh_lt, _⟩ := mem_tieBranch_iff.mp hyh
    exact Nat.ne_of_lt hh_lt (hall h hh_mem)
  · intro h hh_mem
    have hle : hammingDistOn (diffCoords c i h) (c i) y ≤ (diffCoords c i h).card :=
      hammingDistOn_le_card _ _ _
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      let S := (competingTieIndices p hp0 hp1 c π i y).filter fun r ↦
        hammingDistOn (diffCoords c i r) (c i) y < (diffCoords c i r).card
      have hSne : S.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨hh_mem, hlt⟩⟩
      let r₀ := S.min' hSne
      have hr₀S : r₀ ∈ S := Finset.min'_mem S hSne
      rw [Finset.mem_filter] at hr₀S
      have hr₀_ne : r₀ ≠ i := (mem_competingTieIndices_iff.mp hr₀S.1).1
      refine hnot ⟨r₀, Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_univ r₀⟩, ?_⟩
      exact mem_tieBranch_iff.mpr ⟨hyT, hr₀S.1, hr₀S.2, fun r hr_mem hr_lt ↦
        Finset.min'_le S r (Finset.mem_filter.mpr ⟨hr_mem, hr_lt⟩)⟩
    · exact heq

/-- Proposition 1(i): `{tieBranch ... i j ∪ unflippableTieBranch ... i j}_{j ≠ i}` partitions
`tieSet ... i`. -/
theorem biUnion_tieBranch_union_unflippableTieBranch_eq {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) :
    (Finset.univ.erase i).biUnion
        (fun j ↦ tieBranch p hp0 hp1 c π i j ∪ unflippableTieBranch p hp0 hp1 c π i j) =
      tieSet p hp0 hp1 c π i := by
  ext y
  rw [Finset.mem_biUnion]
  refine ⟨?_, fun hyT ↦ ?_⟩
  · rintro ⟨j, _, hyj⟩
    rcases Finset.mem_union.mp hyj with hy1 | hy2
    · exact tieBranch_subset_tieSet p hp0 hp1 c π i j hy1
    · exact unflippableTieBranch_subset_tieSet p hp0 hp1 c π i j hy2
  · have hIne : (competingTieIndices p hp0 hp1 c π i y).Nonempty :=
      competingTieIndices_nonempty_iff.mpr hyT
    let S := (competingTieIndices p hp0 hp1 c π i y).filter fun r ↦
      hammingDistOn (diffCoords c i r) (c i) y < (diffCoords c i r).card
    by_cases hSne : S.Nonempty
    · let j := S.min' hSne
      have hjS : j ∈ S := Finset.min'_mem S hSne
      rw [Finset.mem_filter] at hjS
      have hji : j ≠ i := (mem_competingTieIndices_iff.mp hjS.1).1
      refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, Finset.mem_union.mpr (Or.inl ?_)⟩
      exact mem_tieBranch_iff.mpr ⟨hyT, hjS.1, hjS.2, fun r hr_mem hr_lt ↦
        Finset.min'_le S r (Finset.mem_filter.mpr ⟨hr_mem, hr_lt⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      let j := (competingTieIndices p hp0 hp1 c π i y).min' hIne
      have hj_mem : j ∈ competingTieIndices p hp0 hp1 c π i y := Finset.min'_mem _ hIne
      have hji : j ≠ i := (mem_competingTieIndices_iff.mp hj_mem).1
      refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, Finset.mem_union.mpr (Or.inr ?_)⟩
      refine mem_unflippableTieBranch_iff.mpr ⟨hyT, fun h hh_mem ↦ ?_, hj_mem,
        fun r hr_mem ↦ Finset.min'_le _ r hr_mem⟩
      have hle : hammingDistOn (diffCoords c i h) (c i) y ≤ (diffCoords c i h).card :=
        hammingDistOn_le_card _ _ _
      refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
      have hhS : h ∈ S := Finset.mem_filter.mpr ⟨hh_mem, hlt⟩
      rw [hSne] at hhS
      exact Finset.notMem_empty h hhS

/-- Proposition 1(ii): `{noTieBranch ... i j}_{j}` are pairwise disjoint subsets of
`noTieErrSet ... i`. -/
theorem noTieBranch_pairwiseDisjoint {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M)) (i : Fin M) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (noTieBranch p hp0.le hp1.le c π i) := by
  intro j₁ _ j₂ _ hjne
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨_, _, heq1, hne1⟩ := mem_noTieBranch_iff.mp hy1
  obtain ⟨_, _, heq2, hne2⟩ := mem_noTieBranch_iff.mp hy2
  have hq0 : bscRatio p ≠ 0 := (bscRatio_pos hp0 hp1).ne'
  have hmul : jointProb p hp0.le hp1.le c π j₁ y * (bscRatio p)⁻¹ =
      jointProb p hp0.le hp1.le c π j₂ y * (bscRatio p)⁻¹ := heq1.symm.trans heq2
  have hjp : jointProb p hp0.le hp1.le c π j₁ y = jointProb p hp0.le hp1.le c π j₂ y :=
    mul_right_cancel₀ (inv_ne_zero hq0) hmul
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · exact hne2 j₁ hlt (mem_noTieBranch_iff.mp hy1).2.1 hjp.symm
  · exact hne1 j₂ hgt (mem_noTieBranch_iff.mp hy2).2.1 hjp

end FirstLevelPartition

/-! ### Uniform-prior specialization and transfer inequality -/

section UniformAndTransfer

/-- Remark 3 (`\eqref{empty}`): when the input prior is uniform over `Fin M`, every unflippable
tie branch `unflippableTieBranch` is empty. -/
theorem unflippableTieBranch_uniform_eq_empty {n M : ℕ} [Nonempty (Fin M)] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) {c : Fin M → (Fin n → Bool)}
    (hc : Function.Injective c) (i j : Fin M) :
    unflippableTieBranch p hp0.le (by linarith) c (PMF.uniformFintype (Fin M)) i j = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  obtain ⟨_, hall, hj_mem, _⟩ := mem_unflippableTieBranch_iff.mp hy
  obtain ⟨hji, heq, _⟩ := mem_competingTieIndices_iff.mp hj_mem
  have hp1' : p < 1 := by linarith
  have hq : 1 < bscRatio p := one_lt_bscRatio hp0 hp1
  rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp1',
    jointProb_eq_pow_mul_bscRatio_pow hp0 hp1'] at heq
  have hunif : (PMF.uniformFintype (Fin M) i).toReal =
      (PMF.uniformFintype (Fin M) j).toReal := by simp
  rw [hunif] at heq
  have hpref_pos : 0 < (PMF.uniformFintype (Fin M) j).toReal * p ^ n := by
    have hcard : 0 < Fintype.card (Fin M) := Fintype.card_pos
    rw [Fintype.card_fin] at hcard
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hcard
    simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fin]
    positivity
  have hpow : bscRatio p ^ (n - hammingDist (c i) y) =
      bscRatio p ^ (n - hammingDist (c j) y) := mul_left_cancel₀ hpref_pos.ne' heq
  have hexp : n - hammingDist (c i) y = n - hammingDist (c j) y :=
    StrictMono.injective (pow_right_strictMono₀ hq) hpow
  have hd_le_i : hammingDist (c i) y ≤ n :=
    hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
  have hd_le_j : hammingDist (c j) y ≤ n :=
    hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)
  have hd_eq : hammingDist (c i) y = hammingDist (c j) y := by omega
  have hcompl : hammingDistOn (diffCoords c i j)ᶜ (c i) y =
      hammingDistOn (diffCoords c i j)ᶜ (c j) y := by
    rw [hammingDistOn_def, hammingDistOn_def]
    congr 1
    refine Finset.filter_congr fun t ht ↦ ?_
    rw [Finset.mem_compl, mem_diffCoords_iff, Classical.not_not] at ht
    rw [ht]
  have hd_on_eq : hammingDistOn (diffCoords c i j) (c i) y =
      hammingDistOn (diffCoords c i j) (c j) y := by
    have h1 := hammingDist_eq_add_hammingDistOn_compl (diffCoords c i j) (c i) y
    have h2 := hammingDist_eq_add_hammingDistOn_compl (diffCoords c i j) (c j) y
    omega
  have hsum := hammingDistOn_diffCoords_add_symm c i j y
  have heq_card := hall j hj_mem
  have hpos := zero_lt_card_diffCoords hc hji.symm
  omega

/-- Proposition 2 (`\eqref{29}`): if $y^n \in \mathscr{T}_{j|i}$ and $h \in \mathcal{I}_i(y^n)$,
then there exists $\ell \in \mathcal{I}_h(y^n)$ such that $y^n \in \mathcal{T}_{\ell|h}$ and
$P_{X^n, Y^n}(\mathbf{c}_i, y^n) = P_{X^n, Y^n}(\mathbf{c}_h, y^n)$. -/
theorem unflippableTieBranch_transfers_to_tieBranch {n M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c : Fin M → (Fin n → Bool)} (hc : Function.Injective c) (π : PMF (Fin M))
    {i j h : Fin M} {y : Fin n → Bool}
    (hy : y ∈ unflippableTieBranch p hp0 hp1 c π i j)
    (hh : h ∈ competingTieIndices p hp0 hp1 c π i y) :
    ∃ l ∈ competingTieIndices p hp0 hp1 c π h y,
      y ∈ tieBranch p hp0 hp1 c π h l ∧
        jointProb p hp0 hp1 c π i y = jointProb p hp0 hp1 c π h y := by
  obtain ⟨hyT_i, hall_eq, _, _⟩ := mem_unflippableTieBranch_iff.mp hy
  obtain ⟨hhi, heq_ih, _⟩ := mem_competingTieIndices_iff.mp hh
  have hyT_h : y ∈ tieSet p hp0 hp1 c π h :=
    (mem_competingTieIndices_iff_mem_tieSet hyT_i hhi).mp hh
  have hi_mem_Ih : i ∈ competingTieIndices p hp0 hp1 c π h y :=
    (mem_competingTieIndices_iff_mem_tieSet hyT_h hhi.symm).mpr hyT_i
  have hd_ih : hammingDistOn (diffCoords c i h) (c i) y = (diffCoords c i h).card :=
    hall_eq h hh
  have hd_hi : hammingDistOn (diffCoords c h i) (c h) y < (diffCoords c h i).card := by
    have hsum := hammingDistOn_diffCoords_add_symm c i h y
    have hpos := zero_lt_card_diffCoords hc hhi.symm
    rw [diffCoords_comm c h i]
    omega
  let S := (competingTieIndices p hp0 hp1 c π h y).filter fun r ↦
    hammingDistOn (diffCoords c h r) (c h) y < (diffCoords c h r).card
  have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi_mem_Ih, hd_hi⟩⟩
  let l := S.min' hSne
  have hlS : l ∈ S := Finset.min'_mem S hSne
  rw [Finset.mem_filter] at hlS
  refine ⟨l, hlS.1, ?_, heq_ih⟩
  exact mem_tieBranch_iff.mpr ⟨hyT_h, hlS.1, hlS.2, fun r hr_mem hr_lt ↦
    Finset.min'_le S r (Finset.mem_filter.mpr ⟨hr_mem, hr_lt⟩)⟩

private lemma sum_biUnion_rows_eq_sum_pairs {n M : ℕ} (S : Fin M → Finset (Fin n → Bool))
    (w : Fin M → (Fin n → Bool) → ℝ) :
    (∑ i : Fin M, ∑ y ∈ S i, w i y) =
      ∑ x ∈ Finset.univ.filter (fun p : Fin M × (Fin n → Bool) ↦ p.2 ∈ S p.1), w x.1 x.2 := by
  classical
  have hpair : (∑ x ∈ Finset.univ.filter (fun p : Fin M × (Fin n → Bool) ↦ p.2 ∈ S p.1),
      w x.1 x.2) =
      ∑ i : Fin M, ∑ y : Fin n → Bool, if y ∈ S i then w i y else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hpair]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private noncomputable def transferMap {n M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    (x : Fin M × (Fin n → Bool)) : Fin M × (Fin n → Bool) := by
  classical
  exact if h : ∃ j ≠ x.1, x.2 ∈ unflippableTieBranch p hp0 hp1 c π x.1 j then
    (h.choose, x.2)
  else x

/-- Inequality `\eqref{28}`: total probability mass over all $\mathscr{T}_{j|i}$ is bounded above by
total probability mass over all $\mathcal{T}_{j|i}$. -/
theorem sum_unflippableTieBranch_le_sum_tieBranch {n M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c : Fin M → (Fin n → Bool)} (hc : Function.Injective c) (π : PMF (Fin M)) :
    (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ unflippableTieBranch p hp0 hp1 c π i j, jointProb p hp0 hp1 c π i y) ≤
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0 hp1 c π i j, jointProb p hp0 hp1 c π i y := by
  classical
  let SU : Fin M → Finset (Fin n → Bool) := fun i ↦
    (Finset.univ.erase i).biUnion (unflippableTieBranch p hp0 hp1 c π i)
  let ST : Fin M → Finset (Fin n → Bool) := fun i ↦
    (Finset.univ.erase i).biUnion (tieBranch p hp0 hp1 c π i)
  have hrowU : ∀ i : Fin M,
      (∑ j ∈ Finset.univ.erase i,
          ∑ y ∈ unflippableTieBranch p hp0 hp1 c π i j, jointProb p hp0 hp1 c π i y) =
        ∑ y ∈ SU i, jointProb p hp0 hp1 c π i y := fun i ↦
    (Finset.sum_biUnion fun j₁ _ j₂ _ hjne ↦
      unflippableTieBranch_pairwiseDisjoint p hp0 hp1 c π i (Set.mem_univ j₁)
        (Set.mem_univ j₂) hjne).symm
  have hrowT : ∀ i : Fin M,
      (∑ j ∈ Finset.univ.erase i,
          ∑ y ∈ tieBranch p hp0 hp1 c π i j, jointProb p hp0 hp1 c π i y) =
        ∑ y ∈ ST i, jointProb p hp0 hp1 c π i y := fun i ↦
    (Finset.sum_biUnion fun j₁ _ j₂ _ hjne ↦
      tieBranch_pairwiseDisjoint p hp0 hp1 c π i (Set.mem_univ j₁)
        (Set.mem_univ j₂) hjne).symm
  simp_rw [hrowU, hrowT]
  rw [sum_biUnion_rows_eq_sum_pairs, sum_biUnion_rows_eq_sum_pairs]
  let A := Finset.univ.filter (fun x : Fin M × (Fin n → Bool) ↦ x.2 ∈ SU x.1)
  let B := Finset.univ.filter (fun x : Fin M × (Fin n → Bool) ↦ x.2 ∈ ST x.1)
  have hexA : ∀ x ∈ A, ∃ j ≠ x.1, x.2 ∈ unflippableTieBranch p hp0 hp1 c π x.1 j := by
    intro x hx
    obtain ⟨j, hj_er, hyj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).2
    exact ⟨j, (Finset.mem_erase.mp hj_er).1, hyj⟩
  have hf_unfold : ∀ (x : Fin M × (Fin n → Bool)) (hx : x ∈ A),
      transferMap p hp0 hp1 c π x = ((hexA x hx).choose, x.2) := by
    intro x hx
    simp only [transferMap, dite_eq_left (hexA x hx)]
  have hf_mem : ∀ x ∈ A, transferMap p hp0 hp1 c π x ∈ B := by
    intro x hx
    rw [hf_unfold x hx]
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, ST, Finset.mem_biUnion]
    have hj_spec := (hexA x hx).choose_spec
    have hj_mem : (hexA x hx).choose ∈ competingTieIndices p hp0 hp1 c π x.1 x.2 :=
      (mem_unflippableTieBranch_iff.mp hj_spec.2).2.2.1
    obtain ⟨l, hl_mem, hyl, _⟩ :=
      unflippableTieBranch_transfers_to_tieBranch hp0 hp1 hc π hj_spec.2 hj_mem
    have hl_ne : l ≠ (hexA x hx).choose := (mem_competingTieIndices_iff.mp hl_mem).1
    exact ⟨l, Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_univ l⟩, hyl⟩
  have hf_eq : ∀ x ∈ A, jointProb p hp0 hp1 c π x.1 x.2 =
      jointProb p hp0 hp1 c π (transferMap p hp0 hp1 c π x).1
        (transferMap p hp0 hp1 c π x).2 := by
    intro x hx
    rw [hf_unfold x hx]
    have hj_spec := (hexA x hx).choose_spec
    have hj_mem : (hexA x hx).choose ∈ competingTieIndices p hp0 hp1 c π x.1 x.2 :=
      (mem_unflippableTieBranch_iff.mp hj_spec.2).2.2.1
    obtain ⟨_, _, _, heq⟩ :=
      unflippableTieBranch_transfers_to_tieBranch hp0 hp1 hc π hj_spec.2 hj_mem
    exact heq
  have hf_inj : ∀ x₁ ∈ A, ∀ x₂ ∈ A,
      transferMap p hp0 hp1 c π x₁ = transferMap p hp0 hp1 c π x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    rw [hf_unfold x₁ hx₁, hf_unfold x₂ hx₂, Prod.mk.injEq] at hfeq
    rcases hfeq with ⟨hh_eq, hy_eq⟩
    refine Prod.ext ?_ hy_eq
    by_contra hi_ne
    have hj₁_spec := (hexA x₁ hx₁).choose_spec
    have hj₂_spec := (hexA x₂ hx₂).choose_spec
    have hyT₁ : x₁.2 ∈ tieSet p hp0 hp1 c π x₁.1 :=
      unflippableTieBranch_subset_tieSet p hp0 hp1 c π x₁.1 _ hj₁_spec.2
    have hyT₂ : x₁.2 ∈ tieSet p hp0 hp1 c π x₂.1 :=
      hy_eq ▸ unflippableTieBranch_subset_tieSet p hp0 hp1 c π x₂.1 _ hj₂_spec.2
    have hi₂_mem : x₂.1 ∈ competingTieIndices p hp0 hp1 c π x₁.1 x₁.2 :=
      (mem_competingTieIndices_iff_mem_tieSet hyT₁ (Ne.symm hi_ne)).mpr hyT₂
    obtain ⟨l, hl_mem, hyl, _⟩ :=
      unflippableTieBranch_transfers_to_tieBranch hp0 hp1 hc π hj₁_spec.2 hi₂_mem
    have hy₂_mem : x₁.2 ∈ unflippableTieBranch p hp0 hp1 c π x₂.1 (hexA x₂ hx₂).choose := by
      convert hj₂_spec.2 using 2
    exact Finset.disjoint_left.mp
      (disjoint_tieBranch_unflippableTieBranch p hp0 hp1 c π x₂.1 l (hexA x₂ hx₂).choose)
      hyl hy₂_mem
  calc ∑ x ∈ A, jointProb p hp0 hp1 c π x.1 x.2
      = ∑ x ∈ A, jointProb p hp0 hp1 c π (transferMap p hp0 hp1 c π x).1
          (transferMap p hp0 hp1 c π x).2 :=
        Finset.sum_congr rfl hf_eq
    _ = ∑ y ∈ A.image (transferMap p hp0 hp1 c π), jointProb p hp0 hp1 c π y.1 y.2 :=
        (Finset.sum_image (f := fun y : Fin M × (Fin n → Bool) ↦
          jointProb p hp0 hp1 c π y.1 y.2) hf_inj).symm
    _ ≤ ∑ y ∈ B, jointProb p hp0 hp1 c π y.1 y.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem)
          (fun y _ _ ↦ jointProb_nonneg _ _ _ _ _ _ _)

/-- Inequality `\eqref{tec3}`: $\delta_n \le 2 \sum_{i} \sum_{j \ne i}
P_{X^n,Y^n}(\mathbf{c}_i, \mathcal{T}_{j|i})$. -/
theorem tieProb_le_two_mul_sum_tieBranch {n M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c : Fin M → (Fin n → Bool)} (hc : Function.Injective c) (π : PMF (Fin M)) :
    tieProb p hp0 hp1 c π ≤
      2 * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0 hp1 c π i j, jointProb p hp0 hp1 c π i y := by
  have hdecomp : tieProb p hp0 hp1 c π =
      (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0 hp1 c π i j, jointProb p hp0 hp1 c π i y) +
      (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ unflippableTieBranch p hp0 hp1 c π i j, jointProb p hp0 hp1 c π i y) := by
    rw [tieProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← biUnion_tieBranch_union_unflippableTieBranch_eq p hp0 hp1 c π i,
      Finset.sum_biUnion, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_union (disjoint_tieBranch_unflippableTieBranch p hp0 hp1 c π i j j)
    · intro j₁ _ j₂ _ hjne
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact tieBranch_pairwiseDisjoint p hp0 hp1 c π i (Set.mem_univ j₁)
            (Set.mem_univ j₂) hjne
        · exact disjoint_tieBranch_unflippableTieBranch p hp0 hp1 c π i j₁ j₂
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact (disjoint_tieBranch_unflippableTieBranch p hp0 hp1 c π i j₂ j₁).symm
        · exact unflippableTieBranch_pairwiseDisjoint p hp0 hp1 c π i (Set.mem_univ j₁)
            (Set.mem_univ j₂) hjne
  linarith [sum_unflippableTieBranch_le_sum_tieBranch hp0 hp1 hc π]

end UniformAndTransfer

end Papers.arxiv_2303_08175
