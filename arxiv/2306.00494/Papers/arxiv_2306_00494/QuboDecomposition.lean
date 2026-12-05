module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moises Ponce, Rebekah Herrman, Phillip C.
   Lotshaw, Sarah Powers, George Siopsis, Travis Humble, James Ostrowski, "Graph decomposition
   techniques for solving combinatorial optimization problems with variational quantum
   algorithms", arXiv:2306.00494 (v1), https://arxiv.org/abs/2306.00494v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00494.Defs

/-!
# QUBO Cut-Set Decomposition, Reweighting Bounds, and Möbius Solvability

Formalization of Section III (`\label{sec:graphdecomp}`, Equations (1)–(8)) and the general QUBO
objective bounds of Section III.A (`arXiv:2306.00494v1`):

1. **Optimal cut-set restriction attainment**: `cutZeroSet`, `cutOneSet`,
   `maxCutRestrictedEdgeQubo`, `maxCutRestrictedOrderedQubo`, and exact attainment identities
   `maxCutRestrictedEdgeQubo_eq_maxEdgeQubo` and `maxCutRestrictedOrderedQubo_eq_maxOrderedQubo`.
2. **Additive cut-set decoupling**: `overlineEdgeWeight`, `cutConstEdge`, `subproblemEdgeQuboObj`,
   `subproblemMaxEdgeQubo`, `edgeQuboObj_eq_subproblems_add_const`, and
   `restrictedMaxEdgeQubo_eq_add_subproblems` for undirected-edge QUBOs, alongside the repaired
   ordered-pair counterparts (`overlineOrderedWeight`, `cutConstOrdered`,
   `restrictedMaxOrderedQubo_eq_add_subproblems`) and the connected 3-vertex path witness
   `orderedQubo_decomp_undoubled_counterexample`.
3. **Reduced QUBO graph and exact / relaxed LP reweighting**: `reweightedEdgeQuboGraph`,
   `targetEdgeSubproblem`, `cutPatchEdgeQubo`, exact reweighting theorems, and
   `IsApproxQuboReweighting` feasibility and two-sided error bounds.
4. **Exact QUBO reweighting solvability**: unique solvability for `|K| ≤ 2`, the degree-3 Möbius
   functional `cubicMobius` characterizing solvability on `Fin 3`, bit-flip symmetry sufficiency,
   and the connected asymmetric 5-vertex counterexample at `|K| = 3`.

## Main declarations

- `Papers.arxiv_2306_00494.cutZeroSet`, `Papers.arxiv_2306_00494.cutOneSet`
- `Papers.arxiv_2306_00494.maxCutRestrictedEdgeQubo_eq_maxEdgeQubo`,
  `Papers.arxiv_2306_00494.maxCutRestrictedOrderedQubo_eq_maxOrderedQubo`
- `Papers.arxiv_2306_00494.overlineEdgeWeight`, `Papers.arxiv_2306_00494.cutConstEdge`,
  `Papers.arxiv_2306_00494.subproblemMaxEdgeQubo`,
  `Papers.arxiv_2306_00494.restrictedMaxEdgeQubo_eq_add_subproblems`
- `Papers.arxiv_2306_00494.overlineOrderedWeight`, `Papers.arxiv_2306_00494.cutConstOrdered`,
  `Papers.arxiv_2306_00494.restrictedMaxOrderedQubo_eq_add_subproblems`,
  `Papers.arxiv_2306_00494.orderedQubo_decomp_undoubled_counterexample`
- `Papers.arxiv_2306_00494.reweightedEdgeQuboGraph`,
  `Papers.arxiv_2306_00494.targetEdgeSubproblem`, `Papers.arxiv_2306_00494.cutPatchEdgeQubo`,
  `Papers.arxiv_2306_00494.exact_reweighting_maxEdgeQubo`,
  `Papers.arxiv_2306_00494.IsApproxQuboReweighting`,
  `Papers.arxiv_2306_00494.approx_reweighting_maxEdgeQubo_le`,
  `Papers.arxiv_2306_00494.maxEdgeQubo_sub_max_err_le_approx_reweighting`
- `Papers.arxiv_2306_00494.existsUnique_qubo_reweighting_of_card_le_two`,
  `Papers.arxiv_2306_00494.cubicMobius`,
  `Papers.arxiv_2306_00494.exists_qubo_reweighting_fin3_iff`,
  `Papers.arxiv_2306_00494.cubicMobius_eq_zero_of_bitFlipAll`,
  `Papers.arxiv_2306_00494.not_exists_exact_qubo_reweighting_card_three_asymmetric`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2306.00494v1`):
- `\label{eq:restrict_qubo}` (lines 415–443): cut-set variable restrictions and optimal attainment.
- `\label{eq:decomp}`, `\label{eq:sub2}` (lines 424–443): cut-set QUBO
  decoupling into independent subproblems on `V₁` and `V₂`.
- `\label{eq:goal}`, `\label{eq:soq_approx}` (lines 448–469 and 502–503):
  reduced QUBO graph construction, exact reweighting system, and nonnegative-slack LP bounds.

## Formalization Notes

1. **Cross-term factor of `2` in `\eqref{eq:decomp}` under ordered-pair QUBO `\eqref{eq:qubo}`**
   (`Main.tex`, lines 371 and 426–432): Equation `\eqref{eq:qubo}` sums over ordered pairs
   `i ≠ j` (counting each undirected edge `{i, j}` twice), whereas line 431 defines
   `\overline{J}_{ii} = J_{ii} + ∑_{j ∈ F_1} J_{ij}` without doubling the cross-sum between
   `V_l` and `F_1`. That un-doubled shift holds verbatim for `edgeQuboObj` (matching
   `\eqref{eq:soq}` on line 457), while `orderedQuboObj` requires
   `overlineOrderedWeight W F₁ i = W.weights i i + 2 * ∑ j ∈ F₁, W.edgeWeight i j`
   (`orderedQubo_decomp_undoubled_counterexample` exhibits the `2 ≠ 4` discrepancy on the connected
   path `P₃`).
2. **General asymmetric QUBO non-solvability of `\eqref{eq:soq}` at `|K| = 3`** (`Main.tex`,
   lines 457 and 468): Line 468 states that zero error in `\eqref{eq:soq_approx}` is achieved for
   cut sets of size at most three. For `|K| = 3`, `\eqref{eq:soq}` has `8` equations in `7`
   parameters (`3` off-diagonal weights, `3` diagonal weights, and `\hat{c}`), so solvability holds
   if and only if `cubicMobius` vanishes (`exists_qubo_reweighting_fin3_iff`). While bit-flip
   symmetric targets such as pure MaxCut always satisfy `cubicMobius f = 0`, general QUBOs with
   nonzero diagonal terms can fail (`not_exists_exact_qubo_reweighting_card_three_asymmetric`).
-/

@[expose] public section

namespace Papers.arxiv_2306_00494

open Finset

/-! ### 1. Cut-Assignment Restrictions and Optimal Attainment -/

section CutRestrictions

variable {V : Type*}

/-- Vertices of a cut set `K` assigned `false` (`0`) by a partial bitstring `s : K → Bool`. -/
def cutZeroSet (K : Finset V) (s : K → Bool) : Finset V :=
  (K.attach.filter fun k ↦ s k = false).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Vertices of a cut set `K` assigned `true` (`1`) by a partial bitstring `s : K → Bool`. -/
def cutOneSet (K : Finset V) (s : K → Bool) : Finset V :=
  (K.attach.filter fun k ↦ s k = true).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
theorem mem_cutZeroSet {K : Finset V} {s : K → Bool} {v : V} :
    v ∈ cutZeroSet K s ↔ ∃ hv : v ∈ K, s ⟨v, hv⟩ = false := by
  simp only [cutZeroSet, mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨w, hw⟩, hs, hvw⟩ ↦ hvw ▸ ⟨hw, hs⟩, fun ⟨hv, hs⟩ ↦ ⟨⟨v, hv⟩, hs, rfl⟩⟩

@[simp]
theorem mem_cutOneSet {K : Finset V} {s : K → Bool} {v : V} :
    v ∈ cutOneSet K s ↔ ∃ hv : v ∈ K, s ⟨v, hv⟩ = true := by
  simp only [cutOneSet, mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨w, hw⟩, hs, hvw⟩ ↦ hvw ▸ ⟨hw, hs⟩, fun ⟨hv, hs⟩ ↦ ⟨⟨v, hv⟩, hs, rfl⟩⟩

/-- `cutZeroSet K s` is contained in `K`. -/
theorem cutZeroSet_subset (K : Finset V) (s : K → Bool) : cutZeroSet K s ⊆ K :=
  fun _ hv ↦ (mem_cutZeroSet.mp hv).1

/-- `cutOneSet K s` is contained in `K`. -/
theorem cutOneSet_subset (K : Finset V) (s : K → Bool) : cutOneSet K s ⊆ K :=
  fun _ hv ↦ (mem_cutOneSet.mp hv).1

/-- `cutZeroSet K s` and `cutOneSet K s` are disjoint for every `s : K → Bool`. -/
theorem disjoint_cutZeroSet_cutOneSet (K : Finset V) (s : K → Bool) :
    Disjoint (cutZeroSet K s) (cutOneSet K s) :=
  Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    obtain ⟨_, hs0⟩ := mem_cutZeroSet.mp h0
    obtain ⟨_, hs1⟩ := mem_cutOneSet.mp h1
    exact Bool.false_ne_true (hs0.symm.trans hs1)

/-- `cutZeroSet K s` and `cutOneSet K s` partition `K`. -/
@[simp]
theorem cutZeroSet_union_cutOneSet [DecidableEq V] (K : Finset V) (s : K → Bool) :
    cutZeroSet K s ∪ cutOneSet K s = K := by
  ext v; simp only [mem_union, mem_cutZeroSet, mem_cutOneSet]
  refine ⟨fun h ↦ h.elim (fun ⟨hv, _⟩ ↦ hv) (fun ⟨hv, _⟩ ↦ hv), fun hv ↦ ?_⟩
  cases hs : s ⟨v, hv⟩
  · exact Or.inl ⟨hv, hs⟩
  · exact Or.inr ⟨hv, hs⟩

/-- A full bitstring `z` belongs to `restrictedBitstrings (cutZeroSet K s) (cutOneSet K s)` iff
its restriction to `K` equals `s`. -/
theorem mem_restrictedBitstrings_cutSets [Fintype V] [DecidableEq V] {K : Finset V}
    {s : K → Bool} {z : V → Bool} :
    z ∈ restrictedBitstrings (cutZeroSet K s) (cutOneSet K s) ↔ ∀ k : K, z k.1 = s k := by
  rw [mem_restrictedBitstrings]
  refine ⟨fun ⟨h0, h1⟩ ⟨v, hv⟩ ↦ ?_, fun hall ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩⟩
  · cases hs : s ⟨v, hv⟩
    · exact h0 v (mem_cutZeroSet.mpr ⟨hv, hs⟩)
    · exact h1 v (mem_cutOneSet.mpr ⟨hv, hs⟩)
  · obtain ⟨hvK, hs⟩ := mem_cutZeroSet.mp hv; exact (hall ⟨v, hvK⟩).trans hs
  · obtain ⟨hvK, hs⟩ := mem_cutOneSet.mp hv; exact (hall ⟨v, hvK⟩).trans hs

/-- Maximum value of a real function `f : (ι → Bool) → ℝ` over all bitstrings. -/
noncomputable def maxBitstringVal {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) : ℝ :=
  by classical exact (Finset.univ.image f).max' (Finset.univ_nonempty.image f)

/-- Every value `f s` is bounded above by `maxBitstringVal f`. -/
theorem le_maxBitstringVal {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (s : ι → Bool) :
    f s ≤ maxBitstringVal f := by
  classical
  unfold maxBitstringVal
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ s))

private lemma maxBitstringVal_le {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ s, f s ≤ c) : maxBitstringVal f ≤ c := by
  classical
  have hm : maxBitstringVal f = (Finset.univ.image f).max' (Finset.univ_nonempty.image f) := by
    unfold maxBitstringVal; congr!
  rw [hm, Finset.max'_le_iff]; intro y hy
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
  exact h s

private lemma exists_eq_maxBitstringVal {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    ∃ s, f s = maxBitstringVal f := by
  classical
  have hm : maxBitstringVal f = (Finset.univ.image f).max' (Finset.univ_nonempty.image f) := by
    unfold maxBitstringVal; congr!
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image f) _)
  exact ⟨s, hs.trans hm.symm⟩

/-- Maximum of `restrictedMaxEdgeQubo` over all partial cut assignments `s : K → Bool`. -/
noncomputable def maxCutRestrictedEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (K : Finset V) : ℝ :=
  maxBitstringVal fun s : K → Bool ↦
    restrictedMaxEdgeQubo W (cutZeroSet K s) (cutOneSet K s) (disjoint_cutZeroSet_cutOneSet K s)

/-- Maximum of `restrictedMaxOrderedQubo` over all partial cut assignments `s : K → Bool`. -/
noncomputable def maxCutRestrictedOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (K : Finset V) : ℝ :=
  maxBitstringVal fun s : K → Bool ↦
    restrictedMaxOrderedQubo W (cutZeroSet K s) (cutOneSet K s) (disjoint_cutZeroSet_cutOneSet K s)

/-- Maximizing `restrictedMaxEdgeQubo` over all cut assignments `s : K → Bool` recovers
`maxEdgeQubo W`. -/
@[simp]
theorem maxCutRestrictedEdgeQubo_eq_maxEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (K : Finset V) :
    maxCutRestrictedEdgeQubo W K = maxEdgeQubo W := by
  rw [maxCutRestrictedEdgeQubo]
  refine le_antisymm (maxBitstringVal_le fun s ↦ restrictedMaxEdgeQubo_le_maxEdgeQubo W _) ?_
  obtain ⟨z, hz⟩ := exists_edgeQuboObj_eq_maxEdgeQubo W
  let s : K → Bool := fun k ↦ z k.1
  have hmem : z ∈ restrictedBitstrings (cutZeroSet K s) (cutOneSet K s) :=
    mem_restrictedBitstrings_cutSets.mpr fun _ ↦ rfl
  exact (hz ▸ edgeQuboObj_le_restrictedMaxEdgeQubo W (disjoint_cutZeroSet_cutOneSet K s) hmem).trans
    (le_maxBitstringVal (fun t ↦ restrictedMaxEdgeQubo W (cutZeroSet K t) (cutOneSet K t)
      (disjoint_cutZeroSet_cutOneSet K t)) s)

/-- Existence of an optimal cut assignment `s : K → Bool` whose restricted undirected-edge QUBO
equals `maxEdgeQubo W`. -/
theorem exists_cutAssignment_restrictedMaxEdgeQubo_eq [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (K : Finset V) :
    ∃ s : K → Bool,
      restrictedMaxEdgeQubo W (cutZeroSet K s) (cutOneSet K s)
        (disjoint_cutZeroSet_cutOneSet K s) = maxEdgeQubo W := by
  rw [← maxCutRestrictedEdgeQubo_eq_maxEdgeQubo W K]; exact exists_eq_maxBitstringVal _

/-- Maximizing `restrictedMaxOrderedQubo` over all cut assignments `s : K → Bool` recovers
`maxOrderedQubo W`. -/
@[simp]
theorem maxCutRestrictedOrderedQubo_eq_maxOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (K : Finset V) :
    maxCutRestrictedOrderedQubo W K = maxOrderedQubo W := by
  rw [maxCutRestrictedOrderedQubo]
  refine le_antisymm (maxBitstringVal_le fun s ↦ restrictedMaxOrderedQubo_le_maxOrderedQubo W _) ?_
  obtain ⟨z, hz⟩ := exists_orderedQuboObj_eq_maxOrderedQubo W
  let s : K → Bool := fun k ↦ z k.1
  have hmem : z ∈ restrictedBitstrings (cutZeroSet K s) (cutOneSet K s) :=
    mem_restrictedBitstrings_cutSets.mpr fun _ ↦ rfl
  exact (hz ▸ orderedQuboObj_le_restrictedMaxOrderedQubo W
      (disjoint_cutZeroSet_cutOneSet K s) hmem).trans
    (le_maxBitstringVal (fun t ↦ restrictedMaxOrderedQubo W (cutZeroSet K t) (cutOneSet K t)
      (disjoint_cutZeroSet_cutOneSet K t)) s)

/-- Existence of an optimal cut assignment `s : K → Bool` whose restricted ordered-pair QUBO
equals `maxOrderedQubo W`. -/
theorem exists_cutAssignment_restrictedMaxOrderedQubo_eq [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (K : Finset V) :
    ∃ s : K → Bool,
      restrictedMaxOrderedQubo W (cutZeroSet K s) (cutOneSet K s)
        (disjoint_cutZeroSet_cutOneSet K s) = maxOrderedQubo W := by
  rw [← maxCutRestrictedOrderedQubo_eq_maxOrderedQubo W K]; exact exists_eq_maxBitstringVal _

end CutRestrictions

/-! ### 2. Cut-Set QUBO Decoupling and Ordered-Pair Cross-Term Witness -/

section SubproblemDefs

variable {V : Type*}

/-- Shifted diagonal vertex weight `J_{ii} + ∑_{j ∈ F₁} J_{ij}` for undirected-edge QUBO
decomposition (`\label{eq:decomp}`, line 431). -/
noncomputable def overlineEdgeWeight (W : WeightedSimpleGraph V) (F₁ : Finset V) (i : V) : ℝ :=
  W.weights i i + ∑ j ∈ F₁, W.edgeWeight i j

/-- Constant cut-set contribution `(1 / 2) * ∑_{i ∈ F₁} ∑_{j ∈ F₁ \ {i}} J_{ij} + ∑_{i ∈ F₁} J_{ii}`
for undirected-edge QUBO decomposition. -/
noncomputable def cutConstEdge [DecidableEq V] (W : WeightedSimpleGraph V) (F₁ : Finset V) : ℝ :=
  (1 / 2 : ℝ) * (∑ i ∈ F₁, ∑ j ∈ F₁.erase i, W.weights i j) + ∑ i ∈ F₁, W.weights i i

/-- Subproblem undirected-edge QUBO objective on a vertex subset `S` with `F₁` fixed to `1`. -/
noncomputable def subproblemEdgeQuboObj [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) (u : S → Bool) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ i : S, ∑ j ∈ Finset.univ.erase i, W.weights i.1 j.1 * bitVal (u i) * bitVal (u j)) +
    ∑ i : S, overlineEdgeWeight W F₁ i.1 * bitVal (u i)

/-- Optimal value of the subproblem undirected-edge QUBO on `S`. -/
noncomputable def subproblemMaxEdgeQubo [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) : ℝ :=
  maxBitstringVal (subproblemEdgeQuboObj W S F₁)

/-- Every subproblem assignment on `S` is bounded by `subproblemMaxEdgeQubo W S F₁`. -/
theorem subproblemEdgeQuboObj_le_subproblemMaxEdgeQubo [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) (u : S → Bool) :
    subproblemEdgeQuboObj W S F₁ u ≤ subproblemMaxEdgeQubo W S F₁ :=
  le_maxBitstringVal _ u

/-- Existence of a subproblem assignment on `S` attaining `subproblemMaxEdgeQubo W S F₁`. -/
theorem exists_subproblemEdgeQuboObj_eq_max [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) :
    ∃ u : S → Bool, subproblemEdgeQuboObj W S F₁ u = subproblemMaxEdgeQubo W S F₁ :=
  exists_eq_maxBitstringVal _

/-- Repaired shifted diagonal weight `J_{ii} + 2 * ∑_{j ∈ F₁} J_{ij}` for ordered-pair QUBO
decomposition (`\label{eq:decomp}` under `\label{eq:qubo}`). -/
noncomputable def overlineOrderedWeight (W : WeightedSimpleGraph V) (F₁ : Finset V) (i : V) : ℝ :=
  W.weights i i + 2 * ∑ j ∈ F₁, W.edgeWeight i j

/-- Constant cut-set contribution `∑_{i ∈ F₁} ∑_{j ∈ F₁ \ {i}} J_{ij} + ∑_{i ∈ F₁} J_{ii}`
for ordered-pair QUBO decomposition (`\label{eq:decomp}` under `\label{eq:qubo}`). -/
def cutConstOrdered [DecidableEq V] (W : WeightedSimpleGraph V) (F₁ : Finset V) : ℝ :=
  (∑ i ∈ F₁, ∑ j ∈ F₁.erase i, W.weights i j) + ∑ i ∈ F₁, W.weights i i

/-- Subproblem ordered-pair QUBO objective on `S` with repaired doubled cross-term shift. -/
noncomputable def subproblemOrderedQuboObj [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) (u : S → Bool) : ℝ :=
  (∑ i : S, ∑ j ∈ Finset.univ.erase i, W.weights i.1 j.1 * bitVal (u i) * bitVal (u j)) +
    ∑ i : S, overlineOrderedWeight W F₁ i.1 * bitVal (u i)

/-- Optimal value of the repaired ordered-pair subproblem QUBO on `S`. -/
noncomputable def subproblemMaxOrderedQubo [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) : ℝ :=
  maxBitstringVal (subproblemOrderedQuboObj W S F₁)

/-- Every subproblem assignment on `S` is bounded by `subproblemMaxOrderedQubo W S F₁`. -/
theorem subproblemOrderedQuboObj_le_subproblemMaxOrderedQubo [DecidableEq V]
    (W : WeightedSimpleGraph V) (S F₁ : Finset V) (u : S → Bool) :
    subproblemOrderedQuboObj W S F₁ u ≤ subproblemMaxOrderedQubo W S F₁ :=
  le_maxBitstringVal _ u

/-- Existence of a subproblem assignment on `S` attaining `subproblemMaxOrderedQubo W S F₁`. -/
theorem exists_subproblemOrderedQuboObj_eq_max [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) :
    ∃ u : S → Bool, subproblemOrderedQuboObj W S F₁ u = subproblemMaxOrderedQubo W S F₁ :=
  exists_eq_maxBitstringVal _

private lemma sum_erase_eq_sum_edgeWeight [DecidableEq V] (W : WeightedSimpleGraph V)
    (S : Finset V) (x : V → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, W.weights i j * x i * x j) =
      ∑ i ∈ S, ∑ j ∈ S, W.edgeWeight i j * x i * x j := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase S (fun j ↦ W.edgeWeight i j * x i * x j) hi]
  simp only [WeightedSimpleGraph.edgeWeight_self, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [W.edgeWeight_of_ne (Finset.ne_of_mem_erase hj).symm]

private lemma sum_subtype_erase_eq [DecidableEq V] (W : WeightedSimpleGraph V) (S : Finset V)
    (z : V → Bool) :
    (∑ i : S, ∑ j ∈ Finset.univ.erase i, W.weights i.1 j.1 * bitVal (z i.1) * bitVal (z j.1)) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, W.weights i j * bitVal (z i) * bitVal (z j) := by
  rw [sum_erase_eq_sum_edgeWeight W S (fun v ↦ bitVal (z v))]
  have h1 : (∑ i : S, ∑ j ∈ Finset.univ.erase i,
      W.weights i.1 j.1 * bitVal (z i.1) * bitVal (z j.1)) =
      ∑ i : S, ∑ j : S, W.edgeWeight i.1 j.1 * bitVal (z i.1) * bitVal (z j.1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : S ↦ W.edgeWeight i.1 j.1 * bitVal (z i.1) * bitVal (z j.1)) (Finset.mem_univ i)]
    simp only [WeightedSimpleGraph.edgeWeight_self, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [W.edgeWeight_of_ne (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hj).symm)]
  rw [h1, Finset.univ_eq_attach, ← Finset.sum_attach S]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_attach S (fun v ↦ W.edgeWeight i.1 v * bitVal (z i.1) * bitVal (z v))

private lemma subproblemEdgeQuboObj_restrict_eq [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) (z : V → Bool) :
    subproblemEdgeQuboObj W S F₁ (fun i : S ↦ z i.1) =
      (1 / 2 : ℝ) * (∑ i ∈ S, ∑ j ∈ S.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) +
        ∑ i ∈ S, overlineEdgeWeight W F₁ i * bitVal (z i) := by
  unfold subproblemEdgeQuboObj
  rw [sum_subtype_erase_eq, Finset.univ_eq_attach,
    Finset.sum_attach S (fun v ↦ overlineEdgeWeight W F₁ v * bitVal (z v))]

private lemma subproblemOrderedQuboObj_restrict_eq [DecidableEq V] (W : WeightedSimpleGraph V)
    (S F₁ : Finset V) (z : V → Bool) :
    subproblemOrderedQuboObj W S F₁ (fun i : S ↦ z i.1) =
      (∑ i ∈ S, ∑ j ∈ S.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) +
        ∑ i ∈ S, overlineOrderedWeight W F₁ i * bitVal (z i) := by
  unfold subproblemOrderedQuboObj
  rw [sum_subtype_erase_eq, Finset.univ_eq_attach,
    Finset.sum_attach S (fun v ↦ overlineOrderedWeight W F₁ v * bitVal (z v))]

end SubproblemDefs

section CutDecoupling

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_univ_three_parts {V₁ V₂ K : Finset V}
    (h12 : Disjoint V₁ V₂) (h1K : Disjoint V₁ K) (h2K : Disjoint V₂ K)
    (hcov : V₁ ∪ V₂ ∪ K = Finset.univ) (f : V → ℝ) :
    (∑ i : V, f i) = (∑ i ∈ V₁, f i) + (∑ i ∈ V₂, f i) + (∑ i ∈ K, f i) := by
  rw [← hcov, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h1K, h2K⟩), Finset.sum_union h12]

private lemma quad_sum_decomp (W : WeightedSimpleGraph V) {V₁ V₂ K F₀ F₁ : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hFK : F₀ ∪ F₁ = K)
    {z : V → Bool} (hz : z ∈ restrictedBitstrings F₀ F₁) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) =
      (∑ i ∈ V₁, ∑ j ∈ V₁.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) +
      (∑ i ∈ V₂, ∑ j ∈ V₂.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) +
      2 * (∑ i ∈ V₁, (∑ j ∈ F₁, W.edgeWeight i j) * bitVal (z i)) +
      2 * (∑ i ∈ V₂, (∑ j ∈ F₁, W.edgeWeight i j) * bitVal (z i)) +
      ∑ i ∈ F₁, ∑ j ∈ F₁.erase i, W.weights i j := by
  obtain ⟨hz0, hz1⟩ := mem_restrictedBitstrings.mp hz
  have hF : Disjoint F₀ F₁ := restrictedBitstrings_nonempty_iff.mp ⟨z, hz⟩
  rw [sum_erase_eq_sum_edgeWeight W Finset.univ (fun i ↦ bitVal (z i)),
    sum_erase_eq_sum_edgeWeight W V₁, sum_erase_eq_sum_edgeWeight W V₂]
  simp_rw [fun i ↦ sum_univ_three_parts hsep.disjoint_V₁_V₂ hsep.disjoint_V₁_K hsep.disjoint_V₂_K
    hsep.union_eq_univ (fun j ↦ W.edgeWeight i j * bitVal (z i) * bitVal (z j))]
  rw [sum_univ_three_parts hsep.disjoint_V₁_V₂ hsep.disjoint_V₁_K hsep.disjoint_V₂_K
    hsep.union_eq_univ]; simp_rw [Finset.sum_add_distrib]
  have h12 : (∑ i ∈ V₁, ∑ j ∈ V₂, W.edgeWeight i j * bitVal (z i) * bitVal (z j)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [W.edgeWeight_eq_zero_of_not_adj (hsep.not_adj hi hj), zero_mul, zero_mul]
  have h21 : (∑ i ∈ V₂, ∑ j ∈ V₁, W.edgeWeight i j * bitVal (z i) * bitVal (z j)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [W.edgeWeight_symm, W.edgeWeight_eq_zero_of_not_adj (hsep.not_adj hj hi),
        zero_mul, zero_mul]
  have hK_sum : ∀ S : Finset V,
      (∑ i ∈ S, ∑ j ∈ K, W.edgeWeight i j * bitVal (z i) * bitVal (z j)) =
        ∑ i ∈ S, (∑ j ∈ F₁, W.edgeWeight i j) * bitVal (z i) := fun S ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← hFK, Finset.sum_union hF,
        Finset.sum_eq_zero fun j hj ↦ by rw [hz0 j hj, bitVal_false, mul_zero], zero_add,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hz1 j hj, bitVal_true, mul_one]
  have hsymm_cross : ∀ S : Finset V,
      (∑ i ∈ K, ∑ j ∈ S, W.edgeWeight i j * bitVal (z i) * bitVal (z j)) =
        ∑ i ∈ S, ∑ j ∈ K, W.edgeWeight i j * bitVal (z i) * bitVal (z j) := fun S ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [W.edgeWeight_symm j i]; ring
  have hKK : (∑ i ∈ K, ∑ j ∈ K, W.edgeWeight i j * bitVal (z i) * bitVal (z j)) =
      ∑ i ∈ F₁, ∑ j ∈ F₁.erase i, W.weights i j := by
    rw [hK_sum K, ← hFK, Finset.sum_union hF,
      Finset.sum_eq_zero fun i hi ↦ by rw [hz0 i hi, bitVal_false, mul_zero], zero_add]
    have h1 : (∑ i ∈ F₁, (∑ j ∈ F₁, W.edgeWeight i j) * bitVal (z i)) =
        ∑ i ∈ F₁, ∑ j ∈ F₁, W.edgeWeight i j * 1 * 1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hz1 i hi, bitVal_true, mul_one]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← sum_erase_eq_sum_edgeWeight W F₁ (fun _ ↦ 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h12, h21, hsymm_cross V₁, hsymm_cross V₂, hK_sum V₁, hK_sum V₂, hKK]; ring

private lemma lin_sum_decomp (W : WeightedSimpleGraph V) {V₁ V₂ K F₀ F₁ : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (hFK : F₀ ∪ F₁ = K)
    {z : V → Bool} (hz : z ∈ restrictedBitstrings F₀ F₁) :
    (∑ i : V, W.weights i i * bitVal (z i)) =
      (∑ i ∈ V₁, W.weights i i * bitVal (z i)) +
      (∑ i ∈ V₂, W.weights i i * bitVal (z i)) +
      ∑ i ∈ F₁, W.weights i i := by
  obtain ⟨hz0, hz1⟩ := mem_restrictedBitstrings.mp hz
  have hF : Disjoint F₀ F₁ := restrictedBitstrings_nonempty_iff.mp ⟨z, hz⟩
  rw [sum_univ_three_parts hsep.disjoint_V₁_V₂ hsep.disjoint_V₁_K hsep.disjoint_V₂_K
    hsep.union_eq_univ, ← hFK, Finset.sum_union hF]
  have h0 : (∑ i ∈ F₀, W.weights i i * bitVal (z i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hz0 i hi, bitVal_false, mul_zero]
  have h1 : (∑ i ∈ F₁, W.weights i i * bitVal (z i)) = ∑ i ∈ F₁, W.weights i i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hz1 i hi, bitVal_true, mul_one]
  rw [h0, zero_add, h1]

/-- Pointwise cut-set decomposition of `edgeQuboObj W z` into independent `V₁` and `V₂`
subproblem objectives plus `cutConstEdge W F₁`. -/
theorem edgeQuboObj_eq_subproblems_add_const (W : WeightedSimpleGraph V)
    {V₁ V₂ K F₀ F₁ : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    (hFK : F₀ ∪ F₁ = K) {z : V → Bool} (hz : z ∈ restrictedBitstrings F₀ F₁) :
    edgeQuboObj W z =
      subproblemEdgeQuboObj W V₁ F₁ (fun i ↦ z i.1) +
        subproblemEdgeQuboObj W V₂ F₁ (fun i ↦ z i.1) +
        cutConstEdge W F₁ := by
  rw [edgeQuboObj_def, quad_sum_decomp W hsep hFK hz, lin_sum_decomp W hsep hFK hz,
    subproblemEdgeQuboObj_restrict_eq, subproblemEdgeQuboObj_restrict_eq, cutConstEdge]
  have hlin : ∀ S : Finset V, (∑ i ∈ S, overlineEdgeWeight W F₁ i * bitVal (z i)) =
      (∑ i ∈ S, W.weights i i * bitVal (z i)) +
        ∑ i ∈ S, (∑ j ∈ F₁, W.edgeWeight i j) * bitVal (z i) := fun S ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold overlineEdgeWeight; ring
  rw [hlin V₁, hlin V₂]; ring

private def glueBitstring {V₁ V₂ F₁ : Finset V} (u₁ : V₁ → Bool) (u₂ : V₂ → Bool) : V → Bool :=
  fun v ↦
    if hv₁ : v ∈ V₁ then u₁ ⟨v, hv₁⟩
    else if hv₂ : v ∈ V₂ then u₂ ⟨v, hv₂⟩
    else decide (v ∈ F₁)

private lemma glueBitstring_props {G : SimpleGraph V} {V₁ V₂ K F₀ F₁ : Finset V}
    (hsep : VertexSeparation G V₁ V₂ K) (hFK : F₀ ∪ F₁ = K) (hF : Disjoint F₀ F₁)
    (u₁ : V₁ → Bool) (u₂ : V₂ → Bool) :
    glueBitstring (F₁ := F₁) u₁ u₂ ∈ restrictedBitstrings F₀ F₁ ∧
      (fun i : V₁ ↦ glueBitstring (F₁ := F₁) u₁ u₂ i.1) = u₁ ∧
      (fun i : V₂ ↦ glueBitstring (F₁ := F₁) u₁ u₂ i.1) = u₂ := by
  refine ⟨mem_restrictedBitstrings.mpr ⟨fun v hv0 ↦ ?_, fun v hv1 ↦ ?_⟩, ?_, ?_⟩
  · have hvK : v ∈ K := hFK ▸ Finset.mem_union_left F₁ hv0
    simp [glueBitstring, Finset.disjoint_right.mp hsep.disjoint_V₁_K hvK,
      Finset.disjoint_right.mp hsep.disjoint_V₂_K hvK, Finset.disjoint_left.mp hF hv0]
  · have hvK : v ∈ K := hFK ▸ Finset.mem_union_right F₀ hv1
    simp [glueBitstring, Finset.disjoint_right.mp hsep.disjoint_V₁_K hvK,
      Finset.disjoint_right.mp hsep.disjoint_V₂_K hvK, hv1]
  · ext ⟨v, hv₁⟩; simp [glueBitstring, hv₁]
  · ext ⟨v, hv₂⟩; simp [glueBitstring, Finset.disjoint_right.mp hsep.disjoint_V₁_V₂ hv₂, hv₂]

/-- Exact additive decoupling of `restrictedMaxEdgeQubo` across a vertex separation
`(V₁, V₂, K)`. -/
theorem restrictedMaxEdgeQubo_eq_add_subproblems (W : WeightedSimpleGraph V)
    {V₁ V₂ K F₀ F₁ : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    (hFK : F₀ ∪ F₁ = K) (hF : Disjoint F₀ F₁) :
    restrictedMaxEdgeQubo W F₀ F₁ hF =
      subproblemMaxEdgeQubo W V₁ F₁ + subproblemMaxEdgeQubo W V₂ F₁ + cutConstEdge W F₁ := by
  refine le_antisymm ?_ ?_
  · rw [restrictedMaxEdgeQubo_le_iff]; intro z hz
    rw [edgeQuboObj_eq_subproblems_add_const W hsep hFK hz]
    linarith [subproblemEdgeQuboObj_le_subproblemMaxEdgeQubo W V₁ F₁ (fun i ↦ z i.1),
      subproblemEdgeQuboObj_le_subproblemMaxEdgeQubo W V₂ F₁ (fun i ↦ z i.1)]
  · obtain ⟨u₁, hu₁⟩ := exists_subproblemEdgeQuboObj_eq_max W V₁ F₁
    obtain ⟨u₂, hu₂⟩ := exists_subproblemEdgeQuboObj_eq_max W V₂ F₁
    obtain ⟨hmem, hr1, hr2⟩ := glueBitstring_props hsep hFK hF u₁ u₂
    have hval := edgeQuboObj_eq_subproblems_add_const W hsep hFK hmem
    rw [hr1, hr2, hu₁, hu₂] at hval
    exact hval ▸ edgeQuboObj_le_restrictedMaxEdgeQubo W hF hmem

/-- Pointwise cut-set decomposition of `orderedQuboObj W z` with repaired
`overlineOrderedWeight`. -/
theorem orderedQuboObj_eq_subproblems_add_const (W : WeightedSimpleGraph V)
    {V₁ V₂ K F₀ F₁ : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    (hFK : F₀ ∪ F₁ = K) {z : V → Bool} (hz : z ∈ restrictedBitstrings F₀ F₁) :
    orderedQuboObj W z =
      subproblemOrderedQuboObj W V₁ F₁ (fun i ↦ z i.1) +
        subproblemOrderedQuboObj W V₂ F₁ (fun i ↦ z i.1) +
        cutConstOrdered W F₁ := by
  rw [orderedQuboObj_eq_sum, quad_sum_decomp W hsep hFK hz, lin_sum_decomp W hsep hFK hz,
    subproblemOrderedQuboObj_restrict_eq, subproblemOrderedQuboObj_restrict_eq, cutConstOrdered]
  have hlin : ∀ S : Finset V, (∑ i ∈ S, overlineOrderedWeight W F₁ i * bitVal (z i)) =
      (∑ i ∈ S, W.weights i i * bitVal (z i)) +
        2 * ∑ i ∈ S, (∑ j ∈ F₁, W.edgeWeight i j) * bitVal (z i) := fun S ↦ by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold overlineOrderedWeight; ring
  rw [hlin V₁, hlin V₂]; ring

/-- Sharp repaired additive decoupling of `restrictedMaxOrderedQubo` across `(V₁, V₂, K)`. -/
theorem restrictedMaxOrderedQubo_eq_add_subproblems (W : WeightedSimpleGraph V)
    {V₁ V₂ K F₀ F₁ : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    (hFK : F₀ ∪ F₁ = K) (hF : Disjoint F₀ F₁) :
    restrictedMaxOrderedQubo W F₀ F₁ hF =
      subproblemMaxOrderedQubo W V₁ F₁ + subproblemMaxOrderedQubo W V₂ F₁ +
        cutConstOrdered W F₁ := by
  refine le_antisymm ?_ ?_
  · rw [restrictedMaxOrderedQubo_le_iff]; intro z hz
    rw [orderedQuboObj_eq_subproblems_add_const W hsep hFK hz]
    linarith [subproblemOrderedQuboObj_le_subproblemMaxOrderedQubo W V₁ F₁ (fun i ↦ z i.1),
      subproblemOrderedQuboObj_le_subproblemMaxOrderedQubo W V₂ F₁ (fun i ↦ z i.1)]
  · obtain ⟨u₁, hu₁⟩ := exists_subproblemOrderedQuboObj_eq_max W V₁ F₁
    obtain ⟨u₂, hu₂⟩ := exists_subproblemOrderedQuboObj_eq_max W V₂ F₁
    obtain ⟨hmem, hr1, hr2⟩ := glueBitstring_props hsep hFK hF u₁ u₂
    have hval := orderedQuboObj_eq_subproblems_add_const W hsep hFK hmem
    rw [hr1, hr2, hu₁, hu₂] at hval
    exact hval ▸ orderedQuboObj_le_restrictedMaxOrderedQubo W hF hmem

end CutDecoupling

/-! #### Connected 3-Vertex Path Counterexample for Un-Doubled Ordered-Pair Shift -/

/-- The 3-vertex path simple graph `P₃` on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidability of adjacency in `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- Unit-weight weighted graph on the connected 3-vertex path `P₃`. -/
noncomputable def path3WeightedGraph : WeightedSimpleGraph (Fin 3) :=
  WeightedSimpleGraph.ofSimpleGraph path3Graph

/-- `path3WeightedGraph.graph` is connected. -/
theorem path3WeightedGraph_connected : path3WeightedGraph.graph.Connected := by
  have h1 : ∀ v : Fin 3, path3Graph.Reachable 1 v := fun
    | ⟨0, _⟩ => SimpleGraph.Adj.reachable (by decide : path3Graph.Adj 1 0)
    | ⟨1, _⟩ => .rfl
    | ⟨2, _⟩ => SimpleGraph.Adj.reachable (by decide : path3Graph.Adj 1 2)
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (h1 u).symm.trans (h1 v), ⟨1⟩⟩

/-- `{1}` separates `{0}` and `{2}` in `path3WeightedGraph`. -/
theorem path3WeightedGraph_vertexSeparation :
    VertexSeparation path3WeightedGraph.graph {0} {2} {1} where
  disjoint_V₁_V₂ := by decide
  disjoint_V₁_K := by decide
  disjoint_V₂_K := by decide
  union_eq_univ := by decide
  nonempty_V₁ := ⟨0, by simp⟩
  nonempty_V₂ := ⟨2, by simp⟩
  not_adj u v hu hv := by
    rw [path3WeightedGraph, WeightedSimpleGraph.ofSimpleGraph_graph,
      Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; decide

private lemma maxBitstringVal_singleton_bitVal {V : Type*} (v : V) (a : ℝ) :
    maxBitstringVal (fun u : ({v} : Finset V) → Bool ↦ a * bitVal (u ⟨v, by simp⟩)) = max 0 a := by
  refine le_antisymm (maxBitstringVal_le fun u ↦ ?_) (max_le_iff.mpr ⟨?_, ?_⟩)
  · cases u ⟨v, by simp⟩ <;> simp
  · simpa using le_maxBitstringVal (fun u : ({v} : Finset V) → Bool ↦ a * bitVal (u ⟨v, by simp⟩))
      (fun _ ↦ false)
  · simpa using le_maxBitstringVal (fun u : ({v} : Finset V) → Bool ↦ a * bitVal (u ⟨v, by simp⟩))
      (fun _ ↦ true)

private lemma subproblem_singleton_eq {V : Type*} [DecidableEq V] (W : WeightedSimpleGraph V)
    (v : V) (c : ℝ) (wt : V → ℝ) (u : ({v} : Finset V) → Bool) :
    c * (∑ i : ({v} : Finset V), ∑ j ∈ Finset.univ.erase i,
        W.weights i.1 j.1 * bitVal (u i) * bitVal (u j)) +
      (∑ i : ({v} : Finset V), wt i.1 * bitVal (u i)) = wt v * bitVal (u ⟨v, by simp⟩) := by
  have her : (Finset.univ : Finset ({v} : Finset V)).erase ⟨v, by simp⟩ = ∅ := by
    ext ⟨w, hw⟩; simp [Finset.mem_singleton.mp hw]
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
  change c * (∑ j ∈ (Finset.univ : Finset ({v} : Finset V)).erase ⟨v, by simp⟩, _) +
    wt v * bitVal (u ⟨v, by simp⟩) = _
  rw [her, Finset.sum_empty, mul_zero, zero_add]

/-- Un-doubled subproblem maximum on `S` using `\overline{J}_{ii} = J_{ii} + ∑_{j ∈ F₁} J_{ij}`
with ordered-pair quadratic sum (`\label{eq:sub1}`, `\label{eq:sub2}` verbatim). -/
noncomputable def undoubledOrderedSubproblemMax {V : Type*} [DecidableEq V]
    (W : WeightedSimpleGraph V) (S F₁ : Finset V) : ℝ :=
  maxBitstringVal fun u : S → Bool ↦
    (∑ i : S, ∑ j ∈ Finset.univ.erase i, W.weights i.1 j.1 * bitVal (u i) * bitVal (u j)) +
      ∑ i : S, overlineEdgeWeight W F₁ i.1 * bitVal (u i)

/-- On the connected 3-vertex path `P₃` with `V₁ = {0}`, `V₂ = {2}`, `K = {1}`, `F₀ = ∅`, and
`F₁ = {1}`, `restrictedMaxOrderedQubo` equals `4`, whereas the un-doubled ordered-pair formula in
`\eqref{eq:decomp}` evaluates to `2 ≠ 4`. -/
theorem orderedQubo_decomp_undoubled_counterexample :
    path3WeightedGraph.graph.Connected ∧
      VertexSeparation path3WeightedGraph.graph {0} {2} {1} ∧
      restrictedMaxOrderedQubo path3WeightedGraph ∅ {1} (Finset.disjoint_empty_left _) = 4 ∧
      undoubledOrderedSubproblemMax path3WeightedGraph {0} {1} +
          undoubledOrderedSubproblemMax path3WeightedGraph {2} {1} +
          cutConstOrdered path3WeightedGraph {1} = 2 ∧
      restrictedMaxOrderedQubo path3WeightedGraph ∅ {1} (Finset.disjoint_empty_left _) ≠
        undoubledOrderedSubproblemMax path3WeightedGraph {0} {1} +
          undoubledOrderedSubproblemMax path3WeightedGraph {2} {1} +
          cutConstOrdered path3WeightedGraph {1} := by
  have hsep := path3WeightedGraph_vertexSeparation
  have hFK : (∅ : Finset (Fin 3)) ∪ {1} = {1} := by simp
  have hc : cutConstOrdered path3WeightedGraph {1} = 0 := by
    simp [cutConstOrdered, path3WeightedGraph]
  have hsub : ∀ v : Fin 3, path3Graph.Adj v 1 →
      subproblemMaxOrderedQubo path3WeightedGraph {v} {1} = 2 ∧
        undoubledOrderedSubproblemMax path3WeightedGraph {v} {1} = 1 := by
    intro v hv
    have hov2 : overlineOrderedWeight path3WeightedGraph {1} v = 2 := by
      rw [overlineOrderedWeight, Finset.sum_singleton, path3WeightedGraph,
        WeightedSimpleGraph.ofSimpleGraph_weights_self,
        WeightedSimpleGraph.ofSimpleGraph_edgeWeight]; simp only [hv, ↓reduceIte]; norm_num
    have hov1 : overlineEdgeWeight path3WeightedGraph {1} v = 1 := by
      rw [overlineEdgeWeight, Finset.sum_singleton, path3WeightedGraph,
        WeightedSimpleGraph.ofSimpleGraph_weights_self,
        WeightedSimpleGraph.ofSimpleGraph_edgeWeight]; simp only [hv, ↓reduceIte]; norm_num
    have hfun2 : subproblemOrderedQuboObj path3WeightedGraph {v} {1} =
        fun u ↦ 2 * bitVal (u ⟨v, by simp⟩) := funext fun u ↦ by
      unfold subproblemOrderedQuboObj
      simpa [one_mul, hov2] using subproblem_singleton_eq path3WeightedGraph v 1
        (overlineOrderedWeight path3WeightedGraph {1}) u
    have hfun1 : (fun u : ({v} : Finset (Fin 3)) → Bool ↦
        (∑ i : ({v} : Finset (Fin 3)), ∑ j ∈ Finset.univ.erase i,
          path3WeightedGraph.weights i.1 j.1 * bitVal (u i) * bitVal (u j)) +
        ∑ i : ({v} : Finset (Fin 3)),
          overlineEdgeWeight path3WeightedGraph {1} i.1 * bitVal (u i)) =
        fun u ↦ 1 * bitVal (u ⟨v, by simp⟩) := funext fun u ↦ by
      simpa [one_mul, hov1] using subproblem_singleton_eq path3WeightedGraph v 1
        (overlineEdgeWeight path3WeightedGraph {1}) u
    refine ⟨?_, ?_⟩
    · unfold subproblemMaxOrderedQubo; rw [hfun2, maxBitstringVal_singleton_bitVal]; norm_num
    · unfold undoubledOrderedSubproblemMax; rw [hfun1, maxBitstringVal_singleton_bitVal]; norm_num
  obtain ⟨hm0, hu0⟩ := hsub 0 (by decide)
  obtain ⟨hm2, hu2⟩ := hsub 2 (by decide)
  have hmax : restrictedMaxOrderedQubo path3WeightedGraph ∅ {1}
      (Finset.disjoint_empty_left _) = 4 := by
    rw [restrictedMaxOrderedQubo_eq_add_subproblems path3WeightedGraph hsep hFK, hm0, hm2, hc]
    norm_num
  refine ⟨path3WeightedGraph_connected, hsep, hmax, ?_, ?_⟩ <;> linarith

/-! ### 3. Reduced QUBO Goal and Exact / Relaxed LP Reweighting -/

section Reweighting

variable {V : Type*}

/-- Quadratic QUBO patch objective on cut variables `K`:
`(1 / 2) * ∑_{i} ∑_{j ≠ i} \hat{J}_{ij} s_i s_j + ∑_i \hat{J}_{ii} s_i`. -/
noncomputable def cutPatchEdgeQubo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (JhatK : Matrix ι ι ℝ) (s : ι → Bool) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, JhatK i j * bitVal (s i) * bitVal (s j)) +
    ∑ i : ι, JhatK i i * bitVal (s i)

/-- Definitional unfolding of `cutPatchEdgeQubo`. -/
theorem cutPatchEdgeQubo_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (JhatK : Matrix ι ι ℝ) (s : ι → Bool) :
    cutPatchEdgeQubo JhatK s =
      (1 / 2 : ℝ) *
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, JhatK i j * bitVal (s i) * bitVal (s j)) +
        ∑ i : ι, JhatK i i * bitVal (s i) := rfl

@[simp]
theorem cutPatchEdgeQubo_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Bool) :
    cutPatchEdgeQubo (0 : Matrix ι ι ℝ) s = 0 := by simp [cutPatchEdgeQubo_def]

@[simp]
theorem cutPatchEdgeQubo_const_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (JhatK : Matrix ι ι ℝ) :
    cutPatchEdgeQubo JhatK (fun _ ↦ false) = 0 := by simp [cutPatchEdgeQubo_def]

/-- Target right-hand side `C_{max_s} + c` of `\eqref{eq:soq}` for cut assignment `s : K → Bool`. -/
noncomputable def targetEdgeSubproblem [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₂ K : Finset V) (s : K → Bool) : ℝ :=
  subproblemMaxEdgeQubo W V₂ (cutOneSet K s) + cutConstEdge W (cutOneSet K s)

/-- Reduced weighted graph on `V₁ ∪ K` retaining `W`'s structure and weights incident to `V₁` and
replacing weights inside `K × K` by the symmetrized matrix `JhatK`. -/
noncomputable def reweightedEdgeQuboGraph [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) (JhatK : Matrix K K ℝ) : WeightedSimpleGraph ↥(V₁ ∪ K) where
  graph := {
    Adj u v :=
      u ≠ v ∧
        if hu : u.1 ∈ K then
          if hv : v.1 ∈ K then JhatK ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≠ 0 ∨ JhatK ⟨v.1, hv⟩ ⟨u.1, hu⟩ ≠ 0
          else W.graph.Adj u.1 v.1
        else W.graph.Adj u.1 v.1
    symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
      by_cases hu : u.1 ∈ K <;> by_cases hv : v.1 ∈ K <;>
        simp only [hu, hv, ↓reduceDIte] at h ⊢ <;> exact h.symm⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  weights := Matrix.of fun u v ↦
    if hu : u.1 ∈ K then
      if hv : v.1 ∈ K then (JhatK ⟨u.1, hu⟩ ⟨v.1, hv⟩ + JhatK ⟨v.1, hv⟩ ⟨u.1, hu⟩) / 2
      else W.weights u.1 v.1
    else W.weights u.1 v.1
  isSymm := Matrix.IsSymm.ext fun u v ↦ by
    dsimp only [Matrix.of_apply]
    by_cases hu : u.1 ∈ K <;> by_cases hv : v.1 ∈ K <;> simp [hu, hv, add_comm, W.weights_symm]
  eq_zero_of_not_adj u v hne hnadj := by
    dsimp only [Matrix.of_apply]
    by_cases hu : u.1 ∈ K
    · by_cases hv : v.1 ∈ K
      · have hn' : ¬ (JhatK ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≠ 0 ∨ JhatK ⟨v.1, hv⟩ ⟨u.1, hu⟩ ≠ 0) :=
          fun h ↦ hnadj ⟨hne, by simp [hu, hv, h]⟩
        push Not at hn'; simp only [hu, hv, ↓reduceDIte, hn'.1, hn'.2]; ring
      · have hn' : ¬ W.graph.Adj u.1 v.1 := fun h ↦ hnadj ⟨hne, by simp [hu, hv, h]⟩
        simp only [hu, hv, ↓reduceDIte]; exact W.eq_zero_of_not_adj (Subtype.coe_ne_coe.mpr hne) hn'
    · have hn' : ¬ W.graph.Adj u.1 v.1 := fun h ↦ hnadj ⟨hne, by simp [hu, h]⟩
      simp only [hu, ↓reduceDIte]; exact W.eq_zero_of_not_adj (Subtype.coe_ne_coe.mpr hne) hn'

private noncomputable def reweightedEntry [DecidableEq V] (W : WeightedSimpleGraph V)
    (K : Finset V) (JhatK : Matrix K K ℝ) (x y : V) : ℝ :=
  if hx : x ∈ K then
    if hy : y ∈ K then (JhatK ⟨x, hx⟩ ⟨y, hy⟩ + JhatK ⟨y, hy⟩ ⟨x, hx⟩) / 2 else W.weights x y
  else W.weights x y

private lemma reweightedEdgeQuboGraph_weights_eq [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) (JhatK : Matrix K K ℝ) (u v : ↥(V₁ ∪ K)) :
    (reweightedEdgeQuboGraph W V₁ K JhatK).weights u v = reweightedEntry W K JhatK u.1 v.1 := rfl

/-- For symmetric `JhatK`, the `K × K` weights of `reweightedEdgeQuboGraph` equal `JhatK`. -/
theorem reweightedEdgeQuboGraph_weights_of_mem_K [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) {JhatK : Matrix K K ℝ} (hJ : JhatK.IsSymm)
    {u v : ↥(V₁ ∪ K)} (hu : u.1 ∈ K) (hv : v.1 ∈ K) :
    (reweightedEdgeQuboGraph W V₁ K JhatK).weights u v = JhatK ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  rw [reweightedEdgeQuboGraph_weights_eq]; dsimp only [reweightedEntry]
  simp only [hu, hv, ↓reduceDIte, hJ.apply ⟨u.1, hu⟩ ⟨v.1, hv⟩]; ring

private lemma edgeQuboObj_reweightedEdgeQuboGraph [DecidableEq V] (W : WeightedSimpleGraph V)
    {V₁ K : Finset V} (h1K : Disjoint V₁ K) (JhatK : Matrix K K ℝ) (z' : ↥(V₁ ∪ K) → Bool) :
    edgeQuboObj (reweightedEdgeQuboGraph W V₁ K JhatK) z' =
      subproblemEdgeQuboObj W V₁
          (cutOneSet K (fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩))
          (fun i ↦ z' ⟨i.1, Finset.mem_union_left K i.2⟩) +
        cutPatchEdgeQubo JhatK (fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩) := by
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  let z0 : V → Bool := fun x ↦ if hx : x ∈ V₁ ∪ K then z' ⟨x, hx⟩ else false
  have hz0_u : ∀ u : ↥(V₁ ∪ K), z0 u.1 = z' u := fun ⟨x, hx⟩ ↦ by simp only [z0, hx, ↓reduceDIte]
  have hz0_V1 : (fun i : V₁ ↦ z0 i.1) = (fun i : V₁ ↦ z' ⟨i.1, Finset.mem_union_left K i.2⟩) := by
    ext i; exact hz0_u ⟨i.1, Finset.mem_union_left K i.2⟩
  change edgeQuboObj (reweightedEdgeQuboGraph W V₁ K JhatK) z' =
    subproblemEdgeQuboObj W V₁ (cutOneSet K s) (fun i ↦ z' ⟨i.1, Finset.mem_union_left K i.2⟩) +
      cutPatchEdgeQubo JhatK s
  rw [← hz0_V1, subproblemEdgeQuboObj_restrict_eq, edgeQuboObj_def]
  let ewt : V → V → ℝ := fun x y ↦ if x = y then 0 else reweightedEntry W K JhatK x y
  have hquad_u :
      (∑ i : ↥(V₁ ∪ K), ∑ j ∈ Finset.univ.erase i,
        (reweightedEdgeQuboGraph W V₁ K JhatK).weights i j * bitVal (z' i) * bitVal (z' j)) =
      ∑ x ∈ V₁ ∪ K, ∑ y ∈ V₁ ∪ K, ewt x y * bitVal (z0 x) * bitVal (z0 y) := by
    have h1 : (∑ i : ↥(V₁ ∪ K), ∑ j ∈ Finset.univ.erase i,
        (reweightedEdgeQuboGraph W V₁ K JhatK).weights i j * bitVal (z' i) * bitVal (z' j)) =
        ∑ i : ↥(V₁ ∪ K), ∑ j : ↥(V₁ ∪ K), ewt i.1 j.1 * bitVal (z0 i.1) * bitVal (z0 j.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : ↥(V₁ ∪ K) ↦ ewt i.1 j.1 * bitVal (z0 i.1) * bitVal (z0 j.1)) (Finset.mem_univ i)]
      have hdiag : ewt i.1 i.1 = 0 := by simp [ewt]
      rw [hdiag, zero_mul, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hj).symm
      rw [reweightedEdgeQuboGraph_weights_eq]; simp only [ewt, hne, ↓reduceIte, hz0_u]
    rw [h1, Finset.univ_eq_attach, ← Finset.sum_attach (V₁ ∪ K)]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_attach (V₁ ∪ K) (fun y ↦ ewt i.1 y * bitVal (z0 i.1) * bitVal (z0 y))
  have hlin_u :
      (∑ i : ↥(V₁ ∪ K), (reweightedEdgeQuboGraph W V₁ K JhatK).weights i i * bitVal (z' i)) =
      (∑ x ∈ V₁, W.weights x x * bitVal (z0 x)) + ∑ k : K, JhatK k k * bitVal (s k) := by
    have h1 : (∑ i : ↥(V₁ ∪ K),
        (reweightedEdgeQuboGraph W V₁ K JhatK).weights i i * bitVal (z' i)) =
        ∑ x ∈ V₁ ∪ K, reweightedEntry W K JhatK x x * bitVal (z0 x) := by
      have hc : ∀ i : ↥(V₁ ∪ K),
          (reweightedEdgeQuboGraph W V₁ K JhatK).weights i i * bitVal (z' i) =
            reweightedEntry W K JhatK i.1 i.1 * bitVal (z0 i.1) := fun i ↦ by
        rw [reweightedEdgeQuboGraph_weights_eq, hz0_u]
      simp_rw [hc, Finset.univ_eq_attach]
      exact Finset.sum_attach (V₁ ∪ K) (fun x ↦ reweightedEntry W K JhatK x x * bitVal (z0 x))
    rw [h1, Finset.sum_union h1K]; congr 1
    · exact Finset.sum_congr rfl fun x hx ↦ by
        simp [reweightedEntry, Finset.disjoint_left.mp h1K hx]
    · rw [Finset.univ_eq_attach, ← Finset.sum_attach K]
      refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
      rw [hz0_u ⟨x, Finset.mem_union_right V₁ hx⟩]
      dsimp only [reweightedEntry]; simp only [hx, ↓reduceDIte]; ring
  rw [hquad_u, hlin_u]
  simp_rw [fun x ↦ Finset.sum_union h1K (f := fun y ↦ ewt x y * bitVal (z0 x) * bitVal (z0 y))]
  rw [Finset.sum_union h1K]; simp_rw [Finset.sum_add_distrib]
  have h11 : (∑ x ∈ V₁, ∑ y ∈ V₁, ewt x y * bitVal (z0 x) * bitVal (z0 y)) =
      ∑ x ∈ V₁, ∑ y ∈ V₁.erase x, W.weights x y * bitVal (z0 x) * bitVal (z0 y) := by
    rw [sum_erase_eq_sum_edgeWeight]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [W.edgeWeight_def]; simp [ewt, reweightedEntry, Finset.disjoint_left.mp h1K hx]
  have h1K_sum : (∑ x ∈ V₁, ∑ y ∈ K, ewt x y * bitVal (z0 x) * bitVal (z0 y)) =
      ∑ x ∈ V₁, (∑ y ∈ cutOneSet K s, W.edgeWeight x y) * bitVal (z0 x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxK : x ∉ K := Finset.disjoint_left.mp h1K hx
    have hewt : ∀ y ∈ K, ewt x y = W.edgeWeight x y := fun y _ ↦ by
      rw [W.edgeWeight_def]; simp [ewt, reweightedEntry, hxK]
    conv_lhs => rw [← cutZeroSet_union_cutOneSet K s]
    rw [Finset.sum_union (disjoint_cutZeroSet_cutOneSet K s)]
    have h0 : (∑ y ∈ cutZeroSet K s, ewt x y * bitVal (z0 x) * bitVal (z0 y)) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨hyK, hsy⟩ := mem_cutZeroSet.mp hy
        rw [(hz0_u ⟨y, Finset.mem_union_right V₁ hyK⟩).trans hsy, bitVal_false, mul_zero]
    rw [h0, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨hyK, hsy⟩ := mem_cutOneSet.mp hy
    rw [hewt y hyK, (hz0_u ⟨y, Finset.mem_union_right V₁ hyK⟩).trans hsy, bitVal_true, mul_one]
  have hK1_sum : (∑ x ∈ K, ∑ y ∈ V₁, ewt x y * bitVal (z0 x) * bitVal (z0 y)) =
      ∑ x ∈ V₁, ∑ y ∈ K, ewt x y * bitVal (z0 x) * bitVal (z0 y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hxK : x ∉ K := Finset.disjoint_left.mp h1K hx
    dsimp only [ewt, reweightedEntry]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, hxK, hy, ↓reduceIte, ↓reduceDIte, W.weights_symm y x]; ring
  have hKK_sum : (1 / 2 : ℝ) * (∑ x ∈ K, ∑ y ∈ K, ewt x y * bitVal (z0 x) * bitVal (z0 y)) =
      (1 / 2 : ℝ) *
        (∑ i : K, ∑ j ∈ Finset.univ.erase i, JhatK i j * bitVal (s i) * bitVal (s j)) := by
    congr 1; rw [← Finset.sum_attach K]
    have hatt : (∑ i ∈ K.attach, ∑ y ∈ K, ewt i.1 y * bitVal (z0 i.1) * bitVal (z0 y)) =
        ∑ i : K, ∑ j : K,
          (if i = j then 0 else (JhatK i j + JhatK j i) / 2) * bitVal (s i) * bitVal (s j) := by
      rw [Finset.univ_eq_attach]; refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
      rw [← Finset.sum_attach K]; refine Finset.sum_congr rfl fun ⟨y, hy⟩ _ ↦ ?_
      rw [hz0_u ⟨x, Finset.mem_union_right V₁ hx⟩, hz0_u ⟨y, Finset.mem_union_right V₁ hy⟩]
      by_cases hxy : x = y
      · subst hxy; simp [ewt]
      · have hij : (⟨x, hx⟩ : K) ≠ ⟨y, hy⟩ := fun h ↦ hxy (Subtype.mk.inj h)
        simp [ewt, reweightedEntry, hxy, hij, hx, hy, s]
    rw [hatt]
    have hsplitJ : ∀ i j : K,
        (if i = j then 0 else (JhatK i j + JhatK j i) / 2) * bitVal (s i) * bitVal (s j) =
          (1 / 2 : ℝ) * ((if i = j then 0 else JhatK i j) * bitVal (s i) * bitVal (s j)) +
          (1 / 2 : ℝ) * ((if i = j then 0 else JhatK j i) * bitVal (s i) * bitVal (s j)) := by
      intro i j; split_ifs <;> ring
    simp_rw [hsplitJ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap :
        (∑ i : K, ∑ j : K, (if i = j then 0 else JhatK j i) * bitVal (s i) * bitVal (s j)) =
          ∑ i : K, ∑ j : K, (if i = j then 0 else JhatK i j) * bitVal (s i) * bitVal (s j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
    have her :
        (∑ i : K, ∑ j : K, (if i = j then 0 else JhatK i j) * bitVal (s i) * bitVal (s j)) =
          ∑ i : K, ∑ j ∈ Finset.univ.erase i, JhatK i j * bitVal (s i) * bitVal (s j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
    rw [hswap, her]; ring
  have hlin_ov : (∑ x ∈ V₁, overlineEdgeWeight W (cutOneSet K s) x * bitVal (z0 x)) =
      (∑ x ∈ V₁, W.weights x x * bitVal (z0 x)) +
        ∑ x ∈ V₁, (∑ y ∈ cutOneSet K s, W.edgeWeight x y) * bitVal (z0 x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by unfold overlineEdgeWeight; ring
  rw [h11, hK1_sum, h1K_sum, hlin_ov, cutPatchEdgeQubo_def]; linarith [hKK_sum]

/-- Finite set of full bitstrings `z : V → Bool` extending `z' : ↥(V₁ ∪ K) → Bool`. -/
def extensionBitstrings [Fintype V] [DecidableEq V] (V₁ K : Finset V)
    (z' : ↥(V₁ ∪ K) → Bool) : Finset (V → Bool) :=
  Finset.univ.filter fun z ↦ ∀ u : ↥(V₁ ∪ K), z u.1 = z' u

/-- Every partial bitstring on `V₁ ∪ K` admits at least one full extension to `V`. -/
theorem extensionBitstrings_nonempty [Fintype V] [DecidableEq V] (V₁ K : Finset V)
    (z' : ↥(V₁ ∪ K) → Bool) : (extensionBitstrings V₁ K z').Nonempty := by
  refine ⟨fun v ↦ if hv : v ∈ V₁ ∪ K then z' ⟨v, hv⟩ else false, ?_⟩
  rw [extensionBitstrings, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun ⟨v, hv⟩ ↦ by simp [hv]⟩

/-- Maximum of `edgeQuboObj W z` over all full bitstrings `z : V → Bool` agreeing with `z'` on
`V₁ ∪ K`. -/
noncomputable def maxExtensionEdgeQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (V₁ K : Finset V) (z' : ↥(V₁ ∪ K) → Bool) : ℝ :=
  by
    classical
    exact ((extensionBitstrings V₁ K z').image (edgeQuboObj W)).max'
      ((extensionBitstrings_nonempty V₁ K z').image _)

private lemma maxExtensionEdgeQubo_eq_subproblem_add_target [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K) (z' : ↥(V₁ ∪ K) → Bool) :
    maxExtensionEdgeQubo W V₁ K z' =
      subproblemEdgeQuboObj W V₁
          (cutOneSet K (fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩))
          (fun i ↦ z' ⟨i.1, Finset.mem_union_left K i.2⟩) +
        targetEdgeSubproblem W V₂ K (fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩) := by
  classical
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  let u₁ : V₁ → Bool := fun i ↦ z' ⟨i.1, Finset.mem_union_left K i.2⟩
  have hFK := cutZeroSet_union_cutOneSet K s
  have hF := disjoint_cutZeroSet_cutOneSet K s
  have hdef : maxExtensionEdgeQubo W V₁ K z' =
      ((extensionBitstrings V₁ K z').image (edgeQuboObj W)).max'
        ((extensionBitstrings_nonempty V₁ K z').image (edgeQuboObj W)) := by
    unfold maxExtensionEdgeQubo; congr!
  rw [hdef]; refine le_antisymm ?_ ?_
  · rw [Finset.max'_le_iff]; intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hz_ext : ∀ u : ↥(V₁ ∪ K), z u.1 = z' u := (Finset.mem_filter.mp hz).2
    have hmem : z ∈ restrictedBitstrings (cutZeroSet K s) (cutOneSet K s) :=
      mem_restrictedBitstrings_cutSets.mpr fun k ↦ hz_ext ⟨k.1, Finset.mem_union_right V₁ k.2⟩
    have hz1 : (fun i : V₁ ↦ z i.1) = u₁ := by
      ext i; exact hz_ext ⟨i.1, Finset.mem_union_left K i.2⟩
    rw [edgeQuboObj_eq_subproblems_add_const W hsep hFK hmem, hz1]; unfold targetEdgeSubproblem
    linarith [subproblemEdgeQuboObj_le_subproblemMaxEdgeQubo W V₂ (cutOneSet K s) (fun i ↦ z i.1)]
  · obtain ⟨u₂, hu₂⟩ := exists_subproblemEdgeQuboObj_eq_max W V₂ (cutOneSet K s)
    obtain ⟨hmem, hr1, hr2⟩ := glueBitstring_props hsep hFK hF u₁ u₂
    let z := glueBitstring (F₁ := cutOneSet K s) u₁ u₂
    have hz_ext : z ∈ extensionBitstrings V₁ K z' := by
      rw [extensionBitstrings, Finset.mem_filter]
      refine ⟨Finset.mem_univ z, fun ⟨v, hv⟩ ↦ ?_⟩
      rcases Finset.mem_union.mp hv with hv1 | hvK
      · exact congr_fun hr1 ⟨v, hv1⟩
      · exact mem_restrictedBitstrings_cutSets.mp hmem ⟨v, hvK⟩
    have hval := edgeQuboObj_eq_subproblems_add_const W hsep hFK hmem
    rw [hr1, hr2, hu₂] at hval
    have htarget : subproblemEdgeQuboObj W V₁ (cutOneSet K s) u₁ +
        targetEdgeSubproblem W V₂ K s = edgeQuboObj W z := by
      unfold targetEdgeSubproblem; linarith
    exact htarget ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz_ext)

private lemma max_maxExtensionEdgeQubo_eq [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₁ K : Finset V) (z : V → Bool) :
    edgeQuboObj W z ≤ maxExtensionEdgeQubo W V₁ K (fun u ↦ z u.1) := by
  unfold maxExtensionEdgeQubo
  refine Finset.le_max' _ _ (Finset.mem_image_of_mem _ ?_); simp [extensionBitstrings]

private lemma maxExtensionEdgeQubo_le_maxEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (V₁ K : Finset V) (z' : ↥(V₁ ∪ K) → Bool) :
    maxExtensionEdgeQubo W V₁ K z' ≤ maxEdgeQubo W := by
  classical
  have hdef : maxExtensionEdgeQubo W V₁ K z' =
      ((extensionBitstrings V₁ K z').image (edgeQuboObj W)).max'
        ((extensionBitstrings_nonempty V₁ K z').image (edgeQuboObj W)) := by
    unfold maxExtensionEdgeQubo; congr!
  rw [hdef, Finset.max'_le_iff]; intro y hy
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
  exact edgeQuboObj_le_maxEdgeQubo W z

/-- Exact pointwise envelope of `reweightedEdgeQuboGraph`: when `\eqref{eq:soq}` holds, for every
reduced bitstring `z' : ↥(V₁ ∪ K) → Bool`, `edgeQuboObj G' z' + chat` equals the maximum of
`edgeQuboObj W z` over all extensions `z` of `z'`. -/
theorem exact_reweighting_edgeQuboObj [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    {V₁ V₂ K : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    {JhatK : Matrix K K ℝ} {chat : ℝ}
    (hsoq : ∀ s : K → Bool, cutPatchEdgeQubo JhatK s + chat = targetEdgeSubproblem W V₂ K s)
    (z' : ↥(V₁ ∪ K) → Bool) :
    edgeQuboObj (reweightedEdgeQuboGraph W V₁ K JhatK) z' + chat =
      maxExtensionEdgeQubo W V₁ K z' := by
  rw [edgeQuboObj_reweightedEdgeQuboGraph W hsep.disjoint_V₁_K JhatK z',
    maxExtensionEdgeQubo_eq_subproblem_add_target W hsep z', add_assoc, hsoq]

/-- Exact global value preservation: when `\eqref{eq:soq}` holds, `maxEdgeQubo W` equals
`maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) + chat`. -/
theorem exact_reweighting_maxEdgeQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    {V₁ V₂ K : Finset V} (hsep : VertexSeparation W.graph V₁ V₂ K)
    {JhatK : Matrix K K ℝ} {chat : ℝ}
    (hsoq : ∀ s : K → Bool, cutPatchEdgeQubo JhatK s + chat = targetEdgeSubproblem W V₂ K s) :
    maxEdgeQubo W = maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) + chat := by
  refine le_antisymm ?_ ?_
  · rw [maxEdgeQubo_le_iff]; intro z
    calc edgeQuboObj W z
        ≤ maxExtensionEdgeQubo W V₁ K (fun u ↦ z u.1) := max_maxExtensionEdgeQubo_eq W V₁ K z
      _ = edgeQuboObj (reweightedEdgeQuboGraph W V₁ K JhatK) (fun u ↦ z u.1) + chat :=
          (exact_reweighting_edgeQuboObj W hsep hsoq _).symm
      _ ≤ maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) + chat := by
          linarith [edgeQuboObj_le_maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK)
            (fun u ↦ z u.1)]
  · obtain ⟨z', hz'⟩ := exists_edgeQuboObj_eq_maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK)
    calc maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) + chat
        = edgeQuboObj (reweightedEdgeQuboGraph W V₁ K JhatK) z' + chat := by rw [hz']
      _ = maxExtensionEdgeQubo W V₁ K z' := exact_reweighting_edgeQuboObj W hsep hsoq z'
      _ ≤ maxEdgeQubo W := maxExtensionEdgeQubo_le_maxEdgeQubo W V₁ K z'

/-- Nonnegative-slack approximate QUBO reweighting relation `\eqref{eq:soq_approx}`: `JhatK` is
symmetric, `err` is pointwise nonnegative, and `cutPatchEdgeQubo JhatK s + chat + err s = target s`
for every `s : ι → Bool`. -/
structure IsApproxQuboReweighting {ι : Type*} [Fintype ι] [DecidableEq ι]
    (target : (ι → Bool) → ℝ) (JhatK : Matrix ι ι ℝ) (chat : ℝ)
    (err : (ι → Bool) → ℝ) : Prop where
  /-- Symmetry of the cut-patch QUBO matrix `JhatK`. -/
  isSymm : JhatK.IsSymm
  /-- Pointwise nonnegativity of the error vector `e_s ≥ 0`. -/
  err_nonneg : ∀ s : ι → Bool, 0 ≤ err s
  /-- Slack equation `cutPatchEdgeQubo JhatK s + chat + err s = target s`. -/
  eq_target : ∀ s : ι → Bool, cutPatchEdgeQubo JhatK s + chat + err s = target s

/-- Unconditional feasibility of `\eqref{eq:soq_approx}` for nonnegative targets with `JhatK = 0`,
`chat = 0`, and `err = target` (line 468). -/
theorem isApproxQuboReweighting_zero_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {target : (ι → Bool) → ℝ} (ht : ∀ s, 0 ≤ target s) :
    IsApproxQuboReweighting target 0 0 target where
  isSymm := Matrix.isSymm_zero
  err_nonneg := ht
  eq_target s := by simp

/-- Minimum value of a real function `target : (ι → Bool) → ℝ` over all bitstrings. -/
noncomputable def minBitstringVal {ι : Type*} [Fintype ι] (target : (ι → Bool) → ℝ) : ℝ :=
  by classical exact (Finset.univ.image target).min' (Finset.univ_nonempty.image target)

/-- `minBitstringVal target` bounds every value `target s` from below. -/
theorem minBitstringVal_le {ι : Type*} [Fintype ι] (target : (ι → Bool) → ℝ) (s : ι → Bool) :
    minBitstringVal target ≤ target s := by
  classical
  unfold minBitstringVal
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))

/-- Unconditional feasibility of `\eqref{eq:soq_approx}` for arbitrary real `target` via
`JhatK = 0`, `chat = minBitstringVal target`, and `err s = target s - minBitstringVal target`. -/
theorem isApproxQuboReweighting_const_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (target : (ι → Bool) → ℝ) :
    IsApproxQuboReweighting target 0 (minBitstringVal target)
      (fun s ↦ target s - minBitstringVal target) where
  isSymm := Matrix.isSymm_zero
  err_nonneg s := sub_nonneg.mpr (minBitstringVal_le target s)
  eq_target s := by simp

/-- Upper-bound guarantee for nonnegative-slack LP reweighting (Section III.A, lines 502–503):
whenever `IsApproxQuboReweighting` holds, the reduced QUBO value plus `chat` never exceeds
`maxEdgeQubo W`. -/
theorem approx_reweighting_maxEdgeQubo_le [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K)
    {JhatK : Matrix K K ℝ} {chat : ℝ} {err : (K → Bool) → ℝ}
    (happrox : IsApproxQuboReweighting (targetEdgeSubproblem W V₂ K) JhatK chat err) :
    maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) + chat ≤ maxEdgeQubo W := by
  obtain ⟨z', hz'⟩ := exists_edgeQuboObj_eq_maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK)
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  have h1 := edgeQuboObj_reweightedEdgeQuboGraph W hsep.disjoint_V₁_K JhatK z'
  have h2 := maxExtensionEdgeQubo_eq_subproblem_add_target W hsep z'
  linarith [happrox.eq_target s, happrox.err_nonneg s,
    maxExtensionEdgeQubo_le_maxEdgeQubo W V₁ K z']

/-- Lower-bound error guarantee for nonnegative-slack LP reweighting: `maxEdgeQubo W` minus the
worst-case slack `maxBitstringVal err` is at most the reduced QUBO value plus `chat`. -/
theorem maxEdgeQubo_sub_max_err_le_approx_reweighting [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K)
    {JhatK : Matrix K K ℝ} {chat : ℝ} {err : (K → Bool) → ℝ}
    (happrox : IsApproxQuboReweighting (targetEdgeSubproblem W V₂ K) JhatK chat err) :
    maxEdgeQubo W - maxBitstringVal err ≤
      maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) + chat := by
  obtain ⟨z, hz⟩ := exists_edgeQuboObj_eq_maxEdgeQubo W
  let z' : ↥(V₁ ∪ K) → Bool := fun u ↦ z u.1
  let s : K → Bool := fun k ↦ z' ⟨k.1, Finset.mem_union_right V₁ k.2⟩
  have h0 : maxEdgeQubo W ≤ maxExtensionEdgeQubo W V₁ K z' :=
    hz ▸ max_maxExtensionEdgeQubo_eq W V₁ K z
  have h1 := edgeQuboObj_reweightedEdgeQuboGraph W hsep.disjoint_V₁_K JhatK z'
  have h2 := maxExtensionEdgeQubo_eq_subproblem_add_target W hsep z'
  linarith [happrox.eq_target s, le_maxBitstringVal err s,
    edgeQuboObj_le_maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) z']

/-- `ℓ₁`-slack error bound justifying minimizing `∑ s, err s` in `\eqref{eq:soq_approx}`
(line 468): `maxEdgeQubo W - ∑ s, err s ≤ maxEdgeQubo G' + chat ≤ maxEdgeQubo W`. -/
theorem maxEdgeQubo_sub_sum_err_le_approx_reweighting [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {V₁ V₂ K : Finset V}
    (hsep : VertexSeparation W.graph V₁ V₂ K)
    {JhatK : Matrix K K ℝ} {chat : ℝ} {err : (K → Bool) → ℝ}
    (happrox : IsApproxQuboReweighting (targetEdgeSubproblem W V₂ K) JhatK chat err) :
    maxEdgeQubo W - (∑ s : K → Bool, err s) ≤
      maxEdgeQubo (reweightedEdgeQuboGraph W V₁ K JhatK) + chat := by
  have hmax : maxBitstringVal err ≤ ∑ s : K → Bool, err s :=
    maxBitstringVal_le fun s ↦ Finset.single_le_sum (fun t _ ↦ happrox.err_nonneg t) (mem_univ s)
  linarith [maxEdgeQubo_sub_max_err_le_approx_reweighting W hsep happrox]

end Reweighting

/-! ### 4. Exact Solvability of General QUBO Reweighting (`|K| ≤ 2` and `|K| = 3` Möbius) -/

section Solvability

private lemma sum_erase_eq_sum_ite {γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : Matrix γ γ ℝ) (t : γ → Bool) :
    (∑ i : γ, ∑ j ∈ Finset.univ.erase i, M i j * bitVal (t i) * bitVal (t j)) =
      ∑ i : γ, ∑ j : γ, (if i = j then 0 else M i j) * bitVal (t i) * bitVal (t j) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]

private lemma cutPatchEdgeQubo_submatrix {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (J : Matrix β β ℝ) (s : α → Bool) :
    cutPatchEdgeQubo (J.submatrix e e) s = cutPatchEdgeQubo J (s ∘ e.symm) := by
  rw [cutPatchEdgeQubo_def, cutPatchEdgeQubo_def,
    sum_erase_eq_sum_ite (J.submatrix e e) s, sum_erase_eq_sum_ite J (s ∘ e.symm)]
  congr 1
  · congr 1
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (e.sum_comp fun b ↦ ∑ c : β,
        (if b = c then 0 else J b c) * bitVal (s (e.symm b)) * bitVal (s (e.symm c)))
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (e.sum_comp fun c ↦
        (if e i = c then 0 else J (e i) c) * bitVal (s (e.symm (e i))) * bitVal (s (e.symm c)))
    simp [e.injective.eq_iff]
  · exact (Finset.sum_congr rfl fun i _ ↦ by simp).trans
      (e.sum_comp fun b ↦ J b b * bitVal (s (e.symm b)))

private lemma existsUnique_qubo_reweighting_of_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    (hβ : ∀ g : (β → Bool) → ℝ,
      ∃! p : Matrix β β ℝ × ℝ, p.1.IsSymm ∧ ∀ t, cutPatchEdgeQubo p.1 t + p.2 = g t)
    (target : (α → Bool) → ℝ) :
    ∃! p : Matrix α α ℝ × ℝ, p.1.IsSymm ∧ ∀ s, cutPatchEdgeQubo p.1 s + p.2 = target s := by
  obtain ⟨⟨J, c⟩, ⟨hJ, hsol⟩, huniq⟩ := hβ (fun t ↦ target (t ∘ e))
  refine ⟨⟨J.submatrix e e, c⟩, ⟨hJ.submatrix e, fun s ↦ ?_⟩, fun ⟨J', c'⟩ ⟨hJ', hsol'⟩ ↦ ?_⟩
  · rw [cutPatchEdgeQubo_submatrix, hsol]; congr 1; ext a; simp
  · have heq := huniq ⟨J'.submatrix e.symm e.symm, c'⟩ ⟨hJ'.submatrix e.symm, fun t ↦ by
      rw [cutPatchEdgeQubo_submatrix]; simpa [Function.comp_def] using hsol' (t ∘ e)⟩
    refine Prod.ext ?_ (Prod.mk.inj heq).2
    ext i j; simpa using congr_fun (congr_fun (Prod.mk.inj heq).1 (e i)) (e j)

private lemma existsUnique_qubo_reweighting_fin0 (f : (Fin 0 → Bool) → ℝ) :
    ∃! p : Matrix (Fin 0) (Fin 0) ℝ × ℝ,
      p.1.IsSymm ∧ ∀ s, cutPatchEdgeQubo p.1 s + p.2 = f s := by
  refine ⟨⟨0, f finZeroElim⟩, ⟨Matrix.isSymm_zero, fun s ↦ ?_⟩, fun ⟨J, c⟩ ⟨_, h⟩ ↦ ?_⟩
  · rw [cutPatchEdgeQubo_zero, zero_add, Subsingleton.elim s finZeroElim]
  · refine Prod.ext (Matrix.ext fun i ↦ Fin.elim0 i) ?_
    have h0 := h finZeroElim
    have hc0 : cutPatchEdgeQubo J finZeroElim = 0 := by simp [cutPatchEdgeQubo_def]
    linarith

private lemma existsUnique_qubo_reweighting_fin1 (f : (Fin 1 → Bool) → ℝ) :
    ∃! p : Matrix (Fin 1) (Fin 1) ℝ × ℝ,
      p.1.IsSymm ∧ ∀ s, cutPatchEdgeQubo p.1 s + p.2 = f s := by
  let s0 : Fin 1 → Bool := fun _ ↦ false
  let s1 : Fin 1 → Bool := fun _ ↦ true
  have hval : ∀ (J : Matrix (Fin 1) (Fin 1) ℝ) (s : Fin 1 → Bool),
      cutPatchEdgeQubo J s = J 0 0 * bitVal (s 0) := by
    intro J s
    have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    rw [cutPatchEdgeQubo_def, Fin.sum_univ_one, Fin.sum_univ_one, her, Finset.sum_empty]; ring
  let J0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ f s1 - f s0
  refine ⟨⟨J0, f s0⟩, ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun s ↦ ?_⟩, fun ⟨J, c⟩ ⟨_, h⟩ ↦ ?_⟩
  · rw [hval]
    cases hs : s 0
    · have heq : s = s0 := by ext i; rw [Fin.eq_zero i]; exact hs
      simp [heq, s0]
    · have heq : s = s1 := by ext i; rw [Fin.eq_zero i]; exact hs
      simp [heq, J0, s1]
  · have h0 := h s0; rw [hval] at h0; simp only [s0, bitVal_false, mul_zero, zero_add] at h0
    have h1 := h s1; rw [hval] at h1; simp only [s1, bitVal_true, mul_one] at h1
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) h0
    rw [Fin.eq_zero i, Fin.eq_zero j]; dsimp only [J0, Matrix.of_apply]; linarith

private lemma cutPatchEdgeQubo_fin2_of_isSymm {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.IsSymm)
    (s : Fin 2 → Bool) :
    cutPatchEdgeQubo J s =
      J 0 1 * bitVal (s 0) * bitVal (s 1) + J 0 0 * bitVal (s 0) + J 1 1 * bitVal (s 1) := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [cutPatchEdgeQubo_def, Fin.sum_univ_two, Fin.sum_univ_two, he0, he1,
    Finset.sum_singleton, Finset.sum_singleton, hJ.apply 0 1]; ring

private lemma existsUnique_qubo_reweighting_fin2 (f : (Fin 2 → Bool) → ℝ) :
    ∃! p : Matrix (Fin 2) (Fin 2) ℝ × ℝ,
      p.1.IsSymm ∧ ∀ s, cutPatchEdgeQubo p.1 s + p.2 = f s := by
  let c0 := f ![false, false]
  let d0 := f ![true, false] - c0
  let d1 := f ![false, true] - c0
  let q01 := f ![true, true] - f ![true, false] - f ![false, true] + c0
  let J0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then d0 else if i = 1 ∧ j = 1 then d1 else q01
  have hJ0 : J0.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨J0, c0⟩, ⟨hJ0, fun s ↦ ?_⟩, fun ⟨J, c⟩ ⟨hJ, h⟩ ↦ ?_⟩
  · have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
    rw [hs, cutPatchEdgeQubo_fin2_of_isSymm hJ0]
    cases s 0 <;> cases s 1 <;> simp [J0, c0, d0, d1, q01]; ring
  · have h00 := h ![false, false]; rw [cutPatchEdgeQubo_fin2_of_isSymm hJ] at h00
    have h10 := h ![true, false]; rw [cutPatchEdgeQubo_fin2_of_isSymm hJ] at h10
    have h01 := h ![false, true]; rw [cutPatchEdgeQubo_fin2_of_isSymm hJ] at h01
    have h11 := h ![true, true]; rw [cutPatchEdgeQubo_fin2_of_isSymm hJ] at h11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, bitVal_false,
      bitVal_true] at h00 h10 h01 h11
    have hc : c = c0 := by linarith
    have hd0 : J 0 0 = d0 := by linarith
    have hd1 : J 1 1 = d1 := by linarith
    have hq01 : J 0 1 = q01 := by linarith
    have hq10 : J 1 0 = q01 := (hJ.apply 0 1).trans hq01
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) hc
    fin_cases i <;> fin_cases j <;> simp [J0, hd0, hd1, hq01, hq10]

/-- Unique solvability of the general QUBO reweighting system `\eqref{eq:soq}` whenever
`K.card ≤ 2`: for every `target : (K → Bool) → ℝ`, there exists a unique pair `(JhatK, chat)`
with `JhatK.IsSymm` solving `cutPatchEdgeQubo JhatK s + chat = target s` for all `s`. -/
theorem existsUnique_qubo_reweighting_of_card_le_two {V : Type*} [DecidableEq V]
    {K : Finset V} (hK : K.card ≤ 2) (target : (K → Bool) → ℝ) :
    ∃! p : Matrix K K ℝ × ℝ,
      p.1.IsSymm ∧ ∀ s : K → Bool, cutPatchEdgeQubo p.1 s + p.2 = target s := by
  have hc : Fintype.card K = K.card := Fintype.card_coe K
  rcases (by omega : K.card = 0 ∨ K.card = 1 ∨ K.card = 2) with h0 | h1 | h2
  · exact existsUnique_qubo_reweighting_of_equiv (Fintype.equivFinOfCardEq (hc.trans h0))
      existsUnique_qubo_reweighting_fin0 target
  · exact existsUnique_qubo_reweighting_of_equiv (Fintype.equivFinOfCardEq (hc.trans h1))
      existsUnique_qubo_reweighting_fin1 target
  · exact existsUnique_qubo_reweighting_of_equiv (Fintype.equivFinOfCardEq (hc.trans h2))
      existsUnique_qubo_reweighting_fin2 target

/-- Existence form of exact QUBO reweighting for `K.card ≤ 2`. -/
theorem exists_qubo_reweighting_of_card_le_two {V : Type*} [DecidableEq V]
    {K : Finset V} (hK : K.card ≤ 2) (target : (K → Bool) → ℝ) :
    ∃ (JhatK : Matrix K K ℝ) (chat : ℝ),
      JhatK.IsSymm ∧ ∀ s : K → Bool, cutPatchEdgeQubo JhatK s + chat = target s := by
  obtain ⟨⟨J, c⟩, hJc, _⟩ := existsUnique_qubo_reweighting_of_card_le_two hK target
  exact ⟨J, c, hJc⟩

/-- Degree-3 Möbius alternating functional on `{0, 1}^3` characterizing quadratic representability
of `f : (Fin 3 → Bool) → ℝ`. -/
def cubicMobius (f : (Fin 3 → Bool) → ℝ) : ℝ :=
  ∑ s : Fin 3 → Bool,
    (if (Finset.univ.filter fun i ↦ s i = true).card % 2 = 1 then 1 else -1) * f s

/-- Explicit 8-point alternating formula for `cubicMobius`. -/
theorem cubicMobius_eq (f : (Fin 3 → Bool) → ℝ) :
    cubicMobius f =
      f ![true, true, true] - f ![true, true, false] - f ![true, false, true] -
        f ![false, true, true] + f ![true, false, false] + f ![false, true, false] +
        f ![false, false, true] - f ![false, false, false] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ ↦ ![b0, b1, b2]
      invFun := fun s ↦ (s 0, s 1, s 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun s ↦ by ext i; fin_cases i <;> rfl }
  rw [cubicMobius, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  have p0 : (#{x : Fin 3 | (![false, false, false] : Fin 3 → Bool) x = true} % 2 = 1) = False :=
    by decide
  have p1 : (#{x : Fin 3 | (![false, false, true] : Fin 3 → Bool) x = true} % 2 = 1) = True :=
    by decide
  have p2 : (#{x : Fin 3 | (![false, true, false] : Fin 3 → Bool) x = true} % 2 = 1) = True :=
    by decide
  have p3 : (#{x : Fin 3 | (![false, true, true] : Fin 3 → Bool) x = true} % 2 = 1) = False :=
    by decide
  have p4 : (#{x : Fin 3 | (![true, false, false] : Fin 3 → Bool) x = true} % 2 = 1) = True :=
    by decide
  have p5 : (#{x : Fin 3 | (![true, false, true] : Fin 3 → Bool) x = true} % 2 = 1) = False :=
    by decide
  have p6 : (#{x : Fin 3 | (![true, true, false] : Fin 3 → Bool) x = true} % 2 = 1) = False :=
    by decide
  have p7 : (#{x : Fin 3 | (![true, true, true] : Fin 3 → Bool) x = true} % 2 = 1) = True :=
    by decide
  simp only [p0, p1, p2, p3, p4, p5, p6, p7, ↓reduceIte]; ring

private lemma cutPatchEdgeQubo_fin3 (J : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → Bool) :
    cutPatchEdgeQubo J s =
      ((J 0 1 + J 1 0) / 2) * bitVal (s 0) * bitVal (s 1) +
      ((J 0 2 + J 2 0) / 2) * bitVal (s 0) * bitVal (s 2) +
      ((J 1 2 + J 2 1) / 2) * bitVal (s 1) * bitVal (s 2) +
      J 0 0 * bitVal (s 0) + J 1 1 * bitVal (s 1) + J 2 2 * bitVal (s 2) := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [cutPatchEdgeQubo_def, Fin.sum_univ_three, Fin.sum_univ_three, he0, he1, he2,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring

/-- Exact Möbius characterization of QUBO reweighting solvability on `Fin 3`: a symmetric matrix
`JhatK` and scalar `chat` satisfy `\eqref{eq:soq}` for `f` if and only if `cubicMobius f = 0`. -/
theorem exists_qubo_reweighting_fin3_iff (f : (Fin 3 → Bool) → ℝ) :
    (∃ (JhatK : Matrix (Fin 3) (Fin 3) ℝ) (chat : ℝ),
      JhatK.IsSymm ∧ ∀ s, cutPatchEdgeQubo JhatK s + chat = f s) ↔ cubicMobius f = 0 := by
  have hv2 : ∀ a b c : Bool, (![a, b, c] : Fin 3 → Bool) 2 = c := fun _ _ _ ↦ rfl
  constructor
  · rintro ⟨J, c, _, h⟩
    have hf : f = fun s ↦ cutPatchEdgeQubo J s + c := funext fun s ↦ (h s).symm
    rw [hf, cubicMobius_eq]
    simp only [cutPatchEdgeQubo_fin3, Matrix.cons_val_zero, Matrix.cons_val_one, hv2,
      bitVal_true, bitVal_false]; ring
  · intro hmob
    let c0 := f ![false, false, false]
    let d0 := f ![true, false, false] - c0
    let d1 := f ![false, true, false] - c0
    let d2 := f ![false, false, true] - c0
    let q01 := f ![true, true, false] - f ![true, false, false] - f ![false, true, false] + c0
    let q02 := f ![true, false, true] - f ![true, false, false] - f ![false, false, true] + c0
    let q12 := f ![false, true, true] - f ![false, true, false] - f ![false, false, true] + c0
    let J0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => d0 | 1, 1 => d1 | 2, 2 => d2
      | 0, 1 | 1, 0 => q01 | 0, 2 | 2, 0 => q02 | 1, 2 | 2, 1 => q12
    have hJ0 : J0.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
    refine ⟨J0, c0, hJ0, fun s ↦ ?_⟩
    have hs : f s = f ![s 0, s 1, s 2] := congr_arg f (by ext i; fin_cases i <;> rfl)
    have hm := cubicMobius_eq f
    have e00 : J0 0 0 = d0 := rfl; have e11 : J0 1 1 = d1 := rfl; have e22 : J0 2 2 = d2 := rfl
    have e01 : J0 0 1 = q01 := rfl; have e10 : J0 1 0 = q01 := rfl
    have e02 : J0 0 2 = q02 := rfl; have e20 : J0 2 0 = q02 := rfl
    have e12 : J0 1 2 = q12 := rfl; have e21 : J0 2 1 = q12 := rfl
    rw [hs, cutPatchEdgeQubo_fin3, e00, e11, e22, e01, e10, e02, e20, e12, e21]
    cases s 0 <;> cases s 1 <;> cases s 2 <;>
      simp only [bitVal_false, bitVal_true] <;>
      dsimp only [c0, d0, d1, d2, q01, q02, q12] <;> linarith

/-- Any bit-flip-symmetric function `f : (Fin 3 → Bool) → ℝ` has `cubicMobius f = 0`, ensuring
solvability of `\eqref{eq:soq}` whenever `f` arises from MaxCut on `|K| = 3`. -/
theorem cubicMobius_eq_zero_of_bitFlipAll {f : (Fin 3 → Bool) → ℝ}
    (hflip : ∀ s, f (bitFlipAll s) = f s) : cubicMobius f = 0 := by
  have e0 : bitFlipAll (![false, false, false] : Fin 3 → Bool) = ![true, true, true] := by
    ext i; fin_cases i <;> rfl
  have e1 : bitFlipAll (![false, false, true] : Fin 3 → Bool) = ![true, true, false] := by
    ext i; fin_cases i <;> rfl
  have e2 : bitFlipAll (![false, true, false] : Fin 3 → Bool) = ![true, false, true] := by
    ext i; fin_cases i <;> rfl
  have e3 : bitFlipAll (![true, false, false] : Fin 3 → Bool) = ![false, true, true] := by
    ext i; fin_cases i <;> rfl
  have h0 := e0 ▸ hflip ![false, false, false]; have h1 := e1 ▸ hflip ![false, false, true]
  have h2 := e2 ▸ hflip ![false, true, false]; have h3 := e3 ▸ hflip ![true, false, false]
  rw [cubicMobius_eq]; linarith

/-- Connected 5-vertex simple graph on `Fin 5` with cut `{1, 2, 3}` separating `{0}` from `{4}`. -/
def asymmetricCard3Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidability of adjacency in `asymmetricCard3Graph`. -/
instance instDecidableRelAsymmetricCard3GraphAdj : DecidableRel asymmetricCard3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)))

/-- Asymmetric 5-vertex weighted QUBO graph with `J_{4,4} = 2`, `J_{4,k} = -1` for `k ∈ {1,2,3}`,
and `J_{0,1} = 1`. -/
def asymmetricCard3WeightedGraph : WeightedSimpleGraph (Fin 5) where
  graph := asymmetricCard3Graph
  weights := Matrix.of fun i j ↦
    if i = 4 ∧ j = 4 then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if (i = 4 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ ((i = 1 ∨ i = 2 ∨ i = 3) ∧ j = 4) then -1
    else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  eq_zero_of_not_adj i j hne hnadj := by
    fin_cases i <;> fin_cases j <;> simp_all [asymmetricCard3Graph]

/-- `asymmetricCard3WeightedGraph.graph` is connected. -/
theorem asymmetricCard3WeightedGraph_connected : asymmetricCard3WeightedGraph.graph.Connected := by
  have h4 : ∀ v : Fin 5, asymmetricCard3Graph.Reachable 4 v := fun
    | ⟨0, _⟩ => (SimpleGraph.Adj.reachable (by decide : asymmetricCard3Graph.Adj 4 1)).trans
        (SimpleGraph.Adj.reachable (by decide : asymmetricCard3Graph.Adj 1 0))
    | ⟨1, _⟩ => SimpleGraph.Adj.reachable (by decide : asymmetricCard3Graph.Adj 4 1)
    | ⟨2, _⟩ => SimpleGraph.Adj.reachable (by decide : asymmetricCard3Graph.Adj 4 2)
    | ⟨3, _⟩ => SimpleGraph.Adj.reachable (by decide : asymmetricCard3Graph.Adj 4 3)
    | ⟨4, _⟩ => .rfl
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (h4 u).symm.trans (h4 v), ⟨4⟩⟩

/-- `{1, 2, 3}` separates `{0}` and `{4}` in `asymmetricCard3WeightedGraph`. -/
theorem asymmetricCard3WeightedGraph_vertexSeparation :
    VertexSeparation asymmetricCard3WeightedGraph.graph {0} {4} {1, 2, 3} where
  disjoint_V₁_V₂ := by decide
  disjoint_V₁_K := by decide
  disjoint_V₂_K := by decide
  union_eq_univ := by decide
  nonempty_V₁ := ⟨0, by simp⟩
  nonempty_V₂ := ⟨4, by simp⟩
  not_adj u v hu hv := by
    change ¬ asymmetricCard3Graph.Adj u v
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; decide

private def cut3FinEquiv : ({1, 2, 3} : Finset (Fin 5)) ≃ Fin 3 where
  toFun k := if k.1 = 1 then 0 else if k.1 = 2 then 1 else 2
  invFun | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
  left_inv := by decide
  right_inv := by decide

private lemma targetEdgeSubproblem_asymmetricCard3 (s : ({1, 2, 3} : Finset (Fin 5)) → Bool) :
    targetEdgeSubproblem asymmetricCard3WeightedGraph {4} {1, 2, 3} s =
      max 0 (2 - bitVal (s ⟨1, by decide⟩) - bitVal (s ⟨2, by decide⟩) -
        bitVal (s ⟨3, by decide⟩)) := by
  let W := asymmetricCard3WeightedGraph
  let K : Finset (Fin 5) := {1, 2, 3}
  let F₁ := cutOneSet K s
  have hc : cutConstEdge W F₁ = 0 := by
    unfold cutConstEdge
    have hsub : ∀ x ∈ F₁, x = 1 ∨ x = 2 ∨ x = 3 := fun x hx ↦ by
      have hxK := cutOneSet_subset K s hx; fin_cases x <;> simp_all [K]
    have hq : (∑ i ∈ F₁, ∑ j ∈ F₁.erase i, W.weights i j) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        rcases hsub i hi with rfl | rfl | rfl <;>
          rcases hsub j (Finset.mem_of_mem_erase hj) with rfl | rfl | rfl <;> rfl
    have hl : (∑ i ∈ F₁, W.weights i i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rcases hsub i hi with rfl | rfl | rfl <;> rfl
    rw [hq, hl]; ring
  have hov : overlineEdgeWeight W F₁ 4 =
      2 - bitVal (s ⟨1, by decide⟩) - bitVal (s ⟨2, by decide⟩) - bitVal (s ⟨3, by decide⟩) := by
    unfold overlineEdgeWeight
    have hw44 : W.weights 4 4 = 2 := rfl
    have hsumK : (∑ j ∈ F₁, W.edgeWeight 4 j) = ∑ k : K, W.edgeWeight 4 k.1 * bitVal (s k) := by
      dsimp only [F₁, cutOneSet]
      rw [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_filter, Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun k _ ↦ by cases s k <;> simp
    rw [hw44, hsumK, ← cut3FinEquiv.symm.sum_comp (fun k : K ↦ W.edgeWeight 4 k.1 * bitVal (s k)),
      Fin.sum_univ_three]
    have he1 : W.edgeWeight 4 1 = -1 := W.edgeWeight_of_ne (by decide)
    have he2 : W.edgeWeight 4 2 = -1 := W.edgeWeight_of_ne (by decide)
    have he3 : W.edgeWeight 4 3 = -1 := W.edgeWeight_of_ne (by decide)
    dsimp only [cut3FinEquiv, Equiv.symm_apply_eq]; simp only [Equiv.coe_fn_symm_mk, he1, he2, he3]
    ring
  unfold targetEdgeSubproblem subproblemMaxEdgeQubo
  change maxBitstringVal (subproblemEdgeQuboObj W {4} F₁) + cutConstEdge W F₁ = _
  have hfun : subproblemEdgeQuboObj W {4} F₁ =
      fun u ↦ overlineEdgeWeight W F₁ 4 * bitVal (u ⟨4, by simp⟩) :=
    funext fun u ↦ subproblem_singleton_eq W 4 (1 / 2) (overlineEdgeWeight W F₁) u
  rw [hc, add_zero, hfun, maxBitstringVal_singleton_bitVal, hov]

/-- At `|K| = 3`, general asymmetric QUBOs need not admit an exact zero-error reweighting:
`asymmetricCard3WeightedGraph` is connected, `{1, 2, 3}` separates `{0}` and `{4}`, `cubicMobius`
of its subproblem target equals `1 ≠ 0`, and no `(JhatK, chat)` solves `\eqref{eq:soq}`. -/
theorem not_exists_exact_qubo_reweighting_card_three_asymmetric :
    asymmetricCard3WeightedGraph.graph.Connected ∧
      VertexSeparation asymmetricCard3WeightedGraph.graph {0} {4} {1, 2, 3} ∧
      ({1, 2, 3} : Finset (Fin 5)).card = 3 ∧
      ¬ ∃ (JhatK : Matrix ({1, 2, 3} : Finset (Fin 5)) ({1, 2, 3} : Finset (Fin 5)) ℝ) (chat : ℝ),
        JhatK.IsSymm ∧ ∀ s, cutPatchEdgeQubo JhatK s + chat =
          targetEdgeSubproblem asymmetricCard3WeightedGraph {4} {1, 2, 3} s := by
  refine ⟨asymmetricCard3WeightedGraph_connected, asymmetricCard3WeightedGraph_vertexSeparation,
    by decide, ?_⟩
  rintro ⟨J, c, hJ, hsol⟩
  let f : (Fin 3 → Bool) → ℝ := fun t ↦
    targetEdgeSubproblem asymmetricCard3WeightedGraph {4} {1, 2, 3} (t ∘ cut3FinEquiv)
  have hex : ∃ (J' : Matrix (Fin 3) (Fin 3) ℝ) (c' : ℝ),
      J'.IsSymm ∧ ∀ t, cutPatchEdgeQubo J' t + c' = f t := by
    refine ⟨J.submatrix cut3FinEquiv.symm cut3FinEquiv.symm, c, hJ.submatrix _, fun t ↦ ?_⟩
    rw [cutPatchEdgeQubo_submatrix]
    simpa [f, Function.comp_def] using hsol (t ∘ cut3FinEquiv)
  have hmob0 : cubicMobius f = 0 := (exists_qubo_reweighting_fin3_iff f).mp hex
  have hmob1 : cubicMobius f = 1 := by
    rw [cubicMobius_eq]
    simp only [f, targetEdgeSubproblem_asymmetricCard3, Function.comp_apply, cut3FinEquiv,
      Equiv.coe_fn_mk]
    norm_num
  linarith

end Solvability

end Papers.arxiv_2306_00494
