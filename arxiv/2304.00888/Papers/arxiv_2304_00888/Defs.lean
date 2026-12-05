module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Miriam Patry, and
Oliver Roche-Newton, "Local differences determined by convex sets", arXiv:2304.00888 (v1),
https://arxiv.org/abs/2304.00888. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Additive.ConvexFinset
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Local Difference Operators, Higher Convexity, and Extremal Bounds

Foundational definitions, local difference and sum operators, higher additive convexity, extremal
minimum-size functions, and initial results from Krishnendu Bhowmick, Miriam Patry, and
Oliver Roche-Newton, *Local differences determined by convex sets* (`arXiv:2304.00888v1`).

## Main declarations

* `Papers.arxiv_2304_00888.localDiffSet`, `Papers.arxiv_2304_00888.localDiffUpTo`,
  `Papers.arxiv_2304_00888.localSumUpTo`: local difference sets `D_I(S)`, `D_i(S)` and local
  sum sets `E_i(S)` of a finite set in a linearly ordered group/monoid.
* `Papers.arxiv_2304_00888.graphDiffSet`, `Papers.arxiv_2304_00888.indexPairDiffSet`,
  `Papers.arxiv_2304_00888.indexPairToFinGraph`: restricted difference sets
  `{s_x - s_y : (x, y) ∈ G}` in 0-based and 1-based index coordinates.
* `Papers.arxiv_2304_00888.IsAddConvex.lagDiff_lt_lagDiff`,
  `Papers.arxiv_2304_00888.IsAddConvex.card_localDiffSet_singleton`,
  `Papers.arxiv_2304_00888.IsAddConvex.orderEmbOfFin_localDiffUpTo_one`,
  `Papers.arxiv_2304_00888.IsAddConvex.lt_last_lagDiff_of_mem_localDiffUpTo`,
  `Papers.arxiv_2304_00888.IsAddConvex.first_gap_lt_of_mem_localDiffSet`: convex gap monotonicity
  and cardinalities.
* `Papers.arxiv_2304_00888.IsKAddConvex`,
  `Papers.arxiv_2304_00888.naiveTwoConvexCounterexample`: higher `k`-convexity following
  Hanson–Roche-Newton–Rudnev and a counterexample when `1`-convexity of `S` is omitted.
* `Papers.arxiv_2304_00888.convexFinsets`, `Papers.arxiv_2304_00888.twoConvexFinsets`,
  `Papers.arxiv_2304_00888.minLocalDiff`, `Papers.arxiv_2304_00888.minLocalDiffSet`,
  `Papers.arxiv_2304_00888.minLocalDiffTwoConvex`: extremal families and minimum functions.
* `Papers.arxiv_2304_00888.fibShiftFinset`, `Papers.arxiv_2304_00888.minLocalDiff_one`,
  `Papers.arxiv_2304_00888.minLocalDiffTwoConvex_one`,
  `Papers.arxiv_2304_00888.minLocalDiff_two`,
  `Papers.arxiv_2304_00888.minLocalDiffTwoConvex_two`: exact values of `D_1` and `D_2`.

## Source correspondence

* Section 1 (`D_i(S)`, `D_I(S)`, (2), (3), `S(n)`, `D_i(n)`,
  `k`-convexity, `S^2(n)`, `D_i^2(n)`): `localDiffUpTo`, `localDiffSet`,
  `localDiffUpTo_pred_card_eq_pos_sub`, `IsAddConvex.card_localDiffUpTo_one`,
  `IsAddConvex.card_le_card_localDiffUpTo_two`, `fibShiftFinset`,
  `convexFinsets`, `minLocalDiff`, `IsKAddConvex`, `twoConvexFinsets`,
  `minLocalDiffTwoConvex`, `minLocalDiff_one`, `minLocalDiffTwoConvex_one`,
  `minLocalDiff_two`, `minLocalDiffTwoConvex_two`.
* Section 2 ((11)): `graphDiffSet`, `indexPairDiffSet`,
  `indexPairDiffSet_eq_graphDiffSet`, `card_indexPairToFinGraph_of_subset`.
* Section 3.1 (`E_i(S)`): `localSumUpTo`.

## Formalization notes

* In `arXiv:2304.00888v1` (Section 1, Definition 1.3), `k`-convexity is phrased recursively without
  repeating convexity of `S` itself, whereas Section 2 (line 308) uses that every `2`-convex set is
  convex as in Hanson–Roche-Newton–Rudnev (`[HRNR]`). `naiveTwoConvexCounterexample`
  (`{0, 23, 40, 53, 63, 93}`) has `D_1(S)` convex of size `5`, yet `S` is not convex and
  `|D_3(S)| = 7 < 6 + 2`. `IsKAddConvex (k + 1) S` therefore requires `S.IsAddConvex`.
* `D_2(n) = n` and `D_2^2(n) = n` require `n ≥ 3` so that `s_n - s_{n-2}` exists.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2304_00888

open Finset

/-! ### Helper on Order Embeddings -/

section OrderEmbHelper

variable {α : Type*} [LinearOrder α]

/-- Helper transferring `orderEmbOfFin` across a cardinality equality. -/
private lemma orderEmbOfFin_cast_idx {S : Finset α} {n : ℕ} (h : #S = n) (i : Fin n) :
    S.orderEmbOfFin rfl ⟨i.1, h.symm ▸ i.2⟩ = S.orderEmbOfFin h i := by
  subst h; rfl

/-- Helper identifying `(Finset.univ.image f).orderEmbOfFin` with a strictly monotone `f`. -/
private lemma orderEmbOfFin_image_univ [DecidableEq α] {n : ℕ} {f : Fin n → α} (hf : StrictMono f) :
    ∃ hcard : #(Finset.univ.image f) = n, ∀ i : Fin n,
      (Finset.univ.image f).orderEmbOfFin rfl ⟨i.1, hcard.symm ▸ i.2⟩ = f i := by
  have hcard : #(Finset.univ.image f) = n := by
    rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  refine ⟨hcard, fun i ↦ ?_⟩
  have heq : (Finset.univ.image f).orderEmbOfFin hcard = OrderEmbedding.ofStrictMono f hf :=
    (orderEmbOfFin_unique' hcard fun j ↦ mem_image.mpr ⟨j, mem_univ j, rfl⟩).symm
  rw [orderEmbOfFin_cast_idx hcard i, heq]; rfl

end OrderEmbHelper

/-! ### Local Sum Operator `E_i(S)` -/

section LocalSum

variable {α : Type*} [LinearOrder α] [AddCommMonoid α]

/-- The local sum set `E_i(S) = {s_x + s_y : 1 ≤ x - y ≤ i}` of a finite subset `S`, where
`s_0 < s_1 < ⋯ < s_{|S|-1}` enumerates `S` in strictly increasing order. -/
noncomputable def localSumUpTo (i : ℕ) (S : Finset α) : Finset α := by
  classical
  exact ((Finset.univ : Finset (Fin #S × Fin #S)).filter
    (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image
    (fun p ↦ S.orderEmbOfFin rfl p.1 + S.orderEmbOfFin rfl p.2)

/-- Explicit filter-image formula for `Finset.localSumUpTo`. -/
theorem localSumUpTo_def [DecidableEq α] (i : ℕ) (S : Finset α) :
    localSumUpTo i S =
      ((Finset.univ : Finset (Fin #S × Fin #S)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image
        (fun p ↦ S.orderEmbOfFin rfl p.1 + S.orderEmbOfFin rfl p.2) := by ext z; simp [localSumUpTo]

@[simp, grind =]
theorem mem_localSumUpTo_iff {i : ℕ} {S : Finset α} {z : α} :
    z ∈ localSumUpTo i S ↔ ∃ x y : Fin #S, y < x ∧ (x : ℕ) - (y : ℕ) ≤ i ∧
      S.orderEmbOfFin rfl x + S.orderEmbOfFin rfl y = z := by
  classical
  simp only [localSumUpTo, mem_image, mem_filter, mem_univ, true_and, Prod.exists, and_assoc]

@[simp, grind =]
theorem localSumUpTo_zero (S : Finset α) : localSumUpTo 0 S = ∅ := by
  ext z
  simp only [mem_localSumUpTo_iff, nonpos_iff_eq_zero, notMem_empty, iff_false, not_exists, not_and]
  exact fun x y hyx hsub ↦ absurd hsub (Nat.sub_ne_zero_of_lt hyx)

@[simp, grind =]
theorem localSumUpTo_empty (i : ℕ) : localSumUpTo i (∅ : Finset α) = ∅ := by ext z; simp

/-- Monotonicity of `Finset.localSumUpTo` in the step bound `i`. -/
theorem localSumUpTo_mono_left {i j : ℕ} (hij : i ≤ j) (S : Finset α) :
    localSumUpTo i S ⊆ localSumUpTo j S := fun _ hz ↦ by
  rcases mem_localSumUpTo_iff.mp hz with ⟨x, y, hyx, hle, rfl⟩
  exact mem_localSumUpTo_iff.mpr ⟨x, y, hyx, hle.trans hij, rfl⟩

/-- Explicit formula for `Finset.localSumUpTo` on a strictly monotone `Fin n` enumeration. -/
theorem localSumUpTo_image_univ [DecidableEq α] {n : ℕ} {f : Fin n → α} (hf : StrictMono f)
    (i : ℕ) :
    localSumUpTo i (Finset.univ.image f) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image (fun p ↦ f p.1 + f p.2) := by
  obtain ⟨hcard, hemb⟩ := orderEmbOfFin_image_univ hf
  ext z; simp only [mem_localSumUpTo_iff, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨x, y, hyx, hle, hz⟩ ↦ ⟨⟨x.1, by omega⟩, ⟨y.1, by omega⟩, ⟨hyx, hle⟩,
      by simpa only [hemb ⟨x.1, by omega⟩, hemb ⟨y.1, by omega⟩] using hz⟩,
    fun ⟨x, y, ⟨hyx, hle⟩, hz⟩ ↦ ⟨⟨x.1, by omega⟩, ⟨y.1, by omega⟩, hyx, hle,
      by simpa only [hemb] using hz⟩⟩

end LocalSum

/-! ### Local Difference Operators `D_I(S)`, `D_i(S)`, and Graph Difference Sets -/

section LocalDiff

variable {α : Type*} [LinearOrder α] [AddCommGroup α]

/-- The local difference set `D_I(S) = {s_x - s_y : x - y ∈ I, y < x}` of a finite subset `S`,
where `s_0 < s_1 < ⋯ < s_{|S|-1}` enumerates `S` in strictly increasing order. -/
noncomputable def localDiffSet (I : Finset ℕ) (S : Finset α) : Finset α := by
  classical
  exact ((Finset.univ : Finset (Fin #S × Fin #S)).filter
    (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ∈ I)).image
    (fun p ↦ S.orderEmbOfFin rfl p.1 - S.orderEmbOfFin rfl p.2)

/-- Explicit filter-image formula for `Finset.localDiffSet`. -/
theorem localDiffSet_def [DecidableEq α] (I : Finset ℕ) (S : Finset α) :
    localDiffSet I S =
      ((Finset.univ : Finset (Fin #S × Fin #S)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ∈ I)).image
        (fun p ↦ S.orderEmbOfFin rfl p.1 - S.orderEmbOfFin rfl p.2) := by ext z; simp [localDiffSet]

@[simp, grind =]
theorem mem_localDiffSet_iff {I : Finset ℕ} {S : Finset α} {z : α} :
    z ∈ localDiffSet I S ↔ ∃ x y : Fin #S, y < x ∧ (x : ℕ) - (y : ℕ) ∈ I ∧
      S.orderEmbOfFin rfl x - S.orderEmbOfFin rfl y = z := by
  classical
  simp only [localDiffSet, mem_image, mem_filter, mem_univ, true_and, Prod.exists, and_assoc]

@[grind =]
theorem mem_localDiffSet_singleton_iff {d : ℕ} {S : Finset α} {z : α} :
    z ∈ localDiffSet {d} S ↔ ∃ x y : Fin #S, y < x ∧ (x : ℕ) - (y : ℕ) = d ∧
      S.orderEmbOfFin rfl x - S.orderEmbOfFin rfl y = z := by simp [mem_localDiffSet_iff]

@[simp, grind =]
theorem localDiffSet_empty_left (S : Finset α) : localDiffSet ∅ S = ∅ := by ext z; simp

@[simp, grind =]
theorem localDiffSet_empty_right (I : Finset ℕ) : localDiffSet I (∅ : Finset α) = ∅ := by
  ext z; simp

/-- `Finset.localDiffSet` distributes over finite unions in the step-set argument. -/
theorem localDiffSet_union [DecidableEq α] (I₁ I₂ : Finset ℕ) (S : Finset α) :
    localDiffSet (I₁ ∪ I₂) S = localDiffSet I₁ S ∪ localDiffSet I₂ S := by
  ext z; simp only [mem_localDiffSet_iff, mem_union]
  exact ⟨fun ⟨x, y, hyx, h, hz⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨x, y, hyx, h1, hz⟩)
      (fun h2 ↦ Or.inr ⟨x, y, hyx, h2, hz⟩),
    fun h ↦ h.elim (fun ⟨x, y, hyx, h1, hz⟩ ↦ ⟨x, y, hyx, Or.inl h1, hz⟩)
      (fun ⟨x, y, hyx, h2, hz⟩ ↦ ⟨x, y, hyx, Or.inr h2, hz⟩)⟩

/-- Monotonicity of `Finset.localDiffSet` in the index-difference set `I`. -/
theorem localDiffSet_mono_left {I₁ I₂ : Finset ℕ} (hI : I₁ ⊆ I₂) (S : Finset α) :
    localDiffSet I₁ S ⊆ localDiffSet I₂ S := fun _ hz ↦ by
  rcases mem_localDiffSet_iff.mp hz with ⟨x, y, hyx, hmem, rfl⟩
  exact mem_localDiffSet_iff.mpr ⟨x, y, hyx, hI hmem, rfl⟩

/-- The local difference set `D_i(S) = {s_x - s_y : 1 ≤ x - y ≤ i}` of differences between
elements of `S` at index distance at most `i`. -/
noncomputable def localDiffUpTo (i : ℕ) (S : Finset α) : Finset α := by
  classical
  exact ((Finset.univ : Finset (Fin #S × Fin #S)).filter
    (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image
    (fun p ↦ S.orderEmbOfFin rfl p.1 - S.orderEmbOfFin rfl p.2)

/-- Explicit filter-image formula for `Finset.localDiffUpTo`. -/
theorem localDiffUpTo_def [DecidableEq α] (i : ℕ) (S : Finset α) :
    localDiffUpTo i S =
      ((Finset.univ : Finset (Fin #S × Fin #S)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image
        (fun p ↦ S.orderEmbOfFin rfl p.1 - S.orderEmbOfFin rfl p.2) := by
  ext z; simp [localDiffUpTo]

@[simp, grind =]
theorem mem_localDiffUpTo_iff {i : ℕ} {S : Finset α} {z : α} :
    z ∈ localDiffUpTo i S ↔ ∃ x y : Fin #S, y < x ∧ (x : ℕ) - (y : ℕ) ≤ i ∧
      S.orderEmbOfFin rfl x - S.orderEmbOfFin rfl y = z := by
  classical
  simp only [localDiffUpTo, mem_image, mem_filter, mem_univ, true_and, Prod.exists, and_assoc]

/-- `D_i(S)` agrees with `D_{Icc 1 i}(S)`. -/
theorem localDiffUpTo_eq_localDiffSet (i : ℕ) (S : Finset α) :
    localDiffUpTo i S = localDiffSet (Finset.Icc 1 i) S := by
  ext z; simp only [mem_localDiffUpTo_iff, mem_localDiffSet_iff, mem_Icc]
  exact exists₂_congr fun x y ↦ ⟨fun ⟨hyx, hle, hz⟩ ↦ ⟨hyx, ⟨by omega, hle⟩, hz⟩,
    fun ⟨hyx, ⟨_, hle⟩, hz⟩ ↦ ⟨hyx, hle, hz⟩⟩

/-- `D_1(S)` agrees with `D_{{1}}(S)`. -/
theorem localDiffUpTo_one_eq_singleton (S : Finset α) : localDiffUpTo 1 S = localDiffSet {1} S := by
  rw [localDiffUpTo_eq_localDiffSet, Finset.Icc_self]

@[simp, grind =]
theorem localDiffUpTo_zero (S : Finset α) : localDiffUpTo 0 S = ∅ := by
  rw [localDiffUpTo_eq_localDiffSet, Finset.Icc_eq_empty (by omega), localDiffSet_empty_left]

@[simp, grind =]
theorem localDiffUpTo_empty (i : ℕ) : localDiffUpTo i (∅ : Finset α) = ∅ := by ext z; simp

/-- Monotonicity of `Finset.localDiffUpTo` in the step bound `i`. -/
theorem localDiffUpTo_mono_left {i j : ℕ} (hij : i ≤ j) (S : Finset α) :
    localDiffUpTo i S ⊆ localDiffUpTo j S := by
  rw [localDiffUpTo_eq_localDiffSet, localDiffUpTo_eq_localDiffSet]
  exact localDiffSet_mono_left (Finset.Icc_subset_Icc_right hij) S

/-- Decomposition `D_{i + 1}(S) = D_i(S) ∪ D_{{i + 1}}(S)`. -/
theorem localDiffUpTo_succ [DecidableEq α] (i : ℕ) (S : Finset α) :
    localDiffUpTo (i + 1) S = localDiffUpTo i S ∪ localDiffSet {i + 1} S := by
  ext z; simp only [mem_localDiffUpTo_iff, mem_union, mem_localDiffSet_singleton_iff]
  refine ⟨fun ⟨x, y, hyx, hle, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨x, y, hyx, heq, hz⟩
    · exact Or.inl ⟨x, y, hyx, by omega, hz⟩
  · exact h.elim (fun ⟨x, y, hyx, hle, hz⟩ ↦ ⟨x, y, hyx, by omega, hz⟩)
      (fun ⟨x, y, hyx, heq, hz⟩ ↦ ⟨x, y, hyx, by omega, hz⟩)

/-- For `1 ≤ d`, `D_{{d}}(S)` is the image of `Fin (#S - d)` under `k ↦ s_{k + d} - s_k`. -/
theorem localDiffSet_singleton_eq_image_fin [DecidableEq α] {d : ℕ} (hd : 1 ≤ d) (S : Finset α) :
    localDiffSet {d} S =
      (Finset.univ : Finset (Fin (#S - d))).image
        (fun k ↦ S.orderEmbOfFin rfl ⟨k.1 + d, by omega⟩ -
          S.orderEmbOfFin rfl ⟨k.1, by omega⟩) := by
  ext z; simp only [mem_localDiffSet_singleton_iff, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨x, y, hyx, hsub, hz⟩ ↦ ⟨⟨y.1, by omega⟩, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨k.1 + d, by omega⟩, ⟨k.1, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
      by dsimp; omega, hk⟩⟩
  have hx : (⟨y.1 + d, by omega⟩ : Fin #S) = x := Fin.ext (by dsimp; omega)
  simpa only [hx] using hz

/-- Upper bound `#D_{{d}}(S) ≤ #S - d` on the number of differences of fixed index lag `d`. -/
theorem card_localDiffSet_singleton_le (d : ℕ) (S : Finset α) :
    #(localDiffSet {d} S) ≤ #S - d := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : localDiffSet {0} S = ∅ := by
      ext z
      simp only [mem_localDiffSet_singleton_iff, notMem_empty, iff_false, not_exists, not_and]
      exact fun x y hyx hsub ↦ absurd hsub (Nat.sub_ne_zero_of_lt hyx)
    simp [hemp]
  · rw [localDiffSet_singleton_eq_image_fin hd]; exact card_image_le.trans (by simp)

/-- The restricted difference set `{s_x - s_y : (x, y) ∈ G}` indexed by 0-based index pairs
`G ⊆ Fin #S × Fin #S`. -/
noncomputable def graphDiffSet (S : Finset α) (G : Finset (Fin #S × Fin #S)) : Finset α := by
  classical exact G.image (fun p ↦ S.orderEmbOfFin rfl p.1 - S.orderEmbOfFin rfl p.2)

/-- Explicit image formula for `Finset.graphDiffSet`. -/
theorem graphDiffSet_def [DecidableEq α] (S : Finset α) (G : Finset (Fin #S × Fin #S)) :
    graphDiffSet S G = G.image (fun p ↦ S.orderEmbOfFin rfl p.1 - S.orderEmbOfFin rfl p.2) := by
  ext z; simp [graphDiffSet]

@[simp, grind =]
theorem mem_graphDiffSet_iff {S : Finset α} {G : Finset (Fin #S × Fin #S)} {z : α} :
    z ∈ graphDiffSet S G ↔
      ∃ x y : Fin #S, (x, y) ∈ G ∧ S.orderEmbOfFin rfl x - S.orderEmbOfFin rfl y = z := by
  classical simp only [graphDiffSet, mem_image, Prod.exists]

@[simp, grind =]
theorem graphDiffSet_empty_right (S : Finset α) :
    graphDiffSet S (∅ : Finset (Fin #S × Fin #S)) = ∅ := by ext z; simp

/-- `Finset.localDiffSet` expressed as `Finset.graphDiffSet` on the corresponding lag graph. -/
theorem localDiffSet_eq_graphDiffSet (I : Finset ℕ) (S : Finset α) :
    localDiffSet I S =
      graphDiffSet S ((Finset.univ : Finset (Fin #S × Fin #S)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ∈ I)) := by ext z; simp [and_assoc]

/-- The 1-indexed restricted difference set `{s_x - s_y : (x, y) ∈ G, 1 ≤ x, y ≤ #S}` associated
to a finite pair set `G : Finset (ℕ × ℕ)`. -/
noncomputable def indexPairDiffSet (S : Finset α) (G : Finset (ℕ × ℕ)) : Finset α := by
  classical
  exact (G.filter (fun p ↦ 1 ≤ p.1 ∧ p.1 ≤ #S ∧ 1 ≤ p.2 ∧ p.2 ≤ #S)).attach.image fun q ↦
    have hp := (mem_filter.mp q.2).2
    S.orderEmbOfFin rfl ⟨q.1.1 - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨q.1.2 - 1, by omega⟩

/-- Explicit formula for `Finset.indexPairDiffSet`. -/
theorem indexPairDiffSet_def [DecidableEq α] (S : Finset α) (G : Finset (ℕ × ℕ)) :
    indexPairDiffSet S G =
      (G.filter (fun p ↦ 1 ≤ p.1 ∧ p.1 ≤ #S ∧ 1 ≤ p.2 ∧ p.2 ≤ #S)).attach.image fun q ↦
        have hp := (mem_filter.mp q.2).2
        S.orderEmbOfFin rfl ⟨q.1.1 - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨q.1.2 - 1, by omega⟩ := by
  ext z; simp [indexPairDiffSet]

@[simp, grind =]
theorem mem_indexPairDiffSet_iff {S : Finset α} {G : Finset (ℕ × ℕ)} {z : α} :
    z ∈ indexPairDiffSet S G ↔ ∃ x y : Fin #S, ((x : ℕ) + 1, (y : ℕ) + 1) ∈ G ∧
      S.orderEmbOfFin rfl x - S.orderEmbOfFin rfl y = z := by
  classical
  simp only [indexPairDiffSet, mem_image, mem_attach, true_and, Subtype.exists, mem_filter,
    Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, ha1, ha2, hb1, hb2⟩, hz⟩ ↦ ⟨⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩,
      by rwa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega], hz⟩,
    fun ⟨x, y, hxy, hz⟩ ↦ ⟨x.1 + 1, y.1 + 1, ⟨hxy, by omega, by omega, by omega, by omega⟩,
      by simpa⟩⟩

@[simp, grind =]
theorem indexPairDiffSet_empty_right (S : Finset α) :
    indexPairDiffSet S (∅ : Finset (ℕ × ℕ)) = ∅ := by ext z; simp

@[simp, grind =]
theorem indexPairDiffSet_empty_left (G : Finset (ℕ × ℕ)) :
    indexPairDiffSet (∅ : Finset α) G = ∅ := by ext z; simp

end LocalDiff

section IndexPairGraph

variable {α : Type*}

/-- The 0-based `Fin #S × Fin #S` graph associated to a 1-indexed set `G : Finset (ℕ × ℕ)` by
`(x, y) ↦ (x + 1, y + 1) ∈ G`. -/
def indexPairToFinGraph (S : Finset α) (G : Finset (ℕ × ℕ)) : Finset (Fin #S × Fin #S) :=
  (Finset.univ : Finset (Fin #S × Fin #S)).filter (fun p ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1) ∈ G)

/-- Definitional equality unfolding `Finset.indexPairToFinGraph`. -/
theorem indexPairToFinGraph_def (S : Finset α) (G : Finset (ℕ × ℕ)) :
    indexPairToFinGraph S G = (Finset.univ : Finset (Fin #S × Fin #S)).filter
      (fun p ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1) ∈ G) := rfl

@[simp, grind =]
theorem mem_indexPairToFinGraph_iff {S : Finset α} {G : Finset (ℕ × ℕ)} {p : Fin #S × Fin #S} :
    p ∈ indexPairToFinGraph S G ↔ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1) ∈ G := by
  simp [indexPairToFinGraph]

/-- When `G ⊆ [1, #S] × [1, #S]`, `Finset.indexPairToFinGraph S G` has cardinality `#G`. -/
theorem card_indexPairToFinGraph_of_subset {S : Finset α} {G : Finset (ℕ × ℕ)}
    (hG : G ⊆ Finset.Icc 1 #S ×ˢ Finset.Icc 1 #S) : #(indexPairToFinGraph S G) = #G := by
  have himg : G = (indexPairToFinGraph S G).image (fun p ↦ ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1)) := by
    ext ⟨a, b⟩; simp only [mem_image, mem_indexPairToFinGraph_iff, Prod.exists, Prod.mk.injEq]
    refine ⟨fun hab ↦ ?_, fun ⟨x, y, hxy, ha, hb⟩ ↦ ha ▸ hb ▸ hxy⟩
    have hmem := mem_product.mp (hG hab); rw [mem_Icc, mem_Icc] at hmem
    refine ⟨⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩, ?_, by dsimp; omega, by dsimp; omega⟩
    dsimp; rwa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
  conv_rhs => rw [himg]
  exact (card_image_of_injective _ fun _ _ h ↦ Prod.ext
    (Fin.ext (Nat.succ.inj (congrArg Prod.fst h)))
    (Fin.ext (Nat.succ.inj (congrArg Prod.snd h)))).symm

end IndexPairGraph

section EnumBridges

variable {α : Type*} [LinearOrder α] [AddCommGroup α]

/-- Equivalence bridge identifying `Finset.indexPairDiffSet` with `Finset.graphDiffSet`. -/
theorem indexPairDiffSet_eq_graphDiffSet (S : Finset α) (G : Finset (ℕ × ℕ)) :
    indexPairDiffSet S G = graphDiffSet S (indexPairToFinGraph S G) := by ext z; simp

/-- Explicit formula for `Finset.localDiffSet` on a strictly monotone `Fin n` enumeration. -/
theorem localDiffSet_image_univ [DecidableEq α] {n : ℕ} {f : Fin n → α} (hf : StrictMono f)
    (I : Finset ℕ) :
    localDiffSet I (Finset.univ.image f) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ∈ I)).image (fun p ↦ f p.1 - f p.2) := by
  obtain ⟨hcard, hemb⟩ := orderEmbOfFin_image_univ hf
  ext z; simp only [mem_localDiffSet_iff, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨x, y, hyx, hmem, hz⟩ ↦ ⟨⟨x.1, by omega⟩, ⟨y.1, by omega⟩, ⟨hyx, hmem⟩,
      by simpa only [hemb ⟨x.1, by omega⟩, hemb ⟨y.1, by omega⟩] using hz⟩,
    fun ⟨x, y, ⟨hyx, hmem⟩, hz⟩ ↦ ⟨⟨x.1, by omega⟩, ⟨y.1, by omega⟩, hyx, hmem,
      by simpa only [hemb] using hz⟩⟩

/-- Explicit formula for `Finset.localDiffUpTo` on a strictly monotone `Fin n` enumeration. -/
theorem localDiffUpTo_image_univ [DecidableEq α] {n : ℕ} {f : Fin n → α} (hf : StrictMono f)
    (i : ℕ) :
    localDiffUpTo i (Finset.univ.image f) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image (fun p ↦ f p.1 - f p.2) := by
  rw [localDiffUpTo_eq_localDiffSet, localDiffSet_image_univ hf]; ext z
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_Icc, Prod.exists]
  exact exists₂_congr fun x y ↦ and_congr_left fun _ ↦
    ⟨fun ⟨hyx, _, hle⟩ ↦ ⟨hyx, hle⟩, fun ⟨hyx, hle⟩ ↦ ⟨hyx, by omega, hle⟩⟩

/-- Explicit formula for `Finset.localDiffSet` on `(Finset.range n).image f`. -/
theorem localDiffSet_image_range [DecidableEq α] {n : ℕ} {f : ℕ → α}
    (hf : ∀ i j, i < j → j < n → f i < f j) (I : Finset ℕ) :
    localDiffSet I ((Finset.range n).image f) =
      ((Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 ∈ I)).image
        (fun p ↦ f p.1 - f p.2) := by
  let g : Fin n → α := fun i ↦ f i.1
  have himg : (Finset.range n).image f = Finset.univ.image g := by
    ext x; simp only [mem_image, mem_range, mem_univ, true_and, g]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ ↦ ⟨k.1, k.2, h⟩⟩
  rw [himg, localDiffSet_image_univ (fun i j hij ↦ hf i.1 j.1 hij j.2)]; ext z
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, mem_range, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hyx, hmem⟩, hz⟩ ↦ ⟨x.1, y.1, ⟨⟨x.2, y.2⟩, hyx, hmem⟩, hz⟩,
    fun ⟨x, y, ⟨⟨hx, hy⟩, hyx, hmem⟩, hz⟩ ↦ ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨hyx, hmem⟩, hz⟩⟩

/-- Membership characterization for `Finset.localDiffSet` on `(Finset.range n).image f`. -/
theorem mem_localDiffSet_image_range_iff [DecidableEq α] {n : ℕ} {f : ℕ → α}
    (hf : ∀ i j, i < j → j < n → f i < f j) {I : Finset ℕ} {z : α} :
    z ∈ localDiffSet I ((Finset.range n).image f) ↔
      ∃ x y : ℕ, y < x ∧ x < n ∧ x - y ∈ I ∧ f x - f y = z := by
  rw [localDiffSet_image_range hf]
  simp only [mem_image, mem_filter, mem_product, mem_range, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨⟨hx, _⟩, hyx, hI⟩, hz⟩ ↦ ⟨x, y, hyx, hx, hI, hz⟩,
    fun ⟨x, y, hyx, hx, hI, hz⟩ ↦ ⟨x, y, ⟨⟨hx, hyx.trans hx⟩, hyx, hI⟩, hz⟩⟩

/-- Explicit formula for `Finset.localDiffUpTo` on `(Finset.range n).image f`. -/
theorem localDiffUpTo_image_range [DecidableEq α] {n : ℕ} {f : ℕ → α}
    (hf : ∀ i j, i < j → j < n → f i < f j) (i : ℕ) :
    localDiffUpTo i ((Finset.range n).image f) =
      ((Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 ≤ i)).image
        (fun p ↦ f p.1 - f p.2) := by
  rw [localDiffUpTo_eq_localDiffSet, localDiffSet_image_range hf]; ext z
  simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc, Prod.exists]
  exact exists₂_congr fun x y ↦ and_congr_left fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hyx, _, hle⟩ ↦ ⟨hyx, hle⟩, fun ⟨hyx, hle⟩ ↦ ⟨hyx, by omega, hle⟩⟩

/-- Membership characterization for `Finset.localDiffUpTo` on `(Finset.range n).image f`. -/
theorem mem_localDiffUpTo_image_range_iff [DecidableEq α] {n : ℕ} {f : ℕ → α}
    (hf : ∀ i j, i < j → j < n → f i < f j) {i : ℕ} {z : α} :
    z ∈ localDiffUpTo i ((Finset.range n).image f) ↔
      ∃ x y : ℕ, y < x ∧ x < n ∧ x - y ≤ i ∧ f x - f y = z := by
  rw [localDiffUpTo_image_range hf]
  simp only [mem_image, mem_filter, mem_product, mem_range, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨⟨hx, _⟩, hyx, hle⟩, hz⟩ ↦ ⟨x, y, hyx, hx, hle, hz⟩,
    fun ⟨x, y, hyx, hx, hle, hz⟩ ↦ ⟨x, y, ⟨⟨hx, hyx.trans hx⟩, hyx, hle⟩, hz⟩⟩

end EnumBridges

/-! ### Ordered-Group Properties and Convex Gap Monotonicity -/

section OrderedAddCommGroup

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Every element of `Finset.localDiffSet I S` is strictly positive. -/
theorem pos_of_mem_localDiffSet {I : Finset ℕ} {S : Finset α} {z : α}
    (hz : z ∈ localDiffSet I S) : 0 < z := by
  rcases mem_localDiffSet_iff.mp hz with ⟨x, y, hyx, _, rfl⟩
  exact sub_pos.mpr ((S.orderEmbOfFin rfl).strictMono hyx)

/-- Every element of `Finset.localDiffUpTo i S` is strictly positive. -/
theorem pos_of_mem_localDiffUpTo {i : ℕ} {S : Finset α} {z : α}
    (hz : z ∈ localDiffUpTo i S) : 0 < z :=
  pos_of_mem_localDiffSet (localDiffUpTo_eq_localDiffSet i S ▸ hz)

/-- For `i = #S - 1`, `D_{#S - 1}(S)` equals the set of strictly positive elements of `S - S`. -/
theorem localDiffUpTo_pred_card_eq_pos_sub [DecidableEq α] (S : Finset α) :
    localDiffUpTo (#S - 1) S = (S - S).filter (0 < ·) := by
  ext z
  simp only [mem_localDiffUpTo_iff, mem_filter, mem_sub]
  refine ⟨fun ⟨x, y, hyx, _, hz⟩ ↦ ⟨⟨_, orderEmbOfFin_mem S rfl x, _, orderEmbOfFin_mem S rfl y,
    hz⟩, hz ▸ sub_pos.mpr ((S.orderEmbOfFin rfl).strictMono hyx)⟩, ?_⟩
  rintro ⟨⟨a, ha, b, hb, rfl⟩, hpos⟩
  rw [← map_orderEmbOfFin_univ S rfl, mem_map] at ha hb
  rcases ha with ⟨x, _, rfl⟩; rcases hb with ⟨y, _, rfl⟩
  exact ⟨x, y, (S.orderEmbOfFin rfl).lt_iff_lt.mp (sub_pos.mp hpos), by omega, rfl⟩

/-- Multi-step lag monotonicity: `s_{i + d} - s_i < s_{j + d} - s_j` for convex `S` and `1 ≤ d`. -/
theorem IsAddConvex.lagDiff_lt_lagDiff {S : Finset α} (hS : S.IsAddConvex) {d i j : ℕ}
    (hd : 1 ≤ d) (hij : i < j) (hjd : j + d < #S) :
    S.orderEmbOfFin rfl ⟨i + d, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ <
      S.orderEmbOfFin rfl ⟨j + d, hjd⟩ - S.orderEmbOfFin rfl ⟨j, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  induction m with
  | zero =>
    exact hS.gap_lt_gap (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
      (by dsimp; omega) hjd (Fin.mk_lt_mk.mpr hij)
  | succ m ih =>
    have h1 := hS.gap_lt_gap (i := ⟨i + (m + 1), by omega⟩) (j := ⟨j + (m + 1), by omega⟩)
      (by dsimp; omega) (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega))
    have hci : (⟨i + (m + 1 + 1), by omega⟩ : Fin #S) = ⟨i + (m + 1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hcj : (⟨j + (m + 1 + 1), hjd⟩ : Fin #S) = ⟨j + (m + 1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hci, hcj]
    calc S.orderEmbOfFin rfl ⟨i + (m + 1) + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩
        = (S.orderEmbOfFin rfl ⟨i + (m + 1) + 1, by omega⟩ -
            S.orderEmbOfFin rfl ⟨i + (m + 1), by omega⟩) +
          (S.orderEmbOfFin rfl ⟨i + (m + 1), by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩) := by
          abel
      _ < (S.orderEmbOfFin rfl ⟨j + (m + 1) + 1, by omega⟩ -
            S.orderEmbOfFin rfl ⟨j + (m + 1), by omega⟩) +
          (S.orderEmbOfFin rfl ⟨j + (m + 1), by omega⟩ - S.orderEmbOfFin rfl ⟨j, by omega⟩) :=
          add_lt_add h1 (ih (by omega) (by omega))
      _ = S.orderEmbOfFin rfl ⟨j + (m + 1) + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨j, by omega⟩ := by
          abel

/-- Non-strict multi-step lag monotonicity for additively convex sets. -/
theorem IsAddConvex.lagDiff_le_lagDiff {S : Finset α} (hS : S.IsAddConvex) {d i j : ℕ}
    (hd : 1 ≤ d) (hij : i ≤ j) (hjd : j + d < #S) :
    S.orderEmbOfFin rfl ⟨i + d, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ≤
      S.orderEmbOfFin rfl ⟨j + d, hjd⟩ - S.orderEmbOfFin rfl ⟨j, by omega⟩ :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (fun hlt ↦ (IsAddConvex.lagDiff_lt_lagDiff hS hd hlt hjd).le)

/-- For an additively convex set `S` and any lag `d ≥ 1`, `#D_{{d}}(S) = #S - d`. -/
theorem IsAddConvex.card_localDiffSet_singleton {S : Finset α} (hS : S.IsAddConvex) {d : ℕ}
    (hd : 1 ≤ d) : #(localDiffSet {d} S) = #S - d := by
  classical
  rw [localDiffSet_singleton_eq_image_fin hd S]
  have hf : StrictMono (fun k : Fin (#S - d) ↦
      S.orderEmbOfFin rfl ⟨k.1 + d, by omega⟩ - S.orderEmbOfFin rfl ⟨k.1, by omega⟩) :=
    fun a b hab ↦ IsAddConvex.lagDiff_lt_lagDiff hS hd hab (by omega)
  rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]

/-- For an additively convex set `S`, `#D_1(S) = #S - 1`. -/
theorem IsAddConvex.card_localDiffUpTo_one {S : Finset α} (hS : S.IsAddConvex) :
    #(localDiffUpTo 1 S) = #S - 1 := by
  rw [localDiffUpTo_one_eq_singleton, IsAddConvex.card_localDiffSet_singleton hS le_rfl]

/-- Sorted enumeration of `D_1(S)` via consecutive gaps `k ↦ s_{k + 1} - s_k` for convex `S`. -/
theorem IsAddConvex.orderEmbOfFin_localDiffUpTo_one {S : Finset α} (hS : S.IsAddConvex)
    (k : Fin #(localDiffUpTo 1 S)) :
    (localDiffUpTo 1 S).orderEmbOfFin rfl k =
      S.orderEmbOfFin rfl ⟨k.1 + 1, by have := IsAddConvex.card_localDiffUpTo_one hS; omega⟩ -
        S.orderEmbOfFin rfl ⟨k.1, by have := IsAddConvex.card_localDiffUpTo_one hS; omega⟩ := by
  classical
  let f : Fin (#S - 1) → α := fun r ↦
    S.orderEmbOfFin rfl ⟨r.1 + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨r.1, by omega⟩
  have hf : StrictMono f := fun a b hab ↦ IsAddConvex.lagDiff_lt_lagDiff hS le_rfl hab (by omega)
  have heq : localDiffUpTo 1 S = Finset.univ.image f := by
    rw [localDiffUpTo_one_eq_singleton, localDiffSet_singleton_eq_image_fin le_rfl S]
  obtain ⟨hcard, hemb⟩ := orderEmbOfFin_image_univ hf
  have hlen : #(localDiffUpTo 1 S) = #S - 1 := IsAddConvex.card_localDiffUpTo_one hS
  have hsub : (localDiffUpTo 1 S).orderEmbOfFin rfl k =
      (Finset.univ.image f).orderEmbOfFin rfl ⟨k.1, by omega⟩ := by congr!
  exact hsub.trans (hemb ⟨k.1, by omega⟩)

/-- Every element of `D_i(S)` for convex `S` is strictly below `s_{#S - 1} - s_{#S - 1 - d}` when
`i < d < #S`. -/
theorem IsAddConvex.lt_last_lagDiff_of_mem_localDiffUpTo {S : Finset α} (hS : S.IsAddConvex)
    {i d : ℕ} (hid : i < d) (hd : d < #S) {z : α} (hz : z ∈ localDiffUpTo i S) :
    z < S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 1 - d, by omega⟩ := by
  rcases mem_localDiffUpTo_iff.mp hz with ⟨x, y, hyx, hle, rfl⟩
  let r : ℕ := x.1 - y.1
  rw [show x = ⟨y.1 + r, by dsimp [r]; omega⟩ from Fin.ext (by dsimp [r]; omega)]
  have hstep1 := IsAddConvex.lagDiff_le_lagDiff hS (d := r) (i := y.1) (j := #S - 1 - r)
    (by dsimp [r]; omega) (by omega) (by omega)
  rw [show (⟨#S - 1 - r + r, by omega⟩ : Fin #S) = ⟨#S - 1, by omega⟩ from
    Fin.ext (by dsimp; omega)] at hstep1
  exact hstep1.trans_lt (sub_lt_sub_left
    ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by dsimp [r]; omega))) _)

/-- For a convex set `S` and `i < d < #S`, `s_{#S - 1} - s_{#S - 1 - d} ∉ D_i(S)`. -/
theorem IsAddConvex.last_lagDiff_notMem_localDiffUpTo {S : Finset α} (hS : S.IsAddConvex)
    {i d : ℕ} (hid : i < d) (hd : d < #S) :
    S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 1 - d, by omega⟩ ∉
      localDiffUpTo i S :=
  fun h ↦ (IsAddConvex.lt_last_lagDiff_of_mem_localDiffUpTo hS hid hd h).false

/-- If `S` is convex, `2 ≤ #S`, and `∀ d ∈ I, 2 ≤ d`, then `s_1 - s_0 < z` for all `z ∈ D_I(S)`. -/
theorem IsAddConvex.first_gap_lt_of_mem_localDiffSet {S : Finset α} (hS : S.IsAddConvex)
    {I : Finset ℕ} (hI : ∀ d ∈ I, 2 ≤ d) (hcard : 2 ≤ #S) {z : α} (hz : z ∈ localDiffSet I S) :
    S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩ < z := by
  rcases mem_localDiffSet_iff.mp hz with ⟨x, y, hyx, hmem, rfl⟩
  have hd2 : 2 ≤ (x : ℕ) - (y : ℕ) := hI _ hmem
  have hgap := hS.gap_le_gap (i := ⟨0, by omega⟩) (j := y) (by dsimp; omega) (by omega)
    (Fin.mk_le_mk.mpr (Nat.zero_le y.1))
  exact hgap.trans_lt (sub_lt_sub_right
    ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) _)

/-- Under `2 ≤ d` for all `d ∈ I` and `2 ≤ #S`, `s_1 - s_0 ∉ D_I(S)` for convex `S`. -/
theorem IsAddConvex.first_gap_notMem_localDiffSet {S : Finset α} (hS : S.IsAddConvex)
    {I : Finset ℕ} (hI : ∀ d ∈ I, 2 ≤ d) (hcard : 2 ≤ #S) :
    S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩ ∉ localDiffSet I S :=
  fun h ↦ (IsAddConvex.first_gap_lt_of_mem_localDiffSet hS hI hcard h).false

/-- Lower bound `#S ≤ #(localDiffUpTo 2 S)` for every additively convex finite set `S` with
`3 ≤ #S`. -/
theorem IsAddConvex.card_le_card_localDiffUpTo_two {S : Finset α} (hn : 3 ≤ #S)
    (hS : S.IsAddConvex) : #S ≤ #(localDiffUpTo 2 S) := by
  classical
  let w : α := S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 3, by omega⟩
  have hw_not : w ∉ localDiffUpTo 1 S := by
    simpa [w, show #S - 1 - 2 = #S - 3 by omega] using
      IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 1) (d := 2) (by omega) (by omega)
  have hw_mem : w ∈ localDiffUpTo 2 S := mem_localDiffUpTo_iff.mpr
    ⟨⟨#S - 1, by omega⟩, ⟨#S - 3, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
  have hcard := card_le_card (insert_subset_iff.mpr
    ⟨hw_mem, localDiffUpTo_mono_left (by omega : 1 ≤ 2) S⟩)
  rw [card_insert_of_notMem hw_not, IsAddConvex.card_localDiffUpTo_one hS] at hcard; omega

end OrderedAddCommGroup

/-! ### Higher `k`-Convexity and Counterexample to Unconditional Recursion -/

section HigherConvexity

variable {α : Type*} [LinearOrder α] [AddCommGroup α]

/-- Recursive higher additive convexity following Hanson–Roche-Newton–Rudnev: every finite set is
`0`-convex, and `S` is `(k + 1)`-convex if `S` is additively convex and `D_1(S)` is `k`-convex. -/
def IsKAddConvex : ℕ → Finset α → Prop
  | 0, _ => True
  | k + 1, S => S.IsAddConvex ∧ IsKAddConvex k (localDiffUpTo 1 S)

/-- Definitional recursion formula for `IsKAddConvex`. -/
theorem isKAddConvex_def (k : ℕ) (S : Finset α) :
    IsKAddConvex k S =
      match k with
      | 0 => True
      | k + 1 => S.IsAddConvex ∧ IsKAddConvex k (localDiffUpTo 1 S) := by cases k <;> rfl

@[simp]
theorem isKAddConvex_zero (S : Finset α) : IsKAddConvex 0 S := trivial

@[simp, grind =]
theorem isKAddConvex_succ_iff {k : ℕ} {S : Finset α} :
    IsKAddConvex (k + 1) S ↔ S.IsAddConvex ∧ IsKAddConvex k (localDiffUpTo 1 S) := Iff.rfl

/-- `1`-convexity coincides with ordinary additive convexity `Finset.IsAddConvex`. -/
theorem isKAddConvex_one_iff {S : Finset α} : IsKAddConvex 1 S ↔ S.IsAddConvex :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

/-- A finite set `S` is `2`-convex if and only if both `S` and `D_1(S)` are additively convex. -/
theorem isKAddConvex_two_iff {S : Finset α} :
    IsKAddConvex 2 S ↔ S.IsAddConvex ∧ (localDiffUpTo 1 S).IsAddConvex := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, isKAddConvex_succ_iff, isKAddConvex_one_iff]

/-- Higher convexity is downward closed in the order `k`. -/
theorem IsKAddConvex.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S : Finset α} (hS : IsKAddConvex k₂ S) :
    IsKAddConvex k₁ S := by
  induction k₁ generalizing k₂ S with
  | zero => exact trivial
  | succ k₁ ih => obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₂ = m + 1 := ⟨k₂ - 1, by omega⟩
                  exact ⟨hS.1, ih (by omega) hS.2⟩

/-- Every `k`-convex set with `1 ≤ k` is additively convex. -/
theorem IsKAddConvex.isAddConvex {k : ℕ} {S : Finset α} (hk : 1 ≤ k) (hS : IsKAddConvex k S) :
    S.IsAddConvex := isKAddConvex_one_iff.mp (hS.mono hk)

/-- Characterization of `2`-convexity on `Finset.univ.image f` for strictly monotone `f`. -/
theorem isKAddConvex_two_image_univ_iff [DecidableEq α] {n : ℕ} {f : Fin n → α}
    (hf : StrictMono f) :
    IsKAddConvex 2 (Finset.univ.image f) ↔
      (∀ (i : ℕ) (h : i + 2 < n),
        f ⟨i + 1, by omega⟩ - f ⟨i, by omega⟩ < f ⟨i + 2, h⟩ - f ⟨i + 1, by omega⟩) ∧
      (∀ (i : ℕ) (h : i + 3 < n),
        (f ⟨i + 2, by omega⟩ - f ⟨i + 1, by omega⟩) - (f ⟨i + 1, by omega⟩ - f ⟨i, by omega⟩) <
        (f ⟨i + 3, h⟩ - f ⟨i + 2, by omega⟩) - (f ⟨i + 2, by omega⟩ - f ⟨i + 1, by omega⟩)) := by
  rw [isKAddConvex_two_iff]
  refine (and_congr_right fun hS ↦ ?_).trans (and_congr_left' (isAddConvex_image_univ_iff hf))
  obtain ⟨hcard, hemb⟩ := orderEmbOfFin_image_univ hf
  let d : Fin (n - 1) → α := fun k ↦ f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩
  have hD1 : localDiffUpTo 1 (Finset.univ.image f) = Finset.univ.image d := by
    rw [localDiffUpTo_one_eq_singleton, localDiffSet_singleton_eq_image_fin le_rfl]
    ext z; simp only [mem_image, mem_univ, true_and, d]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩,
        by simpa only [hemb ⟨k.1 + 1, by omega⟩, hemb ⟨k.1, by omega⟩] using hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩,
        by simpa only [hemb ⟨k.1 + 1, by omega⟩, hemb ⟨k.1, by omega⟩] using hk⟩⟩
  rw [hD1, isAddConvex_image_univ_iff ((isAddConvex_image_univ_iff_strictMono_gap hf).mp hS)]
  exact ⟨fun h i hi ↦ h i (by omega), fun h i hi ↦ h i (by omega)⟩

/-- Characterization of `2`-convexity on `(Finset.range n).image f`. -/
theorem isKAddConvex_two_image_range_iff [DecidableEq α] {n : ℕ} {f : ℕ → α}
    (hf : ∀ i j, i < j → j < n → f i < f j) :
    IsKAddConvex 2 ((Finset.range n).image f) ↔
      (∀ i : ℕ, i + 2 < n → f (i + 1) - f i < f (i + 2) - f (i + 1)) ∧
      (∀ i : ℕ, i + 3 < n → (f (i + 2) - f (i + 1)) - (f (i + 1) - f i) <
          (f (i + 3) - f (i + 2)) - (f (i + 2) - f (i + 1))) := by
  let g : Fin n → α := fun i ↦ f i.1
  have himg : (Finset.range n).image f = Finset.univ.image g := by
    ext x; simp only [mem_image, mem_range, mem_univ, true_and, g]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ ↦ ⟨k.1, k.2, h⟩⟩
  rw [himg, isKAddConvex_two_image_univ_iff (fun i j hij ↦ hf i.1 j.1 hij j.2)]

end HigherConvexity

/-! ### Counterexample to Omitting `1`-Convexity in the Recursive Definition -/

section Counterexample

/-- Explicit 6-element real set `{0, 23, 40, 53, 63, 93}` with `D_1(S) = {10, 13, 17, 23, 30}`
additively convex of size `5`, yet `S` is not convex and `#D_3(S) = 7 < 6 + 2`. -/
noncomputable def naiveTwoConvexCounterexample : Finset ℝ := {0, 23, 40, 53, 63, 93}

/-- Definitional equality unfolding `naiveTwoConvexCounterexample`. -/
theorem naiveTwoConvexCounterexample_def :
    naiveTwoConvexCounterexample = ({0, 23, 40, 53, 63, 93} : Finset ℝ) := rfl

private def naiveCounterVec : Fin 6 → ℤ := ![0, 23, 40, 53, 63, 93]

private lemma strictMono_naiveCounterReal :
    StrictMono (fun i : Fin 6 ↦ (naiveCounterVec i : ℝ)) :=
  fun a b hab ↦ Int.cast_lt.mpr ((by decide : StrictMono naiveCounterVec) hab)

private lemma naiveTwoConvexCounterexample_eq_image :
    naiveTwoConvexCounterexample = Finset.univ.image (fun i : Fin 6 ↦ (naiveCounterVec i : ℝ)) := by
  ext x
  simp only [naiveTwoConvexCounterexample, mem_insert, mem_singleton, mem_image, mem_univ, true_and,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, naiveCounterVec]
  norm_num; tauto

private lemma localDiffUpTo_naiveTwoConvexCounterexample (i : ℕ) :
    localDiffUpTo i naiveTwoConvexCounterexample =
      (((Finset.univ : Finset (Fin 6 × Fin 6)).filter
        (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image
        (fun p ↦ naiveCounterVec p.1 - naiveCounterVec p.2)).image (Int.cast : ℤ → ℝ) := by
  rw [naiveTwoConvexCounterexample_eq_image,
    localDiffUpTo_image_univ strictMono_naiveCounterReal, image_image]
  congr 1; ext p; simp [Int.cast_sub]

/-- `naiveTwoConvexCounterexample` has cardinality `6`. -/
theorem card_naiveTwoConvexCounterexample : #naiveTwoConvexCounterexample = 6 := by
  rw [naiveTwoConvexCounterexample_eq_image,
    card_image_of_injective _ strictMono_naiveCounterReal.injective]; simp

/-- `D_1(naiveTwoConvexCounterexample)` has cardinality `5`. -/
theorem card_localDiffUpTo_one_naiveTwoConvexCounterexample :
    #(localDiffUpTo 1 naiveTwoConvexCounterexample) = 5 := by
  rw [localDiffUpTo_naiveTwoConvexCounterexample, card_image_of_injective _ Int.cast_injective]
  decide

/-- `D_1(naiveTwoConvexCounterexample) = {10, 13, 17, 23, 30}` is additively convex. -/
theorem isAddConvex_localDiffUpTo_one_naiveTwoConvexCounterexample :
    (localDiffUpTo 1 naiveTwoConvexCounterexample).IsAddConvex := by
  let g : Fin 5 → ℤ := ![10, 13, 17, 23, 30]
  have hg : StrictMono (fun k : Fin 5 ↦ (g k : ℝ)) :=
    fun a b hab ↦ Int.cast_lt.mpr ((by decide : StrictMono g) hab)
  have hd1 : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ 1)).image
      (fun p ↦ naiveCounterVec p.1 - naiveCounterVec p.2) = Finset.univ.image g := by decide
  rw [localDiffUpTo_naiveTwoConvexCounterexample, hd1, image_image,
    show (Int.cast : ℤ → ℝ) ∘ g = fun k : Fin 5 ↦ (g k : ℝ) from rfl, isAddConvex_image_univ_iff hg]
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> norm_num [g]

/-- `naiveTwoConvexCounterexample` is not additively convex. -/
theorem not_isAddConvex_naiveTwoConvexCounterexample :
    ¬ naiveTwoConvexCounterexample.IsAddConvex := by
  rw [naiveTwoConvexCounterexample_eq_image, isAddConvex_image_univ_iff strictMono_naiveCounterReal]
  push Not; refine ⟨0, by omega, ?_⟩; norm_num [naiveCounterVec]

/-- `#D_3(naiveTwoConvexCounterexample) = 7 < 6 + 2`. -/
theorem card_localDiffUpTo_three_naiveTwoConvexCounterexample :
    #(localDiffUpTo 3 naiveTwoConvexCounterexample) = 7 := by
  rw [localDiffUpTo_naiveTwoConvexCounterexample, card_image_of_injective _ Int.cast_injective]
  decide

end Counterexample

/-! ### Shifted Fibonacci Construction ((3)) -/

section FibonacciWitness

/-- The shifted Fibonacci set `{f_{i + 3} : i ∈ [1, n]} ⊆ ℝ`. -/
noncomputable def fibShiftFinset (n : ℕ) : Finset ℝ :=
  (Finset.Icc 1 n).image (fun i : ℕ ↦ (Nat.fib (i + 3) : ℝ))

/-- Definitional equality unfolding `fibShiftFinset`. -/
theorem fibShiftFinset_def (n : ℕ) :
    fibShiftFinset n = (Finset.Icc 1 n).image (fun i : ℕ ↦ (Nat.fib (i + 3) : ℝ)) := rfl

private lemma fibShiftFinset_eq_image_range (n : ℕ) :
    fibShiftFinset n = (Finset.range n).image (fun k : ℕ ↦ (Nat.fib (k + 4) : ℝ)) := by
  ext x; simp only [fibShiftFinset, mem_image, mem_Icc, mem_range]
  exact ⟨fun ⟨i, ⟨hi1, hin⟩, hx⟩ ↦ ⟨i - 1, by omega, by rwa [show i - 1 + 4 = i + 3 by omega]⟩,
    fun ⟨k, hk, hx⟩ ↦ ⟨k + 1, ⟨by omega, by omega⟩,
      by simpa only [show k + 1 + 3 = k + 4 by omega] using hx⟩⟩

private lemma strictMono_fib_add_four : StrictMono (fun k : ℕ ↦ (Nat.fib (k + 4) : ℝ)) :=
  fun i j hij ↦ Nat.cast_lt.mpr (Nat.fib_add_two_strictMono (a := i + 2) (b := j + 2) (by omega))

private lemma fib_cast_step (m : ℕ) :
    (Nat.fib (m + 2) : ℝ) - (Nat.fib (m + 1) : ℝ) = (Nat.fib m : ℝ) := by
  rw [Nat.fib_add_two]; push_cast; ring

/-- `fibShiftFinset n` has cardinality `n`. -/
@[simp]
theorem card_fibShiftFinset (n : ℕ) : #(fibShiftFinset n) = n := by
  rw [fibShiftFinset_eq_image_range,
    card_image_of_injective _ strictMono_fib_add_four.injective, card_range]

/-- `fibShiftFinset n` is `2`-convex for every `n : ℕ`. -/
theorem isKAddConvex_two_fibShiftFinset (n : ℕ) : IsKAddConvex 2 (fibShiftFinset n) := by
  rw [fibShiftFinset_eq_image_range,
    isKAddConvex_two_image_range_iff (fun i j hij _ ↦ strictMono_fib_add_four hij)]
  refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · have h1 := fib_cast_step (i + 3); have h2 := fib_cast_step (i + 4)
    simp only [show i + 3 + 2 = i + 1 + 4 by omega, show i + 3 + 1 = i + 4 by omega,
      show i + 4 + 2 = i + 2 + 4 by omega] at h1 h2
    rw [h1, h2]; exact Nat.cast_lt.mpr (Nat.fib_lt_fib_succ (by omega))
  · have h1 := fib_cast_step (i + 3); have h2 := fib_cast_step (i + 4)
    have h3 := fib_cast_step (i + 5)
    simp only [show i + 3 + 2 = i + 1 + 4 by omega, show i + 3 + 1 = i + 4 by omega,
      show i + 4 + 2 = i + 2 + 4 by omega, show i + 5 + 2 = i + 3 + 4 by omega] at h1 h2 h3
    rw [h2, h1, h3, fib_cast_step (i + 2), fib_cast_step (i + 3)]
    exact Nat.cast_lt.mpr (Nat.fib_lt_fib_succ (by omega))

/-- For `3 ≤ n`, `fibShiftFinset n` achieves `#(localDiffUpTo 2 (fibShiftFinset n)) = n`. -/
theorem card_localDiffUpTo_two_fibShiftFinset {n : ℕ} (hn : 3 ≤ n) :
    #(localDiffUpTo 2 (fibShiftFinset n)) = n := by
  have heq : localDiffUpTo 2 (fibShiftFinset n) =
      (Finset.Icc 3 (n + 2)).image (fun m : ℕ ↦ (Nat.fib m : ℝ)) := by
    rw [fibShiftFinset_eq_image_range]; ext z
    rw [mem_localDiffUpTo_image_range_iff (fun i j hij _ ↦ strictMono_fib_add_four hij)]
    simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨x, y, hyx, hxn, hle, hz⟩ ↦ ?_, fun ⟨m, ⟨hm3, hmn⟩, hz⟩ ↦ ?_⟩
    · rcases (show x = y + 1 ∨ x = y + 2 by omega) with rfl | rfl
      · exact ⟨y + 3, ⟨by omega, by omega⟩, by
          simpa only [show y + 3 + 2 = y + 1 + 4 by omega, show y + 3 + 1 = y + 4 by omega,
            ← fib_cast_step (y + 3)] using hz⟩
      · refine ⟨y + 5, ⟨by omega, by omega⟩, ?_⟩
        have h : (Nat.fib (y + 2 + 4) : ℝ) - (Nat.fib (y + 4) : ℝ) = (Nat.fib (y + 5) : ℝ) := by
          rw [show y + 2 + 4 = (y + 4) + 2 by omega, Nat.fib_add_two]; push_cast; ring
        rwa [← h]
    · by_cases hm : m ≤ n + 1
      · exact ⟨m - 2, m - 3, by omega, by omega, by omega, by
          simpa only [show m - 2 + 4 = m + 2 by omega, show m - 3 + 4 = m + 1 by omega,
            fib_cast_step m] using hz⟩
      · obtain rfl : m = n + 2 := by omega
        refine ⟨n - 1, n - 3, by omega, by omega, by omega, ?_⟩
        rw [show n - 1 + 4 = (n + 1) + 2 by omega, show n - 3 + 4 = n + 1 by omega,
          Nat.fib_add_two]; push_cast; linarith
  rw [heq, card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a ha b hb hab
    rw [mem_coe, mem_Icc] at ha hb
    have hnat : Nat.fib a = Nat.fib b := Nat.cast_injective hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hnat ((Nat.fib_lt_fib (by omega)).mpr hlt).ne
    · rfl
    · exact absurd hnat ((Nat.fib_lt_fib (by omega)).mpr hgt).ne'

end FibonacciWitness

/-! ### Extremal Families `S(n)`, `S^2(n)` and Minimum Local Difference Functions -/

section Extremal

/-- The family `S(n)` of all additively convex subsets of `ℝ` of cardinality `n`. -/
def convexFinsets (n : ℕ) : Set (Finset ℝ) := {S : Finset ℝ | #S = n ∧ S.IsAddConvex}

/-- Definitional equality unfolding `convexFinsets`. -/
theorem convexFinsets_def (n : ℕ) : convexFinsets n = {S : Finset ℝ | #S = n ∧ S.IsAddConvex} := rfl

@[simp, grind =]
theorem mem_convexFinsets_iff {n : ℕ} {S : Finset ℝ} :
    S ∈ convexFinsets n ↔ #S = n ∧ S.IsAddConvex := Iff.rfl

/-- `convexFinsets n` is nonempty for every `n : ℕ`. -/
theorem convexFinsets_nonempty (n : ℕ) : (convexFinsets n).Nonempty :=
  ⟨geomTwoFinset n, card_geomTwoFinset n, isAddConvex_geomTwoFinset n⟩

/-- The family `S^2(n)` of all `2`-convex subsets of `ℝ` of cardinality `n`. -/
def twoConvexFinsets (n : ℕ) : Set (Finset ℝ) := {S : Finset ℝ | #S = n ∧ IsKAddConvex 2 S}

/-- Definitional equality unfolding `twoConvexFinsets`. -/
theorem twoConvexFinsets_def (n : ℕ) :
    twoConvexFinsets n = {S : Finset ℝ | #S = n ∧ IsKAddConvex 2 S} := rfl

@[simp, grind =]
theorem mem_twoConvexFinsets_iff {n : ℕ} {S : Finset ℝ} :
    S ∈ twoConvexFinsets n ↔ #S = n ∧ IsKAddConvex 2 S := Iff.rfl

/-- Every `2`-convex set of size `n` is a convex set of size `n`: `S^2(n) ⊆ S(n)`. -/
theorem twoConvexFinsets_subset_convexFinsets (n : ℕ) : twoConvexFinsets n ⊆ convexFinsets n :=
  fun _ ⟨hc, h2⟩ ↦ ⟨hc, h2.isAddConvex (by omega)⟩

/-- `twoConvexFinsets n` is nonempty for every `n : ℕ`. -/
theorem twoConvexFinsets_nonempty (n : ℕ) : (twoConvexFinsets n).Nonempty :=
  ⟨fibShiftFinset n, card_fibShiftFinset n, isKAddConvex_two_fibShiftFinset n⟩

/-- Minimum size `D_i(n) = min { |D_i(S)| : S ∈ S(n) }` over all convex sets of size `n`. -/
noncomputable def minLocalDiff (i n : ℕ) : ℕ :=
  sInf ((fun S ↦ #(localDiffUpTo i S)) '' convexFinsets n)

/-- Definitional equality unfolding `Finset.minLocalDiff`. -/
theorem minLocalDiff_def (i n : ℕ) :
    minLocalDiff i n = sInf ((fun S ↦ #(localDiffUpTo i S)) '' convexFinsets n) := rfl

/-- Minimum size `D_I(n) = min { |D_I(S)| : S ∈ S(n) }` over all convex sets of size `n`. -/
noncomputable def minLocalDiffSet (I : Finset ℕ) (n : ℕ) : ℕ :=
  sInf ((fun S ↦ #(localDiffSet I S)) '' convexFinsets n)

/-- Definitional equality unfolding `Finset.minLocalDiffSet`. -/
theorem minLocalDiffSet_def (I : Finset ℕ) (n : ℕ) :
    minLocalDiffSet I n = sInf ((fun S ↦ #(localDiffSet I S)) '' convexFinsets n) := rfl

/-- Minimum size `D_i^2(n) = min { |D_i(S)| : S ∈ S^2(n) }` over all `2`-convex sets of size `n`. -/
noncomputable def minLocalDiffTwoConvex (i n : ℕ) : ℕ :=
  sInf ((fun S ↦ #(localDiffUpTo i S)) '' twoConvexFinsets n)

/-- Definitional equality unfolding `Finset.minLocalDiffTwoConvex`. -/
theorem minLocalDiffTwoConvex_def (i n : ℕ) :
    minLocalDiffTwoConvex i n = sInf ((fun S ↦ #(localDiffUpTo i S)) '' twoConvexFinsets n) := rfl

/-- Upper bound `D_i(n) ≤ #D_i(S)` for any `S ∈ S(n)`. -/
theorem minLocalDiff_le_of_mem {i n : ℕ} {S : Finset ℝ} (hS : S ∈ convexFinsets n) :
    minLocalDiff i n ≤ #(localDiffUpTo i S) := Nat.sInf_le ⟨S, hS, rfl⟩

/-- `D_i(n)` is attained by some `S ∈ S(n)`. -/
theorem exists_mem_convexFinsets_eq_minLocalDiff (i n : ℕ) :
    ∃ S ∈ convexFinsets n, #(localDiffUpTo i S) = minLocalDiff i n :=
  Nat.sInf_mem ((convexFinsets_nonempty n).image _)

/-- Universal lower-bound characterization of `D_i(n)`. -/
theorem le_minLocalDiff_iff {i n m : ℕ} :
    m ≤ minLocalDiff i n ↔ ∀ S ∈ convexFinsets n, m ≤ #(localDiffUpTo i S) :=
  ⟨fun hm _ hS ↦ hm.trans (minLocalDiff_le_of_mem hS), fun h ↦ by
    obtain ⟨S, hS, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiff i n; exact hEq ▸ h S hS⟩

/-- Upper bound `D_I(n) ≤ #D_I(S)` for any `S ∈ S(n)`. -/
theorem minLocalDiffSet_le_of_mem {I : Finset ℕ} {n : ℕ} {S : Finset ℝ}
    (hS : S ∈ convexFinsets n) : minLocalDiffSet I n ≤ #(localDiffSet I S) :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- `D_I(n)` is attained by some `S ∈ S(n)`. -/
theorem exists_mem_convexFinsets_eq_minLocalDiffSet (I : Finset ℕ) (n : ℕ) :
    ∃ S ∈ convexFinsets n, #(localDiffSet I S) = minLocalDiffSet I n :=
  Nat.sInf_mem ((convexFinsets_nonempty n).image _)

/-- Universal lower-bound characterization of `D_I(n)`. -/
theorem le_minLocalDiffSet_iff {I : Finset ℕ} {n m : ℕ} :
    m ≤ minLocalDiffSet I n ↔ ∀ S ∈ convexFinsets n, m ≤ #(localDiffSet I S) :=
  ⟨fun hm _ hS ↦ hm.trans (minLocalDiffSet_le_of_mem hS), fun h ↦ by
    obtain ⟨S, hS, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiffSet I n; exact hEq ▸ h S hS⟩

/-- Upper bound `D_i^2(n) ≤ #D_i(S)` for any `S ∈ S^2(n)`. -/
theorem minLocalDiffTwoConvex_le_of_mem {i n : ℕ} {S : Finset ℝ} (hS : S ∈ twoConvexFinsets n) :
    minLocalDiffTwoConvex i n ≤ #(localDiffUpTo i S) := Nat.sInf_le ⟨S, hS, rfl⟩

/-- `D_i^2(n)` is attained by some `S ∈ S^2(n)`. -/
theorem exists_mem_twoConvexFinsets_eq_minLocalDiffTwoConvex (i n : ℕ) :
    ∃ S ∈ twoConvexFinsets n, #(localDiffUpTo i S) = minLocalDiffTwoConvex i n :=
  Nat.sInf_mem ((twoConvexFinsets_nonempty n).image _)

/-- Universal lower-bound characterization of `D_i^2(n)`. -/
theorem le_minLocalDiffTwoConvex_iff {i n m : ℕ} :
    m ≤ minLocalDiffTwoConvex i n ↔ ∀ S ∈ twoConvexFinsets n, m ≤ #(localDiffUpTo i S) :=
  ⟨fun hm _ hS ↦ hm.trans (minLocalDiffTwoConvex_le_of_mem hS), fun h ↦ by
    obtain ⟨S, hS, hEq⟩ := exists_mem_twoConvexFinsets_eq_minLocalDiffTwoConvex i n
    exact hEq ▸ h S hS⟩

/-- `D_i(n)` equals `D_{Icc 1 i}(n)`. -/
theorem minLocalDiff_eq_minLocalDiffSet (i n : ℕ) :
    minLocalDiff i n = minLocalDiffSet (Finset.Icc 1 i) n := by
  simp only [minLocalDiff_def, minLocalDiffSet_def, localDiffUpTo_eq_localDiffSet]

/-- Since `S^2(n) ⊆ S(n)`, `D_i(n) ≤ D_i^2(n)` for all `i, n : ℕ`. -/
theorem minLocalDiff_le_minLocalDiffTwoConvex (i n : ℕ) :
    minLocalDiff i n ≤ minLocalDiffTwoConvex i n :=
  le_minLocalDiffTwoConvex_iff.mpr fun _ hS ↦
    minLocalDiff_le_of_mem (twoConvexFinsets_subset_convexFinsets n hS)

/-- Monotonicity of `D_i(n)` in `i`. -/
theorem minLocalDiff_mono_left {i j : ℕ} (hij : i ≤ j) (n : ℕ) :
    minLocalDiff i n ≤ minLocalDiff j n :=
  le_minLocalDiff_iff.mpr fun S hS ↦
    (minLocalDiff_le_of_mem hS).trans (card_le_card (localDiffUpTo_mono_left hij S))

/-- Monotonicity of `D_I(n)` in `I`. -/
theorem minLocalDiffSet_mono_left {I₁ I₂ : Finset ℕ} (hI : I₁ ⊆ I₂) (n : ℕ) :
    minLocalDiffSet I₁ n ≤ minLocalDiffSet I₂ n :=
  le_minLocalDiffSet_iff.mpr fun S hS ↦
    (minLocalDiffSet_le_of_mem hS).trans (card_le_card (localDiffSet_mono_left hI S))

/-- Monotonicity of `D_i^2(n)` in `i`. -/
theorem minLocalDiffTwoConvex_mono_left {i j : ℕ} (hij : i ≤ j) (n : ℕ) :
    minLocalDiffTwoConvex i n ≤ minLocalDiffTwoConvex j n :=
  le_minLocalDiffTwoConvex_iff.mpr fun S hS ↦
    (minLocalDiffTwoConvex_le_of_mem hS).trans (card_le_card (localDiffUpTo_mono_left hij S))

/-! ### Exact Values of `D_1(n)`, `D_1^2(n)`, `D_2(n)`, and `D_2^2(n)` -/

/-- Exact value `D_1(n) = n - 1` for all `n : ℕ`. -/
@[simp]
theorem minLocalDiff_one (n : ℕ) : minLocalDiff 1 n = n - 1 := by
  obtain ⟨S, ⟨hc, hS⟩, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiff 1 n
  rw [← hEq, IsAddConvex.card_localDiffUpTo_one hS, hc]

/-- Non-truncated form `D_1(n) + 1 = n` for `1 ≤ n`. -/
theorem minLocalDiff_one_add_one {n : ℕ} (hn : 1 ≤ n) : minLocalDiff 1 n + 1 = n := by
  rw [minLocalDiff_one]; omega

/-- Exact value `D_1^2(n) = n - 1` for all `n : ℕ`. -/
@[simp]
theorem minLocalDiffTwoConvex_one (n : ℕ) : minLocalDiffTwoConvex 1 n = n - 1 := by
  obtain ⟨S, ⟨hc, hS⟩, hEq⟩ := exists_mem_twoConvexFinsets_eq_minLocalDiffTwoConvex 1 n
  rw [← hEq, IsAddConvex.card_localDiffUpTo_one (hS.isAddConvex (by omega)), hc]

/-- Non-truncated form `D_1^2(n) + 1 = n` for `1 ≤ n`. -/
theorem minLocalDiffTwoConvex_one_add_one {n : ℕ} (hn : 1 ≤ n) :
    minLocalDiffTwoConvex 1 n + 1 = n := by rw [minLocalDiffTwoConvex_one]; omega

/-- Exact value `D_2(n) = n` for all `n ≥ 3`. -/
theorem minLocalDiff_two {n : ℕ} (hn : 3 ≤ n) : minLocalDiff 2 n = n :=
  le_antisymm
    ((minLocalDiff_le_of_mem ⟨card_fibShiftFinset n,
      (isKAddConvex_two_fibShiftFinset n).isAddConvex (by omega)⟩).trans_eq
      (card_localDiffUpTo_two_fibShiftFinset hn))
    (le_minLocalDiff_iff.mpr fun _ ⟨hc, hS⟩ ↦
      hc ▸ IsAddConvex.card_le_card_localDiffUpTo_two (hc ▸ hn) hS)

/-- Exact value `D_2^2(n) = n` for all `n ≥ 3`. -/
theorem minLocalDiffTwoConvex_two {n : ℕ} (hn : 3 ≤ n) : minLocalDiffTwoConvex 2 n = n :=
  le_antisymm
    ((minLocalDiffTwoConvex_le_of_mem ⟨card_fibShiftFinset n,
      isKAddConvex_two_fibShiftFinset n⟩).trans_eq (card_localDiffUpTo_two_fibShiftFinset hn))
    ((minLocalDiff_two hn).symm.le.trans (minLocalDiff_le_minLocalDiffTwoConvex 2 n))

end Extremal

end Papers.arxiv_2304_00888
