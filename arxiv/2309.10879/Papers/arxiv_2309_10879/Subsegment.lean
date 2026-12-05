module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Seliutin, "On integration with
   respect to filter", arXiv:2309.10879, https://arxiv.org/abs/2309.10879v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10879.FilterIntegral

/-!
# Restriction of Tagged Partitions and Filter Integration on Subsegments

This module formalizes Section 5 of Dmytro Seliutin's *On integration with respect to filter*
(`arXiv:2309.10879v1`): restriction of tagged partitions `(Π, T) ∈ TP[a, b]` to a subinterval
`[α, β] ⊆ [a, b]` when `T ∩ (α, β) ≠ ∅`, gluing of complementary tagged partitions on `[a, α]`,
`[α, β]`, and `[β, b]`, the induced subsegment filter `F_{[α, β]}`, `[α, β]`-complemented
filters, and hereditary filter integrability on subsegments.

## Main declarations

- `Papers.arxiv_2309_10879.HasInteriorTag`: predicate `T ∩ (α, β) ≠ ∅` for `(Π, T) ∈ TP[a, b]`.
- `Papers.arxiv_2309_10879.restrictPartition`: restriction `(Π_{[α, β]}, T_{[α, β]}) ∈ TP[α, β]`
  of a tagged partition with at least one tag in `(α, β)`.
- `Papers.arxiv_2309_10879.appendPartition`: concatenation of tagged partitions on `[a, c]` and
  `[c, b]` with strictly separated boundary tags.
- `Papers.arxiv_2309_10879.restrictSet` and `Papers.arxiv_2309_10879.subsegmentFilter`: the
  restricted set `A_α^β` and induced filter `F_{[α, β]}` on `TP[α, β]`.
- `Papers.arxiv_2309_10879.IsSubsegmentComplemented`: `[α, β]`-complementedness of a filter `F`
  on `TP[a, b]`.
- `Papers.arxiv_2309_10879.filterIntegrable_subsegment`: if `F` is `[α, β]`-complemented for
  every `[α, β] ⊆ [a, b]` and `f` is `F`-integrable on `[a, b]`, then `f` is `F_{[α, β]}`-integrable
  on every `[α, β] ⊆ [a, b]`.

## Source correspondence

- Dmytro Seliutin, *On integration with respect to filter* (`arXiv:2309.10879v1`), Section 5
  (`main.tex`, lines 382–446): four-case restriction construction
  (lines 388–421), induced filter `F_{[α, β]}` (line 423), `[α, β]`-complementedness definition
  (lines 425–433), and subsegment integrability theorem (lines 437–439).

## Formalization Notes

- In `main.tex`, lines 392–421, the four-case set-theoretic
  formulas for `(Π_k, T_k)` omit the boundary cases `α ∈ Π` or `β ∈ Π` (where `Π ∩ (0, α)`,
  `Π ∩ (α, β)`, or `Π ∩ (β, 1)` can be empty so `min`/`max` is undefined) and contain typos on
  lines 416 (`\min\{\Pi \cap (\alpha)\}` and `[\beta, 1)`) and 419 (`[\beta, 1)`).
  `restrictPartition` implements the unified geometric restriction across all cases, and
  `restrictPartition_interior_node_iff` verifies exact agreement with the interior partition
  nodes whenever all extrema exist. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_10879

section SubsegmentRestriction

/-- `p : TaggedPartition a b` has at least one tag lying in the open interval `(α, β)`. -/
def HasInteriorTag {a b : ℝ} (α β : ℝ) (p : TaggedPartition a b) : Prop :=
  ∃ k : Fin p.n, (p.tags k : ℝ) ∈ Set.Ioo α β

theorem hasInteriorTag_def {a b : ℝ} (α β : ℝ) (p : TaggedPartition a b) :
    HasInteriorTag α β p ↔ ∃ k : Fin p.n, (p.tags k : ℝ) ∈ Set.Ioo α β :=
  Iff.rfl

private noncomputable def interiorIdxList {a b : ℝ} (α β : ℝ) (p : TaggedPartition a b) :
    List (Fin p.n) := by
  classical
  exact (List.finRange p.n).filter (fun k ↦ (p.tags k : ℝ) ∈ Set.Ioo α β)

private theorem interiorIdxList_pairwise {a b : ℝ} (α β : ℝ) (p : TaggedPartition a b) :
    (interiorIdxList α β p).Pairwise (· < ·) := by
  classical
  exact (List.pairwise_lt_finRange p.n).filter _

private theorem interiorIdxList_ne_nil {a b α β : ℝ} {p : TaggedPartition a b}
    (hp : HasInteriorTag α β p) : interiorIdxList α β p ≠ [] := by
  classical
  obtain ⟨k, hk⟩ := hp
  intro hnil
  have hmem : k ∈ interiorIdxList α β p :=
    List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hk⟩
  rw [hnil] at hmem
  cases hmem

private theorem interiorIdxList_mem_Ioo {a b α β : ℝ} (p : TaggedPartition a b)
    {k : Fin p.n} (hk : k ∈ interiorIdxList α β p) :
    (p.tags k : ℝ) ∈ Set.Ioo α β := by
  classical
  rw [interiorIdxList, List.mem_filter] at hk
  exact of_decide_eq_true hk.2

/-- Restriction of a tagged partition `p : TaggedPartition a b` with at least one tag in `(α, β)`
to the subsegment `[α, β] ⊆ [a, b]`. Its tags are the tags of `p` lying in `(α, β)`, and its
interior partition nodes are the right endpoints `ξ_{i_r}` separating consecutive interior tags. -/
noncomputable def restrictPartition {a b α β : ℝ} (_haα : a ≤ α) (_hβb : β ≤ b)
    (p : TaggedPartition a b) (hp : HasInteriorTag α β p) : TaggedPartition α β where
  n := (interiorIdxList α β p).length
  hn := List.length_pos_of_ne_nil (interiorIdxList_ne_nil hp)
  pts i :=
    if i.1 = 0 then α
    else if h : i.1 < (interiorIdxList α β p).length then
      p.pts ((interiorIdxList α β p)[i.1 - 1]).succ
    else β
  pts_zero := rfl
  pts_last := by
    have hne : (interiorIdxList α β p).length ≠ 0 :=
      (List.length_pos_of_ne_nil (interiorIdxList_ne_nil hp)).ne'
    simp [hne]
  pts_strictMono := by
    have hpair : (interiorIdxList α β p).Pairwise (· < ·) := interiorIdxList_pairwise α β p
    have hget_mono : ∀ (u v : ℕ) (hu : u < (interiorIdxList α β p).length)
        (hv : v < (interiorIdxList α β p).length), u < v →
        (interiorIdxList α β p)[u] < (interiorIdxList α β p)[v] :=
      fun u v hu hv huv ↦ (List.pairwise_iff_getElem.mp hpair) u v hu hv huv
    have hmem_Ioo : ∀ (u : ℕ) (hu : u < (interiorIdxList α β p).length),
        α < (p.tags (interiorIdxList α β p)[u] : ℝ) ∧
        (p.tags (interiorIdxList α β p)[u] : ℝ) < β :=
      fun u hu ↦ Set.mem_Ioo.mp (interiorIdxList_mem_Ioo p (List.getElem_mem hu))
    intro i j hij
    dsimp
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [hi0, ↓reduceIte, hj0]
      by_cases hjm : j.1 < (interiorIdxList α β p).length
      · simp only [hjm, ↓reduceDIte]
        have h0lt : 0 < (interiorIdxList α β p).length := by omega
        have hidx_le : (interiorIdxList α β p)[0] ≤ (interiorIdxList α β p)[j.1 - 1] := by
          by_cases hj1 : j.1 - 1 = 0
          · simp [hj1]
          · exact (hget_mono 0 (j.1 - 1) h0lt (by omega) (by omega)).le
        have hpt_le : p.pts ((interiorIdxList α β p)[0]).succ ≤
            p.pts ((interiorIdxList α β p)[j.1 - 1]).succ :=
          p.pts_strictMono.monotone (Fin.succ_le_succ_iff.mpr hidx_le)
        have htag_le : (p.tags (interiorIdxList α β p)[0] : ℝ) ≤
            p.pts ((interiorIdxList α β p)[0]).succ :=
          (Set.mem_Icc.mp (p.tags_mem (interiorIdxList α β p)[0])).2
        linarith [(hmem_Ioo 0 h0lt).1]
      · simp only [hjm, ↓reduceDIte]
        have h0lt : 0 < (interiorIdxList α β p).length :=
          List.length_pos_of_ne_nil (interiorIdxList_ne_nil hp)
        linarith [(hmem_Ioo 0 h0lt).1, (hmem_Ioo 0 h0lt).2]
    · have him : i.1 < (interiorIdxList α β p).length := by omega
      have hj0 : j.1 ≠ 0 := by omega
      simp only [hi0, ↓reduceIte, him, ↓reduceDIte, hj0]
      by_cases hjm : j.1 < (interiorIdxList α β p).length
      · simp only [hjm, ↓reduceDIte]
        have hlt_idx : (interiorIdxList α β p)[i.1 - 1] < (interiorIdxList α β p)[j.1 - 1] :=
          hget_mono (i.1 - 1) (j.1 - 1) (by omega) (by omega) (by omega)
        exact p.pts_strictMono (Fin.succ_lt_succ_iff.mpr hlt_idx)
      · simp only [hjm, ↓reduceDIte]
        have hj_eq : j.1 = (interiorIdxList α β p).length := by omega
        have hilast : i.1 - 1 < (interiorIdxList α β p).length - 1 := by omega
        have hlt_idx : (interiorIdxList α β p)[i.1 - 1] <
            (interiorIdxList α β p)[(interiorIdxList α β p).length - 1] :=
          hget_mono (i.1 - 1) ((interiorIdxList α β p).length - 1) (by omega) (by omega) hilast
        have hsucc_le : ((interiorIdxList α β p)[i.1 - 1]).succ ≤
            ((interiorIdxList α β p)[(interiorIdxList α β p).length - 1]).castSucc := by
          rw [Fin.le_def]
          simp only [Fin.val_succ, Fin.val_castSucc]
          exact hlt_idx
        have hpt_le : p.pts ((interiorIdxList α β p)[i.1 - 1]).succ ≤
            p.pts ((interiorIdxList α β p)[(interiorIdxList α β p).length - 1]).castSucc :=
          p.pts_strictMono.monotone hsucc_le
        have htag_ge :
            p.pts ((interiorIdxList α β p)[(interiorIdxList α β p).length - 1]).castSucc ≤
            (p.tags (interiorIdxList α β p)[(interiorIdxList α β p).length - 1] : ℝ) :=
          (Set.mem_Icc.mp
            (p.tags_mem (interiorIdxList α β p)[(interiorIdxList α β p).length - 1])).1
        have hlast_lt : (interiorIdxList α β p).length - 1 < (interiorIdxList α β p).length := by
          omega
        linarith [(hmem_Ioo ((interiorIdxList α β p).length - 1) hlast_lt).2]
  tags r :=
    ⟨(p.tags ((interiorIdxList α β p)[r.1]'(r.2)) : ℝ),
      Set.mem_Icc.mpr
        ⟨(Set.mem_Ioo.mp (interiorIdxList_mem_Ioo p (List.getElem_mem r.2))).1.le,
         (Set.mem_Ioo.mp (interiorIdxList_mem_Ioo p (List.getElem_mem r.2))).2.le⟩⟩
  tags_mem r := by
    have hpair : (interiorIdxList α β p).Pairwise (· < ·) := interiorIdxList_pairwise α β p
    have hget_mono : ∀ (u v : ℕ) (hu : u < (interiorIdxList α β p).length)
        (hv : v < (interiorIdxList α β p).length), u < v →
        (interiorIdxList α β p)[u] < (interiorIdxList α β p)[v] :=
      fun u v hu hv huv ↦ (List.pairwise_iff_getElem.mp hpair) u v hu hv huv
    have hmem_Ioo : ∀ (u : ℕ) (hu : u < (interiorIdxList α β p).length),
        α < (p.tags (interiorIdxList α β p)[u] : ℝ) ∧
        (p.tags (interiorIdxList α β p)[u] : ℝ) < β :=
      fun u hu ↦ Set.mem_Ioo.mp (interiorIdxList_mem_Ioo p (List.getElem_mem hu))
    apply Set.mem_Icc.mpr
    dsimp
    constructor
    · by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceIte]
        have h0lt : 0 < (interiorIdxList α β p).length := by omega
        exact (hmem_Ioo 0 h0lt).1.le
      · have hrm : r.1 < (interiorIdxList α β p).length := r.2
        simp only [hr0, ↓reduceIte, hrm, ↓reduceDIte]
        have hlt_idx : (interiorIdxList α β p)[r.1 - 1] < (interiorIdxList α β p)[r.1] :=
          hget_mono (r.1 - 1) r.1 (by omega) r.2 (by omega)
        have hsucc_le : ((interiorIdxList α β p)[r.1 - 1]).succ ≤
            ((interiorIdxList α β p)[r.1]).castSucc := by
          rw [Fin.le_def]
          simp only [Fin.val_succ, Fin.val_castSucc]
          exact hlt_idx
        exact (p.pts_strictMono.monotone hsucc_le).trans
          (Set.mem_Icc.mp (p.tags_mem (interiorIdxList α β p)[r.1])).1
    · by_cases hr1 : r.1 + 1 < (interiorIdxList α β p).length
      · simp only [hr1, ↓reduceDIte]
        exact (Set.mem_Icc.mp (p.tags_mem (interiorIdxList α β p)[r.1])).2
      · simp only [hr1, ↓reduceDIte]
        exact (hmem_Ioo r.1 r.2).2.le
  tags_strictMono := by
    have hpair : (interiorIdxList α β p).Pairwise (· < ·) := interiorIdxList_pairwise α β p
    intro i j hij
    change (p.tags (interiorIdxList α β p)[i.1] : ℝ) < (p.tags (interiorIdxList α β p)[j.1] : ℝ)
    have hlt_idx : (interiorIdxList α β p)[i.1] < (interiorIdxList α β p)[j.1] :=
      (List.pairwise_iff_getElem.mp hpair) i.1 j.1 i.2 j.2 hij
    exact Subtype.mk_lt_mk.mp (p.tags_strictMono hlt_idx)

/-- Every tag of `restrictPartition` lies strictly in `(α, β)`. -/
theorem restrictPartition_tags_mem_Ioo {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (p : TaggedPartition a b) (hp : HasInteriorTag α β p)
    (r : Fin (restrictPartition haα hβb p hp).n) :
    ((restrictPartition haα hβb p hp).tags r : ℝ) ∈ Set.Ioo α β := by
  dsimp [restrictPartition]
  exact interiorIdxList_mem_Ioo p (List.getElem_mem r.2)

/-- The image of the tags of `restrictPartition` in `ℝ` is precisely the set of tags of `p`
lying in `(α, β)`. -/
theorem restrictPartition_image_tags {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (p : TaggedPartition a b) (hp : HasInteriorTag α β p) :
    Set.range (fun r ↦ ((restrictPartition haα hβb p hp).tags r : ℝ)) =
      {x : ℝ | (∃ k : Fin p.n, (p.tags k : ℝ) = x) ∧ x ∈ Set.Ioo α β} := by
  classical
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, rfl⟩
    dsimp [restrictPartition]
    exact ⟨⟨(interiorIdxList α β p)[r.1], rfl⟩,
      interiorIdxList_mem_Ioo p (List.getElem_mem r.2)⟩
  · rintro ⟨⟨k, rfl⟩, hx⟩
    have hmem : k ∈ interiorIdxList α β p :=
      List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hx⟩
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨r, hr⟩, ?_⟩
    dsimp [restrictPartition]
    exact congrArg (fun idx ↦ (p.tags idx : ℝ)) hget

/-- Agreement with the four-case construction of `main.tex` lines 392–421: for every `x ∈ [α, β]`,
`x` is an interior partition node of `restrictPartition` if `x` is a partition node `ξ_i` of `p`
such that at least one tag of `p` in `(α, β)` lies strictly to the left of `ξ_i` and at least
one tag of `p` in `(α, β)` lies strictly to the right of `ξ_i` (and conversely with weak
inequalities). -/
theorem restrictPartition_interior_node_of_separated_tags {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (p : TaggedPartition a b) (hp : HasInteriorTag α β p) {x : ℝ}
    (hnode : ∃ i : Fin p.n, p.pts i.succ = x ∧
      (∃ k₁ : Fin p.n, (p.tags k₁ : ℝ) ∈ Set.Ioo α β ∧ (p.tags k₁ : ℝ) < x) ∧
      (∃ k₂ : Fin p.n, (p.tags k₂ : ℝ) ∈ Set.Ioo α β ∧ x < (p.tags k₂ : ℝ))) :
    ∃ r : Fin (restrictPartition haα hβb p hp).n, 0 < r.1 ∧
      (restrictPartition haα hβb p hp).pts ⟨r.1, by omega⟩ = x := by
  classical
  have hpair : (interiorIdxList α β p).Pairwise (· < ·) := interiorIdxList_pairwise α β p
  have hget_mono : ∀ (u v : ℕ) (hu : u < (interiorIdxList α β p).length)
      (hv : v < (interiorIdxList α β p).length), u < v →
      (interiorIdxList α β p)[u] < (interiorIdxList α β p)[v] :=
    fun u v hu hv huv ↦ (List.pairwise_iff_getElem.mp hpair) u v hu hv huv
  have hmem_Ioo : ∀ (u : ℕ) (hu : u < (interiorIdxList α β p).length),
      α < (p.tags (interiorIdxList α β p)[u] : ℝ) ∧
      (p.tags (interiorIdxList α β p)[u] : ℝ) < β :=
    fun u hu ↦ Set.mem_Ioo.mp (interiorIdxList_mem_Ioo p (List.getElem_mem hu))
  rcases hnode with ⟨i, rfl, ⟨k₁, hk₁_mem, hk₁_lt⟩, ⟨k₂, hk₂_mem, hk₂_gt⟩⟩
  have hk₁_in : k₁ ∈ interiorIdxList α β p :=
    List.mem_filter.mpr ⟨List.mem_finRange k₁, decide_eq_true hk₁_mem⟩
  have hk₂_in : k₂ ∈ interiorIdxList α β p :=
    List.mem_filter.mpr ⟨List.mem_finRange k₂, decide_eq_true hk₂_mem⟩
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_iff_getElem.mp hk₁_in
  obtain ⟨u₂, hu₂, rfl⟩ := List.mem_iff_getElem.mp hk₂_in
  have hle_i : (interiorIdxList α β p)[u₁] ≤ i := by
    by_contra hgt
    have hlt : i < (interiorIdxList α β p)[u₁] := lt_of_not_ge hgt
    have hsucc_le : i.succ ≤ ((interiorIdxList α β p)[u₁]).castSucc := by
      rw [Fin.le_def]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact Fin.lt_def.mp hlt
    have hpt_le : p.pts i.succ ≤ (p.tags (interiorIdxList α β p)[u₁] : ℝ) :=
      (p.pts_strictMono.monotone hsucc_le).trans
        (Set.mem_Icc.mp (p.tags_mem (interiorIdxList α β p)[u₁])).1
    linarith
  have hi_lt : i < (interiorIdxList α β p)[u₂] := by
    by_contra hle
    have hge : (interiorIdxList α β p)[u₂] ≤ i := le_of_not_gt hle
    have hsucc_le : ((interiorIdxList α β p)[u₂]).succ ≤ i.succ :=
      Fin.succ_le_succ_iff.mpr hge
    have hpt_ge : (p.tags (interiorIdxList α β p)[u₂] : ℝ) ≤ p.pts i.succ :=
      (Set.mem_Icc.mp (p.tags_mem (interiorIdxList α β p)[u₂])).2.trans
        (p.pts_strictMono.monotone hsucc_le)
    linarith
  have hi_mem : i ∈ interiorIdxList α β p := by
    by_cases heq : (interiorIdxList α β p)[u₁] = i
    · rw [← heq]
      exact List.getElem_mem hu₁
    · have hlt_i : (interiorIdxList α β p)[u₁] < i := lt_of_le_of_ne hle_i heq
      have hi_le_t : (p.tags i : ℝ) ≤ p.pts i.succ := (Set.mem_Icc.mp (p.tags_mem i)).2
      have hi_ge_t : p.pts ((interiorIdxList α β p)[u₁]).succ ≤ (p.tags i : ℝ) := by
        have hsucc_le : ((interiorIdxList α β p)[u₁]).succ ≤ i.castSucc := by
          rw [Fin.le_def]
          simp only [Fin.val_succ, Fin.val_castSucc]
          exact Fin.lt_def.mp hlt_i
        exact (p.pts_strictMono.monotone hsucc_le).trans (Set.mem_Icc.mp (p.tags_mem i)).1
      have hi_Ioo : (p.tags i : ℝ) ∈ Set.Ioo α β := Set.mem_Ioo.mpr
        ⟨lt_of_lt_of_le (hmem_Ioo u₁ hu₁).1
          ((Set.mem_Icc.mp (p.tags_mem (interiorIdxList α β p)[u₁])).2.trans hi_ge_t),
         lt_of_le_of_lt hi_le_t (hk₂_gt.trans (hmem_Ioo u₂ hu₂).2)⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi_Ioo⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hi_mem
  have hu_lt_u₂ : u < u₂ := by
    by_contra hge
    have hle_idx : (interiorIdxList α β p)[u₂] ≤ (interiorIdxList α β p)[u] := by
      by_cases heq : u = u₂
      · subst heq
        exact le_rfl
      · exact (hget_mono u₂ u hu₂ hu (by omega)).le
    exact not_lt_of_ge hle_idx hi_lt
  have hn_eq : (restrictPartition haα hβb p hp).n = (interiorIdxList α β p).length := rfl
  refine ⟨⟨u + 1, by omega⟩, Nat.succ_pos u, ?_⟩
  dsimp [restrictPartition]
  have hltL : u + 1 < (interiorIdxList α β p).length := by omega
  simp [hltL]

end SubsegmentRestriction

section PartitionGluing

/-- Concatenation of a tagged partition `p₁` of `[a, c]` and a tagged partition `p₂` of `[c, b]`
whose boundary tags are strictly separated (`t_{n₁}(p₁) < t₁(p₂)`). -/
@[expose] def appendPartition {a c b : ℝ} (p₁ : TaggedPartition a c) (p₂ : TaggedPartition c b)
    (hsep : (p₁.tags ⟨p₁.n - 1, Nat.sub_lt p₁.hn Nat.one_pos⟩ : ℝ) <
      (p₂.tags ⟨0, p₂.hn⟩ : ℝ)) : TaggedPartition a b where
  n := p₁.n + p₂.n
  hn := Nat.add_pos_left p₁.hn p₂.n
  pts i :=
    if h : i.1 < p₁.n + 1 then p₁.pts ⟨i.1, h⟩
    else p₂.pts ⟨i.1 - p₁.n, by omega⟩
  pts_zero := by
    have h0 : (0 : ℕ) < p₁.n + 1 := Nat.succ_pos p₁.n
    simp only [Fin.val_zero, h0, ↓reduceDIte]
    exact p₁.pts_zero
  pts_last := by
    have hn₂ : 0 < p₂.n := p₂.hn
    have hnot : ¬ (p₁.n + p₂.n < p₁.n + 1) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact p₂.pts_last
  pts_strictMono := by
    have hn₁ : 0 < p₁.n := p₁.hn
    have hn₂ : 0 < p₂.n := p₂.hn
    intro i j hij
    dsimp
    by_cases hi : i.1 < p₁.n + 1 <;> by_cases hj : j.1 < p₁.n + 1
    · simp only [hi, hj, ↓reduceDIte]
      exact p₁.pts_strictMono (Fin.mk_lt_mk.mpr hij)
    · simp only [hi, hj, ↓reduceDIte]
      have hle1 : p₁.pts ⟨i.1, hi⟩ ≤ c := by
        have hlast : (⟨i.1, hi⟩ : Fin (p₁.n + 1)) ≤ Fin.last p₁.n :=
          Fin.le_def.mpr (by dsimp; omega)
        exact (p₁.pts_strictMono.monotone hlast).trans p₁.pts_last.le
      have hlt2 : c < p₂.pts ⟨j.1 - p₁.n, by omega⟩ := by
        have hpos : (0 : Fin (p₂.n + 1)) < ⟨j.1 - p₁.n, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        exact p₂.pts_zero.symm.trans_lt (p₂.pts_strictMono hpos)
      exact hle1.trans_lt hlt2
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      exact p₂.pts_strictMono (Fin.mk_lt_mk.mpr (by omega))
  tags k :=
    if h : k.1 < p₁.n then
      ⟨(p₁.tags ⟨k.1, h⟩ : ℝ),
        Set.mem_Icc.mpr
          ⟨(Set.mem_Icc.mp (p₁.tags ⟨k.1, h⟩).2).1,
           (Set.mem_Icc.mp (p₁.tags ⟨k.1, h⟩).2).2.trans p₂.lt_end.le⟩⟩
    else
      ⟨(p₂.tags ⟨k.1 - p₁.n, by omega⟩ : ℝ),
        Set.mem_Icc.mpr
          ⟨p₁.lt_end.le.trans (Set.mem_Icc.mp (p₂.tags ⟨k.1 - p₁.n, by omega⟩).2).1,
           (Set.mem_Icc.mp (p₂.tags ⟨k.1 - p₁.n, by omega⟩).2).2⟩⟩
  tags_mem k := by
    have hn₁ : 0 < p₁.n := p₁.hn
    have hn₂ : 0 < p₂.n := p₂.hn
    apply Set.mem_Icc.mpr
    dsimp
    by_cases hk : k.1 < p₁.n
    · have hk1 : k.1 + 1 < p₁.n + 1 := by omega
      have hk0 : k.1 < p₁.n + 1 := by omega
      simp only [hk, hk1, hk0, ↓reduceDIte]
      exact Set.mem_Icc.mp (p₁.tags_mem ⟨k.1, hk⟩)
    · have hk1 : ¬ (k.1 + 1 < p₁.n + 1) := by omega
      have hsub : k.1 + 1 - p₁.n = k.1 - p₁.n + 1 := by omega
      have hmem2 := Set.mem_Icc.mp (p₂.tags_mem ⟨k.1 - p₁.n, by omega⟩)
      have hsucc : (⟨k.1 - p₁.n, by omega⟩ : Fin p₂.n).succ =
          ⟨k.1 + 1 - p₁.n, by omega⟩ := by
        ext
        simp [hsub]
      by_cases hk0 : k.1 < p₁.n + 1
      · simp only [hk, hk0, hk1, ↓reduceDIte]
        have hkeq : k.1 = p₁.n := by omega
        have hleft : p₁.pts ⟨k.1, hk0⟩ = p₂.pts ⟨k.1 - p₁.n, by omega⟩ := by
          have h1 : p₁.pts ⟨k.1, hk0⟩ = p₁.pts (Fin.last p₁.n) := by
            congr 1; ext; exact hkeq
          have h2 : p₂.pts ⟨k.1 - p₁.n, by omega⟩ = p₂.pts 0 := by
            congr 1; ext; dsimp; omega
          rw [h1, h2, p₁.pts_last, p₂.pts_zero]
        rw [hleft, ← hsucc]
        exact hmem2
      · simp only [hk, hk0, hk1, ↓reduceDIte]
        rw [← hsucc]
        exact hmem2
  tags_strictMono := by
    have hn₁ : 0 < p₁.n := p₁.hn
    have hn₂ : 0 < p₂.n := p₂.hn
    intro i j hij
    rw [Subtype.mk_lt_mk]
    by_cases hi : i.1 < p₁.n <;> by_cases hj : j.1 < p₁.n
    · simp only [hi, hj, ↓reduceDIte]
      exact Subtype.mk_lt_mk.mp (p₁.tags_strictMono (Fin.mk_lt_mk.mpr hij))
    · simp only [hi, hj, ↓reduceDIte]
      have hle1 : (p₁.tags ⟨i.1, hi⟩ : ℝ) ≤
          (p₁.tags ⟨p₁.n - 1, Nat.sub_lt p₁.hn Nat.one_pos⟩ : ℝ) :=
        Subtype.mk_le_mk.mp (p₁.tags_strictMono.monotone (Fin.le_def.mpr (by dsimp; omega)))
      have hle2 : (p₂.tags ⟨0, p₂.hn⟩ : ℝ) ≤ (p₂.tags ⟨j.1 - p₁.n, by omega⟩ : ℝ) :=
        Subtype.mk_le_mk.mp (p₂.tags_strictMono.monotone (Fin.le_def.mpr (by dsimp; omega)))
      linarith
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      exact Subtype.mk_lt_mk.mp (p₂.tags_strictMono (Fin.mk_lt_mk.mpr (by omega)))

@[simp]
theorem appendPartition_n {a c b : ℝ} (p₁ : TaggedPartition a c) (p₂ : TaggedPartition c b)
    (hsep : (p₁.tags ⟨p₁.n - 1, Nat.sub_lt p₁.hn Nat.one_pos⟩ : ℝ) <
      (p₂.tags ⟨0, p₂.hn⟩ : ℝ)) :
    (appendPartition p₁ p₂ hsep).n = p₁.n + p₂.n := rfl

/-- Riemann sum over `appendPartition p₁ p₂` splits as the sum of the Riemann sums over `p₁`
and `p₂`. -/
theorem riemannSum_appendPartition {a c b : ℝ}
    (p₁ : TaggedPartition a c) (p₂ : TaggedPartition c b)
    (hsep : (p₁.tags ⟨p₁.n - 1, Nat.sub_lt p₁.hn Nat.one_pos⟩ : ℝ) <
      (p₂.tags ⟨0, p₂.hn⟩ : ℝ))
    (f : Set.Icc a b → ℝ) :
    riemannSum f (appendPartition p₁ p₂ hsep) =
      riemannSum
        (fun t : Set.Icc a c ↦ f ⟨t.1, Set.mem_Icc.mpr
          ⟨(Set.mem_Icc.mp t.2).1, (Set.mem_Icc.mp t.2).2.trans p₂.lt_end.le⟩⟩) p₁ +
      riemannSum
        (fun t : Set.Icc c b ↦ f ⟨t.1, Set.mem_Icc.mpr
          ⟨p₁.lt_end.le.trans (Set.mem_Icc.mp t.2).1, (Set.mem_Icc.mp t.2).2⟩⟩) p₂ := by
  have hn₁ : 0 < p₁.n := p₁.hn
  have hn₂ : 0 < p₂.n := p₂.hn
  change ∑ k : Fin (p₁.n + p₂.n),
      (appendPartition p₁ p₂ hsep).subLength k * f ((appendPartition p₁ p₂ hsep).tags k) =
    (∑ k : Fin p₁.n, p₁.subLength k * f ⟨(p₁.tags k : ℝ), _⟩) +
    (∑ k : Fin p₂.n, p₂.subLength k * f ⟨(p₂.tags k : ℝ), _⟩)
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 < p₁.n := k.2
    have hk1 : k.1 + 1 < p₁.n + 1 := by omega
    have hk0 : k.1 < p₁.n + 1 := by omega
    have hlen : (appendPartition p₁ p₂ hsep).subLength (Fin.castAdd p₂.n k) = p₁.subLength k := by
      change (appendPartition p₁ p₂ hsep).pts (Fin.castAdd p₂.n k).succ -
        (appendPartition p₁ p₂ hsep).pts (Fin.castAdd p₂.n k).castSucc =
        p₁.pts k.succ - p₁.pts k.castSucc
      dsimp [appendPartition]
      simp only [hk1, hk0, ↓reduceDIte]
      rfl
    have htag : (appendPartition p₁ p₂ hsep).tags (Fin.castAdd p₂.n k) =
        ⟨(p₁.tags k : ℝ), Set.mem_Icc.mpr
          ⟨(Set.mem_Icc.mp (p₁.tags k).2).1,
           (Set.mem_Icc.mp (p₁.tags k).2).2.trans p₂.lt_end.le⟩⟩ := by
      ext
      dsimp [appendPartition]
      simp only [hk, ↓reduceDIte]
    rw [hlen, htag]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ¬ (p₁.n + k.1 < p₁.n) := by omega
    have hk1 : ¬ (p₁.n + k.1 + 1 < p₁.n + 1) := by omega
    have hlen : (appendPartition p₁ p₂ hsep).subLength (Fin.natAdd p₁.n k) = p₂.subLength k := by
      change (appendPartition p₁ p₂ hsep).pts (Fin.natAdd p₁.n k).succ -
        (appendPartition p₁ p₂ hsep).pts (Fin.natAdd p₁.n k).castSucc =
        p₂.pts k.succ - p₂.pts k.castSucc
      dsimp [appendPartition]
      have hsub1 : p₁.n + k.1 + 1 - p₁.n = k.1 + 1 := by omega
      have hsub0 : p₁.n + k.1 - p₁.n = k.1 := by omega
      by_cases hk0 : p₁.n + k.1 < p₁.n + 1
      · simp only [hk1, hk0, ↓reduceDIte, hsub1]
        have hkzero : k.1 = 0 := by omega
        have hleft : p₁.pts ⟨p₁.n + k.1, hk0⟩ = p₂.pts ⟨k.1, by omega⟩ := by
          have h1 : p₁.pts ⟨p₁.n + k.1, hk0⟩ = p₁.pts (Fin.last p₁.n) := by
            congr 1; ext; dsimp; omega
          have h2 : p₂.pts ⟨k.1, by omega⟩ = p₂.pts 0 := by
            congr 1; ext; exact hkzero
          rw [h1, h2, p₁.pts_last, p₂.pts_zero]
        rw [hleft]
        rfl
      · simp only [hk1, hk0, ↓reduceDIte, hsub1, hsub0]
        rfl
    have htag : (appendPartition p₁ p₂ hsep).tags (Fin.natAdd p₁.n k) =
        ⟨(p₂.tags k : ℝ), Set.mem_Icc.mpr
          ⟨p₁.lt_end.le.trans (Set.mem_Icc.mp (p₂.tags k).2).1,
           (Set.mem_Icc.mp (p₂.tags k).2).2⟩⟩ := by
      ext
      dsimp [appendPartition]
      simp only [hk, Nat.add_sub_cancel_left, ↓reduceDIte]
    rw [hlen, htag]

/-- Gluing of an optional left partition on `[a, α]`, a middle partition `pM` on `[α, β]` whose
tags lie strictly in `(α, β)`, and an optional right partition on `[β, b]` into a partition on
`[a, b]`. -/
noncomputable def glueSubsegment {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (pL : ∀ _ : a < α, TaggedPartition a α)
    (pM : TaggedPartition α β) (hpM : ∀ k : Fin pM.n, (pM.tags k : ℝ) ∈ Set.Ioo α β)
    (pR : ∀ _ : β < b, TaggedPartition β b) : TaggedPartition a b :=
  if ha : a < α then
    let pLM : TaggedPartition a β := appendPartition (pL ha) pM
      (lt_of_le_of_lt (Set.mem_Icc.mp ((pL ha).tags _).2).2
        (Set.mem_Ioo.mp (hpM ⟨0, pM.hn⟩)).1)
    if hb : β < b then
      appendPartition pLM (pR hb) (by
        have hn₁ : 0 < (pL ha).n := (pL ha).hn
        have hn₂ : 0 < pM.n := pM.hn
        have hlast : (pLM.tags ⟨pLM.n - 1, Nat.sub_lt pLM.hn Nat.one_pos⟩ : ℝ) =
            (pM.tags ⟨pM.n - 1, Nat.sub_lt pM.hn Nat.one_pos⟩ : ℝ) := by
          have hnot : ¬ ((pL ha).n + pM.n - 1 < (pL ha).n) := by omega
          simp only [pLM, appendPartition, hnot, ↓reduceDIte]
          congr 2
          ext
          dsimp
          omega
        rw [hlast]
        exact lt_of_lt_of_le
          (Set.mem_Ioo.mp (hpM ⟨pM.n - 1, Nat.sub_lt pM.hn Nat.one_pos⟩)).2
          (Set.mem_Icc.mp ((pR hb).tags ⟨0, (pR hb).hn⟩).2).1)
    else
      have hβeq : β = b := le_antisymm hβb (le_of_not_gt hb)
      hβeq ▸ pLM
  else
    have haeq : a = α := le_antisymm haα (le_of_not_gt ha)
    let pM' : TaggedPartition a β := haeq ▸ pM
    if hb : β < b then
      appendPartition pM' (pR hb) (by
        subst haeq
        exact lt_of_lt_of_le
          (Set.mem_Ioo.mp (hpM ⟨pM.n - 1, Nat.sub_lt pM.hn Nat.one_pos⟩)).2
          (Set.mem_Icc.mp ((pR hb).tags ⟨0, (pR hb).hn⟩).2).1)
    else
      have hβeq : β = b := le_antisymm hβb (le_of_not_gt hb)
      hβeq ▸ pM'

/-- Difference of Riemann sums of two glued partitions sharing the same left and right pieces
equals the difference of Riemann sums on the middle subsegment `[α, β]`. -/
theorem riemannSum_glueSubsegment_sub {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (pL : ∀ _ : a < α, TaggedPartition a α)
    (pM₁ pM₂ : TaggedPartition α β)
    (hpM₁ : ∀ k : Fin pM₁.n, (pM₁.tags k : ℝ) ∈ Set.Ioo α β)
    (hpM₂ : ∀ k : Fin pM₂.n, (pM₂.tags k : ℝ) ∈ Set.Ioo α β)
    (pR : ∀ _ : β < b, TaggedPartition β b)
    (f : Set.Icc a b → ℝ) :
    riemannSum f (glueSubsegment haα hβb pL pM₁ hpM₁ pR) -
      riemannSum f (glueSubsegment haα hβb pL pM₂ hpM₂ pR) =
    riemannSum
      (fun t : Set.Icc α β ↦ f ⟨t.1, Set.mem_Icc.mpr
        ⟨haα.trans (Set.mem_Icc.mp t.2).1, (Set.mem_Icc.mp t.2).2.trans hβb⟩⟩) pM₁ -
    riemannSum
      (fun t : Set.Icc α β ↦ f ⟨t.1, Set.mem_Icc.mpr
        ⟨haα.trans (Set.mem_Icc.mp t.2).1, (Set.mem_Icc.mp t.2).2.trans hβb⟩⟩) pM₂ := by
  by_cases ha : a < α
  · by_cases hb : β < b
    · simp only [glueSubsegment, ha, hb, ↓reduceDIte]
      rw [riemannSum_appendPartition, riemannSum_appendPartition,
        riemannSum_appendPartition, riemannSum_appendPartition]
      ring
    · have hβeq : β = b := le_antisymm hβb (le_of_not_gt hb)
      subst hβeq
      simp only [glueSubsegment, ha, lt_irrefl, ↓reduceDIte]
      rw [riemannSum_appendPartition, riemannSum_appendPartition]
      ring
  · have haeq : a = α := le_antisymm haα (le_of_not_gt ha)
    subst haeq
    by_cases hb : β < b
    · simp only [glueSubsegment, lt_irrefl, hb, ↓reduceDIte]
      rw [riemannSum_appendPartition, riemannSum_appendPartition]
      ring
    · have hβeq : β = b := le_antisymm hβb (le_of_not_gt hb)
      subst hβeq
      simp [glueSubsegment]

end PartitionGluing

section SubsegmentFilter

/-- Restricted set `A_α^β = {restrictPartition p | p ∈ A, HasInteriorTag α β p}` on `TP[α, β]`. -/
noncomputable def restrictSet {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (A : Set (TaggedPartition a b)) : Set (TaggedPartition α β) :=
  {q | ∃ (p : TaggedPartition a b) (hp : HasInteriorTag α β p),
    p ∈ A ∧ restrictPartition haα hβb p hp = q}

theorem mem_restrictSet_iff {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    {A : Set (TaggedPartition a b)} {q : TaggedPartition α β} :
    q ∈ restrictSet haα hβb A ↔
      ∃ (p : TaggedPartition a b) (hp : HasInteriorTag α β p),
        p ∈ A ∧ restrictPartition haα hβb p hp = q :=
  Iff.rfl

/-- Every partition in `restrictSet haα hβb A` has all its tags strictly inside `(α, β)`. -/
theorem restrictSet_tags_mem_Ioo {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    {A : Set (TaggedPartition a b)} {q : TaggedPartition α β}
    (hq : q ∈ restrictSet haα hβb A) (k : Fin q.n) :
    (q.tags k : ℝ) ∈ Set.Ioo α β := by
  obtain ⟨p, hp, _, rfl⟩ := hq
  exact restrictPartition_tags_mem_Ioo haα hβb p hp k

/-- Induced subsegment filter `F_{[α, β]}` on `TP[α, β]` generated by `{A_α^β : A ∈ F}`. -/
noncomputable def subsegmentFilter {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (F : Filter (TaggedPartition a b)) : Filter (TaggedPartition α β) where
  sets := {S | ∃ A ∈ F, restrictSet haα hβb A ⊆ S}
  univ_sets := ⟨Set.univ, Filter.univ_mem, Set.subset_univ _⟩
  sets_of_superset := by
    rintro S T ⟨A, hA, hsub⟩ hST
    exact ⟨A, hA, hsub.trans hST⟩
  inter_sets := by
    rintro S T ⟨A₁, hA₁, hsub₁⟩ ⟨A₂, hA₂, hsub₂⟩
    refine ⟨A₁ ∩ A₂, F.inter_sets hA₁ hA₂, fun q hq ↦ ?_⟩
    obtain ⟨p, hp, ⟨hp₁, hp₂⟩, rfl⟩ := hq
    exact ⟨hsub₁ ⟨p, hp, hp₁, rfl⟩, hsub₂ ⟨p, hp, hp₂, rfl⟩⟩

theorem mem_subsegmentFilter_iff {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    {F : Filter (TaggedPartition a b)} {S : Set (TaggedPartition α β)} :
    S ∈ subsegmentFilter haα hβb F ↔ ∃ A ∈ F, restrictSet haα hβb A ⊆ S :=
  Iff.rfl

/-- When every `A ∈ F` contains a partition with a tag in `(α, β)`, `subsegmentFilter haα hβb F`
is a proper filter (`NeBot`). -/
theorem subsegmentFilter_neBot {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    {F : Filter (TaggedPartition a b)}
    (hnonempty : ∀ A ∈ F, ∃ p ∈ A, HasInteriorTag α β p) :
    (subsegmentFilter haα hβb F).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set (TaggedPartition α β)) ∈ subsegmentFilter haα hβb F := by
    rw [hbot]
    trivial
  obtain ⟨A, hA, hsub⟩ := (mem_subsegmentFilter_iff haα hβb).mp hempty
  obtain ⟨p, hpA, hp⟩ := hnonempty A hA
  exact hsub ⟨p, hp, hpA, rfl⟩

/-- A filter `F` on `TP[a, b]` is *`[α, β]`-complemented* (`main.tex` lines 425–433) if for every
`A ∈ F` and every pair `p₁, p₂ ∈ A_α^β`, there exist complementary partitions on `[a, α]` (when
`a < α`) and `[β, b]` (when `β < b`) whose gluings with `p₁` and `p₂` both belong to `A`. -/
def IsSubsegmentComplemented {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (F : Filter (TaggedPartition a b)) : Prop :=
  ∀ A ∈ F, ∀ (p₁ : TaggedPartition α β) (hp₁ : p₁ ∈ restrictSet haα hβb A)
    (p₂ : TaggedPartition α β) (hp₂ : p₂ ∈ restrictSet haα hβb A),
    ∃ (pL : ∀ _ : a < α, TaggedPartition a α) (pR : ∀ _ : β < b, TaggedPartition β b),
      glueSubsegment haα hβb pL p₁ (restrictSet_tags_mem_Ioo haα hβb hp₁) pR ∈ A ∧
      glueSubsegment haα hβb pL p₂ (restrictSet_tags_mem_Ioo haα hβb hp₂) pR ∈ A

theorem isSubsegmentComplemented_def {a b α β : ℝ} (haα : a ≤ α) (hβb : β ≤ b)
    (F : Filter (TaggedPartition a b)) :
    IsSubsegmentComplemented haα hβb F ↔
      ∀ A ∈ F, ∀ (p₁ : TaggedPartition α β) (hp₁ : p₁ ∈ restrictSet haα hβb A)
        (p₂ : TaggedPartition α β) (hp₂ : p₂ ∈ restrictSet haα hβb A),
        ∃ (pL : ∀ _ : a < α, TaggedPartition a α) (pR : ∀ _ : β < b, TaggedPartition β b),
          glueSubsegment haα hβb pL p₁ (restrictSet_tags_mem_Ioo haα hβb hp₁) pR ∈ A ∧
          glueSubsegment haα hβb pL p₂ (restrictSet_tags_mem_Ioo haα hβb hp₂) pR ∈ A :=
  Iff.rfl

/-- Subsegment integrability theorem (`main.tex` lines 437–439): if `F` is `[α, β]`-complemented
for every `[α, β] ⊆ [a, b]` (`a ≤ α < β ≤ b`) and `f : [a, b] → ℝ` is `F`-integrable on `[a, b]`,
then for every `[α, β] ⊆ [a, b]` the restriction of `f` to `[α, β]` is `F_{[α, β]}`-integrable. -/
theorem filterIntegrable_subsegment {a b : ℝ} {F : Filter (TaggedPartition a b)}
    {f : Set.Icc a b → ℝ}
    (hcomp : ∀ {α β : ℝ} (haα : a ≤ α) (_hαβ : α < β) (hβb : β ≤ b),
      IsSubsegmentComplemented haα hβb F)
    (hf : FilterIntegrable F f)
    {α β : ℝ} (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) :
    FilterIntegrable (subsegmentFilter haα hβb F)
      (fun t : Set.Icc α β ↦ f ⟨t.1, Set.mem_Icc.mpr
        ⟨haα.trans (Set.mem_Icc.mp t.2).1, (Set.mem_Icc.mp t.2).2.trans hβb⟩⟩) := by
  let fSub : Set.Icc α β → ℝ :=
    fun t ↦ f ⟨t.1, Set.mem_Icc.mpr
      ⟨haα.trans (Set.mem_Icc.mp t.2).1, (Set.mem_Icc.mp t.2).2.trans hβb⟩⟩
  by_cases hnonempty : ∀ A ∈ F, ∃ p ∈ A, HasInteriorTag α β p
  · have hcauchy_set : ∀ ε : ℝ, 0 < ε →
        ∃ A ∈ F, ∀ p₁ ∈ restrictSet haα hβb A, ∀ p₂ ∈ restrictSet haα hβb A,
          |riemannSum fSub p₁ - riemannSum fSub p₂| < ε := by
      intro ε hε
      obtain ⟨I, hI⟩ := hf
      have hA : {p | dist (riemannSum f p) I < ε / 2} ∈ F :=
        Metric.tendsto_nhds.mp hI (ε / 2) (half_pos hε)
      refine ⟨{p | dist (riemannSum f p) I < ε / 2}, hA, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
      obtain ⟨pL, pR, hmem₁, hmem₂⟩ := hcomp haα hαβ hβb _ hA p₁ hp₁ p₂ hp₂
      change dist (riemannSum f (glueSubsegment haα hβb pL p₁
        (restrictSet_tags_mem_Ioo haα hβb hp₁) pR)) I < ε / 2 at hmem₁
      change dist (riemannSum f (glueSubsegment haα hβb pL p₂
        (restrictSet_tags_mem_Ioo haα hβb hp₂) pR)) I < ε / 2 at hmem₂
      rw [Real.dist_eq] at hmem₁ hmem₂
      have hdiff := riemannSum_glueSubsegment_sub haα hβb pL p₁ p₂
        (restrictSet_tags_mem_Ioo haα hβb hp₁) (restrictSet_tags_mem_Ioo haα hβb hp₂) pR f
      have hbound : |riemannSum fSub p₁ - riemannSum fSub p₂| ≤
          |riemannSum f (glueSubsegment haα hβb pL p₁
            (restrictSet_tags_mem_Ioo haα hβb hp₁) pR) - I| +
          |riemannSum f (glueSubsegment haα hβb pL p₂
            (restrictSet_tags_mem_Ioo haα hβb hp₂) pR) - I| := by
        rw [← hdiff]
        calc
          |riemannSum f (glueSubsegment haα hβb pL p₁ _ pR) -
              riemannSum f (glueSubsegment haα hβb pL p₂ _ pR)| =
              |(riemannSum f (glueSubsegment haα hβb pL p₁ _ pR) - I) -
                (riemannSum f (glueSubsegment haα hβb pL p₂ _ pR) - I)| := by ring_nf
          _ ≤ |riemannSum f (glueSubsegment haα hβb pL p₁ _ pR) - I| +
                |riemannSum f (glueSubsegment haα hβb pL p₂ _ pR) - I| := abs_sub _ _
      linarith
    have hchooseA : ∀ m : ℕ, ∃ A ∈ F,
        ∀ p₁ ∈ restrictSet haα hβb A, ∀ p₂ ∈ restrictSet haα hβb A,
          |riemannSum fSub p₁ - riemannSum fSub p₂| < 1 / ((m : ℝ) + 1) :=
      fun m ↦ hcauchy_set (1 / ((m : ℝ) + 1)) (by positivity)
    let Aseq : ℕ → Set (TaggedPartition a b) := fun m ↦ (hchooseA m).choose
    have hAseq_mem : ∀ m : ℕ, Aseq m ∈ F := fun m ↦ (hchooseA m).choose_spec.1
    have hAseq_spec : ∀ m : ℕ, ∀ p₁ ∈ restrictSet haα hβb (Aseq m),
        ∀ p₂ ∈ restrictSet haα hβb (Aseq m),
        |riemannSum fSub p₁ - riemannSum fSub p₂| < 1 / ((m : ℝ) + 1) :=
      fun m ↦ (hchooseA m).choose_spec.2
    let Bseq : ℕ → Set (TaggedPartition a b) :=
      Nat.rec (Aseq 0) (fun m prev ↦ prev ∩ Aseq (m + 1))
    have hBseq_mem : ∀ m : ℕ, Bseq m ∈ F := by
      intro m
      induction m with
      | zero => exact hAseq_mem 0
      | succ m ih => exact F.inter_sets ih (hAseq_mem (m + 1))
    have hBseq_sub_A : ∀ m : ℕ, Bseq m ⊆ Aseq m := by
      intro m
      cases m with
      | zero => exact Set.Subset.rfl
      | succ m => exact Set.inter_subset_right
    have hBseq_anti : Antitone Bseq := by
      refine antitone_nat_of_succ_le fun m ↦ ?_
      exact Set.inter_subset_left
    have hchoose_p : ∀ m : ℕ, ∃ q : TaggedPartition α β, q ∈ restrictSet haα hβb (Bseq m) := by
      intro m
      obtain ⟨p, hpB, hp⟩ := hnonempty (Bseq m) (hBseq_mem m)
      exact ⟨restrictPartition haα hβb p hp, p, hp, hpB, rfl⟩
    let qseq : ℕ → TaggedPartition α β := fun m ↦ (hchoose_p m).choose
    have hqseq_mem : ∀ m : ℕ, qseq m ∈ restrictSet haα hβb (Bseq m) :=
      fun m ↦ (hchoose_p m).choose_spec
    have hqseq_in_A : ∀ {m n : ℕ}, m ≤ n → qseq n ∈ restrictSet haα hβb (Aseq m) := by
      intro m n hmn
      rcases hqseq_mem n with ⟨p, hp, hpB, hpeq⟩
      rw [← hpeq]
      exact ⟨p, hp, hBseq_sub_A m (hBseq_anti hmn hpB), rfl⟩
    have hcauchy : CauchySeq (fun m : ℕ ↦ riemannSum fSub (qseq m)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hlt := hAseq_spec N (qseq m) (hqseq_in_A hm) (qseq n) (hqseq_in_A hn)
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hinv_lt : 1 / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hN_pos]
        rw [div_lt_iff₀ hε] at hN
        nlinarith
      exact hlt.trans hinv_lt
    obtain ⟨I, hI⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨I, ?_⟩
    rw [filterIntegrableAt_def, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_atTop] at hI
    obtain ⟨N₁, hN₁⟩ := hI (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    set N : ℕ := max N₁ N₂
    change {q | dist (riemannSum fSub q) I < ε} ∈ subsegmentFilter haα hβb F
    rw [mem_subsegmentFilter_iff]
    refine ⟨Bseq N, hBseq_mem N, fun q hq ↦ ?_⟩
    change dist (riemannSum fSub q) I < ε
    rw [Real.dist_eq]
    have hq_in_A : q ∈ restrictSet haα hβb (Aseq N) := by
      rcases hq with ⟨p, hp, hpB, hpeq⟩
      rw [← hpeq]
      exact ⟨p, hp, hBseq_sub_A N hpB, rfl⟩
    have h1 := hAseq_spec N q hq_in_A (qseq N) (hqseq_in_A le_rfl)
    have h2 : |riemannSum fSub (qseq N) - I| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N (le_max_left N₁ N₂)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((N : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hε] at hN₂
      have hN₂_le : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right N₁ N₂)
      nlinarith
    calc
      |riemannSum fSub q - I| =
          |(riemannSum fSub q - riemannSum fSub (qseq N)) + (riemannSum fSub (qseq N) - I)| := by
        ring_nf
      _ ≤ |riemannSum fSub q - riemannSum fSub (qseq N)| + |riemannSum fSub (qseq N) - I| :=
        abs_add_le _ _
      _ < 1 / ((N : ℝ) + 1) + ε / 2 := add_lt_add h1 h2
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  · push Not at hnonempty
    obtain ⟨A₀, hA₀, hno⟩ := hnonempty
    have hempty_mem : (∅ : Set (TaggedPartition α β)) ∈ subsegmentFilter haα hβb F := by
      rw [mem_subsegmentFilter_iff]
      refine ⟨A₀, hA₀, fun q hq ↦ ?_⟩
      obtain ⟨p, hp, hpA₀, _⟩ := hq
      exact absurd hp (hno p hpA₀)
    have hbot : subsegmentFilter haα hβb F = ⊥ := Filter.empty_mem_iff_bot.mp hempty_mem
    refine ⟨0, ?_⟩
    rw [filterIntegrableAt_def, hbot]
    exact Filter.tendsto_bot

end SubsegmentFilter

end Papers.arxiv_2309_10879
