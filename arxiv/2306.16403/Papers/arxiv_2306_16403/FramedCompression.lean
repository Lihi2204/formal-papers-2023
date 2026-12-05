module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403, https://arxiv.org/abs/2306.16403, DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16403.DyadicOrder

import Mathlib.Tactic.Positivity

/-!
# Framed Decomposition, Separation, Compression, and Generalized Dyadic Orders

Multiscale framed decomposition, boundary separation, `1 / (4 * d ^ 2)` cardinality bounds,
coordinate compression, scale-cell squared-cardinality bounds, and compatible-order
generalization on `Fin d → ℕ`:

1. **Framed decomposition & separation**: `frameSlice`, `frameCoord`, `framedSet`, `framePart`,
   boundary separation `exists_add_le_of_mem_dyadicPrefixLt`, and `1 / (4 * d ^ 2)` cardinality
   bounds with product-slice decomposition `framePartSlices`.
2. **Compression & scale-cell bound**: order-embedding compression `embedPoint` on `compressRect`,
   `sum_sq_card_dyadicCell_inter_rectZero_le`, and dyadic-cell fiberwise sum decomposition.
3. **General compatible total orders**: `dyadicLeOf` for any strict total order compatible with
   coordinatewise `leCw` satisfies all order properties `(i)`–`(iii)`.

## Main declarations

* `Papers.arxiv_2306_16403.frameSlice`, `Papers.arxiv_2306_16403.frameCoord`,
  `Papers.arxiv_2306_16403.framedSet`, `Papers.arxiv_2306_16403.framePart`,
  `Papers.arxiv_2306_16403.exists_add_le_of_mem_dyadicPrefixLt`,
  `Papers.arxiv_2306_16403.card_range_filter_frameCoord_le`,
  `Papers.arxiv_2306_16403.framePartSlices`,
  `Papers.arxiv_2306_16403.card_rectZero_filter_framePart_le`,
  `Papers.arxiv_2306_16403.card_framePartSlices_diag_lt`
* `Papers.arxiv_2306_16403.embedPoint`, `Papers.arxiv_2306_16403.compressRect`,
  `Papers.arxiv_2306_16403.bijOn_embedPoint`, `Papers.arxiv_2306_16403.injOn_embedPoint`,
  `Papers.arxiv_2306_16403.sub_le_embedPoint_sub`,
  `Papers.arxiv_2306_16403.sum_sq_card_dyadicCell_inter_rectZero_le`,
  `Papers.arxiv_2306_16403.sum_eq_sum_image_dyadicProj`
* `Papers.arxiv_2306_16403.dyadicLeOf`

## Source correspondence

Source: `rev_bernoulli_dependentspatialsprocesses.tex`
(`arXiv:2306.16403`):

* `\label{eq:defLambda_01}` / `\label{eq:diff_sets}`: `frameSlice`, `frameCoord`, `framedSet`,
  `framePart`, `pairwise_disjoint_framePart`, `compl_framedSet_eq_iUnion_framePart`.
* `\label{def:compressed_set_def}` / `\label{lem:compression_property}`: `embedPoint`,
  `compressRect`, `bijOn_embedPoint`, `injOn_embedPoint`, `sub_le_embedPoint_sub`.
* `\label{eq:bndcard_01}`: `card_range_filter_frameCoord_le`, `framePartSlices`,
  `card_rectZero_filter_framePart_le`, `card_framePartSlices_diag_lt`.
* `\label{lem:separ}`: `exists_add_le_of_mem_dyadicPrefixLt`,
  `exists_natAbs_sub_ge_of_mem_dyadicPrefixLt`.
* `\label{eq:estsumsqcard_01}`: `sum_sq_card_dyadicCell_inter_rectZero_le`.
* Remark at Section 4.2: `dyadicLeOf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16403

open scoped Finset

/-! ### Framed decomposition, separation lemma, and cardinality bounds -/

section FramedDecomposition

/-- Scale-`k` 1D frame slice `Λ_{k, δ} = 2^k ℕ_{>0} + {0, ..., δ - 1}`. -/
def frameSlice (k δ : ℕ) : Set ℕ := {n | ∃ q ≥ 1, ∃ r < δ, n = 2 ^ k * q + r}
theorem frameSlice_def (k δ : ℕ) :
    frameSlice k δ = {n | ∃ q ≥ 1, ∃ r < δ, n = 2 ^ k * q + r} := (rfl)
@[simp, grind =] theorem mem_frameSlice {k δ n : ℕ} :
    n ∈ frameSlice k δ ↔ ∃ q ≥ 1, ∃ r < δ, n = 2 ^ k * q + r := Iff.rfl
@[simp, grind =] theorem frameSlice_zero_right (k : ℕ) : frameSlice k 0 = ∅ := by ext n; simp

/-- Modular characterization of `frameSlice k δ`. -/
theorem frameSlice_iff_pow_le_and_mod_lt (k δ n : ℕ) :
    n ∈ frameSlice k δ ↔ 2 ^ k ≤ n ∧ n % 2 ^ k < δ := by
  refine ⟨fun ⟨q, hq, r, hr, h⟩ ↦ ⟨?_, ?_⟩, fun ⟨hle, hmod⟩ ↦ ?_⟩
  · subst h; exact ((Nat.mul_le_mul_left _ hq).trans' (by simp)).trans (Nat.le_add_right _ _)
  · subst h; rw [Nat.mul_add_mod]; exact (Nat.mod_le r (2 ^ k)).trans_lt hr
  · exact ⟨n / 2 ^ k, Nat.div_pos hle (by positivity), n % 2 ^ k, hmod,
      (Nat.div_add_mod n (2 ^ k)).symm⟩

/-- Decidability of membership in `frameSlice k δ`. -/
instance instDecidablePredMemFrameSlice (k δ : ℕ) : DecidablePred (· ∈ frameSlice k δ) :=
  fun n ↦ decidable_of_iff' (2 ^ k ≤ n ∧ n % 2 ^ k < δ) (frameSlice_iff_pow_le_and_mod_lt k δ n)

/-- Union of frame slices across positive scales: `Λ_δ = ⋃ k ≥ 1, Λ_{k, δ k}`. -/
def frameCoord (δ : ℕ → ℕ) : Set ℕ := ⋃ k ≥ 1, frameSlice k (δ k)
theorem frameCoord_def (δ : ℕ → ℕ) : frameCoord δ = ⋃ k ≥ 1, frameSlice k (δ k) := (rfl)
@[simp, grind =] theorem mem_frameCoord {δ : ℕ → ℕ} {n : ℕ} :
    n ∈ frameCoord δ ↔ ∃ k ≥ 1, n ∈ frameSlice k (δ k) := by simp [frameCoord_def]

/-- Bounded characterization of `n ∈ frameCoord δ` over `Finset.Icc 1 (Nat.log 2 n)`. -/
theorem frameCoord_iff_exists_mem_Icc (δ : ℕ → ℕ) (n : ℕ) :
    n ∈ frameCoord δ ↔ ∃ k ∈ Finset.Icc 1 (Nat.log 2 n), n ∈ frameSlice k (δ k) := by
  refine ⟨fun hn ↦ ?_, fun ⟨k, hk, hm⟩ ↦ mem_frameCoord.mpr ⟨k, (Finset.mem_Icc.mp hk).1, hm⟩⟩
  rcases mem_frameCoord.mp hn with ⟨k, hk, hmem⟩
  have hpow := ((frameSlice_iff_pow_le_and_mod_lt k (δ k) n).mp hmem).1
  exact ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le (by decide) hpow⟩, hmem⟩

/-- Decidability of membership in `frameCoord δ`. -/
instance instDecidablePredMemFrameCoord (δ : ℕ → ℕ) : DecidablePred (· ∈ frameCoord δ) :=
  fun n ↦ decidable_of_iff' (∃ k ∈ Finset.Icc 1 (Nat.log 2 n), n ∈ frameSlice k (δ k))
    (frameCoord_iff_exists_mem_Icc δ n)

/-- `0` never belongs to `frameCoord δ`. -/
theorem zero_notMem_frameCoord (δ : ℕ → ℕ) : 0 ∉ frameCoord δ := fun h ↦ by
  rcases mem_frameCoord.mp h with ⟨k, _, hk⟩
  exact (by positivity : (0 : ℕ) < 2 ^ k).not_ge
    ((frameSlice_iff_pow_le_and_mod_lt k (δ k) 0).mp hk).1

variable {d : ℕ}

/-- Multiscale framed set `(ℕ \ Λ_δ)^d` avoiding `frameCoord δ` in every coordinate. -/
def framedSet (δ : ℕ → ℕ) : Set (Fin d → ℕ) := {t | ∀ i, t i ∉ frameCoord δ}
theorem framedSet_def (δ : ℕ → ℕ) : framedSet (d := d) δ = {t | ∀ i, t i ∉ frameCoord δ} := (rfl)
@[simp, grind =] theorem mem_framedSet {δ : ℕ → ℕ} {t : Fin d → ℕ} :
    t ∈ framedSet δ ↔ ∀ i, t i ∉ frameCoord δ := Iff.rfl
/-- Decidability of membership in `framedSet δ`. -/
instance instDecidablePredMemFramedSet (δ : ℕ → ℕ) : DecidablePred (· ∈ framedSet (d := d) δ) :=
  fun t ↦ inferInstanceAs (Decidable (∀ i : Fin d, t i ∉ frameCoord δ))
/-- The origin `0` always belongs to `framedSet δ`. -/
theorem zero_mem_framedSet (δ : ℕ → ℕ) : (0 : Fin d → ℕ) ∈ framedSet δ :=
  fun _ ↦ zero_notMem_frameCoord δ

/-- Disjoint slice `Δ_i` of `(framedSet δ)ᶜ`, indexed by the first coordinate in `frameCoord δ`. -/
def framePart (δ : ℕ → ℕ) (i : Fin d) : Set (Fin d → ℕ) :=
  {t | (∀ j < i, t j ∉ frameCoord δ) ∧ t i ∈ frameCoord δ}
theorem framePart_def (δ : ℕ → ℕ) (i : Fin d) :
    framePart δ i = {t | (∀ j < i, t j ∉ frameCoord δ) ∧ t i ∈ frameCoord δ} := (rfl)
@[simp, grind =] theorem mem_framePart {δ : ℕ → ℕ} {i : Fin d} {t : Fin d → ℕ} :
    t ∈ framePart δ i ↔ (∀ j < i, t j ∉ frameCoord δ) ∧ t i ∈ frameCoord δ := Iff.rfl
/-- Decidability of membership in `framePart δ i`. -/
instance instDecidablePredMemFramePart (δ : ℕ → ℕ) (i : Fin d) :
    DecidablePred (· ∈ framePart δ i) :=
  fun t ↦ inferInstanceAs (Decidable ((∀ j < i, t j ∉ frameCoord δ) ∧ t i ∈ frameCoord δ))

/-- The sets `framePart δ i` are pairwise disjoint across `i : Fin d`. -/
theorem pairwise_disjoint_framePart (δ : ℕ → ℕ) :
    Pairwise fun i j ↦ Disjoint (framePart (d := d) δ i) (framePart δ j) := by
  intro i j hij; rw [Set.disjoint_left]; intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hj.1 i hlt hi.2
  · exact hi.1 j hgt hj.2

/-- The complement of `framedSet δ` is the union of `framePart δ i` over `i : Fin d`. -/
theorem compl_framedSet_eq_iUnion_framePart (δ : ℕ → ℕ) :
    (framedSet (d := d) δ)ᶜ = ⋃ i : Fin d, framePart δ i := by
  ext t; simp only [Set.mem_compl_iff, mem_framedSet, not_forall, not_not,
    Set.mem_iUnion, mem_framePart]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  have hne : (Finset.univ.filter fun j : Fin d ↦ t j ∈ frameCoord δ).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let i := (Finset.univ.filter fun j : Fin d ↦ t j ∈ frameCoord δ).min' hne
  refine ⟨i, fun j hj hj_mem ↦ hj.not_ge (Finset.min'_le _ j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_mem⟩)),
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩

/-- If `∀ i, t i ∉ frameSlice k δ` and `t' ∈ dyadicPrefixLt k t`, then some coordinate satisfies
`t' i + δ + 1 ≤ t i`. -/
theorem exists_add_le_of_mem_dyadicPrefixLt {k δ : ℕ} {t t' : Fin d → ℕ}
    (ht : ∀ i, t i ∉ frameSlice k δ) (ht' : t' ∈ dyadicPrefixLt k t) :
    ∃ i : Fin d, t' i + δ + 1 ≤ t i := by
  rw [dyadicPrefixLt_eq_setOf_dyadicLt] at ht'
  have hnot : ¬ leCw (dyadicProj k t) t' := fun hle ↦
    ((dyadicLt_iff_dyadicLe_not_le _ _).mp ht').2 (leCw_imp_dyadicLe hle)
  simp only [leCw_iff, not_forall, not_le] at hnot; obtain ⟨i, hi⟩ := hnot
  have hp_pos : 0 < dyadicProj k t i := (Nat.zero_le (t' i)).trans_lt hi
  rw [dyadicProj_apply] at hi hp_pos
  have hq : 1 ≤ t i / 2 ^ k := Nat.pos_of_mul_pos_right hp_pos
  have hmod : δ ≤ t i % 2 ^ k := by
    by_contra hlt; push Not at hlt
    exact ht i ⟨t i / 2 ^ k, hq, t i % 2 ^ k, hlt, (Nat.div_add_mod (t i) (2 ^ k)).symm⟩
  have hdiv : t i = (t i / 2 ^ k) * 2 ^ k + t i % 2 ^ k := by
    rw [mul_comm]; exact (Nat.div_add_mod (t i) (2 ^ k)).symm
  exact ⟨i, by omega⟩

/-- Separation in `ℓ_∞` distance: `δ + 1 ≤ |t_i - t'_i|` for some coordinate `i` whenever
`∀ i, t i ∉ frameSlice k δ` and `t' ∈ dyadicPrefixLt k t`. -/
theorem exists_natAbs_sub_ge_of_mem_dyadicPrefixLt {k δ : ℕ} {t t' : Fin d → ℕ}
    (ht : ∀ i, t i ∉ frameSlice k δ) (ht' : t' ∈ dyadicPrefixLt k t) :
    ∃ i : Fin d, δ + 1 ≤ ((t i : ℤ) - (t' i : ℤ)).natAbs := by
  obtain ⟨i, hi⟩ := exists_add_le_of_mem_dyadicPrefixLt ht ht'
  exact ⟨i, by omega⟩

private theorem card_range_filter_frameSlice_le (N k δ : ℕ) :
    ((Finset.range N).filter (· ∈ frameSlice k δ)).card ≤ (N / 2 ^ k) * δ := by
  let S := (Finset.Icc 1 (N / 2 ^ k)) ×ˢ (Finset.range δ)
  have hsub : (Finset.range N).filter (· ∈ frameSlice k δ) ⊆
      S.image (fun p ↦ 2 ^ k * p.1 + p.2) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_range, mem_frameSlice] at hn
    obtain ⟨hnN, q, hq, r, hr, rfl⟩ := hn
    have hq_le : q ≤ N / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [mul_comm]; exact ((Nat.le_add_right _ r).trans_lt hnN).le)
    exact Finset.mem_image.mpr ⟨(q, r), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq, hq_le⟩, Finset.mem_range.mpr hr⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <| by simp [S]

/-- One-dimensional frame cardinality bound `|{0, ..., N_i - 1} ∩ Λ_δ| ≤ N_i / (4 d^2)`. -/
theorem card_range_filter_frameCoord_le {N : Fin d → ℕ} {δ : ℕ → ℕ} (i : Fin d)
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2)) :
    (((Finset.range (N i)).filter (· ∈ frameCoord δ)).card : ℝ) ≤
      (N i : ℝ) / (4 * (d : ℝ) ^ 2) := by
  have hsub : (Finset.range (N i)).filter (· ∈ frameCoord δ) ⊆
      (Finset.Icc 1 (rectMaxLog N)).biUnion
        fun k ↦ (Finset.range (N i)).filter (· ∈ frameSlice k (δ k)) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hnc⟩ := hn; obtain ⟨k, hk, hns⟩ := (frameCoord_iff_exists_mem_Icc δ n).mp hnc
    have hk_log := (Finset.mem_Icc.mp hk).2.trans
      ((Nat.log_mono_right hnN.le).trans (natLog_le_rectMaxLog N i))
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hk_log⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hns⟩⟩
  have hcard : (((Finset.range (N i)).filter (· ∈ frameCoord δ)).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (rectMaxLog N), ((N i / 2 ^ k : ℕ) : ℝ) * (δ k : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun k _ ↦ card_range_filter_frameSlice_le (N i) k (δ k)
  have hsum : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), ((N i / 2 ^ k : ℕ) : ℝ) * (δ k : ℝ) ≤
      (N i : ℝ) * ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiv : ((N i / 2 ^ k : ℕ) : ℝ) ≤ (N i : ℝ) / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (N i) (2 ^ k)
    calc ((N i / 2 ^ k : ℕ) : ℝ) * (δ k : ℝ) ≤ ((N i : ℝ) / (2 : ℝ) ^ k) * (δ k : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
      _ = (N i : ℝ) * ((δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := by
          rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  calc (((Finset.range (N i)).filter (· ∈ frameCoord δ)).card : ℝ)
      ≤ (N i : ℝ) * ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) :=
        hcard.trans hsum
    _ ≤ (N i : ℝ) * (1 / (4 * (d : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)
    _ = (N i : ℝ) / (4 * (d : ℝ) ^ 2) := mul_one_div _ _

/-- Coordinate slices of `(rectZero N).filter (· ∈ framePart δ i)`. -/
def framePartSlices (N : Fin d → ℕ) (δ : ℕ → ℕ) (i : Fin d) : Fin d → Finset ℕ := fun j ↦
  if j < i then (Finset.range (N j)).filter (· ∉ frameCoord δ)
  else if j = i then (Finset.range (N j)).filter (· ∈ frameCoord δ)
  else Finset.range (N j)
theorem framePartSlices_def (N : Fin d → ℕ) (δ : ℕ → ℕ) (i : Fin d) :
    framePartSlices N δ i = fun j ↦
      if j < i then (Finset.range (N j)).filter (· ∉ frameCoord δ)
      else if j = i then (Finset.range (N j)).filter (· ∈ frameCoord δ)
      else Finset.range (N j) := (rfl)

theorem mem_framePartSlices (N : Fin d → ℕ) (δ : ℕ → ℕ) (i j : Fin d) (n : ℕ) :
    n ∈ framePartSlices N δ i j ↔
      n < N j ∧ (j < i → n ∉ frameCoord δ) ∧ (j = i → n ∈ frameCoord δ) := by
  dsimp only [framePartSlices]; split_ifs with hlt heq
  · simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hn, hnot⟩ ↦ ⟨hn, fun _ ↦ hnot, fun h ↦ absurd h hlt.ne⟩, fun h ↦ ⟨h.1, h.2.1 hlt⟩⟩
  · subst heq; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hn, hm⟩ ↦ ⟨hn, fun h ↦ absurd rfl h.ne, fun _ ↦ hm⟩, fun h ↦ ⟨h.1, h.2.2 trivial⟩⟩
  · simp only [Finset.mem_range]
    exact ⟨fun hn ↦ ⟨hn, fun h ↦ absurd h hlt, fun h ↦ absurd h heq⟩, fun h ↦ h.1⟩

/-- Product decomposition `(rectZero N).filter (· ∈ framePart δ i)` as `piFinset`. -/
theorem filter_framePart_eq_piFinset (N : Fin d → ℕ) (δ : ℕ → ℕ) (i : Fin d) :
    (rectZero N).filter (· ∈ framePart δ i) = Fintype.piFinset (framePartSlices N δ i) := by
  ext t; simp only [Finset.mem_filter, mem_rectZero, mem_framePart, Fintype.mem_piFinset,
    mem_framePartSlices]
  exact ⟨fun ⟨htN, hlt, heq⟩ j ↦ ⟨htN j, hlt j, fun hji ↦ hji ▸ heq⟩,
    fun h ↦ ⟨fun j ↦ (h j).1, fun j hji ↦ (h j).2.1 hji, (h i).2.2 rfl⟩⟩

/-- Every slice of `framePartSlices N δ i` has cardinality at most `N j`. -/
theorem card_framePartSlices_le (N : Fin d → ℕ) (δ : ℕ → ℕ) (i j : Fin d) :
    (framePartSlices N δ i j).card ≤ N j :=
  (Finset.card_le_card fun n hn ↦ Finset.mem_range.mpr
    ((mem_framePartSlices N δ i j n).mp hn).1).trans (Finset.card_range (N j)).le
/-- The `i`-th slice equals `(Finset.range (N i)).filter (· ∈ frameCoord δ)`. -/
theorem card_framePartSlices_diag_eq (N : Fin d → ℕ) (δ : ℕ → ℕ) (i : Fin d) :
    (framePartSlices N δ i i).card = ((Finset.range (N i)).filter (· ∈ frameCoord δ)).card := by
  simp [framePartSlices]

/-- Multidimensional frame slice cardinality bound `|R ∩ Δ_i| ≤ |R| / (4 d^2)`. -/
theorem card_rectZero_filter_framePart_le {N : Fin d → ℕ} {δ : ℕ → ℕ} (i : Fin d)
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2)) :
    (((rectZero N).filter (· ∈ framePart δ i)).card : ℝ) ≤
      ((rectZero N).card : ℝ) / (4 * (d : ℝ) ^ 2) := by
  rw [filter_framePart_eq_piFinset, Fintype.card_piFinset, card_rectZero]; push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((framePartSlices N δ i j).card : ℝ))
    (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (N j : ℝ)) (Finset.mem_univ i)]
  have hi_le : ((framePartSlices N δ i i).card : ℝ) ≤ (N i : ℝ) / (4 * (d : ℝ) ^ 2) := by
    rw [card_framePartSlices_diag_eq]; exact card_range_filter_frameCoord_le i hδ
  have hprod_le : ∏ j ∈ Finset.univ.erase i, ((framePartSlices N δ i j).card : ℝ) ≤
      ∏ j ∈ Finset.univ.erase i, (N j : ℝ) := by
    exact_mod_cast Finset.prod_le_prod (s := Finset.univ.erase i)
      fun j _ ↦ card_framePartSlices_le N δ i j
  calc ((framePartSlices N δ i i).card : ℝ) *
        ∏ j ∈ Finset.univ.erase i, ((framePartSlices N δ i j).card : ℝ)
      ≤ ((N i : ℝ) / (4 * (d : ℝ) ^ 2)) * ∏ j ∈ Finset.univ.erase i, (N j : ℝ) :=
        mul_le_mul hi_le hprod_le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    _ = ((N i : ℝ) * ∏ j ∈ Finset.univ.erase i, (N j : ℝ)) / (4 * (d : ℝ) ^ 2) :=
        div_mul_eq_mul_div _ _ _

/-- Strict sidelength reduction along direction `i` when `1 ≤ N i`. -/
theorem card_framePartSlices_diag_lt {N : Fin d → ℕ} {δ : ℕ → ℕ} (i : Fin d) (hN : 1 ≤ N i)
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2)) : (framePartSlices N δ i i).card < N i := by
  have hd4 : (1 : ℝ) < 4 * (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr i.pos; nlinarith
  have hcard : ((framePartSlices N δ i i).card : ℝ) ≤ (N i : ℝ) / (4 * (d : ℝ) ^ 2) := by
    rw [card_framePartSlices_diag_eq]; exact card_range_filter_frameCoord_le i hδ
  exact Nat.cast_lt.mp (hcard.trans_lt (div_lt_self (Nat.cast_pos.mpr hN) hd4))
end FramedDecomposition

/-! ### Compression operators, scale-cell squared-sum bound, and fiber sums -/

section CompressionAndCells
variable {d : ℕ}

/-- Coordinatewise compression map `(t : A)` mapping `compressRect A` onto `Fintype.piFinset A`. -/
def embedPoint (A : Fin d → Finset ℕ) (t : Fin d → ℕ) : Fin d → ℕ :=
  fun i ↦ if h : t i < (A i).card then (A i).orderEmbOfFin rfl ⟨t i, h⟩ else 0
theorem embedPoint_def (A : Fin d → Finset ℕ) (t : Fin d → ℕ) :
    embedPoint A t =
      fun i ↦ if h : t i < (A i).card then (A i).orderEmbOfFin rfl ⟨t i, h⟩ else 0 := (rfl)
@[simp, grind =] theorem embedPoint_apply_of_lt {A : Fin d → Finset ℕ} {t : Fin d → ℕ} {i : Fin d}
    (h : t i < (A i).card) : embedPoint A t i = (A i).orderEmbOfFin rfl ⟨t i, h⟩ := by
  simp [embedPoint_def, h]

/-- Compressed hyperrectangle `𝒦(A) = ∏ i, {0, ..., |A_i| - 1}`. -/
def compressRect (A : Fin d → Finset ℕ) : Finset (Fin d → ℕ) := rectZero fun i ↦ (A i).card
theorem compressRect_def (A : Fin d → Finset ℕ) :
    compressRect A = rectZero fun i ↦ (A i).card := (rfl)
@[simp, grind =] theorem mem_compressRect {A : Fin d → Finset ℕ} {t : Fin d → ℕ} :
    t ∈ compressRect A ↔ ∀ i, t i < (A i).card := mem_rectZero
@[simp, grind =] theorem card_compressRect (A : Fin d → Finset ℕ) :
    (compressRect A).card = ∏ i, (A i).card := card_rectZero _

/-- Strict compressed-rectangle containment `compressRect (framePartSlices N δ i) ⊂ rectZero N`. -/
theorem compressRect_framePartSlices_ssubset_rectZero {N : Fin d → ℕ} {δ : ℕ → ℕ} (i : Fin d)
    (hN : ∀ j, 1 ≤ N j)
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2)) :
    compressRect (framePartSlices N δ i) ⊂ rectZero N := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ mem_rectZero.mpr fun j ↦
      (mem_compressRect.mp ht j).trans_le (card_framePartSlices_le N δ i j), fun heq ↦ ?_⟩
  let p : Fin d → ℕ := fun j ↦ if j = i then (framePartSlices N δ i i).card else 0
  have hpR : p ∈ rectZero N := mem_rectZero.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [p] using card_framePartSlices_diag_lt j (hN j) hδ
    · simp only [p, hji, ite_false]; exact hN j
  have hpK := heq ▸ hpR
  simpa [p] using mem_compressRect.mp hpK i

/-- `embedPoint A` maps `compressRect A` into `Fintype.piFinset A`. -/
theorem embedPoint_mem_piFinset {A : Fin d → Finset ℕ} {t : Fin d → ℕ}
    (ht : t ∈ compressRect A) : embedPoint A t ∈ Fintype.piFinset A := by
  rw [Fintype.mem_piFinset]; intro i; have hi := mem_compressRect.mp ht i
  rw [embedPoint_apply_of_lt hi]; exact Finset.orderEmbOfFin_mem (A i) rfl ⟨t i, hi⟩

/-- `embedPoint A` is injective on `compressRect A`. -/
theorem injOn_embedPoint (A : Fin d → Finset ℕ) :
    Set.InjOn (embedPoint A) (compressRect A : Set (Fin d → ℕ)) := fun t ht u hu heq ↦ by
  ext i; have hfi := congrFun heq i
  rw [embedPoint_apply_of_lt (mem_compressRect.mp ht i),
    embedPoint_apply_of_lt (mem_compressRect.mp hu i)] at hfi
  exact Fin.ext_iff.mp (((A i).orderEmbOfFin rfl).injective hfi)

/-- `embedPoint A` is a bijection from `compressRect A` onto `Fintype.piFinset A`. -/
theorem bijOn_embedPoint (A : Fin d → Finset ℕ) :
    Set.BijOn (embedPoint A) (compressRect A : Set (Fin d → ℕ))
      (Fintype.piFinset A : Set (Fin d → ℕ)) := by
  refine ⟨fun _ ht ↦ embedPoint_mem_piFinset ht, injOn_embedPoint A, fun y hy ↦ ?_⟩
  simp only [Finset.mem_coe, Fintype.mem_piFinset] at hy
  let idx : ∀ i, Fin (A i).card := fun i ↦ ((A i).orderIsoOfFin rfl).symm ⟨y i, hy i⟩
  refine ⟨fun i ↦ (idx i).1, mem_compressRect.mpr fun i ↦ (idx i).2, funext fun i ↦ ?_⟩
  rw [embedPoint_apply_of_lt (idx i).2]
  exact congrArg Subtype.val (((A i).orderIsoOfFin rfl).apply_symm_apply ⟨y i, hy i⟩)

private theorem strictMono_fin_sub_le {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f) :
    ∀ (k : ℕ) (a b : Fin m), (a : ℕ) + k = (b : ℕ) → f a + k ≤ f b
  | 0, a, b, h => by have : a = b := Fin.ext (by omega); subst this; simp
  | k + 1, a, b, h => by
    let c : Fin m := ⟨(a : ℕ) + k, by omega⟩
    have ih := strictMono_fin_sub_le hf k a c rfl
    have hfc : f c < f b := hf (Fin.lt_def.mpr (by dsimp [c]; omega))
    omega

/-- Compression weakly increases gaps along each coordinate when `u i ≤ t i` (or `u i < t i`). -/
theorem sub_le_embedPoint_sub_of_le {A : Fin d → Finset ℕ} {t u : Fin d → ℕ}
    (ht : t ∈ compressRect A) (hu : u ∈ compressRect A) {i : Fin d} (hut : u i ≤ t i) :
    t i - u i ≤ embedPoint A t i - embedPoint A u i := by
  have hti := mem_compressRect.mp ht i; have hui := mem_compressRect.mp hu i
  rw [embedPoint_apply_of_lt hti, embedPoint_apply_of_lt hui]
  have hgap := strictMono_fin_sub_le ((A i).orderEmbOfFin rfl).strictMono (t i - u i)
    ⟨u i, hui⟩ ⟨t i, hti⟩ (by dsimp; omega)
  omega

/-- Compression weakly increases strict gaps along each coordinate (`u i < t i`). -/
theorem sub_le_embedPoint_sub {A : Fin d → Finset ℕ} {t u : Fin d → ℕ}
    (ht : t ∈ compressRect A) (hu : u ∈ compressRect A) {i : Fin d} (hut : u i < t i) :
    t i - u i ≤ embedPoint A t i - embedPoint A u i :=
  sub_le_embedPoint_sub_of_le ht hu hut.le

/-- Scale-cell squared-cardinality sum bound `∑_{b ∈ π_k(R)} |C_{k,b} ∩ R|^2 ≤ |R| |C_{k,0} ∩ R|`
over `ℕ`. -/
theorem sum_sq_card_dyadicCell_inter_rectZero_le_nat (N : Fin d → ℕ) (k : ℕ) :
    ∑ b ∈ (rectZero N).image (dyadicProj k), (dyadicCell k b ∩ rectZero N).card ^ 2 ≤
      (rectZero N).card * (dyadicCellZero k ∩ rectZero N).card := by
  have hfiber : ∀ b ∈ (rectZero N).image (dyadicProj k),
      (dyadicCell k b ∩ rectZero N).card = ({t ∈ rectZero N | dyadicProj k t = b}).card := by
    intro b hb; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg Finset.card <| by
      ext t; simp only [Finset.mem_inter, Finset.mem_filter, ← dyadicProj_eq_iff_mem_dyadicCell]
      exact and_comm
  have hcell_le : ∀ b : Fin d → ℕ,
      (dyadicCell k b ∩ rectZero N).card ≤ (dyadicCellZero k ∩ rectZero N).card := fun b ↦ by
    conv_lhs => rw [dyadicCell_def, rectZero_def, ← Fintype.piFinset_inter, Fintype.card_piFinset]
    rw [card_dyadicCellZero_inter_rectZero]
    exact Finset.prod_le_prod fun i _ ↦ le_min
      ((Finset.card_le_card Finset.inter_subset_left).trans (by simp))
      ((Finset.card_le_card Finset.inter_subset_right).trans (by simp))
  have hsum_card : ∑ b ∈ (rectZero N).image (dyadicProj k),
      (dyadicCell k b ∩ rectZero N).card = (rectZero N).card := by
    rw [Finset.sum_congr rfl hfiber]
    exact (Finset.card_eq_sum_card_image (dyadicProj k) (rectZero N)).symm
  calc ∑ b ∈ (rectZero N).image (dyadicProj k), (dyadicCell k b ∩ rectZero N).card ^ 2
      = ∑ b ∈ (rectZero N).image (dyadicProj k),
          (dyadicCell k b ∩ rectZero N).card * (dyadicCell k b ∩ rectZero N).card :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
    _ ≤ ∑ b ∈ (rectZero N).image (dyadicProj k),
          (dyadicCell k b ∩ rectZero N).card * (dyadicCellZero k ∩ rectZero N).card :=
        Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_left _ (hcell_le b)
    _ = (∑ b ∈ (rectZero N).image (dyadicProj k), (dyadicCell k b ∩ rectZero N).card) *
          (dyadicCellZero k ∩ rectZero N).card := (Finset.sum_mul _ _ _).symm
    _ = (rectZero N).card * (dyadicCellZero k ∩ rectZero N).card := by rw [hsum_card]

/-- Scale-cell squared-cardinality sum bound `∑_{b ∈ π_k(R)} |C_{k,b} ∩ R|^2 ≤ |R| |C_{k,0} ∩ R|`
over `ℝ`. -/
theorem sum_sq_card_dyadicCell_inter_rectZero_le (N : Fin d → ℕ) (k : ℕ) :
    ∑ b ∈ (rectZero N).image (dyadicProj k), ((dyadicCell k b ∩ rectZero N).card : ℝ) ^ 2 ≤
      ((rectZero N).card : ℝ) * ((dyadicCellZero k ∩ rectZero N).card : ℝ) := by
  exact_mod_cast sum_sq_card_dyadicCell_inter_rectZero_le_nat N k

/-- Partition of a sum over `A : Finset (Fin d → ℕ)` along scale-`k` dyadic cells. -/
theorem sum_eq_sum_image_dyadicProj {M : Type*} [AddCommMonoid M]
    (A : Finset (Fin d → ℕ)) (k : ℕ) (f : (Fin d → ℕ) → M) :
    ∑ t ∈ A, f t = ∑ b ∈ A.image (dyadicProj k), ∑ t ∈ dyadicCell k b ∩ A, f t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := dyadicProj k)
    (fun _ ht ↦ Finset.mem_image_of_mem _ ht) f]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
  ext t; simp only [Finset.mem_filter, Finset.mem_inter, ← dyadicProj_eq_iff_mem_dyadicCell]
  exact and_comm
end CompressionAndCells

/-! ### Generalized dyadic total order for compatible orders -/

section GeneralOrder
variable {d : ℕ}

/-- Multiscale dyadic weak order generated by an arbitrary strict order `r` on `Fin d → ℕ`. -/
def dyadicLeOf (r : (Fin d → ℕ) → (Fin d → ℕ) → Prop) (t u : Fin d → ℕ) : Prop :=
  t = u ∨ r (dyadicProj (dyadicMergeScale t u - 1) t) (dyadicProj (dyadicMergeScale t u - 1) u)
theorem dyadicLeOf_def (r : (Fin d → ℕ) → (Fin d → ℕ) → Prop) (t u : Fin d → ℕ) :
    dyadicLeOf r t u ↔ t = u ∨
      r (dyadicProj (dyadicMergeScale t u - 1) t) (dyadicProj (dyadicMergeScale t u - 1) u) :=
  Iff.rfl

/-- `dyadicLeOf` specializes to `dyadicLe` when `r = lexLt`. -/
theorem dyadicLeOf_lexLt_eq : dyadicLeOf (d := d) lexLt = dyadicLe := by
  ext t u; simp only [dyadicLeOf_def, dyadicLe_def]

private theorem dyadicMergeScale_lt_of_ne' {t u : Fin d → ℕ} {k : ℕ}
    (hk : k < dyadicMergeScale t u) : dyadicProj k t ≠ dyadicProj k u :=
  fun h ↦ hk.not_ge (dyadicProj_eq_iff_dyadicMergeScale_le.mp h)

private theorem dyadicMergeScale_eq_of_lt_left' {t u v : Fin d → ℕ}
    (h : dyadicMergeScale t u < dyadicMergeScale u v) :
    dyadicMergeScale t v = dyadicMergeScale u v := by
  have hm_pos : 1 ≤ dyadicMergeScale u v := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h)
  refine le_antisymm (dyadicProj_eq_iff_dyadicMergeScale_le.mp <|
    (dyadicProj_eq_iff_dyadicMergeScale_le.mpr h.le).trans
      (dyadicProj_eq_iff_dyadicMergeScale_le.mpr le_rfl)) ?_
  by_contra hlt; push Not at hlt
  exact dyadicMergeScale_lt_of_ne' (Nat.sub_lt hm_pos Nat.one_pos)
    ((dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt h)).symm.trans
      (dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hlt)))

/-- Reflexivity of `dyadicLeOf r` for any relation `r`. -/
theorem dyadicLeOf_refl (r : (Fin d → ℕ) → (Fin d → ℕ) → Prop) (t : Fin d → ℕ) :
    dyadicLeOf r t t := Or.inl rfl

theorem dyadicLeOf_antisymm {r : (Fin d → ℕ) → (Fin d → ℕ) → Prop} [IsStrictOrder (Fin d → ℕ) r]
    {t u : Fin d → ℕ} (htu : dyadicLeOf r t u) (hut : dyadicLeOf r u t) : t = u :=
  htu.elim id fun h1 ↦ hut.elim Eq.symm fun h2 ↦ by
    rw [dyadicMergeScale_comm] at h2
    exact absurd (trans_of r h1 h2) (irrefl_of r _)

theorem dyadicLeOf_total {r : (Fin d → ℕ) → (Fin d → ℕ) → Prop} [Std.Trichotomous r]
    (t u : Fin d → ℕ) : dyadicLeOf r t u ∨ dyadicLeOf r u t := by
  by_cases heq : t = u
  · exact Or.inl (Or.inl heq)
  · have hm := Nat.pos_of_ne_zero (mt (dyadicMergeScale_eq_zero_iff t u).mp heq)
    rcases trichotomous_of r (dyadicProj (dyadicMergeScale t u - 1) t)
        (dyadicProj (dyadicMergeScale t u - 1) u) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact absurd h (dyadicMergeScale_lt_of_ne' (Nat.sub_lt hm Nat.one_pos))
    · rw [dyadicLeOf_def r u t, dyadicMergeScale_comm]; exact Or.inr (Or.inr h)

theorem dyadicLeOf_trans {r : (Fin d → ℕ) → (Fin d → ℕ) → Prop} [IsStrictOrder (Fin d → ℕ) r]
    {t u v : Fin d → ℕ} (htu : dyadicLeOf r t u) (huv : dyadicLeOf r u v) :
    dyadicLeOf r t v := by
  rcases htu with rfl | h1
  · exact huv
  rcases huv with rfl | h2
  · exact Or.inr h1
  have hne1 : t ≠ u := fun h ↦ by subst h; exact irrefl_of r _ h1
  have hne2 : u ≠ v := fun h ↦ by subst h; exact irrefl_of r _ h2
  rcases lt_trichotomy (dyadicMergeScale t u) (dyadicMergeScale u v) with hlt | heq | hgt
  · have hmv := dyadicMergeScale_eq_of_lt_left' hlt
    exact Or.inr <| by
      rw [hmv, dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hlt)]; exact h2
  · have h_le : dyadicMergeScale t v ≤ dyadicMergeScale t u :=
      dyadicProj_eq_iff_dyadicMergeScale_le.mp <|
        (dyadicProj_eq_iff_dyadicMergeScale_le.mpr le_rfl).trans
          (dyadicProj_eq_iff_dyadicMergeScale_le.mpr heq.symm.le)
    rw [← heq] at h2
    have htr := trans_of r h1 h2
    have h_gt : dyadicMergeScale t u - 1 < dyadicMergeScale t v := by
      by_contra hcon; push Not at hcon
      exact irrefl_of r _ ((dyadicProj_eq_iff_dyadicMergeScale_le.mpr hcon) ▸ htr)
    have hm := Nat.pos_of_ne_zero (mt (dyadicMergeScale_eq_zero_iff t u).mp hne1)
    have hmv : dyadicMergeScale t v = dyadicMergeScale t u := by omega
    exact Or.inr (by rwa [hmv])
  · have hmv := dyadicMergeScale_eq_of_lt_left'
      (by rwa [dyadicMergeScale_comm v u, dyadicMergeScale_comm u t] :
        dyadicMergeScale v u < dyadicMergeScale u t)
    rw [dyadicMergeScale_comm v t, dyadicMergeScale_comm u t] at hmv
    exact Or.inr <| by
      rw [hmv, ← dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hgt)]; exact h1

/-- Any `r` compatible with `leCw` yields `dyadicLeOf r` compatible with `leCw`. -/
theorem leCw_imp_dyadicLeOf {r : (Fin d → ℕ) → (Fin d → ℕ) → Prop}
    (hcompat : ∀ ⦃a b : Fin d → ℕ⦄, leCw a b → a = b ∨ r a b)
    {t u : Fin d → ℕ} (htu : leCw t u) : dyadicLeOf r t u := by
  by_cases heq : t = u
  · exact Or.inl heq
  · have hm := Nat.pos_of_ne_zero (mt (dyadicMergeScale_eq_zero_iff t u).mp heq)
    have hne := dyadicMergeScale_lt_of_ne' (Nat.sub_lt hm Nat.one_pos)
    exact Or.inr ((hcompat (dyadicProj_mono_right (dyadicMergeScale t u - 1) htu)).resolve_left hne)

/-- Scale monotonicity of `dyadicProj` under `dyadicLeOf r` when `r` is compatible with `leCw`. -/
theorem dyadicLeOf_dyadicProj_of_le {r : (Fin d → ℕ) → (Fin d → ℕ) → Prop}
    (hcompat : ∀ ⦃a b : Fin d → ℕ⦄, leCw a b → a = b ∨ r a b)
    {k l : ℕ} (hkl : l ≤ k) (t : Fin d → ℕ) :
    dyadicLeOf r (dyadicProj k t) (dyadicProj l t) :=
  leCw_imp_dyadicLeOf hcompat (dyadicProj_mono_left hkl t)

/-- Monotonicity of `dyadicProj k` with respect to `dyadicLeOf r`. -/
theorem dyadicProj_dyadicLeOf_mono {r : (Fin d → ℕ) → (Fin d → ℕ) → Prop} (k : ℕ)
    {t u : Fin d → ℕ} (htu : dyadicLeOf r t u) :
    dyadicLeOf r (dyadicProj k t) (dyadicProj k u) := by
  rcases htu with rfl | hlt
  · exact dyadicLeOf_refl r _
  · by_cases hk : dyadicMergeScale t u ≤ k
    · rw [dyadicProj_eq_iff_dyadicMergeScale_le.mpr hk]; exact dyadicLeOf_refl r _
    · have hk_lt : k < dyadicMergeScale t u := Nat.lt_of_not_le hk
      let t₁ := dyadicProj k t; let u₁ := dyadicProj k u
      have hm_tu : 1 ≤ dyadicMergeScale t u := Nat.succ_le_of_lt ((Nat.zero_le k).trans_lt hk_lt)
      have hproj : ∀ m, dyadicProj m t₁ = dyadicProj (max m k) t ∧
          dyadicProj m u₁ = dyadicProj (max m k) u := fun m ↦ by
        rcases le_total m k with hmk | hkm
        · rw [max_eq_right hmk]
          exact ⟨dyadicProj_comp_le_right hmk t, dyadicProj_comp_le_right hmk u⟩
        · rw [max_eq_left hkm]
          exact ⟨dyadicProj_comp_le_left hkm t, dyadicProj_comp_le_left hkm u⟩
      have hm_eq : dyadicMergeScale t₁ u₁ = dyadicMergeScale t u := by
        apply le_antisymm
        · rw [← dyadicProj_eq_iff_dyadicMergeScale_le]
          have h1 := hproj (dyadicMergeScale t u); rw [max_eq_left hk_lt.le] at h1
          rw [h1.1, h1.2]; exact dyadicProj_eq_iff_dyadicMergeScale_le.mpr le_rfl
        · by_contra hcon; push Not at hcon
          have hpeq := dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hcon)
          have h1 := hproj (dyadicMergeScale t u - 1)
          rw [max_eq_left (Nat.le_sub_one_of_lt hk_lt)] at h1; rw [h1.1, h1.2] at hpeq
          exact dyadicMergeScale_lt_of_ne' (Nat.sub_lt hm_tu Nat.one_pos) hpeq
      have h1 := hproj (dyadicMergeScale t u - 1)
      rw [max_eq_left (Nat.le_sub_one_of_lt hk_lt)] at h1
      exact Or.inr (by rw [hm_eq, h1.1, h1.2]; exact hlt)
end GeneralOrder

end Papers.arxiv_2306_16403
