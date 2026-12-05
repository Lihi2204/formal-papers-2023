module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Anisimov, G. A. Kameneva, V. V.
   Vershinin, "On the generating function and growth of the positive singular braid monoid",
   arXiv:2311.00881, https://arxiv.org/abs/2311.00881, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107641. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.SemiringRational
public import Papers.arxiv_2311_00881.Defs
public import Papers.arxiv_2311_00881.GrowthAnalysis
public import Papers.arxiv_2311_00881.Rationality
public import Papers.arxiv_2311_00881.ThreeStrands

/-!
# Generating Series, Recurrences, and Growth Rate of $SB_3^+$

This module derives the exact rational generating function, linear recurrences, length-$2$
enumeration, Binet closed form, and exponential growth rate of the $3$-strand positive singular
braid monoid $SB_3^+$ from the right-greedy cell decomposition established in
`Papers.arxiv_2311_00881.ThreeStrands`.

## Main declarations

- **Cell generating series, symmetry, linear systems, and closed rational formula**:
  - `Papers.arxiv_2311_00881.sb3CellSlice`, `Papers.arxiv_2311_00881.sb3CellCount`,
    `Papers.arxiv_2311_00881.sb3CellSeries`.
  - `Papers.arxiv_2311_00881.sbGeneratingSeries_three_eq_sum_cells`,
    `Papers.arxiv_2311_00881.sb3CellSeries_g1`,
    `Papers.arxiv_2311_00881.sb3CellSeries_eq_X_pow_mul`.
  - `Papers.arxiv_2311_00881.sb3CellSeries_g2_eq_g3`,
    `Papers.arxiv_2311_00881.sb3CellSeries_g4_eq_g5`,
    `Papers.arxiv_2311_00881.sb3CellSeries_g7_eq_g8`.
  - `Papers.arxiv_2311_00881.sb3CellSeries_g4_eq_X_mul_g2`,
    `Papers.arxiv_2311_00881.sb3CellSeries_g7_rel`,
    `Papers.arxiv_2311_00881.sb3CellSeries_g2_closed`,
    `Papers.arxiv_2311_00881.sb3CellSeries_g7_closed`,
    `Papers.arxiv_2311_00881.one_sub_X_cubed_mul_sbGeneratingSeries_three`.
  - `Papers.arxiv_2311_00881.sb3DenomPoly_mul_sbGeneratingSeries_three`,
    `Papers.arxiv_2311_00881.sb3DenomPoly_mul_sbGeneratingSeriesReal_three`,
    `Papers.arxiv_2311_00881.sbGeneratingSeries_three_eq_quasiInv`,
    `Papers.arxiv_2311_00881.isSemiringRational_sbGeneratingSeries_three`.
- **Counting recurrences, initial values, length-$2$ classification, and growth asymptotics**:
  - `Papers.arxiv_2311_00881.sbCount_three_zero`,
    `Papers.arxiv_2311_00881.sbCount_three_rec_four`,
    `Papers.arxiv_2311_00881.sbCount_three_rec_three`,
    `Papers.arxiv_2311_00881.sbCount_three_initial_values`.
  - `Papers.arxiv_2311_00881.sb3LengthTwoList`,
    `Papers.arxiv_2311_00881.sb3LengthTwoList_length`,
    `Papers.arxiv_2311_00881.sb3LengthTwoList_nodup`,
    `Papers.arxiv_2311_00881.sb3LengthTwoList_toFinset`,
    `Papers.arxiv_2311_00881.erratum_sec2_len2_list_duplicate`.
  - `Papers.arxiv_2311_00881.sbCount_three_binet`,
    `Papers.arxiv_2311_00881.hasSum_sbCount_three`,
    `Papers.arxiv_2311_00881.tsum_sbCount_three`,
    `Papers.arxiv_2311_00881.tendsto_sbCount_three_mul_root₂_pow`,
    `Papers.arxiv_2311_00881.tendsto_sbCount_three_growthRate`.

## Source correspondence

Corresponds to Section 2, Subsection 3.2
(equations `\label{sys}`), and Section 4 of A. L. Anisimov,
G. A. Kameneva, and V. V. Vershinin, *On the generating function and growth of the positive
singular braid monoid* (`arXiv:2311.00881`).

## Formalization Notes

In Section 2 of `arXiv:2311.00881`, the inline display enumerating the $14$ elements of length
$2$ in $SB_3^+$ prints $x_2 \sigma_2$ twice in place of $x_2 \sigma_1, x_2 \sigma_2$, yielding $13$
distinct elements and omitting $x_2 \sigma_1$
(`Papers.arxiv_2311_00881.erratum_sec2_len2_list_duplicate`).
The repaired $14$-element enumeration is verified in
`Papers.arxiv_2311_00881.sb3LengthTwoList_toFinset`.
-/

@[expose] public section

namespace Papers.arxiv_2311_00881

/-! ### Cell slices, cell generating series, symmetry, linear system, and closed formula -/

/-- The finite set of length-$k$ elements of $SB_3^+$ belonging to cell `c : SB3Cell`. -/
noncomputable def sb3CellSlice (c : SB3Cell) (k : ℕ) :
    Finset (PositiveSingularBraidMonoid 3) := by
  classical exact (lengthSlice 3 k).filter (sb3MemCell c)

/-- Definitional formula for `sb3CellSlice`. -/
theorem sb3CellSlice_def (c : SB3Cell) (k : ℕ) :
    sb3CellSlice c k =
      @Finset.filter (PositiveSingularBraidMonoid 3) (sb3MemCell c)
        (fun x ↦ Classical.propDecidable (sb3MemCell c x)) (lengthSlice 3 k) := rfl

@[simp, grind =]
theorem mem_sb3CellSlice_iff {c : SB3Cell} {k : ℕ} {x : PositiveSingularBraidMonoid 3} :
    x ∈ sb3CellSlice c k ↔ wordLen x = k ∧ sb3MemCell c x := by
  classical simp [sb3CellSlice_def]

/-- Cardinality of `sb3CellSlice c k`, counting length-$k$ elements in cell `c`. -/
noncomputable def sb3CellCount (c : SB3Cell) (k : ℕ) : ℕ := (sb3CellSlice c k).card

/-- Definitional formula for `sb3CellCount`. -/
theorem sb3CellCount_def (c : SB3Cell) (k : ℕ) : sb3CellCount c k = (sb3CellSlice c k).card := rfl

/-- The formal generating series $f_i(t) \in \mathbb{Z}[[t]]$ of the greedy cell $M_3^i$. -/
noncomputable def sb3CellSeries (c : SB3Cell) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (sb3CellCount c k : ℤ)

/-- Definitional formula for `sb3CellSeries`. -/
theorem sb3CellSeries_def (c : SB3Cell) :
    sb3CellSeries c = PowerSeries.mk fun k ↦ (sb3CellCount c k : ℤ) := rfl

@[simp, grind =]
theorem coeff_sb3CellSeries (c : SB3Cell) (k : ℕ) :
    PowerSeries.coeff k (sb3CellSeries c) = (sb3CellCount c k : ℤ) :=
  PowerSeries.coeff_mk k _

private lemma sbCount_three_eq_sum_cells (k : ℕ) :
    sbCount 3 k = ∑ c : SB3Cell, sb3CellCount c k := by
  classical
  rw [sbCount_def, Finset.card_eq_sum_card_fiberwise
    (f := sb3CellOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sb3CellCount_def]; congr 1; ext x; simp [mem_sb3CellSlice_iff, sb3CellOf_eq_iff]

/-- The generating series $f^{[3]}(t)$ of $SB_3^+$ is the sum of the $8$ cell series $f_i(t)$. -/
theorem sbGeneratingSeries_three_eq_sum_cells :
    sbGeneratingSeries 3 = ∑ c : SB3Cell, sb3CellSeries c := by
  ext k; rw [coeff_sbGeneratingSeries, map_sum]; simp [sbCount_three_eq_sum_cells k]

/-- The identity cell $M_3^1 = \{1\}$ has generating series $f_1(t) = 1$. -/
@[simp, grind =]
theorem sb3CellSeries_g1 : sb3CellSeries .g1 = 1 := by
  classical
  ext k; rw [coeff_sb3CellSeries, PowerSeries.coeff_one]
  cases k with
  | zero =>
    have hs : sb3CellSlice .g1 0 = {1} := by
      ext x; simp [mem_sb3CellSlice_iff, sb3MemCell_g1_iff]
    simp [sb3CellCount_def, hs]
  | succ m =>
    have hs : sb3CellSlice .g1 (m + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; rw [mem_sb3CellSlice_iff] at hx
      have h1 : x = 1 := (sb3MemCell_g1_iff x).mp hx.2; subst h1; simp at hx
    simp [sb3CellCount_def, hs]

private lemma g1_notMem_sb3Pred (c : SB3Cell) : SB3Cell.g1 ∉ sb3Pred c := by cases c <;> decide

/-- Recursive linear equation for each non-identity cell generating series:
$f_i(t) = t^{l_i} (1 + \sum_{j \in \mathrm{Pred}(g_i)} f_j(t))$ for every $i \neq 1$. -/
theorem sb3CellSeries_eq_X_pow_mul (c : SB3Cell) (hc : c ≠ .g1) :
    sb3CellSeries c =
      PowerSeries.X ^ sb3FactorLen c * (1 + ∑ j ∈ sb3Pred c, sb3CellSeries j) := by
  classical
  ext k; rw [coeff_sb3CellSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · let d := k - sb3FactorLen c
    let P : Finset (PositiveSingularBraidMonoid 3) :=
      sb3CellSlice .g1 d ∪ (sb3Pred c).biUnion (fun j ↦ sb3CellSlice j d)
    have hbij : sb3CellCount c k = P.card := by
      rw [sb3CellCount_def]
      refine (Finset.card_bij (fun u _ ↦ u * sb3Factor c) ?_
        (fun _ _ _ _ heq ↦ mul_right_cancel heq) ?_).symm
      · intro u hu
        simp only [P, Finset.mem_union, Finset.mem_biUnion, mem_sb3CellSlice_iff] at hu ⊢
        rcases hu with ⟨hu_len, hu_g1⟩ | ⟨j, hj, hu_len, hu_j⟩
        · exact ⟨by rw [wordLen_mul, hu_len, wordLen_sb3Factor]; omega,
            (sb3MemCell_iff_exists_pred hc _).mpr ⟨u, Or.inl hu_g1, rfl⟩⟩
        · exact ⟨by rw [wordLen_mul, hu_len, wordLen_sb3Factor]; omega,
            (sb3MemCell_iff_exists_pred hc _).mpr ⟨u, Or.inr ⟨j, hj, hu_j⟩, rfl⟩⟩
      · intro w hw; rw [mem_sb3CellSlice_iff] at hw
        rcases (sb3MemCell_iff_exists_pred hc w).mp hw.2 with ⟨u, hpred, rfl⟩
        have hlen_u : wordLen u = d := by
          have := hw.1; rw [wordLen_mul, wordLen_sb3Factor] at this; omega
        refine ⟨u, ?_, rfl⟩
        simp only [P, Finset.mem_union, Finset.mem_biUnion, mem_sb3CellSlice_iff]
        exact hpred.elim (fun hg1 ↦ Or.inl ⟨hlen_u, hg1⟩) fun ⟨j, hj, hju⟩ ↦
          Or.inr ⟨j, hj, hlen_u, hju⟩
    have hdisj1 : Disjoint (sb3CellSlice .g1 d)
        ((sb3Pred c).biUnion fun j ↦ sb3CellSlice j d) := by
      rw [Finset.disjoint_left]; intro u hu1 huj
      rw [mem_sb3CellSlice_iff] at hu1; rw [Finset.mem_biUnion] at huj
      rcases huj with ⟨j, hj, huj⟩; rw [mem_sb3CellSlice_iff] at huj
      exact g1_notMem_sb3Pred c (sb3MemCell_disjoint hu1.2 huj.2 ▸ hj)
    have hdisj2 : (sb3Pred c : Set SB3Cell).PairwiseDisjoint (fun j ↦ sb3CellSlice j d) := by
      intro j₁ _ j₂ _ hne; change Disjoint (sb3CellSlice j₁ d) (sb3CellSlice j₂ d)
      rw [Finset.disjoint_left]; intro u hu1 hu2; rw [mem_sb3CellSlice_iff] at hu1 hu2
      exact hne (sb3MemCell_disjoint hu1.2 hu2.2)
    have hcard : P.card = sb3CellCount .g1 d + ∑ j ∈ sb3Pred c, sb3CellCount j d := by
      dsimp only [P]; rw [Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]; rfl
    have hg1_coeff : (sb3CellCount .g1 d : ℤ) = PowerSeries.coeff d 1 := by
      rw [← coeff_sb3CellSeries, sb3CellSeries_g1]
    rw [hbij, hcard, Nat.cast_add, Nat.cast_sum, hg1_coeff, map_add, map_sum]; simp [d]
  · push Not at hle
    have hempty : sb3CellSlice c k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; rw [mem_sb3CellSlice_iff] at hw
      rcases (sb3MemCell_iff_exists_pred hc w).mp hw.2 with ⟨u, _, rfl⟩
      have := hw.1; rw [wordLen_mul, wordLen_sb3Factor] at this; omega
    simp [sb3CellCount_def, hempty]

private def sb3CellSwap : SB3Cell → SB3Cell
  | .g1 => .g1 | .g2 => .g3 | .g3 => .g2 | .g4 => .g5
  | .g5 => .g4 | .g6 => .g6 | .g7 => .g8 | .g8 => .g7

private lemma rightDvd_strandRev_three_iff (w y : PositiveSingularBraidMonoid 3) :
    Monoid.RightDvd (strandRev 3 w) (strandRev 3 y) ↔ Monoid.RightDvd w y :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨strandRev 3 z, (strandRev 3).injective (by
    rw [map_mul, strandRev_strandRev, hz])⟩,
   fun ⟨z, hz⟩ ↦ ⟨strandRev 3 z, by rw [hz, map_mul]⟩⟩

private lemma strandRev_sigma0 : strandRev 3 (sigma 0) = sigma 1 := rfl
private lemma strandRev_sigma1 : strandRev 3 (sigma 1) = sigma 0 := rfl
private lemma strandRev_sing0 : strandRev 3 (sing 0) = sing 1 := rfl
private lemma strandRev_sing1 : strandRev 3 (sing 1) = sing 0 := rfl

private lemma strandRev_g4 : strandRev 3 (sb3Factor .g4) = sb3Factor .g5 := by
  simp [sb3Factor_g4, sb3Factor_g5, map_mul]

private lemma strandRev_g5 : strandRev 3 (sb3Factor .g5) = sb3Factor .g4 := by
  simp [sb3Factor_g4, sb3Factor_g5, map_mul]

private lemma strandRev_g6 : strandRev 3 (sb3Factor .g6) = sb3Factor .g6 := by
  simpa only [sb3Factor_g6, map_mul, strandRev_sigma0, strandRev_sigma1] using
    (sigma_braid (n := 3) (i := 0) (j := 1) (Or.inl rfl)).symm

private lemma sb3MemCell_strandRev_iff (c : SB3Cell) (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell c (strandRev 3 w) ↔ sb3MemCell (sb3CellSwap c) w := by
  have hσ0 : Monoid.RightDvd (strandRev 3 w) (sigma 0) ↔ Monoid.RightDvd w (sigma 1) := by
    rw [← strandRev_sigma1, rightDvd_strandRev_three_iff]
  have hσ1 : Monoid.RightDvd (strandRev 3 w) (sigma 1) ↔ Monoid.RightDvd w (sigma 0) := by
    rw [← strandRev_sigma0, rightDvd_strandRev_three_iff]
  have hg4 : Monoid.RightDvd (strandRev 3 w) (sb3Factor .g4) ↔
      Monoid.RightDvd w (sb3Factor .g5) := by
    rw [← strandRev_g5, rightDvd_strandRev_three_iff]
  have hg5 : Monoid.RightDvd (strandRev 3 w) (sb3Factor .g5) ↔
      Monoid.RightDvd w (sb3Factor .g4) := by
    rw [← strandRev_g4, rightDvd_strandRev_three_iff]
  have hg6 : Monoid.RightDvd (strandRev 3 w) (sb3Factor .g6) ↔
      Monoid.RightDvd w (sb3Factor .g6) := by
    nth_rw 1 [← strandRev_g6]; exact rightDvd_strandRev_three_iff w (sb3Factor .g6)
  have hx0 : Monoid.RightDvd (strandRev 3 w) (sing 0) ↔ Monoid.RightDvd w (sing 1) := by
    rw [← strandRev_sing1, rightDvd_strandRev_three_iff]
  have hx1 : Monoid.RightDvd (strandRev 3 w) (sing 1) ↔ Monoid.RightDvd w (sing 0) := by
    rw [← strandRev_sing0, rightDvd_strandRev_three_iff]
  cases c with
  | g1 =>
    simp only [sb3CellSwap, sb3MemCell_g1_iff]
    exact ⟨fun h ↦ (strandRev 3).injective (h.trans (map_one _).symm), fun h ↦ by simp [h]⟩
  | g2 => simp only [sb3CellSwap, sb3MemCell_g2_iff, sb3MemCell_g3_iff, hσ0, hσ1, hg5]
  | g3 => simp only [sb3CellSwap, sb3MemCell_g3_iff, sb3MemCell_g2_iff, hσ0, hσ1, hg4]
  | g4 => simp only [sb3CellSwap, sb3MemCell_g4_iff, sb3MemCell_g5_iff, hg4, hg6]
  | g5 => simp only [sb3CellSwap, sb3MemCell_g5_iff, sb3MemCell_g4_iff, hg5, hg6]
  | g6 => simp only [sb3CellSwap, sb3MemCell_g6_iff, hg6]
  | g7 =>
    simp only [sb3CellSwap, sb3MemCell_g7_iff, sb3MemCell_g8_iff, hx0, hσ0, hσ1]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩
  | g8 =>
    simp only [sb3CellSwap, sb3MemCell_g8_iff, sb3MemCell_g7_iff, hx1, hσ0, hσ1]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩

private lemma sb3CellSeries_swap (c : SB3Cell) :
    sb3CellSeries (sb3CellSwap c) = sb3CellSeries c := by
  classical
  ext k
  rw [coeff_sb3CellSeries, coeff_sb3CellSeries, sb3CellCount_def, sb3CellCount_def]
  congr 1
  refine Finset.card_bij (fun w _ ↦ strandRev 3 w) ?_ (fun _ _ _ _ h ↦ (strandRev 3).injective h) ?_
  · intro w hw; rw [mem_sb3CellSlice_iff] at hw ⊢
    exact ⟨by rw [wordLen_strandRev, hw.1], (sb3MemCell_strandRev_iff c w).mpr hw.2⟩
  · intro w hw; rw [mem_sb3CellSlice_iff] at hw
    refine ⟨strandRev 3 w, ?_, strandRev_strandRev 3 w⟩
    rwa [mem_sb3CellSlice_iff, wordLen_strandRev, ← sb3MemCell_strandRev_iff, strandRev_strandRev]

/-- Strand-reversal symmetry gives $f_2(t) = f_3(t)$. -/
theorem sb3CellSeries_g2_eq_g3 : sb3CellSeries .g2 = sb3CellSeries .g3 :=
  sb3CellSeries_swap .g3

/-- Strand-reversal symmetry gives $f_4(t) = f_5(t)$. -/
theorem sb3CellSeries_g4_eq_g5 : sb3CellSeries .g4 = sb3CellSeries .g5 :=
  sb3CellSeries_swap .g5

/-- Strand-reversal symmetry gives $f_7(t) = f_8(t)$. -/
theorem sb3CellSeries_g7_eq_g8 : sb3CellSeries .g7 = sb3CellSeries .g8 :=
  sb3CellSeries_swap .g8

/-- Reduced relation $f_4(t) = t f_2(t)$ from the identical predecessor sets of $g_2$ and $g_4$. -/
theorem sb3CellSeries_g4_eq_X_mul_g2 :
    sb3CellSeries .g4 = PowerSeries.X * sb3CellSeries .g2 := by
  rw [sb3CellSeries_eq_X_pow_mul .g4 (by decide), sb3CellSeries_eq_X_pow_mul .g2 (by decide)]
  rw [sb3FactorLen_g4, sb3FactorLen_g2]
  change PowerSeries.X ^ 2 * (1 + ∑ j ∈ sb3Pred .g2, sb3CellSeries j) =
    PowerSeries.X * (PowerSeries.X ^ 1 * (1 + ∑ j ∈ sb3Pred .g2, sb3CellSeries j))
  ring

private lemma sum_sb3Pred_g2 :
    ∑ j ∈ sb3Pred .g2, sb3CellSeries j =
      sb3CellSeries .g2 + sb3CellSeries .g5 + sb3CellSeries .g7 + sb3CellSeries .g8 := by
  change ∑ j ∈ ({SB3Cell.g2, .g5, .g7, .g8} : Finset SB3Cell), sb3CellSeries j = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_sb3Pred_g7 :
    ∑ j ∈ sb3Pred .g7, sb3CellSeries j =
      sb3CellSeries .g3 + sb3CellSeries .g7 + sb3CellSeries .g8 := by
  change ∑ j ∈ ({SB3Cell.g3, .g7, .g8} : Finset SB3Cell), sb3CellSeries j = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_sb3Pred_g6 :
    ∑ j ∈ sb3Pred .g6, sb3CellSeries j =
      sb3CellSeries .g2 + sb3CellSeries .g3 + sb3CellSeries .g4 + sb3CellSeries .g5 +
        sb3CellSeries .g6 + sb3CellSeries .g7 + sb3CellSeries .g8 := by
  change ∑ j ∈ ({SB3Cell.g2, .g3, .g4, .g5, .g6, .g7, .g8} : Finset SB3Cell), sb3CellSeries j = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- Reduced linear relation $(1 - 2t) f_7(t) = t f_2(t) + t$ expressing $f_7$ in terms of $f_2$. -/
theorem sb3CellSeries_g7_rel :
    (1 - 2 * PowerSeries.X) * sb3CellSeries .g7 =
      PowerSeries.X * sb3CellSeries .g2 + PowerSeries.X := by
  have h7 := sb3CellSeries_eq_X_pow_mul .g7 (by decide)
  rw [sb3FactorLen_g7, pow_one, sum_sb3Pred_g7, ← sb3CellSeries_g2_eq_g3,
    ← sb3CellSeries_g7_eq_g8] at h7
  linear_combination h7

/-- Closed rational equation $(1 - 3t - t^2 + 2t^3) f_2(t) = t$ for the cell series $f_2(t)$. -/
theorem sb3CellSeries_g2_closed :
    (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * sb3CellSeries .g2 =
      PowerSeries.X := by
  have h2 := sb3CellSeries_eq_X_pow_mul .g2 (by decide)
  rw [sb3FactorLen_g2, pow_one, sum_sb3Pred_g2, ← sb3CellSeries_g4_eq_g5,
    sb3CellSeries_g4_eq_X_mul_g2, ← sb3CellSeries_g7_eq_g8] at h2
  linear_combination (1 - 2 * PowerSeries.X) * h2 + 2 * PowerSeries.X * sb3CellSeries_g7_rel

/-- Closed rational equation for the cell series $f_7(t)$:
$(1 - 2t)(1 - 3t - t^2 + 2t^3) f_7(t) = t^2 + t(1 - 3t - t^2 + 2t^3)$. -/
theorem sb3CellSeries_g7_closed :
    ((1 - 2 * PowerSeries.X) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3)) *
      sb3CellSeries .g7 =
    PowerSeries.X ^ 2 +
      PowerSeries.X * (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) := by
  linear_combination
    (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * sb3CellSeries_g7_rel +
      PowerSeries.X * sb3CellSeries_g2_closed

/-- Elimination of $f_6(t)$ (the cell divisible by $\Delta_3$):
$(1 - t^3) f^{[3]}(t) = 1 + f_2(t) + f_3(t) + f_4(t) + f_5(t) + f_7(t) + f_8(t)$. -/
theorem one_sub_X_cubed_mul_sbGeneratingSeries_three :
    (1 - PowerSeries.X ^ 3) * sbGeneratingSeries 3 =
      1 + sb3CellSeries .g2 + sb3CellSeries .g3 + sb3CellSeries .g4 +
        sb3CellSeries .g5 + sb3CellSeries .g7 + sb3CellSeries .g8 := by
  have huniv : (Finset.univ : Finset SB3Cell) =
      {.g1, .g2, .g3, .g4, .g5, .g6, .g7, .g8} := by decide
  have hsum : sbGeneratingSeries 3 =
      1 + sb3CellSeries .g2 + sb3CellSeries .g3 + sb3CellSeries .g4 + sb3CellSeries .g5 +
        sb3CellSeries .g6 + sb3CellSeries .g7 + sb3CellSeries .g8 := by
    rw [sbGeneratingSeries_three_eq_sum_cells, huniv,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, sb3CellSeries_g1]
    ring
  have h6 := sb3CellSeries_eq_X_pow_mul .g6 (by decide)
  rw [sb3FactorLen_g6, sum_sb3Pred_g6] at h6
  linear_combination (1 - PowerSeries.X ^ 3) * hsum + h6

private lemma coe_nat_poly (n : ℕ) :
    (((n : Polynomial ℤ)) : PowerSeries ℤ) = (n : PowerSeries ℤ) := by
  induction n with
  | zero => simp
  | succ m ih => simp [Nat.cast_succ, Polynomial.coe_add, Polynomial.coe_one, ih]

private lemma coe_sb3DenomPoly :
    (sb3DenomPoly : PowerSeries ℤ) =
      (1 - PowerSeries.X) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) := by
  have h2 := coe_nat_poly 2; have h3 := coe_nat_poly 3; norm_num at h2 h3
  rw [sb3DenomPoly_def]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_one, h2, h3]

/-- Exact rational generating-series identity for the $3$-strand positive singular braid monoid
$SB_3^+$ over $\mathbb{Z}$:
$$(1 - X)(1 - 3X - X^2 + 2X^3) f^{[3]}(X) = 1.$$ -/
theorem sb3DenomPoly_mul_sbGeneratingSeries_three :
    (sb3DenomPoly : PowerSeries ℤ) * sbGeneratingSeries 3 = 1 := by
  let X : PowerSeries ℤ := PowerSeries.X
  let C : PowerSeries ℤ := 1 - 3 * X - X ^ 2 + 2 * X ^ 3
  let Q : PowerSeries ℤ := X + X ^ 2 + 2 * X ^ 3
  have hQprop : PowerSeries.IsProper Q :=
    (PowerSeries.isProper_X.add (PowerSeries.isProper_X.pow (by decide))).add
      (PowerSeries.IsProper.mul_right 2 (PowerSeries.isProper_X.pow (by decide)))
  have hmul : (1 - Q) * (((1 - X) * C) * sbGeneratingSeries 3) = 1 - Q := by
    have hsys := one_sub_X_cubed_mul_sbGeneratingSeries_three
    rw [← sb3CellSeries_g2_eq_g3, ← sb3CellSeries_g4_eq_g5, sb3CellSeries_g4_eq_X_mul_g2,
      ← sb3CellSeries_g7_eq_g8] at hsys
    dsimp [C, Q, X]
    linear_combination
      (1 - 2 * PowerSeries.X) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * hsys +
      2 * (1 - 2 * PowerSeries.X) * (1 + PowerSeries.X) * sb3CellSeries_g2_closed +
      2 * sb3CellSeries_g7_closed
  rw [coe_sb3DenomPoly]
  change ((1 - X) * C) * sbGeneratingSeries 3 = 1
  calc
    ((1 - X) * C) * sbGeneratingSeries 3 =
        (PowerSeries.quasiInv Q * (1 - Q)) * (((1 - X) * C) * sbGeneratingSeries 3) := by
      rw [PowerSeries.quasiInv_mul_one_sub hQprop, one_mul]
    _ = PowerSeries.quasiInv Q * ((1 - Q) * (((1 - X) * C) * sbGeneratingSeries 3)) :=
      mul_assoc _ _ _
    _ = PowerSeries.quasiInv Q * (1 - Q) := by rw [hmul]
    _ = 1 := PowerSeries.quasiInv_mul_one_sub hQprop

/-- Exact rational generating-series identity for $SB_3^+$ over $\mathbb{R}$:
$$(1 - X)(1 - 3X - X^2 + 2X^3) f^{[3]}(X) = 1.$$ -/
theorem sb3DenomPoly_mul_sbGeneratingSeriesReal_three :
    ((1 - PowerSeries.X) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) : PowerSeries ℝ) *
      sbGeneratingSeriesReal 3 = 1 := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℝ))
    sb3DenomPoly_mul_sbGeneratingSeries_three
  rw [map_mul, map_one, ← sbGeneratingSeriesReal_eq_map, coe_sb3DenomPoly] at hmap
  simpa only [map_mul, map_sub, map_add, map_pow, PowerSeries.map_X, map_one, map_ofNat] using hmap

private lemma coe_one_sub_sb3DenomPoly :
    ((1 - sb3DenomPoly : Polynomial ℤ) : PowerSeries ℤ) =
      4 * PowerSeries.X - 2 * PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4 ∧
    PowerSeries.IsProper ((1 - sb3DenomPoly : Polynomial ℤ) : PowerSeries ℤ) := by
  have h2 := coe_nat_poly 2; have h3 := coe_nat_poly 3; have h4 := coe_nat_poly 4
  norm_num at h2 h3 h4
  refine ⟨?_, ?_⟩
  · rw [sb3DenomPoly_expanded]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_one, h2, h3, h4]
    ring
  · rw [PowerSeries.isProper_iff_coeff_zero, Polynomial.coeff_coe, sb3DenomPoly_expanded]
    simp

/-- Explicit quasi-inverse formula for the formal generating series of $SB_3^+$:
$f^{[3]}(X) = (4X - 2X^2 - 3X^3 + 2X^4)^*$. -/
theorem sbGeneratingSeries_three_eq_quasiInv :
    sbGeneratingSeries 3 =
      PowerSeries.quasiInv
        (4 * PowerSeries.X - 2 * PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 +
          2 * PowerSeries.X ^ 4) := by
  let q : Polynomial ℤ := 1 - sb3DenomPoly
  obtain ⟨hq_exp, hqprop⟩ := coe_one_sub_sb3DenomPoly
  have h1mq : (1 : PowerSeries ℤ) - (q : PowerSeries ℤ) = (sb3DenomPoly : PowerSeries ℤ) := by
    simp [q]
  rw [← hq_exp]
  calc
    sbGeneratingSeries 3 =
        (PowerSeries.quasiInv (q : PowerSeries ℤ) * (1 - (q : PowerSeries ℤ))) *
          sbGeneratingSeries 3 := by
      rw [PowerSeries.quasiInv_mul_one_sub hqprop, one_mul]
    _ = PowerSeries.quasiInv (q : PowerSeries ℤ) *
          ((sb3DenomPoly : PowerSeries ℤ) * sbGeneratingSeries 3) := by
      rw [mul_assoc, h1mq]
    _ = PowerSeries.quasiInv (q : PowerSeries ℤ) := by
      rw [sb3DenomPoly_mul_sbGeneratingSeries_three, mul_one]

/-- The formal generating series $f^{[3]}(X)$ of $SB_3^+$ is $\mathbb{Z}$-rational. -/
theorem isSemiringRational_sbGeneratingSeries_three :
    PowerSeries.IsSemiringRational (sbGeneratingSeries 3) := by
  obtain ⟨hq_exp, hqprop⟩ := coe_one_sub_sb3DenomPoly
  rw [sbGeneratingSeries_three_eq_quasiInv, ← hq_exp]
  exact (PowerSeries.isSemiringRational_coe_polynomial (1 - sb3DenomPoly)).quasiInv hqprop

/-! ### Counting recurrences, initial values, and explicit length-$2$ enumeration -/

private lemma sb3DenomPoly_mul_mk_sbCount_three :
    (sb3DenomPoly : PowerSeries ℤ) * PowerSeries.mk (fun k ↦ (sbCount 3 k : ℤ)) = 1 := by
  rw [← sbGeneratingSeries_def]; exact sb3DenomPoly_mul_sbGeneratingSeries_three

/-- The number of elements of length $0$ in $SB_3^+$ is $b_0^{[3]} = 1$. -/
theorem sbCount_three_zero : sbCount 3 0 = 1 :=
  seq_zero_of_denomPoly sb3DenomPoly_mul_mk_sbCount_three

/-- Homogeneous four-term linear recurrence for the growth sequence $b_k^{[3]}$ of $SB_3^+$:
$$b_k^{[3]} = 4 b_{k-1}^{[3]} - 2 b_{k-2}^{[3]} - 3 b_{k-3}^{[3]} + 2 b_{k-4}^{[3]}
\qquad (k \ge 1).$$ -/
theorem sbCount_three_rec_four {k : ℤ} (hk : 1 ≤ k) :
    seqExt (sbCount 3) k =
      4 * seqExt (sbCount 3) (k - 1) - 2 * seqExt (sbCount 3) (k - 2) -
        3 * seqExt (sbCount 3) (k - 3) + 2 * seqExt (sbCount 3) (k - 4) :=
  seq_rec_four_of_denomPoly sb3DenomPoly_mul_mk_sbCount_three hk

/-- Inhomogeneous three-term recurrence for the growth sequence $b_k^{[3]}$ of $SB_3^+$:
$$b_k^{[3]} = 3 b_{k-1}^{[3]} + b_{k-2}^{[3]} - 2 b_{k-3}^{[3]} + 1 \qquad (k \ge 1).$$ -/
theorem sbCount_three_rec_three {k : ℤ} (hk : 1 ≤ k) :
    seqExt (sbCount 3) k =
      3 * seqExt (sbCount 3) (k - 1) + seqExt (sbCount 3) (k - 2) -
        2 * seqExt (sbCount 3) (k - 3) + 1 :=
  seq_rec_three_of_denomPoly sb3DenomPoly_mul_mk_sbCount_three hk

/-- Initial values $b_1^{[3]} = 4$, $b_2^{[3]} = 14$, $b_3^{[3]} = 45$, $b_4^{[3]} = 142$, and
$b_5^{[3]} = 444$ for $SB_3^+$. -/
theorem sbCount_three_initial_values :
    sbCount 3 1 = 4 ∧ sbCount 3 2 = 14 ∧ sbCount 3 3 = 45 ∧
      sbCount 3 4 = 142 ∧ sbCount 3 5 = 444 :=
  seq_values_of_denomPoly sb3DenomPoly_mul_mk_sbCount_three

/-- Explicit list of the $14$ distinct elements of word length $2$ in $SB_3^+$:
$\sigma_1^2, \sigma_2 \sigma_1, \sigma_1 \sigma_2, \sigma_2^2, x_1 \sigma_1, x_1 \sigma_2,
x_2 \sigma_1, x_2 \sigma_2, \sigma_2 x_1, \sigma_1 x_2, x_1^2, x_2^2, x_2 x_1, x_1 x_2$
(indexed $0, 1$ in Lean). -/
def sb3LengthTwoList : List (PositiveSingularBraidMonoid 3) :=
  [sigma 0 ^ 2, sigma 1 * sigma 0, sigma 0 * sigma 1, sigma 1 ^ 2,
    sing 0 * sigma 0, sing 0 * sigma 1, sing 1 * sigma 0, sing 1 * sigma 1,
    sigma 1 * sing 0, sigma 0 * sing 1, sing 0 ^ 2, sing 1 ^ 2,
    sing 1 * sing 0, sing 0 * sing 1]

/-- `sb3LengthTwoList` has length $14$. -/
@[simp, grind =]
theorem sb3LengthTwoList_length : sb3LengthTwoList.length = 14 := rfl

section LengthTwoEnumeration

attribute [local instance] Classical.propDecidable

private lemma fin2_zero : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
private lemma fin2_one : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
private lemma sb3_comm0 : sing (n := 3) 0 * sigma 0 = sigma 0 * sing 0 := sing_mul_sigma_self 0
private lemma sb3_comm1 : sing (n := 3) 1 * sigma 1 = sigma 1 * sing 1 := sing_mul_sigma_self 1

/-- The finite set of elements in `sb3LengthTwoList` equals `lengthSlice 3 2`. -/
theorem sb3LengthTwoList_toFinset :
    sb3LengthTwoList.toFinset = lengthSlice 3 2 := by
  ext x
  rw [List.mem_toFinset, mem_lengthSlice_iff]
  constructor
  · intro hx
    simp only [sb3LengthTwoList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp
  · intro hx
    obtain ⟨w, rfl⟩ := ofWord_surjective 3 x
    rw [wordLen_ofWord] at hx
    rcases w with _ | ⟨g₁, _ | ⟨g₂, _ | _⟩⟩ <;> simp at hx
    simp only [ofWord_cons, ofWord_nil, mul_one]
    rcases g₁ with i | i <;> rcases g₂ with j | j <;> fin_cases i <;> fin_cases j
    all_goals
      simp only [ofGen_sigma, ofGen_sing, fin2_zero, fin2_one]
      try rw [← sb3_comm0]
      try rw [← sb3_comm1]
      simp [sb3LengthTwoList, sq]

private lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha] at h
      have hle := List.toFinset_card_le t
      omega
    · rw [Finset.card_insert_of_notMem ha, Nat.add_right_cancel_iff] at h
      exact List.nodup_cons.mpr ⟨List.mem_toFinset.not.mp ha, ih h⟩

/-- The $14$ elements of `sb3LengthTwoList` are pairwise distinct (`Nodup`). -/
theorem sb3LengthTwoList_nodup : sb3LengthTwoList.Nodup := by
  apply nodup_of_toFinset_card_eq
  rw [sb3LengthTwoList_toFinset, ← sbCount_def, sbCount_three_initial_values.2.1,
    sb3LengthTwoList_length]

/-- Witness for the typographical duplication in the inline length-$2$ list of $SB_3^+$
(where $x_2 \sigma_2$ is printed twice in place of $x_2 \sigma_1, x_2 \sigma_2$): the printed list
spans only $13$ distinct elements and omits $x_2 \sigma_1 \in \mathrm{lengthSlice}\ 3\ 2$. -/
theorem erratum_sec2_len2_list_duplicate :
    let printed : List (PositiveSingularBraidMonoid 3) :=
      [sigma 0 ^ 2, sigma 1 * sigma 0, sigma 0 * sigma 1, sigma 1 ^ 2,
        sing 0 * sigma 0, sing 0 * sigma 1, sing 1 * sigma 1, sing 1 * sigma 1,
        sigma 1 * sing 0, sigma 0 * sing 1, sing 0 ^ 2, sing 1 ^ 2,
        sing 1 * sing 0, sing 0 * sing 1]
    printed.toFinset.card = 13 ∧
      sing 1 * sigma 0 ∈ lengthSlice 3 2 ∧
      sing 1 * sigma 0 ∉ printed := by
  intro printed
  let pre : List (PositiveSingularBraidMonoid 3) :=
    [sigma 0 ^ 2, sigma 1 * sigma 0, sigma 0 * sigma 1, sigma 1 ^ 2,
      sing 0 * sigma 0, sing 0 * sigma 1]
  let suf : List (PositiveSingularBraidMonoid 3) :=
    [sing 1 * sigma 1, sigma 1 * sing 0, sigma 0 * sing 1, sing 0 ^ 2, sing 1 ^ 2,
      sing 1 * sing 0, sing 0 * sing 1]
  have hgood : sb3LengthTwoList = pre ++ (sing 1 * sigma 0) :: suf := rfl
  have hbad : printed = pre ++ (sing 1 * sigma 1) :: suf := rfl
  have hnodup := sb3LengthTwoList_nodup
  rw [hgood, List.nodup_append] at hnodup
  rcases hnodup with ⟨_, hcons_nodup, hdisj⟩
  rw [List.nodup_cons] at hcons_nodup
  have hnot_pre : sing 1 * sigma 0 ∉ pre := fun hm ↦
    hdisj (sing 1 * sigma 0) hm (sing 1 * sigma 0) List.mem_cons_self rfl
  have hnot_suf : sing 1 * sigma 0 ∉ suf := hcons_nodup.1
  have hmem_suf : sing 1 * sigma 1 ∈ suf := List.mem_cons_self
  have hne : sing 1 * sigma 0 ≠ sing 1 * sigma 1 := fun heq ↦ hnot_suf (heq ▸ hmem_suf)
  have hnot_printed : sing 1 * sigma 0 ∉ printed := by
    simp only [hbad, List.mem_append, List.mem_cons]
    exact fun h ↦ h.elim hnot_pre (fun h' ↦ h'.elim hne hnot_suf)
  have hfin_bad : printed.toFinset = (pre ++ suf).toFinset := by
    ext x; simp only [hbad, List.mem_toFinset, List.mem_append, List.mem_cons]
    exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun hx ↦ Or.inr (hx ▸ hmem_suf)) Or.inr),
      fun h ↦ h.elim Or.inl (fun hs ↦ Or.inr (Or.inr hs))⟩
  have hfin_good : sb3LengthTwoList.toFinset =
      insert (sing 1 * sigma 0) (pre ++ suf).toFinset := by
    ext x
    simp only [hgood, List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_cons]
    exact ⟨fun h ↦ h.elim (Or.inr ∘ Or.inl) (fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr)),
      fun h ↦ h.elim (Or.inr ∘ Or.inl) (fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr))⟩
  have hnot_union : sing 1 * sigma 0 ∉ (pre ++ suf).toFinset := by
    rw [List.mem_toFinset, List.mem_append]
    exact fun h ↦ h.elim hnot_pre hnot_suf
  have hcard14 : sb3LengthTwoList.toFinset.card = 14 := by
    rw [sb3LengthTwoList_toFinset, ← sbCount_def, sbCount_three_initial_values.2.1]
  rw [hfin_good, Finset.card_insert_of_notMem hnot_union] at hcard14
  refine ⟨by rw [hfin_bad]; omega, ?_, hnot_printed⟩
  rw [mem_lengthSlice_iff]
  simp

end LengthTwoEnumeration

/-! ### Analytic generating series, Binet formula, and exponential growth rate of $SB_3^+$ -/

/-- Exact Binet-type closed formula for the growth counts $b_k^{[3]}$ of $SB_3^+$:
$$b_k^{[3]} = a_0 + a_1 r_1^{-(k+1)} + a_2 r_2^{-(k+1)} + a_3 r_3^{-(k+1)}.$$ -/
theorem sbCount_three_binet (k : ℕ) :
    (sbCount 3 k : ℝ) =
      sb3Coeff₀ + sb3Coeff₁ * sb3Root₁ ^ (-(k + 1 : ℤ)) +
        sb3Coeff₂ * sb3Root₂ ^ (-(k + 1 : ℤ)) + sb3Coeff₃ * sb3Root₃ ^ (-(k + 1 : ℤ)) :=
  seq_binet_of_denomPoly
    (by rw [← sbGeneratingSeries_def]; exact sb3DenomPoly_mul_sbGeneratingSeries_three) k

/-- Analytic convergence of $\sum_{k=0}^\infty b_k^{[3]} t^k$ on the open disk $|t| < r_2$:
$$\sum_{k=0}^{\infty} b_k^{[3]} t^k = \frac{1}{(1 - t)(1 - 3t - t^2 + 2t^3)}.$$ -/
theorem hasSum_sbCount_three {t : ℝ} (ht : |t| < sb3Root₂) :
    HasSum (fun k : ℕ ↦ (sbCount 3 k : ℝ) * t ^ k)
      (1 / ((1 - t) * (1 - 3 * t - t ^ 2 + 2 * t ^ 3))) :=
  hasSum_seq_of_denomPoly
    (by rw [← sbGeneratingSeries_def]; exact sb3DenomPoly_mul_sbGeneratingSeries_three) ht

/-- Evaluation of the infinite series $\sum'_{k=0}^\infty b_k^{[3]} t^k$ for $|t| < r_2$. -/
theorem tsum_sbCount_three {t : ℝ} (ht : |t| < sb3Root₂) :
    (∑' k : ℕ, (sbCount 3 k : ℝ) * t ^ k) =
      1 / ((1 - t) * (1 - 3 * t - t ^ 2 + 2 * t ^ 3)) :=
  (hasSum_sbCount_three ht).tsum_eq

/-- Sharp leading asymptotic $b_k^{[3]} r_2^{k+1} \to a_2$ as $k \to \infty$. -/
theorem tendsto_sbCount_three_mul_root₂_pow :
    Filter.Tendsto (fun k : ℕ ↦ (sbCount 3 k : ℝ) * sb3Root₂ ^ (k + 1))
      Filter.atTop (nhds sb3Coeff₂) :=
  tendsto_seq_mul_root₂_pow_of_denomPoly
    (by rw [← sbGeneratingSeries_def]; exact sb3DenomPoly_mul_sbGeneratingSeries_three)

/-- Exponential growth rate of the $3$-strand positive singular braid monoid $SB_3^+$:
$(b_k^{[3]})^{1/k} \to r_2^{-1}$ as $k \to \infty$. -/
theorem tendsto_sbCount_three_growthRate :
    Filter.Tendsto (fun k : ℕ ↦ (sbCount 3 k : ℝ) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds sb3Root₂⁻¹) :=
  tendsto_growthRate_of_denomPoly
    (by rw [← sbGeneratingSeries_def]; exact sb3DenomPoly_mul_sbGeneratingSeries_three)

end Papers.arxiv_2311_00881
