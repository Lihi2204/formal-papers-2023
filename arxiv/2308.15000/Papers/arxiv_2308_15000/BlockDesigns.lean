module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanne L. Hall, Wayne Kelly, Yu-Chu Tian,
   "Optimal Data Distribution for Big-Data All-to-All Comparison using Finite Projective and
   Affine Planes", arXiv:2308.15000, https://arxiv.org/abs/2308.15000v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2308_15000.StorageLimit

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Balanced Incomplete Block Design ATAC Distributions, Storage Formulas, and Examples

This module formalizes All-to-All Comparison (ATAC) data distributions constructed from balanced
incomplete block designs (BIBDs), their parameter identities and uniform-weight data storage limit
$L = k / v$, exact characterizations of when a $2$-$(v, k, 1)$ design matches the two branches
$1 / \lfloor\sqrt{m}\rfloor$ and $(\lfloor\sqrt{m}\rfloor + 1) / m$ (and the minimum of the two) of
the general lower bound on $m = v(v - 1)/(k(k - 1))$ machines, and explicit realizations of the four
benchmark $2$-$(v, k, 1)$ designs $(13, 3, 1)$, $(19, 3, 1)$, $(25, 4, 1)$, and $(28, 4, 1)$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_15000.bibd_two_le_points_iff`,
  `Papers.arxiv_2308_15000.bibd_replication_mul_pred_eq`,
  `Papers.arxiv_2308_15000.bibd_points_mul_replication_eq`,
  `Papers.arxiv_2308_15000.bibd_one_isSimple`,
  `Papers.arxiv_2308_15000.bibd_one_card_machines_eq`,
  `Papers.arxiv_2308_15000.bibd_fisher_inequality`: parameter equations
  $r(k - 1) = \lambda(v - 1)$ and $v r = m k$, automatic simplicity of $2$-$(v, k, 1)$ designs,
  block count $m = v(v - 1)/(k(k - 1))$, and Fisher's inequality $v \le m$ (hence $k \le r$) for
  incomplete designs.
- `Papers.arxiv_2308_15000.isATACMatrix_incidenceMatrix_bibd`,
  `Papers.arxiv_2308_15000.isATACDistribution_bibd`,
  `Papers.arxiv_2308_15000.machineFraction_bibd`,
  `Papers.arxiv_2308_15000.storageLimit_bibd`,
  `Papers.arxiv_2308_15000.isATACDistribution_finsetBIBD`,
  `Papers.arxiv_2308_15000.storageLimit_finsetBIBD`: ATAC locality, uniform-weight machine load
  $f_i = k / v$, and data storage limit $L = k / v$ for both `BlockIncidence.IsBIBD` and
  `Finset.IsBIBD`.
- `Papers.arxiv_2308_15000.bibd_div_eq_one_div_floor_sqrt_of_cases`,
  `Papers.arxiv_2308_15000.bibd_div_eq_one_div_floor_sqrt_iff`,
  `Papers.arxiv_2308_15000.bibd_complete_storageLimit`,
  `Papers.arxiv_2308_15000.bibd_affine_storageLimit_eq_minStorageLimit`,
  `Papers.arxiv_2308_15000.bibd_double_minus_one_lowerBound_lt`: characterization of
  $k / v = 1 / \lfloor\sqrt{m}\rfloor$ by $v \in \{k, k^2, k(2k - 1)\}$ and comparison with
  `minStorageLimit` in each regime.
- `Papers.arxiv_2308_15000.bibd_div_eq_floor_sqrt_add_one_div_of_le`,
  `Papers.arxiv_2308_15000.bibd_div_eq_floor_sqrt_add_one_div_iff`,
  `Papers.arxiv_2308_15000.completeThreeBlocks_div_ne_floor_sqrt_add_one_div`,
  `Papers.arxiv_2308_15000.bibd_storageLimit_eq_lowerBoundTerm_iff`: characterization of
  $k / v = (\lfloor\sqrt{m}\rfloor + 1) / m$ for incomplete $2$-$(v, k, 1)$ designs ($k < v$) by
  $r \le \sqrt{m} + 1$ (equivalently $(r - 1)^2 \le m$), complete-design counterexample when
  $v = k$, and Fisher-inequality classification showing that a $2$-$(v, k, 1)$ design meets the
  general lower bound if and only if $v = k$, $v = k^2$, or $v = k^2 - k + 1$.
- `Papers.arxiv_2308_15000.bibd13Blocks`, `Papers.arxiv_2308_15000.bibd19Blocks`,
  `Papers.arxiv_2308_15000.bibd25Blocks`, `Papers.arxiv_2308_15000.bibd28Blocks`,
  `Papers.arxiv_2308_15000.fig2BIBDTriangles`,
  `Papers.arxiv_2308_15000.fig2BIBDTriangles_achievable`: explicit `BlockIncidence.IsBIBD` and
  `Finset.IsBIBD` constructions for $2$-$(13, 3, 1)$, $2$-$(19, 3, 1)$, $2$-$(25, 4, 1)$, and
  $2$-$(28, 4, 1)$ together with verification of all four plotted green-triangle coordinates.

## Source correspondence

- `07-BIBD.tex`:
  - Definition 11 & Equations (7)–(8) (`\label{eqn:vr}`, lines 5–26):
    `bibd_replication_mul_pred_eq`, `bibd_points_mul_replication_eq`,
    `bibd_one_replication_mul_pred_eq`, `bibd_one_points_mul_replication_eq`,
    `bibd_one_card_machines_eq`, `isATACDistribution_bibd`, `machineFraction_bibd`,
    `storageLimit_bibd`.
  - Lemma 12 & Equations (9)–(10) (`\label{lem:1onm}`, lines 31–54):
    `bibd_div_eq_one_div_floor_sqrt_of_cases`, `bibd_div_eq_one_div_floor_sqrt_iff`,
    `bibd_complete_storageLimit`, `bibd_affine_storageLimit_eq_minStorageLimit`,
    `bibd_double_minus_one_lowerBound_lt`.
  - Lemma 13 & Equations (11)–(16) (`\label{lem:monm}`, lines 55–96) & plane
    optimality remark (line 114): `bibd_div_eq_floor_sqrt_add_one_div_of_le`,
    `bibd_div_eq_floor_sqrt_add_one_div_iff`, `completeThreeBlocks_div_ne_floor_sqrt_add_one_div`,
    `bibd_storageLimit_eq_lowerBoundTerm_iff`, `bibd_projective_storageLimit_eq_minStorageLimit`.
  - Concrete $2$-$(v, k, 1)$ examples (lines 103–111):
    `bibd13Blocks`, `isBIBD_bibd13Blocks`, `storageLimit_bibd13`,
    `bibd19Blocks`, `isBIBD_bibd19Blocks`, `storageLimit_bibd19`,
    `bibd25Blocks`, `isBIBD_bibd25Blocks`, `storageLimit_bibd25`,
    `bibd28Blocks`, `isBIBD_bibd28Blocks`, `storageLimit_bibd28`.
- `Graph.tex`:
  - Figure 2 (`\label{Graph1}`, line 17): `fig2BIBDTriangles`, `fig2BIBDTriangles_achievable`.

## Formalization Notes

- **Explicit incompleteness condition `k < v` in Lemma 13 (`arXiv:2308.15000v1`, `07-BIBD.tex`,
  lines 55–61 and 85)**: Definition 11 (`07-BIBD.tex`, lines 5–6) defines a
  BIBD without requiring `k < v`, and Lemma 12 (`\label{lem:1onm}`, `07-BIBD.tex`, lines 32 and 50)
  explicitly includes the complete design case `v = k` (`m = 1` machine holding all `v` data
  groups). The proof of Lemma 13 (line 85) invokes strict inequality `v / k < (v - 1) / (k - 1)`,
  which holds if and only if `k < v`. For a complete `2-(k, k, 1)` design (`k ≥ 2`, `m = 1`,
  `r = 1`), the condition `r ≤ √m + 1` (`1 ≤ 2`) holds whereas `k / v = 1` and
  `(⌊√m⌋ + 1) / m = 2` (`completeThreeBlocks_div_ne_floor_sqrt_add_one_div`). Adding `k < v`
  explicitly yields both the implication and the converse equivalence
  (`bibd_div_eq_floor_sqrt_add_one_div_of_le`, `bibd_div_eq_floor_sqrt_add_one_div_iff`).
- **Typographical denominator in the fourth example and prose rounding note (`arXiv:2308.15000v1`,
  `07-BIBD.tex`, lines 106 and 110)**: Line 110 writes the data storage limit of a `2-(28, 4, 1)`
  design (`m = 63`) as `L = 4/26 = 0.142`, whereas `k / v = 4 / 28 = 1 / 7 ≈ 0.14285` (matching
  both the printed decimal `0.142` and the plotted coordinate `(63, 4/28)` in `Graph.tex` line 17;
  see `storageLimit_bibd28` and `bibd28_four_div_twentyEight_ne_four_div_twentySix`). In line 106,
  the prose writes `L_min = 1/7 = 0.14` at `m = 57`, whereas Theorem 4 and
  `Graph.tex` line 8 give `min((7 + 1)/57, 1/7) = 8/57 ≈ 0.14035 < 1/7`
  (`bibd19_bounds_comparison`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2308_15000

/-! ### BIBD parameter equations, simplicity, Fisher's inequality, and ATAC distributions -/

section BIBDParametersAndATAC

variable {M X : Type*} [Fintype M] [Fintype X]

/-- For an indexed `(v, k, l)`-BIBD `blocks : M → Finset X`, having at least two symbols (`2 ≤ v`)
is equivalent to having at least one machine (`Nonempty M`) and block size at least two
(`2 ≤ k`). -/
theorem bibd_two_le_points_iff {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) :
    2 ≤ v ↔ Nonempty M ∧ 2 ≤ k := by
  refine ⟨fun hv ↦ ⟨hB.nonempty hv, (hB.le_of_isTDesign hv).1⟩, fun ⟨⟨b⟩, hk⟩ ↦ ?_⟩
  have hle : (blocks b).card ≤ Fintype.card X := Finset.card_le_univ (blocks b)
  rw [hB.card_blocks b, hB.card_points] at hle
  exact hk.trans hle

/-- In any indexed `(v, k, l)`-BIBD with `2 ≤ v`, the data-group type `X` is nontrivial (hence
nonempty), the machine type `M` is nonempty, and `2 ≤ k ≤ v`. -/
theorem bibd_bounds_of_two_le {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) :
    Nontrivial X ∧ Nonempty M ∧ 2 ≤ k ∧ k ≤ v := by
  have hX : 1 < Fintype.card X := by rw [hB.card_points]; omega
  exact ⟨Fintype.one_lt_card_iff_nontrivial.mp hX, hB.nonempty hv, hB.le_of_isTDesign hv⟩

/-- Point-replication identity `r_x * (k - 1) = l * (v - 1)` for every symbol `x : X` in an indexed
`(v, k, l)`-BIBD. -/
theorem bibd_replication_mul_pred_eq {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (x : X) :
    (BlockIncidence.pointPencil blocks x).card * (k - 1) = l * (v - 1) :=
  (hB.card_pointPencil_mul_sub_one_eq x).trans (Nat.mul_comm _ _)

/-- In an indexed `(v, k, l)`-BIBD with `2 ≤ v`, every symbol `x : X` appears on
`l * (v - 1) / (k - 1)` machines. -/
theorem bibd_card_pointPencil_eq {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) (x : X) :
    (BlockIncidence.pointPencil blocks x).card = l * (v - 1) / (k - 1) := by
  rw [Nat.mul_comm l (v - 1)]
  exact hB.card_pointPencil_eq (hB.le_of_isTDesign hv).1 x

/-- Parameter equation `r * (k - 1) = l * (v - 1)` for `r = l * (v - 1) / (k - 1)` in an indexed
`(v, k, l)`-BIBD with `2 ≤ v`. -/
theorem bibd_mul_pred_eq {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) :
    (l * (v - 1) / (k - 1)) * (k - 1) = l * (v - 1) := by
  obtain ⟨x⟩ := (bibd_bounds_of_two_le hB hv).1.to_nonempty
  rw [← bibd_card_pointPencil_eq hB hv x, bibd_replication_mul_pred_eq hB x]

/-- Total incidence identity `v * r = m * k` for `r = l * (v - 1) / (k - 1)` and
`m = Fintype.card M` in an indexed `(v, k, l)`-BIBD with `2 ≤ v`. -/
theorem bibd_points_mul_replication_eq {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) :
    v * (l * (v - 1) / (k - 1)) = Fintype.card M * k := by
  have := hB.isOneDesign (hB.le_of_isTDesign hv).1
  have h1 := BlockIncidence.IsOneDesign.card_blocks_mul_eq
    (blocks := blocks) (v := v) (k := k) (r := (v - 1) * l / (k - 1))
  rw [Nat.mul_comm l (v - 1)]
  exact h1.symm

/-- Every indexed `2-(v, k, 1)` design with `2 ≤ v` is simple (`Function.Injective blocks`), i.e.,
no two distinct machines hold the exact same set of data groups. -/
theorem bibd_one_isSimple {blocks : M → Finset X} {v k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) :
    BlockIncidence.IsSimple blocks := by
  classical
  rw [BlockIncidence.isSimple_iff]
  intro b₁ b₂ heq
  have hk : 2 ≤ (blocks b₁).card := (hB.card_blocks b₁).symm ▸ (hB.le_of_isTDesign hv).1
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk
  have hcard1 : ((Finset.univ : Finset M).filter (fun b ↦ T ⊆ blocks b)).card ≤ 1 := by
    rw [hB.card_filter_subset_eq hTcard]
  exact Finset.card_le_one.mp hcard1 b₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, hTsub⟩) b₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b₂, heq ▸ hTsub⟩)

/-- For any indexed `2-(v, k, 1)` design with `2 ≤ v`, the block image `Finset.univ.image blocks` is
a set-based `(v, k, 1)`-BIBD of cardinality `Fintype.card M`. -/
theorem bibd_one_image_isBIBD [DecidableEq X] {blocks : M → Finset X} {v k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) :
    (Finset.univ.image blocks).IsBIBD v k 1 ∧
      (Finset.univ.image blocks).card = Fintype.card M := by
  have hs := bibd_one_isSimple hB hv
  exact ⟨hB.isBIBD_image_of_isSimple hs,
    (Finset.card_image_of_injective Finset.univ hs).trans Finset.card_univ⟩

/-- In a `2-(v, k, 1)` design with `2 ≤ v`, every symbol `x : X` appears on `(v - 1) / (k - 1)`
machines, `(k - 1) ∣ (v - 1)`, and `((v - 1) / (k - 1)) * (k - 1) = v - 1`. -/
theorem bibd_one_replication_mul_pred_eq {blocks : M → Finset X} {v k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) :
    (∀ x : X, (BlockIncidence.pointPencil blocks x).card = (v - 1) / (k - 1)) ∧
      (k - 1) ∣ (v - 1) ∧ ((v - 1) / (k - 1)) * (k - 1) = v - 1 :=
  ⟨fun x ↦ by simpa using bibd_card_pointPencil_eq hB hv x,
    by simpa using hB.sub_one_dvd_mul (by omega : 1 ≤ v),
    by simpa using bibd_mul_pred_eq hB hv⟩

/-- In a `2-(v, k, 1)` design with `2 ≤ v`, `v * ((v - 1) / (k - 1)) = Fintype.card M * k`. -/
theorem bibd_one_points_mul_replication_eq {blocks : M → Finset X} {v k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) :
    v * ((v - 1) / (k - 1)) = Fintype.card M * k := by
  simpa using bibd_points_mul_replication_eq hB hv

/-- In a `2-(v, k, 1)` design with `2 ≤ v`, `k * (k - 1) ∣ v * (v - 1)` and the number of machines
equals `v * (v - 1) / (k * (k - 1))`. -/
theorem bibd_one_card_machines_eq {blocks : M → Finset X} {v k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) :
    k * (k - 1) ∣ v * (v - 1) ∧ Fintype.card M = v * (v - 1) / (k * (k - 1)) := by
  have hk : 2 ≤ k := (hB.le_of_isTDesign hv).1
  exact ⟨by simpa using hB.mul_sub_one_dvd hk, by simpa using hB.card_blocks_eq hk⟩

/-- Fisher's inequality for an incomplete indexed `(v, k, l)`-BIBD (`2 ≤ v` and `k < v`):
`v ≤ Fintype.card M` and `k ≤ l * (v - 1) / (k - 1)`. -/
theorem bibd_fisher_inequality {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) (hk : k < v) :
    v ≤ Fintype.card M ∧ k ≤ l * (v - 1) / (k - 1) := by
  have := hB.configurationIsBlockDesign
  have hle := Configuration.IsBlockDesign.fintypeCard_points_le_fintypeCard_lines
    (P := X) (L := BlockIncidence.Line blocks) (k := k) (m := l)
    (hB.card_points ▸ hv) (hB.card_points ▸ hk) hB.pos
  rw [hB.card_points, BlockIncidence.Line.fintypeCard_eq] at hle
  refine ⟨hle, Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < v)⟩
  rw [bibd_points_mul_replication_eq hB hv]
  exact Nat.mul_le_mul_right k hle

/-- The real `0`-`1` incidence matrix of any indexed `(v, k, l)`-BIBD with `2 ≤ v` is an ATAC
incidence matrix. -/
theorem isATACMatrix_incidenceMatrix_bibd {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) :
    IsATACMatrix (BlockIncidence.incidenceMatrix ℝ blocks) := by
  classical
  have ⟨hX, _, _, _⟩ := bibd_bounds_of_two_le hB hv
  rw [isATACMatrix_incidenceMatrix_iff]
  intro p₁ p₂
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · obtain ⟨q, hq⟩ := exists_ne p₁
    obtain ⟨i, hi⟩ := Finset.card_pos.mp ((hB.card_filter_pair_eq hq.symm) ▸ hB.pos)
    have hmem := (Finset.mem_filter.mp hi).2.1
    exact ⟨i, hmem, hmem⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp ((hB.card_filter_pair_eq hne) ▸ hB.pos)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Pairing the incidence matrix of an indexed `(v, k, l)`-BIBD (`2 ≤ v`) with `uniformWeights X`
yields a valid ATAC data distribution. -/
theorem isATACDistribution_bibd {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) :
    IsATACDistribution (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) := by
  have : Nonempty X := (bibd_bounds_of_two_le hB hv).1.to_nonempty
  exact isATACDistribution_iff.mpr ⟨isATACMatrix_incidenceMatrix_bibd hB hv,
    isSimplexVec_uniformWeights X⟩

/-- Under `uniformWeights X`, every machine in an indexed `(v, k, l)`-BIBD stores data fraction
`k / v`. -/
theorem machineFraction_bibd {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (i : M) :
    machineFraction (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) i =
      (k : ℝ) / (v : ℝ) := by
  rw [machineFraction_incidenceMatrix_uniformWeights, hB.card_blocks i, hB.card_points]

/-- The data storage limit of the uniform-weight ATAC distribution associated to an indexed
`(v, k, l)`-BIBD (`2 ≤ v`) equals `k / v`. -/
theorem storageLimit_bibd {blocks : M → Finset X} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) :
    storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) =
      (k : ℝ) / (v : ℝ) := by
  have : Nonempty M := hB.nonempty hv
  exact storageLimit_eq_of_const (machineFraction_bibd hB)

/-- Any indexed `(v, k, l)`-BIBD on `m` machines (`2 ≤ v`) bounds `minStorageLimit m` from above by
`k / v`. -/
theorem minStorageLimit_le_bibd {blocks : M → Finset X} {v k l m : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hv : 2 ≤ v) (hm : Fintype.card M = m) :
    minStorageLimit m ≤ (k : ℝ) / (v : ℝ) := by
  rw [← storageLimit_bibd hB hv]
  exact minStorageLimit_le_storageLimit hm (isATACDistribution_bibd hB hv)

/-- Set-based `Finset.IsBIBD` bridge: for any `B : Finset (Finset X)` satisfying `B.IsBIBD v k l`
with `2 ≤ v`, the subtype-indexed incidence matrix and `uniformWeights X` form an ATAC distribution.
-/
theorem isATACDistribution_finsetBIBD {B : Finset (Finset X)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) (hv : 2 ≤ v) :
    IsATACDistribution (BlockIncidence.incidenceMatrix ℝ (fun b : B ↦ b.1)) (uniformWeights X) :=
  isATACDistribution_bibd (Finset.isBIBD_iff_blockIncidence.mp hB) hv

/-- Storage limit `k / v` for the uniform-weight ATAC distribution of a set-based `(v, k, l)`-BIBD
(`2 ≤ v`). -/
theorem storageLimit_finsetBIBD {B : Finset (Finset X)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) (hv : 2 ≤ v) :
    storageLimit (BlockIncidence.incidenceMatrix ℝ (fun b : B ↦ b.1)) (uniformWeights X) =
      (k : ℝ) / (v : ℝ) :=
  storageLimit_bibd (Finset.isBIBD_iff_blockIncidence.mp hB) hv

end BIBDParametersAndATAC

/-! ### Characterization of `k / v = 1 / ⌊√m⌋` for `2-(v, k, 1)` designs -/

section OneDivFloorSqrtCharacterization

private lemma natSqrt_eq_of_bounds {m s : ℕ} (h1 : s * s ≤ m) (h2 : m < (s + 1) * (s + 1)) :
    Nat.sqrt m = s := by
  have hle : s ≤ Nat.sqrt m := Nat.le_sqrt.mpr h1
  have hlt : Nat.sqrt m < s + 1 := Nat.sqrt_lt.mpr h2
  omega

/-- Arithmetic characterization of `k / v = 1 / ⌊√m⌋` under the `2-(v, k, 1)` divisibility and
block-count equations (`2 ≤ k ≤ v`): `(k : ℝ) / v = 1 / ⌊√m⌋₊` holds if and only if
`v = k ∨ v = k ^ 2 ∨ v = k * (2 * k - 1)`. -/
theorem div_eq_one_div_floor_sqrt_iff_of_dvd {v k m : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v)
    (hdvd1 : (k - 1) ∣ (v - 1)) (hdvd2 : k * (k - 1) ∣ v * (v - 1))
    (hm : m = v * (v - 1) / (k * (k - 1))) :
    (k : ℝ) / (v : ℝ) = 1 / (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) ↔
      v = k ∨ v = k ^ 2 ∨ v = k * (2 * k - 1) := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  let r := (v - 1) / (k - 1)
  have hrk : r * (k - 1) = v - 1 := Nat.div_mul_cancel hdvd1
  have hmk_sub : m * (k * (k - 1)) = v * (v - 1) := hm ▸ Nat.div_mul_cancel hdvd2
  have hmk : m * k = v * r := by
    refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) ?_
    calc (m * k) * (k - 1) = m * (k * (k - 1)) := by ring
      _ = v * (v - 1) := hmk_sub
      _ = v * (r * (k - 1)) := by rw [hrk]
      _ = (v * r) * (k - 1) := by ring
  have hv2 : 2 ≤ v := hk.trans hkv
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hpos
    · rw [hr0, zero_mul] at hrk; omega
    · exact hpos
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · rw [hm0, zero_mul] at hmk; nlinarith
    · exact hpos
  constructor
  · intro heq
    set s := Nat.sqrt m
    have hs_pos : 0 < s := Nat.sqrt_pos.mpr hm_pos
    have hv_real : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_real : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have hks_real : (k : ℝ) * (s : ℝ) = (v : ℝ) := by
      have hcross := (div_eq_div_iff hv_real hs_real).mp heq; linarith
    have hv_eq : v = k * s := by exact_mod_cast hks_real.symm
    have hms : m = s * r :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by rw [hmk, hv_eq]; ring)
    have hsr1 : s ≤ r := Nat.le_of_mul_le_mul_left (hms ▸ Nat.sqrt_le m) hs_pos
    have hsr2 : r ≤ s + 2 := by
      have hlt_sq : s * r < (s + 1) * (s + 1) := hms ▸ Nat.lt_succ_sqrt m
      by_contra hgt; have : s + 3 ≤ r := by omega
      nlinarith
    have hrk_int : (r : ℤ) * ((k : ℤ) - 1) = (k : ℤ) * (s : ℤ) - 1 := by
      have h := congrArg (Nat.cast (R := ℤ)) hrk
      rw [hv_eq] at h
      push_cast [show 1 ≤ k by omega, show 1 ≤ k * s by nlinarith] at h
      exact h
    rcases (by omega : r = s ∨ r = s + 1 ∨ r = s + 2) with hrs | hrs | hrs
    · left; rw [hrs] at hrk_int
      have hs1 : s = 1 := by exact_mod_cast (by linear_combination -hrk_int : (s : ℤ) = 1)
      rw [hv_eq, hs1, mul_one]
    · right; left; rw [hrs] at hrk_int; push_cast at hrk_int
      have hsk : s = k := by exact_mod_cast (by linear_combination -hrk_int : (s : ℤ) = (k : ℤ))
      rw [hv_eq, hsk, sq]
    · right; right; rw [hrs] at hrk_int; push_cast at hrk_int
      have hs2k : s = 2 * k - 1 := by
        have : (s : ℤ) = 2 * (k : ℤ) - 1 := by linear_combination -hrk_int
        zify [show 1 ≤ 2 * k by omega]; exact this
      rw [hv_eq, hs2k]
  · rintro (hvk | hvk | hvk) <;> subst hvk
    · rw [hm, Nat.div_self (Nat.mul_pos (by omega) (by omega)),
        show Nat.sqrt 1 = 1 from natSqrt_eq_of_bounds (by omega) (by omega)]
      simp [Nat.cast_ne_zero.mpr (by omega : v ≠ 0)]
    · have hmul_eq : k ^ 2 * (k ^ 2 - 1) = (k * (k + 1)) * (k * (k - 1)) := by
        zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 by nlinarith]; ring
      have hm_eq : m = k * (k + 1) := by
        rw [hm, hmul_eq, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
      rw [hm_eq, natSqrt_eq_of_bounds (s := k) (by nlinarith) (by nlinarith)]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    · have h2k : 1 ≤ 2 * k := by omega
      have hmul_eq :
          (k * (2 * k - 1)) * (k * (2 * k - 1) - 1) =
            ((2 * k - 1) * (2 * k + 1)) * (k * (k - 1)) := by
        have h2k1 : 3 ≤ 2 * k - 1 := by omega
        zify [show 1 ≤ k by omega, h2k, show 1 ≤ k * (2 * k - 1) by nlinarith]; ring
      have hm_eq : m = (2 * k - 1) * (2 * k + 1) := by
        rw [hm, hmul_eq, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
      have hsqrt : Nat.sqrt m = 2 * k - 1 := by
        rw [hm_eq]; refine natSqrt_eq_of_bounds (by zify [h2k]; nlinarith) ?_
        rw [show 2 * k - 1 + 1 = 2 * k by omega]; zify [h2k]; nlinarith
      rw [hsqrt]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2k_ne : ((2 * k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp

/-- Forward implication for `2-(v, k, 1)` designs: if `D` is a `2-(v, k, 1)` design (`2 ≤ v`) with
`m` blocks and `v = k`, `v = k ^ 2`, or `v = k * (2 * k - 1)`, then `k / v = 1 / ⌊√m⌋₊`. -/
theorem bibd_div_eq_one_div_floor_sqrt_of_cases {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k m : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) (hm : Fintype.card M = m)
    (hcases : v = k ∨ v = k ^ 2 ∨ v = k * (2 * k - 1)) :
    (k : ℝ) / (v : ℝ) = 1 / (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) := by
  have ⟨_, _, hk2, hkv⟩ := bibd_bounds_of_two_le hB hv
  have ⟨_, hdvd1, _⟩ := bibd_one_replication_mul_pred_eq hB hv
  have ⟨hdvd2, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  exact (div_eq_one_div_floor_sqrt_iff_of_dvd hk2 hkv hdvd1 hdvd2 (hm.symm.trans hm_eq)).mpr hcases

/-- Exact bidirectional characterization for `2-(v, k, 1)` designs (`2 ≤ v`): on `m` machines,
`k / v = 1 / ⌊√m⌋₊` holds if and only if `v = k`, `v = k ^ 2`, or `v = k * (2 * k - 1)`. -/
theorem bibd_div_eq_one_div_floor_sqrt_iff {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k m : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) (hm : Fintype.card M = m) :
    (k : ℝ) / (v : ℝ) = 1 / (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) ↔
      v = k ∨ v = k ^ 2 ∨ v = k * (2 * k - 1) := by
  have ⟨_, _, hk2, hkv⟩ := bibd_bounds_of_two_le hB hv
  have ⟨_, hdvd1, _⟩ := bibd_one_replication_mul_pred_eq hB hv
  have ⟨hdvd2, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  exact div_eq_one_div_floor_sqrt_iff_of_dvd hk2 hkv hdvd1 hdvd2 (hm.symm.trans hm_eq)

/-- Complete-design case `v = k` (`2 ≤ v`): a `2-(k, k, 1)` design has `m = 1` machine holding all
data groups (`blocks b = Finset.univ`) and storage limit `1 = minStorageLimit 1`. -/
theorem bibd_complete_storageLimit {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) (hvk : v = k) :
    Fintype.card M = 1 ∧ (∀ b : M, blocks b = Finset.univ) ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) = 1 ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) =
        minStorageLimit 1 := by
  subst hvk
  have ⟨_, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  have hm1 : Fintype.card M = 1 :=
    hm_eq.trans (Nat.div_self (Nat.mul_pos (by omega) (by omega)))
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hm1, fun b ↦ Finset.eq_univ_of_card (blocks b) ((hB.card_blocks b).trans
    hB.card_points.symm), ?_, ?_⟩
  · rw [storageLimit_bibd hB hv]; exact div_self hv_ne
  · rw [storageLimit_bibd hB hv, minStorageLimit_one]; exact div_self hv_ne

/-- Affine-plane parameter case `v = k ^ 2` (`2 ≤ k`): any `2-(k^2, k, 1)` design has
`m = k * (k + 1)` machines and achieves the minimal storage limit
`minStorageLimit (k * (k + 1)) = 1 / k`. -/
theorem bibd_affine_storageLimit_eq_minStorageLimit {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks (k ^ 2) k 1) (hk : 2 ≤ k) :
    Fintype.card M = k * (k + 1) ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) = 1 / (k : ℝ) ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) =
        minStorageLimit (k * (k + 1)) := by
  have hv : 2 ≤ k ^ 2 := by nlinarith
  have ⟨_, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  have hmul_eq : k ^ 2 * (k ^ 2 - 1) = (k * (k + 1)) * (k * (k - 1)) := by
    zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 by nlinarith]; ring
  have hm_card : Fintype.card M = k * (k + 1) := by
    rw [hm_eq, hmul_eq, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
  have hstor :
      storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) = 1 / (k : ℝ) := by
    rw [storageLimit_bibd hB hv]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  have hm_pos : 0 < k * (k + 1) := by nlinarith
  have hsqrt : Nat.sqrt (k * (k + 1)) = k := natSqrt_eq_of_bounds (by nlinarith) (by nlinarith)
  have hlb : lowerBoundTerm (k * (k + 1)) (Nat.sqrt (k * (k + 1))) = 1 / (k : ℝ) := by
    rw [lowerBoundTerm_sqrt_eq_if hm_pos, hsqrt, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
  have hmin : 1 / (k : ℝ) ≤ minStorageLimit (k * (k + 1)) :=
    hlb ▸ lowerBoundTerm_sqrt_le_minStorageLimit hm_pos
  exact ⟨hm_card, hstor,
    (storageLimit_eq_minStorageLimit_of_le hm_card (isATACDistribution_bibd hB hv)
      hstor.le hmin).1⟩

/-- Third `1 / ⌊√m⌋` parameter family `v = k * (2 * k - 1)` (`2 ≤ k`): here `m = 4 * k ^ 2 - 1` and
`⌊√m⌋₊ = 2 * k - 1`, so `(⌊√m⌋₊ + 1) / m < 1 / ⌊√m⌋₊ = k / v`, meaning the storage limit of a
`2-(k(2k - 1), k, 1)` design strictly exceeds the general lower bound
`lowerBoundTerm m (Nat.sqrt m)`. -/
theorem bibd_double_minus_one_lowerBound_lt {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {k m : ℕ}
    (hB : BlockIncidence.IsBIBD blocks (k * (2 * k - 1)) k 1) (hk : 2 ≤ k)
    (hm : Fintype.card M = m) :
    m = 4 * k ^ 2 - 1 ∧ ⌊Real.sqrt (m : ℝ)⌋₊ = 2 * k - 1 ∧
      ((⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) + 1) / (m : ℝ) < 1 / (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) ∧
      lowerBoundTerm m (Nat.sqrt m) <
        storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) := by
  have h2k1 : 3 ≤ 2 * k - 1 := by omega
  have hv : 2 ≤ k * (2 * k - 1) := by nlinarith
  have ⟨_, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  have hmul_eq :
      (k * (2 * k - 1)) * (k * (2 * k - 1) - 1) = (4 * k ^ 2 - 1) * (k * (k - 1)) := by
    zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega, show 1 ≤ k * (2 * k - 1) by nlinarith,
      show 1 ≤ 4 * k ^ 2 by nlinarith]; ring
  have hm_val : m = 4 * k ^ 2 - 1 := by
    rw [← hm, hm_eq, hmul_eq, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
  have hprod : 4 * k ^ 2 - 1 = (2 * k - 1) * (2 * k + 1) := by
    zify [show 1 ≤ 2 * k by omega, show 1 ≤ 4 * k ^ 2 by nlinarith]; ring
  have hsqrt_nat : Nat.sqrt m = 2 * k - 1 := by
    have h2k : 1 ≤ 2 * k := by omega
    rw [hm_val, hprod]; refine natSqrt_eq_of_bounds (by zify [h2k]; nlinarith) ?_
    rw [show 2 * k - 1 + 1 = 2 * k by omega]; zify [h2k]; nlinarith
  have hfloor : ⌊Real.sqrt (m : ℝ)⌋₊ = 2 * k - 1 := by
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]; exact hsqrt_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by rw [hm_val, hprod]; nlinarith)
  have hs_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict :
      (((2 * k - 1 : ℕ) : ℝ) + 1) / (m : ℝ) < 1 / ((2 * k - 1 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ hm_pos hs_pos]
    have hm_real : (m : ℝ) = ((2 * k - 1 : ℕ) : ℝ) * (((2 * k - 1 : ℕ) : ℝ) + 2) := by
      rw [hm_val, hprod, ← (by omega : (2 * k - 1) + 2 = 2 * k + 1)]; push_cast; ring
    nlinarith
  refine ⟨hm_val, hfloor, by rwa [hfloor], ?_⟩
  rw [storageLimit_bibd hB hv,
    bibd_div_eq_one_div_floor_sqrt_of_cases hB hv hm (Or.inr (Or.inr rfl)), hfloor,
    lowerBoundTerm_def, hsqrt_nat]
  exact (min_le_left _ _).trans_lt hstrict

end OneDivFloorSqrtCharacterization

/-! ### Characterization of `(⌊√m⌋ + 1) / m`, complete counterexample, and plane optimality -/

section FloorSqrtAddOneCharacterization

/-- Arithmetic characterization of `k / v = (⌊√m⌋ + 1) / m` for incomplete `2-(v, k, 1)` parameters
(`2 ≤ k` and `k < v`): with `r = (v - 1) / (k - 1)` and `m = v * (v - 1) / (k * (k - 1))`, the
equalities `(k : ℝ) / v = (⌊√m⌋₊ + 1) / m`, `r = ⌊√m⌋₊ + 1`, `(r - 1) ^ 2 ≤ m`, and
`(r : ℝ) ≤ Real.sqrt m + 1` are all equivalent. -/
theorem div_eq_floor_sqrt_add_one_div_iff_of_lt {v k r m : ℕ}
    (hk : 2 ≤ k) (hkv : k < v)
    (hdvd1 : (k - 1) ∣ (v - 1)) (hdvd2 : k * (k - 1) ∣ v * (v - 1))
    (hr : r = (v - 1) / (k - 1)) (hm : m = v * (v - 1) / (k * (k - 1))) :
    ((k : ℝ) / (v : ℝ) = ((⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) + 1) / (m : ℝ) ↔
        (r : ℝ) ≤ Real.sqrt (m : ℝ) + 1) ∧
      ((r : ℝ) ≤ Real.sqrt (m : ℝ) + 1 ↔ (r - 1) ^ 2 ≤ m) ∧
      ((r - 1) ^ 2 ≤ m ↔ r = ⌊Real.sqrt (m : ℝ)⌋₊ + 1) := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  have hrk : r * (k - 1) = v - 1 := hr ▸ Nat.div_mul_cancel hdvd1
  have hmk_sub : m * (k * (k - 1)) = v * (v - 1) := hm ▸ Nat.div_mul_cancel hdvd2
  have hmk : m * k = v * r := by
    refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) ?_
    calc (m * k) * (k - 1) = m * (k * (k - 1)) := by ring
      _ = v * (v - 1) := hmk_sub
      _ = v * (r * (k - 1)) := by rw [hrk]
      _ = (v * r) * (k - 1) := by ring
  have hr2 : 2 ≤ r := by
    by_contra hlt; have : r ≤ 1 := by omega
    have : r * (k - 1) ≤ k - 1 := by nlinarith
    omega
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hmk; nlinarith
  have hm_lt_r2 : m < r * r := by
    have hv_lt_rk : v < r * k := by
      zify [show 1 ≤ k by omega, show 1 ≤ v by omega] at hrk; zify; linarith
    refine (Nat.mul_lt_mul_right (by omega : 0 < k)).mp ?_
    calc m * k = v * r := hmk
      _ < (r * k) * r := Nat.mul_lt_mul_of_pos_right hv_lt_rk (by omega)
      _ = (r * r) * k := by ring
  have hiff_sqrt_sq : (r : ℝ) ≤ Real.sqrt (m : ℝ) + 1 ↔ (r - 1) ^ 2 ≤ m := by
    have hr1_nonneg : 0 ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      linarith
    have hcast_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    constructor
    · intro hle
      have hsub : (r : ℝ) - 1 ≤ Real.sqrt (m : ℝ) := by linarith
      have hmul := mul_le_mul hsub hsub hr1_nonneg (Real.sqrt_nonneg (m : ℝ))
      rw [Real.mul_self_sqrt (Nat.cast_nonneg m), ← sq, ← hcast_sub] at hmul
      exact_mod_cast hmul
    · intro hsq_nat
      have hsq_real : ((r : ℝ) - 1) ^ 2 ≤ (m : ℝ) := by rw [← hcast_sub]; exact_mod_cast hsq_nat
      have hsub : (r : ℝ) - 1 ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hsq_real
      linarith
  have hiff_sq_eq : (r - 1) ^ 2 ≤ m ↔ r = Nat.sqrt m + 1 := by
    refine ⟨fun hsq ↦ ?_, fun hr_eq ↦ ?_⟩
    · have h2 : m < (r - 1 + 1) * (r - 1 + 1) := by rwa [show r - 1 + 1 = r by omega]
      have hsqrt : Nat.sqrt m = r - 1 := natSqrt_eq_of_bounds (by simpa [sq] using hsq) h2
      omega
    · have hsqrt : Nat.sqrt m = r - 1 := by omega
      simpa [sq] using (hsqrt ▸ Nat.sqrt_le m)
  have hiff_div_eq :
      (k : ℝ) / (v : ℝ) = ((Nat.sqrt m : ℝ) + 1) / (m : ℝ) ↔ r = Nat.sqrt m + 1 := by
    have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkv_eq_rm : (k : ℝ) / (v : ℝ) = (r : ℝ) / (m : ℝ) := by
      rw [div_eq_div_iff hv_ne hm_ne]
      have hcast := congrArg (Nat.cast (R := ℝ)) hmk; push_cast at hcast; linarith
    rw [hkv_eq_rm, div_left_inj₀ hm_ne]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  exact ⟨hiff_div_eq.trans (hiff_sqrt_sq.trans hiff_sq_eq).symm, hiff_sqrt_sq, hiff_sq_eq⟩

/-- For an incomplete `2-(v, k, 1)` design (`2 ≤ v` and `k < v`) with `m` blocks and replication
`r = (v - 1) / (k - 1)`, if `r ≤ √m + 1`, then `k / v = (⌊√m⌋₊ + 1) / m`. -/
theorem bibd_div_eq_floor_sqrt_add_one_div_of_le {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k r m : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) (hkv : k < v)
    (hm : Fintype.card M = m) (hr : r = (v - 1) / (k - 1))
    (hle : (r : ℝ) ≤ Real.sqrt (m : ℝ) + 1) :
    (k : ℝ) / (v : ℝ) = ((⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) + 1) / (m : ℝ) := by
  have hk2 : 2 ≤ k := (hB.le_of_isTDesign hv).1
  have ⟨_, hdvd1, _⟩ := bibd_one_replication_mul_pred_eq hB hv
  have ⟨hdvd2, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  exact (div_eq_floor_sqrt_add_one_div_iff_of_lt hk2 hkv hdvd1 hdvd2 hr
    (hm.symm.trans hm_eq)).1.mpr hle

/-- Full equivalence for an incomplete `2-(v, k, 1)` design (`2 ≤ v` and `k < v`):
`k / v = (⌊√m⌋₊ + 1) / m` holds if and only if `r ≤ √m + 1`, if and only if `(r - 1) ^ 2 ≤ m`. -/
theorem bibd_div_eq_floor_sqrt_add_one_div_iff {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k r m : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) (hkv : k < v)
    (hm : Fintype.card M = m) (hr : r = (v - 1) / (k - 1)) :
    ((k : ℝ) / (v : ℝ) = ((⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) + 1) / (m : ℝ) ↔
        (r : ℝ) ≤ Real.sqrt (m : ℝ) + 1) ∧
      ((r : ℝ) ≤ Real.sqrt (m : ℝ) + 1 ↔ (r - 1) ^ 2 ≤ m) := by
  have hk2 : 2 ≤ k := (hB.le_of_isTDesign hv).1
  have ⟨_, hdvd1, _⟩ := bibd_one_replication_mul_pred_eq hB hv
  have ⟨hdvd2, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  have hall := div_eq_floor_sqrt_add_one_div_iff_of_lt hk2 hkv hdvd1 hdvd2 hr (hm.symm.trans hm_eq)
  exact ⟨hall.1, hall.2.1⟩

/-- Complete `2-(3, 3, 1)` block family on `Fin 3` (`m = 1` machine holding all `3` symbols),
demonstrating why `k < v` is required in `bibd_div_eq_floor_sqrt_add_one_div_of_le`. -/
@[expose] def completeThreeBlocks : Fin 1 → Finset (Fin 3) :=
  fun _ ↦ Finset.univ

/-- Definitional unfolding of `completeThreeBlocks`. -/
lemma completeThreeBlocks_def : completeThreeBlocks = fun _ ↦ (Finset.univ : Finset (Fin 3)) := rfl

/-- Evaluation of `completeThreeBlocks`. -/
@[simp, grind =]
lemma completeThreeBlocks_apply (i : Fin 1) : completeThreeBlocks i = Finset.univ := rfl

/-- Sharpness witness showing that without the incompleteness hypothesis `k < v`, the complete
`2-(3, 3, 1)` design `completeThreeBlocks` (`v = 3`, `k = 3`, `m = 1`, `r = 1`) satisfies both
`BlockIncidence.IsBIBD` and `Finset.IsBIBD` as well as `r ≤ √m + 1`, yet `k / v = 1` while
`(⌊√m⌋₊ + 1) / m = 2`. -/
theorem completeThreeBlocks_div_ne_floor_sqrt_add_one_div :
    BlockIncidence.IsBIBD completeThreeBlocks 3 3 1 ∧
      ({Finset.univ} : Finset (Finset (Fin 3))).IsBIBD 3 3 1 ∧
      Fintype.card (Fin 1) = 3 * (3 - 1) / (3 * (3 - 1)) ∧
      (3 - 1) / (3 - 1) = 1 ∧
      ((1 : ℕ) : ℝ) ≤ Real.sqrt ((1 : ℕ) : ℝ) + 1 ∧
      ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ≠
        ((⌊Real.sqrt ((1 : ℕ) : ℝ)⌋₊ : ℝ) + 1) / ((1 : ℕ) : ℝ) := by
  have hset : ({Finset.univ} : Finset (Finset (Fin 3))).IsBIBD 3 3 1 := by
    have hpow := Finset.isBIBD_powersetCard_univ (V := Fin 3) (k := 3) (by decide) (by simp)
    have heq : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
    simpa [heq] using hpow
  have hind : BlockIncidence.IsBIBD completeThreeBlocks 3 3 1 := by
    rw [BlockIncidence.isBIBD_iff]
    refine ⟨Fintype.card_fin 3, Nat.one_pos, fun _ ↦ by simp, fun T _ ↦ ?_⟩
    have hfilt :
        (Finset.univ : Finset (Fin 1)).filter (fun b ↦ T ⊆ completeThreeBlocks b) = Finset.univ :=
      Finset.filter_eq_self.mpr fun _ _ ↦ Finset.subset_univ T
    exact congrArg Finset.card hfilt
  refine ⟨hind, hset, by decide, by decide, ?_, ?_⟩
  · rw [Nat.cast_one, Real.sqrt_one]; norm_num
  · rw [Real.nat_floor_real_sqrt_eq_nat_sqrt,
      show Nat.sqrt 1 = 1 from natSqrt_eq_of_bounds (by omega) (by omega)]; norm_num

/-- Projective-plane parameter case `v = k ^ 2 - k + 1` (`2 ≤ k`, order `n = k - 1 ≥ 1`): any
`2-(k^2 - k + 1, k, 1)` design has `m = k ^ 2 - k + 1` machines and achieves the minimal storage
limit `minStorageLimit (k ^ 2 - k + 1) = k / (k ^ 2 - k + 1)`. -/
theorem bibd_projective_storageLimit_eq_minStorageLimit {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {k : ℕ}
    (hB : BlockIncidence.IsBIBD blocks (k ^ 2 - k + 1) k 1) (hk : 2 ≤ k) :
    Fintype.card M = k ^ 2 - k + 1 ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) =
        (k : ℝ) / ((k ^ 2 - k + 1 : ℕ) : ℝ) ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) =
        minStorageLimit (k ^ 2 - k + 1) := by
  have hk_le : k ≤ k ^ 2 := by nlinarith
  have hv : 2 ≤ k ^ 2 - k + 1 := by zify [hk_le]; nlinarith
  have ⟨_, hm_eq⟩ := bibd_one_card_machines_eq hB hv
  have hmul_eq : (k ^ 2 - k + 1) * (k ^ 2 - k + 1 - 1) = (k ^ 2 - k + 1) * (k * (k - 1)) := by
    zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 - k + 1 by omega, hk_le]; ring
  have hm_card : Fintype.card M = k ^ 2 - k + 1 := by
    rw [hm_eq, hmul_eq, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
  have hstor := storageLimit_bibd hB hv
  have hm_pos : 0 < k ^ 2 - k + 1 := by omega
  have hsqrt : Nat.sqrt (k ^ 2 - k + 1) = k - 1 := by
    refine natSqrt_eq_of_bounds (by zify [show 1 ≤ k by omega, hk_le]; nlinarith) ?_
    rw [show k - 1 + 1 = k by omega]; zify [hk_le]; nlinarith
  have hnot_le : ¬ k ^ 2 - k + 1 ≤ (k - 1) * (k - 1 + 1) := by
    rw [show k - 1 + 1 = k by omega]; intro hle
    zify [show 1 ≤ k by omega, hk_le] at hle; nlinarith
  have hlb : lowerBoundTerm (k ^ 2 - k + 1) (Nat.sqrt (k ^ 2 - k + 1)) =
      (k : ℝ) / ((k ^ 2 - k + 1 : ℕ) : ℝ) := by
    rw [lowerBoundTerm_sqrt_eq_if hm_pos, hsqrt,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le),
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel]
  have hmin : (k : ℝ) / ((k ^ 2 - k + 1 : ℕ) : ℝ) ≤ minStorageLimit (k ^ 2 - k + 1) :=
    hlb ▸ lowerBoundTerm_sqrt_le_minStorageLimit hm_pos
  exact ⟨hm_card, hstor,
    (storageLimit_eq_minStorageLimit_of_le hm_card (isATACDistribution_bibd hB hv)
      hstor.le hmin).1⟩

/-- Complete classification of `2-(v, k, 1)` designs (`2 ≤ v`) meeting the general storage-limit
lower bound `lowerBoundTerm m (Nat.sqrt m)`: by Fisher's inequality, equality holds if and only if
`v = k` (complete single-machine design), `v = k ^ 2` (affine plane of order `k`), or
`v = k ^ 2 - k + 1` (projective plane of order `k - 1`), and in every such case the design achieves
`minStorageLimit m`. -/
theorem bibd_storageLimit_eq_lowerBoundTerm_iff {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k m : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v) (hm : Fintype.card M = m) :
    storageLimit (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) =
        lowerBoundTerm m (Nat.sqrt m) ↔
      v = k ∨ v = k ^ 2 ∨ v = k ^ 2 - k + 1 := by
  have ⟨_, _, hk2, hkv⟩ := bibd_bounds_of_two_le hB hv
  have hm_pos : 0 < m := hm ▸ Fintype.card_pos
  constructor
  · intro heq
    rcases eq_or_lt_of_le hkv with rfl | hk_lt_v
    · exact Or.inl rfl
    · rw [storageLimit_bibd hB hv, lowerBoundTerm_sqrt_eq_if hm_pos] at heq
      set s := Nat.sqrt m
      split_ifs at heq with hreg
      · have hfloor : (s : ℝ) = (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) := by
          rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
        rw [hfloor] at heq
        rcases (bibd_div_eq_one_div_floor_sqrt_iff hB hv hm).mp heq with rfl | hv_sq | hv_dbl
        · exact absurd hk_lt_v (lt_irrefl _)
        · exact Or.inr (Or.inl hv_sq)
        · subst hv_dbl
          obtain ⟨_, _, hlt_br, _⟩ := bibd_double_minus_one_lowerBound_lt hB hk2 hm
          rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hlt_br
          have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hm_pos)
          have hle_br : 1 / (s : ℝ) ≤ ((s : ℝ) + 1) / (m : ℝ) := by
            rw [div_le_div_iff₀ hs_real hm_real]
            have hcast : (m : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast hreg
            linarith
          linarith
      · have hnot_le : s * (s + 1) < m := Nat.lt_of_not_ge hreg
        let r := (v - 1) / (k - 1)
        have ⟨_, hdvd1, hrk⟩ := bibd_one_replication_mul_pred_eq hB hv
        have ⟨hdvd2, hm_eq⟩ := bibd_one_card_machines_eq hB hv
        have hall := div_eq_floor_sqrt_add_one_div_iff_of_lt hk2 hk_lt_v hdvd1 hdvd2 rfl
          (hm.symm.trans hm_eq)
        have heq_fl : (k : ℝ) / (v : ℝ) = ((⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) + 1) / (m : ℝ) := by
          rwa [Real.nat_floor_real_sqrt_eq_nat_sqrt]
        have hr_eq : r = s + 1 := by
          have hr_fl := hall.2.2.mp (hall.2.1.mp (hall.1.mp heq_fl))
          rwa [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hr_fl
        have hfisher : k ≤ r := by simpa [r] using (bibd_fisher_inequality hB hv hk_lt_v).2
        have hvr : v * r = m * k := by simpa [r, hm] using bibd_one_points_mul_replication_eq hB hv
        have hs_lt_k : s < k := by
          have hmul : (s * k) * (s + 1) < v * (s + 1) := by
            calc (s * k) * (s + 1) = (s * (s + 1)) * k := by ring
              _ < m * k := Nat.mul_lt_mul_of_pos_right hnot_le (by omega)
              _ = v * r := hvr.symm
              _ = v * (s + 1) := by rw [hr_eq]
          have hkv_s : s * k < v := Nat.lt_of_mul_lt_mul_right hmul
          have hrk' : (s + 1) * (k - 1) = v - 1 := hr_eq ▸ hrk
          zify [show 1 ≤ k by omega, show 1 ≤ v by omega] at hrk' hkv_s; linarith
        have hr_eq_k : r = k := by omega
        have hv_proj : v = k ^ 2 - k + 1 := by
          have hrk' : k * (k - 1) = v - 1 := by
            calc k * (k - 1) = r * (k - 1) := by rw [hr_eq_k]
              _ = v - 1 := hrk
          zify [show 1 ≤ k by omega, show 1 ≤ v by omega, show k ≤ k ^ 2 by nlinarith] at hrk' ⊢
          linarith
        exact Or.inr (Or.inr hv_proj)
  · rintro (hvk | hvk | hvk) <;> subst hvk
    · obtain ⟨hm1, _, hstor, _⟩ := bibd_complete_storageLimit hB hv rfl
      have hm_eq1 : m = 1 := hm.symm.trans hm1; subst hm_eq1
      rw [hstor, show Nat.sqrt 1 = 1 from natSqrt_eq_of_bounds (by omega) (by omega),
        lowerBoundTerm_def]; norm_num
    · obtain ⟨hm_aff, hstor, _⟩ := bibd_affine_storageLimit_eq_minStorageLimit hB hk2
      have hm_eq : m = k * (k + 1) := hm.symm.trans hm_aff; subst hm_eq
      rw [hstor, lowerBoundTerm_sqrt_eq_if (by nlinarith),
        natSqrt_eq_of_bounds (s := k) (by nlinarith) (by nlinarith),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    · obtain ⟨hm_proj, hstor, _⟩ := bibd_projective_storageLimit_eq_minStorageLimit hB hk2
      have hm_eq : m = k ^ 2 - k + 1 := hm.symm.trans hm_proj; subst hm_eq
      have hk_le : k ≤ k ^ 2 := by nlinarith
      have hsqrt : Nat.sqrt (k ^ 2 - k + 1) = k - 1 := by
        refine natSqrt_eq_of_bounds (by zify [show 1 ≤ k by omega, hk_le]; nlinarith) ?_
        rw [show k - 1 + 1 = k by omega]; zify [hk_le]; nlinarith
      have hnot_le : ¬ k ^ 2 - k + 1 ≤ (k - 1) * (k - 1 + 1) := by
        rw [show k - 1 + 1 = k by omega]; intro hle
        zify [show 1 ≤ k by omega, hk_le] at hle; nlinarith
      rw [hstor, lowerBoundTerm_sqrt_eq_if hm_pos, hsqrt,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le),
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel]

end FloorSqrtAddOneCharacterization

/-! ### Difference-family builders and the four concrete `2-(v, k, 1)` designs -/

section ConcreteBIBDExamples

private abbrev DiffIdx (r₀ k : ℕ) : Type :=
  Fin r₀ × {q : Fin k × Fin k // q.1 ≠ q.2}

private def diffMap {G : Type*} [Sub G] {r₀ k : ℕ} (pts : Fin r₀ → Fin k → G) :
    DiffIdx r₀ k → G :=
  fun u ↦ pts u.1 u.2.1.1 - pts u.1 u.2.1.2

private def translateBlocks {G : Type*} [Add G] [DecidableEq G] {r₀ k : ℕ}
    (pts : Fin r₀ → Fin k → G) : Fin r₀ × G → Finset G :=
  fun p ↦ Finset.univ.image (fun j : Fin k ↦ pts p.1 j + p.2)

private lemma injective_of_card_image_eq {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hcard : (Finset.univ.image f).card = (Finset.univ : Finset α).card) :
    Function.Injective f := by
  classical
  intro x y hxy
  by_contra hne
  have hsub : Finset.univ.image f ⊆ ((Finset.univ : Finset α).erase x).image f := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    rcases eq_or_ne z x with rfl | hzx
    · exact Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ y⟩, hxy.symm⟩
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩, rfl⟩
  have hle : (Finset.univ.image f).card ≤ ((Finset.univ : Finset α).erase x).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have herase := Finset.card_erase_of_mem (Finset.mem_univ x)
  have hpos : 0 < (Finset.univ : Finset α).card := Finset.card_pos.mpr ⟨x, Finset.mem_univ x⟩
  omega

private lemma exists_translate_pair_iff {G : Type*} [AddCommGroup G] {r₀ k : ℕ}
    {pts : Fin r₀ → Fin k → G} (hinj : Function.Injective (diffMap pts))
    {x y : G} (hxy : x ≠ y) {u₀ : DiffIdx r₀ k} (hu₀ : diffMap pts u₀ = x - y)
    (i : Fin r₀) (g : G) :
    ((∃ a : Fin k, pts i a + g = x) ∧ (∃ b : Fin k, pts i b + g = y)) ↔
      (i, g) = (u₀.1, x - pts u₀.1 u₀.2.1.1) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hab : a ≠ b := fun heq ↦ hxy (by rw [← ha, ← hb, heq])
    have hdiff_eq : diffMap pts ⟨i, ⟨(a, b), hab⟩⟩ = diffMap pts u₀ := by
      rw [hu₀]; dsimp [diffMap]; rw [← ha, ← hb]; abel
    have hu_eq : (⟨i, ⟨(a, b), hab⟩⟩ : DiffIdx r₀ k) = u₀ := hinj hdiff_eq
    have hi : i = u₀.1 := congrArg Prod.fst hu_eq
    have ha_j₁ : a = u₀.2.1.1 := congrArg (fun u : DiffIdx r₀ k ↦ u.2.1.1) hu_eq
    subst hi ha_j₁
    exact Prod.ext rfl (eq_sub_of_add_eq' ha)
  · intro hpair
    injection hpair with hi hg
    subst hi hg
    refine ⟨⟨u₀.2.1.1, add_sub_cancel _ _⟩, ⟨u₀.2.1.2, ?_⟩⟩
    have hsub : pts u₀.1 u₀.2.1.1 - pts u₀.1 u₀.2.1.2 = x - y := hu₀
    calc pts u₀.1 u₀.2.1.2 + (x - pts u₀.1 u₀.2.1.1)
        = x - (pts u₀.1 u₀.2.1.1 - pts u₀.1 u₀.2.1.2) := by abel
      _ = x - (x - y) := by rw [hsub]
      _ = y := by abel

private lemma isBIBD_translateBlocks {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r₀ k v : ℕ} (pts : Fin r₀ → Fin k → G)
    (hG : Fintype.card G = v)
    (hdom : (Finset.univ : Finset (DiffIdx r₀ k)).card = v - 1)
    (hnozero : ∀ u : DiffIdx r₀ k, diffMap pts u ≠ 0)
    (himg : (Finset.univ.image (diffMap pts)).card = v - 1) :
    BlockIncidence.IsBIBD (translateBlocks pts) v k 1 := by
  have hinj_diff : Function.Injective (diffMap pts) :=
    injective_of_card_image_eq (himg.trans hdom.symm)
  have himg_eq : Finset.univ.image (diffMap pts) = (Finset.univ : Finset G).erase 0 := by
    refine Finset.eq_of_subset_of_card_le (fun d hd ↦ ?_)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hG, himg])
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_erase.mpr ⟨hnozero u, Finset.mem_univ _⟩
  rw [BlockIncidence.isBIBD_iff]
  refine ⟨hG, Nat.one_pos, fun p ↦ ?_, fun T hT ↦ ?_⟩
  · have hinj_pts : Function.Injective (fun j : Fin k ↦ pts p.1 j + p.2) := by
      intro j₁ j₂ heq; by_contra hne
      exact hnozero ⟨p.1, ⟨(j₁, j₂), hne⟩⟩ (sub_eq_zero.mpr (add_right_cancel heq))
    simpa [translateBlocks] using Finset.card_image_of_injective Finset.univ hinj_pts
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
    have hd_mem : x - y ∈ Finset.univ.image (diffMap pts) :=
      himg_eq ▸ Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy, Finset.mem_univ _⟩
    obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hd_mem
    have hfilt :
        (Finset.univ : Finset (Fin r₀ × G)).filter
          (fun p ↦ ({x, y} : Finset G) ⊆ translateBlocks pts p) =
          {(u₀.1, x - pts u₀.1 u₀.2.1.1)} := by
      ext ⟨i, g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.insert_subset_iff, Finset.singleton_subset_iff, translateBlocks, Finset.mem_image]
      exact exists_translate_pair_iff hinj_diff hxy hu₀ i g
    rw [hfilt, Finset.card_singleton]

private def pts13 : Fin 2 → Fin 3 → ZMod 13 := ![![0, 1, 4], ![0, 2, 7]]

/-- Explicit `2-(13, 3, 1)` block design on `ZMod 13` with `26` blocks (`Fin 2 × ZMod 13`),
generated by translating `{{0, 1, 4}, {0, 2, 7}}`. -/
def bibd13Blocks : Fin 2 × ZMod 13 → Finset (ZMod 13) := translateBlocks pts13

/-- Verification of the `2-(13, 3, 1)` design (`m = 26`, `r = 6`): `bibd13Blocks` is a simple
indexed `(13, 3, 1)`-BIBD whose block image is a `Finset.IsBIBD 13 3 1`, satisfies the
`(⌊√m⌋ + 1) / m` criterion (`6 ≤ √26 + 1`), and achieves storage limit
`3 / 13 > 1 / 5 = lowerBoundTerm 26 5`. -/
theorem isBIBD_bibd13Blocks :
    BlockIncidence.IsBIBD bibd13Blocks 13 3 1 ∧
      (Finset.univ.image bibd13Blocks).IsBIBD 13 3 1 ∧
      Fintype.card (Fin 2 × ZMod 13) = 26 ∧
      ((6 : ℕ) : ℝ) ≤ Real.sqrt ((26 : ℕ) : ℝ) + 1 ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ bibd13Blocks)
        (uniformWeights (ZMod 13)) = 3 / 13 ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ bibd13Blocks)
        (uniformWeights (ZMod 13)) = ((⌊Real.sqrt ((26 : ℕ) : ℝ)⌋₊ : ℝ) + 1) / 26 ∧
      lowerBoundTerm 26 (Nat.sqrt 26) = 1 / 5 ∧
      (1 : ℝ) / 5 < 3 / 13 := by
  have hbibd : BlockIncidence.IsBIBD bibd13Blocks 13 3 1 :=
    isBIBD_translateBlocks pts13 (ZMod.card 13) (by decide) (by decide) (by decide)
  have hcard : Fintype.card (Fin 2 × ZMod 13) = 26 := by simp [ZMod.card]
  have hstor :
      storageLimit (BlockIncidence.incidenceMatrix ℝ bibd13Blocks)
        (uniformWeights (ZMod 13)) = 3 / 13 := by
    simpa using storageLimit_bibd hbibd (by omega)
  have hle : ((6 : ℕ) : ℝ) ≤ Real.sqrt ((26 : ℕ) : ℝ) + 1 :=
    (bibd_div_eq_floor_sqrt_add_one_div_iff hbibd (by omega) (by omega) hcard
      (r := 6) (by decide)).2.mpr (by omega)
  have hfl :
      storageLimit (BlockIncidence.incidenceMatrix ℝ bibd13Blocks)
        (uniformWeights (ZMod 13)) = ((⌊Real.sqrt ((26 : ℕ) : ℝ)⌋₊ : ℝ) + 1) / 26 := by
    rw [storageLimit_bibd hbibd (by omega)]
    exact_mod_cast bibd_div_eq_floor_sqrt_add_one_div_of_le hbibd (by omega) (by omega) hcard
      (r := 6) (by decide) hle
  have hlb : lowerBoundTerm 26 (Nat.sqrt 26) = 1 / 5 := by
    rw [show Nat.sqrt 26 = 5 from natSqrt_eq_of_bounds (by omega) (by omega), lowerBoundTerm_def]
    norm_num
  exact ⟨hbibd, (bibd_one_image_isBIBD hbibd (by omega)).1, hcard, hle, hstor, hfl, hlb,
    by norm_num⟩

/-- Storage limit of the `2-(13, 3, 1)` ATAC distribution equals `3 / 13`. -/
theorem storageLimit_bibd13 :
    storageLimit (BlockIncidence.incidenceMatrix ℝ bibd13Blocks)
      (uniformWeights (ZMod 13)) = 3 / 13 :=
  isBIBD_bibd13Blocks.2.2.2.2.1

private def pts19 : Fin 3 → Fin 3 → ZMod 19 := ![![0, 1, 4], ![0, 2, 9], ![0, 5, 11]]

/-- Explicit `2-(19, 3, 1)` block design on `ZMod 19` with `57` blocks (`Fin 3 × ZMod 19`),
generated by translating `{{0, 1, 4}, {0, 2, 9}, {0, 5, 11}}`. -/
def bibd19Blocks : Fin 3 × ZMod 19 → Finset (ZMod 19) := translateBlocks pts19

/-- Verification of the `2-(19, 3, 1)` design (`m = 57`, `r = 9`): `bibd19Blocks` is a simple
indexed `(19, 3, 1)`-BIBD whose block image is a `Finset.IsBIBD 19 3 1`, has
`(r - 1) ^ 2 = 64 > 57` (meeting neither the `1 / ⌊√m⌋` nor the `(⌊√m⌋ + 1) / m` equality), and
achieves storage limit `3 / 19`. -/
theorem isBIBD_bibd19Blocks :
    BlockIncidence.IsBIBD bibd19Blocks 19 3 1 ∧
      (Finset.univ.image bibd19Blocks).IsBIBD 19 3 1 ∧
      Fintype.card (Fin 3 × ZMod 19) = 57 ∧
      (19 - 1) / (3 - 1) = 9 ∧
      ¬ (9 - 1) ^ 2 ≤ 57 ∧
      ((3 : ℕ) : ℝ) / 19 ≠ 1 / (⌊Real.sqrt ((57 : ℕ) : ℝ)⌋₊ : ℝ) ∧
      ((3 : ℕ) : ℝ) / 19 ≠ ((⌊Real.sqrt ((57 : ℕ) : ℝ)⌋₊ : ℝ) + 1) / 57 ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ bibd19Blocks)
        (uniformWeights (ZMod 19)) = 3 / 19 := by
  have hbibd : BlockIncidence.IsBIBD bibd19Blocks 19 3 1 :=
    isBIBD_translateBlocks pts19 (ZMod.card 19) (by decide) (by decide) (by decide)
  have hsqrt57 : ⌊Real.sqrt ((57 : ℕ) : ℝ)⌋₊ = 7 := by
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact natSqrt_eq_of_bounds (by omega) (by omega)
  refine ⟨hbibd, (bibd_one_image_isBIBD hbibd (by omega)).1, by simp [ZMod.card], by decide,
    by omega, ?_, ?_, by simpa using storageLimit_bibd hbibd (by omega)⟩ <;>
    (rw [hsqrt57]; norm_num)

/-- Storage limit of the `2-(19, 3, 1)` ATAC distribution equals `3 / 19`. -/
theorem storageLimit_bibd19 :
    storageLimit (BlockIncidence.incidenceMatrix ℝ bibd19Blocks)
      (uniformWeights (ZMod 19)) = 3 / 19 :=
  isBIBD_bibd19Blocks.2.2.2.2.2.2.2

/-- Exact rational comparison at `m = 57` for the `2-(19, 3, 1)` design:
`lowerBoundTerm 57 (Nat.sqrt 57) = 8 / 57 < 1 / 7 < 3 / 19`. -/
theorem bibd19_bounds_comparison :
    lowerBoundTerm 57 (Nat.sqrt 57) = 8 / 57 ∧ (8 : ℝ) / 57 < 1 / 7 ∧ (1 : ℝ) / 7 < 3 / 19 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [show Nat.sqrt 57 = 7 from natSqrt_eq_of_bounds (by omega) (by omega), lowerBoundTerm_def]
  norm_num

private def pts25 : Fin 2 → Fin 4 → ZMod 5 × ZMod 5 :=
  ![![(0, 0), (0, 1), (1, 0), (2, 2)], ![(0, 0), (0, 2), (1, 3), (3, 2)]]

/-- Explicit `2-(25, 4, 1)` block design on `ZMod 5 × ZMod 5` with `50` blocks
(`Fin 2 × (ZMod 5 × ZMod 5)`). -/
def bibd25Blocks : Fin 2 × (ZMod 5 × ZMod 5) → Finset (ZMod 5 × ZMod 5) := translateBlocks pts25

/-- Verification of the `2-(25, 4, 1)` design (`m = 50`, `r = 8`): `bibd25Blocks` is a simple
indexed `(25, 4, 1)`-BIBD whose block image is a `Finset.IsBIBD 25 4 1`, satisfies `8 ≤ √50 + 1`,
and achieves storage limit `4 / 25 = 8 / 50 > 1 / 7 = lowerBoundTerm 50 7`. -/
theorem isBIBD_bibd25Blocks :
    BlockIncidence.IsBIBD bibd25Blocks 25 4 1 ∧
      (Finset.univ.image bibd25Blocks).IsBIBD 25 4 1 ∧
      Fintype.card (Fin 2 × (ZMod 5 × ZMod 5)) = 50 ∧
      ((8 : ℕ) : ℝ) ≤ Real.sqrt ((50 : ℕ) : ℝ) + 1 ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ bibd25Blocks)
        (uniformWeights (ZMod 5 × ZMod 5)) = 4 / 25 ∧
      (4 : ℝ) / 25 = 8 / 50 ∧
      lowerBoundTerm 50 (Nat.sqrt 50) = 1 / 7 ∧
      (1 : ℝ) / 7 < 8 / 50 := by
  have hbibd : BlockIncidence.IsBIBD bibd25Blocks 25 4 1 :=
    isBIBD_translateBlocks pts25 (by simp [ZMod.card]) (by decide) (by decide) (by decide)
  have hcard : Fintype.card (Fin 2 × (ZMod 5 × ZMod 5)) = 50 := by simp [ZMod.card]
  have hle : ((8 : ℕ) : ℝ) ≤ Real.sqrt ((50 : ℕ) : ℝ) + 1 :=
    (bibd_div_eq_floor_sqrt_add_one_div_iff hbibd (by omega) (by omega) hcard
      (r := 8) (by decide)).2.mpr (by omega)
  have hlb : lowerBoundTerm 50 (Nat.sqrt 50) = 1 / 7 := by
    rw [show Nat.sqrt 50 = 7 from natSqrt_eq_of_bounds (by omega) (by omega), lowerBoundTerm_def]
    norm_num
  exact ⟨hbibd, (bibd_one_image_isBIBD hbibd (by omega)).1, hcard, hle,
    by simpa using storageLimit_bibd hbibd (by omega), by norm_num, hlb, by norm_num⟩

/-- Storage limit of the `2-(25, 4, 1)` ATAC distribution equals `4 / 25` (`8 / 50`). -/
theorem storageLimit_bibd25 :
    storageLimit (BlockIncidence.incidenceMatrix ℝ bibd25Blocks)
      (uniformWeights (ZMod 5 × ZMod 5)) = 4 / 25 :=
  isBIBD_bibd25Blocks.2.2.2.2.1

private def pts28Base : Fin 2 → Fin 4 → ZMod 3 × ZMod 3 × ZMod 3 :=
  ![![(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 1)],
    ![(0, 0, 0), (0, 1, 2), (1, 2, 1), (2, 2, 0)]]

/-- Explicit `1`-rotational `2-(28, 4, 1)` block design on `Option (ZMod 3 × ZMod 3 × ZMod 3)` with
`63` blocks (`54` finite translates in `Fin 2 × (ZMod 3)³` and `9` subgroup cosets adjoined with
`none`). -/
def bibd28Blocks :
    (Fin 2 × (ZMod 3 × ZMod 3 × ZMod 3)) ⊕ (ZMod 3 × ZMod 3) →
      Finset (Option (ZMod 3 × ZMod 3 × ZMod 3))
  | Sum.inl p => Finset.univ.image (fun j : Fin 4 ↦ some (pts28Base p.1 j + p.2))
  | Sum.inr c => insert none (Finset.univ.image (fun z : ZMod 3 ↦ some (c.1, c.2, z)))

/-- Verification of the `2-(28, 4, 1)` design (`m = 63`, `r = 9`): `bibd28Blocks` is a simple
indexed `(28, 4, 1)`-BIBD whose block image is a `Finset.IsBIBD 28 4 1` and achieves storage limit
`4 / 28 = 1 / 7 > 8 / 63 = lowerBoundTerm 63 7`. -/
theorem isBIBD_bibd28Blocks :
    BlockIncidence.IsBIBD bibd28Blocks 28 4 1 ∧
      (Finset.univ.image bibd28Blocks).IsBIBD 28 4 1 ∧
      Fintype.card ((Fin 2 × (ZMod 3 × ZMod 3 × ZMod 3)) ⊕ (ZMod 3 × ZMod 3)) = 63 ∧
      storageLimit (BlockIncidence.incidenceMatrix ℝ bibd28Blocks)
        (uniformWeights (Option (ZMod 3 × ZMod 3 × ZMod 3))) = 4 / 28 ∧
      lowerBoundTerm 63 (Nat.sqrt 63) = 8 / 63 ∧
      (8 : ℝ) / 63 < 4 / 28 := by
  let G27 := ZMod 3 × ZMod 3 × ZMod 3
  let M63 := (Fin 2 × G27) ⊕ (ZMod 3 × ZMod 3)
  have hdom24 : (Finset.univ : Finset (DiffIdx 2 4)).card = 24 := by decide
  have himg24 : (Finset.univ.image (diffMap pts28Base)).card = 24 := by decide
  have hnotSub : ∀ u : DiffIdx 2 4,
      (diffMap pts28Base u).1 ≠ 0 ∨ (diffMap pts28Base u).2.1 ≠ 0 := by decide
  have hinj_diff : Function.Injective (diffMap pts28Base) :=
    injective_of_card_image_eq (himg24.trans hdom24.symm)
  let T24 : Finset G27 := Finset.univ.filter (fun d : G27 ↦ d.1 ≠ 0 ∨ d.2.1 ≠ 0)
  have hcard_T24 : T24.card = 24 := by
    have hcompl :
        (Finset.univ : Finset G27).filter (fun d : G27 ↦ ¬ (d.1 ≠ 0 ∨ d.2.1 ≠ 0)) =
          Finset.univ.image (fun z : ZMod 3 ↦ ((0, 0, z) : G27)) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not, Finset.mem_image]
      exact ⟨fun ⟨ha, hb⟩ ↦ ⟨c, Prod.ext ha.symm (Prod.ext hb.symm rfl)⟩,
        fun ⟨_, hz⟩ ↦ ⟨(congrArg Prod.fst hz).symm, (congrArg (fun q : G27 ↦ q.2.1) hz).symm⟩⟩
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G27)) (p := fun d : G27 ↦ d.1 ≠ 0 ∨ d.2.1 ≠ 0)
    have h3 : (Finset.univ.image (fun z : ZMod 3 ↦ ((0, 0, z) : G27))).card = 3 := by
      rw [Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ by injection h with _ h2; injection h2),
        Finset.card_univ, ZMod.card]
    have h27 : (Finset.univ : Finset G27).card = 27 := by simp [G27, ZMod.card]
    change T24.card + ((Finset.univ : Finset G27).filter
      (fun d : G27 ↦ ¬ (d.1 ≠ 0 ∨ d.2.1 ≠ 0))).card = (Finset.univ : Finset G27).card at hsum
    rw [hcompl, h3, h27] at hsum; omega
  have himg_eq : Finset.univ.image (diffMap pts28Base) = T24 := by
    refine Finset.eq_of_subset_of_card_le (fun d hd ↦ ?_) (by rw [hcard_T24, himg24])
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotSub u⟩
  have hbibd : BlockIncidence.IsBIBD bibd28Blocks 28 4 1 := by
    rw [BlockIncidence.isBIBD_iff]
    refine ⟨by simp [ZMod.card], Nat.one_pos, fun b ↦ ?_, fun T hT ↦ ?_⟩
    · cases b with
      | inl p =>
        have hinj : Function.Injective (fun j : Fin 4 ↦ some (pts28Base p.1 j + p.2)) := by
          intro j₁ j₂ heq; by_contra hne
          have h0 : diffMap pts28Base ⟨p.1, ⟨(j₁, j₂), hne⟩⟩ = 0 :=
            sub_eq_zero.mpr (add_right_cancel (Option.some.inj heq))
          rcases hnotSub ⟨p.1, ⟨(j₁, j₂), hne⟩⟩ with h1 | h2 <;> [exact h1 (by rw [h0]; rfl);
            exact h2 (by rw [h0]; rfl)]
        simpa [bibd28Blocks] using Finset.card_image_of_injective Finset.univ hinj
      | inr c =>
        have hnotMem : none ∉ Finset.univ.image (fun z : ZMod 3 ↦ some (c.1, c.2, z)) := by simp
        have hinj : Function.Injective (fun z : ZMod 3 ↦ some (c.1, c.2, z)) := fun _ _ heq ↦ by
          have hval := Option.some.inj heq; injection hval with _ h2; injection h2
        simp [bibd28Blocks, Finset.card_insert_of_notMem hnotMem,
          Finset.card_image_of_injective Finset.univ hinj, ZMod.card]
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
      have hpair_none : ∀ g : G27,
          ((Finset.univ : Finset M63).filter
            (fun b ↦ ({none, some g} : Finset (Option G27)) ⊆ bibd28Blocks b)).card = 1 := by
        intro ⟨a, b, c⟩
        have hfilt :
            (Finset.univ : Finset M63).filter
              (fun idx ↦ ({none, some (a, b, c)} : Finset (Option G27)) ⊆ bibd28Blocks idx) =
              {Sum.inr (a, b)} := by
          ext (p | c')
          · simp [bibd28Blocks, Finset.insert_subset_iff]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Finset.insert_subset_iff, Finset.singleton_subset_iff, bibd28Blocks,
              Finset.mem_insert, reduceCtorEq, false_or, true_or, Finset.mem_image,
              Option.some.injEq, Sum.inr.injEq]
            constructor
            · rintro ⟨_, hz⟩
              have h1 : c'.1 = a := congrArg Prod.fst hz
              have h2 : c'.2 = b := congrArg (fun q : G27 ↦ q.2.1) hz
              exact Prod.ext h1 h2
            · intro heq
              subst heq
              exact ⟨c, rfl⟩
        rw [hfilt, Finset.card_singleton]
      cases x with
      | none =>
        cases y with
        | none => exact absurd rfl hxy
        | some g => exact hpair_none g
      | some g₁ =>
        cases y with
        | none => rw [Finset.pair_comm]; exact hpair_none g₁
        | some g₂ =>
          have hg12 : g₁ ≠ g₂ := fun h ↦ hxy (congrArg some h)
          by_cases hsub : g₁.1 ≠ g₂.1 ∨ g₁.2.1 ≠ g₂.2.1
          · have hd_mem : g₁ - g₂ ∈ Finset.univ.image (diffMap pts28Base) := by
              rw [himg_eq]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              exact hsub.imp sub_ne_zero.mpr sub_ne_zero.mpr
            obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hd_mem
            have hfilt :
                (Finset.univ : Finset M63).filter
                  (fun idx ↦ ({some g₁, some g₂} : Finset (Option G27)) ⊆ bibd28Blocks idx) =
                  {Sum.inl (u₀.1, g₁ - pts28Base u₀.1 u₀.2.1.1)} := by
              ext (⟨i, g⟩ | c')
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Finset.insert_subset_iff, Finset.singleton_subset_iff, bibd28Blocks,
                  Finset.mem_image, Option.some.injEq, Sum.inl.injEq]
                exact exists_translate_pair_iff hinj_diff hg12 hu₀ i g
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Finset.insert_subset_iff, Finset.singleton_subset_iff, bibd28Blocks,
                  Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Option.some.injEq,
                  iff_false, not_and]
                rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
                have h1a : c'.1 = g₁.1 := congrArg Prod.fst hz₁
                have h2a : c'.1 = g₂.1 := congrArg Prod.fst hz₂
                have h1b : c'.2 = g₁.2.1 := congrArg (fun q : G27 ↦ q.2.1) hz₁
                have h2b : c'.2 = g₂.2.1 := congrArg (fun q : G27 ↦ q.2.1) hz₂
                exact hsub.elim (fun h1 ↦ h1 (h1a.symm.trans h2a))
                  (fun h2 ↦ h2 (h1b.symm.trans h2b))
            rw [hfilt, Finset.card_singleton]
          · push Not at hsub
            rcases hsub with ⟨heq1, heq2⟩
            have hfilt :
                (Finset.univ : Finset M63).filter
                  (fun idx ↦ ({some g₁, some g₂} : Finset (Option G27)) ⊆ bibd28Blocks idx) =
                  {Sum.inr (g₁.1, g₁.2.1)} := by
              ext (⟨i, g⟩ | c')
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Finset.insert_subset_iff, Finset.singleton_subset_iff, bibd28Blocks,
                  Finset.mem_image, Option.some.injEq, reduceCtorEq, iff_false, not_and]
                rintro ⟨a, ha⟩ ⟨b, hb⟩
                have hab : a ≠ b := fun heq ↦ hg12 (by rw [← ha, ← hb, heq])
                have hdiff : diffMap pts28Base ⟨i, ⟨(a, b), hab⟩⟩ = g₁ - g₂ := by
                  dsimp [diffMap]; rw [← ha, ← hb]; abel
                exact (hnotSub ⟨i, ⟨(a, b), hab⟩⟩).elim
                  (fun h1 ↦ h1 (by rw [hdiff]; exact sub_eq_zero.mpr heq1))
                  (fun h2 ↦ h2 (by rw [hdiff]; exact sub_eq_zero.mpr heq2))
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Finset.insert_subset_iff, Finset.singleton_subset_iff, bibd28Blocks,
                  Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Option.some.injEq,
                  Sum.inr.injEq]
                constructor
                · rintro ⟨⟨_, hz₁⟩, _⟩
                  have h1 : c'.1 = g₁.1 := congrArg Prod.fst hz₁
                  have h2 : c'.2 = g₁.2.1 := congrArg (fun q : G27 ↦ q.2.1) hz₁
                  exact Prod.ext h1 h2
                · intro hc
                  subst hc
                  exact ⟨⟨g₁.2.2, Prod.ext rfl (Prod.ext rfl rfl)⟩,
                    ⟨g₂.2.2, Prod.ext heq1 (Prod.ext heq2 rfl)⟩⟩
            rw [hfilt, Finset.card_singleton]
  have hlb : lowerBoundTerm 63 (Nat.sqrt 63) = 8 / 63 := by
    rw [show Nat.sqrt 63 = 7 from natSqrt_eq_of_bounds (by omega) (by omega), lowerBoundTerm_def]
    norm_num
  exact ⟨hbibd, (bibd_one_image_isBIBD hbibd (by omega)).1, by simp [ZMod.card],
    by simpa using storageLimit_bibd hbibd (by omega), hlb, by norm_num⟩

/-- Storage limit of the `2-(28, 4, 1)` ATAC distribution equals `4 / 28` (`1 / 7`). -/
theorem storageLimit_bibd28 :
    storageLimit (BlockIncidence.incidenceMatrix ℝ bibd28Blocks)
      (uniformWeights (Option (ZMod 3 × ZMod 3 × ZMod 3))) = 4 / 28 :=
  isBIBD_bibd28Blocks.2.2.2.1

/-- Non-equality confirming that `4 / 28 = 1 / 7` differs from the typographical fraction
`4 / 26`. -/
theorem bibd28_four_div_twentyEight_ne_four_div_twentySix :
    (4 : ℝ) / 28 = 1 / 7 ∧ (4 : ℝ) / 28 ≠ 4 / 26 :=
  ⟨by norm_num, by norm_num⟩

/-- Plotted `(m, L)` coordinates of the four green BIBD triangles:
`(26, 3/13)`, `(50, 4/25)`, `(57, 3/19)`, and `(63, 4/28)`. -/
@[expose] def fig2BIBDTriangles : List (ℕ × ℚ) :=
  [(26, 3 / 13), (50, 4 / 25), (57, 3 / 19), (63, 4 / 28)]

/-- Definitional unfolding of `fig2BIBDTriangles`. -/
lemma fig2BIBDTriangles_def :
    fig2BIBDTriangles = [(26, 3 / 13), (50, 4 / 25), (57, 3 / 19), (63, 4 / 28)] := rfl

private lemma mk_triangle_witness {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k m : ℕ} {q : ℚ}
    (hB : BlockIncidence.IsBIBD blocks v k 1) (hk : 2 ≤ k) (hkv : k < v)
    (hm : Fintype.card M = m) (hq : (k : ℝ) / (v : ℝ) = (q : ℝ))
    (hlt : lowerBoundTerm m (Nat.sqrt m) < (q : ℝ)) :
    (q : ℝ) ∈ storageLimitSet m ∧
      lowerBoundTerm m (Nat.sqrt m) < (q : ℝ) ∧
      ∃ (v' k' : ℕ) (blocks' : Fin m → Finset (Fin v')),
        2 ≤ k' ∧ k' < v' ∧ BlockIncidence.IsBIBD blocks' v' k' 1 ∧
        IsATACDistribution (BlockIncidence.incidenceMatrix ℝ blocks')
          (uniformWeights (Fin v')) ∧
        storageLimit (BlockIncidence.incidenceMatrix ℝ blocks')
          (uniformWeights (Fin v')) = (q : ℝ) := by
  have hv : 2 ≤ v := by omega
  let eM : Fin m ≃ M := (Fintype.equivFinOfCardEq hm).symm
  let eX : X ≃ Fin v := Fintype.equivFinOfCardEq hB.card_points
  let blocks' : Fin m → Finset (Fin v) := fun i ↦ (blocks (eM i)).map eX.toEmbedding
  have hiso : BlockIncidence.Iso blocks' blocks :=
    BlockIncidence.Iso.mkOfEquivs eX.symm eM fun x i ↦ by simp [blocks']
  have hB' : BlockIncidence.IsBIBD blocks' v k 1 := hiso.isBIBD_iff.mpr hB
  have hDs := isATACDistribution_bibd hB' hv
  have hst : storageLimit (BlockIncidence.incidenceMatrix ℝ blocks')
      (uniformWeights (Fin v)) = (q : ℝ) := (storageLimit_bibd hB' hv).trans hq
  exact ⟨hst ▸ storageLimit_mem_storageLimitSet (Fintype.card_fin m) hDs, hlt,
    v, k, blocks', hk, hkv, hB', hDs, hst⟩

/-- Every `(m, q)` coordinate in `fig2BIBDTriangles` is realized on `Fin m` by an explicit
incomplete `2-(v, k, 1)` ATAC distribution (`2 ≤ k < v`) whose storage limit equals `(q : ℝ)`
(hence `(q : ℝ) ∈ storageLimitSet m`) and strictly exceeds `lowerBoundTerm m (Nat.sqrt m)`. -/
theorem fig2BIBDTriangles_achievable :
    ∀ p ∈ fig2BIBDTriangles,
      (p.2 : ℝ) ∈ storageLimitSet p.1 ∧
      lowerBoundTerm p.1 (Nat.sqrt p.1) < (p.2 : ℝ) ∧
      ∃ (v k : ℕ) (blocks : Fin p.1 → Finset (Fin v)),
        2 ≤ k ∧ k < v ∧ BlockIncidence.IsBIBD blocks v k 1 ∧
        IsATACDistribution (BlockIncidence.incidenceMatrix ℝ blocks)
          (uniformWeights (Fin v)) ∧
        storageLimit (BlockIncidence.incidenceMatrix ℝ blocks)
          (uniformWeights (Fin v)) = (p.2 : ℝ) := by
  intro p hp
  rw [fig2BIBDTriangles_def] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨hB, _, hm, _, _, _, hlb, _⟩ := isBIBD_bibd13Blocks
    exact mk_triangle_witness hB (by omega) (by omega) hm (by norm_num) (by rw [hlb]; norm_num)
  · obtain ⟨hB, _, hm, _, _, _, hlb, _⟩ := isBIBD_bibd25Blocks
    exact mk_triangle_witness hB (by omega) (by omega) hm (by norm_num) (by rw [hlb]; norm_num)
  · obtain ⟨hB, _, hm, _, _, _, _, _⟩ := isBIBD_bibd19Blocks
    obtain ⟨hlb, _, _⟩ := bibd19_bounds_comparison
    exact mk_triangle_witness hB (by omega) (by omega) hm (by norm_num) (by rw [hlb]; norm_num)
  · obtain ⟨hB, _, hm, _, hlb, _⟩ := isBIBD_bibd28Blocks
    exact mk_triangle_witness hB (by omega) (by omega) hm (by norm_num) (by rw [hlb]; norm_num)

end ConcreteBIBDExamples

end Papers.arxiv_2308_15000
