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

public import PaperLib.Combinatorics.Configuration.MOLS
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2308_15000.StorageLimit

import PaperLib.Combinatorics.LatinSquare.Order6
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal ATAC Data Distributions from Finite Projective and Affine Planes

This module formalizes All-to-All Comparison (ATAC) data distributions constructed from finite
projective planes and finite affine planes under standard Lean axioms. Points represent data
groups, lines represent machines, and uniform data-group weights yield exact equality with the
theoretical storage-limit lower bound $L_{\min}(m)$ for both $m = n^2 + n + 1$ (projective planes of
order $n$) and $m = n^2 + n$ (affine planes of order $n$).

## Main declarations

- `Papers.arxiv_2308_15000.lineIncidenceMatrix`,
  `Papers.arxiv_2308_15000.isZeroOneMatrix_lineIncidenceMatrix`,
  `Papers.arxiv_2308_15000.isATACMatrix_lineIncidenceMatrix_iff`,
  `Papers.arxiv_2308_15000.machineFraction_lineIncidenceMatrix_uniformWeights`:
  the real line–point `0`-`1` incidence matrix $(N^{\mathsf{T}})_{l, p}$ of a configuration
  `(P, L)`, its bridge to `BlockIncidence.incidenceMatrix`, its pairwise point-joining ATAC
  characterization, and its uniform-weight machine load formula.
- `Papers.arxiv_2308_15000.projectivePlane_properties`,
  `Papers.arxiv_2308_15000.projectivePlane_optimal_atac`,
  `Papers.arxiv_2308_15000.isATACDistribution_and_minStorageLimit_of_projectivePlane`,
  `Papers.arxiv_2308_15000.minStorageLimit_sq_add_self_add_one_of_prime_pow`,
  `Papers.arxiv_2308_15000.minStorageLimit_sq_add_self_add_one_of_isPrimePow`,
  `Papers.arxiv_2308_15000.exists_atacDistribution_pg2_galoisField`:
  combinatorial invariants of a finite projective plane of order $n$, optimality of its uniform ATAC
  distribution achieving $L_{\min}(n^2 + n + 1) = (n + 1)/(n^2 + n + 1)$, and the infinite
  prime-power family $\mathrm{PG}(2, p^r)$.
- `Papers.arxiv_2308_15000.affinePlane_properties`,
  `Papers.arxiv_2308_15000.affinePlane_optimal_atac`,
  `Papers.arxiv_2308_15000.isATACDistribution_and_minStorageLimit_of_affinePlane`,
  `Papers.arxiv_2308_15000.residualAffinePlane_optimal_atac`,
  `Papers.arxiv_2308_15000.minStorageLimit_sq_add_self_of_prime_pow`,
  `Papers.arxiv_2308_15000.minStorageLimit_sq_add_self_of_isPrimePow`,
  `Papers.arxiv_2308_15000.exists_atacDistribution_ag2_galoisField`:
  combinatorial invariants of a finite affine plane of order $n$, optimality of its uniform ATAC
  distribution achieving $L_{\min}(n^2 + n) = 1/n$, the residual line-deletion construction from any
  finite projective plane, and the infinite prime-power family $\mathrm{AG}(2, p^r)$.
- `Papers.arxiv_2308_15000.not_existsFiniteProjectivePlane_six`,
  `Papers.arxiv_2308_15000.not_existsFiniteAffinePlane_six`,
  `Papers.arxiv_2308_15000.fig2PlaneDots`,
  `Papers.arxiv_2308_15000.fig2PlaneDots_eq_minStorageLimit`,
  `Papers.arxiv_2308_15000.table1Orders`,
  `Papers.arxiv_2308_15000.minStorageLimit_of_mem_table1Orders`,
  `Papers.arxiv_2308_15000.table1_projective_column_discrepancy`:
  nonexistence of projective and affine planes of order $6$ ($m = 43$ and $m = 42$), exact
  verification of all $12$ plotted affine/projective plane points on $1 \le m \le 64$, verification
  of all $18$ prime-power (and $n = 1$) orders up to $n = 31$ ($m \le 993$), and quantitative
  separation of $n/(n^2 + n + 1)$ from $L_{\min}(n^2 + n + 1)$.

## Source correspondence

- `06-Projective.tex`:
  - Definition 7: `projectivePlane_properties`.
  - Line–point incidence matrix (line 55): `lineIncidenceMatrix`,
    `lineIncidenceMatrix_eq_blockIncidence`, `isZeroOneMatrix_lineIncidenceMatrix`,
    `isATACMatrix_lineIncidenceMatrix_iff`, `machineFraction_lineIncidenceMatrix_uniformWeights`.
  - Theorem 8: `natSqrt_sq_add_self_add_one`, `floor_sqrt_sq_add_self_add_one`,
    `lowerBoundTerm_sq_add_self_add_one`, `div_sq_add_self_add_one_le_minStorageLimit`,
    `isATACDistribution_projectivePlane`, `machineFraction_projectivePlane`,
    `storageLimit_projectivePlane`, `projectivePlane_optimal_atac`,
    `isATACDistribution_and_minStorageLimit_of_projectivePlane`,
    `minStorageLimit_of_existsFiniteProjectivePlane`.
  - Order-$6$ nonexistence remark (line 76): `not_exists_orthogonal_fin6`,
    `not_existsCompleteMOLS_six`, `not_existsFiniteProjectivePlane_six`,
    `not_existsFiniteAffinePlane_six`.
  - Prime-power family $\mathrm{PG}(2, p^r)$ (lines 81–82): `order_projectivePlane_ofField`,
    `exists_atacDistribution_pg2_galoisField`, `minStorageLimit_sq_add_self_add_one_of_prime_pow`,
    `minStorageLimit_sq_add_self_add_one_of_isPrimePow`, `infinite_optimal_projective_machines`.
- `07-Affine.tex`:
  - Definition 9 (lines 5–12): `affinePlane_properties`.
  - Theorem 10: `natSqrt_sq_add_self`, `floor_sqrt_sq_add_self`,
    `lowerBoundTerm_sq_add_self`, `one_div_le_minStorageLimit_sq_add_self`,
    `isATACDistribution_affinePlane`, `machineFraction_affinePlane`,
    `storageLimit_affinePlane`, `affinePlane_optimal_atac`,
    `isATACDistribution_and_minStorageLimit_of_affinePlane`,
    `minStorageLimit_of_existsFiniteAffinePlane`.
  - Residual line deletion and $\mathrm{AG}(2, p^r)$ (lines 32–34):
    `residualAffinePlane_optimal_atac`, `minStorageLimit_sq_add_self_of_projectivePlane`,
    `exists_atacDistribution_ag2_galoisField`, `minStorageLimit_sq_add_self_of_prime_pow`,
    `minStorageLimit_sq_add_self_of_isPrimePow`, `infinite_optimal_affine_machines`.
  - Table 1 (`\label{tab:pg}`, lines 37–78): `table1Orders`, `table1Orders_iff_one_or_isPrimePow`,
    `minStorageLimit_of_mem_table1Orders`, `table1OptimalEntries`,
    `table1OptimalEntries_eq_minStorageLimit`, `table1_projective_column_discrepancy`,
    `table1_projective_formula_lt_minStorageLimit`.
- `Graph.tex`:
  - Figure 2 (`\label{Graph1}`, line 14): `fig2PlaneDots`,
    `fig2PlaneDots_sublist_lowerBoundCoords`, `fig2PlaneDots_eq_minStorageLimit`.

## Formalization Notes

- In `arXiv:2308.15000v1`, Table 1 (`\label{tab:pg}`, `07-Affine.tex` lines 51–75), the `Projective
  L_min(m)` column agrees with Theorem 8's formula $(n + 1)/(n^2 + n + 1)$ for $1 \le n \le 5$
  ($2/3, 3/7, 4/13, 5/21, 6/31$), and Figure 2 (`Graph.tex` line 14) likewise plots $(57, 8/57)$ at
  $n = 7$, whereas for every prime-power row $7 \le n \le 31$ Table 1 prints $n/(n^2 + n + 1)$
  (for instance $7/57$ at $n = 7, m = 57$ instead of $8/57$). Because each line of a projective
  plane of order $n$ contains $n + 1$ points rather than $n$, the actual minimal storage limit is
  $(n + 1)/(n^2 + n + 1)$, while $n/(n^2 + n + 1)$ is strictly smaller than $L_{\min}(n^2 + n + 1)$
  for every $n \ge 1$ (`table1_projective_column_discrepancy` and
  `table1_projective_formula_lt_minStorageLimit`).
-/

@[expose] public section

open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2308_15000

/-! ### Configuration line–point incidence matrix and uniform-weight machine fractions -/

/-- Real line–point `0`-`1` incidence matrix of a point-line configuration `(P, L)`, with rows
indexed by lines `L` (machines) and columns indexed by points `P` (data groups). -/
noncomputable def lineIncidenceMatrix (P L : Type*) [Membership P L] : Matrix L P ℝ :=
  (Configuration.incidenceMatrix ℝ P L)ᵀ

/-- Definitional unfolding of `lineIncidenceMatrix`. -/
lemma lineIncidenceMatrix_def (P L : Type*) [Membership P L] :
    lineIncidenceMatrix P L = (Configuration.incidenceMatrix ℝ P L)ᵀ := rfl

/-- Entry `(l, p)` of `lineIncidenceMatrix P L` equals `1` when `p ∈ l`. -/
@[simp, grind =]
lemma lineIncidenceMatrix_apply_of_mem {P L : Type*} [Membership P L] {l : L} {p : P}
    (h : p ∈ l) : lineIncidenceMatrix P L l p = 1 := by
  rw [lineIncidenceMatrix_def, Matrix.transpose_apply, Configuration.incidenceMatrix_apply_of_mem h]

/-- Entry `(l, p)` of `lineIncidenceMatrix P L` equals `0` when `p ∉ l`. -/
@[simp, grind =]
lemma lineIncidenceMatrix_apply_of_notMem {P L : Type*} [Membership P L] {l : L} {p : P}
    (h : p ∉ l) : lineIncidenceMatrix P L l p = 0 := by
  rw [lineIncidenceMatrix_def, Matrix.transpose_apply,
    Configuration.incidenceMatrix_apply_of_notMem h]

/-- Entrywise `if`-`then`-`else` evaluation of `lineIncidenceMatrix P L` under decidable
incidence. -/
lemma lineIncidenceMatrix_apply (P L : Type*) [Membership P L] (l : L) (p : P)
    [Decidable (p ∈ l)] :
    lineIncidenceMatrix P L l p = if p ∈ l then 1 else 0 := by
  by_cases h : p ∈ l <;> simp [h]

/-- Identification of `lineIncidenceMatrix P L` with `BlockIncidence.incidenceMatrix ℝ` for the
line point-sets `fun l ↦ Finset.univ.filter (· ∈ l)`. -/
theorem lineIncidenceMatrix_eq_blockIncidence (P L : Type*) [Membership P L] [Fintype P]
    [∀ l : L, DecidablePred (· ∈ l)] :
    lineIncidenceMatrix P L =
      BlockIncidence.incidenceMatrix ℝ (fun l : L ↦ Finset.univ.filter (· ∈ l)) := by
  ext l p
  by_cases h : p ∈ l <;> simp [h]

/-- Every configuration line–point incidence matrix is a `0`-`1` matrix. -/
theorem isZeroOneMatrix_lineIncidenceMatrix (P L : Type*) [Membership P L] :
    IsZeroOneMatrix (lineIncidenceMatrix P L) := by
  rw [isZeroOneMatrix_iff]
  intro l p
  by_cases h : p ∈ l <;> simp [h]

/-- Entry `(p₁, p₂)` of `Dᵀ * D` for `D = lineIncidenceMatrix P L` equals the number of lines
containing both `p₁` and `p₂`. -/
theorem transpose_mul_self_lineIncidenceMatrix_apply (P L : Type*) [Membership P L] [Fintype L]
    (p₁ p₂ : P) :
    ((lineIncidenceMatrix P L)ᵀ * lineIncidenceMatrix P L) p₁ p₂ =
      (Configuration.pairLineCount L p₁ p₂ : ℝ) := by
  rw [lineIncidenceMatrix_def, Matrix.transpose_transpose]
  exact Configuration.incidenceMatrix_mul_transpose_apply ℝ L p₁ p₂

/-- Pairwise locality for `lineIncidenceMatrix P L` holds if and only if every pair of points lies
on at least one common line. -/
theorem hasPairLocality_lineIncidenceMatrix_iff (P L : Type*) [Membership P L] :
    HasPairLocality (lineIncidenceMatrix P L) ↔ ∀ p₁ p₂ : P, ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := by
  rw [hasPairLocality_iff]
  refine forall₂_congr fun p₁ p₂ ↦ exists_congr fun l ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hm; exact h1 (lineIncidenceMatrix_apply_of_notMem hm)
    · by_contra hm; exact h2 (lineIncidenceMatrix_apply_of_notMem hm)
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- `lineIncidenceMatrix P L` is an ATAC matrix if and only if every pair of points lies on at
least one common line. -/
theorem isATACMatrix_lineIncidenceMatrix_iff (P L : Type*) [Membership P L] [Fintype L] :
    IsATACMatrix (lineIncidenceMatrix P L) ↔ ∀ p₁ p₂ : P, ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := by
  rw [isATACMatrix_iff_hasPairLocality, hasPairLocality_lineIncidenceMatrix_iff]
  exact and_iff_right (isZeroOneMatrix_lineIncidenceMatrix P L)

/-- In any configuration with joining lines (`Configuration.HasLines P L`) on a nontrivial point
type `P`, `lineIncidenceMatrix P L` is an ATAC matrix. -/
theorem isATACMatrix_lineIncidenceMatrix_of_hasLines (P L : Type*) [Membership P L] [Fintype L]
    [Configuration.HasLines P L] [Nontrivial P] :
    IsATACMatrix (lineIncidenceMatrix P L) := by
  rw [isATACMatrix_lineIncidenceMatrix_iff]
  intro p₁ p₂
  rcases eq_or_ne p₁ p₂ with rfl | hne
  · obtain ⟨q, hq⟩ := exists_ne p₁
    exact ⟨Configuration.HasLines.mkLine hq.symm,
      (Configuration.HasLines.mkLine_ax hq.symm).1,
      (Configuration.HasLines.mkLine_ax hq.symm).1⟩
  · exact ⟨Configuration.HasLines.mkLine hne, Configuration.HasLines.mkLine_ax hne⟩

/-- Under uniform data-group weights on `P`, machine `l : L` of `lineIncidenceMatrix P L` holds
data fraction `pointCount P l / |P|`. -/
theorem machineFraction_lineIncidenceMatrix_eq_pointCount_div (P L : Type*) [Membership P L]
    [Fintype P] (l : L) :
    machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l =
      (Configuration.pointCount P l : ℝ) / (Fintype.card P : ℝ) := by
  rw [machineFraction_apply]
  simp_rw [lineIncidenceMatrix_def, Matrix.transpose_apply, uniformWeights_apply]
  rw [← Finset.sum_mul, Configuration.sum_incidenceMatrix_col ℝ P l, mul_one_div]

/-- Under uniform weights on `P`, if line `l` contains `k` points then its machine fraction equals
`k / |P|`. -/
theorem machineFraction_lineIncidenceMatrix_uniformWeights_of_pointCount (P L : Type*)
    [Membership P L] [Fintype P] {l : L} {k : ℕ} (hl : Configuration.pointCount P l = k) :
    machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l =
      (k : ℝ) / (Fintype.card P : ℝ) := by
  rw [machineFraction_lineIncidenceMatrix_eq_pointCount_div, hl]

/-- In a `k`-line-regular configuration `(P, L)` under uniform weights on `P`, every machine `l`
holds data fraction `k / |P|`. -/
theorem machineFraction_lineIncidenceMatrix_uniformWeights (P L : Type*) [Membership P L]
    [Fintype P] (k : ℕ) [Configuration.IsLineRegular P L k] (l : L) :
    machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l =
      (k : ℝ) / (Fintype.card P : ℝ) :=
  machineFraction_lineIncidenceMatrix_uniformWeights_of_pointCount P L
    (Configuration.IsLineRegular.pointCount_eq l)

/-! ### Square-root and lower-bound evaluations at planar machine counts -/

/-- For `1 ≤ n`, the integer square root of `n ^ 2 + n + 1` equals `n`. -/
theorem natSqrt_sq_add_self_add_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.sqrt (n ^ 2 + n + 1) = n := by
  have hle : n ≤ Nat.sqrt (n ^ 2 + n + 1) := Nat.le_sqrt.mpr (by nlinarith)
  have hlt : Nat.sqrt (n ^ 2 + n + 1) < n + 1 := Nat.sqrt_lt.mpr (by nlinarith)
  omega

/-- For `1 ≤ n`, `⌊√(n ^ 2 + n + 1)⌋₊ = n`. -/
theorem floor_sqrt_sq_add_self_add_one {n : ℕ} (hn : 1 ≤ n) :
    ⌊Real.sqrt ((n ^ 2 + n + 1 : ℕ) : ℝ)⌋₊ = n := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, natSqrt_sq_add_self_add_one hn]

/-- For every natural number `n`, the integer square root of `n ^ 2 + n` equals `n`. -/
theorem natSqrt_sq_add_self (n : ℕ) : Nat.sqrt (n ^ 2 + n) = n := by
  have hle : n ≤ Nat.sqrt (n ^ 2 + n) := Nat.le_sqrt.mpr (by nlinarith)
  have hlt : Nat.sqrt (n ^ 2 + n) < n + 1 := Nat.sqrt_lt.mpr (by nlinarith)
  omega

/-- For every natural number `n`, `⌊√(n ^ 2 + n)⌋₊ = n`. -/
theorem floor_sqrt_sq_add_self (n : ℕ) :
    ⌊Real.sqrt ((n ^ 2 + n : ℕ) : ℝ)⌋₊ = n := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, natSqrt_sq_add_self n]

/-- At `m = n ^ 2 + n + 1` with `1 ≤ n`, `lowerBoundTerm (n ^ 2 + n + 1) n` simplifies to
`(n + 1) / (n ^ 2 + n + 1)`. -/
theorem lowerBoundTerm_sq_add_self_add_one {n : ℕ} (hn : 1 ≤ n) :
    lowerBoundTerm (n ^ 2 + n + 1) n =
      ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (n : ℝ) ^ 2 + (n : ℝ) + 1 := by positivity
  rw [lowerBoundTerm_def]
  push_cast
  refine min_eq_left ?_
  rw [div_le_div_iff₀ hm_pos hn_pos]
  nlinarith

/-- For every `n ≥ 1`, `(n + 1) / (n ^ 2 + n + 1) ≤ minStorageLimit (n ^ 2 + n + 1)`. -/
theorem div_sq_add_self_add_one_le_minStorageLimit {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) ≤ minStorageLimit (n ^ 2 + n + 1) := by
  have hm_pos : 0 < n ^ 2 + n + 1 := by positivity
  have h := lowerBoundTerm_sqrt_le_minStorageLimit hm_pos
  rwa [natSqrt_sq_add_self_add_one hn, lowerBoundTerm_sq_add_self_add_one hn] at h

/-- At `m = n ^ 2 + n` with `1 ≤ n`, `lowerBoundTerm (n ^ 2 + n) n` simplifies to `1 / n`. -/
theorem lowerBoundTerm_sq_add_self {n : ℕ} (hn : 1 ≤ n) :
    lowerBoundTerm (n ^ 2 + n) n = 1 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [lowerBoundTerm_def]
  push_cast
  have hEq : ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ)) = 1 / (n : ℝ) := by
    rw [show (n : ℝ) ^ 2 + (n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) by ring]
    field_simp [hn_ne, hn1_ne]
  rw [hEq, min_self]

/-- For every `n ≥ 1`, `1 / n ≤ minStorageLimit (n ^ 2 + n)`. -/
theorem one_div_le_minStorageLimit_sq_add_self {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ≤ minStorageLimit (n ^ 2 + n) := by
  have hm_pos : 0 < n ^ 2 + n := by nlinarith
  have h := lowerBoundTerm_sqrt_le_minStorageLimit hm_pos
  rwa [natSqrt_sq_add_self n, lowerBoundTerm_sq_add_self hn] at h

/-! ### Projective planes and optimal ATAC data distributions -/

/-- Combinatorial cardinalities and incidence properties of a finite projective plane `(P, L)` of
order `n := Configuration.ProjectivePlane.order P L`: `n ^ 2 + n + 1` points and lines, unique line
through distinct points, unique intersection point of distinct lines, `n + 1` points per line, and
`n + 1` lines per point. -/
theorem projectivePlane_properties (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.ProjectivePlane P L] :
    let n := Configuration.ProjectivePlane.order P L
    Fintype.card P = n ^ 2 + n + 1 ∧
      Fintype.card L = n ^ 2 + n + 1 ∧
      (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
      (∀ {l₁ l₂ : L}, l₁ ≠ l₂ → ∃! p : P, p ∈ l₁ ∧ p ∈ l₂) ∧
      (∀ l : L, Configuration.pointCount P l = n + 1) ∧
      (∀ p : P, Configuration.lineCount L p = n + 1) :=
  ⟨Configuration.ProjectivePlane.card_points P L,
    Configuration.ProjectivePlane.card_lines P L,
    fun hne ↦ Configuration.HasLines.existsUnique_line P L _ _ hne,
    fun hne ↦ Configuration.HasPoints.existsUnique_point P L _ _ hne,
    Configuration.ProjectivePlane.pointCount_eq P,
    Configuration.ProjectivePlane.lineCount_eq L⟩

private lemma nontrivial_points_of_projectivePlane (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] : Nontrivial P := by
  obtain ⟨p₁, p₂, _, _, l₂, _, h₁₂, _, _, h₂₂, -⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  exact ⟨⟨p₁, p₂, fun e ↦ h₁₂ (e ▸ h₂₂)⟩⟩

private lemma nonempty_lines_of_projectivePlane (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] : Nonempty L := by
  obtain ⟨_, _, _, l₁, -⟩ := Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  exact ⟨l₁⟩

/-- For any finite projective plane `(P, L)`, `(lineIncidenceMatrix P L, uniformWeights P)` is an
ATAC data distribution. -/
theorem isATACDistribution_projectivePlane (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.ProjectivePlane P L] :
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) := by
  have : Nontrivial P := nontrivial_points_of_projectivePlane P L
  rw [isATACDistribution_iff]
  exact ⟨isATACMatrix_lineIncidenceMatrix_of_hasLines P L, isSimplexVec_uniformWeights P⟩

/-- Every machine (line) `l : L` of a finite projective plane `(P, L)` of order `n` receives
uniform data fraction `(n + 1) / (n ^ 2 + n + 1)`. -/
theorem machineFraction_projectivePlane (P L : Type*) [Membership P L] [Fintype P] [Finite L]
    [Configuration.ProjectivePlane P L] (l : L) :
    machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l =
      ((Configuration.ProjectivePlane.order P L : ℝ) + 1) /
        ((Configuration.ProjectivePlane.order P L : ℝ) ^ 2 +
          (Configuration.ProjectivePlane.order P L : ℝ) + 1) := by
  rw [machineFraction_lineIncidenceMatrix_uniformWeights_of_pointCount P L
    (Configuration.ProjectivePlane.pointCount_eq P l),
    Configuration.ProjectivePlane.card_points P L]
  push_cast
  rfl

/-- The data storage limit of `(lineIncidenceMatrix P L, uniformWeights P)` for a finite projective
plane `(P, L)` of order `n` equals `(n + 1) / (n ^ 2 + n + 1)`. -/
theorem storageLimit_projectivePlane (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.ProjectivePlane P L] :
    storageLimit (lineIncidenceMatrix P L) (uniformWeights P) =
      ((Configuration.ProjectivePlane.order P L : ℝ) + 1) /
        ((Configuration.ProjectivePlane.order P L : ℝ) ^ 2 +
          (Configuration.ProjectivePlane.order P L : ℝ) + 1) := by
  have : Nonempty L := nonempty_lines_of_projectivePlane P L
  exact storageLimit_eq_of_const (machineFraction_projectivePlane P L)

/-- Optimality of the uniform ATAC data distribution constructed from any finite projective plane
`(P, L)`: on `m = n ^ 2 + n + 1` machines (`n = Configuration.ProjectivePlane.order P L`),
`(lineIncidenceMatrix P L, uniformWeights P)` achieves `minStorageLimit m = (n + 1) / m`. -/
theorem projectivePlane_optimal_atac (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.ProjectivePlane P L] :
    let n := Configuration.ProjectivePlane.order P L
    let m := n ^ 2 + n + 1
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) ∧
      Fintype.card L = m ∧
      Fintype.card P = m ∧
      (∀ p : P, uniformWeights P p = 1 / (m : ℝ)) ∧
      (∀ l : L, machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l =
        ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1)) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) =
        ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = minStorageLimit m ∧
      minStorageLimit m = ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  intro n m
  have hn1 : 1 ≤ n := le_of_lt (Configuration.ProjectivePlane.one_lt_order P L)
  have hDs := isATACDistribution_projectivePlane P L
  have hcardL : Fintype.card L = m := Configuration.ProjectivePlane.card_lines P L
  have hcardP : Fintype.card P = m := Configuration.ProjectivePlane.card_points P L
  have hstorage := storageLimit_projectivePlane P L
  have hlow := div_sq_add_self_add_one_le_minStorageLimit hn1
  obtain ⟨hopt1, hopt2⟩ :=
    storageLimit_eq_minStorageLimit_of_le hcardL hDs hstorage.le hlow
  exact ⟨hDs, hcardL, hcardP, fun p ↦ by rw [uniformWeights_apply, hcardP],
    machineFraction_projectivePlane P L, hstorage, hopt1, hopt2⟩

/-- Parameterized optimality statement for a finite projective plane `(P, L)` of order `n` on
`m = n ^ 2 + n + 1` machines. -/
theorem isATACDistribution_and_minStorageLimit_of_projectivePlane (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [Configuration.ProjectivePlane P L] {n m : ℕ}
    (hn : Configuration.ProjectivePlane.order P L = n) (hm : m = n ^ 2 + n + 1) :
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) ∧
      Fintype.card L = m ∧
      Fintype.card P = m ∧
      (∀ l : L, machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l =
        ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1)) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) =
        ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = minStorageLimit m ∧
      minStorageLimit m = ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  subst hn; subst hm
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := projectivePlane_optimal_atac P L
  exact ⟨h1, h2, h3, h5, h6, h7, h8⟩

/-- Whenever a finite projective plane of order `n` exists, the minimal ATAC storage limit on
`n ^ 2 + n + 1` machines equals `(n + 1) / (n ^ 2 + n + 1)`. -/
theorem minStorageLimit_of_existsFiniteProjectivePlane {n : ℕ}
    (h : Configuration.ExistsFiniteProjectivePlane n) :
    minStorageLimit (n ^ 2 + n + 1) = ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  classical
  obtain ⟨P, L, _, _, _, _, rfl⟩ := h
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  exact (projectivePlane_optimal_atac P L).2.2.2.2.2.2.2

/-- Unified projective storage-limit formula covering both `n = 1` (`m = 3`, `L_min(3) = 2 / 3`)
and every order `n ≥ 2` admitting a finite projective plane. -/
theorem minStorageLimit_sq_add_self_add_one_of_eq_one_or_exists {n : ℕ}
    (h : n = 1 ∨ Configuration.ExistsFiniteProjectivePlane n) :
    minStorageLimit (n ^ 2 + n + 1) = ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  rcases h with rfl | hpp
  · norm_num [minStorageLimit_three]
  · exact minStorageLimit_of_existsFiniteProjectivePlane hpp

/-- Over any finite field `K`, the coordinate projective plane `(ℙ K (Fin 3 → K), ℙ K (Fin 3 → K))`
has projective order equal to `Fintype.card K`. -/
theorem order_projectivePlane_ofField (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Configuration.ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Fintype.card K := by
  classical
  let _ : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite (ℙ K (Fin 3 → K))
  have hcard : Fintype.card (ℙ K (Fin 3 → K)) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)]
    simp [Finset.sum_range_succ, Nat.card_eq_fintype_card]
    ring
  have hpp := Configuration.ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  rw [hcard] at hpp
  nlinarith [Configuration.ProjectivePlane.one_lt_order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))]

/-- Explicit `PG(2, p ^ r)` ATAC data distribution over `GaloisField p r` (`0 < r`): on the
projective plane `ℙ (GaloisField p r) (Fin 3 → GaloisField p r)` of `(p ^ r) ^ 2 + p ^ r + 1`
points and lines, `lineIncidenceMatrix` and `uniformWeights` achieve the minimal storage limit
`(p ^ r + 1) / ((p ^ r) ^ 2 + p ^ r + 1)`. -/
theorem exists_atacDistribution_pg2_galoisField (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 0 < r) :
    let K := GaloisField p r
    let PG := ℙ K (Fin 3 → K)
    ∃ (inst : Fintype PG),
      @Fintype.card PG inst = (p ^ r) ^ 2 + p ^ r + 1 ∧
      @IsATACDistribution PG PG inst inst
        (lineIncidenceMatrix PG PG) (@uniformWeights PG inst) ∧
      @storageLimit PG PG inst inst
        (lineIncidenceMatrix PG PG) (@uniformWeights PG inst) =
          (((p ^ r : ℕ) : ℝ) + 1) /
            ((((p ^ r : ℕ) : ℝ)) ^ 2 + ((p ^ r : ℕ) : ℝ) + 1) ∧
      @storageLimit PG PG inst inst
        (lineIncidenceMatrix PG PG) (@uniformWeights PG inst) =
          minStorageLimit ((p ^ r) ^ 2 + p ^ r + 1) := by
  classical
  intro K PG
  let instK : Fintype K := Fintype.ofFinite K
  let instPG : Fintype PG := Fintype.ofFinite PG
  have hcardK : Fintype.card K = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr.ne'
  have hord : Configuration.ProjectivePlane.order PG PG = p ^ r :=
    (order_projectivePlane_ofField K).trans hcardK
  obtain ⟨hDs, hcardL, -, -, -, hst, hopt, -⟩ := projectivePlane_optimal_atac PG PG
  refine ⟨instPG, ?_, hDs, ?_, ?_⟩
  · simpa only [hord] using hcardL
  · simpa only [hord] using hst
  · simpa only [hord] using hopt

/-- For every prime `p` and nonzero exponent `r`, the minimal ATAC storage limit on
`(p ^ r) ^ 2 + p ^ r + 1` machines equals `(p ^ r + 1) / ((p ^ r) ^ 2 + p ^ r + 1)`. -/
theorem minStorageLimit_sq_add_self_add_one_of_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    minStorageLimit ((p ^ r) ^ 2 + p ^ r + 1) =
      (((p ^ r : ℕ) : ℝ) + 1) / ((((p ^ r : ℕ) : ℝ)) ^ 2 + ((p ^ r : ℕ) : ℝ) + 1) :=
  minStorageLimit_of_existsFiniteProjectivePlane
    (Configuration.existsFiniteProjectivePlane_of_prime_pow hp hr)

/-- For every prime power `q`, the minimal ATAC storage limit on `q ^ 2 + q + 1` machines equals
`(q + 1) / (q ^ 2 + q + 1)` and is achieved by an explicit uniform-weight ATAC distribution on
`Fin (q ^ 2 + q + 1)`. -/
theorem minStorageLimit_sq_add_self_add_one_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    minStorageLimit (q ^ 2 + q + 1) =
      ((q : ℝ) + 1) / ((q : ℝ) ^ 2 + (q : ℝ) + 1) ∧
    ∃ D : Matrix (Fin (q ^ 2 + q + 1)) (Fin (q ^ 2 + q + 1)) ℝ,
      IsATACDistribution D (uniformWeights (Fin (q ^ 2 + q + 1))) ∧
        storageLimit D (uniformWeights (Fin (q ^ 2 + q + 1))) =
          minStorageLimit (q ^ 2 + q + 1) := by
  classical
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hpp := Configuration.existsFiniteProjectivePlane_of_prime_pow hp hr.ne'
  have hmin := minStorageLimit_of_existsFiniteProjectivePlane hpp
  obtain ⟨P, L, _, _, _, _, hord⟩ := hpp
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨hDs, hcardL, hcardP, -, -, hopt, -⟩ :=
    isATACDistribution_and_minStorageLimit_of_projectivePlane P L hord rfl
  let eL : Fin ((p ^ r) ^ 2 + p ^ r + 1) ≃ L := (Fintype.equivFinOfCardEq hcardL).symm
  let eP : Fin ((p ^ r) ^ 2 + p ^ r + 1) ≃ P := (Fintype.equivFinOfCardEq hcardP).symm
  have hunif : uniformWeights P ∘ eP = uniformWeights (Fin ((p ^ r) ^ 2 + p ^ r + 1)) := by
    ext i
    simp [Function.comp_apply, uniformWeights_apply, hcardP]
  refine ⟨by simpa using hmin, (lineIncidenceMatrix P L).submatrix eL eP, ?_, ?_⟩
  · rw [← hunif]
    exact hDs.submatrix_equiv eL eP
  · rw [← hunif, storageLimit_submatrix_equiv, hopt]

/-- Infinite family of machine counts `m = q ^ 2 + q + 1` admitting uniform-weight ATAC data
distributions with minimal storage limit `(q + 1) / (q ^ 2 + q + 1)`. -/
theorem infinite_optimal_projective_machines :
    {m : ℕ | ∃ q : ℕ, IsPrimePow q ∧ m = q ^ 2 + q + 1 ∧
      ∃ D : Matrix (Fin m) (Fin m) ℝ,
        IsATACDistribution D (uniformWeights (Fin m)) ∧
        storageLimit D (uniformWeights (Fin m)) = minStorageLimit m ∧
        minStorageLimit m = ((q : ℝ) + 1) / ((q : ℝ) ^ 2 + (q : ℝ) + 1)}.Infinite := by
  let f : ℕ → ℕ := fun k ↦ (2 ^ (k + 1)) ^ 2 + 2 ^ (k + 1) + 1
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hpow : 2 ^ (a + 1) < 2 ^ (b + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have hsq : (2 ^ (a + 1)) ^ 2 < (2 ^ (b + 1)) ^ 2 :=
        Nat.pow_lt_pow_left hpow (by decide)
      omega
    · rfl
    · have hpow : 2 ^ (b + 1) < 2 ^ (a + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have hsq : (2 ^ (b + 1)) ^ 2 < (2 ^ (a + 1)) ^ 2 :=
        Nat.pow_lt_pow_left hpow (by decide)
      omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ ?_
  have hq : IsPrimePow (2 ^ (k + 1)) :=
    (isPrimePow_nat_iff _).mpr ⟨2, k + 1, Nat.prime_two, Nat.succ_pos k, rfl⟩
  obtain ⟨hmin, D, hDs, hst⟩ := minStorageLimit_sq_add_self_add_one_of_isPrimePow hq
  exact ⟨2 ^ (k + 1), hq, rfl, D, hDs, hst, hmin⟩

/-! ### Affine planes, residual line deletion, and optimal ATAC data distributions -/

/-- Combinatorial cardinalities and incidence properties of a finite affine plane `(P, L)` of order
`n := Configuration.AffinePlane.order P L`: `n ^ 2` points, `n ^ 2 + n` lines, unique line through
distinct points, `n` points per line, and `n + 1` lines per point. -/
theorem affinePlane_properties (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.AffinePlane P L] :
    let n := Configuration.AffinePlane.order P L
    Fintype.card P = n ^ 2 ∧
      Fintype.card L = n ^ 2 + n ∧
      (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l) ∧
      (∀ l : L, Configuration.pointCount P l = n) ∧
      (∀ p : P, Configuration.lineCount L p = n + 1) :=
  ⟨Configuration.AffinePlane.fintypeCard_points_eq P L,
    (Configuration.AffinePlane.fintypeCard_lines_eq P L).trans (by ring),
    Configuration.AffinePlane.existsUnique_line,
    Configuration.AffinePlane.pointCount_eq,
    Configuration.AffinePlane.lineCount_eq⟩

/-- For any finite affine plane `(P, L)`, `(lineIncidenceMatrix P L, uniformWeights P)` is an ATAC
data distribution. -/
theorem isATACDistribution_affinePlane (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.AffinePlane P L] :
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) := by
  let _ : Configuration.HasLines P L := Configuration.AffinePlane.toHasLines
  have : Nontrivial P := Configuration.AffinePlane.nontrivial_points P L
  rw [isATACDistribution_iff]
  exact ⟨isATACMatrix_lineIncidenceMatrix_of_hasLines P L, isSimplexVec_uniformWeights P⟩

/-- Every machine (line) `l : L` of a finite affine plane `(P, L)` of order `n` receives uniform
data fraction `1 / n`. -/
theorem machineFraction_affinePlane (P L : Type*) [Membership P L] [Fintype P] [Finite L]
    [Configuration.AffinePlane P L] (l : L) :
    machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l =
      1 / (Configuration.AffinePlane.order P L : ℝ) := by
  have hn2 : 2 ≤ Configuration.AffinePlane.order P L :=
    Configuration.AffinePlane.two_le_order (P := P) (L := L)
  have hn_ne : (Configuration.AffinePlane.order P L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  rw [machineFraction_lineIncidenceMatrix_uniformWeights_of_pointCount P L
    (Configuration.AffinePlane.pointCount_eq l),
    Configuration.AffinePlane.fintypeCard_points_eq P L]
  push_cast
  field_simp [hn_ne]

/-- The data storage limit of `(lineIncidenceMatrix P L, uniformWeights P)` for a finite affine
plane `(P, L)` of order `n` equals `1 / n`. -/
theorem storageLimit_affinePlane (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.AffinePlane P L] :
    storageLimit (lineIncidenceMatrix P L) (uniformWeights P) =
      1 / (Configuration.AffinePlane.order P L : ℝ) := by
  have : Nonempty L := (Configuration.AffinePlane.nontrivial_lines P L).to_nonempty
  exact storageLimit_eq_of_const (machineFraction_affinePlane P L)

/-- Optimality of the uniform ATAC data distribution constructed from any finite affine plane
`(P, L)`: on `m = n ^ 2 + n` machines and `n ^ 2` data groups (`n = AffinePlane.order P L`),
`(lineIncidenceMatrix P L, uniformWeights P)` achieves `minStorageLimit (n ^ 2 + n) = 1 / n`. -/
theorem affinePlane_optimal_atac (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.AffinePlane P L] :
    let n := Configuration.AffinePlane.order P L
    let m := n ^ 2 + n
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) ∧
      Fintype.card L = m ∧
      Fintype.card P = n ^ 2 ∧
      (∀ p : P, uniformWeights P p = 1 / ((n : ℝ) ^ 2)) ∧
      (∀ l : L, machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l = 1 / (n : ℝ)) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = 1 / (n : ℝ) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = minStorageLimit m ∧
      minStorageLimit m = 1 / (n : ℝ) := by
  intro n m
  have hn2 : 2 ≤ n := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  have hDs := isATACDistribution_affinePlane P L
  have hcardL : Fintype.card L = m :=
    (Configuration.AffinePlane.fintypeCard_lines_eq P L).trans (by ring)
  have hcardP : Fintype.card P = n ^ 2 := Configuration.AffinePlane.fintypeCard_points_eq P L
  have hstorage := storageLimit_affinePlane P L
  have hlow := one_div_le_minStorageLimit_sq_add_self (by omega : 1 ≤ n)
  obtain ⟨hopt1, hopt2⟩ :=
    storageLimit_eq_minStorageLimit_of_le hcardL hDs hstorage.le hlow
  refine ⟨hDs, hcardL, hcardP, fun p ↦ ?_,
    machineFraction_affinePlane P L, hstorage, hopt1, hopt2⟩
  rw [uniformWeights_apply, hcardP]
  push_cast
  rfl

/-- Parameterized optimality statement for a finite affine plane `(P, L)` of order `n` on
`m = n ^ 2 + n` machines. -/
theorem isATACDistribution_and_minStorageLimit_of_affinePlane (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [Configuration.AffinePlane P L] {n m : ℕ}
    (hn : Configuration.AffinePlane.order P L = n) (hm : m = n ^ 2 + n) :
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) ∧
      Fintype.card L = m ∧
      Fintype.card P = n ^ 2 ∧
      (∀ l : L, machineFraction (lineIncidenceMatrix P L) (uniformWeights P) l = 1 / (n : ℝ)) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = 1 / (n : ℝ) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = minStorageLimit m ∧
      minStorageLimit m = 1 / (n : ℝ) := by
  subst hn; subst hm
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := affinePlane_optimal_atac P L
  exact ⟨h1, h2, h3, h5, h6, h7, h8⟩

/-- Whenever a finite affine plane of order `n` exists, the minimal ATAC storage limit on
`n ^ 2 + n` machines equals `1 / n`. -/
theorem minStorageLimit_of_existsFiniteAffinePlane {n : ℕ}
    (h : Configuration.ExistsFiniteAffinePlane n) :
    minStorageLimit (n ^ 2 + n) = 1 / (n : ℝ) := by
  classical
  obtain ⟨P, L, _, _, _, _, rfl⟩ := h
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  exact (affinePlane_optimal_atac P L).2.2.2.2.2.2.2

/-- Deleting any line `l₀` and all points incident with `l₀` from a finite projective plane
`(P, L)` of order `n` produces the residual affine plane
`(Configuration.ResidualPoint P l₀, Configuration.ResidualLine L l₀)` of order `n`, whose uniform
ATAC data distribution achieves `minStorageLimit (n ^ 2 + n) = 1 / n` on `n ^ 2 + n` machines. -/
theorem residualAffinePlane_optimal_atac (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.ProjectivePlane P L] (l₀ : L) [DecidablePred (· ∈ l₀)] [DecidableEq L] :
    let n := Configuration.ProjectivePlane.order P L
    let P' := Configuration.ResidualPoint P l₀
    let L' := Configuration.ResidualLine L l₀
    Configuration.AffinePlane P' L' ∧
      Configuration.AffinePlane.order P' L' = n ∧
      Fintype.card L' = n ^ 2 + n ∧
      Fintype.card P' = n ^ 2 ∧
      IsATACDistribution (lineIncidenceMatrix P' L') (uniformWeights P') ∧
      storageLimit (lineIncidenceMatrix P' L') (uniformWeights P') = 1 / (n : ℝ) ∧
      storageLimit (lineIncidenceMatrix P' L') (uniformWeights P') =
        minStorageLimit (n ^ 2 + n) ∧
      minStorageLimit (n ^ 2 + n) = 1 / (n : ℝ) := by
  intro n P' L'
  have hord : Configuration.AffinePlane.order P' L' = n :=
    Configuration.affineOrder_residual_eq (P := P) l₀
  obtain ⟨hDs, hcardL, hcardP, -, hst, hopt, hmin⟩ :=
    isATACDistribution_and_minStorageLimit_of_affinePlane P' L' hord rfl
  exact ⟨inferInstance, hord, hcardL, hcardP, hDs, hst, hopt, hmin⟩

/-- Decidability-free corollary of residual deletion: any finite projective plane `(P, L)` of order
`n` determines `minStorageLimit (n ^ 2 + n) = 1 / n`. -/
theorem minStorageLimit_sq_add_self_of_projectivePlane (P L : Type*) [Membership P L]
    [Finite P] [Finite L] [Configuration.ProjectivePlane P L] :
    minStorageLimit
      (Configuration.ProjectivePlane.order P L ^ 2 + Configuration.ProjectivePlane.order P L) =
        1 / (Configuration.ProjectivePlane.order P L : ℝ) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨l₀⟩ := nonempty_lines_of_projectivePlane P L
  exact (residualAffinePlane_optimal_atac P L l₀).2.2.2.2.2.2.2

/-- Unified affine storage-limit formula covering both `n = 1` (`m = 2`, `L_min(2) = 1`) and every
order `n ≥ 2` admitting a finite projective (or affine) plane. -/
theorem minStorageLimit_sq_add_self_of_eq_one_or_exists {n : ℕ}
    (h : n = 1 ∨ Configuration.ExistsFiniteProjectivePlane n) :
    minStorageLimit (n ^ 2 + n) = 1 / (n : ℝ) := by
  rcases h with rfl | hpp
  · norm_num [minStorageLimit_two]
  · exact minStorageLimit_of_existsFiniteAffinePlane
      ((Configuration.existsFiniteAffinePlane_iff_existsFiniteProjectivePlane n).mpr hpp)

/-- Explicit `AG(2, p ^ r)` ATAC data distribution over `GaloisField p r` (`0 < r`): on the
coordinate affine plane `(GaloisField p r × GaloisField p r, AffinePlaneLine (GaloisField p r))` of
`(p ^ r) ^ 2` points and `(p ^ r) ^ 2 + p ^ r` lines, `lineIncidenceMatrix` and `uniformWeights`
achieve the minimal storage limit `1 / p ^ r`. -/
theorem exists_atacDistribution_ag2_galoisField (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 0 < r) :
    let K := GaloisField p r
    let P := K × K
    let L := Configuration.AffinePlaneLine K
    ∃ (instP : Fintype P) (instL : Fintype L),
      @Fintype.card L instL = (p ^ r) ^ 2 + p ^ r ∧
      @Fintype.card P instP = (p ^ r) ^ 2 ∧
      @IsATACDistribution L P instL instP
        (lineIncidenceMatrix P L) (@uniformWeights P instP) ∧
      @storageLimit L P instL instP
        (lineIncidenceMatrix P L) (@uniformWeights P instP) =
          1 / ((p ^ r : ℕ) : ℝ) ∧
      @storageLimit L P instL instP
        (lineIncidenceMatrix P L) (@uniformWeights P instP) =
          minStorageLimit ((p ^ r) ^ 2 + p ^ r) := by
  classical
  intro K P L
  have : Finite L := Configuration.AffinePlane.finite_lines_of_finite_points (P := P)
  let instP : Fintype P := Fintype.ofFinite P
  let instL : Fintype L := Fintype.ofFinite L
  have hord : Configuration.AffinePlane.order P L = p ^ r :=
    (Configuration.affineOrder_coord_eq_card K).trans (GaloisField.card p r hr.ne')
  obtain ⟨hDs, hcardL, hcardP, -, hst, hopt, -⟩ :=
    isATACDistribution_and_minStorageLimit_of_affinePlane P L hord rfl
  exact ⟨instP, instL, hcardL, hcardP, hDs, hst, hopt⟩

/-- For every prime `p` and nonzero exponent `r`, the minimal ATAC storage limit on
`(p ^ r) ^ 2 + p ^ r` machines equals `1 / p ^ r`. -/
theorem minStorageLimit_sq_add_self_of_prime_pow {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    minStorageLimit ((p ^ r) ^ 2 + p ^ r) = 1 / ((p ^ r : ℕ) : ℝ) :=
  minStorageLimit_of_existsFiniteAffinePlane
    (Configuration.existsFiniteAffinePlane_of_prime_pow hp hr)

/-- For every prime power `q`, the minimal ATAC storage limit on `q ^ 2 + q` machines equals
`1 / q` and is achieved by an explicit uniform-weight ATAC distribution on `Fin (q ^ 2 + q)`
machines and `Fin (q ^ 2)` data groups. -/
theorem minStorageLimit_sq_add_self_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    minStorageLimit (q ^ 2 + q) = 1 / (q : ℝ) ∧
    ∃ D : Matrix (Fin (q ^ 2 + q)) (Fin (q ^ 2)) ℝ,
      IsATACDistribution D (uniformWeights (Fin (q ^ 2))) ∧
        storageLimit D (uniformWeights (Fin (q ^ 2))) = minStorageLimit (q ^ 2 + q) := by
  classical
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hap := Configuration.existsFiniteAffinePlane_of_prime_pow hp hr.ne'
  have hmin := minStorageLimit_of_existsFiniteAffinePlane hap
  obtain ⟨P, L, _, _, _, _, hord⟩ := hap
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨hDs, hcardL, hcardP, -, -, hopt, -⟩ :=
    isATACDistribution_and_minStorageLimit_of_affinePlane P L hord rfl
  let eL : Fin ((p ^ r) ^ 2 + p ^ r) ≃ L := (Fintype.equivFinOfCardEq hcardL).symm
  let eP : Fin ((p ^ r) ^ 2) ≃ P := (Fintype.equivFinOfCardEq hcardP).symm
  have hunif : uniformWeights P ∘ eP = uniformWeights (Fin ((p ^ r) ^ 2)) := by
    ext i
    simp [Function.comp_apply, uniformWeights_apply, hcardP]
  refine ⟨by simpa using hmin, (lineIncidenceMatrix P L).submatrix eL eP, ?_, ?_⟩
  · rw [← hunif]
    exact hDs.submatrix_equiv eL eP
  · rw [← hunif, storageLimit_submatrix_equiv, hopt]

/-- Infinite family of machine counts `m = q ^ 2 + q` admitting uniform-weight ATAC data
distributions with minimal storage limit `1 / q`. -/
theorem infinite_optimal_affine_machines :
    {m : ℕ | ∃ q : ℕ, IsPrimePow q ∧ m = q ^ 2 + q ∧
      ∃ D : Matrix (Fin m) (Fin (q ^ 2)) ℝ,
        IsATACDistribution D (uniformWeights (Fin (q ^ 2))) ∧
        storageLimit D (uniformWeights (Fin (q ^ 2))) = minStorageLimit m ∧
        minStorageLimit m = 1 / (q : ℝ)}.Infinite := by
  let f : ℕ → ℕ := fun k ↦ (2 ^ (k + 1)) ^ 2 + 2 ^ (k + 1)
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hpow : 2 ^ (a + 1) < 2 ^ (b + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have hsq : (2 ^ (a + 1)) ^ 2 < (2 ^ (b + 1)) ^ 2 :=
        Nat.pow_lt_pow_left hpow (by decide)
      omega
    · rfl
    · have hpow : 2 ^ (b + 1) < 2 ^ (a + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have hsq : (2 ^ (b + 1)) ^ 2 < (2 ^ (a + 1)) ^ 2 :=
        Nat.pow_lt_pow_left hpow (by decide)
      omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ ?_
  have hq : IsPrimePow (2 ^ (k + 1)) :=
    (isPrimePow_nat_iff _).mpr ⟨2, k + 1, Nat.prime_two, Nat.succ_pos k, rfl⟩
  obtain ⟨hmin, D, hDs, hst⟩ := minStorageLimit_sq_add_self_of_isPrimePow hq
  exact ⟨2 ^ (k + 1), hq, rfl, D, hDs, hst, hmin⟩

/-! ### Nonexistence of order-`6` planes (`m = 43` and `m = 42`) -/

section OrderSixNonexistence

private abbrev Tuple6 : Type := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

private def fin6Vals : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private lemma mem_fin6Vals (x : Fin 6) : x ∈ fin6Vals := by
  fin_cases x <;> decide

/-- Pruned enumeration of all transversals of `LatinSquare.order6Rep k`, represented as `6`-tuples
`(c 0, c 1, c 2, c 3, c 4, c 5)`. -/
private def order6Transversals (k : Fin 22) : List Tuple6 :=
  let T := LatinSquare.order6RepTable k
  fin6Vals.flatMap fun c0 ↦
    let s0 := T 0 c0
    (fin6Vals.filter fun c1 ↦ c1 != c0 && T 1 c1 != s0).flatMap fun c1 ↦
      let s1 := T 1 c1
      (fin6Vals.filter fun c2 ↦
        c2 != c0 && c2 != c1 && T 2 c2 != s0 && T 2 c2 != s1).flatMap fun c2 ↦
        let s2 := T 2 c2
        (fin6Vals.filter fun c3 ↦
          c3 != c0 && c3 != c1 && c3 != c2 &&
            T 3 c3 != s0 && T 3 c3 != s1 && T 3 c3 != s2).flatMap fun c3 ↦
          let s3 := T 3 c3
          (fin6Vals.filter fun c4 ↦
            c4 != c0 && c4 != c1 && c4 != c2 && c4 != c3 &&
              T 4 c4 != s0 && T 4 c4 != s1 && T 4 c4 != s2 && T 4 c4 != s3).flatMap fun c4 ↦
            let s4 := T 4 c4
            (fin6Vals.filter fun c5 ↦
              c5 != c0 && c5 != c1 && c5 != c2 && c5 != c3 && c5 != c4 &&
                T 5 c5 != s0 && T 5 c5 != s1 && T 5 c5 != s2 &&
                  T 5 c5 != s3 && T 5 c5 != s4).map fun c5 ↦
              (c0, c1, c2, c3, c4, c5)

private lemma mem_order6Transversals_of_isTransversal {k : Fin 22} {c : Fin 6 → Fin 6}
    (hc : (LatinSquare.order6Rep k).IsTransversal c) :
    (c 0, c 1, c 2, c 3, c 4, c 5) ∈ order6Transversals k := by
  have hcol : ∀ {i j : Fin 6}, i ≠ j → (c i != c j) = true := fun {i j} hij ↦
    bne_iff_ne.mpr (hc.1.injective.ne hij)
  have hsym : ∀ {i j : Fin 6}, i ≠ j →
      (LatinSquare.order6RepTable k i (c i) != LatinSquare.order6RepTable k j (c j)) = true :=
    fun {i j} hij ↦ bne_iff_ne.mpr (hc.2.injective.ne hij)
  dsimp only [order6Transversals]
  refine List.mem_flatMap.mpr ⟨c 0, mem_fin6Vals _, List.mem_flatMap.mpr ⟨c 1, ?_, ?_⟩⟩
  · simp only [List.mem_filter, mem_fin6Vals, true_and, Bool.and_eq_true]
    exact ⟨hcol (by decide), hsym (by decide)⟩
  · refine List.mem_flatMap.mpr ⟨c 2, ?_, List.mem_flatMap.mpr ⟨c 3, ?_, ?_⟩⟩
    · simp only [List.mem_filter, mem_fin6Vals, true_and, Bool.and_eq_true]
      exact ⟨⟨⟨hcol (by decide), hcol (by decide)⟩, hsym (by decide)⟩, hsym (by decide)⟩
    · simp only [List.mem_filter, mem_fin6Vals, true_and, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨hcol (by decide), hcol (by decide)⟩, hcol (by decide)⟩,
        hsym (by decide)⟩, hsym (by decide)⟩, hsym (by decide)⟩
    · refine List.mem_flatMap.mpr ⟨c 4, ?_, List.mem_map.mpr ⟨c 5, ?_, rfl⟩⟩
      · simp only [List.mem_filter, mem_fin6Vals, true_and, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨hcol (by decide), hcol (by decide)⟩, hcol (by decide)⟩,
          hcol (by decide)⟩, hsym (by decide)⟩, hsym (by decide)⟩, hsym (by decide)⟩,
          hsym (by decide)⟩
      · simp only [List.mem_filter, mem_fin6Vals, true_and, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcol (by decide), hcol (by decide)⟩, hcol (by decide)⟩,
          hcol (by decide)⟩, hcol (by decide)⟩, hsym (by decide)⟩, hsym (by decide)⟩,
          hsym (by decide)⟩, hsym (by decide)⟩, hsym (by decide)⟩

private def tupleDisjoint (a b : Tuple6) : Bool :=
  a.1 != b.1 && a.2.1 != b.2.1 && a.2.2.1 != b.2.2.1 &&
    a.2.2.2.1 != b.2.2.2.1 && a.2.2.2.2.1 != b.2.2.2.2.1 && a.2.2.2.2.2 != b.2.2.2.2.2

private lemma tupleDisjoint_of_forall_ne {c₁ c₂ : Fin 6 → Fin 6} (h : ∀ r : Fin 6, c₁ r ≠ c₂ r) :
    tupleDisjoint (c₁ 0, c₁ 1, c₁ 2, c₁ 3, c₁ 4, c₁ 5)
      (c₂ 0, c₂ 1, c₂ 2, c₂ 3, c₂ 4, c₂ 5) = true := by
  simp only [tupleDisjoint, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

/-- Boolean search testing whether `order6Transversals k` contains `6` pairwise cell-disjoint
transversals passing through `(0, 0), ..., (0, 5)`. -/
private def order6HasPartition (k : Fin 22) : Bool :=
  let ts := order6Transversals k
  let b0 := ts.filter (·.1 == 0)
  let b1 := ts.filter (·.1 == 1)
  let b2 := ts.filter (·.1 == 2)
  let b3 := ts.filter (·.1 == 3)
  let b4 := ts.filter (·.1 == 4)
  let b5 := ts.filter (·.1 == 5)
  b0.any fun t0 ↦
    b1.any fun t1 ↦ tupleDisjoint t0 t1 &&
      b2.any fun t2 ↦ (tupleDisjoint t0 t2 && tupleDisjoint t1 t2) &&
        b3.any fun t3 ↦
          (tupleDisjoint t0 t3 && tupleDisjoint t1 t3 && tupleDisjoint t2 t3) &&
          b4.any fun t4 ↦
            (tupleDisjoint t0 t4 && tupleDisjoint t1 t4 &&
              tupleDisjoint t2 t4 && tupleDisjoint t3 t4) &&
            b5.any fun t5 ↦
              tupleDisjoint t0 t5 && tupleDisjoint t1 t5 && tupleDisjoint t2 t5 &&
                tupleDisjoint t3 t5 && tupleDisjoint t4 t5

private lemma order6HasPartition_eq_false :
    ∀ k : Fin 22, order6HasPartition k = false := by
  decide

/-- No pair of orthogonal Latin squares of order `6` exists on `Fin 6`. -/
theorem not_exists_orthogonal_fin6 :
    ¬ ∃ L₁ L₂ : LatinSquare (Fin 6), L₁.Orthogonal L₂ := by
  rintro ⟨L₁, L₂, horth⟩
  obtain ⟨k, ⟨φ⟩⟩ := LatinSquare.exists_isotopic_order6Rep L₁
  let σR := φ.rowEquiv
  let σC := φ.colEquiv
  let σS := φ.symEquiv
  have hmap : L₁.isotopicMap σR σC σS = LatinSquare.order6Rep k := by
    ext i j
    refine congrArg Fin.val ?_
    rw [LatinSquare.isotopicMap_apply]
    dsimp only [σR, σC, σS]
    rw [φ.map_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have horth_k : (LatinSquare.order6Rep k).Orthogonal
      (L₂.isotopicMap σR σC (Equiv.refl (Fin 6))) :=
    hmap ▸ horth.isotopicMap σR σC σS (Equiv.refl (Fin 6))
  set M := L₂.isotopicMap σR σC (Equiv.refl (Fin 6))
  let c : Fin 6 → Fin 6 → Fin 6 := fun j x ↦ M.ldiv x (M 0 j)
  let t : Fin 6 → Tuple6 := fun j ↦ (c j 0, c j 1, c j 2, c j 3, c j 4, c j 5)
  have ht_mem : ∀ j : Fin 6, t j ∈ (order6Transversals k).filter (·.1 == j) := fun j ↦
    List.mem_filter.mpr
      ⟨mem_order6Transversals_of_isTransversal (horth_k.isTransversal_ldiv (M 0 j)),
        beq_iff_eq.mpr (M.ldiv_apply 0 j)⟩
  have ht_disj : ∀ {i j : Fin 6}, i ≠ j → tupleDisjoint (t i) (t j) = true := fun {i j} hij ↦
    tupleDisjoint_of_forall_ne fun r ↦ (M.ldiv_bijective r).1.ne ((M.row_injective 0).ne hij)
  have hpart : order6HasPartition k = true := by
    dsimp only [order6HasPartition]
    refine List.any_eq_true.mpr ⟨t 0, ht_mem 0, List.any_eq_true.mpr ⟨t 1, ht_mem 1, ?_⟩⟩
    rw [Bool.and_eq_true]
    refine ⟨ht_disj (by decide), List.any_eq_true.mpr ⟨t 2, ht_mem 2, ?_⟩⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨ht_disj (by decide), ht_disj (by decide)⟩,
      List.any_eq_true.mpr ⟨t 3, ht_mem 3, ?_⟩⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨ht_disj (by decide), ht_disj (by decide)⟩, ht_disj (by decide)⟩,
      List.any_eq_true.mpr ⟨t 4, ht_mem 4, ?_⟩⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨⟨ht_disj (by decide), ht_disj (by decide)⟩, ht_disj (by decide)⟩,
      ht_disj (by decide)⟩, List.any_eq_true.mpr ⟨t 5, ht_mem 5, ?_⟩⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨ht_disj (by decide), ht_disj (by decide)⟩, ht_disj (by decide)⟩,
      ht_disj (by decide)⟩, ht_disj (by decide)⟩
  exact Bool.false_ne_true ((order6HasPartition_eq_false k).symm.trans hpart)

/-- No complete family of `5` mutually orthogonal Latin squares of order `6` exists. -/
theorem not_existsCompleteMOLS_six : ¬ LatinSquare.ExistsCompleteMOLS 6 := by
  rw [LatinSquare.existsCompleteMOLS_iff]
  rintro ⟨F, hF⟩
  exact not_exists_orthogonal_fin6 ⟨F 0, F 1, hF (by decide : (0 : Fin 5) ≠ 1)⟩

/-- No finite affine plane of order `6` (`36` points and `42` lines) exists. -/
theorem not_existsFiniteAffinePlane_six : ¬ Configuration.ExistsFiniteAffinePlane 6 := by
  rw [Configuration.existsFiniteAffinePlane_iff_existsCompleteMOLS (by decide : 2 ≤ 6)]
  exact not_existsCompleteMOLS_six

/-- No finite projective plane of order `6` (`43` points and `43` lines) exists. -/
theorem not_existsFiniteProjectivePlane_six : ¬ Configuration.ExistsFiniteProjectivePlane 6 := by
  rw [← Configuration.existsFiniteAffinePlane_iff_existsFiniteProjectivePlane 6]
  exact not_existsFiniteAffinePlane_six

end OrderSixNonexistence

/-! ### Optimal plane coordinates on `1 ≤ m ≤ 64`, up to `m = 993`, and column discrepancy -/

/-- Exact rational `(m, L)` coordinates of the `12` optimal affine and projective plane ATAC data
distributions on `1 ≤ m ≤ 64`. -/
def fig2PlaneDots : List (ℕ × ℚ) :=
  [(1, 1), (3, 2 / 3), (6, 1 / 2), (7, 3 / 7), (12, 1 / 3), (13, 4 / 13),
   (20, 1 / 4), (21, 5 / 21), (30, 1 / 5), (31, 6 / 31), (56, 1 / 7), (57, 8 / 57)]

/-- Definitional unfolding of `fig2PlaneDots`. -/
lemma fig2PlaneDots_def :
    fig2PlaneDots =
      [(1, 1), (3, 2 / 3), (6, 1 / 2), (7, 3 / 7), (12, 1 / 3), (13, 4 / 13),
       (20, 1 / 4), (21, 5 / 21), (30, 1 / 5), (31, 6 / 31), (56, 1 / 7), (57, 8 / 57)] := rfl

private lemma isPrimePow_two : IsPrimePow 2 := Nat.prime_two.isPrimePow
private lemma isPrimePow_three : IsPrimePow 3 := Nat.prime_three.isPrimePow
private lemma isPrimePow_four : IsPrimePow 4 :=
  (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩
private lemma isPrimePow_five : IsPrimePow 5 := (by decide : Nat.Prime 5).isPrimePow
private lemma isPrimePow_seven : IsPrimePow 7 := (by decide : Nat.Prime 7).isPrimePow

private lemma lowerBoundTerm_sqrt_eq_of_isPrimePow_aff {q m : ℕ} (hq : IsPrimePow q)
    (hm : m = q ^ 2 + q) :
    lowerBoundTerm m (Nat.sqrt m) = 1 / (q : ℝ) ∧ minStorageLimit m = 1 / (q : ℝ) := by
  subst hm
  refine ⟨?_, (minStorageLimit_sq_add_self_of_isPrimePow hq).1⟩
  rw [natSqrt_sq_add_self q, lowerBoundTerm_sq_add_self (le_trans (by decide) hq.two_le)]

private lemma lowerBoundTerm_sqrt_eq_of_isPrimePow_proj {q m : ℕ} (hq : IsPrimePow q)
    (hm : m = q ^ 2 + q + 1) :
    lowerBoundTerm m (Nat.sqrt m) = ((q : ℝ) + 1) / ((q : ℝ) ^ 2 + (q : ℝ) + 1) ∧
      minStorageLimit m = ((q : ℝ) + 1) / ((q : ℝ) ^ 2 + (q : ℝ) + 1) := by
  subst hm
  refine ⟨?_, (minStorageLimit_sq_add_self_add_one_of_isPrimePow hq).1⟩
  rw [natSqrt_sq_add_self_add_one (le_trans (by decide) hq.two_le),
    lowerBoundTerm_sq_add_self_add_one (le_trans (by decide) hq.two_le)]

private lemma fig2PlaneDots_lowerBound_and_minStorageLimit :
    ∀ p ∈ fig2PlaneDots,
      lowerBoundTerm p.1 (Nat.sqrt p.1) = (p.2 : ℝ) ∧ minStorageLimit p.1 = (p.2 : ℝ) := by
  have hs1 : Nat.sqrt 1 = 1 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  have hs3 : Nat.sqrt 3 = 1 := natSqrt_sq_add_self_add_one (n := 1) (by decide)
  rw [fig2PlaneDots_def]
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by simp⟩
    rw [hs1, lowerBoundTerm_def]; norm_num
  · refine ⟨?_, by norm_num [minStorageLimit_three]⟩
    rw [hs3, lowerBoundTerm_def]; norm_num
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_aff isPrimePow_two (m := 6) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_proj isPrimePow_two (m := 7) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_aff isPrimePow_three (m := 12) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_proj isPrimePow_three (m := 13) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_aff isPrimePow_four (m := 20) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_proj isPrimePow_four (m := 21) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_aff isPrimePow_five (m := 30) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_proj isPrimePow_five (m := 31) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_aff isPrimePow_seven (m := 56) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ := lowerBoundTerm_sqrt_eq_of_isPrimePow_proj isPrimePow_seven (m := 57) rfl
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩

/-- Every `(m, q)` coordinate in `fig2PlaneDots` satisfies `minStorageLimit m = q`, confirming that
all `12` plotted affine and projective plane points on `1 ≤ m ≤ 64` achieve the exact minimal ATAC
data storage limit. -/
theorem fig2PlaneDots_eq_minStorageLimit :
    ∀ p ∈ fig2PlaneDots, minStorageLimit p.1 = (p.2 : ℝ) :=
  fun p hp ↦ (fig2PlaneDots_lowerBound_and_minStorageLimit p hp).2

/-- Every optimal plane coordinate in `fig2PlaneDots` lies directly on the `1 ≤ m ≤ 64` theoretical
lower-bound curve `fig2LowerBoundCoords`. -/
theorem fig2PlaneDots_sublist_lowerBoundCoords :
    ∀ p ∈ fig2PlaneDots, p ∈ fig2LowerBoundCoords := by
  have hfst : ∀ k ∈ fig2PlaneDots.map Prod.fst, k ∈ Finset.Icc 1 64 := by
    rw [fig2PlaneDots_def]; decide
  rintro ⟨m, q⟩ hp
  have hm : m ∈ Finset.Icc 1 64 := hfst m (List.mem_map_of_mem hp)
  obtain ⟨hmem, hcoe⟩ := mem_fig2LowerBoundCoords_iff_Icc hm
  have hlb := (fig2PlaneDots_lowerBound_and_minStorageLimit (m, q) hp).1
  have hq : q = lowerBoundRat m := Rat.cast_injective (α := ℝ) (hlb.symm.trans hcoe.symm)
  rwa [hq]

/-- List of the `18` orders `1 ≤ n ≤ 31` (`n = 1` together with all `17` prime powers `≤ 31`) that
yield projective and affine plane ATAC distributions up to `m = 993` machines. -/
def table1Orders : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31]

/-- Definitional unfolding of `table1Orders`. -/
lemma table1Orders_def :
    table1Orders = [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31] := rfl

private def table1PrimePowDecomp : List (ℕ × ℕ × ℕ) :=
  [(2, 2, 1), (3, 3, 1), (4, 2, 2), (5, 5, 1), (7, 7, 1), (8, 2, 3), (9, 3, 2),
   (11, 11, 1), (13, 13, 1), (16, 2, 4), (17, 17, 1), (19, 19, 1), (23, 23, 1),
   (25, 5, 2), (27, 3, 3), (29, 29, 1), (31, 31, 1)]

private lemma isPrimePow_of_mem_table1Orders_ne_one {n : ℕ} (hmem : n ∈ table1Orders)
    (hne : n ≠ 1) : IsPrimePow n := by
  have hlookup : ∃ t ∈ table1PrimePowDecomp, t.1 = n := by
    rw [table1Orders_def] at hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact (hne rfl).elim
    · revert n htail; decide
  have hvalid : ∀ t ∈ table1PrimePowDecomp,
      Nat.Prime t.2.1 ∧ 0 < t.2.2 ∧ t.2.1 ^ t.2.2 = t.1 := by
    decide
  obtain ⟨⟨m, p, r⟩, ht, rfl⟩ := hlookup
  obtain ⟨hp, hr, hpow⟩ := hvalid (m, p, r) ht
  exact (isPrimePow_nat_iff m).mpr ⟨p, r, hp, hr, hpow⟩

/-- A natural number `n` belongs to `table1Orders` if and only if `n ≤ 31` and either `n = 1` or
`IsPrimePow n`. -/
theorem table1Orders_iff_one_or_isPrimePow (n : ℕ) :
    n ∈ table1Orders ↔ n ≤ 31 ∧ (n = 1 ∨ IsPrimePow n) := by
  constructor
  · intro hmem
    have hle : ∀ k ∈ table1Orders, k ≤ 31 := by decide
    rcases eq_or_ne n 1 with rfl | hne
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨hle n hmem, Or.inr (isPrimePow_of_mem_table1Orders_ne_one hmem hne)⟩
  · rintro ⟨hle, rfl | hpp⟩
    · decide
    · obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hp2 : 2 ≤ p := hp.two_le
      have hr5 : r ≤ 5 := by
        by_contra! hgt
        have h1 : 2 ^ 6 ≤ p ^ r :=
          (Nat.pow_le_pow_left hp2 6).trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have hp31 : p ≤ 31 :=
        (le_self_pow₀ (by omega : 1 ≤ p) hr.ne').trans hle
      have hcheck : ∀ p₀ ∈ List.range 32, ∀ r₀ ∈ List.range 6,
          Nat.Prime p₀ → 0 < r₀ → p₀ ^ r₀ ≤ 31 → p₀ ^ r₀ ∈ table1Orders := by
        decide
      exact hcheck p (List.mem_range.mpr (by omega)) r (List.mem_range.mpr (by omega)) hp hr hle

/-- For every order `n ∈ table1Orders` (`1 ≤ n ≤ 31` with `n = 1` or `n` a prime power), the
minimal ATAC storage limits on `n ^ 2 + n + 1` and `n ^ 2 + n` machines equal
`(n + 1) / (n ^ 2 + n + 1)` and `1 / n`. -/
theorem minStorageLimit_of_mem_table1Orders {n : ℕ} (hn : n ∈ table1Orders) :
    minStorageLimit (n ^ 2 + n + 1) = ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) ∧
      minStorageLimit (n ^ 2 + n) = 1 / (n : ℝ) := by
  have hor : n = 1 ∨ Configuration.ExistsFiniteProjectivePlane n := by
    rcases ((table1Orders_iff_one_or_isPrimePow n).mp hn).2 with rfl | hpp
    · exact Or.inl rfl
    · obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      exact Or.inr (Configuration.existsFiniteProjectivePlane_of_prime_pow hp hr.ne')
  exact ⟨minStorageLimit_sq_add_self_add_one_of_eq_one_or_exists hor,
    minStorageLimit_sq_add_self_of_eq_one_or_exists hor⟩

/-- Exact `(n, m, L_min(m), L_min(m - 1))` entries for all `18` constructive orders `n ≤ 31` up to
`m = 993` machines. -/
def table1OptimalEntries : List (ℕ × ℕ × ℚ × ℚ) :=
  [(1, 3, 2 / 3, 1),
   (2, 7, 3 / 7, 1 / 2),
   (3, 13, 4 / 13, 1 / 3),
   (4, 21, 5 / 21, 1 / 4),
   (5, 31, 6 / 31, 1 / 5),
   (7, 57, 8 / 57, 1 / 7),
   (8, 73, 9 / 73, 1 / 8),
   (9, 91, 10 / 91, 1 / 9),
   (11, 133, 12 / 133, 1 / 11),
   (13, 183, 14 / 183, 1 / 13),
   (16, 273, 17 / 273, 1 / 16),
   (17, 307, 18 / 307, 1 / 17),
   (19, 381, 20 / 381, 1 / 19),
   (23, 553, 24 / 553, 1 / 23),
   (25, 651, 26 / 651, 1 / 25),
   (27, 757, 28 / 757, 1 / 27),
   (29, 871, 30 / 871, 1 / 29),
   (31, 993, 32 / 993, 1 / 31)]

private def table1OptimalTuples : List (ℕ × ℕ × ℕ) :=
  [(1, 3, 2), (2, 7, 3), (3, 13, 4), (4, 21, 5), (5, 31, 6), (7, 57, 8), (8, 73, 9),
   (9, 91, 10), (11, 133, 12), (13, 183, 14), (16, 273, 17), (17, 307, 18), (19, 381, 20),
   (23, 553, 24), (25, 651, 26), (27, 757, 28), (29, 871, 30), (31, 993, 32)]

private lemma table1OptimalEntries_eq_map :
    table1OptimalEntries =
      table1OptimalTuples.map (fun t ↦ (t.1, t.2.1, (t.2.2 : ℚ) / (t.2.1 : ℚ), 1 / (t.1 : ℚ))) := by
  simp [table1OptimalEntries, table1OptimalTuples]

/-- Every `(n, m, q_proj, q_aff)` entry in `table1OptimalEntries` satisfies `m = n ^ 2 + n + 1`,
`minStorageLimit m = q_proj`, and `minStorageLimit (m - 1) = q_aff`. -/
theorem table1OptimalEntries_eq_minStorageLimit :
    ∀ e ∈ table1OptimalEntries,
      e.2.1 = e.1 ^ 2 + e.1 + 1 ∧
        minStorageLimit e.2.1 = (e.2.2.1 : ℝ) ∧
        minStorageLimit (e.2.1 - 1) = (e.2.2.2 : ℝ) := by
  have hrel : ∀ t ∈ table1OptimalTuples,
      t.1 ∈ table1Orders ∧ t.2.1 = t.1 ^ 2 + t.1 + 1 ∧ t.2.2 = t.1 + 1 := by
    decide
  rw [table1OptimalEntries_eq_map]
  intro e he
  obtain ⟨⟨n, m, a⟩, ht, rfl⟩ := List.mem_map.mp he
  obtain ⟨hmem, hm, ha⟩ := hrel (n, m, a) ht
  obtain ⟨hproj, haff⟩ := minStorageLimit_of_mem_table1Orders hmem
  dsimp only at hm ha hproj haff ⊢
  refine ⟨hm, ?_, ?_⟩
  · rw [hm, hproj, ha]
    push_cast
    rfl
  · rw [hm, Nat.add_sub_cancel, haff]
    push_cast
    rfl

/-- Strict lower-bound separation: for every `n ≥ 1`, the ratio `n / (n ^ 2 + n + 1)` is strictly
less than `minStorageLimit (n ^ 2 + n + 1)` and therefore cannot be achieved by any ATAC data
distribution on `n ^ 2 + n + 1` machines. -/
theorem table1_projective_formula_lt_minStorageLimit {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) < minStorageLimit (n ^ 2 + n + 1) ∧
      (n : ℝ) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) ∉ storageLimitSet (n ^ 2 + n + 1) := by
  have hm_pos : (0 : ℝ) < (n : ℝ) ^ 2 + (n : ℝ) + 1 := by positivity
  have hlt : (n : ℝ) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) <
      ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) hm_pos
  have hmin := hlt.trans_le (div_sq_add_self_add_one_le_minStorageLimit hn)
  refine ⟨hmin, ?_⟩
  rintro ⟨x, D, s, hDs, hEq⟩
  have hle := minStorageLimit_le_storageLimit (Fintype.card_fin (n ^ 2 + n + 1)) hDs
  linarith

/-- Scoped primality witness enabling field and projective-space instances over `ZMod 7`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Point and line carrier `ℙ (ZMod 7) (Fin 3 → ZMod 7)` of the Desarguesian projective plane
`PG(2, 7)` of order `7` (`57` points and `57` lines). -/
abbrev PG2Seven : Type := ℙ (ZMod 7) (Fin 3 → ZMod 7)

/-- Concrete projective-plane witness on `PG(2, 7)` (`57` points and `57` lines) and general
prime-power comparison:
1. `(PG2Seven, PG2Seven)` is a finite projective plane of order `7` on `57` points and `57` lines
   whose uniform ATAC data distribution achieves storage limit `8 / 57 = minStorageLimit 57`;
2. `(7 : ℝ) / 57 < minStorageLimit 57` and `(7 : ℝ) / 57 ∉ storageLimitSet 57`, so no ATAC data
   distribution on `57` machines achieves `7 / 57`;
3. for every order `n` admitting a finite projective plane, `minStorageLimit (n ^ 2 + n + 1)`
   equals `(n + 1) / (n ^ 2 + n + 1)` rather than `n / (n ^ 2 + n + 1)`. -/
theorem table1_projective_column_discrepancy :
    Nonempty (Configuration.ProjectivePlane PG2Seven PG2Seven) ∧
    Configuration.ProjectivePlane.order PG2Seven PG2Seven = 7 ∧
    (∃ instFin : Fintype PG2Seven,
      @Fintype.card PG2Seven instFin = 57 ∧
      @IsATACDistribution PG2Seven PG2Seven instFin instFin
        (lineIncidenceMatrix PG2Seven PG2Seven) (@uniformWeights PG2Seven instFin) ∧
      @storageLimit PG2Seven PG2Seven instFin instFin
        (lineIncidenceMatrix PG2Seven PG2Seven) (@uniformWeights PG2Seven instFin) = 8 / 57) ∧
    minStorageLimit 57 = 8 / 57 ∧
    (7 : ℝ) / 57 < minStorageLimit 57 ∧
    (7 : ℝ) / 57 ∉ storageLimitSet 57 ∧
    (∀ n : ℕ, Configuration.ExistsFiniteProjectivePlane n →
      minStorageLimit (n ^ 2 + n + 1) = ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) ∧
      (n : ℝ) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) < minStorageLimit (n ^ 2 + n + 1)) := by
  classical
  let instFin : Fintype PG2Seven := Fintype.ofFinite PG2Seven
  have hord7 : Configuration.ProjectivePlane.order PG2Seven PG2Seven = 7 :=
    (order_projectivePlane_ofField (ZMod 7)).trans (ZMod.card 7)
  obtain ⟨hDs7, hcard7, -, -, -, hst7, -, hmin7⟩ :=
    @projectivePlane_optimal_atac PG2Seven PG2Seven _ instFin instFin _
  have h57_eq : Configuration.ProjectivePlane.order PG2Seven PG2Seven ^ 2 +
      Configuration.ProjectivePlane.order PG2Seven PG2Seven + 1 = 57 := by
    rw [hord7]; decide
  have hst7' : @storageLimit PG2Seven PG2Seven instFin instFin
      (lineIncidenceMatrix PG2Seven PG2Seven) (@uniformWeights PG2Seven instFin) = 8 / 57 := by
    rw [hst7, hord7]; norm_num
  have hmin57 : minStorageLimit 57 = 8 / 57 := by
    rw [← h57_eq, hmin7, hord7]; norm_num
  obtain ⟨hlt57, hnotmem57⟩ := table1_projective_formula_lt_minStorageLimit (n := 7) (by decide)
  have hlt57' : (7 : ℝ) / 57 < minStorageLimit 57 := by norm_num at hlt57 ⊢; exact hlt57
  have hnotmem57' : (7 : ℝ) / 57 ∉ storageLimitSet 57 := by
    rwa [show ((7 : ℕ) : ℝ) / (((7 : ℕ) : ℝ) ^ 2 + ((7 : ℕ) : ℝ) + 1) = (7 : ℝ) / 57 by norm_num,
      show 7 ^ 2 + 7 + 1 = 57 by decide] at hnotmem57
  refine ⟨⟨inferInstance⟩, hord7, ⟨instFin, hcard7.trans h57_eq, hDs7, hst7'⟩,
    hmin57, hlt57', hnotmem57', fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    exact Configuration.not_existsFiniteProjectivePlane_of_lt_two hlt hn
  exact ⟨minStorageLimit_of_existsFiniteProjectivePlane hn,
    (table1_projective_formula_lt_minStorageLimit (by omega)).1⟩

end Papers.arxiv_2308_15000

end
