module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, Avi Mukhopadhyay, "A
   bijective proof of an identity of Berkovich and Uncu", arXiv:2309.07785,
   https://arxiv.org/abs/2309.07785v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.ResidueQuotient
public import PaperLib.Combinatorics.Young.ShiftedPlanePartition

/-!
# BG-Rank, $2$-Residue Ferrers Diagrams, and Shifted Column-Length Sequences

This module formalizes the partition-statistic and shifted-diagram foundations for the bijective
proof of Berkovich and Uncu's bounded strict-partition identity (`arXiv:2309.07785v1`):

1. **Berkovich–Garvan BG-rank, $2$-residue Ferrers diagrams, and Vandervelde's characteristic**:
   Defines `oddIndexedOddCount`, `evenIndexedOddCount`, `bgRank`, `partitionBgRank`,
   `vanderveldeChar`, and `partitionVanderveldeChar` on `YoungDiagram` and `Nat.Partition`. Proves
   the Berkovich–Garvan $2$-residue identity $\mathrm{BG}(\mu) = r_0(\mu, 2) - r_1(\mu, 2)$, the
   size-minus-rank parity formula $|\mu| - \mathrm{BG}(\mu) = 2 r_1(\mu, 2)$, conjugation
   invariance $\mathrm{BG}(\mu') = \mathrm{BG}(\mu)$, row-count bounds on $-\mathrm{BG}(\mu)$, and
   the concrete benchmark $(10, 7, 4, 2)$ with $r_0 = 11$, $r_1 = 12$, and $\mathrm{BG} = -1$.
2. **Triangular numbers, alternating staircase sums, and the $k \leftrightarrow m$ bijection**:
   Defines `triangularNum`, `triangularSet`, `altStaircaseSum`, and `bgTriangularIndex`. Proves the
   closed form $\sum_{j=1}^{m} (-1)^j j = (-1)^m \lfloor (m + 1) / 2 \rfloor$, packages the inverse
   equivalence `bgTriangularIndexEquiv : ℤ ≃ ℕ`, characterizes `bgTriangularIndex k ≤ r` via row
   bounds, and establishes `(triangularNum (bgTriangularIndex k : ℤ) : ℤ) = 2 * k ^ 2 - k` together
   with injectivity of $k \mapsto 2 k^2 - k$ on $\mathbb{Z}$.
3. **Shifted Young diagram column-length sequences and the alternating column-sum identity**:
   Bridges bounded strict integer partitions to `ShiftedYoungDiagram`
   (`strictPartitionEquivShifted`), defines `shiftedColSeq`, characterizes valid shifted
   column-length sequences `IsValidShiftedColSeq` and proves the constructive bijection
   `shiftedEquivValidColSeq`, proves the alternating column-sum identity
   $\sum_{j=0}^{\lambda_1 - 1} (-1)^{j+1} c_j = -\mathrm{BG}(\lambda)$, and verifies the concrete
   shifted diagram $(8, 5, 2, 1)$ with column sequence $[1, 2, 3, 4, 2, 2, 1, 1]$.

## Main declarations

- `Papers.arxiv_2309_07785.oddIndexedOddCount`,
  `Papers.arxiv_2309_07785.evenIndexedOddCount`,
  `Papers.arxiv_2309_07785.bgRank`, `Papers.arxiv_2309_07785.partitionBgRank`,
  `Papers.arxiv_2309_07785.vanderveldeChar`,
  `Papers.arxiv_2309_07785.partitionVanderveldeChar`: BG-rank and Vandervelde's characteristic.
- `Papers.arxiv_2309_07785.bgRank_eq_residueCount_sub`,
  `Papers.arxiv_2309_07785.bgRank_eq_residueDiff`,
  `Papers.arxiv_2309_07785.card_sub_bgRank_eq_two_mul_residueCount`,
  `Papers.arxiv_2309_07785.bgRank_transpose`,
  `Papers.arxiv_2309_07785.partitionBgRank_conjugate`,
  `Papers.arxiv_2309_07785.neg_bgRank_bounds`,
  `Papers.arxiv_2309_07785.fig1Diagram`: $2$-residue theorem, consequences, and $(10, 7, 4, 2)$.
- `Papers.arxiv_2309_07785.triangularNum`, `Papers.arxiv_2309_07785.triangularSet`,
  `Papers.arxiv_2309_07785.altStaircaseSum`, `Papers.arxiv_2309_07785.bgTriangularIndex`,
  `Papers.arxiv_2309_07785.bgTriangularIndexEquiv`,
  `Papers.arxiv_2309_07785.bgTriangularIndex_le_iff`,
  `Papers.arxiv_2309_07785.intCast_triangularNum_bgTriangularIndex`,
  `Papers.arxiv_2309_07785.injective_two_mul_sq_sub`: triangular numbers and $k \leftrightarrow m$
  equivalence.
- `Papers.arxiv_2309_07785.strictPartitionEquivShifted`,
  `Papers.arxiv_2309_07785.shiftedColSeq`, `Papers.arxiv_2309_07785.IsValidShiftedColSeq`,
  `Papers.arxiv_2309_07785.shiftedOfColSeq`, `Papers.arxiv_2309_07785.shiftedEquivValidColSeq`,
  `Papers.arxiv_2309_07785.sum_alt_colLen_eq_neg_bgRank`,
  `Papers.arxiv_2309_07785.fig4Shifted`: shifted column sequences, reconstruction bijection,
  alternating column-sum identity, and $(8, 5, 2, 1)$ benchmark.

## Source correspondence

Source file: `BerkovichUncu_Bijective.tex` (`arXiv:2309.07785v1`)

- Section 1 (, lines 84–133) and Figure 1 (, lines 94–101):
  `oddIndexedOddCount`, `evenIndexedOddCount`, `bgRank`, `partitionBgRank`, `vanderveldeChar`,
  `partitionVanderveldeChar`, `bgRank_eq_residueCount_sub`, `bgRank_eq_residueDiff`,
  `card_sub_bgRank_eq_two_mul_residueCount`, `bgRank_transpose`, `partitionBgRank_conjugate`,
  `neg_bgRank_bounds`, `fig1Diagram`, `fig1Diagram_rowLens`, `fig1Diagram_residueCount_zero`,
  `fig1Diagram_residueCount_one`, `bgRank_fig1Diagram`.
- Section 2.3 (, lines 208–226), Figure 4 (, lines 210–220), and
  Section 3 Lemma 3.2 (, lines 237–253):
  `triangularNum`, `intCast_triangularNum`, `triangularSet`, `triangularSet_eq_natRange`,
  `strictMono_natTriangular`, `altStaircaseSum`, `altStaircaseSum_eq`, `bgTriangularIndex`,
  `altStaircaseSum_bgTriangularIndex`, `bgTriangularIndex_neg_altStaircaseSum`,
  `bgTriangularIndexEquiv`, `bgTriangularIndex_le_iff`, `nonneg_two_mul_sq_sub`,
  `intCast_triangularNum_bgTriangularIndex`, `injective_two_mul_sq_sub`,
  `strictPartitionEquivShifted`, `shiftedColSeq`, `IsValidShiftedColSeq`, `shiftedOfColSeq`,
  `shiftedEquivValidColSeq`, `sum_alt_colLen_eq_neg_bgRank`, `fig4Shifted`,
  `shiftedColSeq_fig4Shifted`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2309_07785

/-! ### Section 1: BG-rank, $2$-residue Ferrers diagrams, and Vandervelde's characteristic -/

/-- Number of $0$-indexed even row indices $r < \mu.\mathrm{colLen}\,0$ whose row length
$\mu.\mathrm{rowLen}\,r$ is odd, corresponding to $1$-indexed odd-indexed odd parts
$\lambda_{2m - 1}$. -/
def oddIndexedOddCount (μ : YoungDiagram) : ℕ :=
  ((Finset.range (μ.colLen 0)).filter fun r ↦ Even r ∧ Odd (μ.rowLen r)).card

/-- Definitional formula for `oddIndexedOddCount`. -/
theorem oddIndexedOddCount_def (μ : YoungDiagram) :
    oddIndexedOddCount μ =
      ((Finset.range (μ.colLen 0)).filter fun r ↦ Even r ∧ Odd (μ.rowLen r)).card :=
  rfl

/-- The empty Young diagram has zero odd-indexed odd parts. -/
@[simp, grind =]
theorem oddIndexedOddCount_bot : oddIndexedOddCount ⊥ = 0 := by
  simp [oddIndexedOddCount_def]

/-- Number of $0$-indexed odd row indices $r < \mu.\mathrm{colLen}\,0$ whose row length
$\mu.\mathrm{rowLen}\,r$ is odd, corresponding to $1$-indexed even-indexed odd parts
$\lambda_{2m}$. -/
def evenIndexedOddCount (μ : YoungDiagram) : ℕ :=
  ((Finset.range (μ.colLen 0)).filter fun r ↦ Odd r ∧ Odd (μ.rowLen r)).card

/-- Definitional formula for `evenIndexedOddCount`. -/
theorem evenIndexedOddCount_def (μ : YoungDiagram) :
    evenIndexedOddCount μ =
      ((Finset.range (μ.colLen 0)).filter fun r ↦ Odd r ∧ Odd (μ.rowLen r)).card :=
  rfl

/-- The empty Young diagram has zero even-indexed odd parts. -/
@[simp, grind =]
theorem evenIndexedOddCount_bot : evenIndexedOddCount ⊥ = 0 := by
  simp [evenIndexedOddCount_def]

/-- The **Berkovich–Garvan BG-rank** $\mathrm{BG}(\mu) = i - j \in \mathbb{Z}$ of a Young diagram
`μ`, defined as the number of odd-indexed odd parts minus the number of even-indexed odd parts. -/
def bgRank (μ : YoungDiagram) : ℤ :=
  (oddIndexedOddCount μ : ℤ) - (evenIndexedOddCount μ : ℤ)

/-- Definitional formula for `bgRank`. -/
theorem bgRank_def (μ : YoungDiagram) :
    bgRank μ = (oddIndexedOddCount μ : ℤ) - (evenIndexedOddCount μ : ℤ) :=
  rfl

/-- The BG-rank of the empty Young diagram is $0$. -/
@[simp, grind =]
theorem bgRank_bot : bgRank ⊥ = 0 := by
  simp [bgRank_def]

/-- The **Berkovich–Garvan BG-rank** $\mathrm{BG}(p) \in \mathbb{Z}$ of an integer partition
`p : n.Partition`, defined via its associated Young diagram `YoungDiagram.ofPartition p`. -/
def partitionBgRank {n : ℕ} (p : n.Partition) : ℤ :=
  bgRank (YoungDiagram.ofPartition p)

/-- Definitional formula for `partitionBgRank`. -/
theorem partitionBgRank_def {n : ℕ} (p : n.Partition) :
    partitionBgRank p = bgRank (YoungDiagram.ofPartition p) :=
  rfl

private theorem ofPartition_zero_eq_bot (p : Nat.Partition 0) :
    YoungDiagram.ofPartition p = ⊥ := by
  have hcard : (YoungDiagram.ofPartition p).card = 0 := YoungDiagram.card_ofPartition p
  ext c
  refine ⟨fun hc ↦ False.elim ?_, fun hc ↦ False.elim (YoungDiagram.notMem_bot c hc)⟩
  have hpos : 0 < (YoungDiagram.ofPartition p).card :=
    Finset.card_pos.mpr ⟨c, (YoungDiagram.mem_cells c).mpr hc⟩
  omega

/-- Every partition of $0$ has BG-rank $0$. -/
@[simp, grind =]
theorem partitionBgRank_zero (p : Nat.Partition 0) : partitionBgRank p = 0 := by
  rw [partitionBgRank_def, ofPartition_zero_eq_bot p, bgRank_bot]

/-- Converting a sized Young diagram to `Nat.Partition` preserves BG-rank. -/
theorem partitionBgRank_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    partitionBgRank (μ.toPartition h) = bgRank μ := by
  rw [partitionBgRank_def, YoungDiagram.ofPartition_toPartition h]

/-- **Vandervelde's characteristic** $\chi(\mu) = -\mathrm{BG}(\mu) \in \mathbb{Z}$ of a Young
diagram `μ`. -/
def vanderveldeChar (μ : YoungDiagram) : ℤ :=
  -bgRank μ

/-- Definitional formula for `vanderveldeChar`. -/
theorem vanderveldeChar_def (μ : YoungDiagram) : vanderveldeChar μ = -bgRank μ :=
  rfl

/-- Vandervelde's characteristic of the empty Young diagram is $0$. -/
@[simp, grind =]
theorem vanderveldeChar_bot : vanderveldeChar ⊥ = 0 := by
  simp [vanderveldeChar_def]

/-- **Vandervelde's characteristic** $\chi(p) = -\mathrm{BG}(p) \in \mathbb{Z}$ of an integer
partition `p : n.Partition`. -/
def partitionVanderveldeChar {n : ℕ} (p : n.Partition) : ℤ :=
  vanderveldeChar (YoungDiagram.ofPartition p)

/-- Definitional formula for `partitionVanderveldeChar`. -/
theorem partitionVanderveldeChar_def {n : ℕ} (p : n.Partition) :
    partitionVanderveldeChar p = vanderveldeChar (YoungDiagram.ofPartition p) :=
  rfl

/-- Vandervelde's characteristic of a partition negates its BG-rank:
$\chi(p) = -\mathrm{BG}(p)$. -/
theorem partitionVanderveldeChar_eq_neg_partitionBgRank {n : ℕ} (p : n.Partition) :
    partitionVanderveldeChar p = -partitionBgRank p :=
  rfl

/-- Every partition of $0$ has Vandervelde characteristic $0$. -/
@[simp, grind =]
theorem partitionVanderveldeChar_zero (p : Nat.Partition 0) :
    partitionVanderveldeChar p = 0 := by
  rw [partitionVanderveldeChar_def, ofPartition_zero_eq_bot p, vanderveldeChar_bot]

private theorem cellResidue_two_sign (r j : ℕ) :
    (if YoungDiagram.cellResidue 2 (r, j) = 0 then (1 : ℤ) else 0) -
        (if YoungDiagram.cellResidue 2 (r, j) = 1 then (1 : ℤ) else 0) =
      (-1 : ℤ) ^ (r + j) := by
  rw [YoungDiagram.cellResidue_def]; dsimp only; push_cast
  rcases Nat.even_or_odd (r + j) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hmod : ((j : ℤ) - (r : ℤ)) % 2 = 0 := by omega
    have hpow : (-1 : ℤ) ^ (r + j) = 1 := by rw [hq, ← two_mul, pow_mul]; norm_num
    simp only [hmod, hpow]; decide
  · have hmod : ((j : ℤ) - (r : ℤ)) % 2 = 1 := by omega
    have hpow : (-1 : ℤ) ^ (r + j) = -1 := by rw [hq, pow_add, pow_mul]; norm_num
    simp only [hmod, hpow]; decide

private theorem sum_range_neg_one_pow (L : ℕ) :
    ∑ j ∈ Finset.range L, (-1 : ℤ) ^ j = if Odd L then 1 else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd L with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hL : ¬ Odd (q + q) := by rw [← two_mul, Nat.not_odd_iff_even]; exact even_two_mul q
      have hL1 : Odd (q + q + 1) := ⟨q, by omega⟩
      have hpow : (-1 : ℤ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [ite_eq_right hL, ite_eq_left hL1, hpow, zero_add]
    · have hL : Odd (2 * q + 1) := ⟨q, rfl⟩
      have hL1 : ¬ Odd (2 * q + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨q + 1, by omega⟩
      have hpow : (-1 : ℤ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [ite_eq_left hL, ite_eq_right hL1, hpow]; ring

private theorem sum_cells_neg_one_pow_add_eq_bgRank (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, (-1 : ℤ) ^ (c.1 + c.2) = bgRank μ := by
  have hmaps : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := fun c hc ↦
    Finset.mem_range.mpr (YoungDiagram.lt_colLen_zero_of_mem ((YoungDiagram.mem_cells c).mp hc))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hrow : ∀ r ∈ Finset.range (μ.colLen 0),
      ∑ c ∈ μ.cells with c.1 = r, (-1 : ℤ) ^ (c.1 + c.2) =
        (if Even r ∧ Odd (μ.rowLen r) then (1 : ℤ) else 0) -
          (if Odd r ∧ Odd (μ.rowLen r) then (1 : ℤ) else 0) := by
    intro r _
    rw [← YoungDiagram.row, YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
    have hpull : ∑ j ∈ Finset.range (μ.rowLen r), (-1 : ℤ) ^ (r + j) =
        (-1 : ℤ) ^ r * ∑ j ∈ Finset.range (μ.rowLen r), (-1 : ℤ) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
    rw [hpull, sum_range_neg_one_pow]
    by_cases hodd : Odd (μ.rowLen r)
    · rcases Nat.even_or_odd r with hr | hr
      · have hno : ¬ Odd r := Nat.not_odd_iff_even.mpr hr
        rcases hr with ⟨q, rfl⟩
        have hpow : (-1 : ℤ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
        simp [hodd, hno, hpow]
      · have hne : ¬ Even r := Nat.not_even_iff_odd.mpr hr
        rcases hr with ⟨q, rfl⟩
        have hpow : (-1 : ℤ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        simp [hodd, hne, hpow]
    · simp [hodd]
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, bgRank_def, oddIndexedOddCount_def,
    evenIndexedOddCount_def, Finset.card_filter, Finset.card_filter]
  push_cast; rfl

/-- **Berkovich–Garvan $2$-residue Ferrers diagram theorem**: the BG-rank of `μ` equals the number
of $0$-residue cells minus the number of $1$-residue cells in the $2$-residue Ferrers diagram of
`μ`. -/
theorem bgRank_eq_residueCount_sub (μ : YoungDiagram) :
    bgRank μ = (μ.residueCount 2 0 : ℤ) - (μ.residueCount 2 1 : ℤ) := by
  rw [← sum_cells_neg_one_pow_add_eq_bgRank, YoungDiagram.residueCount_def,
    YoungDiagram.residueCount_def, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl fun ⟨r, j⟩ _ ↦ cellResidue_two_sign r j).symm

/-- `bgRank` agrees with the $0$-th cyclic $2$-residue difference `YoungDiagram.residueDiff 2 0`. -/
theorem bgRank_eq_residueDiff (μ : YoungDiagram) : bgRank μ = μ.residueDiff 2 0 :=
  (bgRank_eq_residueCount_sub μ).trans (μ.residueDiff_of_add_one_lt (by decide : 0 + 1 < 2)).symm

/-- Subtracting $\mathrm{BG}(\mu)$ from $|\mu|$ equals twice the count of $1$-residue cells:
$|\mu| - \mathrm{BG}(\mu) = 2 r_1(\mu, 2)$. -/
theorem card_sub_bgRank_eq_two_mul_residueCount (μ : YoungDiagram) :
    (μ.card : ℤ) - bgRank μ = 2 * (μ.residueCount 2 1 : ℤ) := by
  have hsum := μ.sum_residueCount_eq_card (by decide : 0 < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  rw [← hsum, bgRank_eq_residueCount_sub]
  push_cast
  ring

/-- Adding $\mathrm{BG}(\mu)$ to $|\mu|$ equals twice the count of $0$-residue cells:
$|\mu| + \mathrm{BG}(\mu) = 2 r_0(\mu, 2)$. -/
theorem card_add_bgRank_eq_two_mul_residueCount (μ : YoungDiagram) :
    (μ.card : ℤ) + bgRank μ = 2 * (μ.residueCount 2 0 : ℤ) := by
  have hsum := μ.sum_residueCount_eq_card (by decide : 0 < 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  rw [← hsum, bgRank_eq_residueCount_sub]
  push_cast
  ring

/-- For every Young diagram `μ`, $|\mu| - \mathrm{BG}(\mu)$ is an even integer. -/
theorem even_card_sub_bgRank (μ : YoungDiagram) : Even ((μ.card : ℤ) - bgRank μ) :=
  ⟨μ.residueCount 2 1, by rw [card_sub_bgRank_eq_two_mul_residueCount]; ring⟩

/-- For every partition `p : n.Partition`, $n - \mathrm{BG}(p)$ is an even integer. -/
theorem even_sub_partitionBgRank {n : ℕ} (p : n.Partition) :
    Even ((n : ℤ) - partitionBgRank p) := by
  have hcard : ((YoungDiagram.ofPartition p).card : ℤ) = (n : ℤ) := by
    exact_mod_cast YoungDiagram.card_ofPartition p
  rw [partitionBgRank_def, ← hcard]
  exact even_card_sub_bgRank (YoungDiagram.ofPartition p)

/-- Diagram transposition preserves BG-rank: $\mathrm{BG}(\mu') = \mathrm{BG}(\mu)$. -/
@[simp, grind =]
theorem bgRank_transpose (μ : YoungDiagram) : bgRank μ.transpose = bgRank μ := by
  rw [bgRank_eq_residueCount_sub, bgRank_eq_residueCount_sub,
    μ.residueCount_transpose_zero (by decide : 0 < 2),
    μ.residueCount_transpose (by decide : 1 < 2)]

/-- Partition conjugation preserves BG-rank: $\mathrm{BG}(p') = \mathrm{BG}(p)$. -/
@[simp, grind =]
theorem partitionBgRank_conjugate {n : ℕ} (p : n.Partition) :
    partitionBgRank p.conjugate = partitionBgRank p := by
  rw [partitionBgRank_def, partitionBgRank_def, YoungDiagram.ofPartition_conjugate,
    bgRank_transpose]

/-- The number of odd-indexed odd parts of `μ` is at most $\lceil \mu'_0 / 2 \rceil$. -/
theorem oddIndexedOddCount_le (μ : YoungDiagram) :
    oddIndexedOddCount μ ≤ (μ.colLen 0 + 1) / 2 := by
  rw [oddIndexedOddCount_def]
  have hinj : Set.InjOn (fun r : ℕ ↦ r / 2)
      ((Finset.range (μ.colLen 0)).filter fun r ↦ Even r ∧ Odd (μ.rowLen r)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    rcases (Finset.mem_filter.mp hr₁).2.1 with ⟨q₁, rfl⟩
    rcases (Finset.mem_filter.mp hr₂).2.1 with ⟨q₂, rfl⟩
    omega
  refine (Finset.card_le_card_of_injOn (fun r : ℕ ↦ r / 2) ?_ hinj).trans_eq (Finset.card_range _)
  intro r hr
  rcases Finset.mem_filter.mp hr with ⟨hr_lt, ⟨q, rfl⟩, _⟩
  simp only [Finset.mem_coe, Finset.mem_range] at hr_lt ⊢
  omega

/-- The number of even-indexed odd parts of `μ` is at most $\lfloor \mu'_0 / 2 \rfloor$. -/
theorem evenIndexedOddCount_le (μ : YoungDiagram) :
    evenIndexedOddCount μ ≤ μ.colLen 0 / 2 := by
  rw [evenIndexedOddCount_def]
  have hinj : Set.InjOn (fun r : ℕ ↦ r / 2)
      ((Finset.range (μ.colLen 0)).filter fun r ↦ Odd r ∧ Odd (μ.rowLen r)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    rcases (Finset.mem_filter.mp hr₁).2.1 with ⟨q₁, rfl⟩
    rcases (Finset.mem_filter.mp hr₂).2.1 with ⟨q₂, rfl⟩
    omega
  refine (Finset.card_le_card_of_injOn (fun r : ℕ ↦ r / 2) ?_ hinj).trans_eq (Finset.card_range _)
  intro r hr
  rcases Finset.mem_filter.mp hr with ⟨hr_lt, ⟨q, rfl⟩, _⟩
  simp only [Finset.mem_coe, Finset.mem_range] at hr_lt ⊢
  omega

/-- Sharp row-count bounds on $-\mathrm{BG}(\mu)$ in terms of the number of rows `μ.colLen 0`:
$-\lfloor (\mu'_0 + 1) / 2 \rfloor \le -\mathrm{BG}(\mu) \le \lfloor \mu'_0 / 2 \rfloor$. -/
theorem neg_bgRank_bounds (μ : YoungDiagram) :
    -(((μ.colLen 0 + 1) / 2 : ℕ) : ℤ) ≤ -bgRank μ ∧
      -bgRank μ ≤ ((μ.colLen 0 / 2 : ℕ) : ℤ) := by
  have hodd := oddIndexedOddCount_le μ
  have heven := evenIndexedOddCount_le μ
  rw [bgRank_def]
  omega

/-- Concrete Young diagram benchmark for the partition $\pi = (10, 7, 4, 2)$. -/
def fig1Diagram : YoungDiagram :=
  YoungDiagram.ofRowLens [10, 7, 4, 2] (by decide)

/-- The row lengths of `fig1Diagram` are `[10, 7, 4, 2]`. -/
@[simp, grind =]
theorem fig1Diagram_rowLens : fig1Diagram.rowLens = [10, 7, 4, 2] :=
  YoungDiagram.rowLens_ofRowLens_eq_self (by decide)

/-- The $2$-residue Ferrers diagram of `(10, 7, 4, 2)` contains $11$ cells of residue $0$. -/
theorem fig1Diagram_residueCount_zero : fig1Diagram.residueCount 2 0 = 11 := by
  have hcol : fig1Diagram.colLen 0 ≤ 4 := by
    rw [← YoungDiagram.length_rowLens, fig1Diagram_rowLens]
    decide
  rw [YoungDiagram.residueCount_def, YoungDiagram.card_filter_cells fig1Diagram _ hcol,
    ← Fin.sum_univ_eq_sum_range]
  have hrow : ∀ i : Fin 4, fig1Diagram.rowLen i.1 = ([10, 7, 4, 2] : List ℕ)[i.1] := fun i ↦
    YoungDiagram.rowLen_ofRowLens (w := [10, 7, 4, 2]) (hw := by decide) ⟨i.1, i.2⟩
  have hsum : (∑ i : Fin 4,
      ((Finset.range (fig1Diagram.rowLen i.1)).filter
        fun j ↦ YoungDiagram.cellResidue 2 (i.1, j) = 0).card) =
      ∑ i : Fin 4, ((Finset.range (([10, 7, 4, 2] : List ℕ)[i.1])).filter
        fun (j : ℕ) ↦ (((j : ℤ) - (i.1 : ℤ)) % 2).toNat = 0).card :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hrow i]
      congr 1
      refine Finset.filter_congr fun j _ ↦ ?_
      rw [YoungDiagram.cellResidue_def]
      dsimp only
      push_cast
      rfl
  rw [hsum]
  decide

/-- The $2$-residue Ferrers diagram of `(10, 7, 4, 2)` contains $12$ cells of residue $1$. -/
theorem fig1Diagram_residueCount_one : fig1Diagram.residueCount 2 1 = 12 := by
  have hcol : fig1Diagram.colLen 0 ≤ 4 := by
    rw [← YoungDiagram.length_rowLens, fig1Diagram_rowLens]
    decide
  rw [YoungDiagram.residueCount_def, YoungDiagram.card_filter_cells fig1Diagram _ hcol,
    ← Fin.sum_univ_eq_sum_range]
  have hrow : ∀ i : Fin 4, fig1Diagram.rowLen i.1 = ([10, 7, 4, 2] : List ℕ)[i.1] := fun i ↦
    YoungDiagram.rowLen_ofRowLens (w := [10, 7, 4, 2]) (hw := by decide) ⟨i.1, i.2⟩
  have hsum : (∑ i : Fin 4,
      ((Finset.range (fig1Diagram.rowLen i.1)).filter
        fun j ↦ YoungDiagram.cellResidue 2 (i.1, j) = 1).card) =
      ∑ i : Fin 4, ((Finset.range (([10, 7, 4, 2] : List ℕ)[i.1])).filter
        fun (j : ℕ) ↦ (((j : ℤ) - (i.1 : ℤ)) % 2).toNat = 1).card :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hrow i]
      congr 1
      refine Finset.filter_congr fun j _ ↦ ?_
      rw [YoungDiagram.cellResidue_def]
      dsimp only
      push_cast
      rfl
  rw [hsum]
  decide

/-- The BG-rank of `(10, 7, 4, 2)` equals $11 - 12 = -1$. -/
theorem bgRank_fig1Diagram : bgRank fig1Diagram = -1 := by
  rw [bgRank_eq_residueCount_sub, fig1Diagram_residueCount_zero, fig1Diagram_residueCount_one]
  norm_num

/-! ### Section 2: Triangular numbers, alternating staircase sums, and $k \leftrightarrow m$ -/

/-- For every integer $n \in \mathbb{Z}$, the triangular quotient $n(n + 1) / 2$ is non-negative. -/
theorem nonneg_mul_add_one_ediv_two (n : ℤ) : 0 ≤ n * (n + 1) / 2 := by
  have hprod : 0 ≤ n * (n + 1) := by
    rcases le_or_gt 0 n with hn | hn
    · exact mul_nonneg hn (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact Int.ediv_nonneg hprod (by omega)

/-- The $n$-th **generalized triangular number** $T_n = n(n + 1) / 2 \in \mathbb{N}$ for
$n \in \mathbb{Z}$. -/
def triangularNum (n : ℤ) : ℕ :=
  (n * (n + 1) / 2).toNat

/-- Definitional formula for `triangularNum`. -/
theorem triangularNum_def (n : ℤ) : triangularNum n = (n * (n + 1) / 2).toNat :=
  rfl

/-- Casting `triangularNum n` to $\mathbb{Z}$ recovers $n(n + 1) / 2$. -/
@[simp, grind =]
theorem intCast_triangularNum (n : ℤ) : (triangularNum n : ℤ) = n * (n + 1) / 2 :=
  Int.toNat_of_nonneg (nonneg_mul_add_one_ediv_two n)

/-- For $m : \mathbb{N}$, `triangularNum (m : ℤ)` agrees with natural-number division
$m(m + 1) / 2$. -/
theorem triangularNum_natCast (m : ℕ) : triangularNum (m : ℤ) = m * (m + 1) / 2 := by
  apply Int.ofNat_inj.mp
  rw [intCast_triangularNum]
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (q + q) * (q + q + 1) = 2 * (q * (2 * q + 1)) := by ring
    have h2 : ((q + q : ℕ) : ℤ) * (((q + q : ℕ) : ℤ) + 1) =
        2 * ((q : ℤ) * (2 * (q : ℤ) + 1)) := by
      push_cast
      ring
    rw [h1, h2, Nat.mul_div_right _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
    push_cast
    ring
  · have h1 : (2 * q + 1) * (2 * q + 1 + 1) = 2 * ((2 * q + 1) * (q + 1)) := by ring
    have h2 : ((2 * q + 1 : ℕ) : ℤ) * (((2 * q + 1 : ℕ) : ℤ) + 1) =
        2 * ((2 * (q : ℤ) + 1) * ((q : ℤ) + 1)) := by
      push_cast
      ring
    rw [h1, h2, Nat.mul_div_right _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
    push_cast
    ring

/-- Reflection symmetry $T_{-n - 1} = T_n$ of integer triangular numbers. -/
theorem triangularNum_neg_sub_one (n : ℤ) : triangularNum (-n - 1) = triangularNum n := by
  rw [triangularNum_def, triangularNum_def]
  congr 2
  ring

/-- The set $\mathcal{T} = \{n(n + 1) / 2 : n \in \mathbb{Z}\} \subseteq \mathbb{N}$ of triangular
numbers. -/
def triangularSet : Set ℕ :=
  Set.range triangularNum

/-- Definitional formula for `triangularSet`. -/
theorem triangularSet_def : triangularSet = Set.range triangularNum :=
  rfl

/-- Integer-indexed and natural-indexed triangular sets coincide:
$\{T_n : n \in \mathbb{Z}\} = \{m(m + 1) / 2 : m \in \mathbb{N}\}$. -/
theorem triangularSet_eq_natRange :
    triangularSet = {t : ℕ | ∃ m : ℕ, t = m * (m + 1) / 2} := by
  ext t
  simp only [triangularSet_def, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, rfl⟩
    rcases le_or_gt 0 n with hn | hn
    · have h1 := triangularNum_natCast n.toNat
      rw [Int.toNat_of_nonneg hn] at h1
      exact ⟨n.toNat, h1⟩
    · have h2 := triangularNum_natCast (-n - 1).toNat
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -n - 1), triangularNum_neg_sub_one] at h2
      exact ⟨(-n - 1).toNat, h2⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(m : ℤ), triangularNum_natCast m⟩

/-- Membership characterization for `triangularSet`. -/
@[simp, grind =]
theorem mem_triangularSet_iff {t : ℕ} :
    t ∈ triangularSet ↔ ∃ m : ℕ, t = m * (m + 1) / 2 := by
  rw [triangularSet_eq_natRange]
  rfl

/-- The natural triangular number sequence $m \mapsto m(m + 1) / 2$ is strictly increasing on
$\mathbb{N}$. -/
theorem strictMono_natTriangular : StrictMono (fun m : ℕ ↦ m * (m + 1) / 2) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hstep : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
    have hrew : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (by omega)]
  omega

/-- The natural triangular number map $m \mapsto m(m + 1) / 2$ is injective on $\mathbb{N}$. -/
theorem injective_natTriangular : Function.Injective (fun m : ℕ ↦ m * (m + 1) / 2) :=
  strictMono_natTriangular.injective

/-- The **alternating staircase sum** $\sum_{i=1}^{m} (-1)^i i = -1 + 2 - 3 + \dots + (-1)^m m$ for
$m \in \mathbb{N}$. -/
def altStaircaseSum (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, (-1) ^ (j + 1) * ((j + 1 : ℕ) : ℤ)

/-- Definitional formula for `altStaircaseSum`. -/
theorem altStaircaseSum_def (m : ℕ) :
    altStaircaseSum m = ∑ j ∈ Finset.range m, (-1) ^ (j + 1) * ((j + 1 : ℕ) : ℤ) :=
  rfl

/-- The empty alternating staircase sum vanishes. -/
@[simp, grind =]
theorem altStaircaseSum_zero : altStaircaseSum 0 = 0 := by
  simp [altStaircaseSum_def]

/-- Step recurrence for `altStaircaseSum`. -/
theorem altStaircaseSum_succ (m : ℕ) :
    altStaircaseSum (m + 1) = altStaircaseSum m + (-1) ^ (m + 1) * ((m + 1 : ℕ) : ℤ) := by
  rw [altStaircaseSum_def, Finset.sum_range_succ, ← altStaircaseSum_def]

/-- Closed-form evaluation of `altStaircaseSum`:
$\sum_{i=1}^{m} (-1)^i i = (-1)^m \lfloor (m + 1) / 2 \rfloor$. -/
theorem altStaircaseSum_eq (m : ℕ) :
    altStaircaseSum m = (-1) ^ m * (((m + 1) / 2 : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [altStaircaseSum_succ, ih]
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h1 : (q + q + 1) / 2 = q := by omega
      have h2 : (q + q + 1 + 1) / 2 = q + 1 := by omega
      have hp0 : (-1 : ℤ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
      have hp1 : (-1 : ℤ) ^ (q + q + 1) = -1 := by rw [pow_succ, hp0]; ring
      rw [h1, h2, hp0, hp1]; push_cast; ring
    · have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have h2 : (2 * q + 1 + 1 + 1) / 2 = q + 1 := by omega
      have hp0 : (-1 : ℤ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      have hp1 : (-1 : ℤ) ^ (2 * q + 1 + 1) = 1 := by rw [pow_succ, hp0]; ring
      rw [h1, h2, hp0, hp1]; push_cast; ring

/-- Negated closed-form evaluation $1 - 2 + 3 - \dots + (-1)^{m+1} m = (-1)^{m+1} \lceil m/2 \rceil$
matching the prefix alternating sum identity for BG-rank. -/
theorem neg_altStaircaseSum_eq (m : ℕ) :
    -altStaircaseSum m = (-1) ^ (m + 1) * (((m + 1) / 2 : ℕ) : ℤ) := by
  rw [altStaircaseSum_eq, pow_succ]; ring

/-- The **BG-triangular prefix length** $a(k) \in \mathbb{N}$ associated to BG-rank
$k \in \mathbb{Z}$, equal to $-2k$ for $k \le 0$ and $2k - 1$ for $k > 0$. -/
def bgTriangularIndex (k : ℤ) : ℕ :=
  if k ≤ 0 then (-2 * k).toNat else (2 * k - 1).toNat

/-- Definitional formula for `bgTriangularIndex`. -/
theorem bgTriangularIndex_def (k : ℤ) :
    bgTriangularIndex k = if k ≤ 0 then (-2 * k).toNat else (2 * k - 1).toNat := rfl

/-- At $k = 0$, `bgTriangularIndex 0 = 0`. -/
@[simp, grind =]
theorem bgTriangularIndex_zero : bgTriangularIndex 0 = 0 := by simp [bgTriangularIndex_def]

/-- For $k \le 0$, casting `bgTriangularIndex k` to $\mathbb{Z}$ gives $-2k$. -/
theorem intCast_bgTriangularIndex_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    (bgTriangularIndex k : ℤ) = -2 * k := by
  rw [bgTriangularIndex_def, ite_eq_left hk]; exact Int.toNat_of_nonneg (by omega)

/-- For $0 < k$, casting `bgTriangularIndex k` to $\mathbb{Z}$ gives $2k - 1$. -/
theorem intCast_bgTriangularIndex_of_pos {k : ℤ} (hk : 0 < k) :
    (bgTriangularIndex k : ℤ) = 2 * k - 1 := by
  rw [bgTriangularIndex_def, ite_eq_right (not_le.mpr hk)]; exact Int.toNat_of_nonneg (by omega)

/-- The alternating staircase sum of length `bgTriangularIndex k` equals $-k$. -/
@[simp, grind =]
theorem altStaircaseSum_bgTriangularIndex (k : ℤ) :
    altStaircaseSum (bgTriangularIndex k) = -k := by
  by_cases hk : k ≤ 0
  · set u := (-k).toNat
    have hu : (u : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hidx : bgTriangularIndex k = 2 * u :=
      Int.ofNat_inj.mp (by rw [intCast_bgTriangularIndex_of_nonpos hk]; push_cast; linarith)
    rw [hidx, altStaircaseSum_eq]
    have hdiv : (2 * u + 1) / 2 = u := by omega
    have hpow : (-1 : ℤ) ^ (2 * u) = 1 := by rw [pow_mul]; norm_num
    rw [hdiv, hpow, one_mul, hu]
  · push Not at hk
    set u := (k - 1).toNat
    have hu : (u : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hidx : bgTriangularIndex k = 2 * u + 1 :=
      Int.ofNat_inj.mp (by rw [intCast_bgTriangularIndex_of_pos hk]; push_cast; linarith)
    rw [hidx, altStaircaseSum_eq]
    have hdiv : (2 * u + 1 + 1) / 2 = u + 1 := by omega
    have hpow : (-1 : ℤ) ^ (2 * u + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hdiv, hpow]; push_cast; linarith

/-- Recovering the prefix length $m \in \mathbb{N}$ from its negated alternating staircase sum:
`bgTriangularIndex (-altStaircaseSum m) = m`. -/
@[simp, grind =]
theorem bgTriangularIndex_neg_altStaircaseSum (m : ℕ) :
    bgTriangularIndex (-altStaircaseSum m) = m := by
  rw [altStaircaseSum_eq]
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hdiv : (q + q + 1) / 2 = q := by omega
    have hpow : (-1 : ℤ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hdiv, hpow, one_mul, bgTriangularIndex_def, ite_eq_left (by omega : -(q : ℤ) ≤ 0)]
    omega
  · have hdiv : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have hpow : (-1 : ℤ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hdiv, hpow, neg_one_mul, neg_neg, bgTriangularIndex_def,
      ite_eq_right (by omega : ¬ ((q + 1 : ℕ) : ℤ) ≤ 0)]
    omega

/-- Explicit equivalence $\mathbb{Z} \simeq \mathbb{N}$ pairing BG-rank $k \in \mathbb{Z}$ with the
staircase prefix length $m = \mathrm{bgTriangularIndex}(k) \in \mathbb{N}$. -/
def bgTriangularIndexEquiv : ℤ ≃ ℕ where
  toFun := bgTriangularIndex
  invFun m := -altStaircaseSum m
  left_inv k := by
    dsimp only
    rw [altStaircaseSum_bgTriangularIndex, neg_neg]
  right_inv := bgTriangularIndex_neg_altStaircaseSum

/-- Forward evaluation of `bgTriangularIndexEquiv`. -/
@[simp, grind =]
theorem bgTriangularIndexEquiv_apply (k : ℤ) :
    bgTriangularIndexEquiv k = bgTriangularIndex k :=
  rfl

/-- Inverse evaluation of `bgTriangularIndexEquiv`. -/
@[simp, grind =]
theorem bgTriangularIndexEquiv_symm_apply (m : ℕ) :
    bgTriangularIndexEquiv.symm m = -altStaircaseSum m :=
  rfl

/-- Two-sided inequality characterization of `bgTriangularIndex k ≤ r`:
`bgTriangularIndex k ≤ r` iff $-\lfloor (r + 1) / 2 \rfloor \le -k \le \lfloor r / 2 \rfloor$. -/
theorem bgTriangularIndex_le_iff {r : ℕ} {k : ℤ} :
    bgTriangularIndex k ≤ r ↔
      -(((r + 1) / 2 : ℕ) : ℤ) ≤ -k ∧ -k ≤ ((r / 2 : ℕ) : ℤ) := by
  rw [bgTriangularIndex_def]
  split_ifs with hk <;> omega

/-- For every Young diagram `μ`, `bgTriangularIndex (bgRank μ)` never exceeds its row count
`μ.colLen 0`. -/
theorem bgTriangularIndex_bgRank_le_colLen_zero (μ : YoungDiagram) :
    bgTriangularIndex (bgRank μ) ≤ μ.colLen 0 :=
  bgTriangularIndex_le_iff.mpr (neg_bgRank_bounds μ)

/-- For every integer $k \in \mathbb{Z}$, $2 k^2 - k \ge 0$. -/
theorem nonneg_two_mul_sq_sub (k : ℤ) : 0 ≤ 2 * k ^ 2 - k := by
  rcases le_or_gt k 0 with hk | hk
  · have hsq : 0 ≤ k ^ 2 := sq_nonneg k
    linarith
  · nlinarith

/-- The triangular number indexed by `bgTriangularIndex k` equals $2 k^2 - k$ in $\mathbb{Z}$. -/
theorem intCast_triangularNum_bgTriangularIndex (k : ℤ) :
    (triangularNum (bgTriangularIndex k : ℤ) : ℤ) = 2 * k ^ 2 - k := by
  rw [intCast_triangularNum]
  by_cases hk : k ≤ 0
  · rw [intCast_bgTriangularIndex_of_nonpos hk]
    have hmul : -2 * k * (-2 * k + 1) = 2 * (2 * k ^ 2 - k) := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by omega)]
  · push Not at hk
    rw [intCast_bgTriangularIndex_of_pos hk]
    have hmul : (2 * k - 1) * (2 * k - 1 + 1) = 2 * (2 * k ^ 2 - k) := by ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by omega)]

/-- Natural-number form of `intCast_triangularNum_bgTriangularIndex`. -/
theorem triangularNum_bgTriangularIndex (k : ℤ) :
    triangularNum (bgTriangularIndex k : ℤ) = (2 * k ^ 2 - k).toNat := by
  apply Int.ofNat_inj.mp
  rw [intCast_triangularNum_bgTriangularIndex, Int.toNat_of_nonneg (nonneg_two_mul_sq_sub k)]

/-- The integer quadratic shift $k \mapsto 2 k^2 - k$ is injective on $\mathbb{Z}$ (distinct
integers never share the same triangular weight $2 k^2 - k$). -/
theorem injective_two_mul_sq_sub : Function.Injective (fun k : ℤ ↦ 2 * k ^ 2 - k) := by
  intro k₁ k₂ h
  dsimp only at h
  have hfac : (k₁ - k₂) * (2 * (k₁ + k₂) - 1) = (2 * k₁ ^ 2 - k₁) - (2 * k₂ ^ 2 - k₂) := by ring
  rw [h, sub_self] at hfac
  rcases mul_eq_zero.mp hfac with h0 | hodd <;> omega

/-! ### Section 3: Shifted Young diagram column-length sequences and alternating column sums -/

private theorem rowLens_nodup_iff_isStrictPartition (μ : YoungDiagram) :
    μ.rowLens.Nodup ↔ μ.IsStrictPartition := by
  rw [YoungDiagram.isStrictPartition_iff_strictAntiOn]
  constructor
  · intro hnodup i hi j hj hij
    have hi' : i < μ.rowLens.length := by rwa [YoungDiagram.length_rowLens]
    have hj' : j < μ.rowLens.length := by rwa [YoungDiagram.length_rowLens]
    have hle : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j hij.le
    refine lt_of_le_of_ne hle fun heq ↦ hij.ne ?_
    have hget : μ.rowLens[i] = μ.rowLens[j] := by
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens, heq.symm]
    exact (hnodup.getElem_inj_iff (i := i) (j := j)).mp hget
  · intro hstrict
    rw [YoungDiagram.rowLens, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    exact hstrict.injOn (List.mem_range.mp hi) (List.mem_range.mp hj) heq

/-- `YoungDiagram.ofPartition p` is a strict partition iff `p ∈ Nat.Partition.distincts n`. -/
theorem isStrictPartition_ofPartition_iff {n : ℕ} {p : n.Partition} :
    (YoungDiagram.ofPartition p).IsStrictPartition ↔ p ∈ Nat.Partition.distincts n := by
  rw [← rowLens_nodup_iff_isStrictPartition, YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Multiset.coe_nodup, Multiset.sort_eq]

/-- Equivalence between strict partitions of `n` (`p ∈ n.Partition.distincts n`) and shifted Young
diagrams of size `n`. -/
def strictPartitionEquivShiftedOfCard (n : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.distincts n} ≃
      {S : ShiftedYoungDiagram // S.card = n} where
  toFun p :=
    ⟨ShiftedYoungDiagram.equivStrictPartition.symm
        ⟨YoungDiagram.ofPartition p.1, isStrictPartition_ofPartition_iff.mpr p.2⟩,
      by
        rw [ShiftedYoungDiagram.card_eq_shape_card,
          ShiftedYoungDiagram.equivStrictPartition_symm_shape, YoungDiagram.card_ofPartition]⟩
  invFun S :=
    ⟨S.1.shape.toPartition (by rw [← ShiftedYoungDiagram.card_eq_shape_card]; exact S.2),
      by
        rw [← isStrictPartition_ofPartition_iff, YoungDiagram.ofPartition_toPartition]
        exact S.1.isStrictPartition⟩
  left_inv p := by
    apply Subtype.ext; dsimp only
    have hshape : (ShiftedYoungDiagram.equivStrictPartition.symm
        ⟨YoungDiagram.ofPartition p.1, isStrictPartition_ofPartition_iff.mpr p.2⟩).shape =
        YoungDiagram.ofPartition p.1 :=
      ShiftedYoungDiagram.equivStrictPartition_symm_shape _
    apply YoungDiagram.ofPartition_injective
    rw [YoungDiagram.ofPartition_toPartition, hshape]
  right_inv S := by
    apply Subtype.ext; apply ShiftedYoungDiagram.ext; dsimp only
    rw [ShiftedYoungDiagram.equivStrictPartition_symm_shape]
    exact YoungDiagram.ofPartition_toPartition _

/-- Equivalence between strict partitions of `n` (`p ∈ Nat.Partition.distincts n`) with largest
part at most `M` and shifted Young diagrams of size `n` with top row length at most `M`. -/
def strictPartitionEquivShifted (n M : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ p.largestPart ≤ M} ≃
      {S : ShiftedYoungDiagram // S.card = n ∧ S.rowLen 0 ≤ M} where
  toFun p :=
    ⟨ShiftedYoungDiagram.equivStrictPartition.symm
        ⟨YoungDiagram.ofPartition p.1, isStrictPartition_ofPartition_iff.mpr p.2.1⟩,
      by
        rw [ShiftedYoungDiagram.card_eq_shape_card, ShiftedYoungDiagram.rowLen_def,
          ShiftedYoungDiagram.equivStrictPartition_symm_shape, YoungDiagram.card_ofPartition,
          ← Nat.Partition.largestPart_eq_rowLen_zero]
        exact ⟨rfl, p.2.2⟩⟩
  invFun S :=
    ⟨S.1.shape.toPartition (by rw [← ShiftedYoungDiagram.card_eq_shape_card]; exact S.2.1),
      ⟨by rw [← isStrictPartition_ofPartition_iff, YoungDiagram.ofPartition_toPartition]
          exact S.1.isStrictPartition,
       by rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition,
            ← ShiftedYoungDiagram.rowLen_def]
          exact S.2.2⟩⟩
  left_inv p := by
    apply Subtype.ext; dsimp only
    have hshape : (ShiftedYoungDiagram.equivStrictPartition.symm
        ⟨YoungDiagram.ofPartition p.1, isStrictPartition_ofPartition_iff.mpr p.2.1⟩).shape =
        YoungDiagram.ofPartition p.1 :=
      ShiftedYoungDiagram.equivStrictPartition_symm_shape _
    apply YoungDiagram.ofPartition_injective
    rw [YoungDiagram.ofPartition_toPartition, hshape]
  right_inv S := by
    apply Subtype.ext; apply ShiftedYoungDiagram.ext; dsimp only
    rw [ShiftedYoungDiagram.equivStrictPartition_symm_shape]
    exact YoungDiagram.ofPartition_toPartition _

/-- Underlying Young diagram of `strictPartitionEquivShifted n M p`. -/
@[simp, grind =]
theorem strictPartitionEquivShifted_shape {n M : ℕ}
    (p : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ p.largestPart ≤ M}) :
    (strictPartitionEquivShifted n M p).1.shape = YoungDiagram.ofPartition p.1 :=
  ShiftedYoungDiagram.equivStrictPartition_symm_shape _

/-- Top row length of `strictPartitionEquivShifted n M p` equals `p.1.largestPart`. -/
@[simp, grind =]
theorem strictPartitionEquivShifted_rowLen_zero {n M : ℕ}
    (p : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ p.largestPart ≤ M}) :
    (strictPartitionEquivShifted n M p).1.rowLen 0 = p.1.largestPart := by
  rw [ShiftedYoungDiagram.rowLen_def, strictPartitionEquivShifted_shape,
    Nat.Partition.largestPart_eq_rowLen_zero]

/-- Row count of `strictPartitionEquivShifted n M p` equals `p.1.parts.card`. -/
@[simp, grind =]
theorem strictPartitionEquivShifted_numRows {n M : ℕ}
    (p : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ p.largestPart ≤ M}) :
    (strictPartitionEquivShifted n M p).1.numRows = p.1.parts.card := by
  rw [ShiftedYoungDiagram.numRows_def, strictPartitionEquivShifted_shape,
    YoungDiagram.colLen_zero_ofPartition]

/-- BG-rank of the underlying shape of `strictPartitionEquivShifted n M p` equals
`partitionBgRank p.1`. -/
theorem bgRank_strictPartitionEquivShifted {n M : ℕ}
    (p : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ p.largestPart ≤ M}) :
    bgRank (strictPartitionEquivShifted n M p).1.shape = partitionBgRank p.1 := by
  rw [strictPartitionEquivShifted_shape, partitionBgRank_def]

/-- Inverse of `strictPartitionEquivShifted` recovers `S.1.shape` under
`YoungDiagram.ofPartition`. -/
@[simp, grind =]
theorem ofPartition_strictPartitionEquivShifted_symm {n M : ℕ}
    (S : {S : ShiftedYoungDiagram // S.card = n ∧ S.rowLen 0 ≤ M}) :
    YoungDiagram.ofPartition ((strictPartitionEquivShifted n M).symm S).1 = S.1.shape := by
  dsimp only [strictPartitionEquivShifted, Equiv.coe_fn_symm_mk]
  exact YoungDiagram.ofPartition_toPartition _

/-- Inverse of `strictPartitionEquivShifted` preserves BG-rank. -/
@[simp, grind =]
theorem partitionBgRank_strictPartitionEquivShifted_symm {n M : ℕ}
    (S : {S : ShiftedYoungDiagram // S.card = n ∧ S.rowLen 0 ≤ M}) :
    partitionBgRank ((strictPartitionEquivShifted n M).symm S).1 = bgRank S.1.shape := by
  rw [partitionBgRank_def, ofPartition_strictPartitionEquivShifted_symm]

/-- Row-wise counting formula for column `j` of a shifted Young diagram `S`, facilitating direct
combinatorial evaluation on concrete strict partitions. -/
theorem colLen_eq_card_filter_numRows (S : ShiftedYoungDiagram) (j : ℕ) :
    S.colLen j =
      ((Finset.range S.numRows).filter fun i ↦ i ≤ j ∧ j < i + S.rowLen i).card := by
  have hset : ((Finset.range S.numRows).filter fun i ↦ i ≤ j ∧ j < i + S.rowLen i) =
      Finset.range (S.colLen j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, ← ShiftedYoungDiagram.mem_iff_lt_add_rowLen,
      ← ShiftedYoungDiagram.mem_iff_lt_colLen]
    refine ⟨And.right, fun hmem ↦ ⟨?_, hmem⟩⟩
    exact ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp
      (S.up_left_mem le_rfl le_rfl (ShiftedYoungDiagram.mem_iff.mp hmem).1 hmem)
  rw [hset, Finset.card_range]

/-- Every shifted Young diagram satisfies `S.numRows ≤ S.rowLen 0`. -/
theorem numRows_le_rowLen_zero (S : ShiftedYoungDiagram) : S.numRows ≤ S.rowLen 0 := by
  rw [ShiftedYoungDiagram.numRows_def, ShiftedYoungDiagram.rowLen_def]
  exact S.isStrictPartition.colLen_zero_le_rowLen_zero

/-- `S.numRows = 0` if and only if `S = ⊥`. -/
@[simp, grind =]
theorem numRows_eq_zero_iff (S : ShiftedYoungDiagram) : S.numRows = 0 ↔ S = ⊥ := by
  refine ⟨fun h0 ↦ ShiftedYoungDiagram.rowLen_injective (funext fun i ↦ ?_),
    fun h ↦ h ▸ ShiftedYoungDiagram.numRows_bot⟩
  rw [S.rowLen_eq_zero_of_numRows_le (by omega), ShiftedYoungDiagram.rowLen_bot]

/-- `S.rowLen 0 = 0` if and only if `S = ⊥`. -/
@[simp, grind =]
theorem rowLen_zero_eq_zero_iff (S : ShiftedYoungDiagram) : S.rowLen 0 = 0 ↔ S = ⊥ := by
  refine ⟨fun h0 ↦ (numRows_eq_zero_iff S).mp ?_, fun h ↦ h ▸ ShiftedYoungDiagram.rowLen_bot 0⟩
  have hle := numRows_le_rowLen_zero S
  omega

/-- `S.rowLen 0 = 0` if and only if `S.numRows = 0`. -/
theorem rowLen_zero_eq_zero_iff_numRows_eq_zero (S : ShiftedYoungDiagram) :
    S.rowLen 0 = 0 ↔ S.numRows = 0 := by
  rw [rowLen_zero_eq_zero_iff, numRows_eq_zero_iff]

/-- Column `j` of `S` is non-empty (`0 < S.colLen j`) if and only if `j < S.rowLen 0`. -/
theorem colLen_pos_iff_lt_rowLen_zero {S : ShiftedYoungDiagram} {j : ℕ} :
    0 < S.colLen j ↔ j < S.rowLen 0 := by
  rw [← ShiftedYoungDiagram.mem_iff_lt_colLen, ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
  omega

/-- Every column at or beyond `S.rowLen 0` has length $0$. -/
theorem colLen_eq_zero_of_rowLen_zero_le {S : ShiftedYoungDiagram} {j : ℕ} (hj : S.rowLen 0 ≤ j) :
    S.colLen j = 0 := by
  by_contra hne
  have hlt := colLen_pos_iff_lt_rowLen_zero.mp (Nat.pos_of_ne_zero hne)
  omega

/-- Strictly increasing staircase prefix of shifted column lengths: for `j < S.numRows`,
`S.colLen j = j + 1`. -/
theorem colLen_eq_succ_of_lt_numRows {S : ShiftedYoungDiagram} {j : ℕ} (hj : j < S.numRows) :
    S.colLen j = j + 1 := by
  apply le_antisymm (S.colLen_le_succ j)
  exact Nat.succ_le_of_lt (ShiftedYoungDiagram.mem_iff_lt_colLen.mp
    (ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mpr hj))

/-- Non-increasing tail of shifted column lengths: for `S.numRows - 1 ≤ i ≤ j`,
`S.colLen j ≤ S.colLen i`. -/
theorem colLen_anti_of_ge_pred_numRows {S : ShiftedYoungDiagram} {i j : ℕ}
    (hi : S.numRows - 1 ≤ i) (hij : i ≤ j) : S.colLen j ≤ S.colLen i := by
  rcases Nat.eq_zero_or_pos (S.colLen j) with h0 | hpos
  · omega
  · set r := S.colLen j - 1
    have hrj : (r, j) ∈ S := ShiftedYoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hr_lt : r < S.numRows :=
      ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp
        (S.up_left_mem le_rfl le_rfl (ShiftedYoungDiagram.mem_iff.mp hrj).1 hrj)
    have hri : (r, i) ∈ S := S.up_left_mem le_rfl (by omega : r ≤ i) hij hrj
    have := ShiftedYoungDiagram.mem_iff_lt_colLen.mp hri
    omega

/-- Combined positivity and non-increasing tail property on columns `S.numRows - 1 ≤ i ≤ j` with
`j < S.rowLen 0`. -/
theorem colLen_pos_and_anti_of_ge_pred_numRows {S : ShiftedYoungDiagram} {i j : ℕ}
    (hi : S.numRows - 1 ≤ i) (hij : i ≤ j) (hj : j < S.rowLen 0) :
    1 ≤ S.colLen j ∧ S.colLen j ≤ S.colLen i :=
  ⟨colLen_pos_iff_lt_rowLen_zero.mpr hj, colLen_anti_of_ge_pred_numRows hi hij⟩

/-- Summing column lengths of `S` over `Finset.range N` (for `S.rowLen 0 ≤ N`) recovers `S.card`. -/
theorem sum_colLen_eq_card (S : ShiftedYoungDiagram) {N : ℕ} (hN : S.rowLen 0 ≤ N) :
    ∑ j ∈ Finset.range N, S.colLen j = S.card := by
  rw [ShiftedYoungDiagram.card_def]
  have hmaps : ∀ c ∈ S.cells, c.2 ∈ Finset.range N := fun c hc ↦ by
    have hmem : (c.1, c.2) ∈ S := ShiftedYoungDiagram.mem_cells.mp hc
    have h0 : (0, c.2) ∈ S := S.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) le_rfl hmem
    have hlt : c.2 < S.rowLen 0 := by
      simpa using (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp h0).2
    exact Finset.mem_range.mpr (hlt.trans_le hN)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun j _ ↦ S.colLen_def j

/-- The **column-length sequence** $c(S) = [c_0, c_1, \dots, c_{\lambda_1 - 1}]$ of a shifted Young
diagram `S`, read from left to right across the `S.rowLen 0` non-empty columns. -/
def shiftedColSeq (S : ShiftedYoungDiagram) : List ℕ :=
  List.ofFn fun j : Fin (S.rowLen 0) ↦ S.colLen j.1

/-- Definitional formula for `shiftedColSeq`. -/
theorem shiftedColSeq_def (S : ShiftedYoungDiagram) :
    shiftedColSeq S = List.ofFn fun j : Fin (S.rowLen 0) ↦ S.colLen j.1 :=
  rfl

/-- The empty shifted Young diagram has empty column-length sequence `[]`. -/
@[simp, grind =]
theorem shiftedColSeq_bot : shiftedColSeq ⊥ = [] := by
  simp [shiftedColSeq_def]

/-- The length of `shiftedColSeq S` equals the largest part `S.rowLen 0`. -/
@[simp, grind =]
theorem length_shiftedColSeq (S : ShiftedYoungDiagram) :
    (shiftedColSeq S).length = S.rowLen 0 := by
  rw [shiftedColSeq_def, List.length_ofFn]

/-- Indexing into `shiftedColSeq S` at `j < (shiftedColSeq S).length` returns `S.colLen j`. -/
theorem getElem_shiftedColSeq (S : ShiftedYoungDiagram) (j : ℕ)
    (hj : j < (shiftedColSeq S).length) : (shiftedColSeq S)[j] = S.colLen j := by
  simp [shiftedColSeq_def]

/-- Totalized lookup `(shiftedColSeq S).getD j 0` equals `S.colLen j` for every `j : ℕ`. -/
@[grind =]
theorem getD_shiftedColSeq (S : ShiftedYoungDiagram) (j : ℕ) :
    (shiftedColSeq S).getD j 0 = S.colLen j := by
  by_cases hj : j < (shiftedColSeq S).length
  · rw [List.getD_eq_getElem _ _ hj, getElem_shiftedColSeq]
  · rw [List.getD_eq_default _ _ (not_lt.mp hj),
      colLen_eq_zero_of_rowLen_zero_le (by rw [← length_shiftedColSeq]; omega)]

/-- Simp-normal-form totalized lookup `(shiftedColSeq S)[j]?.getD 0 = S.colLen j`. -/
@[simp, grind =]
theorem getElem?_getD_shiftedColSeq (S : ShiftedYoungDiagram) (j : ℕ) :
    (shiftedColSeq S)[j]?.getD 0 = S.colLen j := by
  rw [← List.getD_eq_getElem?_getD, getD_shiftedColSeq]

/-- The entries of `shiftedColSeq S` sum to `S.card`. -/
@[simp, grind =]
theorem sum_shiftedColSeq (S : ShiftedYoungDiagram) : (shiftedColSeq S).sum = S.card := by
  rw [shiftedColSeq_def, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun j ↦ S.colLen j),
    sum_colLen_eq_card S le_rfl]

/-- Predicate characterizing valid column-length lists `c : List ℕ` of shifted Young diagrams with
exactly `r` rows: either `r = 0 ∧ c = []`, or `1 ≤ r ≤ c.length`, the first `r` entries form the
staircase `1, 2, …, r`, and from index `r - 1` onward the entries are positive and weakly
decreasing. -/
def IsValidShiftedColSeq (r : ℕ) (c : List ℕ) : Prop :=
  (r = 0 ∧ c = []) ∨
    (1 ≤ r ∧ r ≤ c.length ∧
      (∀ j < r, c.getD j 0 = j + 1) ∧
      (∀ i j : ℕ, r - 1 ≤ i → i ≤ j → j < c.length → 1 ≤ c.getD j 0 ∧ c.getD j 0 ≤ c.getD i 0))

/-- Definitional characterization of `IsValidShiftedColSeq`. -/
theorem isValidShiftedColSeq_iff {r : ℕ} {c : List ℕ} :
    IsValidShiftedColSeq r c ↔
      (r = 0 ∧ c = []) ∨
        (1 ≤ r ∧ r ≤ c.length ∧
          (∀ j < r, c.getD j 0 = j + 1) ∧
          (∀ i j : ℕ, r - 1 ≤ i → i ≤ j → j < c.length →
            1 ≤ c.getD j 0 ∧ c.getD j 0 ≤ c.getD i 0)) :=
  Iff.rfl

/-- Equivalent bounded-`getElem` formulation of `IsValidShiftedColSeq`. -/
theorem isValidShiftedColSeq_iff_getElem {r : ℕ} {c : List ℕ} :
    IsValidShiftedColSeq r c ↔
      (r = 0 ∧ c = []) ∨
        ∃ hr : r ≤ c.length, 1 ≤ r ∧
          (∀ (j : ℕ) (hj : j < r), c[j]'(lt_of_lt_of_le hj hr) = j + 1) ∧
          (∀ (i j : ℕ), r - 1 ≤ i → (hij : i ≤ j) → (hj : j < c.length) →
            1 ≤ c[j] ∧ c[j] ≤ c[i]'(lt_of_le_of_lt hij hj)) := by
  rw [isValidShiftedColSeq_iff]
  refine or_congr Iff.rfl ⟨fun ⟨hr1, hr, hpref, htail⟩ ↦ ⟨hr, hr1, ?_, ?_⟩,
    fun ⟨hr, hr1, hpref, htail⟩ ↦ ⟨hr1, hr, ?_, ?_⟩⟩
  · intro j hj
    rw [← List.getD_eq_getElem c 0 (lt_of_lt_of_le hj hr)]
    exact hpref j hj
  · intro i j hi hij hj
    rw [← List.getD_eq_getElem c 0 hj, ← List.getD_eq_getElem c 0 (lt_of_le_of_lt hij hj)]
    exact htail i j hi hij hj
  · intro j hj
    rw [List.getD_eq_getElem c 0 (lt_of_lt_of_le hj hr)]
    exact hpref j hj
  · intro i j hi hij hj
    rw [List.getD_eq_getElem c 0 hj, List.getD_eq_getElem c 0 (lt_of_le_of_lt hij hj)]
    exact htail i j hi hij hj

/-- Constructive decidability of `IsValidShiftedColSeq`. -/
instance instDecidableIsValidShiftedColSeq (r : ℕ) (c : List ℕ) :
    Decidable (IsValidShiftedColSeq r c) :=
  decidable_of_iff
    ((r = 0 ∧ c = []) ∨
      (1 ≤ r ∧ r ≤ c.length ∧
        (∀ j : Fin r, c.getD j.1 0 = j.1 + 1) ∧
        (∀ j : Fin c.length, ∀ i : Fin c.length, r - 1 ≤ i.1 → i.1 ≤ j.1 →
          1 ≤ c.getD j.1 0 ∧ c.getD j.1 0 ≤ c.getD i.1 0))) <| by
    rw [isValidShiftedColSeq_iff]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
    · exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.2⟩
    · constructor
      · intro h i j hi hij hj
        exact h ⟨j, hj⟩ ⟨i, lt_of_le_of_lt hij hj⟩ hi hij
      · intro h j i hi hij
        exact h i.1 j.1 hi hij j.2

/-- For every `S : ShiftedYoungDiagram`, `(S.numRows, shiftedColSeq S)` satisfies
`IsValidShiftedColSeq`. -/
theorem isValidShiftedColSeq_shiftedColSeq (S : ShiftedYoungDiagram) :
    IsValidShiftedColSeq S.numRows (shiftedColSeq S) := by
  rcases Nat.eq_zero_or_pos S.numRows with hr0 | hrpos
  · exact Or.inl ⟨hr0, by rw [(numRows_eq_zero_iff S).mp hr0, shiftedColSeq_bot]⟩
  · right
    refine ⟨hrpos, ?_, ?_, ?_⟩
    · rw [length_shiftedColSeq]
      exact numRows_le_rowLen_zero S
    · intro j hj
      rw [getD_shiftedColSeq, colLen_eq_succ_of_lt_numRows hj]
    · intro i j hi hij hj
      rw [length_shiftedColSeq] at hj
      rw [getD_shiftedColSeq, getD_shiftedColSeq]
      exact colLen_pos_and_anti_of_ge_pred_numRows hi hij hj

private theorem isValidShiftedColSeq_lt_getD_bounds {r : ℕ} {c : List ℕ}
    (hc : IsValidShiftedColSeq r c) {i j : ℕ} (hij : i < c.getD j 0) :
    1 ≤ r ∧ i < r ∧ i ≤ j ∧ j < c.length := by
  have hj_lt : j < c.length := by
    by_contra hge
    rw [List.getD_eq_default c 0 (not_lt.mp hge)] at hij
    omega
  rcases hc with ⟨_, rfl⟩ | ⟨hr1, _, hpref, htail⟩
  · simp at hj_lt
  · by_cases hjr : j < r
    · rw [hpref j hjr] at hij
      exact ⟨hr1, by omega, by omega, hj_lt⟩
    · have hle := (htail (r - 1) j le_rfl (by omega) hj_lt).2
      rw [hpref (r - 1) (by omega)] at hle
      exact ⟨hr1, by omega, by omega, hj_lt⟩

private theorem isLowerSet_unshiftedCellsOfColSeq {r : ℕ} {c : List ℕ}
    (hc : IsValidShiftedColSeq r c) :
    IsLowerSet
      ((((Finset.range r) ×ˢ (Finset.range c.length)).filter
        fun p : ℕ × ℕ ↦ p.1 < c.getD (p.1 + p.2) 0 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨i₂, k₂⟩ ⟨i₁, k₁⟩ ⟨hi : i₁ ≤ i₂, hk : k₁ ≤ k₂⟩ hmem
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
  rcases hmem with ⟨⟨hi₂_r, hk₂_len⟩, hi₂_lt⟩
  obtain ⟨hr1, _, _, hj₂_len⟩ := isValidShiftedColSeq_lt_getD_bounds hc hi₂_lt
  refine ⟨⟨hi.trans_lt hi₂_r, hk.trans_lt hk₂_len⟩, ?_⟩
  rcases hc with ⟨rfl, _⟩ | ⟨_, _, hpref, htail⟩
  · omega
  · by_cases hsum : i₁ + k₁ < r
    · rw [hpref (i₁ + k₁) hsum]
      omega
    · have hle := (htail (i₁ + k₁) (i₂ + k₂) (by omega) (by omega) hj₂_len).2
      omega

private theorem isStrictPartition_shapeOfColSeq {r : ℕ} {c : List ℕ}
    (hc : IsValidShiftedColSeq r c) :
    ({ cells := ((Finset.range r) ×ˢ (Finset.range c.length)).filter
          fun p : ℕ × ℕ ↦ p.1 < c.getD (p.1 + p.2) 0
       isLowerSet := isLowerSet_unshiftedCellsOfColSeq hc } : YoungDiagram).IsStrictPartition := by
  let μ : YoungDiagram :=
    { cells := ((Finset.range r) ×ˢ (Finset.range c.length)).filter
          fun p : ℕ × ℕ ↦ p.1 < c.getD (p.1 + p.2) 0
      isLowerSet := isLowerSet_unshiftedCellsOfColSeq hc }
  change μ.IsStrictPartition
  rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
  intro i hi_pos
  rcases Nat.eq_zero_or_pos (μ.rowLen (i + 1)) with h0 | hpos1
  · omega
  · set k := μ.rowLen (i + 1) - 1
    have hmem1 : (i + 1, k) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    rw [← YoungDiagram.mem_cells] at hmem1
    simp only [μ, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem1
    rcases hmem1 with ⟨⟨hi1_r, _⟩, hlt1⟩
    obtain ⟨_, _, _, hsum_len⟩ := isValidShiftedColSeq_lt_getD_bounds hc hlt1
    have hmem0 : (i, k + 1) ∈ μ := by
      rw [← YoungDiagram.mem_cells]
      simp only [μ, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show i + (k + 1) = i + 1 + k by omega]
      omega
    have := YoungDiagram.mem_iff_lt_rowLen.mp hmem0
    omega

/-- Reconstructs a `ShiftedYoungDiagram` from its row count `r` and valid column-length sequence
`c : List ℕ`. -/
def shiftedOfColSeq (r : ℕ) (c : List ℕ) (hc : IsValidShiftedColSeq r c) : ShiftedYoungDiagram :=
  ShiftedYoungDiagram.equivStrictPartition.symm
    ⟨{ cells := ((Finset.range r) ×ˢ (Finset.range c.length)).filter
            fun p : ℕ × ℕ ↦ p.1 < c.getD (p.1 + p.2) 0
       isLowerSet := by exact isLowerSet_unshiftedCellsOfColSeq hc },
     by exact isStrictPartition_shapeOfColSeq hc⟩

/-- Membership in `shiftedOfColSeq r c hc`: cell `(i, j)` belongs to the reconstructed shifted
diagram if and only if `i < c.getD j 0`. -/
theorem mem_shiftedOfColSeq_iff {r : ℕ} {c : List ℕ} {hc : IsValidShiftedColSeq r c} {i j : ℕ} :
    (i, j) ∈ shiftedOfColSeq r c hc ↔ i < c.getD j 0 := by
  rw [ShiftedYoungDiagram.mem_iff]
  have hsub : (i ≤ j ∧ j < i + (shiftedOfColSeq r c hc).shape.rowLen i) ↔
      (i ≤ j ∧ j - i < (shiftedOfColSeq r c hc).shape.rowLen i) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  rw [hsub, ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
  simp only [shiftedOfColSeq, ShiftedYoungDiagram.equivStrictPartition_symm_shape,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hij, _, hlt⟩
    rwa [Nat.add_sub_of_le hij] at hlt
  · intro hij
    obtain ⟨_, hi_r, hij_le, hj_len⟩ := isValidShiftedColSeq_lt_getD_bounds hc hij
    refine ⟨hij_le, ⟨hi_r, by omega⟩, ?_⟩
    rwa [Nat.add_sub_of_le hij_le]

/-- Column `j` of `shiftedOfColSeq r c hc` has length `c.getD j 0`. -/
@[simp, grind =]
theorem colLen_shiftedOfColSeq (r : ℕ) (c : List ℕ) (hc : IsValidShiftedColSeq r c) (j : ℕ) :
    (shiftedOfColSeq r c hc).colLen j = c.getD j 0 := by
  have hiff : ∀ i : ℕ, i < (shiftedOfColSeq r c hc).colLen j ↔ i < c.getD j 0 := fun i ↦ by
    rw [← ShiftedYoungDiagram.mem_iff_lt_colLen, mem_shiftedOfColSeq_iff]
  exact le_antisymm
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mp h))
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mpr h))

/-- Top row length of `shiftedOfColSeq r c hc` equals `c.length`. -/
@[simp, grind =]
theorem rowLen_zero_shiftedOfColSeq (r : ℕ) (c : List ℕ) (hc : IsValidShiftedColSeq r c) :
    (shiftedOfColSeq r c hc).rowLen 0 = c.length := by
  have hiff : ∀ j : ℕ, j < (shiftedOfColSeq r c hc).rowLen 0 ↔ j < c.length := fun j ↦ by
    rw [← colLen_pos_iff_lt_rowLen_zero, colLen_shiftedOfColSeq]
    constructor
    · intro hpos
      by_contra hge
      rw [List.getD_eq_default c 0 (not_lt.mp hge)] at hpos
      omega
    · intro hj
      rcases hc with ⟨_, rfl⟩ | ⟨hr1, _, hpref, htail⟩
      · simp at hj
      · by_cases hjr : j < r
        · rw [hpref j hjr]
          omega
        · have := (htail (r - 1) j le_rfl (by omega) hj).1
          omega
  exact le_antisymm
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mp h))
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mpr h))

/-- Row count of `shiftedOfColSeq r c hc` equals `r`. -/
@[simp, grind =]
theorem numRows_shiftedOfColSeq (r : ℕ) (c : List ℕ) (hc : IsValidShiftedColSeq r c) :
    (shiftedOfColSeq r c hc).numRows = r := by
  have hiff : ∀ i : ℕ, i < (shiftedOfColSeq r c hc).numRows ↔ i < r := fun i ↦ by
    rw [← ShiftedYoungDiagram.diag_mem_iff_lt_numRows, mem_shiftedOfColSeq_iff]
    refine ⟨fun hi ↦ (isValidShiftedColSeq_lt_getD_bounds hc hi).2.1, fun hi ↦ ?_⟩
    rcases hc with ⟨rfl, _⟩ | ⟨_, _, hpref, _⟩
    · omega
    · rw [hpref i hi]
      omega
  exact le_antisymm
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mp h))
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mpr h))

/-- Reading the column-length sequence of `shiftedOfColSeq r c hc` recovers `c`. -/
@[simp, grind =]
theorem shiftedColSeq_shiftedOfColSeq (r : ℕ) (c : List ℕ) (hc : IsValidShiftedColSeq r c) :
    shiftedColSeq (shiftedOfColSeq r c hc) = c := by
  refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
  · rw [length_shiftedColSeq, rowLen_zero_shiftedOfColSeq]
  · rw [getElem_shiftedColSeq, colLen_shiftedOfColSeq, List.getD_eq_getElem c 0 hj₂]

/-- Reconstructing from `(S.numRows, shiftedColSeq S)` recovers `S`. -/
@[simp, grind =]
theorem shiftedOfColSeq_shiftedColSeq (S : ShiftedYoungDiagram)
    (hc : IsValidShiftedColSeq S.numRows (shiftedColSeq S) :=
      isValidShiftedColSeq_shiftedColSeq S) :
    shiftedOfColSeq S.numRows (shiftedColSeq S) hc = S := by
  refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
  rw [mem_shiftedOfColSeq_iff, getD_shiftedColSeq, ShiftedYoungDiagram.mem_iff_lt_colLen]

/-- Constructive equivalence between shifted Young diagrams with `r` rows and valid shifted
column-length sequences `{c : List ℕ // IsValidShiftedColSeq r c}`. -/
def shiftedEquivValidColSeq (r : ℕ) :
    {S : ShiftedYoungDiagram // S.numRows = r} ≃ {c : List ℕ // IsValidShiftedColSeq r c} where
  toFun := fun ⟨S, hr⟩ ↦
    ⟨shiftedColSeq S, by subst hr; exact isValidShiftedColSeq_shiftedColSeq S⟩
  invFun c := ⟨shiftedOfColSeq r c.1 c.2, numRows_shiftedOfColSeq r c.1 c.2⟩
  left_inv := fun ⟨S, hr⟩ ↦ by subst hr; exact Subtype.ext (shiftedOfColSeq_shiftedColSeq S)
  right_inv c := Subtype.ext (shiftedColSeq_shiftedOfColSeq r c.1 c.2)

/-- Forward evaluation of `shiftedEquivValidColSeq`. -/
@[simp, grind =]
theorem shiftedEquivValidColSeq_apply {r : ℕ} (S : {S : ShiftedYoungDiagram // S.numRows = r}) :
    (shiftedEquivValidColSeq r S).1 = shiftedColSeq S.1 :=
  rfl

/-- Inverse evaluation of `shiftedEquivValidColSeq`. -/
@[simp, grind =]
theorem shiftedEquivValidColSeq_symm_apply {r : ℕ}
    (c : {c : List ℕ // IsValidShiftedColSeq r c}) :
    ((shiftedEquivValidColSeq r).symm c).1 = shiftedOfColSeq r c.1 c.2 :=
  rfl

/-- **Alternating column-sum identity for shifted Young diagrams**: for any shifted Young diagram
`S`, the alternating sum $\sum_{j=0}^{\lambda_1 - 1} (-1)^{j+1} c_j$ of its column lengths equals
$-\mathrm{BG}(S.\mathrm{shape})$. -/
theorem sum_alt_colLen_eq_neg_bgRank (S : ShiftedYoungDiagram) :
    ∑ j ∈ Finset.range (S.rowLen 0), (-1) ^ (j + 1) * (S.colLen j : ℤ) = -bgRank S.shape := by
  have hmaps : ∀ c ∈ S.cells, c.2 ∈ Finset.range (S.rowLen 0) := fun c hc ↦ by
    have hmem : (c.1, c.2) ∈ S := ShiftedYoungDiagram.mem_cells.mp hc
    have h0 : (0, c.2) ∈ S := S.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) le_rfl hmem
    exact Finset.mem_range.mpr (by simpa using (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp h0).2)
  have hcol : ∑ j ∈ Finset.range (S.rowLen 0), (-1) ^ (j + 1) * (S.colLen j : ℤ) =
      ∑ c ∈ S.cells, (-1 : ℤ) ^ (c.2 + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∑ c ∈ S.cells with c.2 = j, (-1 : ℤ) ^ (c.2 + 1) =
        ∑ _c ∈ S.cells with _c.2 = j, (-1 : ℤ) ^ (j + 1) :=
      Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
    rw [hconst, Finset.sum_const, ← S.colLen_def, nsmul_eq_mul, mul_comm]
  rw [hcol, ShiftedYoungDiagram.cells_def, Finset.sum_map]
  simp only [ShiftedYoungDiagram.shiftCellEmb_apply, pow_succ, mul_neg, mul_one,
    Finset.sum_neg_distrib]
  rw [sum_cells_neg_one_pow_add_eq_bgRank]

/-- Reformulation of `sum_alt_colLen_eq_neg_bgRank` in terms of Vandervelde's characteristic:
$\sum_{j=0}^{\lambda_1 - 1} (-1)^{j+1} c_j = \chi(S.\mathrm{shape})$. -/
theorem sum_alt_colLen_eq_vanderveldeChar (S : ShiftedYoungDiagram) :
    ∑ j ∈ Finset.range (S.rowLen 0), (-1) ^ (j + 1) * (S.colLen j : ℤ) =
      vanderveldeChar S.shape :=
  sum_alt_colLen_eq_neg_bgRank S

/-- For `m ≤ S.numRows`, the first `m` columns of `S` form the staircase $1, \dots, m$, so their
alternating column sum equals `altStaircaseSum m`. -/
theorem sum_alt_colLen_prefix_eq_altStaircaseSum {S : ShiftedYoungDiagram} {m : ℕ}
    (hm : m ≤ S.numRows) :
    ∑ j ∈ Finset.range m, (-1) ^ (j + 1) * (S.colLen j : ℤ) = altStaircaseSum m := by
  rw [altStaircaseSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [colLen_eq_succ_of_lt_numRows ((Finset.mem_range.mp hj).trans_le hm)]

/-- For every shifted Young diagram `S`, the staircase prefix index
`bgTriangularIndex (bgRank S.shape)` is bounded by `S.numRows` (and hence by `S.rowLen 0`). -/
theorem bgTriangularIndex_bgRank_le_numRows (S : ShiftedYoungDiagram) :
    bgTriangularIndex (bgRank S.shape) ≤ S.numRows := by
  rw [ShiftedYoungDiagram.numRows_def]
  exact bgTriangularIndex_bgRank_le_colLen_zero S.shape

/-- Concrete shifted Young diagram benchmark for the strict partition $\lambda = (8, 5, 2, 1)$. -/
def fig4Shifted : ShiftedYoungDiagram :=
  ShiftedYoungDiagram.ofRowLensFin ![8, 5, 2, 1]
    (by exact Fin.antitone_iff_succ_le.mpr (by decide))
    (by intro i j hij _; revert i j hij; decide)

private theorem fig4Shifted_rowLen_fin (i : Fin 4) :
    fig4Shifted.rowLen i.1 = ([8, 5, 2, 1] : List ℕ).getD i.1 0 := by
  have hr := ShiftedYoungDiagram.rowLen_ofRowLensFin ![8, 5, 2, 1]
    (by exact Fin.antitone_iff_succ_le.mpr (by decide))
    (by intro u v huv _; revert u v huv; decide) i
  change fig4Shifted.rowLen i.1 = (![8, 5, 2, 1] : Fin 4 → ℕ) i at hr
  rw [hr]
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> first | rfl | omega

/-- `fig4Shifted` has $4$ non-empty rows. -/
@[simp, grind =]
theorem fig4Shifted_numRows : fig4Shifted.numRows = 4 := by
  have h3 : 3 < fig4Shifted.numRows := by
    rw [← ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows, fig4Shifted_rowLen_fin ⟨3, by decide⟩]
    decide
  have h4 : ¬ 4 < fig4Shifted.numRows := by
    rw [← ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows]
    have hr := ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![8, 5, 2, 1]
      (by exact Fin.antitone_iff_succ_le.mpr (by decide))
      (by intro u v huv _; revert u v huv; decide) (le_rfl : 4 ≤ 4)
    change fig4Shifted.rowLen 4 = 0 at hr; omega
  omega

/-- Underlying row lengths of `fig4Shifted` equal `[8, 5, 2, 1]`. -/
@[simp, grind =]
theorem fig4Shifted_rowLens : fig4Shifted.shape.rowLens = [8, 5, 2, 1] := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · rw [YoungDiagram.length_rowLens, ← ShiftedYoungDiagram.numRows_def, fig4Shifted_numRows]; rfl
  · rw [YoungDiagram.get_rowLens, ← ShiftedYoungDiagram.rowLen_def]
    have hi4 : i < 4 := by simpa using hi₂
    rw [fig4Shifted_rowLen_fin ⟨i, hi4⟩, List.getD_eq_getElem _ _ hi₂]

/-- The column-length sequence of `fig4Shifted` (`[8, 5, 2, 1]`) is `[1, 2, 3, 4, 2, 2, 1, 1]`. -/
@[simp, grind =]
theorem shiftedColSeq_fig4Shifted : shiftedColSeq fig4Shifted = [1, 2, 3, 4, 2, 2, 1, 1] := by
  have hr0 : fig4Shifted.rowLen 0 = 8 := fig4Shifted_rowLen_fin ⟨0, by decide⟩
  have hcol : ∀ j : ℕ, fig4Shifted.colLen j =
      ((Finset.range 4).filter fun i : ℕ ↦
        i ≤ j ∧ j < i + ([8, 5, 2, 1] : List ℕ).getD i 0).card := fun j ↦ by
    rw [colLen_eq_card_filter_numRows, fig4Shifted_numRows]
    congr 1; refine Finset.filter_congr fun i hi ↦ ?_
    rw [fig4Shifted_rowLen_fin ⟨i, Finset.mem_range.mp hi⟩]
  refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
  · rw [length_shiftedColSeq, hr0]; rfl
  · rw [getElem_shiftedColSeq, hcol j, ← List.getD_eq_getElem _ 0 hj₂]
    have hj8 : j < 8 := by simpa using hj₂
    clear hj₁ hj₂
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | decide | omega

/-- `fig4Shifted` (`[8, 5, 2, 1]`) has cell count $16$. -/
theorem fig4Shifted_card : fig4Shifted.card = 16 := by
  rw [← sum_shiftedColSeq, shiftedColSeq_fig4Shifted]; rfl

/-- The BG-rank of the strict partition `(8, 5, 2, 1)` equals $-2$. -/
theorem bgRank_fig4Shifted : bgRank fig4Shifted.shape = -2 := by
  have halt := sum_alt_colLen_eq_neg_bgRank fig4Shifted
  have hseq := shiftedColSeq_fig4Shifted
  have hr0 : fig4Shifted.rowLen 0 = 8 := by rw [← length_shiftedColSeq, hseq]; rfl
  rw [hr0] at halt
  have hlhs : (∑ j ∈ Finset.range 8, (-1) ^ (j + 1) * (fig4Shifted.colLen j : ℤ)) =
      ∑ j ∈ Finset.range 8,
        (-1) ^ (j + 1) * ((([1, 2, 3, 4, 2, 2, 1, 1] : List ℕ).getD j 0 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← getD_shiftedColSeq, hseq]
  rw [hlhs] at halt
  have heval : (∑ j ∈ Finset.range 8,
      (-1) ^ (j + 1) * ((([1, 2, 3, 4, 2, 2, 1, 1] : List ℕ).getD j 0 : ℕ) : ℤ)) = 2 := by
    decide
  omega

end Papers.arxiv_2309_07785

end
