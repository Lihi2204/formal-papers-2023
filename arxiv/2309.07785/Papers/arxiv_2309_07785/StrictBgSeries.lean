module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, Avi Mukhopadhyay, "A
   bijective proof of an identity of Berkovich and Uncu", arXiv:2309.07785,
   https://arxiv.org/abs/2309.07785v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2309_07785.BerkovichUncu
public import Papers.arxiv_2309_07785.OrdinaryBgSeries

import PaperLib.Combinatorics.Young.HookSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict-Partition BG-Rank Generating Series and Berkovich–Uncu Identities

This module formalizes the strict-partition BG-rank generating functions and $q$-series identities
of Aritram Dhar and Avi Mukhopadhyay, *"A bijective proof of an identity of Berkovich and Uncu"*
(`arXiv:2309.07785v3`), under standard Lean axioms:

1. **Strict-partition BG-rank counts and bounded generating series**:
   Defines the unbounded strict-partition count `strictBgCount` ($p_k^d(n)$), the bounded count
   `strictBgBoundedCount`, the generating polynomial `strictBgGenPoly` ($B_M(k, q)$), and the
   formal power series `strictBgBoundedPowerSeries` and `strictBgPowerSeries`. Proves finiteness
   of bounded strict Young diagrams (`instFintypeStrictRowLenLe`, `instFintypeStrictBgRowLenLe`),
   graded polynomial expansion `strictBgGenPoly_eq_sum_graded`, and Vandervelde's characteristic
   bridge `strictBgCount_eq_vanderveldeChar_neg`.
2. **Berkovich–Uncu's bounded strict-partition identity**:
   Combines `berkovichUncuBoxEquiv` and `YoungDiagram.tsum_pow_card_colLen_le_and_rowLen_le` to
   prove `strictBgGenPoly_two_mul_add` over arbitrary commutative rings,
   `strictBgGenPoly_two_mul_add_zpow` over fields, `QAnalogue.qBinom` specializations, and
   `strictBgBoundedPowerSeries_two_mul_add`.
3. **Unbounded strict-partition generating series and $N \to \infty$ limit**:
   Establishes absolute summability and exact evaluation of
   $\sum_{\mu} w^{|\mu|} = 1 / (w; w)_\infty$ over `YoungDiagram`
   (`summable_norm_pow_card_youngDiagram`, `hasSum_pow_card_youngDiagram`), proves Fu–Tang's and
   Vandervelde's identity (`hasSum_strictBgCount`, `tsum_strictBgCount`), derives it as the
   $N \to \infty$ limit (`tendsto_strictBgGenPoly_atTop`), proves the formal power series identity
   `strictBgPowerSeries_eq`, and specializes to $k = 0$ (`hasSum_strictBgCount_zero`,
   `tsum_strictBgCount_zero`, `tsum_strictVanderveldeChar_zero`).
4. **Total-sum identities over $k$ and concrete evaluations**:
   Proves `sum_pow_card_strict_rowLen_le` ($\sum_{\mu} q^{|\mu|} = (-q; q)_M$) via first-row
   erasure/insertion, partitions by BG-rank to obtain `sum_qBinom_two_mul_add_eq_qPochhammer_neg`
   and `sum_qBinomZ_zpow_eq_qPochhammer_neg`, deduces
   `sum_inv_qPochhammer_sq_zpow_eq_inv_qPochhammer` over arbitrary fields avoiding roots of unity
   via `(q; q)_M (-q; q)_M = (q^2; q^2)_M`, and records concrete non-vacuity evaluations.

## Main declarations

- `Papers.arxiv_2309_07785.strictBgCount`, `Papers.arxiv_2309_07785.strictBgBoundedCount`,
  `Papers.arxiv_2309_07785.strictBgCount_eq_vanderveldeChar_neg`,
  `Papers.arxiv_2309_07785.strictBgGenPoly`,
  `Papers.arxiv_2309_07785.strictBgGenPoly_eq_sum_graded`,
  `Papers.arxiv_2309_07785.strictBgBoundedPowerSeries`,
  `Papers.arxiv_2309_07785.strictBgPowerSeries`: strict-partition BG-rank counts and
  generating functions.
- `Papers.arxiv_2309_07785.strictBgGenPoly_two_mul_add`,
  `Papers.arxiv_2309_07785.strictBgGenPoly_two_mul_add_zpow`,
  `Papers.arxiv_2309_07785.strictBgGenPoly_two_mul_add_qBinom`,
  `Papers.arxiv_2309_07785.strictBgBoundedPowerSeries_two_mul_add`: bounded generating
  identity for $B_{2N + \nu}(k, q)$.
- `Papers.arxiv_2309_07785.summable_norm_pow_card_youngDiagram`,
  `Papers.arxiv_2309_07785.hasSum_pow_card_youngDiagram`,
  `Papers.arxiv_2309_07785.hasSum_strictBgCount`,
  `Papers.arxiv_2309_07785.tsum_strictBgCount`,
  `Papers.arxiv_2309_07785.tendsto_strictBgGenPoly_atTop`,
  `Papers.arxiv_2309_07785.strictBgPowerSeries_eq`,
  `Papers.arxiv_2309_07785.tsum_strictBgCount_zero`: unbounded generating series, $N \to \infty$
  limit, and $k = 0$ specialization.
- `Papers.arxiv_2309_07785.sum_pow_card_strict_rowLen_le`,
  `Papers.arxiv_2309_07785.sum_qBinom_two_mul_add_eq_qPochhammer_neg`,
  `Papers.arxiv_2309_07785.sum_qBinomZ_zpow_eq_qPochhammer_neg`,
  `Papers.arxiv_2309_07785.qPochhammer_mul_qPochhammer_neg`,
  `Papers.arxiv_2309_07785.sum_inv_qPochhammer_sq_zpow_eq_inv_qPochhammer`: total-sum
  identities and algebraic deduction over general fields.

## Source correspondence

Source file: `BerkovichUncu_Bijective.tex` (`arXiv:2309.07785v3`)

- Abstract and Section 1 (, lines 77–133):
  - Equation (1.1): `strictBgGenPoly_two_mul_add`,
    `strictBgGenPoly_two_mul_add_zpow`, `strictBgGenPoly_two_mul_add_qBinom`,
    `strictBgBoundedPowerSeries_two_mul_add`.
  - Equation (1.2) and $N \to \infty$ limit: `hasSum_strictBgCount`,
    `summable_strictBgCount`, `tsum_strictBgCount`, `tendsto_strictBgGenPoly_atTop`,
    `strictBgPowerSeries_eq`, `strictBgCount_eq_vanderveldeChar_neg`.
  - Equation (1.3): `hasSum_strictBgCount_zero`, `summable_strictBgCount_zero`,
    `tsum_strictBgCount_zero`, `hasSum_strictVanderveldeChar_zero`,
    `tsum_strictVanderveldeChar_zero`, `strictBgPowerSeries_zero`.
- Section 5 (, lines 482–488):
  - Equation (5.2): `sum_pow_card_strict_rowLen_le`,
    `sum_strictBgGenPoly_two_mul_add_eq_qPochhammer_neg`,
    `sum_qBinomZ_two_mul_add_eq_qPochhammer_neg`,
    `sum_qBinom_two_mul_add_eq_qPochhammer_neg`,
    `sum_qBinomZ_zpow_eq_qPochhammer_neg`, `sum_qBinom_zpow_eq_qPochhammer_neg`.
  - Equation (5.3) algebraic deduction: `qPochhammer_mul_qPochhammer_neg`,
    `sum_inv_qPochhammer_sq_zpow_eq_inv_qPochhammer`.

## Formalization Notes

None in the scope of this module.
-/

namespace Papers.arxiv_2309_07785

@[expose] public section

open scoped BigOperators Finset PowerSeries
open PaperLib

/-! ### Section 1: Strict-Partition BG-Rank Counts, Finiteness, and Generating Series -/

/-- Number $p_k^d(n)$ of strict partitions of `n` with BG-rank equal to `k`. -/
noncomputable def strictBgCount (k : ℤ) (n : ℕ) : ℕ :=
  Nat.card {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k}

/-- Definitional formula for `strictBgCount`. -/
theorem strictBgCount_def (k : ℤ) (n : ℕ) :
    strictBgCount k n =
      Nat.card {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k} :=
  rfl

/-- Bridge to Vandervelde's characteristic: $p_k^d(n)$ counts strict partitions of `n` with
$\chi(p) = -k$. -/
theorem strictBgCount_eq_vanderveldeChar_neg (k : ℤ) (n : ℕ) :
    strictBgCount k n =
      Nat.card {p : n.Partition //
        p ∈ Nat.Partition.distincts n ∧ partitionVanderveldeChar p = -k} := by
  rw [strictBgCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  refine and_congr_right fun _ ↦ ?_
  rw [partitionVanderveldeChar_eq_neg_partitionBgRank]
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private def strictBgPartitionEquivDiagram (k : ℤ) (n : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k} ≃
      {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.card = n} where
  toFun p :=
    ⟨YoungDiagram.ofPartition p.1, isStrictPartition_ofPartition_iff.mpr p.2.1,
      by rw [← partitionBgRank_def]; exact p.2.2, YoungDiagram.card_ofPartition p.1⟩
  invFun μ :=
    ⟨μ.1.toPartition μ.2.2.2,
      by rw [← isStrictPartition_ofPartition_iff, YoungDiagram.ofPartition_toPartition]
         exact μ.2.1,
      by rw [partitionBgRank_def, YoungDiagram.ofPartition_toPartition]; exact μ.2.2.1⟩
  left_inv p := Subtype.ext YoungDiagram.toPartition_ofPartition
  right_inv μ := Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2.2.2)

/-- Young-diagram formulation of `strictBgCount`. -/
theorem strictBgCount_eq_card_youngDiagram (k : ℤ) (n : ℕ) :
    strictBgCount k n =
      Nat.card {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.card = n} := by
  rw [strictBgCount_def]
  exact Nat.card_congr (strictBgPartitionEquivDiagram k n)

private def strictBgPartitionEquivShifted (k : ℤ) (n : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k} ≃
      {S : {S : ShiftedYoungDiagram // bgRank S.shape = k} // S.1.card = n} :=
  (strictBgPartitionEquivDiagram k n).trans
    { toFun := fun μ ↦
        let S := ShiftedYoungDiagram.equivStrictPartition.symm ⟨μ.1, μ.2.1⟩
        ⟨⟨S, by rw [ShiftedYoungDiagram.equivStrictPartition_symm_shape]; exact μ.2.2.1⟩,
          by rw [ShiftedYoungDiagram.card_eq_shape_card,
               ShiftedYoungDiagram.equivStrictPartition_symm_shape]
             exact μ.2.2.2⟩
      invFun := fun S ↦
        ⟨S.1.1.shape, S.1.1.isStrictPartition, S.1.2,
          by rw [← ShiftedYoungDiagram.card_eq_shape_card]; exact S.2⟩
      left_inv := fun μ ↦ Subtype.ext (ShiftedYoungDiagram.equivStrictPartition_symm_shape _)
      right_inv := fun S ↦ by
        apply Subtype.ext; apply Subtype.ext; apply ShiftedYoungDiagram.ext
        exact ShiftedYoungDiagram.equivStrictPartition_symm_shape _ }

/-- Shifted-diagram formulation of `strictBgCount`. -/
theorem strictBgCount_eq_card_shifted (k : ℤ) (n : ℕ) :
    strictBgCount k n =
      Nat.card {S : {S : ShiftedYoungDiagram // bgRank S.shape = k} // S.1.card = n} := by
  rw [strictBgCount_def]
  exact Nat.card_congr (strictBgPartitionEquivShifted k n)

/-- Base evaluation $p_0^d(0) = 1$. -/
theorem strictBgCount_zero_zero : strictBgCount 0 0 = 1 := by
  rw [strictBgCount_def]
  have huniq : Unique {p : Nat.Partition 0 //
      p ∈ Nat.Partition.distincts 0 ∧ partitionBgRank p = 0} :=
    ⟨⟨default, by simp [Nat.Partition.distincts], partitionBgRank_zero _⟩,
      fun p ↦ Subtype.ext (Subsingleton.elim p.1 default)⟩
  exact Nat.card_unique

/-- Vanishing at $n = 0$ for nonzero BG-rank: $p_k^d(0) = 0$ when `k ≠ 0`. -/
theorem strictBgCount_ne_zero_zero {k : ℤ} (hk : k ≠ 0) : strictBgCount k 0 = 0 := by
  rw [strictBgCount_def]
  have hempty : IsEmpty {p : Nat.Partition 0 //
      p ∈ Nat.Partition.distincts 0 ∧ partitionBgRank p = k} :=
    ⟨fun p ↦ hk (by rw [← p.2.2, partitionBgRank_zero])⟩
  exact Nat.card_of_isEmpty

/-- Number of strict partitions of `n` with BG-rank `k` and largest part at most `M`. -/
noncomputable def strictBgBoundedCount (M : ℕ) (k : ℤ) (n : ℕ) : ℕ :=
  Nat.card {p : n.Partition //
    p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k ∧ p.largestPart ≤ M}

/-- Definitional formula for `strictBgBoundedCount`. -/
theorem strictBgBoundedCount_def (M : ℕ) (k : ℤ) (n : ℕ) :
    strictBgBoundedCount M k n =
      Nat.card {p : n.Partition //
        p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k ∧ p.largestPart ≤ M} :=
  rfl

private def strictBgBoundedEquivDiagram (M : ℕ) (k : ℤ) (n : ℕ) :
    {p : n.Partition //
      p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k ∧ p.largestPart ≤ M} ≃
      {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M ∧ μ.card = n} where
  toFun p :=
    ⟨YoungDiagram.ofPartition p.1, isStrictPartition_ofPartition_iff.mpr p.2.1,
      by rw [← partitionBgRank_def]; exact p.2.2.1,
      by rw [← Nat.Partition.largestPart_eq_rowLen_zero]; exact p.2.2.2,
      YoungDiagram.card_ofPartition p.1⟩
  invFun μ :=
    ⟨μ.1.toPartition μ.2.2.2.2,
      by rw [← isStrictPartition_ofPartition_iff, YoungDiagram.ofPartition_toPartition]
         exact μ.2.1,
      by rw [partitionBgRank_def, YoungDiagram.ofPartition_toPartition]; exact μ.2.2.1,
      by rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition]
         exact μ.2.2.2.1⟩
  left_inv p := Subtype.ext YoungDiagram.toPartition_ofPartition
  right_inv μ := Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2.2.2.2)

/-- Young-diagram formulation of `strictBgBoundedCount`. -/
theorem strictBgBoundedCount_eq_card_youngDiagram (M : ℕ) (k : ℤ) (n : ℕ) :
    strictBgBoundedCount M k n =
      Nat.card {μ : YoungDiagram //
        μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M ∧ μ.card = n} := by
  rw [strictBgBoundedCount_def]
  exact Nat.card_congr (strictBgBoundedEquivDiagram M k n)

/-- Upper size bound for bounded strict partitions: if `μ` is strict with `μ.rowLen 0 ≤ M`, then
`μ.card ≤ M * (M + 1) / 2`. -/
theorem card_le_triangular_of_isStrictPartition_rowLen_le {μ : YoungDiagram} {M : ℕ}
    (hstrict : μ.IsStrictPartition) (hrow : μ.rowLen 0 ≤ M) :
    μ.card ≤ M * (M + 1) / 2 := by
  have hcol : μ.colLen 0 ≤ M := hstrict.colLen_zero_le_rowLen_zero.trans hrow
  rw [YoungDiagram.card_eq_sum_range_rowLen μ hcol]
  have hrow_le : ∀ i : ℕ, μ.rowLen i ≤ M - i := fun i ↦ by
    rcases Nat.eq_zero_or_pos (μ.rowLen i) with h0 | hpos
    · omega
    · have hadd := hstrict.add_rowLen_le_of_le (Nat.zero_le i) hpos
      omega
  have hsum_tri : ∑ i ∈ Finset.range M, (M - i) = M * (M + 1) / 2 := by
    clear hrow_le hcol hrow hstrict
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have hcongr : ∑ i ∈ Finset.range m, (m + 1 - (i + 1)) = ∑ i ∈ Finset.range m, (m - i) :=
        Finset.sum_congr rfl fun i _ ↦ by omega
      rw [hcongr, ih, Nat.sub_zero]
      have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
  exact (Finset.sum_le_sum fun i _ ↦ hrow_le i).trans_eq hsum_tri

/-- Vanishing of `strictBgBoundedCount M k n` above the triangular bound `M * (M + 1) / 2`. -/
theorem strictBgBoundedCount_eq_zero_of_lt (M : ℕ) (k : ℤ) {n : ℕ}
    (hn : M * (M + 1) / 2 < n) : strictBgBoundedCount M k n = 0 := by
  rw [strictBgBoundedCount_eq_card_youngDiagram]
  have hempty : IsEmpty {μ : YoungDiagram //
      μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M ∧ μ.card = n} :=
    ⟨fun μ ↦ by
      have hle := card_le_triangular_of_isStrictPartition_rowLen_le μ.2.1 μ.2.2.2.1
      omega⟩
  exact Nat.card_of_isEmpty

/-- Equivalence between `{μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M}` and
`YoungDiagram.StrictBoxDiagram M`. -/
def strictRowLenLeEquivStrictBox (M : ℕ) :
    {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M} ≃
      YoungDiagram.StrictBoxDiagram M where
  toFun μ := ⟨μ.1, YoungDiagram.fitsInStrictBox_iff.mpr μ.2⟩
  invFun σ := ⟨σ.1, YoungDiagram.fitsInStrictBox_iff.mp σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance on strict Young diagrams with top row length at most `M`. -/
instance instFintypeStrictRowLenLe (M : ℕ) :
    Fintype {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M} :=
  Fintype.ofEquiv (YoungDiagram.StrictBoxDiagram M) (strictRowLenLeEquivStrictBox M).symm

/-- Finiteness of strict Young diagrams with top row length at most `M`. -/
theorem finite_strictRowLenLe (M : ℕ) :
    Finite {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M} :=
  inferInstance

/-- Finite-type instance on strict Young diagrams with BG-rank `k` and top row at most `M`. -/
noncomputable instance instFintypeStrictBgRowLenLe (M : ℕ) (k : ℤ) :
    Fintype {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M} := by
  classical
  exact Fintype.ofEquiv
    {μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M} // bgRank μ.1 = k}
    ⟨fun μ ↦ ⟨μ.1.1, μ.1.2.1, μ.2, μ.1.2.2⟩,
     fun μ ↦ ⟨⟨μ.1, μ.2.1, μ.2.2.2⟩, μ.2.2.1⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finiteness of strict Young diagrams with BG-rank `k` and top row length at most `M`. -/
theorem finite_strictBgRowLenLe (M : ℕ) (k : ℤ) :
    Finite {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M} :=
  inferInstance

/-- Bounded strict-partition BG-rank generating polynomial $B_M(k, q)$ over a commutative ring
`R`, summing `q ^ μ.1.card` over strict Young diagrams with BG-rank `k` and largest part at most
`M`. -/
noncomputable def strictBgGenPoly {R : Type*} [CommRing R] (q : R) (M : ℕ) (k : ℤ) : R :=
  ∑ μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M}, q ^ μ.1.card

/-- Definitional formula for `strictBgGenPoly`. -/
theorem strictBgGenPoly_def {R : Type*} [CommRing R] (q : R) (M : ℕ) (k : ℤ) :
    strictBgGenPoly q M k =
      ∑ μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M},
        q ^ μ.1.card :=
  rfl

/-- Graded expansion of `strictBgGenPoly q M k` by partition size
$0 \le n \le M(M + 1)/2$. -/
theorem strictBgGenPoly_eq_sum_graded {R : Type*} [CommRing R] (q : R) (M : ℕ) (k : ℤ) :
    strictBgGenPoly q M k =
      ∑ n ∈ Finset.range (M * (M + 1) / 2 + 1), (strictBgBoundedCount M k n : R) * q ^ n := by
  classical
  rw [strictBgGenPoly_def]
  let S : Finset {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M} :=
    Finset.univ
  have hmaps : ∀ μ ∈ S, μ.1.card ∈ Finset.range (M * (M + 1) / 2 + 1) := fun μ _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (card_le_triangular_of_isStrictPartition_rowLen_le μ.2.1 μ.2.2.2))
  change ∑ μ ∈ S, q ^ μ.1.card = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconst : ∑ μ ∈ S with μ.1.card = n, q ^ μ.1.card =
      ∑ _μ ∈ S with _μ.1.card = n, q ^ n :=
    Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_filter.mp hμ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have heq : (S.filter fun μ ↦ μ.1.card = n).card =
      Nat.card {μ : YoungDiagram //
        μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M ∧ μ.card = n} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      ⟨fun μ ↦ ⟨μ.1.1, μ.1.2.1, μ.1.2.2.1, μ.1.2.2.2, μ.2⟩,
       fun μ ↦ ⟨⟨μ.1, μ.2.1, μ.2.2.1, μ.2.2.2.1⟩, μ.2.2.2.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, strictBgBoundedCount_eq_card_youngDiagram]

/-- Unconditional `tsum` form of `strictBgGenPoly` over any topological commutative ring `R`. -/
theorem strictBgGenPoly_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R]
    (q : R) (M : ℕ) (k : ℤ) :
    (∑' μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M},
        q ^ μ.1.card) =
      strictBgGenPoly q M k :=
  tsum_fintype _

/-- Formal power series in `R⟦X⟧` enumerating strict partitions into parts at most `M` with
BG-rank `k`. -/
noncomputable def strictBgBoundedPowerSeries (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (strictBgBoundedCount M k n : R)

/-- Definitional formula for `strictBgBoundedPowerSeries`. -/
theorem strictBgBoundedPowerSeries_def (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) :
    strictBgBoundedPowerSeries R M k =
      PowerSeries.mk fun n ↦ (strictBgBoundedCount M k n : R) :=
  rfl

/-- Coefficient extraction for `strictBgBoundedPowerSeries`. -/
@[simp, grind =]
theorem coeff_strictBgBoundedPowerSeries (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (strictBgBoundedPowerSeries R M k) = (strictBgBoundedCount M k n : R) :=
  PowerSeries.coeff_mk n _

/-- Evaluating `strictBgGenPoly` at `PowerSeries.X : R⟦X⟧` recovers `strictBgBoundedPowerSeries`. -/
theorem strictBgBoundedPowerSeries_eq_strictBgGenPoly (R : Type*) [CommRing R] (M : ℕ) (k : ℤ) :
    strictBgBoundedPowerSeries R M k = strictBgGenPoly (PowerSeries.X : R⟦X⟧) M k := by
  rw [strictBgGenPoly_eq_sum_graded]
  ext n
  rw [coeff_strictBgBoundedPowerSeries, map_sum]
  have hterm : ∀ b : ℕ, PowerSeries.coeff n
      ((strictBgBoundedCount M k b : R⟦X⟧) * (PowerSeries.X : R⟦X⟧) ^ b) =
      if b = n then (strictBgBoundedCount M k b : R) else 0 := fun b ↦ by
    rw [← map_natCast (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : b = n
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  simp_rw [hterm]
  by_cases hn : n < M * (M + 1) / 2 + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      exact ite_eq_right hbn
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [strictBgBoundedCount_eq_zero_of_lt M k (Nat.not_lt.mp hn), Nat.cast_zero]
    exact (Finset.sum_eq_zero fun b hb ↦
      ite_eq_right (by have := Finset.mem_range.mp hb; omega)).symm

/-- Formal power series in `R⟦X⟧` enumerating all strict partitions with BG-rank `k`. -/
noncomputable def strictBgPowerSeries (R : Type*) [CommRing R] (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (strictBgCount k n : R)

/-- Definitional formula for `strictBgPowerSeries`. -/
theorem strictBgPowerSeries_def (R : Type*) [CommRing R] (k : ℤ) :
    strictBgPowerSeries R k = PowerSeries.mk fun n ↦ (strictBgCount k n : R) :=
  rfl

/-- Coefficient extraction for `strictBgPowerSeries`. -/
@[simp, grind =]
theorem coeff_strictBgPowerSeries (R : Type*) [CommRing R] (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (strictBgPowerSeries R k) = (strictBgCount k n : R) :=
  PowerSeries.coeff_mk n _

/-! ### Section 2: Berkovich–Uncu's Bounded Strict-Partition Identity -/

/-- For every field `K`, base `q : K`, and integer `k : ℤ`, integer exponentiation `q ^ (2k^2 - k)`
agrees with natural exponentiation `q ^ (2k^2 - k).toNat` (including at `q = 0`). -/
theorem zpow_two_mul_sq_sub {K : Type*} [Field K] (q : K) (k : ℤ) :
    q ^ (2 * k ^ 2 - k) = q ^ (2 * k ^ 2 - k).toNat := by
  have hnonneg : 0 ≤ 2 * k ^ 2 - k := nonneg_two_mul_sq_sub k
  conv_lhs => rw [← Int.toNat_of_nonneg hnonneg, zpow_natCast]

/-- **Berkovich–Uncu's bounded strict-partition identity** over any commutative ring `R`:
for `ν ∈ {0, 1}`, `N : ℕ`, and `k : ℤ`,
$B_{2N+\nu}(k, q) = q^{2k^2 - k} \binom{2N+\nu}{N+k}_{q^2}$. -/
theorem strictBgGenPoly_two_mul_add {R : Type*} [CommRing R] (q : R) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ) :
    strictBgGenPoly q (2 * N + ν) k =
      q ^ (2 * k ^ 2 - k).toNat *
        CylindricPartition.qBinomZ (q ^ 2) ((2 * N + ν : ℕ) : ℤ) ((N : ℤ) + k) := by
  classical
  let eSwap :
      {π : YoungDiagram //
        (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧ (π.colLen 0 : ℤ) ≤ (N : ℤ) + k} ≃
      {π : YoungDiagram //
        (π.colLen 0 : ℤ) ≤ (N : ℤ) + k ∧ (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k} :=
    ⟨fun π ↦ ⟨π.1, π.2.2, π.2.1⟩, fun π ↦ ⟨π.1, π.2.2, π.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e := (berkovichUncuBoxEquiv hν N k).trans eSwap
  let _ : Fintype {π : YoungDiagram //
      (π.colLen 0 : ℤ) ≤ (N : ℤ) + k ∧ (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k} :=
    Fintype.ofFinite _
  let _ : TopologicalSpace R := ⊥
  have hts : (∑' π : {π : YoungDiagram //
        (π.colLen 0 : ℤ) ≤ (N : ℤ) + k ∧ (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k},
        (q ^ 2) ^ π.1.card) =
      ∑ π : {π : YoungDiagram //
        (π.colLen 0 : ℤ) ≤ (N : ℤ) + k ∧ (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k},
        (q ^ 2) ^ π.1.card :=
    tsum_fintype _
  rw [strictBgGenPoly_def,
    Fintype.sum_equiv e
      (fun μ ↦ q ^ μ.1.card)
      (fun π ↦ q ^ (2 * k ^ 2 - k).toNat * (q ^ 2) ^ π.1.card)
      fun μ ↦ by
        dsimp only [e, Equiv.trans_apply, eSwap, Equiv.coe_fn_mk]
        rw [card_berkovichUncuBoxEquiv hν N k μ, pow_add, pow_mul],
    ← Finset.mul_sum, ← hts,
    YoungDiagram.tsum_pow_card_colLen_le_and_rowLen_le (q ^ 2)
      ((N : ℤ) + (ν : ℤ) - k) ((N : ℤ) + k)]
  have hsum : ((N : ℤ) + (ν : ℤ) - k) + ((N : ℤ) + k) = ((2 * N + ν : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hsum]

/-- Field form of Berkovich–Uncu's bounded strict-partition identity with integer exponent
`q ^ (2 * k ^ 2 - k)`. -/
theorem strictBgGenPoly_two_mul_add_zpow {K : Type*} [Field K] (q : K) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ) :
    strictBgGenPoly q (2 * N + ν) k =
      q ^ (2 * k ^ 2 - k) *
        CylindricPartition.qBinomZ (q ^ 2) ((2 * N + ν : ℕ) : ℤ) ((N : ℤ) + k) := by
  rw [zpow_two_mul_sq_sub]
  exact strictBgGenPoly_two_mul_add q hν N k

/-- `QAnalogue.qBinom` specialization of Berkovich–Uncu's bounded strict-partition identity when
`-N ≤ k` over any commutative ring `R`. -/
theorem strictBgGenPoly_two_mul_add_qBinom {R : Type*} [CommRing R] (q : R) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) {k : ℤ} (hk : -(N : ℤ) ≤ k) :
    strictBgGenPoly q (2 * N + ν) k =
      q ^ (2 * k ^ 2 - k).toNat *
        QAnalogue.qBinom (q ^ 2) (2 * N + ν) ((N : ℤ) + k).toNat := by
  rw [strictBgGenPoly_two_mul_add q hν N k,
    CylindricPartition.qBinomZ_of_nonneg (q ^ 2) (by omega) (by omega), Int.toNat_natCast]

/-- Field `QAnalogue.qBinom` specialization of Berkovich–Uncu's bounded strict-partition identity
when `-N ≤ k`. -/
theorem strictBgGenPoly_two_mul_add_qBinom_zpow {K : Type*} [Field K] (q : K) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) {k : ℤ} (hk : -(N : ℤ) ≤ k) :
    strictBgGenPoly q (2 * N + ν) k =
      q ^ (2 * k ^ 2 - k) *
        QAnalogue.qBinom (q ^ 2) (2 * N + ν) ((N : ℤ) + k).toNat := by
  rw [zpow_two_mul_sq_sub]
  exact strictBgGenPoly_two_mul_add_qBinom q hν N hk

/-- Formal power series form of Berkovich–Uncu's bounded strict-partition identity in `R⟦X⟧`. -/
theorem strictBgBoundedPowerSeries_two_mul_add (R : Type*) [CommRing R] {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ) :
    strictBgBoundedPowerSeries R (2 * N + ν) k =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - k).toNat *
        CylindricPartition.qBinomZ ((PowerSeries.X : R⟦X⟧) ^ 2)
          ((2 * N + ν : ℕ) : ℤ) ((N : ℤ) + k) := by
  rw [strictBgBoundedPowerSeries_eq_strictBgGenPoly]
  exact strictBgGenPoly_two_mul_add (PowerSeries.X : R⟦X⟧) hν N k

/-! ### Section 3: Analytic Partition Series, Unbounded BG-Rank Identity, and $k = 0$ -/

private theorem one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) : 1 - q ^ (m + 1) ≠ 0 := fun h ↦ by
  have hlt := (norm_pow q (m + 1)).trans_lt (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m))
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private theorem qBinom_eq_qPochhammer_div_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m n : ℕ} (hnm : n ≤ m) :
    QAnalogue.qBinom q m n =
      TauCeti.qPochhammer q q m /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (m - n)) := by
  have hne : ∀ j : ℕ, 1 - q ^ (j + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq
  have hz := qBinomZ_eq_qPochhammer_div hne (m : ℤ) (n : ℤ)
  rw [CylindricPartition.qBinomZ_of_nonneg q (Int.natCast_nonneg m) (Int.natCast_nonneg n),
    Int.toNat_natCast, Int.toNat_natCast,
    ite_eq_left ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr hnm⟩] at hz
  rw [show ((m : ℤ) - (n : ℤ)).toNat = m - n by omega] at hz
  exact hz

/-- Absolute summability of `w ^ μ.card` over all `YoungDiagram`s when `‖w‖ < 1`. -/
theorem summable_norm_pow_card_youngDiagram {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun μ : YoungDiagram ↦ ‖w ^ μ.card‖) := by
  set r : ℝ := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg w
  have hr : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg hr0] using hw
  have hpos_fin : ∀ m : ℕ, 0 < TauCeti.qPochhammer r r m :=
    fun m ↦ TauCeti.qPochhammer_pos hw hr0 hw.le m
  have hanti : Antitone (TauCeti.qPochhammer r r) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    refine mul_le_of_le_one_right (hpos_fin m).le ?_
    have hnn : 0 ≤ r * r ^ m := mul_nonneg hr0 (pow_nonneg hr0 m)
    linarith
  have hinf_le : ∀ m : ℕ, TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r m := fun m ↦
    hanti.le_of_tendsto (TauCeti.tendsto_qPochhammer hr r) m
  have hinf_ne : TauCeti.qPochhammerInf r r ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr hr
  have hinf_nonneg : 0 ≤ TauCeti.qPochhammerInf r r :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hr r)
      (Filter.Eventually.of_forall fun m ↦ (hpos_fin m).le)
  have hinf_pos : 0 < TauCeti.qPochhammerInf r r := lt_of_le_of_ne hinf_nonneg hinf_ne.symm
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (TauCeti.qPochhammerInf r r)⁻¹) fun s ↦ ?_
  let M : ℕ := max (s.sup fun μ ↦ μ.colLen 0) (s.sup fun μ ↦ μ.rowLen 0)
  let emb : {μ // μ ∈ s} → YoungDiagram.BoxDiagram M M := fun x ↦
    ⟨x.1, YoungDiagram.fitsInBox_iff.mpr
      ⟨(Finset.le_sup (f := fun μ : YoungDiagram ↦ μ.colLen 0) x.2).trans (le_max_left _ _),
       (Finset.le_sup (f := fun μ : YoungDiagram ↦ μ.rowLen 0) x.2).trans (le_max_right _ _)⟩⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (fun ν : YoungDiagram.BoxDiagram M M ↦ ν.1) h)
  have hsum_le : ∑ μ ∈ s, ‖w ^ μ.card‖ ≤ ∑ ν : YoungDiagram.BoxDiagram M M, r ^ ν.1.card := by
    calc ∑ μ ∈ s, ‖w ^ μ.card‖
        = ∑ x ∈ s.attach, (fun ν : YoungDiagram.BoxDiagram M M ↦ r ^ ν.1.card) (emb x) := by
          rw [← Finset.sum_attach]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [emb, norm_pow, r]
      _ = ∑ ν ∈ s.attach.image emb, r ^ ν.1.card :=
          (Finset.sum_image (f := fun ν : YoungDiagram.BoxDiagram M M ↦ r ^ ν.1.card)
            (s := s.attach) hinj.injOn).symm
      _ ≤ ∑ ν : YoungDiagram.BoxDiagram M M, r ^ ν.1.card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg hr0 _
  have hpoch_bound : ∀ (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ),
      0 ≤ TauCeti.qPochhammer a r m ∧ TauCeti.qPochhammer a r m ≤ 1 := by
    intro a ha0 ha1 m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      have hrm0 : 0 ≤ a * r ^ m := mul_nonneg ha0 (pow_nonneg hr0 m)
      have hrm1 : a * r ^ m ≤ 1 :=
        (mul_le_of_le_one_right ha0 (pow_le_one₀ hr0 hw.le)).trans ha1
      exact ⟨mul_nonneg ih.1 (by linarith),
        (mul_le_of_le_one_right ih.1 (by linarith)).trans ih.2⟩
  have hshift_le : TauCeti.qPochhammer (r * r ^ M) r M ≤ 1 :=
    (hpoch_bound (r * r ^ M) (mul_nonneg hr0 (pow_nonneg hr0 M))
      ((mul_le_of_le_one_right hr0 (pow_le_one₀ hr0 hw.le)).trans hw.le) M).2
  have hqbin_eq : QAnalogue.qBinom r (M + M) M =
      TauCeti.qPochhammer (r * r ^ M) r M / TauCeti.qPochhammer r r M := by
    rw [qBinom_eq_qPochhammer_div_of_norm_lt_one hr (Nat.le_add_left M M),
      Nat.add_sub_cancel, TauCeti.qPochhammer_add, mul_div_mul_left _ _ (hpos_fin M).ne']
  calc ∑ μ ∈ s, ‖w ^ μ.card‖
      ≤ QAnalogue.qBinom r (M + M) M :=
        hsum_le.trans_eq (YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom r M M)
    _ = TauCeti.qPochhammer (r * r ^ M) r M / TauCeti.qPochhammer r r M := hqbin_eq
    _ ≤ 1 / TauCeti.qPochhammer r r M :=
        div_le_div_of_nonneg_right hshift_le (hpos_fin M).le
    _ = (TauCeti.qPochhammer r r M)⁻¹ := one_div _
    _ ≤ (TauCeti.qPochhammerInf r r)⁻¹ :=
        inv_anti₀ hinf_pos (hinf_le M)

/-- Summability of `w ^ μ.card` over `YoungDiagram` for `‖w‖ < 1`. -/
theorem summable_pow_card_youngDiagram {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun μ : YoungDiagram ↦ w ^ μ.card) :=
  (summable_norm_pow_card_youngDiagram hw).of_norm

/-- Euler's unrestricted partition generating series over `YoungDiagram`:
$\sum_{\mu} w^{|\mu|} = 1 / (w; w)_\infty$ for `‖w‖ < 1`. -/
theorem hasSum_pow_card_youngDiagram {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun μ : YoungDiagram ↦ w ^ μ.card) (1 / TauCeti.qPochhammerInf w w) := by
  classical
  have hsum := (summable_pow_card_youngDiagram hw).hasSum
  let boxEmb (M : ℕ) : YoungDiagram.BoxDiagram M M ↪ YoungDiagram :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let S (M : ℕ) : Finset YoungDiagram := Finset.univ.map (boxEmb M)
  have hS_atTop : Filter.Tendsto S Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun s ↦ Filter.eventually_atTop.mpr
      ⟨max (s.sup fun μ ↦ μ.colLen 0) (s.sup fun μ ↦ μ.rowLen 0), fun M hM μ hμ ↦
        Finset.mem_map.mpr ⟨⟨μ, YoungDiagram.fitsInBox_iff.mpr
          ⟨(Finset.le_sup (f := fun x : YoungDiagram ↦ x.colLen 0) hμ).trans
            ((le_max_left _ _).trans hM),
           (Finset.le_sup (f := fun x : YoungDiagram ↦ x.rowLen 0) hμ).trans
            ((le_max_right _ _).trans hM)⟩⟩, Finset.mem_univ _, rfl⟩⟩
  have htend1 : Filter.Tendsto (fun M : ℕ ↦ ∑ μ ∈ S M, w ^ μ.card)
      Filter.atTop (nhds (∑' μ : YoungDiagram, w ^ μ.card)) :=
    hsum.comp hS_atTop
  have hinf_ne : TauCeti.qPochhammerInf w w ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hw hw
  have htend_q : Filter.Tendsto (TauCeti.qPochhammer w w) Filter.atTop
      (nhds (TauCeti.qPochhammerInf w w)) :=
    TauCeti.tendsto_qPochhammer hw w
  have htend_2m : Filter.Tendsto (fun M : ℕ ↦ TauCeti.qPochhammer w w (M + M))
      Filter.atTop (nhds (TauCeti.qPochhammerInf w w)) :=
    htend_q.comp
      (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun M hM ↦ by omega⟩)
  have htend_den : Filter.Tendsto
      (fun M : ℕ ↦ TauCeti.qPochhammer w w M * TauCeti.qPochhammer w w M)
      Filter.atTop (nhds (TauCeti.qPochhammerInf w w * TauCeti.qPochhammerInf w w)) :=
    htend_q.mul htend_q
  have hlim_eq : TauCeti.qPochhammerInf w w /
      (TauCeti.qPochhammerInf w w * TauCeti.qPochhammerInf w w) =
      1 / TauCeti.qPochhammerInf w w := by
    field_simp
  have htend2 : Filter.Tendsto (fun M : ℕ ↦ ∑ μ ∈ S M, w ^ μ.card)
      Filter.atTop (nhds (1 / TauCeti.qPochhammerInf w w)) := by
    have hdiv := hlim_eq ▸ htend_2m.div htend_den (mul_ne_zero hinf_ne hinf_ne)
    refine hdiv.congr fun M ↦ ?_
    have hsum_box : ∑ μ ∈ S M, w ^ μ.card = QAnalogue.qBinom w (M + M) M := by
      rw [Finset.sum_map]
      exact YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom w M M
    rw [hsum_box, qBinom_eq_qPochhammer_div_of_norm_lt_one hw (Nat.le_add_left M M),
      Nat.add_sub_cancel]
    rfl
  rw [← tendsto_nhds_unique htend1 htend2]
  exact hsum

/-- `tsum` evaluation of `w ^ μ.card` over `YoungDiagram` for `‖w‖ < 1`. -/
theorem tsum_pow_card_youngDiagram {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' μ : YoungDiagram, w ^ μ.card) = 1 / TauCeti.qPochhammerInf w w :=
  (hasSum_pow_card_youngDiagram hw).tsum_eq

private theorem norm_sq_lt_one_complex {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private theorem hasSum_shifted_bgRank {q : ℂ} (hq : ‖q‖ < 1) (k : ℤ) :
    HasSum (fun S : {S : ShiftedYoungDiagram // bgRank S.shape = k} ↦ q ^ S.1.card)
      (q ^ (2 * k ^ 2 - k) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_complex hq
  have hmul := (hasSum_pow_card_youngDiagram hq2).mul_left (q ^ (2 * k ^ 2 - k))
  rw [← mul_div_assoc, mul_one] at hmul
  refine ((Equiv.hasSum_iff (fuTangFiberEquiv k)).mpr hmul).congr_fun fun S ↦ ?_
  dsimp only [Function.comp_apply]
  have hcard := card_eq_fuTangStrictEquiv S.1
  rw [S.2, ← fuTangFiberEquiv_apply k S] at hcard
  have hnat : S.1.card = (2 * k ^ 2 - k).toNat + 2 * (fuTangFiberEquiv k S).card := by
    have hnonneg := nonneg_two_mul_sq_sub k
    omega
  rw [hnat, pow_add, pow_mul, zpow_two_mul_sq_sub]

/-- **Fu–Tang / Vandervelde strict-partition BG-rank generating series** (`HasSum` form):
for `q : ℂ` with `‖q‖ < 1` and any `k : ℤ`,
$\sum_{n=0}^{\infty} p_k^d(n) q^n = \frac{q^{2k^2 - k}}{(q^2; q^2)_\infty}$. -/
theorem hasSum_strictBgCount {q : ℂ} (hq : ‖q‖ < 1) (k : ℤ) :
    HasSum (fun n : ℕ ↦ (strictBgCount k n : ℂ) * q ^ n)
      (q ^ (2 * k ^ 2 - k) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hfib := (hasSum_shifted_bgRank hq k).tsum_fiberwise (fun S ↦ S.1.card)
  refine hfib.congr_fun fun n ↦ ?_
  have hcongr :
      (∑' S : (fun S : {S : ShiftedYoungDiagram // bgRank S.shape = k} ↦ S.1.card) ⁻¹' {n},
          q ^ S.1.1.card) =
        ∑' _ : (fun S : {S : ShiftedYoungDiagram // bgRank S.shape = k} ↦ S.1.card) ⁻¹' {n},
          q ^ n :=
    tsum_congr fun S ↦ by
      have hS : S.1.1.card = n := Set.mem_singleton_iff.mp S.2
      rw [hS]
  rw [hcongr, tsum_const, nsmul_eq_mul, strictBgCount_eq_card_shifted]
  refine congrArg (fun m : ℕ ↦ (m : ℂ) * q ^ n) ?_
  exact Nat.card_congr
    ⟨fun S ↦ ⟨S.1, Set.mem_singleton_iff.mp S.2⟩,
     fun S ↦ ⟨S.1, Set.mem_singleton_iff.mpr S.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Summability of the strict-partition BG-rank generating series for `‖q‖ < 1`. -/
theorem summable_strictBgCount {q : ℂ} (hq : ‖q‖ < 1) (k : ℤ) :
    Summable (fun n : ℕ ↦ (strictBgCount k n : ℂ) * q ^ n) :=
  (hasSum_strictBgCount hq k).summable

/-- **Fu–Tang / Vandervelde strict-partition BG-rank generating series** (`tsum` form):
for `q : ℂ` with `‖q‖ < 1` and any `k : ℤ`,
$\sum_{n=0}^{\infty} p_k^d(n) q^n = \frac{q^{2k^2 - k}}{(q^2; q^2)_\infty}$. -/
theorem tsum_strictBgCount {q : ℂ} (hq : ‖q‖ < 1) (k : ℤ) :
    (∑' n : ℕ, (strictBgCount k n : ℂ) * q ^ n) =
      q ^ (2 * k ^ 2 - k) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  (hasSum_strictBgCount hq k).tsum_eq

/-- $N \to \infty$ limit of Berkovich–Uncu's bounded identity: for `q : ℂ` with `‖q‖ < 1`,
`ν ∈ {0, 1}`, and any `k : ℤ`,
$\lim_{N \to \infty} B_{2N + \nu}(k, q) = \frac{q^{2k^2 - k}}{(q^2; q^2)_\infty}$. -/
theorem tendsto_strictBgGenPoly_atTop {q : ℂ} (hq : ‖q‖ < 1) {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (k : ℤ) :
    Filter.Tendsto (fun N : ℕ ↦ strictBgGenPoly q (2 * N + ν) k)
      Filter.atTop (nhds (q ^ (2 * k ^ 2 - k) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_complex hq
  have hinf_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have htend_q := TauCeti.tendsto_qPochhammer hq2 (q ^ 2)
  have htend_num : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N + ν))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) := by
    refine htend_q.comp (Filter.tendsto_atTop.mpr fun b ↦ ?_)
    exact Filter.eventually_atTop.mpr ⟨b, fun N hN ↦ by omega⟩
  have htend_lo : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + k).toNat)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) := by
    refine htend_q.comp (Filter.tendsto_atTop.mpr fun b ↦ ?_)
    exact Filter.eventually_atTop.mpr ⟨b + k.natAbs, fun N hN ↦ by omega⟩
  have htend_hi : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + (ν : ℤ) - k).toNat)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) := by
    refine htend_q.comp (Filter.tendsto_atTop.mpr fun b ↦ ?_)
    exact Filter.eventually_atTop.mpr ⟨b + k.natAbs, fun N hN ↦ by omega⟩
  have htend_quot : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N + ν) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + k).toNat *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + (ν : ℤ) - k).toNat))
      Filter.atTop (nhds (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) := by
    have hlim : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
        1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
      field_simp
    rw [← hlim]
    exact htend_num.div (htend_lo.mul htend_hi) (mul_ne_zero hinf_ne hinf_ne)
  have htend_prod := (tendsto_const_nhds (x := q ^ (2 * k ^ 2 - k))).mul htend_quot
  rw [← mul_div_assoc, mul_one] at htend_prod
  refine htend_prod.congr' (Filter.eventually_atTop.mpr ⟨k.natAbs, fun N hN ↦ ?_⟩)
  dsimp only
  rw [strictBgGenPoly_two_mul_add_qBinom_zpow q hν N (by omega),
    qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 (by omega),
    show (2 * N + ν) - ((N : ℤ) + k).toNat = ((N : ℤ) + (ν : ℤ) - k).toNat by omega]

/-- Formal power series identity for the unbounded strict-partition BG-rank generating function in
`R⟦X⟧`:
$\sum_{n=0}^{\infty} p_k^d(n) X^n = X^{2k^2 - k} \prod_{m=1}^{\infty} (1 - X^{2m})^{-1}$. -/
theorem strictBgPowerSeries_eq (R : Type*) [CommRing R] (k : ℤ) :
    strictBgPowerSeries R k =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - k).toNat *
        PowerSeries.expand 2 (by decide) (Nat.Partition.partitionSeries R) := by
  ext n
  rw [coeff_strictBgPowerSeries, strictBgCount_eq_card_shifted, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [PowerSeries.coeff_expand 2 (by decide)]
    split_ifs with hdvd
    · rw [Nat.Partition.coeff_partitionSeries]
      congr 1
      let s : ℕ := (n - (2 * k ^ 2 - k).toNat) / 2
      have hs : 2 * s + (2 * k ^ 2 - k).toNat = n := by
        obtain ⟨t, ht⟩ := hdvd
        dsimp only [s]
        rw [ht, Nat.mul_div_cancel_left _ (by decide)]
        omega
      let e : {S : {S : ShiftedYoungDiagram // bgRank S.shape = k} // S.1.card = n} ≃
          s.Partition :=
        { toFun := fun S ↦
            ((fuTangFiberEquiv k S.1).toPartition (by
              have hcard := card_eq_fuTangStrictEquiv S.1.1
              rw [S.1.2, S.2, ← fuTangFiberEquiv_apply k S.1] at hcard
              have hnonneg := nonneg_two_mul_sq_sub k
              omega))
          invFun := fun p ↦
            ⟨(fuTangFiberEquiv k).symm (YoungDiagram.ofPartition p), by
              have hcard := card_eq_fuTangStrictEquiv
                ((fuTangFiberEquiv k).symm (YoungDiagram.ofPartition p)).1
              rw [((fuTangFiberEquiv k).symm (YoungDiagram.ofPartition p)).2,
                ← fuTangFiberEquiv_apply k, Equiv.apply_symm_apply,
                YoungDiagram.card_ofPartition] at hcard
              have hnonneg := nonneg_two_mul_sq_sub k
              omega⟩
          left_inv := fun S ↦ by
            apply Subtype.ext; dsimp only
            rw [YoungDiagram.ofPartition_toPartition]
            exact (fuTangFiberEquiv k).left_inv S.1
          right_inv := fun p ↦ by
            dsimp only
            have heq : fuTangFiberEquiv k ((fuTangFiberEquiv k).symm
                (YoungDiagram.ofPartition p)) = YoungDiagram.ofPartition p :=
              (fuTangFiberEquiv k).right_inv (YoungDiagram.ofPartition p)
            apply YoungDiagram.ofPartition_injective
            rw [YoungDiagram.ofPartition_toPartition, heq] }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    · have hempty : IsEmpty
          {S : {S : ShiftedYoungDiagram // bgRank S.shape = k} // S.1.card = n} :=
        ⟨fun S ↦ hdvd ⟨(fuTangFiberEquiv k S.1).card, by
          have hcard := card_eq_fuTangStrictEquiv S.1.1
          rw [S.1.2, S.2, ← fuTangFiberEquiv_apply k S.1] at hcard
          have hnonneg := nonneg_two_mul_sq_sub k
          omega⟩⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · have hempty : IsEmpty
        {S : {S : ShiftedYoungDiagram // bgRank S.shape = k} // S.1.card = n} :=
      ⟨fun S ↦ hkn (by
        have hcard := card_eq_fuTangStrictEquiv S.1.1
        rw [S.1.2, S.2] at hcard
        have hnonneg := nonneg_two_mul_sq_sub k
        omega)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- **Vandervelde's `k = 0` identity** (`HasSum` form): for `q : ℂ` with `‖q‖ < 1`,
$\sum_{n=0}^{\infty} p_0^d(n) q^n = \frac{1}{(q^2; q^2)_\infty}$. -/
theorem hasSum_strictBgCount_zero {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (strictBgCount 0 n : ℂ) * q ^ n)
      (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have h := hasSum_strictBgCount hq 0
  simpa using h

/-- Summability of the $k = 0$ strict-partition BG-rank generating series for `‖q‖ < 1`. -/
theorem summable_strictBgCount_zero {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (strictBgCount 0 n : ℂ) * q ^ n) :=
  (hasSum_strictBgCount_zero hq).summable

/-- **Vandervelde's `k = 0` identity** (`tsum` form): for `q : ℂ` with `‖q‖ < 1`,
$\sum_{n=0}^{\infty} p_0^d(n) q^n = \frac{1}{(q^2; q^2)_\infty}$. -/
theorem tsum_strictBgCount_zero {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (strictBgCount 0 n : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  (hasSum_strictBgCount_zero hq).tsum_eq

/-- Balanced-partition phrasing (`partitionVanderveldeChar p = 0`) of Vandervelde's identity
(`HasSum` form) for `‖q‖ < 1`. -/
theorem hasSum_strictVanderveldeChar_zero {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.card {p : n.Partition //
        p ∈ Nat.Partition.distincts n ∧ partitionVanderveldeChar p = 0} : ℂ) * q ^ n)
      (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have h := hasSum_strictBgCount_zero hq
  refine h.congr_fun fun n ↦ ?_
  rw [strictBgCount_eq_vanderveldeChar_neg 0 n, neg_zero]

/-- Balanced-partition phrasing (`partitionVanderveldeChar p = 0`) of Vandervelde's identity (`tsum`
form) for `‖q‖ < 1`. -/
theorem tsum_strictVanderveldeChar_zero {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.card {p : n.Partition //
        p ∈ Nat.Partition.distincts n ∧ partitionVanderveldeChar p = 0} : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  (hasSum_strictVanderveldeChar_zero hq).tsum_eq

/-- Formal power series specialization of `strictBgPowerSeries_eq` at `k = 0`. -/
theorem strictBgPowerSeries_zero (R : Type*) [CommRing R] :
    strictBgPowerSeries R 0 =
      PowerSeries.expand 2 (by decide) (Nat.Partition.partitionSeries R) := by
  have h := strictBgPowerSeries_eq R 0
  simpa using h

/-! ### Section 4: Total Sum Over $k$, $(-q; q)_{2N + \nu}$, and Algebraic Field Corollary -/

private def strictRowLeEquiv (M : ℕ) :
    {μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} // μ.1.rowLen 0 ≤ M} ≃
      {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M} where
  toFun μ := ⟨μ.1.1, μ.1.2.1, μ.2⟩
  invFun ν := ⟨⟨ν.1, ν.2.1, ν.2.2.trans (Nat.le_succ M)⟩, ν.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem isStrictPartition_eraseFirstRow {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    μ.eraseFirstRow.IsStrictPartition := by
  rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
  intro i hi
  rw [YoungDiagram.rowLen_eraseFirstRow] at hi
  rw [YoungDiagram.rowLen_eraseFirstRow, YoungDiagram.rowLen_eraseFirstRow]
  exact (YoungDiagram.isStrictPartition_iff.mp hμ) (i + 1) (i + 2) (Nat.lt_succ_self (i + 1)) hi

private theorem isStrictPartition_insertRow_of_rowLen_zero_lt {ν : YoungDiagram} {m : ℕ}
    (hν : ν.IsStrictPartition) (hm : ν.rowLen 0 < m) :
    (ν.insertRow m).IsStrictPartition := by
  rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
  intro i hi
  rcases i with _ | i
  · rw [YoungDiagram.rowLen_insertRow_zero_of_le hm.le, YoungDiagram.rowLen_insertRow_succ hm.le]
    exact hm
  · rw [YoungDiagram.rowLen_insertRow_succ hm.le] at hi ⊢
    rw [YoungDiagram.rowLen_insertRow_succ hm.le]
    exact (YoungDiagram.isStrictPartition_iff.mp hν) i (i + 1) (Nat.lt_succ_self i) hi

private def strictRowTopMaxEquiv (M : ℕ) :
    {μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} // ¬ μ.1.rowLen 0 ≤ M} ≃
      {ν : YoungDiagram // ν.IsStrictPartition ∧ ν.rowLen 0 ≤ M} where
  toFun μ := ⟨μ.1.1.eraseFirstRow, isStrictPartition_eraseFirstRow μ.1.2.1, by
    rw [YoungDiagram.rowLen_eraseFirstRow, Nat.zero_add]
    have h0 := μ.1.2.2
    have hgt := Nat.lt_of_not_ge μ.2
    have hlt := (YoungDiagram.isStrictPartition_iff.mp μ.1.2.1) 0 1 Nat.one_pos (by omega)
    omega⟩
  invFun ν := ⟨⟨ν.1.insertRow (M + 1),
    isStrictPartition_insertRow_of_rowLen_zero_lt ν.2.1 (Nat.lt_succ_of_le ν.2.2),
    by rw [YoungDiagram.rowLen_insertRow_zero_of_le (ν.2.2.trans (Nat.le_succ M))]⟩, by
    change ¬ (ν.1.insertRow (M + 1)).rowLen 0 ≤ M
    rw [YoungDiagram.rowLen_insertRow_zero_of_le (ν.2.2.trans (Nat.le_succ M))]
    omega⟩
  left_inv μ := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    have htop : μ.1.1.rowLen 0 = M + 1 := by
      have h1 := μ.1.2.2
      have h2 := μ.2
      omega
    have hins := YoungDiagram.insertRow_eraseFirstRow μ.1.1
    rwa [htop] at hins
  right_inv ν := Subtype.ext (YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le
    (ν.2.2.trans (Nat.le_succ M)))

/-- Generating polynomial for strict partitions with parts at most `M` over any commutative
ring `R`: $\sum_{\mu \in \mathcal{D}, \mu_0 \le M} q^{|\mu|} = (-q; q)_M$. -/
theorem sum_pow_card_strict_rowLen_le {R : Type*} [CommRing R] (q : R) (M : ℕ) :
    ∑ μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M}, q ^ μ.1.card =
      TauCeti.qPochhammer (-q) q M := by
  classical
  induction M with
  | zero =>
    rw [TauCeti.qPochhammer_zero]
    let botEl : {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ 0} :=
      ⟨⊥, YoungDiagram.isStrictPartition_bot, by simp⟩
    refine (Finset.sum_eq_single botEl
      (fun μ _ hne ↦ absurd ?_ hne) (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · apply Subtype.ext
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      have h0 : μ.1.rowLen 0 = 0 := Nat.le_zero.mp μ.2.2
      have hle := μ.1.rowLen_anti 0 i i.zero_le
      dsimp only [botEl]
      rw [YoungDiagram.rowLen_bot]
      omega
    · dsimp only [botEl]
      rw [YoungDiagram.card_eq_sum_range_rowLen ⊥ (by simp), Finset.sum_range_zero, pow_zero]
  | succ M ih =>
    have hsplit := (Fintype.sum_equiv
      (Equiv.sumCompl (fun μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} ↦
        μ.1.rowLen 0 ≤ M))
      (Sum.elim
        (fun μ : {μ : {μ : YoungDiagram //
            μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} // μ.1.rowLen 0 ≤ M} ↦ q ^ μ.1.1.card)
        (fun μ : {μ : {μ : YoungDiagram //
            μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} // ¬ μ.1.rowLen 0 ≤ M} ↦ q ^ μ.1.1.card))
      (fun μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} ↦ q ^ μ.1.card)
      (fun s ↦ by rcases s with _ | _ <;> rfl)).symm
    rw [hsplit, Fintype.sum_sum_type]
    have hle : ∑ μ : {μ : {μ : YoungDiagram //
          μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} // μ.1.rowLen 0 ≤ M}, q ^ μ.1.1.card =
        TauCeti.qPochhammer (-q) q M := by
      rw [Fintype.sum_equiv (strictRowLeEquiv M)
        (fun μ ↦ q ^ μ.1.1.card) (fun ν ↦ q ^ ν.1.card) (fun _ ↦ rfl), ih]
    have hgt : ∑ μ : {μ : {μ : YoungDiagram //
          μ.IsStrictPartition ∧ μ.rowLen 0 ≤ M + 1} // ¬ μ.1.rowLen 0 ≤ M}, q ^ μ.1.1.card =
        TauCeti.qPochhammer (-q) q M * q ^ (M + 1) := by
      rw [Fintype.sum_equiv (strictRowTopMaxEquiv M)
          (fun μ ↦ q ^ μ.1.1.card) (fun ν ↦ q ^ ν.1.card * q ^ (M + 1)) fun μ ↦ by
            have htop : μ.1.1.rowLen 0 = M + 1 := by
              have h1 := μ.1.2.2
              have h2 := μ.2
              omega
            have hcard := YoungDiagram.card_eraseFirstRow_add_rowLen_zero μ.1.1
            rw [htop] at hcard
            dsimp only [strictRowTopMaxEquiv, Equiv.coe_fn_mk]
            rw [← hcard, pow_add],
        ← Finset.sum_mul, ih]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [hle, hgt, TauCeti.qPochhammer_succ]
    ring

/-- Equivalent formulation of `sum_pow_card_strict_rowLen_le` on `YoungDiagram.StrictBoxDiagram`. -/
theorem sum_pow_card_strictBoxDiagram {R : Type*} [CommRing R] (q : R) (M : ℕ) :
    ∑ μ : YoungDiagram.StrictBoxDiagram M, q ^ μ.1.card = TauCeti.qPochhammer (-q) q M := by
  rw [← Fintype.sum_equiv (strictRowLenLeEquivStrictBox M)
    (fun μ ↦ q ^ μ.1.card) (fun σ ↦ q ^ σ.1.card) (fun _ ↦ rfl)]
  exact sum_pow_card_strict_rowLen_le q M

private def strictRowLenLeEquivSigmaBg {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    {μ : YoungDiagram // μ.IsStrictPartition ∧ μ.rowLen 0 ≤ 2 * N + ν} ≃
      Σ k : Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
        {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k.1 ∧ μ.rowLen 0 ≤ 2 * N + ν} where
  toFun μ :=
    ⟨⟨bgRank μ.1, bgRank_mem_Icc_of_rowLen_zero_le hν N μ.2.2⟩,
      ⟨μ.1, μ.2.1, rfl, μ.2.2⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨k, hk⟩, ⟨μ, hstrict, hbg, hrow⟩⟩ ↦ by
    dsimp only at hbg
    subst hbg
    rfl

/-- Summing `strictBgGenPoly q (2 * N + ν) k` over $k \in [-N, N + \nu]$ recovers
$(-q; q)_{2N + \nu}$ over any commutative ring `R`. -/
theorem sum_strictBgGenPoly_two_mul_add_eq_qPochhammer_neg {R : Type*} [CommRing R] (q : R)
    {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)), strictBgGenPoly q (2 * N + ν) k =
      TauCeti.qPochhammer (-q) q (2 * N + ν) := by
  have hsig :
      (∑ x : Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
          ∑ μ : {μ : YoungDiagram //
            μ.IsStrictPartition ∧ bgRank μ = x.1 ∧ μ.rowLen 0 ≤ 2 * N + ν}, q ^ μ.1.card) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)), strictBgGenPoly q (2 * N + ν) k := by
    simp_rw [← strictBgGenPoly_def]
    exact Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)))
      (fun k ↦ strictBgGenPoly q (2 * N + ν) k)
  rw [← sum_pow_card_strict_rowLen_le q (2 * N + ν),
    Fintype.sum_equiv (strictRowLenLeEquivSigmaBg hν N)
      (fun μ ↦ q ^ μ.1.card)
      (fun x ↦ q ^ x.2.1.card) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  exact hsig.symm

/-- Finite sum identity over any commutative ring `R`:
$\sum_{k=-N}^{N+\nu} q^{2k^2 - k} \binom{2N+\nu}{N+k}_{q^2} = (-q; q)_{2N+\nu}$
in `CylindricPartition.qBinomZ` form. -/
theorem sum_qBinomZ_two_mul_add_eq_qPochhammer_neg {R : Type*} [CommRing R] (q : R) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      q ^ (2 * k ^ 2 - k).toNat *
        CylindricPartition.qBinomZ (q ^ 2) ((2 * N + ν : ℕ) : ℤ) ((N : ℤ) + k) =
      TauCeti.qPochhammer (-q) q (2 * N + ν) := by
  rw [← sum_strictBgGenPoly_two_mul_add_eq_qPochhammer_neg q hν N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (strictBgGenPoly_two_mul_add q hν N k).symm

/-- Finite sum identity over any commutative ring `R` in `QAnalogue.qBinom` form:
$\sum_{k=-N}^{N+\nu} q^{2k^2 - k} \binom{2N+\nu}{N+k}_{q^2} = (-q; q)_{2N+\nu}$. -/
theorem sum_qBinom_two_mul_add_eq_qPochhammer_neg {R : Type*} [CommRing R] (q : R) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      q ^ (2 * k ^ 2 - k).toNat *
        QAnalogue.qBinom (q ^ 2) (2 * N + ν) ((N : ℤ) + k).toNat =
      TauCeti.qPochhammer (-q) q (2 * N + ν) := by
  rw [← sum_strictBgGenPoly_two_mul_add_eq_qPochhammer_neg q hν N]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact (strictBgGenPoly_two_mul_add_qBinom q hν N hk.1).symm

/-- Field form with integer exponent `q ^ (2 * k ^ 2 - k)` and `CylindricPartition.qBinomZ`:
$\sum_{k=-N}^{N+\nu} q^{2k^2 - k} \binom{2N+\nu}{N+k}_{q^2} = (-q; q)_{2N+\nu}$. -/
theorem sum_qBinomZ_zpow_eq_qPochhammer_neg {K : Type*} [Field K] (q : K) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      q ^ (2 * k ^ 2 - k) *
        CylindricPartition.qBinomZ (q ^ 2) ((2 * N + ν : ℕ) : ℤ) ((N : ℤ) + k) =
      TauCeti.qPochhammer (-q) q (2 * N + ν) := by
  rw [← sum_qBinomZ_two_mul_add_eq_qPochhammer_neg q hν N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_two_mul_sq_sub]

/-- Field form with integer exponent `q ^ (2 * k ^ 2 - k)` and `QAnalogue.qBinom`. -/
theorem sum_qBinom_zpow_eq_qPochhammer_neg {K : Type*} [Field K] (q : K) {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      q ^ (2 * k ^ 2 - k) *
        QAnalogue.qBinom (q ^ 2) (2 * N + ν) ((N : ℤ) + k).toNat =
      TauCeti.qPochhammer (-q) q (2 * N + ν) := by
  rw [← sum_qBinom_two_mul_add_eq_qPochhammer_neg q hν N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_two_mul_sq_sub]

/-- Product identity $(q; q)_M (-q; q)_M = (q^2; q^2)_M$ over any commutative ring `R`. -/
theorem qPochhammer_mul_qPochhammer_neg {R : Type*} [CommRing R] (q : R) (M : ℕ) :
    TauCeti.qPochhammer q q M * TauCeti.qPochhammer (-q) q M =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
    calc
      (TauCeti.qPochhammer q q M * (1 - q * q ^ M)) *
          (TauCeti.qPochhammer (-q) q M * (1 - -q * q ^ M))
        = (TauCeti.qPochhammer q q M * TauCeti.qPochhammer (-q) q M) *
            ((1 - q * q ^ M) * (1 + q * q ^ M)) := by ring
      _ = TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * (1 - q ^ 2 * (q ^ 2) ^ M) := by
          rw [ih]
          have hsq : (q * q ^ M) * (q * q ^ M) = q ^ 2 * (q ^ 2) ^ M := by
            rw [← pow_succ', ← pow_mul]
            ring
          linear_combination -TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * hsq

/-- General-field algebraic deduction of the finite BG-rank reciprocal $q$-Pochhammer sum:
over any field `K` and `q : K` satisfying `∀ j : ℕ, 1 - q ^ (j + 1) ≠ 0`,
$\sum_{k=-N}^{N+\nu} \frac{q^{2k^2 - k}}{(q^2; q^2)_{N+k} (q^2; q^2)_{N+\nu-k}}
  = \frac{1}{(q; q)_{2N+\nu}}$. -/
theorem sum_inv_qPochhammer_sq_zpow_eq_inv_qPochhammer {K : Type*} [Field K] {q : K}
    (hq : ∀ j : ℕ, 1 - q ^ (j + 1) ≠ 0) {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
      q ^ (2 * k ^ 2 - k) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + k).toNat *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + (ν : ℤ) - k).toNat) =
      1 / TauCeti.qPochhammer q q (2 * N + ν) := by
  have hq2 : ∀ j : ℕ, 1 - (q ^ 2) ^ (j + 1) ≠ 0 := fun j ↦ by
    rw [← pow_mul]
    exact hq (2 * j + 1)
  have hpoch_ne : TauCeti.qPochhammer q q (2 * N + ν) ≠ 0 :=
    QSeries.A2Bailey.qPochhammer_self_ne_zero hq (2 * N + ν)
  have hpoch2_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N + ν) ≠ 0 :=
    QSeries.A2Bailey.qPochhammer_self_ne_zero hq2 (2 * N + ν)
  have hprod := qPochhammer_mul_qPochhammer_neg q (2 * N + ν)
  have hpoch_neg_ne : TauCeti.qPochhammer (-q) q (2 * N + ν) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod
    exact hpoch2_ne hprod.symm
  have hsum := congrArg (· / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N + ν))
    (sum_qBinomZ_zpow_eq_qPochhammer_neg q hν N)
  rw [Finset.sum_div] at hsum
  have hlhs :
      ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
        q ^ (2 * k ^ 2 - k) *
          CylindricPartition.qBinomZ (q ^ 2) ((2 * N + ν : ℕ) : ℤ) ((N : ℤ) + k) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N + ν) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + (ν : ℤ)),
        q ^ (2 * k ^ 2 - k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + k).toNat *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) ((N : ℤ) + (ν : ℤ) - k).toNat) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [qBinomZ_eq_qPochhammer_div hq2,
      ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((2 * N + ν : ℕ) : ℤ) - ((N : ℤ) + k) = (N : ℤ) + (ν : ℤ) - k by push_cast; ring]
    field_simp [hpoch2_ne]
  have hrhs : TauCeti.qPochhammer (-q) q (2 * N + ν) /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * N + ν) =
      1 / TauCeti.qPochhammer q q (2 * N + ν) := by
    rw [← hprod]
    field_simp [hpoch_ne, hpoch_neg_ne]
  rw [← hlhs, hsum, hrhs]

/-! ### Section 5: Concrete Non-Vacuity Evaluations -/

/-- Positive non-vacuity evaluation of `strictBgCount` at `(k, n) = (1, 1)`. -/
theorem strictBgCount_one_one : strictBgCount 1 1 = 1 := by
  have h := congrArg (PowerSeries.coeff 1) (strictBgPowerSeries_eq ℤ 1)
  rw [coeff_strictBgPowerSeries, PowerSeries.coeff_X_pow_mul'] at h
  split_ifs at h with h1
  · rw [PowerSeries.coeff_expand 2 (by decide)] at h
    split_ifs at h with h2
    · rw [Nat.Partition.coeff_partitionSeries] at h
      have h0 : (1 - (2 * (1 : ℤ) ^ 2 - 1).toNat) / 2 = 0 := by decide
      rw [h0, Fintype.card_unique, Nat.cast_one] at h
      exact Int.ofNat_inj.mp h
    · exfalso; revert h2; decide
  · exfalso; revert h1; decide

/-- Positive non-vacuity evaluation of `strictBgCount` at `(k, n) = (-1, 3)`. -/
theorem strictBgCount_neg_one_three : strictBgCount (-1) 3 = 1 := by
  have h := congrArg (PowerSeries.coeff 3) (strictBgPowerSeries_eq ℤ (-1))
  rw [coeff_strictBgPowerSeries, PowerSeries.coeff_X_pow_mul'] at h
  split_ifs at h with h1
  · rw [PowerSeries.coeff_expand 2 (by decide)] at h
    split_ifs at h with h2
    · rw [Nat.Partition.coeff_partitionSeries] at h
      have h0 : (3 - (2 * (-1 : ℤ) ^ 2 - (-1 : ℤ)).toNat) / 2 = 0 := by decide
      rw [h0, Fintype.card_unique, Nat.cast_one] at h
      exact Int.ofNat_inj.mp h
    · exfalso; revert h2; decide
  · exfalso; revert h1; decide

/-- Positive non-vacuity evaluation of `strictBgCount` at `(k, n) = (0, 2)`. -/
theorem strictBgCount_zero_two : strictBgCount 0 2 = 1 := by
  have h := congrArg (PowerSeries.coeff 2) (strictBgPowerSeries_zero ℤ)
  rw [coeff_strictBgPowerSeries, PowerSeries.coeff_expand 2 (by decide),
    ite_eq_left (by decide : 2 ∣ 2), Nat.Partition.coeff_partitionSeries] at h
  have h1 : (2 : ℕ) / 2 = 1 := by decide
  rw [h1, Fintype.card_unique, Nat.cast_one] at h
  exact Int.ofNat_inj.mp h

/-- Concrete non-vacuity evaluation of `strictBgGenPoly` for `N = 2, ν = 0, k = 1` over `ℚ`
at `q = 1 / 2`: $B_4(1, 1/2) = \frac{1}{2} \binom{4}{3}_{1/4} = \frac{85}{128}$. -/
theorem strictBgGenPoly_four_one_half :
    strictBgGenPoly (1 / 2 : ℚ) (2 * 2 + 0) 1 = 85 / 128 := by
  rw [strictBgGenPoly_two_mul_add_qBinom (1 / 2 : ℚ) (Or.inl rfl) 2 (by decide : -(2 : ℤ) ≤ 1)]
  norm_num [QAnalogue.qBinom_succ_succ]

/-- Concrete vanishing witness for `strictBgGenPoly` outside $[-N, N + \nu]$:
$B_4(3, 1/2) = 0$. -/
theorem strictBgGenPoly_four_three_half :
    strictBgGenPoly (1 / 2 : ℚ) (2 * 2 + 0) 3 = 0 := by
  rw [strictBgGenPoly_two_mul_add (1 / 2 : ℚ) (Or.inl rfl) 2 3,
    CylindricPartition.qBinomZ_of_lt _ (by decide), mul_zero]

/-- Concrete check of the total-sum identity for `N = 1, ν = 0` at `q = 1 / 2`:
$\sum_{k=-1}^{1} (1/2)^{2k^2 - k} \binom{2}{1+k}_{1/4} = (-1/2; 1/2)_2 = \frac{15}{8}$. -/
theorem sum_qBinom_two_zero_half :
    ∑ k ∈ Finset.Icc (-1 : ℤ) 1,
      (1 / 2 : ℚ) ^ (2 * k ^ 2 - k) *
        QAnalogue.qBinom ((1 / 2 : ℚ) ^ 2) 2 ((1 : ℤ) + k).toNat = 15 / 8 := by
  rw [show ((1 / 2 : ℚ) ^ 2) = (1 / 4 : ℚ) by norm_num]
  have h := sum_qBinom_zpow_eq_qPochhammer_neg (1 / 2 : ℚ) (Or.inl rfl) 1
  norm_num [TauCeti.qPochhammer_def, Finset.prod_range_succ] at h
  exact h

end

end Papers.arxiv_2309_07785
