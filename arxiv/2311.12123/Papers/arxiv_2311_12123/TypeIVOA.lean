module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12123.IrregularHitchin
public import Papers.arxiv_2311_12123.CoulombSpectrum
public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import PaperLib.Algebra.Vertex.Affine
public import PaperLib.Algebra.Lie.DynkinIndex
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Algebra.Lie.GeneralLinear.NilpotentOrbit
public import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type I Partition Equivalences, Boundary-Admissible VOAs, and $\mathcal{W}_{1+\infty}$ Dualities

This module formalizes three interconnected algebraic structures for type I Argyres--Douglas
theories $D_p(\mathfrak{sl}_N, [Y])$ from Sections 2.5, 3.1, 3.2, and 3.4 of
Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v1`):

1. **Partition operations for Type I equivalences via `YoungDiagram.boxComplement`**:
   column-addition `addFullCols` ($[Y] \mapsto [p^l, Y]$), box complementation
   `complementPartition` ($[Y] \mapsto [Y^c]$ in a $p \times L$ rectangle), generalized
   zero-padded complementation `complementPartitionWithZeros`, the exact Young-diagram
   identification with `YoungDiagram.boxComplement`, the unification theorem showing that
   column addition follows from box complementation, and the three principal specializations
   (maximal puncture $[1^N] \mapsto [(p-1)^N]$, empty puncture $[N] \mapsto [p - N]$, and
   Xie's hook level-rank duality $[q - N - l, 1^l] \mapsto [(q-1)^l, N + l]$).
2. **Boundary-admissible affine VOAs and associated varieties**:
   the 4d/2d level dictionary $k_{2d} = -N + N/q = -\tfrac{1}{2} k_{4d}$, instantiation of
   `TauCeti.CurrentAlgebra.affineVertexAlgebra` on $\mathfrak{sl}_N(\mathbb{C})$ with the
   normalized trace form `LieAlgebra.SpecialLinear.traceBilinForm` and its current-algebra OPEs,
   the associated variety partition $\mathbb{O}_q$ (`associatedVarietyPartition`) and its
   conjugate transpose matching the 3d reduction partition $\rho$, Slodowy-slice transversality
   and un-Higgsability on $\mathfrak{sl}_N(\mathbb{C})$, the empty-theory classification for
   $q = N + 1$ and $N \bmod q \in \{1, q - 1\}$ together with nontriviality for
   $2 \le N \bmod q \le q - 2$ ($q \ge 5$), and the dominance upper bound $y \le q$.
3. **Matrix-extended $\mathcal{W}_{1+\infty}(\kappa, n; N)$ truncation curves and double
   truncations**:
   the truncation curve family, the repaired duality involution $(\kappa, n) \mapsto
   (-N - \kappa, -n\kappa/(N + \kappa))$ preserving the affine level $n\kappa$ and exchanging
   the two rectangular truncation curves, the double-truncation intersection yielding
   boundary-admissible rectangular $\mathcal{W}$-algebras and coprimality equivalence, together
   with explicit counterexamples documenting three statement discrepancies in Section 3.2.

## Main declarations

- `Papers.arxiv_2311_12123.addFullCols`, `Papers.arxiv_2311_12123.boxesUpToCol_addFullCols`,
  `Papers.arxiv_2311_12123.complementPartition`,
  `Papers.arxiv_2311_12123.complementPartition_complementPartition`,
  `Papers.arxiv_2311_12123.ofPartition_complementPartition_eq_boxComplement`,
  `Papers.arxiv_2311_12123.complementPartitionWithZeros`,
  `Papers.arxiv_2311_12123.complementPartitionWithZeros_addFullCols_parts`,
  `Papers.arxiv_2311_12123.complementPartitionWithZeros_eq_addFullCols_parts`,
  `Papers.arxiv_2311_12123.hookPartition`, `Papers.arxiv_2311_12123.rectPartition`,
  `Papers.arxiv_2311_12123.complementPartition_ones_parts`,
  `Papers.arxiv_2311_12123.complementPartition_indiscrete`,
  `Papers.arxiv_2311_12123.complementPartition_hookPartition_parts`.
- `Papers.arxiv_2311_12123.boundaryAdmissibleLevel`,
  `Papers.arxiv_2311_12123.boundaryAdmissibleLevel_eq_neg_half_k4d`,
  `Papers.arxiv_2311_12123.typeIAffineVOA`, `Papers.arxiv_2311_12123.typeIAffineState`,
  `Papers.arxiv_2311_12123.typeIAffineVOA_ncoeff_zero`,
  `Papers.arxiv_2311_12123.typeIAffineVOA_ncoeff_one`,
  `Papers.arxiv_2311_12123.associatedVarietyPartition`,
  `Papers.arxiv_2311_12123.associatedVarietyPartition_conjugate_eq_3dRed`,
  `Papers.arxiv_2311_12123.slodowyIntersectionDim`,
  `Papers.arxiv_2311_12123.nilpotentOrbit_dim_eq_zero_at_associatedVariety`,
  `Papers.arxiv_2311_12123.slodowySlice_tangent_finrank_eq_zero_of_associatedVariety`,
  `Papers.arxiv_2311_12123.coulombSpectrum_indiscrete_succ_eq_zero`,
  `Papers.arxiv_2311_12123.coulombSpectrum_associatedVariety_eq_zero_of_mod`,
  `Papers.arxiv_2311_12123.coulombSpectrum_nonempty_of_associatedVariety_mid`,
  `Papers.arxiv_2311_12123.part_le_q_of_associatedVariety_dominates`.
- `Papers.arxiv_2311_12123.wInfTruncationCurve`, `Papers.arxiv_2311_12123.wInfLevel`,
  `Papers.arxiv_2311_12123.wInfDuality`, `Papers.arxiv_2311_12123.wInfDuality_involutive`,
  `Papers.arxiv_2311_12123.wInfDuality_level_invariant`,
  `Papers.arxiv_2311_12123.wInfDuality_swaps_truncationCurves`,
  `Papers.arxiv_2311_12123.doubleTruncationKappa`,
  `Papers.arxiv_2311_12123.doubleTruncation_mem_both_curves`,
  `Papers.arxiv_2311_12123.doubleTruncation_curve1_level`,
  `Papers.arxiv_2311_12123.doubleTruncation_curve2_level`,
  `Papers.arxiv_2311_12123.complementPartition_rectPartition_parts`,
  `Papers.arxiv_2311_12123.coprime_rect_iff`.
- `Papers.arxiv_2311_12123.erratum_L1430_ql_vs_qN_counterexample`,
  `Papers.arxiv_2311_12123.erratum_L1451_swapped_duality_counterexample`,
  `Papers.arxiv_2311_12123.erratum_L1453_double_truncation_denom_counterexample`.

## Source correspondence (`main.tex`, `arXiv:2311.12123v1`)

- `subsec:ADVOA`, `eq:MqlN` (Section 2.5, lines 992--1036):
  `boundaryAdmissibleLevel`, `typeIAffineVOA`, `associatedVarietyPartition`,
  `associatedVarietyPartition_conjugate_eq_3dRed`, `slodowyIntersectionDim`,
  `nilpotentOrbit_dim_eq_zero_at_associatedVariety`,
  `slodowySlice_tangent_finrank_eq_zero_of_associatedVariety`,
  `coulombSpectrum_indiscrete_succ_eq_zero`,
  `coulombSpectrum_associatedVariety_eq_zero_of_mod`,
  `coulombSpectrum_nonempty_of_associatedVariety_mid`,
  `part_le_q_of_associatedVariety_dominates`.
- `subsec:typeIisowoEMD`, `eq:iso1`, `eq:isoql`, `eq:iso2`, `eq:iso2full`,
  `eq:isospecialcaseXie`, `eq:isopl`, `eq:isoconj` (Sections 3.1 & 3.4, lines 1046--1404 and
  2286--2337): `addFullCols`, `complementPartition`, `complementPartitionWithZeros`,
  `ofPartition_complementPartition_eq_boxComplement`,
  `complementPartitionWithZeros_addFullCols_parts`,
  `complementPartitionWithZeros_eq_addFullCols_parts`, `complementPartition_ones_parts`,
  `complementPartition_indiscrete`, `complementPartition_hookPartition_parts`.
- `subsec:VOAtypeI`, `eq:conjugation_duality` (Section 3.2, lines 1406--1465):
  `wInfTruncationCurve`, `wInfLevel`, `wInfDuality`, `doubleTruncationKappa`,
  `doubleTruncation_mem_both_curves`, `doubleTruncation_curve1_level`,
  `doubleTruncation_curve2_level`, `complementPartition_rectPartition_parts`,
  `coprime_rect_iff`, and the three Section 3.2 discrepancy notes.

## Source notes

Three statement discrepancies in Section 3.2 of `arXiv:2311.12123v1` are formalized with explicit
counterexamples and sharp repaired statements:
1. Line 1430 writes `ql - N` in place of `qN - N = (q - 1)N` for the rectangular complement
   `[(q - 1)^N]` of `[1^N]` (`erratum_L1430_ql_vs_qN_counterexample`).
2. Line 1451 swaps the coordinate order `(n, κ)` against the image `(-N - κ, -nκ/(N + κ))`
   (`erratum_L1451_swapped_duality_counterexample`; repaired by `wInfDuality` on `(κ, n)`).
3. Line 1453 writes `κ = -M₂N/(M₂ + N)` instead of `κ = -M₂N/(M₁ + M₂)` at the double-truncation
   intersection `n = M₁` (`erratum_L1453_double_truncation_denom_counterexample`).
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators VertexOperator

/-! ### 1. Partition Operations for Type I Equivalences and Box Complementation -/

section PartitionOperations

private theorem sum_map_sub_add_sum {p : ℕ} (s : Multiset ℕ) (hs : ∀ y ∈ s, y ≤ p) :
    (s.map (p - ·)).sum + s.sum = p * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ p := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ y ∈ s, y ≤ p := fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    have hih := ih hs'
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    rw [Nat.mul_succ]
    omega

private theorem sum_filter_pos_eq_sum (s : Multiset ℕ) :
    (s.filter (0 < ·)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons]
    split_ifs with ha
    · simp [ih]
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      simp [ha0, ih]

private theorem card_filter_lt_sub_eq {p j : ℕ} (hj : j < p) (s : Multiset ℕ)
    (hs : ∀ y ∈ s, y ≤ p) :
    ((s.map (p - ·)).filter (j < ·)).card + (s.filter (p - 1 - j < ·)).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ p := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ y ∈ s, y ≤ p := fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    have hih := ih hs'
    simp only [Multiset.map_cons, Multiset.filter_cons, Multiset.card_cons]
    by_cases h : p - 1 - j < a
    · have h' : ¬ (j < p - a) := by omega
      rw [ite_eq_right h', ite_eq_left h, zero_add, Multiset.card_add, Multiset.card_singleton]
      omega
    · have h' : j < p - a := by omega
      rw [ite_eq_left h', ite_eq_right h, zero_add, Multiset.card_add, Multiset.card_singleton]
      omega

private theorem count_map_sub_eq {p i : ℕ} (hi : i < p) (s : Multiset ℕ)
    (hs : ∀ y ∈ s, y < p) (hpos : ∀ y ∈ s, 0 < y) :
    (s.map (p - ·)).count (p - i) = s.count i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a < p := hs a (Multiset.mem_cons_self a s)
    have hapos : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs' : ∀ y ∈ s, y < p := fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    have hpos' : ∀ y ∈ s, 0 < y := fun y hy ↦ hpos y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.map_cons, Multiset.count_cons]
    rw [ih hs' hpos']
    have hiff : p - i = p - a ↔ i = a := by omega
    by_cases h : i = a
    · simp [h]
    · have h' : p - i ≠ p - a := mt hiff.mp h
      simp [h, h']

/-- Upper bound `N ≤ p * Y.parts.card` when every part of `Y : Nat.Partition N` is at most `p`. -/
theorem le_mul_card_of_forall_le {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    N ≤ p * Y.parts.card := by
  have h := sum_map_sub_add_sum Y.parts hY
  rw [Y.parts_sum] at h
  omega

/-- Adds `l` full columns of height `p` to the partition `Y`, giving `[p^l, Y]` of `p * l + N`. -/
def addFullCols (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) :
    Nat.Partition (p * l + N) where
  parts := Multiset.replicate l p + Y.parts
  parts_pos := by
    intro y hy
    rcases Multiset.mem_add.mp hy with h | h
    · rw [(Multiset.mem_replicate.mp h).2]; exact hp
    · exact Y.parts_pos h
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm, Y.parts_sum]

/-- Parts of `addFullCols p l hp Y`. -/
@[simp]
theorem addFullCols_parts (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) :
    (addFullCols p l hp Y).parts = Multiset.replicate l p + Y.parts := by rfl

/-- Number of parts of `addFullCols p l hp Y`. -/
theorem addFullCols_card (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) :
    (addFullCols p l hp Y).parts.card = l + Y.parts.card := by
  simp [addFullCols_parts]

/-- Multiplicity of any part `i` in `addFullCols p l hp Y`. -/
theorem addFullCols_count (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) (i : ℕ) :
    (addFullCols p l hp Y).parts.count i = (if i = p then l else 0) + Y.parts.count i := by
  rw [addFullCols_parts, Multiset.count_add, Multiset.count_replicate]
  by_cases h : i = p
  · subst h; simp
  · have h' : p ≠ i := Ne.symm h
    rw [ite_eq_right h', ite_eq_right h]

/-- Multiplicity of `p` in `addFullCols p l hp Y` increases by `l`. -/
theorem addFullCols_count_self (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) :
    (addFullCols p l hp Y).parts.count p = Y.parts.count p + l := by
  rw [addFullCols_count, ite_eq_left rfl, add_comm]

/-- Multiplicity of any part `i ≠ p` is unchanged by `addFullCols p l hp Y`. -/
theorem addFullCols_count_ne (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) {i : ℕ}
    (hi : i ≠ p) : (addFullCols p l hp Y).parts.count i = Y.parts.count i := by
  rw [addFullCols_count, ite_eq_right hi, zero_add]

/-- Column box-count formula under adding `l` columns of height `p`. -/
theorem boxesUpToCol_addFullCols (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N) (k : ℕ) :
    boxesUpToCol (addFullCols p l hp Y) k = l * min k p + boxesUpToCol Y k := by
  rw [boxesUpToCol_def, boxesUpToCol_def, addFullCols_parts, Multiset.map_add, Multiset.sum_add,
    Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]

/-- The box-complement partition `[Y^c]` of `Y` inside a `p × Y.parts.card` rectangle, obtained
by replacing each part `y ∈ Y.parts` (`y < p`) with `p - y`. -/
def complementPartition (p : ℕ) {N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    Nat.Partition (p * Y.parts.card - N) where
  parts := Y.parts.map (p - ·)
  parts_pos := by
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
    have hlt := hY y hy
    omega
  parts_sum := by
    have hsum := sum_map_sub_add_sum Y.parts fun y hy ↦ (hY y hy).le
    rw [Y.parts_sum] at hsum
    omega

/-- Parts of `complementPartition p Y hY`. -/
@[simp]
theorem complementPartition_parts (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    (complementPartition p Y hY).parts = Y.parts.map (p - ·) := by rfl

/-- Number of parts of `complementPartition p Y hY` equals `Y.parts.card`. -/
theorem complementPartition_card (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    (complementPartition p Y hY).parts.card = Y.parts.card := by
  simp [complementPartition_parts]

/-- Every part of `complementPartition p Y hY` is strictly less than `p`. -/
theorem complementPartition_lt (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    ∀ z ∈ (complementPartition p Y hY).parts, z < p := by
  intro z hz
  rw [complementPartition_parts, Multiset.mem_map] at hz
  rcases hz with ⟨y, hy, rfl⟩
  have hpos := Y.parts_pos hy
  have hlt := hY y hy
  omega

/-- Part multiplicities under `complementPartition`: `count (p - i) = Y.parts.count i` for all
`i < p`. -/
theorem complementPartition_count (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) {i : ℕ} (hi : i < p) :
    (complementPartition p Y hY).parts.count (p - i) = Y.parts.count i := by
  rw [complementPartition_parts]
  exact count_map_sub_eq hi Y.parts hY fun _ hy ↦ Y.parts_pos hy

/-- Size involution identity `p * (complementPartition p Y hY).parts.card - (p * Y.parts.card - N)
= N`. -/
theorem complementPartition_sum_invol (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    p * (complementPartition p Y hY).parts.card - (p * Y.parts.card - N) = N := by
  rw [complementPartition_card]
  have hle := le_mul_card_of_forall_le Y fun y hy ↦ (hY y hy).le
  omega

/-- Parts-level involution: complementing twice recovers `Y.parts`. -/
theorem complementPartition_complementPartition_parts (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    (complementPartition p (complementPartition p Y hY)
        (complementPartition_lt p Y hY)).parts = Y.parts := by
  rw [complementPartition_parts, complementPartition_parts, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id Y.parts]
  refine Multiset.map_congr rfl fun y hy ↦ ?_
  have hlt := hY y hy
  simp only [Function.comp_def, id_eq]
  omega

/-- **Involution of `complementPartition`**: applying `complementPartition p` twice recovers `Y`
up to the canonical `Nat.Partition` cast. -/
theorem complementPartition_complementPartition (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    Equiv.cast (congrArg Nat.Partition (complementPartition_sum_invol p Y hY))
      (complementPartition p (complementPartition p Y hY) (complementPartition_lt p Y hY)) = Y := by
  apply Nat.Partition.ext
  rw [TauCeti.parts_equivCast (complementPartition_sum_invol p Y hY),
    complementPartition_complementPartition_parts]

/-- Generalized box complement of `Y` inside a `p × (Y.parts.card + l)` rectangle, permitting
parts equal to `p` (which complement to `0` and are dropped) and `l` trailing zero parts (which
complement to `l` parts of size `p`). -/
def complementPartitionWithZeros (p l : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) : Nat.Partition (p * (Y.parts.card + l) - N) where
  parts := (Y.parts.map (p - ·) + Multiset.replicate l p).filter (0 < ·)
  parts_pos := fun hy ↦ (Multiset.mem_filter.mp hy).2
  parts_sum := by
    rw [sum_filter_pos_eq_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have hsum := sum_map_sub_add_sum Y.parts hY
    rw [Y.parts_sum] at hsum
    have hle := le_mul_card_of_forall_le Y hY
    rw [Nat.mul_add, mul_comm l p]
    omega

/-- Parts of `complementPartitionWithZeros p l Y hY`. -/
@[simp]
theorem complementPartitionWithZeros_parts (p l : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    (complementPartitionWithZeros p l Y hY).parts =
      (Y.parts.map (p - ·) + Multiset.replicate l p).filter (0 < ·) := by rfl

/-- When `0 < p`, `complementPartitionWithZeros` adds `l` copies of `p` to the positive parts
of `Y.parts.map (p - ·)`. -/
theorem complementPartitionWithZeros_parts_of_pos {p : ℕ} (hp : 0 < p) (l : ℕ) {N : ℕ}
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    (complementPartitionWithZeros p l Y hY).parts =
      (Y.parts.map (p - ·)).filter (0 < ·) + Multiset.replicate l p := by
  rw [complementPartitionWithZeros_parts, Multiset.filter_add]
  congr 1
  rw [Multiset.filter_eq_self]
  intro z hz
  rw [(Multiset.mem_replicate.mp hz).2]
  exact hp

/-- When every part of `Y` is strictly less than `p`, `complementPartitionWithZeros p 0`
coincides with `complementPartition p`. -/
theorem complementPartitionWithZeros_zero_eq (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y < p) :
    complementPartitionWithZeros p 0 Y (fun y hy ↦ (hY y hy).le) =
      complementPartition p Y hY := by
  apply Nat.Partition.ext
  rw [complementPartitionWithZeros_parts, complementPartition_parts, Multiset.replicate_zero,
    add_zero, Multiset.filter_eq_self]
  intro z hz
  rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
  have hlt := hY y hy
  omega

/-- A partition `Y` with all parts at most `p` fits inside `YoungDiagram.rectangle m p` for any
`m ≥ Y.parts.card`. -/
theorem ofPartition_le_rectangle_of_forall_le {p m N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) (hm : Y.parts.card ≤ m) :
    YoungDiagram.ofPartition Y ≤ YoungDiagram.rectangle m p := by
  rw [YoungDiagram.le_rectangle_iff, YoungDiagram.colLen_zero_ofPartition]
  refine ⟨hm, ?_⟩
  rw [YoungDiagram.rowLen_ofPartition]
  rcases lt_or_ge 0 (Y.parts.sort (· ≥ ·)).length with hpos | hle
  · rw [List.getD_eq_getElem _ _ hpos]
    exact hY _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hpos))
  · rw [List.getD_eq_default _ _ hle]
    exact Nat.zero_le p

/-- **Exact bridge to `YoungDiagram.boxComplement` (general zero-padded form)**: the Young
diagram of `complementPartitionWithZeros p l Y hY` equals the canonical box complement of
`YoungDiagram.ofPartition Y` inside the `(Y.parts.card + l) × p` rectangle. -/
theorem ofPartition_complementPartitionWithZeros_eq_boxComplement (p l : ℕ) {N : ℕ}
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    YoungDiagram.ofPartition (complementPartitionWithZeros p l Y hY) =
      (YoungDiagram.ofPartition Y).boxComplement (Y.parts.card + l) p := by
  have hcol (j : ℕ) :
      (YoungDiagram.ofPartition (complementPartitionWithZeros p l Y hY)).colLen j =
        ((YoungDiagram.ofPartition Y).boxComplement (Y.parts.card + l) p).colLen j := by
    rw [YoungDiagram.colLen_ofPartition, complementPartitionWithZeros_parts,
      YoungDiagram.colLen_boxComplement, YoungDiagram.colLen_ofPartition]
    have hfilt :
        ((Y.parts.map (p - ·) + Multiset.replicate l p).filter (0 < ·)).filter (j < ·) =
          (Y.parts.map (p - ·) + Multiset.replicate l p).filter (j < ·) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun x _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    rw [hfilt, Multiset.filter_add, Multiset.card_add]
    by_cases hj : j < p
    · rw [ite_eq_left hj]
      have hrep : ((Multiset.replicate l p).filter (j < ·)).card = l := by
        rw [Multiset.filter_eq_self.mpr fun z hz ↦ by
          rw [(Multiset.mem_replicate.mp hz).2]; exact hj, Multiset.card_replicate]
      have hsub := card_filter_lt_sub_eq hj Y.parts hY
      rw [hrep]
      omega
    · rw [ite_eq_right hj]
      have h1 : (Y.parts.map (p - ·)).filter (j < ·) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro z hz
        rcases Multiset.mem_filter.mp hz with ⟨hz', hlt⟩
        rcases Multiset.mem_map.mp hz' with ⟨y, _, rfl⟩
        omega
      have h2 : (Multiset.replicate l p).filter (j < ·) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro z hz
        rcases Multiset.mem_filter.mp hz with ⟨hz', hlt⟩
        rw [(Multiset.mem_replicate.mp hz').2] at hlt
        exact hj hlt
      simp [h1, h2]
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hcol j]

/-- **Exact bridge to `YoungDiagram.boxComplement`**: the Young diagram of
`complementPartition p Y hY` equals `(YoungDiagram.ofPartition Y).boxComplement Y.parts.card p`. -/
theorem ofPartition_complementPartition_eq_boxComplement (p : ℕ) {N : ℕ}
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    YoungDiagram.ofPartition (complementPartition p Y hY) =
      (YoungDiagram.ofPartition Y).boxComplement Y.parts.card p := by
  rw [← complementPartitionWithZeros_zero_eq p Y hY]
  exact ofPartition_complementPartitionWithZeros_eq_boxComplement p 0 Y fun y hy ↦ (hY y hy).le

/-- Box-count identity deduced from `YoungDiagram.card_boxComplement`: the box complement of
`ofPartition Y` inside the `Y.parts.card × p` rectangle has cardinality `p * Y.parts.card - N`. -/
theorem card_boxComplement_ofPartition (p : ℕ) {N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    ((YoungDiagram.ofPartition Y).boxComplement Y.parts.card p).card = p * Y.parts.card - N := by
  have hcard := YoungDiagram.card_boxComplement
    (ofPartition_le_rectangle_of_forall_le Y hY le_rfl)
  rw [YoungDiagram.card_ofPartition, mul_comm Y.parts.card p] at hcard
  omega

private theorem ofPartition_eq_of_parts_eq {N₁ N₂ : ℕ} {Y₁ : Nat.Partition N₁}
    {Y₂ : Nat.Partition N₂} (h : Y₁.parts = Y₂.parts) :
    YoungDiagram.ofPartition Y₁ = YoungDiagram.ofPartition Y₂ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.colLen_ofPartition, h]

/-- Every part of `addFullCols p l hp Y` is at most `p` whenever every part of `Y` is at most `p`.
-/
theorem addFullCols_le (p l : ℕ) {N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    ∀ y ∈ (addFullCols p l hp Y).parts, y ≤ p := by
  intro y hy
  rw [addFullCols_parts, Multiset.mem_add] at hy
  rcases hy with h | h
  · rw [(Multiset.mem_replicate.mp h).2]
  · exact hY y h

/-- **Unification Theorem (Part 1)**: complementing `[p^l, Y]` inside a rectangle of height `p`
produces the exact same partition parts as complementing `[Y]`. -/
theorem complementPartitionWithZeros_addFullCols_parts (p l : ℕ) {N : ℕ} (hp : 0 < p)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    (complementPartitionWithZeros p 0 (addFullCols p l hp Y)
        (addFullCols_le p l hp Y fun y hy ↦ (hY y hy).le)).parts =
      (complementPartition p Y hY).parts := by
  rw [complementPartitionWithZeros_parts, complementPartition_parts, addFullCols_parts,
    Multiset.replicate_zero, add_zero, Multiset.map_add, Multiset.map_replicate, Nat.sub_self,
    Multiset.filter_add]
  have hzero : (Multiset.replicate l 0).filter (0 < ·) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro z hz
    rcases Multiset.mem_filter.mp hz with ⟨hz', hpos⟩
    rw [(Multiset.mem_replicate.mp hz').2] at hpos
    exact lt_irrefl 0 hpos
  have hpos : (Y.parts.map (p - ·)).filter (0 < ·) = Y.parts.map (p - ·) := by
    rw [Multiset.filter_eq_self]
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
    have hlt := hY y hy
    omega
  rw [hzero, zero_add, hpos]

/-- **Unification Theorem (Part 1, Young-diagram form)**: `complementPartitionWithZeros p 0` on
`addFullCols p l hp Y` has the exact same Young diagram as `complementPartition p Y hY`. -/
theorem ofPartition_complementPartitionWithZeros_addFullCols (p l : ℕ) {N : ℕ} (hp : 0 < p)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    YoungDiagram.ofPartition
        (complementPartitionWithZeros p 0 (addFullCols p l hp Y)
          (addFullCols_le p l hp Y fun y hy ↦ (hY y hy).le)) =
      YoungDiagram.ofPartition (complementPartition p Y hY) :=
  ofPartition_eq_of_parts_eq (complementPartitionWithZeros_addFullCols_parts p l hp Y hY)

/-- **Unification Theorem (Part 2)**: viewing `Y` as `[Y, 0^l]` and taking the box complement
inside a `p × (L + l)` rectangle yields the exact same parts as adding `l` columns of height `p`
to `complementPartition p Y hY`. -/
theorem complementPartitionWithZeros_eq_addFullCols_parts (p l : ℕ) {N : ℕ} (hp : 0 < p)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    (complementPartitionWithZeros p l Y (fun y hy ↦ (hY y hy).le)).parts =
      (addFullCols p l hp (complementPartition p Y hY)).parts := by
  rw [complementPartitionWithZeros_parts_of_pos hp, addFullCols_parts, complementPartition_parts,
    add_comm]
  congr 1
  rw [Multiset.filter_eq_self]
  intro z hz
  rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
  have hlt := hY y hy
  omega

/-- **Unification Theorem (Part 2, Young-diagram form)**: `complementPartitionWithZeros p l Y`
has the exact same Young diagram as `addFullCols p l hp (complementPartition p Y hY)`. -/
theorem ofPartition_complementPartitionWithZeros_eq_addFullCols (p l : ℕ) {N : ℕ} (hp : 0 < p)
    (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y < p) :
    YoungDiagram.ofPartition (complementPartitionWithZeros p l Y (fun y hy ↦ (hY y hy).le)) =
      YoungDiagram.ofPartition (addFullCols p l hp (complementPartition p Y hY)) :=
  ofPartition_eq_of_parts_eq (complementPartitionWithZeros_eq_addFullCols_parts p l hp Y hY)

/-- Rectangular partition `[M^N]` of `M * N` with `N` parts equal to `M` (`0 < M`). -/
def rectPartition (M N : ℕ) (hM : 0 < M) : Nat.Partition (M * N) where
  parts := Multiset.replicate N M
  parts_pos := fun hy ↦ by rw [(Multiset.mem_replicate.mp hy).2]; exact hM
  parts_sum := by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- Parts of `rectPartition M N hM`. -/
@[simp]
theorem rectPartition_parts (M N : ℕ) (hM : 0 < M) :
    (rectPartition M N hM).parts = Multiset.replicate N M := by rfl

/-- Hook partition `[a, 1^l]` of `a + l` (`0 < a`). -/
def hookPartition (a l : ℕ) (ha : 0 < a) : Nat.Partition (a + l) where
  parts := a ::ₘ Multiset.replicate l 1
  parts_pos := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | h
    · exact ha
    · rw [(Multiset.mem_replicate.mp h).2]; exact Nat.one_pos
  parts_sum := by simp

/-- Parts of `hookPartition a l ha`. -/
@[simp]
theorem hookPartition_parts (a l : ℕ) (ha : 0 < a) :
    (hookPartition a l ha).parts = a ::ₘ Multiset.replicate l 1 := by rfl

/-- **Maximal-puncture specialization (`eq:iso2full`)**: complementing `[1^N]` inside a box of
height `p > 1` yields the rectangular partition `[(p - 1)^N]`. -/
theorem complementPartition_ones_parts (p N : ℕ) (hp : 1 < p) :
    (complementPartition p (TauCeti.Nat.Partition.ones N)
        (fun y hy ↦ by
          rw [TauCeti.Nat.Partition.ones_parts] at hy
          rw [(Multiset.mem_replicate.mp hy).2]
          exact hp)).parts =
      (rectPartition (p - 1) N (by omega)).parts := by
  simp [complementPartition_parts, TauCeti.Nat.Partition.ones_parts, rectPartition_parts]

/-- **Empty-puncture specialization (`eq:iso1`, `(A_{N-1}, A_{k-1}) ≅ (A_{k-1}, A_{N-1})`)**:
complementing `[N]` inside a box of height `p > N > 0` yields `[p - N]`. -/
theorem complementPartition_indiscrete (p N : ℕ) (hN : 0 < N) (hNp : N < p) :
    Equiv.cast
        (congrArg Nat.Partition
          (show p * (Nat.Partition.indiscrete N).parts.card - N = p - N by
            rw [Nat.Partition.indiscrete_parts hN.ne', Multiset.card_singleton, mul_one]))
        (complementPartition p (Nat.Partition.indiscrete N)
          (fun y hy ↦ by
            rw [Nat.Partition.indiscrete_parts hN.ne', Multiset.mem_singleton] at hy
            rwa [hy])) =
      Nat.Partition.indiscrete (p - N) := by
  apply Nat.Partition.ext
  have hsum : p * (Nat.Partition.indiscrete N).parts.card - N = p - N := by
    rw [Nat.Partition.indiscrete_parts hN.ne', Multiset.card_singleton, mul_one]
  rw [TauCeti.parts_equivCast hsum, complementPartition_parts,
    Nat.Partition.indiscrete_parts hN.ne', Nat.Partition.indiscrete_parts (by omega : p - N ≠ 0),
    Multiset.map_singleton]

/-- **Xie level-rank hook specialization (`eq:isospecialcaseXie`)**: complementing the hook
partition `[q - N - l, 1^l]` of `q - N` inside height `q` yields `[(q - 1)^l, N + l]` of
`q * l + N`. -/
theorem complementPartition_hookPartition_parts (q N l : ℕ) (hpos : 0 < N + l)
    (hlt : N + l < q) :
    (complementPartition q (hookPartition (q - N - l) l (by omega))
        (fun y hy ↦ by
          rw [hookPartition_parts, Multiset.mem_cons] at hy
          rcases hy with rfl | h
          · omega
          · rw [(Multiset.mem_replicate.mp h).2]; omega)).parts =
      Multiset.replicate l (q - 1) + {N + l} := by
  rw [complementPartition_parts, hookPartition_parts, Multiset.map_cons, Multiset.map_replicate,
    show q - (q - N - l) = N + l by omega, ← Multiset.singleton_add, add_comm]

/-- Box-sum identity for Xie's hook specialization: `q * (l + 1) - (q - N - l + l) = q * l + N`. -/
theorem complementPartition_hookPartition_size (q N l : ℕ) (hlt : N + l < q) :
    q * (hookPartition (q - N - l) l (by omega)).parts.card - (q - N - l + l) = q * l + N := by
  rw [hookPartition_parts, Multiset.card_cons, Multiset.card_replicate, Nat.mul_succ]
  omega

end PartitionOperations

/-! ### 2. Boundary-Admissible Affine VOAs, Associated Varieties, and Slodowy Slices -/

section BoundaryAdmissibleVOA

/-- Boundary-admissible affine Kac--Moody level `k_{2d} = -N + N / q` associated to
`D_q(sl_N, [1^N])`. -/
def boundaryAdmissibleLevel (q N : ℕ) : ℚ :=
  -(N : ℚ) + (N : ℚ) / (q : ℚ)

/-- Definitional unfolding of `boundaryAdmissibleLevel`. -/
theorem boundaryAdmissibleLevel_def (q N : ℕ) :
    boundaryAdmissibleLevel q N = -(N : ℚ) + (N : ℚ) / (q : ℚ) := by rfl

/-- 4d/2d level dictionary `k_{2d} = -(1/2) * k_{4d}` where `k_{4d} = 2 * (N - N / q)`. -/
theorem boundaryAdmissibleLevel_eq_neg_half_k4d (q N : ℕ) :
    boundaryAdmissibleLevel q N =
      -(1 / 2 : ℚ) * (2 * ((N : ℚ) - (N : ℚ) / (q : ℚ))) := by
  rw [boundaryAdmissibleLevel_def]
  ring

/-- Shifted level identity `k_{2d} + h^∨ = N / q` for `sl_N` (`h^∨ = N`). -/
theorem boundaryAdmissibleLevel_add_dualCoxeter (q N : ℕ) :
    boundaryAdmissibleLevel q N + (N : ℚ) = (N : ℚ) / (q : ℚ) := by
  rw [boundaryAdmissibleLevel_def]
  ring

/-- For a coprime type I irregular Hitchin datum `d`, the effective denominator `d.q` equals `d.p`
and the boundary-admissible level is `-N + N / d.p`. -/
theorem boundaryAdmissibleLevel_of_isTypeI {N : ℕ} (d : IrregularHitchinDatum N)
    (hI : d.IsTypeI) (hcop : Nat.Coprime N d.p) :
    boundaryAdmissibleLevel d.q N = -(N : ℚ) + (N : ℚ) / (d.p : ℚ) := by
  have hm : d.m = 1 := by
    rw [d.m_eq_gcd_b_p, (IrregularHitchinDatum.isTypeI_iff d).mp hI]
    exact hcop.gcd_eq_one
  rw [boundaryAdmissibleLevel_def, d.p_def, hm, one_mul]

/-- Universal affine vertex algebra $V^{k_{2d}}(\mathfrak{sl}_N)$ at boundary-admissible level
$k_{2d} = -N + N/q$ over $\mathbb{C}$, instantiated via `TauCeti.CurrentAlgebra.affineVertexAlgebra`
on `LieAlgebra.SpecialLinear.sl (Fin N) ℂ` with the normalized invariant trace form
`LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ`.

Because `TauCeti.CurrentAlgebra` pairs currents with `+Res(f dg) Φ(x, y)` (so level `k`
corresponds to central parameter `a = -k`), the central value is set to
`-(boundaryAdmissibleLevel q N : ℂ)`. -/
noncomputable def typeIAffineVOA (q N : ℕ) :
    TauCeti.FormalVertexAxioms ℂ
      (TauCeti.CurrentAlgebra.VacuumModule
        (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
        (-(boundaryAdmissibleLevel q N : ℂ))) :=
  TauCeti.CurrentAlgebra.affineVertexAlgebra
    (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
    (-(boundaryAdmissibleLevel q N : ℂ))

/-- Definitional unfolding of `typeIAffineVOA`. -/
theorem typeIAffineVOA_def (q N : ℕ) :
    typeIAffineVOA q N =
      TauCeti.CurrentAlgebra.affineVertexAlgebra
        (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
        (-(boundaryAdmissibleLevel q N : ℂ)) := by rfl

/-- Canonical embedding `x ↦ x_{(-1)}|0⟩` of `sl (Fin N) ℂ` into the vacuum module of
`typeIAffineVOA q N`. -/
noncomputable def typeIAffineState (q N : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin N) ℂ →ₗ[ℂ]
      TauCeti.CurrentAlgebra.VacuumModule
        (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
        (-(boundaryAdmissibleLevel q N : ℂ)) :=
  TauCeti.CurrentAlgebra.affineStateEmbedding
    (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
    (-(boundaryAdmissibleLevel q N : ℂ))

/-- Definitional unfolding of `typeIAffineState`. -/
theorem typeIAffineState_def (q N : ℕ) :
    typeIAffineState q N =
      TauCeti.CurrentAlgebra.affineStateEmbedding
        (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
        (-(boundaryAdmissibleLevel q N : ℂ)) := by rfl

/-- The vacuum vector of `typeIAffineVOA q N` is nonzero. -/
theorem typeIAffineVOA_vacuum_ne_zero (q N : ℕ) : (typeIAffineVOA q N).vacuum ≠ 0 := by
  rw [typeIAffineVOA_def, TauCeti.CurrentAlgebra.affineVertexAlgebra_vacuum]
  exact TauCeti.CurrentAlgebra.vacuum_ne_zero _ _ _ _

/-- The generating current-state map `typeIAffineState q N` is injective. -/
theorem typeIAffineState_injective (q N : ℕ) : Function.Injective (typeIAffineState q N) := by
  rw [typeIAffineState_def]
  exact TauCeti.CurrentAlgebra.affineStateEmbedding_injective _ _ _ _

/-- Zeroth-mode current-algebra OPE in `typeIAffineVOA q N`: `x_{(0)} y = [x, y]`. -/
theorem typeIAffineVOA_ncoeff_zero (q N : ℕ) (x y : LieAlgebra.SpecialLinear.sl (Fin N) ℂ) :
    (((typeIAffineVOA q N).field (typeIAffineState q N x))[[0]]) (typeIAffineState q N y) =
      typeIAffineState q N ⁅x, y⁆ :=
  TauCeti.CurrentAlgebra.ncoeff_zero_affineStateEmbedding
    (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
    (-(boundaryAdmissibleLevel q N : ℂ)) x y

/-- First-mode current-algebra OPE in `typeIAffineVOA q N`:
`x_{(1)} y = (-N + N/q) * trace(x * y) • |0⟩`. -/
theorem typeIAffineVOA_ncoeff_one (q N : ℕ) (x y : LieAlgebra.SpecialLinear.sl (Fin N) ℂ) :
    (((typeIAffineVOA q N).field (typeIAffineState q N x))[[1]]) (typeIAffineState q N y) =
      ((-(N : ℂ) + (N : ℂ) / (q : ℂ)) *
          ((x : Matrix (Fin N) (Fin N) ℂ) * y).trace) • (typeIAffineVOA q N).vacuum := by
  have h := TauCeti.CurrentAlgebra.ncoeff_one_affineStateEmbedding
    (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
    (-(boundaryAdmissibleLevel q N : ℂ)) x y
  have hvac : (typeIAffineVOA q N).vacuum =
      TauCeti.CurrentAlgebra.vacuum
        (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
        (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
        (-(boundaryAdmissibleLevel q N : ℂ)) :=
    TauCeti.CurrentAlgebra.affineVertexAlgebra_vacuum _ _ _ _
  have hsc :
      -(-(boundaryAdmissibleLevel q N : ℂ)) *
          LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ x y =
        (-(N : ℂ) + (N : ℂ) / (q : ℂ)) * ((x : Matrix (Fin N) (Fin N) ℂ) * y).trace := by
    rw [neg_neg, LieAlgebra.SpecialLinear.traceBilinForm_apply, boundaryAdmissibleLevel_def]
    push_cast
    rfl
  exact h.trans (by rw [hvac, hsc])

/-- Higher-mode current OPE vanishing in `typeIAffineVOA q N`: `x_{(n)} y = 0` for all `n ≥ 2`. -/
theorem typeIAffineVOA_ncoeff_eq_zero_of_two_le (q N : ℕ)
    (x y : LieAlgebra.SpecialLinear.sl (Fin N) ℂ) {n : ℤ} (hn : 2 ≤ n) :
    (((typeIAffineVOA q N).field (typeIAffineState q N x))[[n]]) (typeIAffineState q N y) = 0 :=
  TauCeti.CurrentAlgebra.ncoeff_affineStateEmbedding_eq_zero_of_two_le
    (LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_lieInvariant (Fin N) ℂ)
    (LieAlgebra.SpecialLinear.traceBilinForm_isSymm (Fin N) ℂ)
    (-(boundaryAdmissibleLevel q N : ℂ)) x y hn

/-- Normalization check: on `sl (Fin N) ℂ`, the Killing form equals `2 * N` times
`traceBilinForm (Fin N) ℂ`, confirming that `traceBilinForm` is the normalized form
`κ_L / (2 h^∨)` with dual Coxeter number `h^∨ = N`. -/
theorem killingForm_sl_eq_two_mul_traceBilinForm (N : ℕ) :
    killingForm ℂ (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) =
      (2 * (N : ℂ)) • LieAlgebra.SpecialLinear.traceBilinForm (Fin N) ℂ := by
  simpa only [Fintype.card_fin] using
    LieAlgebra.SpecialLinear.killingForm_eq_smul_traceBilinForm (Fin N) ℂ

/-- Associated-variety nilpotent-orbit partition `O_q` of `V_{k_{2d}}(sl_N)` (`eq:MqlN`):
principal orbit `[N]` when `q ≥ N`, and `[q^x, s]` (`x = N / q`, `s = N % q`, omitting `s` if
`s = 0`) when `q < N`. -/
def associatedVarietyPartition (q N : ℕ) (hq : 0 < q) (hN : 0 < N) : Nat.Partition N :=
  if hqN : N ≤ q then
    { parts := {N}
      parts_pos := fun hy ↦ by rw [Multiset.mem_singleton.mp hy]; exact hN
      parts_sum := by simp }
  else
    { parts := Multiset.replicate (N / q) q + if 0 < N % q then {N % q} else 0
      parts_pos := by
        intro y hy
        rcases Multiset.mem_add.mp hy with h | h
        · rw [(Multiset.mem_replicate.mp h).2]; exact hq
        · split_ifs at h with hs
          · rw [Multiset.mem_singleton.mp h]; exact hs
          · simp at h
      parts_sum := by
        split_ifs with hs
        · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton]
          exact Nat.div_add_mod' N q
        · have hmod : N % q = 0 := Nat.eq_zero_of_not_pos hs
          have hdm := Nat.div_add_mod' N q
          simp only [add_zero, Multiset.sum_replicate, smul_eq_mul]
          omega }

/-- For `q ≥ N`, `associatedVarietyPartition q N` is the principal partition `[N]`. -/
theorem associatedVarietyPartition_eq_indiscrete (q N : ℕ) (hq : 0 < q) (hN : 0 < N)
    (hqN : N ≤ q) :
    associatedVarietyPartition q N hq hN = Nat.Partition.indiscrete N := by
  apply Nat.Partition.ext
  unfold associatedVarietyPartition
  rw [dite_eq_left hqN, Nat.Partition.indiscrete_parts hN.ne']

/-- Unified parts formula for `associatedVarietyPartition q N`: always equals
`Multiset.replicate (N / q) q + if 0 < N % q then {N % q} else 0`. -/
theorem associatedVarietyPartition_parts (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    (associatedVarietyPartition q N hq hN).parts =
      Multiset.replicate (N / q) q + if 0 < N % q then {N % q} else 0 := by
  unfold associatedVarietyPartition
  by_cases hqN : N ≤ q
  · rw [dite_eq_left hqN]
    rcases lt_or_eq_of_le hqN with hlt | rfl
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, ite_eq_left hN, Multiset.replicate_zero,
        zero_add]
    · rw [Nat.div_self hq, Nat.mod_self, ite_eq_right (lt_irrefl 0), add_zero,
        Multiset.replicate_one]
  · rw [dite_eq_right hqN]

/-- Every part of `associatedVarietyPartition q N` is at most `q`. -/
theorem mem_associatedVarietyPartition_le (q N : ℕ) (hq : 0 < q) (hN : 0 < N) {z : ℕ}
    (hz : z ∈ (associatedVarietyPartition q N hq hN).parts) : z ≤ q := by
  rw [associatedVarietyPartition_parts] at hz
  rcases Multiset.mem_add.mp hz with h | h
  · rw [(Multiset.mem_replicate.mp h).2]
  · split_ifs at h with hs
    · rw [Multiset.mem_singleton.mp h]
      exact (Nat.mod_lt N hq).le
    · simp at h

/-- **Transpose match with the 3d reduction partition (`eq:MqlN`, L1017)**: for `q ≤ N`, the
conjugate of `associatedVarietyPartition q N` has parts `[(N / q + 1)^(N % q), (N / q)^(q - N % q)]`
(which for coprime `N, q` with `q < N` equals `ρ = [(x + 1)^{mB}, x^{mA}]`). -/
theorem associatedVarietyPartition_conjugate_eq_3dRed (q N : ℕ) (hq : 0 < q) (hN : 0 < N)
    (hqN : q ≤ N) :
    (associatedVarietyPartition q N hq hN).conjugate.parts =
      Multiset.replicate (N % q) (N / q + 1) + Multiset.replicate (q - N % q) (N / q) := by
  set μ := associatedVarietyPartition q N hq hN
  have hdiv : 0 < N / q := Nat.div_pos hqN hq
  have hmod : N % q < q := Nat.mod_lt N hq
  have hrow0 : (YoungDiagram.ofPartition μ).rowLen 0 = q := by
    refine le_antisymm ?_ ?_
    · rw [YoungDiagram.rowLen_ofPartition]
      rcases lt_or_ge 0 (μ.parts.sort (· ≥ ·)).length with hpos | hle
      · rw [List.getD_eq_getElem _ _ hpos]
        exact mem_associatedVarietyPartition_le q N hq hN
          ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hpos))
      · rw [List.getD_eq_default _ _ hle]; exact Nat.zero_le q
    · have hqmem : q ∈ μ.parts := by
        rw [associatedVarietyPartition_parts]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hdiv.ne', rfl⟩))
      have hcol : 0 < (YoungDiagram.ofPartition μ).colLen (q - 1) := by
        rw [YoungDiagram.colLen_ofPartition, Multiset.card_pos_iff_exists_mem]
        exact ⟨q, Multiset.mem_filter.mpr ⟨hqmem, by omega⟩⟩
      have hmem : (0, q - 1) ∈ YoungDiagram.ofPartition μ :=
        YoungDiagram.mem_iff_lt_colLen.mpr hcol
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
  have hcolj (j : ℕ) (hj : j < q) :
      (YoungDiagram.ofPartition μ).colLen j = if j < N % q then N / q + 1 else N / q := by
    rw [YoungDiagram.colLen_ofPartition, associatedVarietyPartition_parts, Multiset.filter_add,
      Multiset.card_add]
    have hrep : ((Multiset.replicate (N / q) q).filter (j < ·)).card = N / q := by
      rw [Multiset.filter_eq_self.mpr fun z hz ↦ by
        rw [(Multiset.mem_replicate.mp hz).2]; exact hj, Multiset.card_replicate]
    rw [hrep]
    split_ifs with hs hjs hjs
    · rw [Multiset.filter_singleton, ite_eq_left hjs, Multiset.card_singleton]
    · rw [Multiset.filter_singleton, ite_eq_right hjs, Multiset.empty_eq_zero, Multiset.card_zero,
        add_zero]
    · omega
    · simp
  rw [Nat.Partition.conjugate_parts, YoungDiagram.rowLens, YoungDiagram.colLen_transpose, hrow0]
  have hrange : List.range q = List.range (N % q) ++ List.range' (N % q) (q - N % q) := by
    rw [List.range_eq_range', List.range_eq_range']
    have h := List.range'_append (s := 0) (m := N % q) (n := q - N % q) (step := 1)
    simpa [Nat.add_sub_of_le hmod.le] using h.symm
  rw [hrange, List.map_append]
  have h1 :
      (List.range (N % q)).map (YoungDiagram.ofPartition μ).transpose.rowLen =
        List.replicate (N % q) (N / q + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
        YoungDiagram.rowLen_transpose]
      rw [List.length_map, List.length_range] at hi₁
      rw [hcolj i (lt_trans hi₁ hmod), ite_eq_left hi₁]
  have h2 :
      (List.range' (N % q) (q - N % q)).map (YoungDiagram.ofPartition μ).transpose.rowLen =
        List.replicate (q - N % q) (N / q) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range', List.getElem_replicate,
        YoungDiagram.rowLen_transpose, one_mul]
      rw [List.length_map, List.length_range'] at hi₁
      rw [hcolj (N % q + i) (by omega), ite_eq_right (by omega)]
  rw [h1, h2, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]

/-- Combinatorial dimension of the Slodowy slice intersection `O ∩ S_{f_Y}` in `sl_N`,
`∑ (Y^T)_j^2 - ∑ (O^T)_j^2` (valid whenever `O` dominates `Y`). -/
def slodowyIntersectionDim {N : ℕ} (O Y : Nat.Partition N) : ℕ :=
  (Y.conjugate.parts.map (· ^ 2)).sum - (O.conjugate.parts.map (· ^ 2)).sum

/-- Definitional unfolding of `slodowyIntersectionDim`. -/
theorem slodowyIntersectionDim_def {N : ℕ} (O Y : Nat.Partition N) :
    slodowyIntersectionDim O Y =
      (Y.conjugate.parts.map (· ^ 2)).sum - (O.conjugate.parts.map (· ^ 2)).sum := by rfl

/-- When `Y = associatedVarietyPartition q N`, the orbit-slice intersection dimension
`∑ (Y^T)_j^2 - ∑ (O_q^T)_j^2` is `0` (so the Higgs branch is 0-dimensional, i.e., un-Higgsable). -/
theorem nilpotentOrbit_dim_eq_zero_at_associatedVariety (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    slodowyIntersectionDim (associatedVarietyPartition q N hq hN)
      (associatedVarietyPartition q N hq hN) = 0 := by
  rw [slodowyIntersectionDim_def, Nat.sub_self]

/-- **Transverse Slodowy-slice tangent-space dimension in `sl (Fin N) ℂ`**: combining
`IsSl2Triple.finrank_range_ad_inf_ker_ad_f_add_finrank_ker_ad` and
`TauCeti.finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts`, for any `sl₂`-triple `(h, e, f)`
and nilpotent `x ∈ slodowySlice ℂ e f`, the tangent space `[sl_N, x] ∩ ker (ad f)` to the
orbit-slice intersection satisfies `dim ([sl_N, x] ∩ ker (ad f)) + ∑ (λ_x^T)_j^2 = ∑ (λ_e^T)_j^2`.
-/
theorem slodowySlice_tangent_finrank_add {N : ℕ} (hN : 0 < N)
    {h e f x : LieAlgebra.SpecialLinear.sl (Fin N) ℂ} (t : IsSl2Triple h e f)
    (hx_slice : x ∈ TauCeti.slodowySlice ℂ e f)
    (he_nilp : IsNilpotent (Matrix.toLinAlgEquiv' (e : Matrix (Fin N) (Fin N) ℂ)))
    (hx_nilp : IsNilpotent (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ))) :
    Module.finrank ℂ
        ↥(LinearMap.range (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) x) ⊓
            LinearMap.ker (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) f)) +
        ((Module.End.jordanPartition (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ))
            hx_nilp).conjugate.parts.map (· ^ 2)).sum =
      ((Module.End.jordanPartition (Matrix.toLinAlgEquiv' (e : Matrix (Fin N) (Fin N) ℂ))
          he_nilp).conjugate.parts.map (· ^ 2)).sum := by
  have hcard : (Fintype.card (Fin N) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr hN.ne'
  have htrans := t.finrank_range_ad_inf_ker_ad_f_add_finrank_ker_ad hx_slice
  have hker_x := TauCeti.finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts hcard x hx_nilp
  have hker_e := TauCeti.finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts hcard e he_nilp
  omega

/-- **Un-Higgsability on `sl (Fin N) ℂ`**: if both `x ∈ slodowySlice ℂ e f` and `e` have Jordan
partition equal to `associatedVarietyPartition q N`, then the transverse intersection tangent
space `[sl_N, x] ∩ ker (ad f)` is zero-dimensional. -/
theorem slodowySlice_tangent_finrank_eq_zero_of_associatedVariety {q N : ℕ} (hq : 0 < q)
    (hN : 0 < N) {h e f x : LieAlgebra.SpecialLinear.sl (Fin N) ℂ} (t : IsSl2Triple h e f)
    (hx_slice : x ∈ TauCeti.slodowySlice ℂ e f)
    (he_nilp : IsNilpotent (Matrix.toLinAlgEquiv' (e : Matrix (Fin N) (Fin N) ℂ)))
    (hx_nilp : IsNilpotent (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ)))
    (he_part :
      (Module.End.jordanPartition (Matrix.toLinAlgEquiv' (e : Matrix (Fin N) (Fin N) ℂ))
        he_nilp).parts = (associatedVarietyPartition q N hq hN).parts)
    (hx_part :
      (Module.End.jordanPartition (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ))
        hx_nilp).parts = (associatedVarietyPartition q N hq hN).parts) :
    Module.finrank ℂ
        ↥(LinearMap.range (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) x) ⊓
            LinearMap.ker (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) f)) = 0 := by
  have hadd := slodowySlice_tangent_finrank_add hN t hx_slice he_nilp hx_nilp
  have hjp :
      Module.End.jordanPartition (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ)) hx_nilp =
        Module.End.jordanPartition (Matrix.toLinAlgEquiv' (e : Matrix (Fin N) (Fin N) ℂ))
          he_nilp :=
    Nat.Partition.ext (hx_part.trans he_part.symm)
  rw [hjp] at hadd
  omega

/-- **Empty-theory characterization (`q = N + 1`, L1031)**: the un-Higgsable theory
`D_{N+1}(sl_N, [N])` has empty Coulomb branch spectrum (rank `0`, trivial theory). -/
theorem coulombSpectrum_indiscrete_succ_eq_zero (N : ℕ) :
    coulombSpectrum (N + 1) N N (Nat.Partition.indiscrete N) = 0 := by
  rw [coulombSpectrum_def, Multiset.coe_eq_zero, List.map_eq_nil_iff,
    List.eq_nil_iff_forall_not_mem]
  rintro ⟨i, k⟩ hmem
  rw [mem_coulombPairs, boxesUpToCol_indiscrete] at hmem
  rcases hmem with ⟨_, _, _, hk2, hbox, hgt⟩
  have hik : i ≤ k := le_trans hbox (min_le_left k N)
  have hmul : i * (N + 1) ≤ k * (N + 1) := Nat.mul_le_mul_right (N + 1) hik
  have hle : i * (N + 1) - k * N ≤ k := by
    have : k * (N + 1) = k * N + k := by ring
    omega
  omega

/-- Column box-count formula for `associatedVarietyPartition q N` at any `k < q`:
`boxesUpToCol (associatedVarietyPartition q N) k = (N / q) * k + min k (N % q)`. -/
theorem boxesUpToCol_associatedVarietyPartition (q N : ℕ) (hq : 0 < q) (hN : 0 < N)
    {k : ℕ} (hk : k < q) :
    boxesUpToCol (associatedVarietyPartition q N hq hN) k = (N / q) * k + min k (N % q) := by
  rw [boxesUpToCol_def, associatedVarietyPartition_parts, Multiset.map_add, Multiset.sum_add,
    Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, min_eq_left hk.le]
  split_ifs with hs
  · simp
  · have hmod : N % q = 0 := Nat.eq_zero_of_not_pos hs
    simp [hmod]

/-- **Empty-theory characterization (`q < N`, L1033)**: when `N % q = 1` or `N % q = q - 1`,
the un-Higgsable theory `D_q(sl_N, [q^x, s])` has empty Coulomb branch spectrum (rank `0`). -/
theorem coulombSpectrum_associatedVariety_eq_zero_of_mod {q N : ℕ} (hq : 0 < q) (hN : 0 < N)
    (hmod : N % q = 1 ∨ N % q = q - 1) :
    coulombSpectrum q N N (associatedVarietyPartition q N hq hN) = 0 := by
  rw [coulombSpectrum_def, Multiset.coe_eq_zero, List.map_eq_nil_iff,
    List.eq_nil_iff_forall_not_mem]
  rintro ⟨i, k⟩ hmem
  rw [mem_coulombPairs] at hmem
  rcases hmem with ⟨_, _, hk1, hk2, hbox, hgt⟩
  rw [boxesUpToCol_associatedVarietyPartition q N hq hN hk2] at hbox
  set x := N / q
  have hdm : x * q + N % q = N := Nat.div_add_mod' N q
  rcases hmod with hs1 | hsq
  · rw [hs1, min_eq_right hk1] at hbox
    have hmul : i * q ≤ (x * k + 1) * q := Nat.mul_le_mul_right q hbox
    have hkn : k * N = k * (x * q) + k := by
      have hN1 : N = x * q + 1 := by omega
      rw [hN1]; ring
    have heq : (x * k + 1) * q = k * (x * q) + q := by ring
    omega
  · have hq2 : 2 ≤ q := by omega
    have hkle : k ≤ q - 1 := by omega
    rw [hsq, min_eq_left hkle] at hbox
    have hmul : i * q ≤ (x * k + k) * q := Nat.mul_le_mul_right q hbox
    have hkn : k * N + k = k * (x * q) + k * q := by
      have hN1 : N + 1 = x * q + q := by omega
      calc k * N + k = k * (N + 1) := by ring
        _ = k * (x * q + q) := by rw [hN1]
        _ = k * (x * q) + k * q := by ring
    have heq : (x * k + k) * q = k * (x * q) + k * q := by ring
    omega

/-- **Nontriviality of intermediate un-Higgsable theories (L1033)**: whenever `5 ≤ q` and
`2 ≤ N % q ≤ q - 2`, the un-Higgsable theory `D_q(sl_N, [q^x, s])` has a nonempty Coulomb branch
spectrum (explicitly containing the operator at `(i, k) = ((N / q + 1) * (N % q), N % q)`). -/
theorem coulombSpectrum_nonempty_of_associatedVariety_mid {q N : ℕ} (hq5 : 5 ≤ q) (hN : 0 < N)
    (hs1 : 2 ≤ N % q) (hs2 : N % q ≤ q - 2) :
    coulombSpectrum q N N (associatedVarietyPartition q N (by omega) hN) ≠ 0 := by
  set s := N % q
  set x := N / q
  have hq : 0 < q := by omega
  have hsq : s < q := by omega
  have hdm : x * q + s = N := Nat.div_add_mod' N q
  have hpair :
      (x * s + s, s) ∈ coulombPairs q N N (associatedVarietyPartition q N hq hN) := by
    rw [mem_coulombPairs, boxesUpToCol_associatedVarietyPartition q N hq hN hsq, min_self]
    refine ⟨?_, ?_, by omega, hsq, le_rfl, ?_⟩
    · have : 2 ≤ s := hs1; omega
    · have : x * s ≤ x * q := Nat.mul_le_mul_left x hsq.le
      omega
    · have hdiff : (x * s + s) * q = s * N + s * (q - s) := by
        have hqs : s + (q - s) = q := by omega
        calc (x * s + s) * q = s * (x * q) + s * (s + (q - s)) := by rw [hqs]; ring
          _ = s * (x * q + s) + s * (q - s) := by ring
          _ = s * N + s * (q - s) := by rw [hdm]
      have hgt : q < s * (q - s) := by
        have ha : 2 ≤ s := hs1
        have hb : 2 ≤ q - s := by omega
        nlinarith
      omega
  intro h0
  rw [coulombSpectrum_def, Multiset.coe_eq_zero, List.map_eq_nil_iff] at h0
  rw [h0] at hpair
  simp at hpair

/-- Coprime form of `coulombSpectrum_nonempty_of_associatedVariety_mid`: when `Nat.Coprime N q`
and `2 ≤ N % q ≤ q - 2`, necessarily `5 ≤ q` (excluding the non-coprime case `q = 4, s = 2`), so
the un-Higgsable theory `D_q(sl_N, [q^x, s])` is genuinely nontrivial. -/
theorem coulombSpectrum_nonempty_of_associatedVariety_mid_coprime {q N : ℕ} (hq : 0 < q)
    (hN : 0 < N) (hcop : Nat.Coprime N q) (hs1 : 2 ≤ N % q) (hs2 : N % q ≤ q - 2) :
    coulombSpectrum q N N (associatedVarietyPartition q N hq hN) ≠ 0 := by
  have hq5 : 5 ≤ q := by
    by_contra hlt
    have hq4 : q = 4 := by omega
    subst hq4
    have hs2' : N % 4 = 2 := by omega
    have h2N : 2 ∣ N := by omega
    have h24 : 2 ∣ 4 := by decide
    have h21 : 2 ∣ Nat.gcd N 4 := Nat.dvd_gcd h2N h24
    rw [hcop.gcd_eq_one] at h21
    omega
  exact coulombSpectrum_nonempty_of_associatedVariety_mid hq5 hN hs1 hs2

/-- **Dominance part bound for nilpotent Higgsings (L1033 & L1079)**: any regular puncture `[Y]`
whose nilpotent orbit lies in the closure of `O_q` (i.e., `associatedVarietyPartition q N`
dominates `Y`) has every part at most `q`. -/
theorem part_le_q_of_associatedVariety_dominates {q N : ℕ} (hq : 0 < q) (hN : 0 < N)
    {Y : Nat.Partition N} (hdom : (associatedVarietyPartition q N hq hN).Dominates Y)
    {y : ℕ} (hy : y ∈ Y.parts) : y ≤ q := by
  have h1 := (Nat.Partition.dominates_iff.mp hdom) 1
  have hy_le : y ≤ ((Y.parts.sort (· ≥ ·)).take 1).sum := by
    have hsort := Multiset.pairwise_sort Y.parts (· ≥ ·)
    have hymem : y ∈ Y.parts.sort (· ≥ ·) := (Multiset.mem_sort (· ≥ ·)).mpr hy
    cases hs : Y.parts.sort (· ≥ ·) with
    | nil => rw [hs] at hymem; simp at hymem
    | cons a l =>
      rw [hs] at hsort hymem
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
      rcases List.mem_cons.mp hymem with rfl | hl
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsort).1 y hl
  have ha_le : (((associatedVarietyPartition q N hq hN).parts.sort (· ≥ ·)).take 1).sum ≤ q := by
    cases hs : (associatedVarietyPartition q N hq hN).parts.sort (· ≥ ·) with
    | nil => simp
    | cons a l =>
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
      have hamem : a ∈ (associatedVarietyPartition q N hq hN).parts :=
        (Multiset.mem_sort (· ≥ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      exact mem_associatedVarietyPartition_le q N hq hN hamem
  exact le_trans hy_le (le_trans h1 ha_le)

end BoundaryAdmissibleVOA

/-! ### 3. Matrix-Extended $\mathcal{W}_{1+\infty}(\kappa, n; N)$ Truncation Curves and Dualities -/

section WInfTruncationCurves

/-- Truncation curve equation `n * κ - α * κ + β * (κ + N) - γ + δ = 0` for the matrix-extended
vertex operator algebra `W_{1+∞}(κ, n; N)` (Section 3.2, line 1437). -/
def wInfTruncationCurve (N : ℚ) (α β γ δ : ℕ) (κ n : ℚ) : Prop :=
  n * κ - (α : ℚ) * κ + (β : ℚ) * (κ + N) - (γ : ℚ) + (δ : ℚ) = 0

/-- Definitional unfolding of `wInfTruncationCurve`. -/
theorem wInfTruncationCurve_iff (N : ℚ) (α β γ δ : ℕ) (κ n : ℚ) :
    wInfTruncationCurve N α β γ δ κ n ↔
      n * κ - (α : ℚ) * κ + (β : ℚ) * (κ + N) - (γ : ℚ) + (δ : ℚ) = 0 := by rfl

/-- Level `k = n * κ` of the affine `gl_N` current subalgebra inside `W_{1+∞}(κ, n; N)`. -/
def wInfLevel (κ n : ℚ) : ℚ := n * κ

/-- Definitional unfolding of `wInfLevel`. -/
theorem wInfLevel_def (κ n : ℚ) : wInfLevel κ n = n * κ := by rfl

/-- Duality involution on `(κ, n)` parameters of `W_{1+∞}(κ, n; N)` (repaired from line 1451):
`(κ, n) ↦ (-N - κ, -n * κ / (N + κ))`. -/
def wInfDuality (N : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  (-N - p.1, -(p.2 * p.1) / (N + p.1))

/-- Definitional unfolding of `wInfDuality`. -/
theorem wInfDuality_def (N : ℚ) (p : ℚ × ℚ) :
    wInfDuality N p = (-N - p.1, -(p.2 * p.1) / (N + p.1)) := by rfl

/-- **Involution of `wInfDuality`**: on the open locus `κ ≠ 0` and `N + κ ≠ 0`, applying
`wInfDuality N` twice recovers `(κ, n)`. -/
theorem wInfDuality_involutive {N : ℚ} {p : ℚ × ℚ} (hκ : p.1 ≠ 0) (hNκ : N + p.1 ≠ 0) :
    wInfDuality N (wInfDuality N p) = p := by
  rcases p with ⟨κ, n⟩
  simp only [wInfDuality_def, Prod.mk.injEq] at hκ hNκ ⊢
  refine ⟨by ring, ?_⟩
  have hden : N + (-N - κ) = -κ := by ring
  rw [hden]
  have hneg : -κ ≠ 0 := neg_ne_zero.mpr hκ
  field_simp
  ring

/-- **Level invariance under `wInfDuality`**: `n' * κ' = n * κ` whenever `N + κ ≠ 0`. -/
theorem wInfDuality_level_invariant {N : ℚ} {p : ℚ × ℚ} (hNκ : N + p.1 ≠ 0) :
    wInfLevel (wInfDuality N p).1 (wInfDuality N p).2 = wInfLevel p.1 p.2 := by
  rw [wInfDuality_def, wInfLevel_def, wInfLevel_def]
  field_simp
  ring

/-- **Exchange of rectangular truncation curves under `wInfDuality`**: for `κ ≠ 0` and `N + κ ≠ 0`,
`(κ, n)` satisfies Curve 1 (`n = M`, i.e. `α = M, β = 0`) if and only if `wInfDuality N (κ, n)`
satisfies Curve 2 (`α = 0, β = M`). -/
theorem wInfDuality_swaps_truncationCurves {N : ℚ} {p : ℚ × ℚ} (hκ : p.1 ≠ 0)
    (hNκ : N + p.1 ≠ 0) (M : ℕ) :
    (p.2 = (M : ℚ)) ↔
      wInfTruncationCurve N 0 M 0 0 (wInfDuality N p).1 (wInfDuality N p).2 := by
  rw [wInfTruncationCurve_iff, wInfDuality_def]
  have h1 : (-(p.2 * p.1) / (N + p.1)) * (-N - p.1) - (0 : ℕ) * (-N - p.1) +
      (M : ℚ) * (-N - p.1 + N) - (0 : ℕ) + (0 : ℕ) = (p.2 - (M : ℚ)) * p.1 := by
    field_simp
    ring
  rw [h1, mul_eq_zero]
  constructor
  · intro h; left; linarith
  · rintro (h | h)
    · linarith
    · exact absurd h hκ

/-- Curve-to-curve form of `wInfDuality_swaps_truncationCurves`: for `N + κ ≠ 0`,
Curve 1 (`α = M, β = 0`) holds at `p` iff Curve 2 (`α = 0, β = M`) holds at `wInfDuality N p`. -/
theorem wInfDuality_curve1_iff_curve2 {N : ℚ} {p : ℚ × ℚ} (hNκ : N + p.1 ≠ 0) (M : ℕ) :
    wInfTruncationCurve N M 0 0 0 p.1 p.2 ↔
      wInfTruncationCurve N 0 M 0 0 (wInfDuality N p).1 (wInfDuality N p).2 := by
  rw [wInfTruncationCurve_iff, wInfTruncationCurve_iff, wInfDuality_def]
  have hlhs :
      p.2 * p.1 - (M : ℚ) * p.1 + (0 : ℕ) * (p.1 + N) - (0 : ℕ) + (0 : ℕ) =
        (p.2 - (M : ℚ)) * p.1 := by ring
  have hrhs :
      (-(p.2 * p.1) / (N + p.1)) * (-N - p.1) - (0 : ℕ) * (-N - p.1) +
          (M : ℚ) * (-N - p.1 + N) - (0 : ℕ) + (0 : ℕ) =
        (p.2 - (M : ℚ)) * p.1 := by
    field_simp
    ring
  rw [hlhs, hrhs]

/-- Double-truncation parameter `κ* = -(M₂ * N) / (M₁ + M₂)` at the intersection of Curve 1
(`α = M₁`) and Curve 2 (`β = M₂`). -/
def doubleTruncationKappa (M₁ M₂ N : ℕ) : ℚ :=
  -((M₂ * N : ℕ) : ℚ) / ((M₁ + M₂ : ℕ) : ℚ)

/-- Definitional unfolding of `doubleTruncationKappa`. -/
theorem doubleTruncationKappa_def (M₁ M₂ N : ℕ) :
    doubleTruncationKappa M₁ M₂ N = -((M₂ * N : ℕ) : ℚ) / ((M₁ + M₂ : ℕ) : ℚ) := by rfl

/-- **Double truncation intersection**: `(κ*, M₁)` lies simultaneously on Curve 1 (`α = M₁`)
and Curve 2 (`β = M₂`) whenever `0 < M₁ + M₂`. -/
theorem doubleTruncation_mem_both_curves {M₁ M₂ N : ℕ} (hM : 0 < M₁ + M₂) :
    wInfTruncationCurve (N : ℚ) M₁ 0 0 0 (doubleTruncationKappa M₁ M₂ N) (M₁ : ℚ) ∧
      wInfTruncationCurve (N : ℚ) 0 M₂ 0 0 (doubleTruncationKappa M₁ M₂ N) (M₁ : ℚ) := by
  have hden : ((M₁ + M₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [wInfTruncationCurve_iff, wInfTruncationCurve_iff, doubleTruncationKappa_def]
  refine ⟨by ring, ?_⟩
  push_cast at hden ⊢
  field_simp
  ring

/-- **Curve-1 rectangular `W`-algebra level at double truncation (line 1456)**:
`-M₁ * N + N + κ* = -(M₁ * N) + (M₁ * N) / (M₁ + M₂) = boundaryAdmissibleLevel (M₁ + M₂) (M₁ * N)`.
-/
theorem doubleTruncation_curve1_level {M₁ M₂ N : ℕ} (hM : 0 < M₁ + M₂) :
    -((M₁ * N : ℕ) : ℚ) + (N : ℚ) + doubleTruncationKappa M₁ M₂ N =
      boundaryAdmissibleLevel (M₁ + M₂) (M₁ * N) := by
  have hden : ((M₁ + M₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [doubleTruncationKappa_def, boundaryAdmissibleLevel_def]
  push_cast at hden ⊢
  field_simp
  ring

/-- **Curve-2 rectangular `W`-algebra level at double truncation (line 1457)**:
`-M₂ * N + (M₂ * N) / (M₂ + M₁) = boundaryAdmissibleLevel (M₁ + M₂) (M₂ * N)`. -/
theorem doubleTruncation_curve2_level (M₁ M₂ N : ℕ) :
    -((M₂ * N : ℕ) : ℚ) + ((M₂ * N : ℕ) : ℚ) / ((M₂ : ℚ) + (M₁ : ℚ)) =
      boundaryAdmissibleLevel (M₁ + M₂) (M₂ * N) := by
  rw [boundaryAdmissibleLevel_def, Nat.cast_add, add_comm (M₂ : ℚ) (M₁ : ℚ)]

/-- **Rectangular box-complement duality (line 1460)**: inside a box of height `M₁ + M₂`, the
rectangular partitions `[M₁^N]` and `[M₂^N]` are exact `complementPartition` images of each other.
-/
theorem complementPartition_rectPartition_parts {M₁ M₂ N : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (complementPartition (M₁ + M₂) (rectPartition M₁ N hM₁)
        (fun y hy ↦ by
          rw [rectPartition_parts] at hy
          rw [(Multiset.mem_replicate.mp hy).2]
          omega)).parts =
      (rectPartition M₂ N hM₂).parts := by
  rw [complementPartition_parts, rectPartition_parts, rectPartition_parts, Multiset.map_replicate,
    Nat.add_sub_cancel_left]

/-- **Coprimality equivalence for rectangular dual pairs (line 1462)**:
`Nat.Coprime (M₁ * N) (M₁ + M₂) ↔ Nat.Coprime (M₂ * N) (M₁ + M₂)`. -/
theorem coprime_rect_iff (M₁ M₂ N : ℕ) :
    Nat.Coprime (M₁ * N) (M₁ + M₂) ↔ Nat.Coprime (M₂ * N) (M₁ + M₂) := by
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  refine and_congr ?_ Iff.rfl
  rw [Nat.coprime_self_add_right, Nat.coprime_comm, add_comm M₁ M₂, Nat.coprime_self_add_right]

/-- **Statement discrepancy at line 1430 (`ql - N` vs `qN - N`)**: for `q = 5, N = 2, l = 1`,
the rectangular partition `[(q - 1)^N] = [4, 4]` has box sum `8 ≠ 5 * 1 - 2 = 3` and boundary
level `-32 / 5 ≠ -12 / 5`, whereas setting `l = N = 2` matches `5 * 2 - 2 = 8`. Moreover, for
every `1 < q` and `0 < N`, `q * l - N = (q - 1) * N ↔ l = N`. -/
theorem erratum_L1430_ql_vs_qN_counterexample :
    ((rectPartition (5 - 1) 2 (by decide)).parts.sum = 8 ∧
        5 * 1 - 2 ≠ 8 ∧
        boundaryAdmissibleLevel 5 (5 * 1 - 2) ≠ boundaryAdmissibleLevel 5 ((5 - 1) * 2) ∧
        5 * 2 - 2 = (5 - 1) * 2) ∧
      ∀ q N l : ℕ, 1 < q → 0 < N → (q * l - N = (q - 1) * N ↔ l = N) := by
  refine ⟨⟨by simp [rectPartition_parts], by decide, ?_, by decide⟩, ?_⟩
  · rw [boundaryAdmissibleLevel_def, boundaryAdmissibleLevel_def]
    norm_num
  · intro q N l hq hN
    have h1 : (q - 1) * N + N = q * N := by
      calc (q - 1) * N + N = (q - 1 + 1) * N := by ring
        _ = q * N := by rw [Nat.sub_add_cancel (by omega)]
    constructor
    · intro h
      have hpos : 0 < (q - 1) * N := Nat.mul_pos (by omega) hN
      have hge : N ≤ q * l := by omega
      have hmul : q * l = q * N := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    · intro hl
      rw [hl]
      omega

/-- **Statement discrepancy at line 1451 (swapped coordinates in duality map)**: the literal
line 1451 map `τ(n, κ) = (-N - κ, -nκ / (N + κ))` fails to be involutive and fails to map
Curve 1 (`α = 3`) to Curve 2 (`β = 3`) at `(N, n, κ) = (2, 3, 1)`, whereas the repaired map
`wInfDuality 2 (1, 3)` (acting on `(κ, n)`) is involutive and maps Curve 1 to Curve 2. -/
theorem erratum_L1451_swapped_duality_counterexample :
    let τ : ℚ × ℚ → ℚ × ℚ := fun p ↦ (-2 - p.2, -(p.1 * p.2) / (2 + p.2))
    τ (τ (3, 1)) ≠ (3, 1) ∧
      ¬ wInfTruncationCurve 2 0 3 0 0 (τ (3, 1)).2 (τ (3, 1)).1 ∧
      wInfDuality 2 (wInfDuality 2 (1, 3)) = (1, 3) ∧
      wInfTruncationCurve 2 0 3 0 0 (wInfDuality 2 (1, 3)).1 (wInfDuality 2 (1, 3)).2 := by
  intro τ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    norm_num [τ] at h1
  · rw [wInfTruncationCurve_iff]
    norm_num [τ]
  · exact wInfDuality_involutive (by norm_num) (by norm_num)
  · exact (wInfDuality_swaps_truncationCurves (by norm_num) (by norm_num) 3).mp rfl

/-- **Statement discrepancy at line 1453 (`M₂ + N` vs `M₁ + M₂` denominator)**: for
`(N, M₁, M₂) = (2, 3, 1)`, the literal formula `κ_lit = -(M₂ * N) / (M₂ + N) = -2 / 3` fails
Curve 2 (`β = 1`, `n = 3`) and gives Curve-1 level `-14 / 3 ≠ -9 / 2`, whereas the repaired
formula `doubleTruncationKappa 3 1 2 = -1 / 2` satisfies both curves and matches
`boundaryAdmissibleLevel 4 6 = -9 / 2`. -/
theorem erratum_L1453_double_truncation_denom_counterexample :
    let κLit : ℚ := -((1 * 2 : ℕ) : ℚ) / ((1 + 2 : ℕ) : ℚ)
    ¬ wInfTruncationCurve 2 0 1 0 0 κLit 3 ∧
      -((3 * 2 : ℕ) : ℚ) + 2 + κLit ≠ boundaryAdmissibleLevel (3 + 1) (3 * 2) ∧
      wInfTruncationCurve 2 3 0 0 0 (doubleTruncationKappa 3 1 2) 3 ∧
      wInfTruncationCurve 2 0 1 0 0 (doubleTruncationKappa 3 1 2) 3 ∧
      -((3 * 2 : ℕ) : ℚ) + 2 + doubleTruncationKappa 3 1 2 =
        boundaryAdmissibleLevel (3 + 1) (3 * 2) := by
  intro κLit
  have hboth := doubleTruncation_mem_both_curves (M₁ := 3) (M₂ := 1) (N := 2) (by decide)
  have hlv := doubleTruncation_curve1_level (M₁ := 3) (M₂ := 1) (N := 2) (by decide)
  refine ⟨?_, ?_, by simpa using hboth.1, by simpa using hboth.2, by simpa using hlv⟩
  · rw [wInfTruncationCurve_iff]
    norm_num [κLit]
  · rw [boundaryAdmissibleLevel_def]
    norm_num [κLit]

end WInfTruncationCurves

end Papers.arxiv_2311_12123
