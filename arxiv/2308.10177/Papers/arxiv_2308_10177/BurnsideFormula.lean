module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, "A partition formula from
   idempotents", arXiv:2308.10177v1, https://arxiv.org/abs/2308.10177v1. Original paper copyright
   (c) 2023 Charlotte Aten, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2308_10177.Isotropy

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Ring

/-!
# Burnside's Lemma and the Partition Formula from Idempotents

This module formalizes Section 1 (`\label{eq:main_formula}`, lines 67–77) and Section 5
(`\label{sec:burnside}`, lines 233–288) of Charlotte Aten, *A partition formula from idempotents*
(`arXiv:2308.10177v1`, `idempotents2023.tex`) in Lean with standard
axioms.

Combining Burnside's lemma with Section 4's orbit–partition bijection, we express $p(|X|)$ as
$\frac{1}{|X|!} \sum_{f \in I(X)} |\mathrm{Stab}(f)|$ on finite sets $X$, with corresponding
corollaries for representations of `FreeIdempotentMonoidOne`. Specializing to
$[n] = \{1, \dots, n\}$ (`↥(Finset.Icc 1 n)`), we define $\varpi(f) : [n] \to \{0, \dots, n\}$
(`IdempotentEnd.fiberSizeCount`), derive the product formula for $|\mathrm{Stab}(f)|$ from
`IdempotentEnd.stabilizerMulEquivPi`, count idempotents realizing each profile $g \in V_n$
(`IdempotentEnd.partitionProfileSet`), prove `\label{eq:main_formula}`, and formalize the Section 5
partial-sum and full-tuple reformulations.

## Main declarations

- `IdempotentEnd.finsum_natCard_fixedBy_eq_factorial_mul_card_partition`,
  `IdempotentEnd.factorial_mul_card_partition_eq_finsum_natCard_stabilizer`,
  `IdempotentEnd.card_partition_eq_one_div_factorial_mul_finsum_natCard_stabilizer`,
  `IdempotentEnd.factorial_mul_card_partition_eq_sum_natCard_stabilizer`,
  `IdempotentEnd.card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer`: Burnside and
  stabilizer-sum partition formulas on finite sets, `[n]` specializations, and
  `MonoidRepresentation` corollaries.
- `IdempotentEnd.fiberSizeCount`, `IdempotentEnd.fiberCardEqSubtypeEquivRange`,
  `IdempotentEnd.coe_fiberSizeCount_eq_count_parts`,
  `IdempotentEnd.fiberSizeCount_eq_fiberSizeCount_iff`,
  `IdempotentEnd.natCard_stabilizer_eq_prod_fiberSizeCount`,
  `IdempotentEnd.natCard_stabilizer_eq_prod_of_fiberSizeCount_eq`: multiplicity profile $\varpi(f)$
  and stabilizer cardinality product formula.
- `IdempotentEnd.partitionProfileSet`, `IdempotentEnd.partitionProfileSet_eq_setOf`,
  `IdempotentEnd.partitionProfileSetEquivPartition`,
  `IdempotentEnd.natCard_subtype_fiberSizeCount_eq`, `IdempotentEnd.card_filter_fiberSizeCount_eq`:
  profile set $V_n = \varpi(I([n]))$, bijection with `Nat.Partition n`, and fiber counts.
- `IdempotentEnd.card_partition_eq_one_div_factorial_mul_sum`,
  `IdempotentEnd.factorial_mul_card_partition_eq_sum`,
  `IdempotentEnd.sum_Icc_factorial_mul_card_partition_eq_double_sum`,
  `IdempotentEnd.sum_Icc_factorial_mul_card_partition_eq_sigma_sum`: main partition formula
  (`\label{eq:main_formula}`) and partial sums from $n = 1$ to $m$.
- `IdempotentEnd.profileWeight`, `IdempotentEnd.extendProfileToWeight`,
  `IdempotentEnd.sigmaPartitionProfileSetEquivBoundedWeight`,
  `IdempotentEnd.exists_gt_profileWeight_of_two_le`, `IdempotentEnd.fullTuplePartitionSum`,
  `IdempotentEnd.fullTuplePartitionSum_eq_sum_profileWeight`,
  `IdempotentEnd.fullTuplePartitionSum_eq_one_add_sum_Icc_add_filter_gt`,
  `IdempotentEnd.fullTuplePartitionSum_eq_sum_factorial`: weight $n(g)$, zero-extension bijection,
  and full-tuple sum evaluations.

## Source correspondence

Corresponds to `idempotents2023.tex` (`arXiv:2308.10177v1`):
- Section 1 (`\label{eq:main_formula}`, lines 67–77 & line 81):
  `IdempotentEnd.partitionProfileSet`, `IdempotentEnd.partitionProfileSet_eq_setOf`,
  `IdempotentEnd.card_partition_eq_one_div_factorial_mul_sum`
- Section 5 (`\label{sec:burnside}`, lines 233–288):
  - General finite sets and $[n]$ specialization (lines 235–242):
    `IdempotentEnd.finsum_natCard_fixedBy_eq_factorial_mul_card_partition`,
    `IdempotentEnd.factorial_mul_card_partition_eq_finsum_natCard_stabilizer`,
    `IdempotentEnd.card_partition_eq_one_div_factorial_mul_finsum_natCard_stabilizer`,
    `IdempotentEnd.sum_card_fixedBy_eq_factorial_mul_card_partition`,
    `IdempotentEnd.factorial_mul_card_partition_eq_sum_natCard_stabilizer`,
    `IdempotentEnd.card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer`,
    `MonoidRepresentation.card_partition_eq_one_div_factorial_mul_finsum_natCard_stabilizer`,
    `MonoidRepresentation.card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer`,
    `IdempotentEnd.factorial_mul_card_partition_eq_sum_natCard_stabilizer_Icc`,
    `IdempotentEnd.card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer_Icc`
  - Multiplicity map $\varpi(f)$ and $|\mathrm{Stab}(f)|$ product (lines 244–255):
    `IdempotentEnd.fiberSizeCount`, `IdempotentEnd.fiberCardEqSubtypeEquivRange`,
    `IdempotentEnd.coe_fiberSizeCount_eq_count_parts`,
    `IdempotentEnd.fiberSizeCount_eq_fiberSizeCount_iff`,
    `IdempotentEnd.natCard_stabilizer_eq_prod_fiberSizeCount`,
    `IdempotentEnd.natCard_stabilizer_eq_prod_of_fiberSizeCount_eq`
  - Counting $|\{f \in I([n]) \mid \varpi(f) = g\}|$, $V_n$, and `\label{eq:main_formula}`
    (lines 257–265): `IdempotentEnd.natCard_subtype_fiberSizeCount_eq`,
    `IdempotentEnd.card_filter_fiberSizeCount_eq`,
    `IdempotentEnd.sum_Iio_mul_eq_sum_filter_le_pred`,
    `IdempotentEnd.outer_choose_bound_of_mem_partitionProfileSet`,
    `IdempotentEnd.inner_choose_bound_of_mem_partitionProfileSet`,
    `IdempotentEnd.partitionProfileSetEquivPartition`,
    `IdempotentEnd.card_partition_eq_one_div_factorial_mul_sum`
  - Rewritings, partial sums, and full-tuple sum (lines 269–288):
    `IdempotentEnd.factorial_mul_card_partition_eq_sum`,
    `IdempotentEnd.sum_Icc_factorial_mul_card_partition_eq_double_sum`,
    `IdempotentEnd.sum_Icc_factorial_mul_card_partition_eq_sigma_sum`,
    `IdempotentEnd.profileWeight`, `IdempotentEnd.extendProfileToWeight`,
    `IdempotentEnd.sigmaPartitionProfileSetEquivBoundedWeight`,
    `IdempotentEnd.exists_gt_profileWeight_of_two_le`, `IdempotentEnd.fullTuplePartitionSum`,
    `IdempotentEnd.fullTuplePartitionSum_eq_sum_profileWeight`,
    `IdempotentEnd.fullTuplePartitionSum_eq_one_add_sum_Icc_add_filter_gt`,
    `IdempotentEnd.fullTuplePartitionSum_eq_sum_factorial`
-/

@[expose] public section

universe u

namespace Papers.arxiv_2308_10177

/-! ### Burnside's Lemma and Stabilizer-Sum Formulas on General Finite Sets -/

namespace IdempotentEnd

private def sigmaFixedByEquivSigmaStabilizer (X : Type u) :
    (Σ σ : Equiv.Perm X, ↥(MulAction.fixedBy (IdempotentEnd X) σ)) ≃
      (Σ f : IdempotentEnd X, ↥(MulAction.stabilizer (Equiv.Perm X) f)) where
  toFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
  invFun q := ⟨q.2.1, ⟨q.1, q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mul_eq_one_div_mul_rat {d a b : ℕ} (hd : d ≠ 0) (h : d * a = b) :
    (a : ℚ) = (1 / (d : ℚ)) * (b : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hq : (d : ℚ) * (a : ℚ) = (b : ℚ) := by exact_mod_cast h
  rw [← hq, one_div, inv_mul_cancel_left₀ hdq]

/-- Burnside's lemma for `Equiv.Perm X` acting on `IdempotentEnd X` (`Fintype` / `DecidableEq`). -/
theorem sum_card_fixedBy_eq_factorial_mul_card_partition (X : Type u) [Fintype X] [DecidableEq X] :
    (∑ σ : Equiv.Perm X, Fintype.card ↥(MulAction.fixedBy (IdempotentEnd X) σ)) =
      (Fintype.card X).factorial * Fintype.card (Nat.Partition (Fintype.card X)) := by
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, card_orbits_eq_card_partition,
    Fintype.card_perm, Nat.mul_comm]

/-- Burnside's lemma (`∑ᶠ` / `Nat.card` form without `DecidableEq`) on any finite type `X`. -/
theorem finsum_natCard_fixedBy_eq_factorial_mul_card_partition (X : Type u) [Fintype X] :
    (∑ᶠ σ : Equiv.Perm X, Nat.card ↥(MulAction.fixedBy (IdempotentEnd X) σ)) =
      (Fintype.card X).factorial * Fintype.card (Nat.Partition (Fintype.card X)) := by
  classical
  rw [finsum_eq_sum_of_fintype]; simp_rw [Nat.card_eq_fintype_card]
  exact sum_card_fixedBy_eq_factorial_mul_card_partition X

/-- Stabilizer-sum partition identity $|X|! \cdot p(|X|) = \sum_{f \in I(X)} |\mathrm{Stab}(f)|$. -/
theorem factorial_mul_card_partition_eq_sum_natCard_stabilizer (X : Type u) [Fintype X]
    [DecidableEq X] :
    (Fintype.card X).factorial * Fintype.card (Nat.Partition (Fintype.card X)) =
      ∑ f : IdempotentEnd X, Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) f) := by
  rw [← sum_card_fixedBy_eq_factorial_mul_card_partition X]
  simp_rw [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
  exact Fintype.card_congr (sigmaFixedByEquivSigmaStabilizer X)

/-- Normalized stabilizer-sum formula
$p(|X|) = \frac{1}{|X|!} \sum_{f \in I(X)} |\mathrm{Stab}(f)|$. -/
theorem card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer (X : Type u) [Fintype X]
    [DecidableEq X] :
    (Fintype.card (Nat.Partition (Fintype.card X)) : ℚ) =
      (1 / ((Fintype.card X).factorial : ℚ)) *
        ∑ f : IdempotentEnd X, (Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) f) : ℚ) := by
  simpa only [Nat.cast_sum] using mul_eq_one_div_mul_rat (Nat.factorial_ne_zero (Fintype.card X))
    (factorial_mul_card_partition_eq_sum_natCard_stabilizer X)

/-- Stabilizer-sum partition identity (`∑ᶠ` form without `DecidableEq`) on any finite type `X`. -/
theorem factorial_mul_card_partition_eq_finsum_natCard_stabilizer (X : Type u) [Fintype X] :
    (Fintype.card X).factorial * Fintype.card (Nat.Partition (Fintype.card X)) =
      ∑ᶠ f : IdempotentEnd X, Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) f) := by
  classical
  rw [finsum_eq_sum_of_fintype]; exact factorial_mul_card_partition_eq_sum_natCard_stabilizer X

/-- Normalized stabilizer-sum formula (`∑ᶠ` form without `DecidableEq`) in $\mathbb{Q}$. -/
theorem card_partition_eq_one_div_factorial_mul_finsum_natCard_stabilizer (X : Type u) [Fintype X] :
    (Fintype.card (Nat.Partition (Fintype.card X)) : ℚ) =
      (1 / ((Fintype.card X).factorial : ℚ)) *
        ∑ᶠ f : IdempotentEnd X, (Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) f) : ℚ) := by
  classical
  rw [finsum_eq_sum_of_fintype]
  exact card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer X

end IdempotentEnd

namespace MonoidRepresentation

/-- `MonoidRepresentation.freeIdempotentMulActionEquiv` preserves conjugation stabilizers. -/
@[simp, grind =]
theorem stabilizer_freeIdempotentMulActionEquiv_apply {X : Type u}
    (ρ : MonoidRepresentation FreeIdempotentMonoidOne X) :
    MulAction.stabilizer (Equiv.Perm X) (freeIdempotentMulActionEquiv X ρ) =
      MulAction.stabilizer (Equiv.Perm X) ρ := by
  ext σ; simp only [MulAction.mem_stabilizer_iff,
    ← (freeIdempotentMulActionEquiv X).map_smul σ ρ, EquivLike.apply_eq_iff_eq]

/-- Stabilizer-sum partition identity for representations of `FreeIdempotentMonoidOne`. -/
theorem factorial_mul_card_partition_eq_sum_natCard_stabilizer (X : Type u) [Fintype X]
    [DecidableEq X] :
    (Fintype.card X).factorial * Fintype.card (Nat.Partition (Fintype.card X)) =
      ∑ ρ : MonoidRepresentation FreeIdempotentMonoidOne X,
        Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) ρ) := by
  rw [IdempotentEnd.factorial_mul_card_partition_eq_sum_natCard_stabilizer X,
    ← Equiv.sum_comp (freeIdempotentMulActionEquiv X).toEquiv]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  change Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) (freeIdempotentMulActionEquiv X ρ)) = _
  rw [stabilizer_freeIdempotentMulActionEquiv_apply]

/-- Normalized stabilizer-sum formula in $\mathbb{Q}$ for `FreeIdempotentMonoidOne`. -/
theorem card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer (X : Type u) [Fintype X]
    [DecidableEq X] :
    (Fintype.card (Nat.Partition (Fintype.card X)) : ℚ) =
      (1 / ((Fintype.card X).factorial : ℚ)) *
        ∑ ρ : MonoidRepresentation FreeIdempotentMonoidOne X,
          (Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) ρ) : ℚ) := by
  rw [IdempotentEnd.card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer X,
    ← Equiv.sum_comp (freeIdempotentMulActionEquiv X).toEquiv]
  congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  change (Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) (freeIdempotentMulActionEquiv X ρ)) : ℚ) =
    _
  rw [stabilizer_freeIdempotentMulActionEquiv_apply]

/-- Stabilizer-sum partition identity (`∑ᶠ` form) for `FreeIdempotentMonoidOne`. -/
theorem factorial_mul_card_partition_eq_finsum_natCard_stabilizer (X : Type u) [Fintype X] :
    (Fintype.card X).factorial * Fintype.card (Nat.Partition (Fintype.card X)) =
      ∑ᶠ ρ : MonoidRepresentation FreeIdempotentMonoidOne X,
        Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) ρ) := by
  classical
  rw [finsum_eq_sum_of_fintype]; exact factorial_mul_card_partition_eq_sum_natCard_stabilizer X

/-- Normalized stabilizer-sum formula (`∑ᶠ` form) in $\mathbb{Q}$ for `FreeIdempotentMonoidOne`. -/
theorem card_partition_eq_one_div_factorial_mul_finsum_natCard_stabilizer (X : Type u) [Fintype X] :
    (Fintype.card (Nat.Partition (Fintype.card X)) : ℚ) =
      (1 / ((Fintype.card X).factorial : ℚ)) *
        ∑ᶠ ρ : MonoidRepresentation FreeIdempotentMonoidOne X,
          (Nat.card ↥(MulAction.stabilizer (Equiv.Perm X) ρ) : ℚ) := by
  classical
  rw [finsum_eq_sum_of_fintype]
  exact card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer X

end MonoidRepresentation

/-! ### Specialization to `[n] = ↥(Finset.Icc 1 n)` and Fiber-Size Multiplicity Map `ϖ` -/

namespace IdempotentEnd

private theorem card_Icc_one (n : ℕ) : Fintype.card ↥(Finset.Icc 1 n) = n := by
  rw [Fintype.card_coe, Nat.card_Icc]; omega

private theorem natCard_subtype_Icc_le {n : ℕ} (P : ↥(Finset.Icc 1 n) → Prop) :
    Nat.card {x : ↥(Finset.Icc 1 n) // P x} ≤ n := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, card_Icc_one])

/-- Stabilizer-sum identity specialized to $[n]$:
$n! \cdot p(n) = \sum_{f \in I([n])} |\mathrm{Stab}(f)|$. -/
theorem factorial_mul_card_partition_eq_sum_natCard_stabilizer_Icc (n : ℕ) :
    n.factorial * Fintype.card (Nat.Partition n) =
      ∑ f : IdempotentEnd ↥(Finset.Icc 1 n),
        Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f) := by
  have h := factorial_mul_card_partition_eq_sum_natCard_stabilizer ↥(Finset.Icc 1 n)
  rwa [card_Icc_one] at h

/-- Normalized stabilizer-sum formula in $\mathbb{Q}$ on $[n]$:
$p(n) = \frac{1}{n!} \sum_{f \in I([n])} |\mathrm{Stab}(f)|$. -/
theorem card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer_Icc (n : ℕ) :
    (Fintype.card (Nat.Partition n) : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ f : IdempotentEnd ↥(Finset.Icc 1 n),
          (Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f) : ℚ) := by
  have h := card_partition_eq_one_div_factorial_mul_sum_natCard_stabilizer ↥(Finset.Icc 1 n)
  rwa [card_Icc_one] at h

/-- The fiber-size multiplicity profile $\varpi(f) : [n] \to \{0, \dots, n\}$ of $f \in I([n])$,
defined by $\varpi(f)(k) \coloneqq |\{x \in [n] \mid |f^{-1}(x)| = k\}|$. -/
noncomputable def fiberSizeCount (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n)) :
    ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n) :=
  fun k ↦ ⟨Nat.card {x : ↥(Finset.Icc 1 n) // Nat.card ↥(f.fiber x) = k.1},
    by exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, natCard_subtype_Icc_le _⟩⟩

/-- Definitional formula for `IdempotentEnd.fiberSizeCount`. -/
theorem fiberSizeCount_def (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n)) (k : ↥(Finset.Icc 1 n)) :
    (fiberSizeCount n f k : ℕ) = Nat.card {x : ↥(Finset.Icc 1 n) // Nat.card ↥(f.fiber x) = k.1} :=
  rfl

/-- Coerced evaluation of `IdempotentEnd.fiberSizeCount`. -/
@[simp, grind =]
theorem coe_fiberSizeCount_apply (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n))
    (k : ↥(Finset.Icc 1 n)) :
    (fiberSizeCount n f k : ℕ) = Nat.card {x : ↥(Finset.Icc 1 n) // Nat.card ↥(f.fiber x) = k.1} :=
  rfl

private theorem mem_range_of_natCard_fiber_eq {n : ℕ} {f : IdempotentEnd ↥(Finset.Icc 1 n)}
    {x : ↥(Finset.Icc 1 n)} {k : ↥(Finset.Icc 1 n)} (hx : Nat.card ↥(f.fiber x) = k.1) :
    x ∈ Set.range f := by
  obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp (hx ▸ (Finset.mem_Icc.mp k.2).1)
  exact fiber_nonempty_iff_mem_range.mp ⟨y, hy⟩

/-- Computable bijection identifying points $x \in [n]$ whose fiber under $f \in I([n])$ has size
$k \ge 1$ with image points $x \in \mathrm{Im}(f)$ whose fiber has size $k$. -/
def fiberCardEqSubtypeEquivRange (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n))
    (k : ↥(Finset.Icc 1 n)) :
    {x : ↥(Finset.Icc 1 n) // Nat.card ↥(f.fiber x) = k.1} ≃
      {x : ↥(Set.range f) // Nat.card ↥(f.fiber x.1) = k.1} where
  toFun x := ⟨⟨x.1, by exact mem_range_of_natCard_fiber_eq x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coerced forward evaluation of `IdempotentEnd.fiberCardEqSubtypeEquivRange`. -/
@[grind =]
theorem coe_fiberCardEqSubtypeEquivRange_apply (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n))
    (k : ↥(Finset.Icc 1 n)) (x : {x : ↥(Finset.Icc 1 n) // Nat.card ↥(f.fiber x) = k.1}) :
    ((fiberCardEqSubtypeEquivRange n f k x : ↥(Set.range f)) : ↥(Finset.Icc 1 n)) = x.1 := rfl

/-- Coerced inverse evaluation of `IdempotentEnd.fiberCardEqSubtypeEquivRange`. -/
@[grind =]
theorem coe_fiberCardEqSubtypeEquivRange_symm_apply (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n))
    (k : ↥(Finset.Icc 1 n)) (x : {x : ↥(Set.range f) // Nat.card ↥(f.fiber x.1) = k.1}) :
    ((fiberCardEqSubtypeEquivRange n f k).symm x : ↥(Finset.Icc 1 n)) = x.1.1 := rfl

/-- For every $k \in [n]$, $\varpi(f)(k)$ equals the multiplicity of $k$ in `f.toPartition`. -/
theorem coe_fiberSizeCount_eq_count_parts (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n))
    (k : ↥(Finset.Icc 1 n)) :
    (fiberSizeCount n f k : ℕ) = f.toPartition.parts.count k.1 := by
  rw [coe_fiberSizeCount_apply, Nat.card_congr (fiberCardEqSubtypeEquivRange n f k),
    ← count_parts_toPartition]

/-- Conjugation invariance of `IdempotentEnd.fiberSizeCount`. -/
@[simp, grind =]
theorem fiberSizeCount_smul (n : ℕ) (σ : Equiv.Perm ↥(Finset.Icc 1 n))
    (f : IdempotentEnd ↥(Finset.Icc 1 n)) :
    fiberSizeCount n (σ • f) = fiberSizeCount n f := by
  funext k; apply Subtype.ext
  rw [coe_fiberSizeCount_eq_count_parts, coe_fiberSizeCount_eq_count_parts, toPartition_smul]

/-- Two idempotents $f_1, f_2 \in I([n])$ satisfy $\varpi(f_1) = \varpi(f_2)$ iff they are
conjugate under `Equiv.Perm ↥(Finset.Icc 1 n)`. -/
theorem fiberSizeCount_eq_fiberSizeCount_iff (n : ℕ) (f₁ f₂ : IdempotentEnd ↥(Finset.Icc 1 n)) :
    fiberSizeCount n f₁ = fiberSizeCount n f₂ ↔
      ∃ σ : Equiv.Perm ↥(Finset.Icc 1 n), σ • f₁ = f₂ := by
  rw [← toPartition_eq_toPartition_iff]
  refine ⟨fun h ↦ Nat.Partition.ext (Multiset.ext.mpr fun m ↦ ?_), fun hp ↦ ?_⟩
  · by_cases hm : m ∈ Finset.Icc 1 n
    · have hk := congrArg (fun g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n) ↦ (g ⟨m, hm⟩ : ℕ)) h
      rwa [coe_fiberSizeCount_eq_count_parts, coe_fiberSizeCount_eq_count_parts] at hk
    · have hnot : ∀ f : IdempotentEnd ↥(Finset.Icc 1 n), m ∉ f.toPartition.parts := fun f hmf ↦
        hm <| Finset.mem_Icc.mpr ⟨f.toPartition.parts_pos hmf,
          (f.toPartition.le_of_mem_parts hmf).trans (card_Icc_one n).le⟩
      rw [Multiset.count_eq_zero.mpr (hnot f₁), Multiset.count_eq_zero.mpr (hnot f₂)]
  · funext k; apply Subtype.ext
    rw [coe_fiberSizeCount_eq_count_parts, coe_fiberSizeCount_eq_count_parts, hp]

/-! ### Stabilizer Cardinality Product Formula via `stabilizerMulEquivPi` -/

private noncomputable def etaClassFiberSize (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n))
    (U : ↥(Set.range f.eta)) : ↥(Finset.Icc 1 n) :=
  ⟨Nat.card ↥(f.fiber (f.repOfMemRangeEta U).1), by
    have _ : Nonempty ↥(f.fiber (f.repOfMemRangeEta U).1) :=
      ⟨⟨(f.repOfMemRangeEta U).1, self_mem_fiber_of_mem_range (f.repOfMemRangeEta_mem_range U)⟩⟩
    exact Finset.mem_Icc.mpr ⟨Nat.card_pos, natCard_subtype_Icc_le _⟩⟩

private noncomputable def equivOfNatCardEq {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α = Nat.card β) : α ≃ β :=
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hcard : Fintype.card α = Fintype.card β :=
    (Nat.card_eq_fintype_card (α := α)).symm.trans (h.trans (Nat.card_eq_fintype_card (α := β)))
  (Fintype.equivFin α).trans ((Equiv.cast (congrArg Fin hcard)).trans (Fintype.equivFin β).symm)

private theorem etaClassFiberSize_injective (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n)) :
    Function.Injective (etaClassFiberSize n f) := by
  intro U₁ U₂ h; apply Subtype.ext
  rw [← f.eta_eq_of_mem (f.repOfMemRangeEta U₁), ← f.eta_eq_of_mem (f.repOfMemRangeEta U₂)]
  exact eta_eq_eta_iff.mpr (Cardinal.mk_congr (equivOfNatCardEq (congrArg Subtype.val h)))

private theorem natCard_etaClass_eq_fiberSizeCount (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n))
    (U : ↥(Set.range f.eta)) :
    Nat.card ↥U.1 = (fiberSizeCount n f (etaClassFiberSize n f U)).1 := by
  rw [coe_fiberSizeCount_apply]; refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
  rw [(f.eta_eq_of_mem (f.repOfMemRangeEta U)).symm, mem_eta_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ Nat.card_congr (Classical.choice (Cardinal.eq.mp hc.symm)), fun hy ↦
    ⟨mem_range_of_natCard_fiber_eq (k := etaClassFiberSize n f U) hy,
      Cardinal.mk_congr (equivOfNatCardEq hy.symm)⟩⟩

private theorem fiberSizeCount_eq_zero_of_forall_etaClassFiberSize_ne (n : ℕ)
    (f : IdempotentEnd ↥(Finset.Icc 1 n)) (k : ↥(Finset.Icc 1 n))
    (hk : ∀ U : ↥(Set.range f.eta), etaClassFiberSize n f U ≠ k) :
    (fiberSizeCount n f k).1 = 0 := by
  by_contra hne
  obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
  let xr : ↥(Set.range f) := ⟨x, mem_range_of_natCard_fiber_eq hx⟩
  let U : ↥(Set.range f.eta) := ⟨f.eta xr, ⟨xr, rfl⟩⟩
  have hcard_eq : Nat.card ↥(f.fiber (f.repOfMemRangeEta U).1) = Nat.card ↥(f.fiber x) :=
    Nat.card_congr (Classical.choice (Cardinal.eq.mp
      (f.cardinalMk_fiber_eq_of_mem_range_eta U (f.repOfMemRangeEta U) ⟨x, f.self_mem_eta xr⟩)))
  exact hk U (Subtype.ext (hcard_eq.trans hx))

/-- Product formula for $|\mathrm{Stab}(f)|$ derived directly from
`IdempotentEnd.stabilizerMulEquivPi` and `IdempotentEnd.natCard_isotropyFactor_of_mem`. -/
theorem natCard_stabilizer_eq_prod_fiberSizeCount (n : ℕ) (f : IdempotentEnd ↥(Finset.Icc 1 n)) :
    Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f) =
      ∏ k : ↥(Finset.Icc 1 n),
        (k.1 - 1).factorial ^ (fiberSizeCount n f k).1 * ((fiberSizeCount n f k).1).factorial := by
  classical
  let _ : Fintype ↥(Set.range f.eta) := Fintype.ofFinite _
  let _ : ∀ U : ↥(Set.range f.eta), Fintype (IsotropyFactor f U) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr (stabilizerMulEquivPi f).toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  let term : ↥(Finset.Icc 1 n) → ℕ := fun k ↦
    (k.1 - 1).factorial ^ (fiberSizeCount n f k).1 * ((fiberSizeCount n f k).1).factorial
  have hfactor : ∀ U : ↥(Set.range f.eta),
      Fintype.card (IsotropyFactor f U) = term (etaClassFiberSize n f U) := fun U ↦ by
    rw [← Nat.card_eq_fintype_card, natCard_isotropyFactor_of_mem f U (f.repOfMemRangeEta U),
      natCard_etaClass_eq_fiberSizeCount]; rfl
  simp_rw [hfactor]
  rw [← Finset.prod_image (f := term) (g := etaClassFiberSize n f)
    (fun U _ V _ h ↦ etaClassFiberSize_injective n f h)]
  refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hk0 := fiberSizeCount_eq_zero_of_forall_etaClassFiberSize_ne n f k fun U hU ↦
    hk (Finset.mem_image.mpr ⟨U, Finset.mem_univ U, hU⟩)
  change (k.1 - 1).factorial ^ (fiberSizeCount n f k).1 *
    ((fiberSizeCount n f k).1).factorial = 1
  rw [hk0]; rfl

/-- Stabilizer cardinality product formula when $\varpi(f) = g$. -/
theorem natCard_stabilizer_eq_prod_of_fiberSizeCount_eq (n : ℕ)
    (f : IdempotentEnd ↥(Finset.Icc 1 n)) (g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n))
    (hg : fiberSizeCount n f = g) :
    Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f) =
      ∏ k : ↥(Finset.Icc 1 n), (k.1 - 1).factorial ^ (g k).1 * ((g k).1).factorial := by
  rw [← hg, natCard_stabilizer_eq_prod_fiberSizeCount]

/-! ### Profile Set `V_n = ϖ(I([n]))` and Computable Bijection with Integer Partitions -/

/-- The set $V_n \coloneqq \varpi(I([n]))$ of fiber-size multiplicity profiles on $[n]$. -/
noncomputable def partitionProfileSet (n : ℕ) : Set (↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n)) :=
  Set.range (fiberSizeCount n)

/-- Definitional formula for `IdempotentEnd.partitionProfileSet`. -/
theorem partitionProfileSet_def (n : ℕ) : partitionProfileSet n = Set.range (fiberSizeCount n) :=
  rfl

private theorem sum_mul_count_parts_partition {n : ℕ} (p : Nat.Partition n) :
    (∑ k : ↥(Finset.Icc 1 n), k.1 * p.parts.count k.1) = n := by
  rw [Finset.sum_coe_sort (Finset.Icc 1 n) (fun k ↦ k * p.parts.count k)]
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun a ha ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp ha),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp ha)⟩
  have hsum : (∑ k ∈ Finset.Icc 1 n, k * p.parts.count k) =
      ∑ k ∈ p.parts.toFinset, p.parts.count k • k := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, Nat.mul_comm]
    · intro k _ hk; rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hk), Nat.mul_zero]
  have hmap : (∑ k ∈ p.parts.toFinset, p.parts.count k • k) = p.parts.sum := by
    simpa using (Finset.sum_multiset_map_count p.parts id).symm
  rw [hsum, hmap, p.parts_sum]

private theorem count_sum_replicate (n : ℕ) (g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n))
    (k : ↥(Finset.Icc 1 n)) :
    (∑ j : ↥(Finset.Icc 1 n), Multiset.replicate (g j).1 j.1).count k.1 = (g k).1 := by
  rw [Multiset.count_sum']; simp_rw [Multiset.count_replicate, Subtype.ext_iff.symm]; simp

private theorem parts_pos_sum_replicate {n : ℕ} (g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n))
    {a : ℕ} (ha : a ∈ ∑ k : ↥(Finset.Icc 1 n), Multiset.replicate (g k).1 k.1) : 0 < a := by
  obtain ⟨k, -, hk⟩ := Multiset.mem_sum.mp ha
  exact (Multiset.mem_replicate.mp hk).2 ▸ (Finset.mem_Icc.mp k.2).1

private theorem parts_sum_sum_replicate {n : ℕ} (g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n))
    (hg : (∑ k : ↥(Finset.Icc 1 n), k.1 * (g k).1) = n) :
    (∑ k : ↥(Finset.Icc 1 n), Multiset.replicate (g k).1 k.1).sum = n := by
  rw [Multiset.sum_sum]; simp_rw [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]; exact hg

/-- Explicit characterization of $V_n$ as
$\{g : [n] \to \{0, \dots, n\} \mid \sum_{k=1}^n k g(k) = n\}$. -/
theorem partitionProfileSet_eq_setOf (n : ℕ) :
    partitionProfileSet n =
      {g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n) |
        (∑ k : ↥(Finset.Icc 1 n), k.1 * (g k).1) = n} := by
  ext g; rw [partitionProfileSet_def, Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    let p : Nat.Partition n :=
      ⟨f.toPartition.parts, f.toPartition.parts_pos, f.toPartition.parts_sum.trans (card_Icc_one n)⟩
    simp_rw [coe_fiberSizeCount_eq_count_parts n f]; exact sum_mul_count_parts_partition p
  · obtain ⟨f, hf⟩ := toPartition_surjective ↥(Finset.Icc 1 n)
      ⟨∑ k : ↥(Finset.Icc 1 n), Multiset.replicate (g k).1 k.1, parts_pos_sum_replicate g,
        (parts_sum_sum_replicate g hg).trans (card_Icc_one n).symm⟩
    refine ⟨f, funext fun k ↦ Subtype.ext ?_⟩
    rw [coe_fiberSizeCount_eq_count_parts, hf]; exact count_sum_replicate n g k

/-- Membership criterion $g \in V_n \iff \sum_{k=1}^n k g(k) = n$. -/
@[simp, grind =]
theorem mem_partitionProfileSet_iff {n : ℕ} {g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n)} :
    g ∈ partitionProfileSet n ↔ (∑ k : ↥(Finset.Icc 1 n), k.1 * (g k).1) = n := by
  rw [partitionProfileSet_eq_setOf, Set.mem_ofPred_eq]

/-- Computable decidability of membership in `IdempotentEnd.partitionProfileSet n`. -/
instance instDecidablePredMemPartitionProfileSet (n : ℕ) :
    DecidablePred (· ∈ partitionProfileSet n) :=
  fun g ↦ decidable_of_iff ((∑ k : ↥(Finset.Icc 1 n), k.1 * (g k).1) = n)
    mem_partitionProfileSet_iff.symm

/-- Computable `Fintype` structure on `↥(IdempotentEnd.partitionProfileSet n)`. -/
instance instFintypePartitionProfileSet (n : ℕ) : Fintype ↥(partitionProfileSet n) :=
  Subtype.fintype (· ∈ partitionProfileSet n)

private theorem count_parts_le_of_partition {n : ℕ} (p : Nat.Partition n) (k : ↥(Finset.Icc 1 n)) :
    p.parts.count k.1 ≤ n :=
  (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp k.2).1).trans
    ((Finset.single_le_sum (f := fun j : ↥(Finset.Icc 1 n) ↦ j.1 * p.parts.count j.1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans (sum_mul_count_parts_partition p).le)

/-- Computable bijection between `↥(IdempotentEnd.partitionProfileSet n)` and `Nat.Partition n`. -/
def partitionProfileSetEquivPartition (n : ℕ) : ↥(partitionProfileSet n) ≃ Nat.Partition n where
  toFun g := ⟨∑ k : ↥(Finset.Icc 1 n), Multiset.replicate (g.1 k).1 k.1,
    by exact parts_pos_sum_replicate g.1,
    by exact parts_sum_sum_replicate g.1 (mem_partitionProfileSet_iff.mp g.2)⟩
  invFun p := ⟨fun k ↦ ⟨p.parts.count k.1,
      by exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, count_parts_le_of_partition p k⟩⟩,
    by exact mem_partitionProfileSet_iff.mpr (sum_mul_count_parts_partition p)⟩
  left_inv g := by ext k; exact count_sum_replicate n g.1 k
  right_inv p := by
    apply Nat.Partition.ext; rw [Multiset.ext]; intro m
    let g_p : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n) := fun k ↦
      ⟨p.parts.count k.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, count_parts_le_of_partition p k⟩⟩
    by_cases hm : m ∈ Finset.Icc 1 n
    · exact count_sum_replicate n g_p ⟨m, hm⟩
    · have hnot₁ : m ∉ ∑ k : ↥(Finset.Icc 1 n), Multiset.replicate (g_p k).1 k.1 := fun hm₁ ↦ by
        obtain ⟨k, -, hk⟩ := Multiset.mem_sum.mp hm₁
        exact hm ((Multiset.mem_replicate.mp hk).2 ▸ k.2)
      have hnot₂ : m ∉ p.parts := fun hm₂ ↦
        hm (Finset.mem_Icc.mpr ⟨p.parts_pos hm₂, p.le_of_mem_parts hm₂⟩)
      rw [Multiset.count_eq_zero.mpr hnot₁, Multiset.count_eq_zero.mpr hnot₂]

/-- Multiplicity characterization of `IdempotentEnd.partitionProfileSetEquivPartition`. -/
@[simp, grind =]
theorem count_parts_partitionProfileSetEquivPartition_apply (n : ℕ)
    (g : ↥(partitionProfileSet n)) (k : ↥(Finset.Icc 1 n)) :
    (partitionProfileSetEquivPartition n g).parts.count k.1 = (g.1 k).1 :=
  count_sum_replicate n g.1 k

/-- Coerced evaluation of `(IdempotentEnd.partitionProfileSetEquivPartition n).symm`. -/
@[simp, grind =]
theorem coe_partitionProfileSetEquivPartition_symm_apply (n : ℕ) (p : Nat.Partition n)
    (k : ↥(Finset.Icc 1 n)) :
    (((partitionProfileSetEquivPartition n).symm p).1 k : ℕ) = p.parts.count k.1 := rfl

end IdempotentEnd

end Papers.arxiv_2308_10177

end

public section

namespace Papers.arxiv_2308_10177

namespace IdempotentEnd

/-! ### Zero-Underflow Bounds and Counting Idempotents Realizing a Profile `g` -/

private theorem finset_Iio_eq_filter_le_pred (n : ℕ) (k : ↥(Finset.Icc 1 n)) :
    Finset.Iio k = Finset.univ.filter fun s : ↥(Finset.Icc 1 n) ↦ s.1 ≤ k.1 - 1 := by
  ext s; have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  simp only [Finset.mem_Iio, ← Subtype.coe_lt_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Index-range identification for the partial weight sum: summing $s \cdot g(s)$ over
`Finset.Iio k` agrees with summing over $s \in [n]$ satisfying $s \le k - 1$. -/
theorem sum_Iio_mul_eq_sum_filter_le_pred (n : ℕ) (g : ↥(partitionProfileSet n))
    (k : ↥(Finset.Icc 1 n)) :
    (∑ s ∈ Finset.Iio k, s.1 * (g.1 s).1) =
      ∑ s ∈ Finset.univ.filter (fun s : ↥(Finset.Icc 1 n) ↦ s.1 ≤ k.1 - 1), s.1 * (g.1 s).1 := by
  rw [finset_Iio_eq_filter_le_pred]

private theorem sum_Iio_add_mul_le_of_sum_eq {n : ℕ} {g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n)}
    (hg : (∑ s : ↥(Finset.Icc 1 n), s.1 * (g s).1) = n) (k : ↥(Finset.Icc 1 n)) :
    (∑ s ∈ Finset.Iio k, s.1 * (g s).1) + k.1 * (g k).1 ≤ n := by
  have hins : (∑ s ∈ insert k (Finset.Iio k), s.1 * (g s).1) =
      k.1 * (g k).1 + ∑ s ∈ Finset.Iio k, s.1 * (g s).1 := Finset.sum_insert (by simp)
  have hsub : (∑ s ∈ insert k (Finset.Iio k), s.1 * (g s).1) ≤ n :=
    (Finset.sum_le_sum_of_subset (f := fun s : ↥(Finset.Icc 1 n) ↦ s.1 * (g s).1)
      (Finset.subset_univ _)).trans hg.le
  omega

/-- Outer binomial bound confirming absence of truncated subtraction underflow for profiles
$g \in V_n$: $(\sum_{s < k} s g(s)) + g(k) \le n$. -/
theorem outer_choose_bound_of_mem_partitionProfileSet {n : ℕ}
    {g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n)} (hg : g ∈ partitionProfileSet n)
    (k : ↥(Finset.Icc 1 n)) : (∑ s ∈ Finset.Iio k, s.1 * (g s).1) + (g k).1 ≤ n :=
  (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp k.2).1) _).trans
    (sum_Iio_add_mul_le_of_sum_eq (mem_partitionProfileSet_iff.mp hg) k)

/-- Inner binomial bound confirming absence of truncated subtraction underflow for profiles
$g \in V_n$: $(\sum_{s < k} s g(s)) + g(k) + (v - 1)(k - 1) + (k - 1) \le n$. -/
theorem inner_choose_bound_of_mem_partitionProfileSet {n : ℕ}
    {g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n)} (hg : g ∈ partitionProfileSet n)
    (k : ↥(Finset.Icc 1 n)) {v : ℕ} (hv : v ∈ Finset.Icc 1 (g k).1) :
    (∑ s ∈ Finset.Iio k, s.1 * (g s).1) + (g k).1 + (v - 1) * (k.1 - 1) + (k.1 - 1) ≤ n := by
  have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
  have hv_mul : (v - 1) * (k.1 - 1) + (k.1 - 1) ≤ (g k).1 * (k.1 - 1) := by
    have hveq : (v - 1) * (k.1 - 1) + (k.1 - 1) = v * (k.1 - 1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hv1]
    exact hveq ▸ Nat.mul_le_mul_right (k.1 - 1) hv2
  have hgk_eq : (g k).1 + (g k).1 * (k.1 - 1) = k.1 * (g k).1 := by
    rw [Nat.add_comm, ← Nat.mul_succ (g k).1 (k.1 - 1), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hk, Nat.mul_comm]
  have hbound := sum_Iio_add_mul_le_of_sum_eq (mem_partitionProfileSet_iff.mp hg) k
  omega

private theorem factorial_pow_mul_prod_choose_mul_factorial (d : ℕ) :
    ∀ {m M : ℕ}, m * d ≤ M →
      d.factorial ^ m * (∏ v ∈ Finset.Icc 1 m, (M - (v - 1) * d).choose d) *
        (M - m * d).factorial = M.factorial
  | 0, M, _ => by simp
  | m + 1, M, h => by
    have hm1 : m * d + d ≤ M := by simpa [Nat.succ_mul] using h
    have hm : m * d ≤ M := le_trans (Nat.le_add_right _ _) hm1
    have hd : d ≤ M - m * d := Nat.le_sub_of_add_le' hm1
    have hsub : M - m * d - d = M - (m + 1) * d := by rw [Nat.sub_sub, Nat.succ_mul]
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), Nat.add_sub_cancel, pow_succ, ← hsub]
    calc d.factorial ^ m * d.factorial *
          ((∏ v ∈ Finset.Icc 1 m, (M - (v - 1) * d).choose d) * (M - m * d).choose d) *
          (M - m * d - d).factorial
        = d.factorial ^ m * (∏ v ∈ Finset.Icc 1 m, (M - (v - 1) * d).choose d) *
            ((M - m * d).choose d * d.factorial * (M - m * d - d).factorial) := by ring
      _ = d.factorial ^ m * (∏ v ∈ Finset.Icc 1 m, (M - (v - 1) * d).choose d) *
            (M - m * d).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hd]
      _ = M.factorial := factorial_pow_mul_prod_choose_mul_factorial d hm

private theorem stabFactor_mul_countFactor_mul_factorial_step {k m R : ℕ} (hk : 1 ≤ k)
    (hmR : k * m ≤ R) :
    ((k - 1).factorial ^ m * m.factorial) *
      (R.choose m * ∏ v ∈ Finset.Icc 1 m, (R - m - (v - 1) * (k - 1)).choose (k - 1)) *
      (R - k * m).factorial = R.factorial := by
  have hkm : m + m * (k - 1) = k * m := by
    rw [Nat.add_comm, ← Nat.mul_succ m (k - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hk,
      Nat.mul_comm]
  have hm_le_R : m ≤ R := le_trans (Nat.le_add_right m _) (hkm.symm ▸ hmR)
  have hmd : m * (k - 1) ≤ R - m := Nat.le_sub_of_add_le' (hkm.symm ▸ hmR)
  have hsub : R - m - m * (k - 1) = R - k * m := by rw [Nat.sub_sub, hkm]
  rw [← hsub]
  calc ((k - 1).factorial ^ m * m.factorial) *
        (R.choose m * ∏ v ∈ Finset.Icc 1 m, (R - m - (v - 1) * (k - 1)).choose (k - 1)) *
        (R - m - m * (k - 1)).factorial
      = R.choose m * m.factorial * ((k - 1).factorial ^ m *
          (∏ v ∈ Finset.Icc 1 m, (R - m - (v - 1) * (k - 1)).choose (k - 1)) *
          (R - m - m * (k - 1)).factorial) := by ring
    _ = R.choose m * m.factorial * (R - m).factorial := by
        rw [factorial_pow_mul_prod_choose_mul_factorial (k - 1) hmd]
    _ = R.factorial := Nat.choose_mul_factorial_mul_factorial hm_le_R

private def profileTermFactor (n : ℕ) (g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n))
    (k : ↥(Finset.Icc 1 n)) : ℕ :=
  (k.1 - 1).factorial ^ (g k).1 * ((g k).1).factorial *
    (n - ∑ s ∈ Finset.Iio k, s.1 * (g s).1).choose (g k).1 *
    ∏ v ∈ Finset.Icc 1 (g k).1,
      (n - ∑ s ∈ Finset.Iio k, s.1 * (g s).1 - (g k).1 - (v - 1) * (k.1 - 1)).choose (k.1 - 1)

private theorem prod_profileTermFactor_eq_factorial {n : ℕ}
    {g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n)} (hg : g ∈ partitionProfileSet n) :
    (∏ k : ↥(Finset.Icc 1 n), profileTermFactor n g k) = n.factorial := by
  have hsum_eq : (∑ s : ↥(Finset.Icc 1 n), s.1 * (g s).1) = n := mem_partitionProfileSet_iff.mp hg
  let S : ℕ → Finset ↥(Finset.Icc 1 n) := fun t ↦ Finset.univ.filter fun k ↦ k.1 ≤ t
  suffices hstep : ∀ t : ℕ, t ≤ n →
      (∏ k ∈ S t, profileTermFactor n g k) * (n - ∑ s ∈ S t, s.1 * (g s).1).factorial =
        n.factorial by
    have hSn : S n = Finset.univ := by ext k; simp [(Finset.mem_Icc.mp k.2).2, S]
    simpa only [hSn, hsum_eq, Nat.sub_self, Nat.factorial_zero, mul_one] using hstep n le_rfl
  intro t ht
  induction t with
  | zero =>
    have hS0 : S 0 = ∅ := by
      ext k; have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    simp [hS0]
  | succ t ih =>
    let k₀ : ↥(Finset.Icc 1 n) := ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, ht⟩⟩
    have hk₀_notMem : k₀ ∉ S t := by simp [S, k₀]
    have hS_succ : S (t + 1) = insert k₀ (S t) := by
      ext s; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Subtype.ext_iff, k₀]; omega
    have hIio : Finset.Iio k₀ = S t := by
      ext s; simp only [Finset.mem_Iio, ← Subtype.coe_lt_coe, S, Finset.mem_filter,
        Finset.mem_univ, true_and, k₀]; omega
    have hsum_le : (∑ s ∈ S (t + 1), s.1 * (g s).1) ≤ n :=
      (Finset.sum_le_sum_of_subset (f := fun s : ↥(Finset.Icc 1 n) ↦ s.1 * (g s).1)
        (Finset.subset_univ _)).trans hsum_eq.le
    have hsum_succ : (∑ s ∈ S (t + 1), s.1 * (g s).1) =
        (∑ s ∈ S t, s.1 * (g s).1) + k₀.1 * (g k₀).1 := by
      rw [hS_succ, Finset.sum_insert hk₀_notMem, Nat.add_comm]
    let R := n - ∑ s ∈ S t, s.1 * (g s).1
    have hkm_le_R : k₀.1 * (g k₀).1 ≤ R := Nat.le_sub_of_add_le' (hsum_succ ▸ hsum_le)
    have hsub_R : n - ∑ s ∈ S (t + 1), s.1 * (g s).1 = R - k₀.1 * (g k₀).1 := by
      rw [hsum_succ, Nat.sub_add_eq]
    have hpf : profileTermFactor n g k₀ = ((k₀.1 - 1).factorial ^ (g k₀).1 * ((g k₀).1).factorial) *
        (R.choose (g k₀).1 * ∏ v ∈ Finset.Icc 1 (g k₀).1,
          (R - (g k₀).1 - (v - 1) * (k₀.1 - 1)).choose (k₀.1 - 1)) := by
      simp only [profileTermFactor, hIio, R, mul_assoc]
    rw [hsub_R, hS_succ, Finset.prod_insert hk₀_notMem, mul_comm (profileTermFactor n g k₀),
      mul_assoc, hpf, stabFactor_mul_countFactor_mul_factorial_step (Finset.mem_Icc.mp k₀.2).1
        hkm_le_R]
    exact ih (Nat.le_of_succ_le ht)

/-- Exact count (`Nat.card`) of idempotent transformations $f \in I([n])$ realizing a profile
$g = \varpi(f_0)$ in the image of `fiberSizeCount n`. -/
theorem natCard_subtype_fiberSizeCount_eq (n : ℕ) (g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n))
    (hg : ∃ f : IdempotentEnd ↥(Finset.Icc 1 n), fiberSizeCount n f = g) :
    Nat.card {f : IdempotentEnd ↥(Finset.Icc 1 n) // fiberSizeCount n f = g} =
      ∏ k : ↥(Finset.Icc 1 n), (n - ∑ s ∈ Finset.Iio k, s.1 * (g s).1).choose (g k).1 *
        ∏ v ∈ Finset.Icc 1 (g k).1,
          (n - ∑ s ∈ Finset.Iio k, s.1 * (g s).1 - (g k).1 - (v - 1) * (k.1 - 1)).choose
            (k.1 - 1) := by
  classical
  obtain ⟨f₀, rfl⟩ := hg
  let g₀ := fiberSizeCount n f₀
  have horb_equiv : {f : IdempotentEnd ↥(Finset.Icc 1 n) // fiberSizeCount n f = g₀} ≃
      ↥(MulAction.orbit (Equiv.Perm ↥(Finset.Icc 1 n)) f₀) :=
    Equiv.subtypeEquivRight fun f ↦ by
      rw [eq_comm, fiberSizeCount_eq_fiberSizeCount_iff, MulAction.mem_orbit_iff]
  have horb_stab : Nat.card {f : IdempotentEnd ↥(Finset.Icc 1 n) // fiberSizeCount n f = g₀} *
      Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f₀) = n.factorial := by
    rw [Nat.card_congr horb_equiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group, Fintype.card_perm, card_Icc_one]
  have hprod_stab :
      (∏ k : ↥(Finset.Icc 1 n), (n - ∑ s ∈ Finset.Iio k, s.1 * (g₀ s).1).choose (g₀ k).1 *
        ∏ v ∈ Finset.Icc 1 (g₀ k).1,
          (n - ∑ s ∈ Finset.Iio k, s.1 * (g₀ s).1 - (g₀ k).1 - (v - 1) * (k.1 - 1)).choose
            (k.1 - 1)) *
        Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f₀) = n.factorial := by
    rw [natCard_stabilizer_eq_prod_fiberSizeCount n f₀, Nat.mul_comm, ← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl fun k _ ↦ by simp only [profileTermFactor, g₀, mul_assoc]).trans
      (prod_profileTermFactor_eq_factorial ⟨f₀, rfl⟩)
  exact Nat.mul_right_cancel Nat.card_pos (horb_stab.trans hprod_stab.symm)

/-- `Finset.card` form of `IdempotentEnd.natCard_subtype_fiberSizeCount_eq`. -/
theorem card_filter_fiberSizeCount_eq (n : ℕ) (g : ↥(Finset.Icc 1 n) → ↥(Finset.Icc 0 n))
    (hg : ∃ f : IdempotentEnd ↥(Finset.Icc 1 n), fiberSizeCount n f = g) :
    (Finset.univ.filter fun f : IdempotentEnd ↥(Finset.Icc 1 n) ↦ fiberSizeCount n f = g).card =
      ∏ k : ↥(Finset.Icc 1 n), (n - ∑ s ∈ Finset.Iio k, s.1 * (g s).1).choose (g k).1 *
        ∏ v ∈ Finset.Icc 1 (g k).1,
          (n - ∑ s ∈ Finset.Iio k, s.1 * (g s).1 - (g k).1 - (v - 1) * (k.1 - 1)).choose
            (k.1 - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact natCard_subtype_fiberSizeCount_eq n g hg

/-! ### The Main Partition Formula and Partial-Sum Rewritings -/

/-- Exact $\mathbb{N}$ product-sum identity expressing $n! \, p(n)$ as a sum over profiles
$g \in V_n$. -/
theorem factorial_mul_card_partition_eq_sum (n : ℕ) :
    n.factorial * Fintype.card (Nat.Partition n) =
      ∑ g : ↥(partitionProfileSet n), ∏ k : ↥(Finset.Icc 1 n),
        (k.1 - 1).factorial ^ (g.1 k).1 * ((g.1 k).1).factorial *
          (n - ∑ s ∈ Finset.Iio k, s.1 * (g.1 s).1).choose (g.1 k).1 *
          ∏ v ∈ Finset.Icc 1 (g.1 k).1,
            (n - ∑ s ∈ Finset.Iio k, s.1 * (g.1 s).1 - (g.1 k).1 -
              (v - 1) * (k.1 - 1)).choose (k.1 - 1) := by
  rw [factorial_mul_card_partition_eq_sum_natCard_stabilizer_Icc n]
  let fiberRange : IdempotentEnd ↥(Finset.Icc 1 n) → ↥(partitionProfileSet n) :=
    fun f ↦ ⟨fiberSizeCount n f, ⟨f, rfl⟩⟩
  rw [← Fintype.sum_fiberwise fiberRange
    (fun f ↦ Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hconst : ∀ f : {f : IdempotentEnd ↥(Finset.Icc 1 n) // fiberRange f = g},
      Nat.card ↥(MulAction.stabilizer (Equiv.Perm ↥(Finset.Icc 1 n)) f.1) =
        ∏ k : ↥(Finset.Icc 1 n), (k.1 - 1).factorial ^ (g.1 k).1 * ((g.1 k).1).factorial :=
    fun f ↦ natCard_stabilizer_eq_prod_of_fiberSizeCount_eq n f.1 g.1 (congrArg Subtype.val f.2)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard_sub : Fintype.card {f : IdempotentEnd ↥(Finset.Icc 1 n) // fiberRange f = g} =
      Nat.card {f : IdempotentEnd ↥(Finset.Icc 1 n) // fiberSizeCount n f = g.1} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
  rw [hcard_sub, natCard_subtype_fiberSizeCount_eq n g.1 g.2, Nat.mul_comm,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by ring

/-- Partition formula from idempotents: for every $n \in \mathbb{N}$,
$$p(n) = \frac{1}{n!} \sum_{g \in V_n} \prod_{k=1}^n (k - 1)!^{g(k)} g(k)!
  \binom{n - \sum_{s < k} s g(s)}{g(k)}
  \prod_{v=1}^{g(k)} \binom{n - \sum_{s < k} s g(s) - g(k) - (v - 1)(k - 1)}{k - 1}.$$ -/
theorem card_partition_eq_one_div_factorial_mul_sum (n : ℕ) :
    (Fintype.card (Nat.Partition n) : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ g : ↥(partitionProfileSet n),
          (∏ k : ↥(Finset.Icc 1 n),
            (k.1 - 1).factorial ^ (g.1 k).1 * ((g.1 k).1).factorial *
              (n - ∑ s ∈ Finset.Iio k, s.1 * (g.1 s).1).choose (g.1 k).1 *
              ∏ v ∈ Finset.Icc 1 (g.1 k).1,
                (n - ∑ s ∈ Finset.Iio k, s.1 * (g.1 s).1 - (g.1 k).1 -
                  (v - 1) * (k.1 - 1)).choose (k.1 - 1) : ℚ) := by
  simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using
    mul_eq_one_div_mul_rat (Nat.factorial_ne_zero n) (factorial_mul_card_partition_eq_sum n)

/-- Iterated double-sum formula for $\sum_{n=1}^m n! \, p(n)$ over $1 \le n \le m$ and
$g \in V_n$. -/
theorem sum_Icc_factorial_mul_card_partition_eq_double_sum (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, n.factorial * Fintype.card (Nat.Partition n)) =
      ∑ n ∈ Finset.Icc 1 m, ∑ g : ↥(partitionProfileSet n), ∏ k : ↥(Finset.Icc 1 n),
        (k.1 - 1).factorial ^ (g.1 k).1 * ((g.1 k).1).factorial *
          (n - ∑ s ∈ Finset.Iio k, s.1 * (g.1 s).1).choose (g.1 k).1 *
          ∏ v ∈ Finset.Icc 1 (g.1 k).1,
            (n - ∑ s ∈ Finset.Iio k, s.1 * (g.1 s).1 - (g.1 k).1 -
              (v - 1) * (k.1 - 1)).choose (k.1 - 1) :=
  Finset.sum_congr rfl fun n _ ↦ factorial_mul_card_partition_eq_sum n

/-- Disjoint-union single-sum formula for $\sum_{n=1}^m n! \, p(n)$ over $\bigsqcup_{n=1}^m V_n$. -/
theorem sum_Icc_factorial_mul_card_partition_eq_sigma_sum (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, n.factorial * Fintype.card (Nat.Partition n)) =
      ∑ p : Σ n : ↥(Finset.Icc 1 m), ↥(partitionProfileSet n.1), ∏ k : ↥(Finset.Icc 1 p.1.1),
        (k.1 - 1).factorial ^ (p.2.1 k).1 * ((p.2.1 k).1).factorial *
          (p.1.1 - ∑ s ∈ Finset.Iio k, s.1 * (p.2.1 s).1).choose (p.2.1 k).1 *
          ∏ v ∈ Finset.Icc 1 (p.2.1 k).1,
            (p.1.1 - ∑ s ∈ Finset.Iio k, s.1 * (p.2.1 s).1 - (p.2.1 k).1 -
              (v - 1) * (k.1 - 1)).choose (k.1 - 1) := by
  rw [sum_Icc_factorial_mul_card_partition_eq_double_sum, ← Finset.sum_coe_sort (Finset.Icc 1 m)]
  exact (Fintype.sum_sigma fun p : Σ n : ↥(Finset.Icc 1 m), ↥(partitionProfileSet n.1) ↦
    ∏ k : ↥(Finset.Icc 1 p.1.1), profileTermFactor p.1.1 p.2.1 k).symm

/-! ### Tuple Weight `n(g)`, Zero-Extension Bijection, and Full-Tuple Sum -/

/-- The partition weight $n(g) \coloneqq \sum_{\ell=1}^m \ell g(\ell)$ of a tuple
$g : [m] \to \{0, \dots, m\}$. -/
def profileWeight (m : ℕ) (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m)) : ℕ :=
  ∑ ℓ : ↥(Finset.Icc 1 m), ℓ.1 * (g ℓ).1

/-- Definitional formula for `IdempotentEnd.profileWeight`. -/
theorem profileWeight_def (m : ℕ) (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m)) :
    profileWeight m g = ∑ ℓ : ↥(Finset.Icc 1 m), ℓ.1 * (g ℓ).1 := by rfl

/-- `profileWeight m g = m` iff `g ∈ partitionProfileSet m`. -/
@[simp]
theorem profileWeight_eq_self_iff {m : ℕ} {g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m)} :
    profileWeight m g = m ↔ g ∈ partitionProfileSet m :=
  mem_partitionProfileSet_iff.symm

private theorem apply_eq_zero_of_profileWeight_lt {m : ℕ}
    (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m)) (ℓ : ↥(Finset.Icc 1 m))
    (hℓ : profileWeight m g < ℓ.1) : (g ℓ).1 = 0 := by
  have hle : ℓ.1 * (g ℓ).1 ≤ profileWeight m g :=
    Finset.single_le_sum (f := fun j : ↥(Finset.Icc 1 m) ↦ j.1 * (g j).1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)
  by_contra hne
  have hmul : ℓ.1 ≤ ℓ.1 * (g ℓ).1 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
  omega

private theorem sum_Icc_eq_of_eq_zero_above {a b : ℕ} {φ : ℕ → ℕ}
    (hφ : ∀ k : ℕ, min a b < k → φ k = 0) :
    (∑ k ∈ Finset.Icc 1 a, φ k) = ∑ k ∈ Finset.Icc 1 b, φ k := by
  have hsub : ∀ {c : ℕ}, min a b ≤ c →
      (∑ k ∈ Finset.Icc 1 (min a b), φ k) = ∑ k ∈ Finset.Icc 1 c, φ k := fun hc ↦
    Finset.sum_subset (Finset.Icc_subset_Icc_right hc) fun k _ hk ↦
      hφ k (by simp only [Finset.mem_Icc] at *; omega)
  exact (hsub (Nat.min_le_left a b)).symm.trans (hsub (Nat.min_le_right a b))

private def zeroExtendTuple {m N : ℕ} (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m))
    (hN : ∀ (k : ↥(Finset.Icc 1 N)) (hk : k.1 ≤ m),
      (g ⟨k.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, hk⟩⟩).1 ≤ N) :
    ↥(Finset.Icc 1 N) → ↥(Finset.Icc 0 N) :=
  fun k ↦ if hk : k.1 ≤ m then
    ⟨(g ⟨k.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, hk⟩⟩).1,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hN k hk⟩⟩
  else ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩

private theorem sum_mul_zeroExtendTuple {m N : ℕ} (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m))
    (hN : ∀ (k : ↥(Finset.Icc 1 N)) (hk : k.1 ≤ m),
      (g ⟨k.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, hk⟩⟩).1 ≤ N)
    (hzero : ∀ ℓ : ↥(Finset.Icc 1 m), N < ℓ.1 → (g ℓ).1 = 0) :
    (∑ k : ↥(Finset.Icc 1 N), k.1 * (zeroExtendTuple g hN k).1) = profileWeight m g := by
  let φ : ℕ → ℕ := fun k ↦ if hk : k ∈ Finset.Icc 1 m then k * (g ⟨k, hk⟩).1 else 0
  have hlhs : (∑ k : ↥(Finset.Icc 1 N), k.1 * (zeroExtendTuple g hN k).1) =
      ∑ k ∈ Finset.Icc 1 N, φ k := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 N) φ]
    refine Finset.sum_congr rfl fun (k : ↥(Finset.Icc 1 N)) _ ↦ ?_
    by_cases hkm : k.1 ≤ m
    · have hmem : k.1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, hkm⟩
      simp only [zeroExtendTuple, hkm, ↓reduceDIte, φ, hmem]
    · have hnot : k.1 ∉ Finset.Icc 1 m := fun hm ↦ hkm (Finset.mem_Icc.mp hm).2
      simp only [zeroExtendTuple, hkm, ↓reduceDIte, Nat.mul_zero, φ, hnot]
  have hrhs : (∑ k ∈ Finset.Icc 1 m, φ k) = profileWeight m g := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 m) φ, profileWeight_def]
    exact Finset.sum_congr rfl fun (ℓ : ↥(Finset.Icc 1 m)) _ ↦ by simp only [φ, ℓ.2, ↓reduceDIte]
  rw [hlhs, ← hrhs]
  refine sum_Icc_eq_of_eq_zero_above fun k hk ↦ ?_
  by_cases hmem : k ∈ Finset.Icc 1 m
  · have hgt : N < k := by have := (Finset.mem_Icc.mp hmem).2; omega
    simp only [φ, hmem, ↓reduceDIte, hzero ⟨k, hmem⟩ hgt, Nat.mul_zero]
  · simp only [φ, hmem, ↓reduceDIte]

/-- Canonical zero-extension of $g : [m] \to \{0, \dots, m\}$ to an element of
`partitionProfileSet (profileWeight m g)`, mapping $k \le m$ to $g(k)$ and $k > m$ to $0$. -/
def extendProfileToWeight (m : ℕ) (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m)) :
    ↥(partitionProfileSet (profileWeight m g)) :=
  have hN : ∀ (k : ↥(Finset.Icc 1 (profileWeight m g))) (hk : k.1 ≤ m),
      (g ⟨k.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, hk⟩⟩).1 ≤ profileWeight m g :=
    fun k hk ↦ (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp k.2).1).trans
      (Finset.single_le_sum (f := fun j : ↥(Finset.Icc 1 m) ↦ j.1 * (g j).1)
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ⟨k.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, hk⟩⟩))
  ⟨zeroExtendTuple g hN, mem_partitionProfileSet_iff.mpr
    (sum_mul_zeroExtendTuple g hN (apply_eq_zero_of_profileWeight_lt g))⟩

/-- For $k \le m$, `extendProfileToWeight m g` evaluates to `g k`. -/
@[simp, grind =]
theorem coe_extendProfileToWeight_of_le (m : ℕ) (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m))
    (k : ↥(Finset.Icc 1 (profileWeight m g))) (hk : k.1 ≤ m) :
    (((extendProfileToWeight m g).1 k) : ℕ) =
      (g ⟨k.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.2).1, hk⟩⟩).1 := by
  simp only [extendProfileToWeight, zeroExtendTuple, hk, ↓reduceDIte]

/-- For $k > m$, `extendProfileToWeight m g` evaluates to $0$. -/
@[simp, grind =]
theorem coe_extendProfileToWeight_of_lt (m : ℕ) (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m))
    (k : ↥(Finset.Icc 1 (profileWeight m g))) (hk : m < k.1) :
    (((extendProfileToWeight m g).1 k) : ℕ) = 0 := by
  simp only [extendProfileToWeight, zeroExtendTuple, not_le_of_gt hk, ↓reduceDIte]

private theorem sigma_partitionProfileSet_ext {m : ℕ}
    {p q : Σ n : ↥(Finset.Icc 1 m), ↥(partitionProfileSet n.1)} (hn : p.1 = q.1)
    (hg : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p.1.1),
      (p.2.1 ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkp⟩⟩).1 =
        (q.2.1 ⟨k, Finset.mem_Icc.mpr ⟨hk1, hn ▸ hkp⟩⟩).1) : p = q := by
  rcases p with ⟨⟨np, hnp⟩, gp⟩; rcases q with ⟨⟨nq, hnq⟩, gq⟩
  have hneq : np = nq := congrArg Subtype.val hn
  subst hneq; congr 1; ext k
  exact hg k.1 (Finset.mem_Icc.mp k.2).1 (Finset.mem_Icc.mp k.2).2

private theorem zeroExtendBounded_bound {m : ℕ}
    (p : Σ n : ↥(Finset.Icc 1 m), ↥(partitionProfileSet n.1)) (ℓ : ↥(Finset.Icc 1 m))
    (hℓ : ℓ.1 ≤ p.1.1) :
    (p.2.1 ⟨ℓ.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ℓ.2).1, hℓ⟩⟩).1 ≤ m :=
  ((Finset.mem_Icc.mp (p.2.1 ⟨ℓ.1,
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ℓ.2).1, hℓ⟩⟩).2).2).trans (Finset.mem_Icc.mp p.1.2).2

private theorem zeroExtendBounded_weight {m : ℕ}
    (p : Σ n : ↥(Finset.Icc 1 m), ↥(partitionProfileSet n.1)) :
    profileWeight m (zeroExtendTuple p.2.1 (zeroExtendBounded_bound p)) = p.1.1 :=
  (sum_mul_zeroExtendTuple p.2.1 (zeroExtendBounded_bound p) fun k hk ↦ False.elim
    (not_le_of_gt hk ((Finset.mem_Icc.mp k.2).2.trans (Finset.mem_Icc.mp p.1.2).2))).trans
    (mem_partitionProfileSet_iff.mp p.2.2)

/-- Computable bijection identifying $\bigsqcup_{n=1}^m V_n$ with the subset of tuples
$g : [m] \to \{0, \dots, m\}$ satisfying $1 \le n(g) \le m$. -/
def sigmaPartitionProfileSetEquivBoundedWeight (m : ℕ) :
    (Σ n : ↥(Finset.Icc 1 m), ↥(partitionProfileSet n.1)) ≃
      {g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m) //
        1 ≤ profileWeight m g ∧ profileWeight m g ≤ m} where
  toFun p := ⟨zeroExtendTuple p.2.1 (zeroExtendBounded_bound p), by
    rw [zeroExtendBounded_weight p]; exact Finset.mem_Icc.mp p.1.2⟩
  invFun g := ⟨⟨profileWeight m g.1, Finset.mem_Icc.mpr g.2⟩, extendProfileToWeight m g.1⟩
  left_inv p := by
    have hw := zeroExtendBounded_weight p
    refine sigma_partitionProfileSet_ext (Subtype.ext hw) fun k hk1 hkp ↦ ?_
    have hkn : k ≤ p.1.1 := hkp.trans hw.le
    rw [coe_extendProfileToWeight_of_le m _ ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkp⟩⟩
      (hkn.trans (Finset.mem_Icc.mp p.1.2).2)]
    simp only [zeroExtendTuple, hkn, ↓reduceDIte]
  right_inv := fun ⟨g, _⟩ ↦ by
    ext ℓ; by_cases hℓ : ℓ.1 ≤ profileWeight m g
    · simp only [zeroExtendTuple, hℓ, ↓reduceDIte]
      exact coe_extendProfileToWeight_of_le m g
        ⟨ℓ.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ℓ.2).1, hℓ⟩⟩ (Finset.mem_Icc.mp ℓ.2).2
    · simp only [zeroExtendTuple, hℓ, ↓reduceDIte]
      exact (apply_eq_zero_of_profileWeight_lt g ℓ (Nat.lt_of_not_ge hℓ)).symm

/-- Weight of `sigmaPartitionProfileSetEquivBoundedWeight m p` equals `p.1.1`. -/
@[simp, grind =]
theorem profileWeight_sigmaPartitionProfileSetEquivBoundedWeight_apply (m : ℕ)
    (p : Σ n : ↥(Finset.Icc 1 m), ↥(partitionProfileSet n.1)) :
    profileWeight m (sigmaPartitionProfileSetEquivBoundedWeight m p).1 = p.1.1 :=
  zeroExtendBounded_weight p

/-- First component of `(sigmaPartitionProfileSetEquivBoundedWeight m).symm`. -/
@[simp, grind =]
theorem coe_fst_sigmaPartitionProfileSetEquivBoundedWeight_symm_apply (m : ℕ)
    (g : {g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m) //
      1 ≤ profileWeight m g ∧ profileWeight m g ≤ m}) :
    ((((sigmaPartitionProfileSetEquivBoundedWeight m).symm g).1 : ↥(Finset.Icc 1 m)) : ℕ) =
      profileWeight m g.1 := by rfl

/-- For $m \le 1$, every tuple $g : [m] \to \{0, \dots, m\}$ satisfies `profileWeight m g ≤ m`. -/
theorem profileWeight_le_of_le_one {m : ℕ} (hm : m ≤ 1)
    (g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m)) : profileWeight m g ≤ m := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · simp [profileWeight_def]
  · have huniv : (Finset.univ : Finset ↥(Finset.Icc 1 1)) = {⟨1, by decide⟩} := by decide
    rw [profileWeight_def, huniv, Finset.sum_singleton, one_mul]
    exact (Finset.mem_Icc.mp (g ⟨1, by decide⟩).2).2

/-- For every $m \ge 2$, there exists $g : [m] \to \{0, \dots, m\}$ with $m < n(g)$. -/
theorem exists_gt_profileWeight_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m), m < profileWeight m g := by
  let g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m) :=
    fun _ ↦ ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, le_rfl⟩⟩
  have hle : 2 * m ≤ profileWeight m g :=
    Finset.single_le_sum (f := fun ℓ : ↥(Finset.Icc 1 m) ↦ ℓ.1 * (g ℓ).1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨2, Finset.mem_Icc.mpr ⟨by omega, hm⟩⟩)
  exact ⟨g, by omega⟩

/-- The full-tuple sum over all maps $g : [m] \to \{0, \dots, m\}$, where
$n(g) \coloneqq \sum_{\ell=1}^m \ell g(\ell)$ and $g$ is extended by $0$ past $m$ via
`extendProfileToWeight m g`. -/
def fullTuplePartitionSum (m : ℕ) : ℕ :=
  ∑ g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m), ∏ k : ↥(Finset.Icc 1 (profileWeight m g)),
    (k.1 - 1).factorial ^ ((extendProfileToWeight m g).1 k).1 *
      (((extendProfileToWeight m g).1 k).1).factorial *
      (profileWeight m g -
        ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1).choose
        (((extendProfileToWeight m g).1 k).1) *
      ∏ v ∈ Finset.Icc 1 ((extendProfileToWeight m g).1 k).1,
        (profileWeight m g - ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1 -
          ((extendProfileToWeight m g).1 k).1 - (v - 1) * (k.1 - 1)).choose (k.1 - 1)

/-- Definitional formula for `IdempotentEnd.fullTuplePartitionSum`. -/
theorem fullTuplePartitionSum_def (m : ℕ) :
    fullTuplePartitionSum m =
      ∑ g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m), ∏ k : ↥(Finset.Icc 1 (profileWeight m g)),
        (k.1 - 1).factorial ^ ((extendProfileToWeight m g).1 k).1 *
          (((extendProfileToWeight m g).1 k).1).factorial *
          (profileWeight m g -
            ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1).choose
            (((extendProfileToWeight m g).1 k).1) *
          ∏ v ∈ Finset.Icc 1 ((extendProfileToWeight m g).1 k).1,
            (profileWeight m g - ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1 -
              ((extendProfileToWeight m g).1 k).1 - (v - 1) * (k.1 - 1)).choose (k.1 - 1) := by
  rfl

/-- Grouping `fullTuplePartitionSum m` by weight $n = n(g)$ over
$0 \le n \le \sum_{\ell=1}^m \ell m$ in terms of the main-formula summand. -/
theorem fullTuplePartitionSum_eq_sum_profileWeight (m : ℕ) :
    fullTuplePartitionSum m =
      ∑ n ∈ Finset.Iic (∑ ℓ : ↥(Finset.Icc 1 m), ℓ.1 * m),
        ∑ g ∈ Finset.univ.filter (fun g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m) ↦
            profileWeight m g = n),
          ∏ k : ↥(Finset.Icc 1 (profileWeight m g)),
            (k.1 - 1).factorial ^ ((extendProfileToWeight m g).1 k).1 *
              (((extendProfileToWeight m g).1 k).1).factorial *
              (profileWeight m g -
                ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1).choose
                (((extendProfileToWeight m g).1 k).1) *
              ∏ v ∈ Finset.Icc 1 ((extendProfileToWeight m g).1 k).1,
                (profileWeight m g -
                  ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1 -
                  ((extendProfileToWeight m g).1 k).1 - (v - 1) * (k.1 - 1)).choose (k.1 - 1) := by
  rw [fullTuplePartitionSum_def]
  exact (Finset.sum_fiberwise_of_maps_to (fun g _ ↦ Finset.mem_Iic.mpr
    (Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left ℓ.1 (Finset.mem_Icc.mp (g ℓ).2).2)) _).symm

/-- Closed-form factorial evaluation $\mathrm{fullTuplePartitionSum}(m) = \sum_g n(g)!$. -/
theorem fullTuplePartitionSum_eq_sum_factorial (m : ℕ) :
    fullTuplePartitionSum m =
      ∑ g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m), (profileWeight m g).factorial := by
  rw [fullTuplePartitionSum_def]
  exact Finset.sum_congr rfl fun g _ ↦
    prod_profileTermFactor_eq_factorial (extendProfileToWeight m g).2

/-- Explicit decomposition of `fullTuplePartitionSum m` into $1$ (from $g = 0$),
$\sum_{n=1}^m n! \, p(n)$ (from $1 \le n(g) \le m$), and the excess-weight tail $n(g) > m$. -/
theorem fullTuplePartitionSum_eq_one_add_sum_Icc_add_filter_gt (m : ℕ) :
    fullTuplePartitionSum m =
      1 + (∑ n ∈ Finset.Icc 1 m, n.factorial * Fintype.card (Nat.Partition n)) +
        ∑ g ∈ Finset.univ.filter (fun g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m) ↦
            m < profileWeight m g),
          ∏ k : ↥(Finset.Icc 1 (profileWeight m g)),
            (k.1 - 1).factorial ^ ((extendProfileToWeight m g).1 k).1 *
              (((extendProfileToWeight m g).1 k).1).factorial *
              (profileWeight m g -
                ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1).choose
                (((extendProfileToWeight m g).1 k).1) *
              ∏ v ∈ Finset.Icc 1 ((extendProfileToWeight m g).1 k).1,
                (profileWeight m g -
                  ∑ s ∈ Finset.Iio k, s.1 * ((extendProfileToWeight m g).1 s).1 -
                  ((extendProfileToWeight m g).1 k).1 - (v - 1) * (k.1 - 1)).choose (k.1 - 1) := by
  rw [fullTuplePartitionSum_eq_sum_factorial]
  let T := ↥(Finset.Icc 1 m) → ↥(Finset.Icc 0 m)
  have htail : (∑ g ∈ Finset.univ.filter (fun g : T ↦ m < profileWeight m g),
      ∏ k : ↥(Finset.Icc 1 (profileWeight m g)),
        profileTermFactor (profileWeight m g) (extendProfileToWeight m g).1 k) =
      ∑ g ∈ Finset.univ.filter (fun g : T ↦ m < profileWeight m g),
        (profileWeight m g).factorial :=
    Finset.sum_congr rfl fun g _ ↦ prod_profileTermFactor_eq_factorial (extendProfileToWeight m g).2
  change (∑ g : T, (profileWeight m g).factorial) =
    1 + (∑ n ∈ Finset.Icc 1 m, n.factorial * Fintype.card (Nat.Partition n)) +
      ∑ g ∈ Finset.univ.filter (fun g : T ↦ m < profileWeight m g),
        ∏ k : ↥(Finset.Icc 1 (profileWeight m g)),
          profileTermFactor (profileWeight m g) (extendProfileToWeight m g).1 k
  rw [htail, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : T ↦ profileWeight m g ≤ m)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun g : T ↦ profileWeight m g ≤ m) (fun g : T ↦ profileWeight m g = 0)]
    congr 1
    · let g₀ : T := fun _ ↦ ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩⟩
      have hzero_set : (Finset.univ.filter fun g : T ↦ profileWeight m g ≤ m).filter
          (fun g : T ↦ profileWeight m g = 0) = {g₀} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, hw0⟩ ↦ funext fun ℓ ↦ Subtype.ext ?_,
          fun h ↦ h ▸ by simp [g₀, profileWeight_def]⟩
        have hle := (Finset.single_le_sum (f := fun j : ↥(Finset.Icc 1 m) ↦ j.1 * (g j).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)).trans hw0.le
        have hℓ1 : 1 ≤ ℓ.1 := (Finset.mem_Icc.mp ℓ.2).1
        rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle) with h0 | h0 <;> omega
      have hw_g₀ : profileWeight m g₀ = 0 := by simp [g₀, profileWeight_def]
      rw [hzero_set, Finset.sum_singleton, hw_g₀, Nat.factorial_zero]
    · have hfilter_mid : (Finset.univ.filter fun g : T ↦ profileWeight m g ≤ m).filter
          (fun g : T ↦ ¬ profileWeight m g = 0) =
          Finset.univ.filter (fun g : T ↦ 1 ≤ profileWeight m g ∧ profileWeight m g ≤ m) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilter_mid, Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right
        (Finset.mem_univ _))) (fun g : T ↦ (profileWeight m g).factorial)]
      rw [← Equiv.sum_comp (sigmaPartitionProfileSetEquivBoundedWeight m)]
      simp_rw [profileWeight_sigmaPartitionProfileSetEquivBoundedWeight_apply]
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc 1 m)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm,
        Fintype.card_congr (partitionProfileSetEquivPartition n)]
  · exact Finset.sum_congr (by ext g; simp [not_le]) fun _ _ ↦ rfl

/-! ### Concrete Benchmark Sanity Checks -/

/-- `partitionProfileSet 3` ($V_3$) has cardinality $3$. -/
theorem card_partitionProfileSet_three : Fintype.card ↥(partitionProfileSet 3) = 3 := by decide

private theorem sum_Icc_four {M : Type*} [AddCommMonoid M] (φ : ↥(Finset.Icc 1 4) → M) :
    (∑ k : ↥(Finset.Icc 1 4), φ k) =
      φ ⟨1, by decide⟩ + φ ⟨2, by decide⟩ + φ ⟨3, by decide⟩ + φ ⟨4, by decide⟩ := by
  have huniv : (Finset.univ : Finset ↥(Finset.Icc 1 4)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; simp only [add_assoc]

/-- `partitionProfileSet 4` ($V_4$) has cardinality $5$, matching $p(4) = 5$. -/
theorem card_partitionProfileSet_four : Fintype.card ↥(partitionProfileSet 4) = 5 := by
  let B := {t : Fin 5 × Fin 3 × Fin 2 × Fin 2 //
    1 * t.1.1 + 2 * t.2.1.1 + 3 * t.2.2.1.1 + 4 * t.2.2.2.1 = 4}
  let e : ↥(partitionProfileSet 4) ≃ B :=
    { toFun := fun g ↦
        have hg : 1 * (g.1 ⟨1, by decide⟩).1 + 2 * (g.1 ⟨2, by decide⟩).1 +
            3 * (g.1 ⟨3, by decide⟩).1 + 4 * (g.1 ⟨4, by decide⟩).1 = 4 := by
          have h := mem_partitionProfileSet_iff.mp g.2; rwa [sum_Icc_four] at h
        ⟨(⟨(g.1 ⟨1, by decide⟩).1, by omega⟩, ⟨(g.1 ⟨2, by decide⟩).1, by omega⟩,
          ⟨(g.1 ⟨3, by decide⟩).1, by omega⟩, ⟨(g.1 ⟨4, by decide⟩).1, by omega⟩), hg⟩
      invFun := fun t ↦
        ⟨fun k ↦
          if k.1 = 1 then ⟨t.1.1.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
          else if k.1 = 2 then ⟨t.1.2.1.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
          else if k.1 = 3 then ⟨t.1.2.2.1.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
          else ⟨t.1.2.2.2.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩,
          mem_partitionProfileSet_iff.mpr (by rw [sum_Icc_four]; exact t.2)⟩
      left_inv := fun g ↦ by
        ext k; obtain ⟨hk1, hk4⟩ := Finset.mem_Icc.mp k.2
        rcases (by omega : k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4) with hk | hk | hk | hk
        · have hkeq : k = ⟨1, by decide⟩ := Subtype.ext hk; subst hkeq; rfl
        · have hkeq : k = ⟨2, by decide⟩ := Subtype.ext hk; subst hkeq; rfl
        · have hkeq : k = ⟨3, by decide⟩ := Subtype.ext hk; subst hkeq; rfl
        · have hkeq : k = ⟨4, by decide⟩ := Subtype.ext hk; subst hkeq; rfl
      right_inv := fun _ ↦ by ext <;> rfl }
  rw [Fintype.card_congr e]; decide

/-- Explicit profile evaluation on $[4]$ for $2 + 1 + 1$: $12$ idempotents realize this profile. -/
theorem natCard_subtype_fiberSizeCount_two_one_one_four :
    Nat.card {f : IdempotentEnd ↥(Finset.Icc 1 4) //
        fiberSizeCount 4 f = fun k ↦ if k.1 = 1 then ⟨2, by decide⟩
          else if k.1 = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩} = 12 := by
  let g : ↥(Finset.Icc 1 4) → ↥(Finset.Icc 0 4) := fun k ↦
    if k.1 = 1 then ⟨2, by decide⟩ else if k.1 = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hg : g ∈ partitionProfileSet 4 := by rw [mem_partitionProfileSet_iff, sum_Icc_four]; rfl
  rw [natCard_subtype_fiberSizeCount_eq 4 g hg]
  have huniv : (Finset.univ : Finset ↥(Finset.Icc 1 4)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by decide
  rw [huniv]; decide

/-- Concrete evaluation of `fullTuplePartitionSum 2` ($3^2 = 9$ tuples): $900$. -/
theorem fullTuplePartitionSum_two : fullTuplePartitionSum 2 = 900 := by
  rw [fullTuplePartitionSum_eq_sum_factorial]; decide

end IdempotentEnd

end Papers.arxiv_2308_10177
