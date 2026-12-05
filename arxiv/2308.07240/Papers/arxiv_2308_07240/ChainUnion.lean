module
/- Source paper attribution (adapted work):
   Original source: Son Nguyen, "The Cactus Group Property for Ordinal Sums of Disjoint Unions
   of Chains", arXiv:2308.07240 (v1), https://arxiv.org/abs/2308.07240v1.
   Copyright © 2023 Son Nguyen, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source
   preprint; nothing herein implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2308_07240.PermutationCriterion
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.Order.Extension.Promotion.Cactus
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group

/-!
# Cactus Group Actions, Disjoint Unions of Chains, and Triple Ordinal Sums

This module formalizes Sections 2, 3, and 4.1 (through the small-index vanishing lemma) of Son
Nguyen, *"The Cactus Group Property for Ordinal Sums of Disjoint Unions of Chains"*
(`arXiv:2308.07240v1`), inside `namespace Papers.arxiv_2308_07240`:

1. **Cactus group actions on linear extensions**: connecting `Order.IsLECactus` to group
   homomorphisms from `CactusOneIndexedGroup (Nat.card P)` and `CactusGroup (Nat.card P)` into
   `Equiv.Perm (Order.LinearExtension P)` via `CactusOneIndexedGroup.liftOfAdjacent` and
   `CactusGroup.liftOfAdjacent`.
2. **Disjoint unions of chains $\mathfrak{D}_n$ and $D_\lambda$**: indexed disjoint chain unions
   `ChainUnionPoset`, partition-indexed chain unions `PartitionChainPoset`, the family predicate
   `IsDisjointChainUnion`, partition correspondence, order-isomorphism invariance, disjoint-union
   decomposability, antichain membership, and the LE-cactus property for all $D \in \mathfrak{D}_n$.
3. **Ordered set partitions under promotion and evacuation**: block label sets `sigmaBlockLabels`
   for finite indexed disjoint unions `Σ a, D a`, uniqueness when every fiber is a chain, and exact
   label-movement laws under `promotion` and `evacuation`.
4. **Triple ordinal sums `(P ⊕ₗ D) ⊕ₗ Q` and cactus-compatibility**: the induced restriction map
   `inducedMidLE`, triple splitting equivalence `tripleLexSumEquiv`, the cactus-compatibility
   predicate `IsCactusCompatible` with universe transport, action formulas for `benderKnuth` and
   `evacuation` on the middle summand, and the small-index vanishing lemma (`i ≤ p` or
   `k - j ≤ p`).

## Main declarations

- `cactusOneIndexedHom`, `cactusGroupHom`, `isLECactus_iff_exists_cactusOneIndexedHom`
- `ChainUnionPoset`, `PartitionChainPoset`, `IsDisjointChainUnion`, `isDisjointChainUnion_one_iff`,
  `isDisjointChainUnion_iff_partition`, `isDisjointChainUnion_iff_of_orderIso`,
  `isDisjointChainUnion_chainUnionPoset`, `isDisjointChainUnion_antichainPoset`,
  `IsDisjointChainUnion.isSumDecomposable`, `IsDisjointChainUnion.isLECactus`
- `sigmaBlockLabels`, `sigmaBlockLabels_injective`, `mem_sigmaBlockLabels_promotion`,
  `mem_sigmaBlockLabels_evacuation`
- `tripleMidInl`, `inducedMidLE`, `tripleLexSumEquiv`, `IsCactusCompatible`,
  `isCactusCompatible_iff_inducedMidLE`, `IsCactusCompatible.fixes_labels_univ`,
  `inducedMidLE_benderKnuth_of_le`, `inducedMidLE_benderKnuth_of_ge`,
  `inducedMidLE_benderKnuth_of_mem`, `inducedMidLE_evacuation_of_le`,
  `inducedMidLE_evacuation_of_lt`, `inducedMidLE_evacuation_of_ge`,
  `inducedMidLE_cactusSq_of_le_or_sub_le`

## Source correspondence

Citing `main.tex` (`arXiv:2308.07240v1`):
- `\label{def:cactus-group}`, `\label{def:LE-cactus}`:
  `cactusOneIndexedHom`, `cactusGroupHom`, `isLECactus_iff_exists_cactusOneIndexedHom`
- `\label{def:D_n}`, `\label{def:D_lamda}`: `ChainUnionPoset`, `PartitionChainPoset`,
  `IsDisjointChainUnion`, `isDisjointChainUnion_one_iff`, `isDisjointChainUnion_iff_partition`,
  `isDisjointChainUnion_iff_of_orderIso`, `isDisjointChainUnion_chainUnionPoset`,
  `isDisjointChainUnion_antichainPoset`, `IsDisjointChainUnion.isSumDecomposable`
- `\label{cor:D-cactus}`: `IsDisjointChainUnion.isLECactus`
- `\label{lem:D_n-promotion}`: `mem_sigmaBlockLabels_promotion`
- `\label{lem:D_n-evacuation}`: `mem_sigmaBlockLabels_evacuation`
- `\label{def:induced_map}`: `tripleMidInl`, `inducedMidLE`, `tripleLexSumEquiv`
- `\label{def:cactus-compatible}`: `IsCactusCompatible`, `isCactusCompatible_iff_inducedMidLE`,
  `IsCactusCompatible.fixes_labels_univ`
- `\label{lem:t_i-fixes}`: `inducedMidLE_benderKnuth_of_le`, `inducedMidLE_benderKnuth_of_ge`,
  `inducedMidLE_benderKnuth_of_mem`
- `\label{lem:q_k-labels}`: `inducedMidLE_evacuation_of_le`, `inducedMidLE_evacuation_of_lt`,
  `inducedMidLE_evacuation_of_ge`
- `\label{lem:bound}`: `inducedMidLE_cactusSq_of_le_or_sub_le`

## Formalization Notes

None.
-/

@[expose] public section

/-- A $0$-indexed interval `left < right` in `Fin n`. -/
@[ext] structure CactusInterval (n : ℕ) where
  left : Fin n
  right : Fin n
  lt : left < right

/-- A $1$-indexed interval `1 ≤ left < right ≤ n`. -/
@[ext] structure CactusOneIndexedInterval (n : ℕ) where
  left : ℕ
  right : ℕ
  one_le : 1 ≤ left
  lt : left < right
  le_n : right ≤ n

/-- Defining relations of the $1$-indexed cactus group $J_n$ (Henriques–Kamnitzer). -/
def cactusOneIndexedRels (n : ℕ) : Set (FreeGroup (CactusOneIndexedInterval n)) :=
  { r | (∃ I, r = FreeGroup.of I * FreeGroup.of I) ∨
    (∃ I J, I.right < J.left ∧
      r = FreeGroup.of I * FreeGroup.of J * (FreeGroup.of I)⁻¹ * (FreeGroup.of J)⁻¹) ∨
    (∃ I J K, I.left ≤ J.left ∧ J.right ≤ I.right ∧
      K.left = I.left + I.right - J.right ∧ K.right = I.left + I.right - J.left ∧
      r = FreeGroup.of I * FreeGroup.of J * (FreeGroup.of I)⁻¹ * (FreeGroup.of K)⁻¹) }

/-- The $1$-indexed cactus group $J_n$. -/
abbrev CactusOneIndexedGroup (n : ℕ) : Type := PresentedGroup (cactusOneIndexedRels n)

/-- Canonical shift from $0$-indexed intervals to $1$-indexed intervals. -/
def cactusIntervalToOneIndexed {n : ℕ} (J : CactusInterval n) : CactusOneIndexedInterval n :=
  ⟨J.left.val + 1, J.right.val + 1, Nat.succ_le_succ (Nat.zero_le _),
    Nat.add_lt_add_right J.lt 1, J.right.isLt⟩

/-- Defining relations of the $0$-indexed cactus group $J_n$. -/
def cactusRels (n : ℕ) : Set (FreeGroup (CactusInterval n)) :=
  { r | (∃ I, r = FreeGroup.of I * FreeGroup.of I) ∨
    (∃ I J, I.right < J.left ∧
      r = FreeGroup.of I * FreeGroup.of J * (FreeGroup.of I)⁻¹ * (FreeGroup.of J)⁻¹) ∨
    (∃ I J K, I.left ≤ J.left ∧ J.right ≤ I.right ∧
      K.left.val = I.left.val + I.right.val - J.right.val ∧
      K.right.val = I.left.val + I.right.val - J.left.val ∧
      r = FreeGroup.of I * FreeGroup.of J * (FreeGroup.of I)⁻¹ * (FreeGroup.of K)⁻¹) }

/-- The $0$-indexed cactus group $J_n$. -/
abbrev CactusGroup (n : ℕ) : Type := PresentedGroup (cactusRels n)

/-- Canonical homomorphism `CactusGroup n →* CactusOneIndexedGroup n` shifting indices by `+1`. -/
def cactusToOneIndexed (n : ℕ) : CactusGroup n →* CactusOneIndexedGroup n :=
  PresentedGroup.toGroup (f := fun J ↦ PresentedGroup.of (cactusIntervalToOneIndexed J)) <| by
    rintro r (⟨I, rfl⟩ | ⟨I, J, hij, rfl⟩ | ⟨I, J, K, h1, h2, h3, h4, rfl⟩)
    · simp only [map_mul, FreeGroup.lift_apply_of, PresentedGroup.of]
      rw [← map_mul]
      exact PresentedGroup.one_of_mem (Or.inl ⟨cactusIntervalToOneIndexed I, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, PresentedGroup.of]
      simp only [← map_inv, ← map_mul]
      exact PresentedGroup.one_of_mem (Or.inr <| Or.inl ⟨cactusIntervalToOneIndexed I,
        cactusIntervalToOneIndexed J, Nat.add_lt_add_right hij 1, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, PresentedGroup.of]
      simp only [← map_inv, ← map_mul]
      exact PresentedGroup.one_of_mem (Or.inr <| Or.inr ⟨cactusIntervalToOneIndexed I,
        cactusIntervalToOneIndexed J, cactusIntervalToOneIndexed K,
        Nat.add_le_add_right h1 1, Nat.add_le_add_right h2 1,
        by dsimp [cactusIntervalToOneIndexed]; have := I.lt; have := J.lt; omega,
        by dsimp [cactusIntervalToOneIndexed]; have := I.lt; have := J.lt; omega, rfl⟩)

namespace CactusGroup

/-- Interval generator `s_J` in `CactusGroup n`. -/
def gen {n : ℕ} (J : CactusInterval n) : CactusGroup n := PresentedGroup.of J

end CactusGroup

namespace CactusOneIndexedGroup

/-- Interval generator `s_I` in `CactusOneIndexedGroup n`. -/
def gen {n : ℕ} (I : CactusOneIndexedInterval n) : CactusOneIndexedGroup n := PresentedGroup.of I

private lemma gen_mul_self {n : ℕ} (I : CactusOneIndexedInterval n) : gen I * gen I = 1 :=
  PresentedGroup.one_of_mem (rels := cactusOneIndexedRels n) (Or.inl ⟨I, rfl⟩)

private lemma gen_comm {n : ℕ} {I J : CactusOneIndexedInterval n} (h : I.right < J.left) :
    gen I * gen J = gen J * gen I := by
  have h1 : gen I * gen J * (gen I)⁻¹ * (gen J)⁻¹ = 1 :=
    PresentedGroup.one_of_mem (rels := cactusOneIndexedRels n) (Or.inr <| Or.inl ⟨I, J, h, rfl⟩)
  calc gen I * gen J = (gen I * gen J * (gen I)⁻¹ * (gen J)⁻¹) * (gen J * gen I) := by group
    _ = gen J * gen I := by rw [h1, one_mul]

private lemma gen_conj {n : ℕ} {I J K : CactusOneIndexedInterval n}
    (h1 : I.left ≤ J.left) (h2 : J.right ≤ I.right)
    (h3 : K.left = I.left + I.right - J.right) (h4 : K.right = I.left + I.right - J.left) :
    gen I * gen J * gen I = gen K := by
  have hrel : gen I * gen J * (gen I)⁻¹ * (gen K)⁻¹ = 1 :=
    PresentedGroup.one_of_mem (rels := cactusOneIndexedRels n)
      (Or.inr <| Or.inr ⟨I, J, K, h1, h2, h3, h4, rfl⟩)
  have hinv : (gen I)⁻¹ = gen I := inv_eq_of_mul_eq_one_right (gen_mul_self I)
  calc gen I * gen J * gen I = (gen I * gen J * (gen I)⁻¹ * (gen K)⁻¹) * gen K := by
        rw [hinv]; group
    _ = gen K := by rw [hrel, one_mul]

/-- Prefix generator `s_{[1, r]}` in `CactusOneIndexedGroup n`, equal to `1` for `r ≤ 1`. -/
def prefixGen (n r : ℕ) : CactusOneIndexedGroup n :=
  if h : 1 < r ∧ r ≤ n then gen ⟨1, r, le_rfl, h.1, h.2⟩ else 1

lemma prefixGen_of_le_one (n : ℕ) {r : ℕ} (hr : r ≤ 1) : prefixGen n r = 1 := by
  simp [prefixGen, show ¬(1 < r ∧ r ≤ n) by omega]

lemma prefixGen_of_bounds {n r : ℕ} (h1 : 1 < r) (hr : r ≤ n) :
    prefixGen n r = gen ⟨1, r, le_rfl, h1, hr⟩ := by
  simp [prefixGen, h1, hr]

private lemma prefixGen_mul_self (n r : ℕ) : prefixGen n r * prefixGen n r = 1 := by
  unfold prefixGen; split_ifs
  · exact gen_mul_self _
  · exact one_mul 1

/-- Adjacent switch `t_i = q_{i-1} * q_i * q_{i-1} * q_{i-2}` in `CactusOneIndexedGroup n`. -/
def adjSwitch (n i : ℕ) : CactusOneIndexedGroup n :=
  prefixGen n i * prefixGen n (i + 1) * prefixGen n i * prefixGen n (i - 1)

lemma adjSwitch_def (n i : ℕ) :
    adjSwitch n i = prefixGen n i * prefixGen n (i + 1) * prefixGen n i * prefixGen n (i - 1) := rfl

private lemma bkDescProd_adjSwitch {n m : ℕ} :
    CactusGroup.bkDescProd (adjSwitch n) m = prefixGen n m * prefixGen n (m + 1) := by
  induction m with
  | zero => simp [prefixGen_of_le_one]
  | succ r ih =>
    rw [CactusGroup.bkDescProd_succ, ih, adjSwitch_def]
    calc prefixGen n (r + 1) * prefixGen n (r + 2) * prefixGen n (r + 1) * prefixGen n r *
            (prefixGen n r * prefixGen n (r + 1))
        = prefixGen n (r + 1) * prefixGen n (r + 2) * prefixGen n (r + 1) *
            (prefixGen n r * prefixGen n r) * prefixGen n (r + 1) := by group
      _ = prefixGen n (r + 1) * prefixGen n (r + 2) *
            (prefixGen n (r + 1) * prefixGen n (r + 1)) := by rw [prefixGen_mul_self]; group
      _ = prefixGen n (r + 1) * prefixGen n (r + 2) := by rw [prefixGen_mul_self, mul_one]

private lemma bkEvacWord_adjSwitch {n m : ℕ} :
    CactusGroup.bkEvacWord (adjSwitch n) m = prefixGen n (m + 1) := by
  induction m with
  | zero => simp [prefixGen_of_le_one]
  | succ r ih =>
    rw [CactusGroup.bkEvacWord_succ, ih, bkDescProd_adjSwitch, ← mul_assoc,
      prefixGen_mul_self, one_mul]

/-- The Berenstein–Kirillov interval word evaluated at `adjSwitch n` recovers `gen ⟨j, k, ...⟩`. -/
theorem bkIntervalWord_adjSwitch {n j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) :
    CactusGroup.bkIntervalWord (adjSwitch n) j k = gen ⟨j, k, hj, hjk, hk⟩ := by
  rw [CactusGroup.bkIntervalWord_def, bkEvacWord_adjSwitch, bkEvacWord_adjSwitch,
    show k - 1 + 1 = k by omega, prefixGen_of_bounds (by omega) hk]
  by_cases hj1 : j = 1
  · subst hj1
    rw [show k - 1 + 1 = k by omega, prefixGen_of_bounds (by omega) hk, gen_mul_self, one_mul]
  · rw [prefixGen_of_bounds (by omega) (by omega)]
    exact gen_conj le_rfl (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

/-- Cactus relation `(adjSwitch n i * bkIntervalWord (adjSwitch n) j k) ^ 2 = 1`. -/
theorem adjSwitch_mul_bkIntervalWord_sq {n i j k : ℕ}
    (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hk : k ≤ n) :
    (adjSwitch n i * CactusGroup.bkIntervalWord (adjSwitch n) j k) ^ 2 = 1 := by
  rw [bkIntervalWord_adjSwitch (by omega) hjk hk]
  have hpcomm : ∀ r, r < j → prefixGen n r * gen ⟨j, k, by omega, hjk, hk⟩ =
      gen ⟨j, k, by omega, hjk, hk⟩ * prefixGen n r := fun r hr ↦ by
    unfold prefixGen; split_ifs with h
    · exact gen_comm hr
    · simp
  have hacomm : adjSwitch n i * gen ⟨j, k, by omega, hjk, hk⟩ =
      gen ⟨j, k, by omega, hjk, hk⟩ * adjSwitch n i :=
    CactusGroup.mul_comm_of_comm
      (CactusGroup.mul_comm_of_comm
        (CactusGroup.mul_comm_of_comm (hpcomm i (by omega)) (hpcomm (i + 1) (by omega)))
        (hpcomm i (by omega)))
      (hpcomm (i - 1) (by omega))
  have hainv : adjSwitch n i * adjSwitch n i = 1 := by
    rw [adjSwitch_def]
    by_cases hi2 : i ≤ 2
    · rw [prefixGen_of_le_one n (r := i - 1) (by omega), mul_one]
      exact CactusGroup.conj_inv_of_inv (prefixGen_mul_self n i) (prefixGen_mul_self n (i + 1))
    · have h1 : prefixGen n i * prefixGen n (i - 1) * prefixGen n i =
          gen ⟨2, i, by omega, by omega, by omega⟩ := by
        rw [prefixGen_of_bounds (by omega) (by omega), prefixGen_of_bounds (by omega) (by omega)]
        exact gen_conj le_rfl (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      have h2 : prefixGen n (i + 1) * gen ⟨2, i, by omega, by omega, by omega⟩ *
          prefixGen n (i + 1) = gen ⟨2, i, by omega, by omega, by omega⟩ := by
        rw [prefixGen_of_bounds (by omega) (by omega)]
        exact gen_conj (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      have hc : prefixGen n (i + 1) * (prefixGen n i * prefixGen n (i - 1) * prefixGen n i) =
          (prefixGen n i * prefixGen n (i - 1) * prefixGen n i) * prefixGen n (i + 1) := by
        rw [h1]
        calc prefixGen n (i + 1) * gen ⟨2, i, by omega, by omega, by omega⟩
            = (prefixGen n (i + 1) * gen ⟨2, i, by omega, by omega, by omega⟩ *
                prefixGen n (i + 1)) * prefixGen n (i + 1) := by
                  rw [mul_assoc, prefixGen_mul_self, mul_one]
          _ = gen ⟨2, i, by omega, by omega, by omega⟩ * prefixGen n (i + 1) := by rw [h2]
      set a := prefixGen n (i - 1); set b := prefixGen n i; set c := prefixGen n (i + 1)
      have hbc : b * b = 1 := prefixGen_mul_self n i
      have hcc : c * c = 1 := prefixGen_mul_self n (i + 1)
      calc b * c * b * a * (b * c * b * a)
          = b * c * b * a * (b * c * b * a) * (b * b) := by rw [hbc, mul_one]
        _ = b * (c * (b * a * b)) * c * (b * a * b) * b := by group
        _ = b * (b * a * b) * (c * c) * (b * a * b) * b := by rw [hc]; group
        _ = b * ((b * a * b) * (b * a * b)) * b := by rw [hcc]; group
        _ = 1 := by rw [h1, gen_mul_self, mul_one, hbc]
  rw [sq, mul_assoc, ← mul_assoc (gen _), ← hacomm, mul_assoc, gen_mul_self, mul_one, hainv]

/-- Universal homomorphism out of `CactusOneIndexedGroup n` induced by adjacent generators `t`. -/
def liftOfAdjacent {n : ℕ} {G : Type*} [Group G] (t : ℕ → G)
    (hinv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (hcact : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * CactusGroup.bkIntervalWord t j k) ^ 2 = 1) :
    CactusOneIndexedGroup n →* G :=
  PresentedGroup.toGroup (f := fun I ↦ CactusGroup.bkIntervalWord t I.left I.right) <| by
    have hiinv : ∀ I : CactusOneIndexedInterval n,
        CactusGroup.bkIntervalWord t I.left I.right *
          CactusGroup.bkIntervalWord t I.left I.right = 1 := fun I ↦
      CactusGroup.conj_inv_of_inv
        (CactusGroup.bkEvacWord_mul_self_bounded hinv hcomm
          (by have := I.one_le; have := I.lt; have := I.le_n; omega))
        (CactusGroup.bkEvacWord_mul_self_bounded hinv hcomm
          (by have := I.one_le; have := I.lt; have := I.le_n; omega))
    rintro r (⟨I, rfl⟩ | ⟨I, J, hij, rfl⟩ | ⟨I, J, K, h1, h2, h3, h4, rfl⟩)
    · simp only [map_mul, FreeGroup.lift_apply_of]; exact hiinv I
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      have htcomm : ∀ i, 1 ≤ i → i + 1 < J.left →
          t i * CactusGroup.bkIntervalWord t J.left J.right =
            CactusGroup.bkIntervalWord t J.left J.right * t i := fun i hi1 hi2 ↦ by
        have hsq := hcact i J.left J.right hi1 hi2 J.lt J.le_n
        have hxy : (t i * CactusGroup.bkIntervalWord t J.left J.right)⁻¹ =
            t i * CactusGroup.bkIntervalWord t J.left J.right :=
          inv_eq_of_mul_eq_one_right (by simpa only [sq] using hsq)
        rw [← hxy, mul_inv_rev,
          inv_eq_of_mul_eq_one_right (hinv i hi1 (by have := J.lt; have := J.le_n; omega)),
          inv_eq_of_mul_eq_one_right (hiinv J)]
      have hdcomm : ∀ m, m < I.right →
          CactusGroup.bkDescProd t m * CactusGroup.bkIntervalWord t J.left J.right =
            CactusGroup.bkIntervalWord t J.left J.right * CactusGroup.bkDescProd t m := by
        intro m hm; induction m with
        | zero => simp
        | succ d ih =>
          exact CactusGroup.mul_comm_of_comm (htcomm (d + 1) (by omega) (by omega)) (ih (by omega))
      have hecomm : ∀ m, m < I.right →
          CactusGroup.bkEvacWord t m * CactusGroup.bkIntervalWord t J.left J.right =
            CactusGroup.bkIntervalWord t J.left J.right * CactusGroup.bkEvacWord t m := by
        intro m hm; induction m with
        | zero => simp
        | succ d ih => exact CactusGroup.mul_comm_of_comm (ih (by omega)) (hdcomm (d + 1) hm)
      have hicomm : CactusGroup.bkIntervalWord t I.left I.right *
          CactusGroup.bkIntervalWord t J.left J.right =
          CactusGroup.bkIntervalWord t J.left J.right *
            CactusGroup.bkIntervalWord t I.left I.right :=
        CactusGroup.mul_comm_of_comm
          (CactusGroup.mul_comm_of_comm
            (hecomm (I.right - 1) (by have := I.one_le; have := I.lt; omega))
            (hecomm (I.right - I.left) (by have := I.one_le; have := I.lt; omega)))
          (hecomm (I.right - 1) (by have := I.one_le; have := I.lt; omega))
      rw [hicomm]; group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      have hIlt := I.lt; have hJlt := J.lt; have hI1 := I.one_le; have hIn := I.le_n
      have hIinv : (CactusGroup.bkIntervalWord t I.left I.right)⁻¹ =
          CactusGroup.bkIntervalWord t I.left I.right := inv_eq_of_mul_eq_one_right (hiinv I)
      have hs1 := CactusGroup.bkEvacWord_conj_interval hinv hcomm J.one_le hJlt h2 hIn
      have hs2 := CactusGroup.bkEvacWord_conj_interval hinv hcomm
        (r := 1 + I.right - J.right) (s := 1 + I.right - J.left) (q := 1 + I.right - I.left)
        (by omega) (by omega) (by omega) (by omega)
      have hs3 := CactusGroup.bkEvacWord_conj_interval hinv hcomm
        (r := 1 + J.left - I.left) (s := 1 + J.right - I.left) (q := I.right)
        (by omega) (by omega) (by omega) hIn
      have heq : CactusGroup.bkIntervalWord t I.left I.right *
          CactusGroup.bkIntervalWord t J.left J.right *
          CactusGroup.bkIntervalWord t I.left I.right =
          CactusGroup.bkIntervalWord t K.left K.right := by
        calc CactusGroup.bkIntervalWord t I.left I.right *
                CactusGroup.bkIntervalWord t J.left J.right *
                CactusGroup.bkIntervalWord t I.left I.right
            = CactusGroup.bkEvacWord t (I.right - 1) *
                (CactusGroup.bkEvacWord t (I.right - I.left) *
                  (CactusGroup.bkEvacWord t (I.right - 1) *
                    CactusGroup.bkIntervalWord t J.left J.right *
                    CactusGroup.bkEvacWord t (I.right - 1)) *
                  CactusGroup.bkEvacWord t (I.right - I.left)) *
                CactusGroup.bkEvacWord t (I.right - 1) := by
                  simp only [CactusGroup.bkIntervalWord_def]; group
          _ = CactusGroup.bkEvacWord t (I.right - 1) *
                CactusGroup.bkIntervalWord t (1 + J.left - I.left) (1 + J.right - I.left) *
                CactusGroup.bkEvacWord t (I.right - 1) := by
                  rw [hs1, show I.right - I.left = 1 + I.right - I.left - 1 by omega, hs2,
                    show 1 + (1 + I.right - I.left) - (1 + I.right - J.left) =
                      1 + J.left - I.left by omega,
                    show 1 + (1 + I.right - I.left) - (1 + I.right - J.right) =
                      1 + J.right - I.left by omega]
          _ = CactusGroup.bkIntervalWord t K.left K.right := by
                  rw [hs3, show 1 + I.right - (1 + J.right - I.left) = K.left by omega,
                    show 1 + I.right - (1 + J.left - I.left) = K.right by omega]
      rw [hIinv, heq, mul_inv_cancel]

@[simp] lemma liftOfAdjacent_gen {n : ℕ} {G : Type*} [Group G] (t : ℕ → G)
    (hinv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (hcact : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * CactusGroup.bkIntervalWord t j k) ^ 2 = 1)
    (I : CactusOneIndexedInterval n) :
    liftOfAdjacent t hinv hcomm hcact (gen I) = CactusGroup.bkIntervalWord t I.left I.right :=
  PresentedGroup.toGroup.of _

end CactusOneIndexedGroup

namespace CactusGroup

/-- Universal homomorphism out of `CactusGroup n` induced by adjacent generators `t`. -/
def liftOfAdjacent {n : ℕ} {G : Type*} [Group G] (t : ℕ → G)
    (hinv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (hcact : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * bkIntervalWord t j k) ^ 2 = 1) : CactusGroup n →* G :=
  (CactusOneIndexedGroup.liftOfAdjacent t hinv hcomm hcact).comp (cactusToOneIndexed n)

@[simp] lemma liftOfAdjacent_gen {n : ℕ} {G : Type*} [Group G] (t : ℕ → G)
    (hinv : ∀ i, 1 ≤ i → i < n → t i * t i = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    (hcact : ∀ i j k, 1 ≤ i → i + 1 < j → j < k → k ≤ n →
      (t i * bkIntervalWord t j k) ^ 2 = 1) (J : CactusInterval n) :
    liftOfAdjacent t hinv hcomm hcact (gen J) =
      bkIntervalWord t (J.left.val + 1) (J.right.val + 1) := by
  simp only [liftOfAdjacent, MonoidHom.comp_apply, gen, cactusToOneIndexed,
    PresentedGroup.toGroup.of]
  exact CactusOneIndexedGroup.liftOfAdjacent_gen t hinv hcomm hcact (cactusIntervalToOneIndexed J)

end CactusGroup

namespace Papers.arxiv_2308_07240

open PaperLib PaperLib.Order

/-! ### 1. Cactus Group Action Bridge -/

section CactusBridge

variable {P : Type*} [PartialOrder P] [Finite P]

private lemma bkDescProd_benderKnuth (m : ℕ) :
    CactusGroup.bkDescProd (LinearExtension.benderKnuth (P := P)) m =
      LinearExtension.promotion (m + 1) := by
  induction m with
  | zero => simp
  | succ r ih => rw [CactusGroup.bkDescProd_succ, ih]; rfl

private lemma bkEvacWord_benderKnuth (m : ℕ) :
    CactusGroup.bkEvacWord (LinearExtension.benderKnuth (P := P)) m =
      LinearExtension.evacuation m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [CactusGroup.bkEvacWord_succ, ih, bkDescProd_benderKnuth,
      LinearExtension.evacuation_succ]

private lemma bkIntervalWord_benderKnuth (j k : ℕ) :
    CactusGroup.bkIntervalWord (LinearExtension.benderKnuth (P := P)) j k =
      LinearExtension.intervalEvacuation j k := by
  rw [CactusGroup.bkIntervalWord_def, LinearExtension.intervalEvacuation_def,
    bkEvacWord_benderKnuth, bkEvacWord_benderKnuth]

/-- The group homomorphism `CactusOneIndexedGroup (Nat.card P) →* Equiv.Perm (LinearExtension P)`
induced by the Bender–Knuth involutions on a finite LE-cactus poset `P`, sending each $1$-indexed
interval generator $s_{[j,k]}$ to `LinearExtension.intervalEvacuation j k`. -/
noncomputable def cactusOneIndexedHom (hP : IsLECactus P) :
    CactusOneIndexedGroup (Nat.card P) →* Equiv.Perm (LinearExtension P) :=
  CactusOneIndexedGroup.liftOfAdjacent (LinearExtension.benderKnuth (P := P))
    (fun i _ _ ↦ LinearExtension.benderKnuth_mul_self i)
    (fun _ _ _ hij _ ↦ LinearExtension.benderKnuth_comm_of_lt hij)
    (fun _ _ _ hi hij hjk hk ↦ by rw [bkIntervalWord_benderKnuth]; exact hP hi hij hjk hk)

@[simp, grind =] lemma cactusOneIndexedHom_gen (hP : IsLECactus P)
    (I : CactusOneIndexedInterval (Nat.card P)) :
    cactusOneIndexedHom hP (CactusOneIndexedGroup.gen I) =
      LinearExtension.intervalEvacuation I.left I.right := by
  simp only [cactusOneIndexedHom, CactusOneIndexedGroup.liftOfAdjacent_gen,
    bkIntervalWord_benderKnuth]

/-- The group homomorphism `CactusGroup (Nat.card P) →* Equiv.Perm (LinearExtension P)` induced by
the Bender–Knuth involutions on a finite LE-cactus poset `P`, sending each $0$-indexed interval
generator $s_{[p,q]}$ to `LinearExtension.intervalEvacuation (p + 1) (q + 1)`. -/
noncomputable def cactusGroupHom (hP : IsLECactus P) :
    CactusGroup (Nat.card P) →* Equiv.Perm (LinearExtension P) :=
  CactusGroup.liftOfAdjacent (LinearExtension.benderKnuth (P := P))
    (fun i _ _ ↦ LinearExtension.benderKnuth_mul_self i)
    (fun _ _ _ hij _ ↦ LinearExtension.benderKnuth_comm_of_lt hij)
    (fun _ _ _ hi hij hjk hk ↦ by rw [bkIntervalWord_benderKnuth]; exact hP hi hij hjk hk)

@[simp, grind =] lemma cactusGroupHom_gen (hP : IsLECactus P)
    (J : CactusInterval (Nat.card P)) :
    cactusGroupHom hP (CactusGroup.gen J) =
      LinearExtension.intervalEvacuation (J.left.val + 1) (J.right.val + 1) := by
  simp only [cactusGroupHom, CactusGroup.liftOfAdjacent_gen, bkIntervalWord_benderKnuth]

lemma cactusGroupHom_eq_comp (hP : IsLECactus P) :
    cactusGroupHom hP =
      (cactusOneIndexedHom hP).comp (cactusToOneIndexed (Nat.card P)) := rfl

private lemma map_prefixGen_eq_evacuation
    (φ : CactusOneIndexedGroup (Nat.card P) →* Equiv.Perm (LinearExtension P))
    (hφ : ∀ I : CactusOneIndexedInterval (Nat.card P),
      φ (CactusOneIndexedGroup.gen I) = LinearExtension.intervalEvacuation I.left I.right)
    {r : ℕ} (hr : r ≤ Nat.card P) :
    φ (CactusOneIndexedGroup.prefixGen (Nat.card P) r) = LinearExtension.evacuation (r - 1) := by
  by_cases hr1 : r ≤ 1
  · have hsub : r - 1 = 0 := by omega
    rw [CactusOneIndexedGroup.prefixGen_of_le_one _ hr1, map_one, hsub,
      LinearExtension.evacuation_zero]
  · rw [CactusOneIndexedGroup.prefixGen_of_bounds (by omega) hr, hφ,
      LinearExtension.intervalEvacuation_def]
    simp only [LinearExtension.evacuation_mul_self, one_mul]

private lemma map_adjSwitch_eq_benderKnuth
    (φ : CactusOneIndexedGroup (Nat.card P) →* Equiv.Perm (LinearExtension P))
    (hφ : ∀ I : CactusOneIndexedInterval (Nat.card P),
      φ (CactusOneIndexedGroup.gen I) = LinearExtension.intervalEvacuation I.left I.right)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card P) :
    φ (CactusOneIndexedGroup.adjSwitch (Nat.card P) i) = LinearExtension.benderKnuth i := by
  rw [CactusOneIndexedGroup.adjSwitch_def, map_mul, map_mul, map_mul,
    map_prefixGen_eq_evacuation φ hφ (by omega),
    map_prefixGen_eq_evacuation φ hφ (by omega),
    map_prefixGen_eq_evacuation φ hφ (by omega)]
  have hrec := CactusGroup.bkEvacWord_recover_t (n := Nat.card P)
    (t := LinearExtension.benderKnuth (P := P))
    (fun k _ _ ↦ LinearExtension.benderKnuth_mul_self k)
    (fun _ _ _ hij _ ↦ LinearExtension.benderKnuth_comm_of_lt hij) hi1 hi2
  simp only [bkEvacWord_benderKnuth] at hrec
  have h1 : i + 1 - 1 = i := Nat.add_sub_cancel i 1
  have h2 : i - 1 - 1 = i - 2 := by omega
  rw [h1, h2]
  exact hrec

/-- A finite poset `P` is LE-cactus if and only if there exists a group homomorphism
`CactusOneIndexedGroup (Nat.card P) →* Equiv.Perm (LinearExtension P)` mapping each generator
`gen I` to `LinearExtension.intervalEvacuation I.left I.right`. -/
theorem isLECactus_iff_exists_cactusOneIndexedHom :
    IsLECactus P ↔
      ∃ φ : CactusOneIndexedGroup (Nat.card P) →* Equiv.Perm (LinearExtension P),
        ∀ I : CactusOneIndexedInterval (Nat.card P),
          φ (CactusOneIndexedGroup.gen I) = LinearExtension.intervalEvacuation I.left I.right := by
  refine ⟨fun hP ↦ ⟨cactusOneIndexedHom hP, cactusOneIndexedHom_gen hP⟩, ?_⟩
  rintro ⟨φ, hφ⟩ i j k hi hij hjk hk
  have hrel := CactusOneIndexedGroup.adjSwitch_mul_bkIntervalWord_sq (n := Nat.card P) hi hij hjk hk
  rw [CactusOneIndexedGroup.bkIntervalWord_adjSwitch (by omega) hjk hk] at hrel
  have hmap := congr_arg φ hrel
  rw [map_pow, map_mul, map_one, map_adjSwitch_eq_benderKnuth φ hφ hi (by omega), hφ] at hmap
  exact hmap

end CactusBridge

/-! ### 2. Disjoint Unions of Chains $\mathfrak{D}_n$ and $D_\lambda$ -/

section DisjointChainUnions

/-- Disjoint union of `ℓ` finite chains whose `r`-th chain has `μ r` elements, equipped with the
disjoint-sum `PartialOrder` on `Sigma`. -/
abbrev ChainUnionPoset {ℓ : ℕ} (μ : Fin ℓ → ℕ) : Type := Σ r : Fin ℓ, Fin (μ r)

/-- Cardinality of `ChainUnionPoset μ`. -/
theorem natCard_chainUnionPoset {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Nat.card (ChainUnionPoset μ) = ∑ r : Fin ℓ, μ r := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Sorted list of parts of a partition `μ : Nat.Partition n` in descending order, canonically
representing the tuple of chain lengths of `μ`. -/
def partitionPartsList {n : ℕ} (μ : Nat.Partition n) : List ℕ :=
  μ.parts.sort (· ≥ ·)

lemma partitionPartsList_def {n : ℕ} (μ : Nat.Partition n) :
    partitionPartsList μ = μ.parts.sort (· ≥ ·) := rfl

@[simp, grind =] lemma length_partitionPartsList {n : ℕ} (μ : Nat.Partition n) :
    (partitionPartsList μ).length = μ.parts.card :=
  Multiset.length_sort _

lemma mem_partitionPartsList_iff {n : ℕ} (μ : Nat.Partition n) {a : ℕ} :
    a ∈ partitionPartsList μ ↔ a ∈ μ.parts :=
  Multiset.mem_sort _

@[simp, grind =] lemma sum_partitionPartsList {n : ℕ} (μ : Nat.Partition n) :
    (partitionPartsList μ).sum = n := by
  rw [partitionPartsList_def, ← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]

/-- Disjoint union of finite chains $D_\mu$ indexed by the parts of a partition
`μ : Nat.Partition n`, with the `r`-th chain having length `(partitionPartsList μ).get r`. -/
abbrev PartitionChainPoset {n : ℕ} (μ : Nat.Partition n) : Type :=
  Σ r : Fin (partitionPartsList μ).length, Fin ((partitionPartsList μ).get r)

/-- Cardinality of `PartitionChainPoset μ` equals `n`. -/
theorem natCard_partitionChainPoset {n : ℕ} (μ : Nat.Partition n) :
    Nat.card (PartitionChainPoset μ) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, ← List.sum_ofFn, List.ofFn_get, sum_partitionPartsList]

/-- Membership of a poset `D` in the family $\mathfrak{D}_n$: `D` is finite of cardinality `n`,
and either `n = 1` with `D ≃o Fin 1` or `1 < n` and `D` is order-isomorphic to a disjoint union of
at least two nonempty chains whose lengths sum to `n`. -/
def IsDisjointChainUnion (n : ℕ) (D : Type*) [PartialOrder D] : Prop :=
  Finite D ∧ Nat.card D = n ∧
    ((n = 1 ∧ Nonempty (D ≃o Fin 1)) ∨
      (1 < n ∧ ∃ (ℓ : ℕ) (μ : Fin ℓ → ℕ),
        1 < ℓ ∧ (∀ r, 0 < μ r) ∧ (∑ r, μ r) = n ∧ Nonempty (D ≃o ChainUnionPoset μ)))

lemma isDisjointChainUnion_def (n : ℕ) (D : Type*) [PartialOrder D] :
    IsDisjointChainUnion n D =
      (Finite D ∧ Nat.card D = n ∧
        ((n = 1 ∧ Nonempty (D ≃o Fin 1)) ∨
          (1 < n ∧ ∃ (ℓ : ℕ) (μ : Fin ℓ → ℕ),
            1 < ℓ ∧ (∀ r, 0 < μ r) ∧ (∑ r, μ r) = n ∧ Nonempty (D ≃o ChainUnionPoset μ)))) := rfl

lemma IsDisjointChainUnion.finite {n : ℕ} {D : Type*} [PartialOrder D]
    (h : IsDisjointChainUnion n D) : Finite D := h.1

lemma IsDisjointChainUnion.natCard_eq {n : ℕ} {D : Type*} [PartialOrder D]
    (h : IsDisjointChainUnion n D) : Nat.card D = n := h.2.1

lemma IsDisjointChainUnion.one_le {n : ℕ} {D : Type*} [PartialOrder D]
    (h : IsDisjointChainUnion n D) : 1 ≤ n := by
  rcases h.2.2 with ⟨rfl, _⟩ | ⟨hn, _⟩ <;> omega

/-- A poset `D` lies in $\mathfrak{D}_1$ if and only if it is finite of cardinality `1`. -/
theorem isDisjointChainUnion_one_iff {D : Type*} [PartialOrder D] :
    IsDisjointChainUnion 1 D ↔ Finite D ∧ Nat.card D = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hfin, hcard⟩ ↦ ⟨hfin, hcard, Or.inl ⟨rfl, ?_⟩⟩⟩
  let _ : Fintype D := Fintype.ofFinite D
  have hfc : Fintype.card D = 1 := by rwa [← Nat.card_eq_fintype_card]
  have hsub : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp hfc.le
  let e : D ≃ Fin 1 := Fintype.equivFinOfCardEq hfc
  exact ⟨⟨e, fun {a b} ↦ by
    have hab : a = b := Subsingleton.elim a b
    subst hab; simp⟩⟩

private lemma exists_equiv_of_list_perm {l₁ l₂ : List ℕ} (hperm : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ r : Fin l₁.length, l₁.get r = l₂.get (e r) := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun r ↦ r.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := fun r ↦ r.cases (0 : Fin (l₂.length + 1)) (fun i ↦ (e i).succ)
        invFun := fun r ↦ r.cases (0 : Fin (l₁.length + 1)) (fun i ↦ (e.symm i).succ)
        left_inv := fun r ↦ by cases r using Fin.cases <;> simp
        right_inv := fun r ↦ by cases r using Fin.cases <;> simp }
    refine ⟨e', fun r ↦ ?_⟩
    cases r using Fin.cases with
    | zero => rfl
    | succ i => exact he i
  | @swap x y l =>
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2))
    refine ⟨e', fun r ↦ ?_⟩
    cases r using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        have h0 : j.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
        have h1 : j.succ.succ ≠ (1 : Fin (l.length + 2)) := by
          intro h
          have hv := congr_arg Fin.val h
          simp at hv
        change (y :: x :: l).get j.succ.succ =
          (x :: y :: l).get (Equiv.swap (0 : Fin (l.length + 2)) 1 j.succ.succ)
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun r ↦ (he₁ r).trans (he₂ (e₁ r))⟩

private def chainUnionOrderIsoOfEquiv {ℓ₁ ℓ₂ : ℕ} {μ₁ : Fin ℓ₁ → ℕ} {μ₂ : Fin ℓ₂ → ℕ}
    (e : Fin ℓ₁ ≃ Fin ℓ₂) (hμ : ∀ r : Fin ℓ₁, μ₁ r = μ₂ (e r)) :
    ChainUnionPoset μ₁ ≃o ChainUnionPoset μ₂ where
  toFun p := ⟨e p.1, finCongr (hμ p.1) p.2⟩
  invFun q :=
    ⟨e.symm q.1, finCongr (show μ₂ q.1 = μ₁ (e.symm q.1) by
      rw [hμ (e.symm q.1), e.apply_symm_apply]) q.2⟩
  left_inv := fun ⟨r, x⟩ ↦ by
    dsimp only
    refine Sigma.ext (e.symm_apply_apply r) ?_
    exact (Fin.heq_ext_iff (congr_arg μ₁ (e.symm_apply_apply r))).mpr rfl
  right_inv := fun ⟨s, y⟩ ↦ by
    dsimp only
    refine Sigma.ext (e.apply_symm_apply s) ?_
    exact (Fin.heq_ext_iff (congr_arg μ₂ (e.apply_symm_apply s))).mpr rfl
  map_rel_iff' := by
    rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    constructor
    · intro h
      rw [Sigma.le_def] at h
      rcases h with ⟨hfst, hle⟩
      have hr : r₁ = r₂ := e.injective hfst
      subst hr
      exact Sigma.le_def.mpr ⟨rfl, Fin.le_def.mpr (by simpa using Fin.le_def.mp hle)⟩
    · intro h
      rw [Sigma.le_def] at h
      rcases h with ⟨hfst, hle⟩
      dsimp only at hfst
      subst hfst
      exact Sigma.le_def.mpr ⟨rfl, Fin.le_def.mpr (by simpa using Fin.le_def.mp hle)⟩

/-- For `1 < n`, `IsDisjointChainUnion n D` holds if and only if `D` is order-isomorphic to
`PartitionChainPoset μ` for a partition `μ : Nat.Partition n` with at least two parts. -/
theorem isDisjointChainUnion_iff_partition {n : ℕ} (hn : 1 < n) {D : Type*} [PartialOrder D] :
    IsDisjointChainUnion n D ↔
      ∃ μ : Nat.Partition n, 1 < μ.parts.card ∧ Nonempty (D ≃o PartitionChainPoset μ) := by
  constructor
  · rintro ⟨_, _, ⟨h1, _⟩ | ⟨_, ℓ, μ, hℓ, hpos, hsum, ⟨iso⟩⟩⟩
    · omega
    · let l : List ℕ := List.ofFn μ
      have hl_sum : (l : Multiset ℕ).sum = n := by
        rw [Multiset.sum_coe, List.sum_ofFn]; exact hsum
      have hl_pos : ∀ {a : ℕ}, a ∈ (l : Multiset ℕ) → 0 < a := by
        intro a ha
        rw [Multiset.mem_coe, List.mem_ofFn] at ha
        obtain ⟨r, rfl⟩ := ha
        exact hpos r
      let ν : Nat.Partition n := ⟨(l : Multiset ℕ), hl_pos, hl_sum⟩
      have hcard : 1 < ν.parts.card := by
        change 1 < (l : Multiset ℕ).card
        rw [Multiset.coe_card, List.length_ofFn]; exact hℓ
      have hperm : l.Perm (partitionPartsList ν) := by
        rw [← Multiset.coe_eq_coe, partitionPartsList_def, Multiset.sort_eq]
      obtain ⟨eList, heList⟩ := exists_equiv_of_list_perm hperm
      let eIdx : Fin ℓ ≃ Fin (partitionPartsList ν).length :=
        (finCongr (List.length_ofFn (f := μ)).symm).trans eList
      have hμ_eq : ∀ r : Fin ℓ, μ r = (partitionPartsList ν).get (eIdx r) := fun r ↦ by
        have h1 := heList (finCongr (List.length_ofFn (f := μ)).symm r)
        simpa [l, eIdx] using h1
      exact ⟨ν, hcard, ⟨iso.trans (chainUnionOrderIsoOfEquiv eIdx hμ_eq)⟩⟩
  · rintro ⟨μ, hcard, ⟨iso⟩⟩
    have hfin : Finite D := Finite.of_equiv _ iso.symm.toEquiv
    have hDcard : Nat.card D = n :=
      (Nat.card_congr iso.toEquiv).trans (natCard_partitionChainPoset μ)
    refine ⟨hfin, hDcard, Or.inr ⟨hn, (partitionPartsList μ).length,
      fun r ↦ (partitionPartsList μ).get r, ?_, ?_, ?_, ⟨iso⟩⟩⟩
    · simpa only [length_partitionPartsList] using hcard
    · intro r
      exact μ.parts_pos ((mem_partitionPartsList_iff μ).mp (List.get_mem _ r))
    · rw [← List.sum_ofFn, List.ofFn_get, sum_partitionPartsList]

private lemma isDisjointChainUnion_of_orderIso {n : ℕ} {A B : Type*}
    [PartialOrder A] [PartialOrder B] (iso : A ≃o B) (hA : IsDisjointChainUnion n A) :
    IsDisjointChainUnion n B := by
  have _ : Finite A := hA.1
  refine ⟨Finite.of_equiv A iso.toEquiv, (Nat.card_congr iso.symm.toEquiv).trans hA.2.1, ?_⟩
  rcases hA.2.2 with ⟨h1, ⟨e1⟩⟩ | ⟨hn, ℓ, μ, hℓ, hpos, hsum, ⟨eμ⟩⟩
  · exact Or.inl ⟨h1, ⟨iso.symm.trans e1⟩⟩
  · exact Or.inr ⟨hn, ℓ, μ, hℓ, hpos, hsum, ⟨iso.symm.trans eμ⟩⟩

/-- Order-isomorphic posets belong simultaneously to $\mathfrak{D}_n$. -/
theorem isDisjointChainUnion_iff_of_orderIso {n : ℕ} {D D' : Type*}
    [PartialOrder D] [PartialOrder D'] (e : D ≃o D') :
    IsDisjointChainUnion n D ↔ IsDisjointChainUnion n D' :=
  ⟨isDisjointChainUnion_of_orderIso e, isDisjointChainUnion_of_orderIso e.symm⟩

/-- Every `ChainUnionPoset μ` with at least two nonempty chains summing to `n` satisfies
`IsDisjointChainUnion n`. -/
theorem isDisjointChainUnion_chainUnionPoset {ℓ n : ℕ} (μ : Fin ℓ → ℕ)
    (hℓ : 1 < ℓ) (hpos : ∀ r, 0 < μ r) (hsum : ∑ r, μ r = n) :
    IsDisjointChainUnion n (ChainUnionPoset μ) := by
  have hn : 1 < n := by
    have h0 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; simp at this
    have hle : μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ ≤ ∑ r : Fin ℓ, μ r := by
      have := Finset.sum_le_sum_of_subset (f := μ)
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin ℓ)))
      simpa [Finset.sum_pair h0] using this
    have h1 := hpos ⟨0, by omega⟩
    have h2 := hpos ⟨1, by omega⟩
    omega
  exact ⟨inferInstance, (natCard_chainUnionPoset μ).trans hsum,
    Or.inr ⟨hn, ℓ, μ, hℓ, hpos, hsum, ⟨OrderIso.refl _⟩⟩⟩

/-- For every `1 ≤ n`, the `n`-element discrete antichain `AntichainPoset (Fin n)` lies in
$\mathfrak{D}_n$. -/
theorem isDisjointChainUnion_antichainPoset {n : ℕ} (hn : 1 ≤ n) :
    IsDisjointChainUnion n (AntichainPoset (Fin n)) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact isDisjointChainUnion_one_iff.mpr
      ⟨inferInstance, by rw [Nat.card_congr (AntichainPoset.equiv (Fin 1)), Nat.card_fin]⟩
  · let μ : Fin n → ℕ := fun _ ↦ 1
    have hcu : IsDisjointChainUnion n (ChainUnionPoset μ) :=
      isDisjointChainUnion_chainUnionPoset μ hgt (fun _ ↦ Nat.one_pos) (by simp [μ])
    let iso : AntichainPoset (Fin n) ≃o ChainUnionPoset μ :=
      { toFun := fun x ↦ ⟨x.toDiscrete, 0⟩
        invFun := fun p ↦ AntichainPoset.ofDiscrete p.1
        left_inv := fun ⟨_⟩ ↦ rfl
        right_inv := fun ⟨_, y⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ y))
        map_rel_iff' := by
          rintro ⟨a⟩ ⟨b⟩
          simp [Sigma.le_def, AntichainPoset.le_iff] }
    exact (isDisjointChainUnion_iff_of_orderIso iso).mpr hcu

/-- Every poset in $\mathfrak{D}_n$ for `1 < n` is disjoint-union decomposable. -/
theorem IsDisjointChainUnion.isSumDecomposable {n : ℕ} {D : Type*} [PartialOrder D]
    (hn : 1 < n) (hD : IsDisjointChainUnion n D) : IsSumDecomposable D := by
  rcases hD.2.2 with ⟨h1, _⟩ | ⟨_, ℓ, μ, hℓ, hpos, _, ⟨iso⟩⟩
  · omega
  · rw [isSumDecomposable_congr iso]
    let r₀ : Fin ℓ := ⟨0, by omega⟩
    let r₁ : Fin ℓ := ⟨1, by omega⟩
    let s : Set (ChainUnionPoset μ) := {p | p.1 = r₀}
    refine ⟨s, ⟨⟨r₀, ⟨0, hpos r₀⟩⟩, rfl⟩,
      ⟨⟨r₁, ⟨0, hpos r₁⟩⟩, fun h ↦ by
        have hv := congr_arg Fin.val h; dsimp only [r₀, r₁] at hv; omega⟩, ?_⟩
    rintro ⟨a, x⟩ ha ⟨b, y⟩ hb
    change a = r₀ at ha
    change b ≠ r₀ at hb
    exact ⟨fun hle ↦ hb (ha ▸ (Sigma.le_def.mp hle).1.symm),
      fun hle ↦ hb (ha ▸ (Sigma.le_def.mp hle).1)⟩

/-- Every poset in $\mathfrak{D}_n$ is LE-cactus. -/
theorem IsDisjointChainUnion.isLECactus {i : ℕ} {D : Type*} [PartialOrder D] [Finite D]
    (hD : IsDisjointChainUnion i D) : IsLECactus D := by
  rcases hD.2.2 with ⟨_, ⟨iso⟩⟩ | ⟨_, _, μ, _, _, _, ⟨iso⟩⟩
  · exact iso.isLECactus_iff.mpr (isLECactus_of_linearOrder (Fin 1))
  · exact iso.isLECactus_iff.mpr (isLECactus_sigma_of_linearOrder (fun r ↦ Fin (μ r)))

end DisjointChainUnions

/-! ### 3. Ordered Set Partitions under Promotion and Evacuation -/

section OrderedSetPartitions

open LinearExtension

/-- The `Finset ℕ` of $1$-indexed labels assigned by `f : LinearExtension (Σ a, D a)` to the
fiber `D a`. -/
noncomputable def sigmaBlockLabels {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] (f : LinearExtension (Σ a, D a)) (a : ι) : Finset ℕ :=
  let _ : Fintype (D a) := Fintype.ofFinite (D a)
  Finset.univ.image fun x : D a ↦ f.label ⟨a, x⟩

lemma sigmaBlockLabels_def {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)] [∀ a, Finite (D a)]
    (f : LinearExtension (Σ a, D a)) (a : ι) :
    sigmaBlockLabels f a =
      let _ : Fintype (D a) := Fintype.ofFinite (D a)
      Finset.univ.image fun x : D a ↦ f.label ⟨a, x⟩ := rfl

@[simp, grind =] lemma mem_sigmaBlockLabels_iff {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] (f : LinearExtension (Σ a, D a)) (a : ι) {u : ℕ} :
    u ∈ sigmaBlockLabels f a ↔ ∃ x : D a, f.label ⟨a, x⟩ = u := by
  let _ : Fintype (D a) := Fintype.ofFinite (D a)
  simp [sigmaBlockLabels]

lemma label_mem_sigmaBlockLabels {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] (f : LinearExtension (Σ a, D a)) (a : ι) (x : D a) :
    f.label ⟨a, x⟩ ∈ sigmaBlockLabels f a :=
  (mem_sigmaBlockLabels_iff f a).mpr ⟨x, rfl⟩

lemma bounds_of_mem_sigmaBlockLabels {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] {f : LinearExtension (Σ a, D a)} {a : ι} {u : ℕ}
    (hu : u ∈ sigmaBlockLabels f a) :
    1 ≤ u ∧ u ≤ Nat.card (Σ b, D b) := by
  obtain ⟨x, rfl⟩ := (mem_sigmaBlockLabels_iff f a).mp hu
  exact f.label_bounds ⟨a, x⟩

lemma mem_sigmaBlockLabels_iff_compWord {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] (f : LinearExtension (Σ a, D a)) (a : ι) {u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ Nat.card (Σ b, D b)) :
    u ∈ sigmaBlockLabels f a ↔ compWord f ⟨u - 1, by omega⟩ = a := by
  rw [mem_sigmaBlockLabels_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hto : f.toEquiv ⟨u - 1, by omega⟩ = ⟨a, x⟩ :=
      f.label_injective (by rw [label_toEquiv]; dsimp only; omega)
    rw [compWord_apply, hto]
  · intro hcw
    rcases heq : f.toEquiv ⟨u - 1, by omega⟩ with ⟨b, x⟩
    rw [compWord_apply, heq] at hcw
    dsimp only at hcw
    subst hcw
    exact ⟨x, by rw [← heq, label_toEquiv]; dsimp only; omega⟩

/-- The cardinality of `sigmaBlockLabels f a` equals `Nat.card (D a)`. -/
@[simp] lemma card_sigmaBlockLabels {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] (f : LinearExtension (Σ a, D a)) (a : ι) :
    (sigmaBlockLabels f a).card = Nat.card (D a) := by
  let _ : Fintype (D a) := Fintype.ofFinite (D a)
  dsimp only [sigmaBlockLabels]
  rw [Finset.card_image_of_injective _ fun x y h ↦ by
    have hsig := f.label_injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2,
    Finset.card_univ, Nat.card_eq_fintype_card]

/-- Distinct fibers have disjoint label blocks in `sigmaBlockLabels f`. -/
lemma pairwiseDisjoint_sigmaBlockLabels {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] (f : LinearExtension (Σ a, D a)) :
    Pairwise fun a b : ι ↦ Disjoint (sigmaBlockLabels f a) (sigmaBlockLabels f b) := by
  intro a b hab
  refine Finset.disjoint_left.mpr fun u ha hb ↦ ?_
  obtain ⟨x, hx⟩ := (mem_sigmaBlockLabels_iff f a).mp ha
  obtain ⟨y, hy⟩ := (mem_sigmaBlockLabels_iff f b).mp hb
  exact hab (Sigma.mk.inj_iff.mp (f.label_injective (hx.trans hy.symm))).1

/-- The union of `sigmaBlockLabels f a` over all `a : ι` equals
`Finset.Icc 1 (Nat.card (Σ a, D a))`. -/
lemma biUnion_sigmaBlockLabels {ι : Type*} [Finite ι] {D : ι → Type*} [∀ a, LE (D a)]
    [∀ a, Finite (D a)] (f : LinearExtension (Σ a, D a)) :
    let _ : Fintype ι := Fintype.ofFinite ι
    Finset.univ.biUnion (sigmaBlockLabels f) = Finset.Icc 1 (Nat.card (Σ a, D a)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sigmaBlockLabels_iff,
    Finset.mem_Icc]
  constructor
  · rintro ⟨a, x, rfl⟩
    exact f.label_bounds ⟨a, x⟩
  · intro hu
    obtain ⟨⟨a, x⟩, -, hx⟩ := f.bijOn_label.surjOn hu
    exact ⟨a, x, hx⟩

/-- When every fiber `D a` is a chain (`LinearOrder`), a linear extension of `Σ a, D a` is uniquely
determined by the family of block label sets `sigmaBlockLabels f`. -/
theorem sigmaBlockLabels_injective {ι : Type*} {D : ι → Type*} [∀ a, LinearOrder (D a)]
    [∀ a, Finite (D a)] {f g : LinearExtension (Σ a, D a)}
    (h : ∀ a : ι, sigmaBlockLabels f a = sigmaBlockLabels g a) : f = g := by
  apply compWord_injective
  funext m
  have hm1 : 1 ≤ m.val + 1 := by omega
  have hm2 : m.val + 1 ≤ Nat.card (Σ a, D a) := Nat.succ_le_of_lt m.isLt
  have hmem : m.val + 1 ∈ sigmaBlockLabels f (compWord f m) :=
    (mem_sigmaBlockLabels_iff_compWord f (compWord f m) hm1 hm2).mpr (by simp)
  rw [h (compWord f m), mem_sigmaBlockLabels_iff_compWord g (compWord f m) hm1 hm2] at hmem
  simpa using hmem.symm

section SigmaPromotionEvacuation

variable {ι : Type*} [Finite ι] {D : ι → Type*} [∀ a, PartialOrder (D a)] [∀ a, Finite (D a)]

private lemma mem_sigmaBlockLabels_benderKnuth {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < Nat.card (Σ a, D a))
    (f : LinearExtension (Σ a, D a)) (a : ι) {u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ Nat.card (Σ a, D a)) :
    u ∈ sigmaBlockLabels (benderKnuth m f) a ↔
      Equiv.swap m (m + 1) u ∈ sigmaBlockLabels f a := by
  have hsu1 : 1 ≤ Equiv.swap m (m + 1) u := by
    by_cases h1 : u = m
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : u = m + 1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hu1
  have hsu2 : Equiv.swap m (m + 1) u ≤ Nat.card (Σ a, D a) := by
    by_cases h1 : u = m
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : u = m + 1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hu2
  rw [mem_sigmaBlockLabels_iff_compWord _ a hu1 hu2,
    mem_sigmaBlockLabels_iff_compWord _ a hsu1 hsu2,
    compWord_benderKnuth hm1 hm2 f, Function.comp_apply]
  suffices hfin : Equiv.swap (⟨m - 1, by omega⟩ : Fin (Nat.card (Σ a, D a))) ⟨m, hm2⟩
      ⟨u - 1, by omega⟩ = ⟨Equiv.swap m (m + 1) u - 1, by omega⟩ by
    rw [hfin]
  apply Fin.ext
  by_cases h1 : u = m
  · subst h1
    rw [Equiv.swap_apply_left]
    change u = Equiv.swap u (u + 1) u - 1
    rw [Equiv.swap_apply_left]; omega
  · by_cases h2 : u = m + 1
    · subst h2
      have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (Nat.card (Σ a, D a))) = ⟨m, hm2⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, Equiv.swap_apply_right]
      change m - 1 = Equiv.swap m (m + 1) (m + 1) - 1
      rw [Equiv.swap_apply_right]
    · have hne1 : (⟨u - 1, by omega⟩ : Fin (Nat.card (Σ a, D a))) ≠ ⟨m - 1, by omega⟩ := fun h ↦
        h1 (by have := congr_arg Fin.val h; dsimp only at this; omega)
      have hne2 : (⟨u - 1, by omega⟩ : Fin (Nat.card (Σ a, D a))) ≠ ⟨m, hm2⟩ := fun h ↦
        h2 (by have := congr_arg Fin.val h; dsimp only at this; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      change u - 1 = Equiv.swap m (m + 1) u - 1
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Action of promotion on ordered set partitions**: for `1 ≤ i ≤ Nat.card (Σ a, D a)` and
`1 ≤ k ≤ Nat.card (Σ a, D a)`, applying `promotion k` keeps labels `i > k` in the same block,
shifts labels `1 < i ≤ k` down to `i - 1`, and sends label `1` to `k`. -/
theorem mem_sigmaBlockLabels_promotion {i k : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Nat.card (Σ a, D a))
    (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.card (Σ a, D a))
    (f : LinearExtension (Σ a, D a)) (a : ι) :
    (k < i → (i ∈ sigmaBlockLabels (promotion k f) a ↔ i ∈ sigmaBlockLabels f a)) ∧
    (1 < i → i ≤ k → (i - 1 ∈ sigmaBlockLabels (promotion k f) a ↔ i ∈ sigmaBlockLabels f a)) ∧
    (i = 1 → (k ∈ sigmaBlockLabels (promotion k f) a ↔ 1 ∈ sigmaBlockLabels f a)) := by
  induction k, hk1 using Nat.le_induction generalizing i with
  | base =>
    rw [promotion_one, Equiv.Perm.one_apply]
    exact ⟨fun _ ↦ Iff.rfl, fun h1 h2 ↦ by omega, fun _ ↦ Iff.rfl⟩
  | succ m hm ih =>
    have hm_lt : m < Nat.card (Σ a, D a) := by omega
    rw [promotion_succ_of_one_le hm]
    change (_ → (i ∈ sigmaBlockLabels (benderKnuth m (promotion m f)) a ↔ _)) ∧
      (_ → _ → (i - 1 ∈ sigmaBlockLabels (benderKnuth m (promotion m f)) a ↔ _)) ∧
      (_ → (m + 1 ∈ sigmaBlockLabels (benderKnuth m (promotion m f)) a ↔ _))
    refine ⟨fun hgt ↦ ?_, fun h1 hle ↦ ?_, fun hi_eq ↦ ?_⟩
    · rw [mem_sigmaBlockLabels_benderKnuth hm hm_lt _ a hi1 hi2,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact (ih hi1 hi2 (by omega)).1 (by omega)
    · rw [mem_sigmaBlockLabels_benderKnuth hm hm_lt _ a (by omega) (by omega)]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub, Equiv.swap_apply_left]
        exact (ih hi1 hi2 (by omega)).1 (by omega)
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact (ih hi1 hi2 (by omega)).2.1 h1 (by omega)
    · rw [mem_sigmaBlockLabels_benderKnuth hm hm_lt _ a (by omega) hk2, Equiv.swap_apply_right]
      exact (ih hi1 hi2 (by omega)).2.2 hi_eq

/-- **Action of evacuation on ordered set partitions**: for `1 ≤ i ≤ Nat.card (Σ a, D a)` and
`1 ≤ k ≤ Nat.card (Σ a, D a)`, applying `evacuation (k - 1)` keeps labels `i > k` in the same
block and reflects labels `i ≤ k` to `k + 1 - i`. -/
theorem mem_sigmaBlockLabels_evacuation {i k : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Nat.card (Σ a, D a))
    (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.card (Σ a, D a))
    (f : LinearExtension (Σ a, D a)) (a : ι) :
    (k < i → (i ∈ sigmaBlockLabels (evacuation (k - 1) f) a ↔ i ∈ sigmaBlockLabels f a)) ∧
    (i ≤ k →
      (k + 1 - i ∈ sigmaBlockLabels (evacuation (k - 1) f) a ↔ i ∈ sigmaBlockLabels f a)) := by
  induction k, hk1 using Nat.le_induction generalizing i f with
  | base =>
    rw [Nat.sub_self, evacuation_zero, Equiv.Perm.one_apply]
    refine ⟨fun _ ↦ Iff.rfl, fun hle ↦ ?_⟩
    have hi_eq : i = 1 := by omega
    subst hi_eq; rfl
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hm1 : 1 ≤ m := hm
    have hsucc : m = (m - 1) + 1 := by omega
    rw [hsucc, evacuation_succ]
    have harg : m - 1 + 2 = m + 1 := by omega
    rw [harg]
    change (_ → (i ∈ sigmaBlockLabels (evacuation (m - 1) (promotion (m + 1) f)) a ↔ _)) ∧
      (_ → (m + 1 + 1 - i ∈ sigmaBlockLabels (evacuation (m - 1) (promotion (m + 1) f)) a ↔ _))
    have hprom := mem_sigmaBlockLabels_promotion hi1 hi2 (by omega : 1 ≤ m + 1) hk2 f a
    refine ⟨fun hgt ↦ ?_, fun hle ↦ ?_⟩
    · rw [(ih hi1 hi2 (by omega) (promotion (m + 1) f)).1 (by omega)]
      exact hprom.1 hgt
    · rcases eq_or_lt_of_le hi1 with rfl | h1lt
      · have hval : m + 1 + 1 - 1 = m + 1 := by omega
        rw [hval, (ih (by omega) hk2 (by omega) (promotion (m + 1) f)).1 (by omega)]
        exact hprom.2.2 rfl
      · have hval : m + 1 + 1 - i = m + 1 - (i - 1) := by omega
        rw [hval, (ih (i := i - 1) (by omega) (by omega) (by omega) (promotion (m + 1) f)).2
          (by omega)]
        exact hprom.2.1 h1lt hle

end SigmaPromotionEvacuation

end OrderedSetPartitions

/-! ### 4. Triple Ordinal Sums `(P ⊕ₗ D) ⊕ₗ Q` and Cactus-Compatibility -/

section TripleOrdinalSum

/-- Inclusion of the middle summand `D` into the triple ordinal sum `(P ⊕ₗ D) ⊕ₗ Q`. -/
def tripleMidInl {P D Q : Type*} (x : D) : (P ⊕ₗ D) ⊕ₗ Q :=
  toLex (Sum.inl (toLex (Sum.inr x)))

lemma tripleMidInl_def {P D Q : Type*} (x : D) :
    tripleMidInl (P := P) (Q := Q) x = toLex (Sum.inl (toLex (Sum.inr x))) := rfl

lemma tripleMidInl_injective {P D Q : Type*} :
    Function.Injective (tripleMidInl (P := P) (D := D) (Q := Q)) :=
  fun _ _ h ↦ Sum.inr.inj (toLex.injective (Sum.inl.inj (toLex.injective h)))

section InducedMid

open LinearExtension

variable {P D Q : Type*} [PartialOrder P] [PartialOrder D] [PartialOrder Q]
  [Finite P] [Finite D] [Finite Q]

/-- The induced restriction map $I : \mathcal{L}((P \oplus D) \oplus Q) \to \mathcal{L}(D)$
sending a linear extension `f` to its middle-summand linear extension `f.lexSumFst.lexSumSnd`. -/
noncomputable def inducedMidLE (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) : LinearExtension D :=
  f.lexSumFst.lexSumSnd

lemma inducedMidLE_def (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE f = f.lexSumFst.lexSumSnd := rfl

/-- The $1$-indexed label of `x : D` under `inducedMidLE f` equals
`f.label (tripleMidInl x) - Nat.card P`. -/
@[simp, grind =] lemma label_inducedMidLE (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) (x : D) :
    (inducedMidLE f).label x = f.label (tripleMidInl x) - Nat.card P := by
  rw [inducedMidLE_def, label_lexSumSnd, label_lexSumFst, tripleMidInl_def]

/-- Every middle-summand element `x : D` has label strictly greater than `Nat.card P`. -/
lemma lt_label_tripleMidInl (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) (x : D) :
    Nat.card P < f.label (tripleMidInl x) := by
  rw [tripleMidInl_def, ← label_lexSumFst]
  exact lt_label_toLex_inr f.lexSumFst x

/-- Every middle-summand element `x : D` has label at most `Nat.card P + Nat.card D`. -/
lemma label_tripleMidInl_le (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) (x : D) :
    f.label (tripleMidInl x) ≤ Nat.card P + Nat.card D := by
  have h := label_toLex_inl_le f (toLex (Sum.inr x))
  rwa [natCard_lexSum] at h

/-- Two linear extensions of `(P ⊕ₗ D) ⊕ₗ Q` assign identical labels to `D` if and only if they
have the same induced linear extension on `D`. -/
theorem forall_label_tripleMidInl_eq_iff (f g : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    (∀ x : D, f.label (tripleMidInl x) = g.label (tripleMidInl x)) ↔
      inducedMidLE f = inducedMidLE g := by
  constructor
  · intro h
    refine ext_label fun x ↦ ?_
    rw [label_inducedMidLE, label_inducedMidLE, h x]
  · intro h x
    have hl := congr_arg (fun k : LinearExtension D ↦ k.label x) h
    rw [label_inducedMidLE, label_inducedMidLE] at hl
    have hf := lt_label_tripleMidInl f x
    have hg := lt_label_tripleMidInl g x
    omega

/-- Canonical triple splitting equivalence
`LinearExtension ((P ⊕ₗ D) ⊕ₗ Q) ≃ LinearExtension P × LinearExtension D × LinearExtension Q`. -/
noncomputable def tripleLexSumEquiv :
    LinearExtension ((P ⊕ₗ D) ⊕ₗ Q) ≃
      LinearExtension P × LinearExtension D × LinearExtension Q :=
  lexSumEquiv.trans ((lexSumEquiv.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

@[simp, grind =] lemma tripleLexSumEquiv_fst (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    (tripleLexSumEquiv f).1 = f.lexSumFst.lexSumFst := rfl
@[simp, grind =] lemma tripleLexSumEquiv_mid (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    (tripleLexSumEquiv f).2.1 = inducedMidLE f := rfl
@[simp, grind =] lemma tripleLexSumEquiv_snd (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    (tripleLexSumEquiv f).2.2 = f.lexSumSnd := rfl
@[simp, grind =] lemma inducedMidLE_tripleLexSumEquiv_symm
    (t : LinearExtension P × LinearExtension D × LinearExtension Q) :
    inducedMidLE (tripleLexSumEquiv.symm t) = t.2.1 := by
  simpa only [tripleLexSumEquiv_mid] using
    congr_arg (fun u ↦ u.2.1) (tripleLexSumEquiv.apply_symm_apply t)

/-- For `i ≤ Nat.card P`, `benderKnuth i` fixes `inducedMidLE f`. -/
theorem inducedMidLE_benderKnuth_of_le {i : ℕ} (hi : i ≤ Nat.card P)
    (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (benderKnuth i f) = inducedMidLE f := by
  by_cases hPD : i < Nat.card (P ⊕ₗ D)
  · rw [inducedMidLE_def, lexSumFst_benderKnuth_of_lt hPD, lexSumSnd_benderKnuth_of_le hi]
    rfl
  · rw [inducedMidLE_def, lexSumFst_benderKnuth_of_ge (Nat.le_of_not_lt hPD)]; rfl

/-- For `Nat.card P + Nat.card D ≤ i`, `benderKnuth i` fixes `inducedMidLE f`. -/
theorem inducedMidLE_benderKnuth_of_ge {i : ℕ} (hi : Nat.card P + Nat.card D ≤ i)
    (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (benderKnuth i f) = inducedMidLE f := by
  rw [inducedMidLE_def, lexSumFst_benderKnuth_of_ge (by rw [natCard_lexSum]; exact hi)]; rfl

/-- For `Nat.card P < i < Nat.card P + Nat.card D`, `benderKnuth i` acts on `inducedMidLE f` as
`benderKnuth (i - Nat.card P)`. -/
theorem inducedMidLE_benderKnuth_of_mem {i : ℕ} (h1 : Nat.card P < i)
    (h2 : i < Nat.card P + Nat.card D) (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (benderKnuth i f) = benderKnuth (i - Nat.card P) (inducedMidLE f) := by
  rw [inducedMidLE_def, lexSumFst_benderKnuth_of_lt (by rw [natCard_lexSum]; exact h2),
    lexSumSnd_benderKnuth_of_gt h1]; rfl

/-- If `k - 1 ≤ Nat.card P`, then `evacuation (k - 1)` fixes `inducedMidLE f`. -/
theorem inducedMidLE_evacuation_of_le {k : ℕ} (hk : k - 1 ≤ Nat.card P)
    (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (evacuation (k - 1) f) = inducedMidLE f := by
  by_cases hlt : k - 1 < Nat.card (P ⊕ₗ D)
  · rw [inducedMidLE_def, lexSumFst_evacuation_of_lt hlt, lexSumSnd_evacuation_of_le hk]; rfl
  · rw [natCard_lexSum] at hlt
    have hD0 : Nat.card D = 0 := by omega
    have : Subsingleton (LinearExtension D) := ⟨fun a b ↦ ext_toEquiv fun u ↦ (hD0 ▸ u).elim0⟩
    exact Subsingleton.elim _ _

/-- If `Nat.card P < k - 1 < Nat.card P + Nat.card D`, then `evacuation (k - 1)` acts on
`inducedMidLE f` as `evacuation (k - 1 - Nat.card P)`. -/
theorem inducedMidLE_evacuation_of_lt {k : ℕ} (h1 : Nat.card P < k - 1)
    (h2 : k - 1 < Nat.card P + Nat.card D) (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (evacuation (k - 1) f) = evacuation (k - 1 - Nat.card P) (inducedMidLE f) := by
  rw [inducedMidLE_def, lexSumFst_evacuation_of_lt (by rw [natCard_lexSum]; exact h2),
    lexSumSnd_evacuation_of_gt h1]; rfl

private lemma lexSumSnd_promotion_pow {A B : Type*} [PartialOrder A] [PartialOrder B]
    [Finite A] [Finite B] (m r : ℕ) (hm : Nat.card A < m) (f : LinearExtension (A ⊕ₗ B)) :
    (((promotion m) ^ r) f).lexSumSnd = ((promotion (m - Nat.card A)) ^ r) f.lexSumSnd := by
  induction r with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_succ']
    change (promotion m (((promotion m) ^ d) f)).lexSumSnd =
      promotion (m - Nat.card A) (((promotion (m - Nat.card A)) ^ d) f.lexSumSnd)
    rw [lexSumSnd_promotion_of_gt hm, ih]

/-- If `Nat.card P + Nat.card D ≤ k - 1`, then `evacuation (k - 1)` acts on `inducedMidLE f` as
`(evacuation (Nat.card D - 1) * (promotion (Nat.card D)) ^ (k - Nat.card P - Nat.card D))`. -/
theorem inducedMidLE_evacuation_of_ge {k : ℕ} (hk : Nat.card P + Nat.card D ≤ k - 1)
    (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (evacuation (k - 1) f) =
      ((evacuation (Nat.card D - 1) * (promotion (Nat.card D)) ^ (k - Nat.card P - Nat.card D) :
        Equiv.Perm (LinearExtension D)) (inducedMidLE f)) := by
  rcases eq_zero_or_pos (Nat.card D) with hD0 | hDpos
  · have : Subsingleton (LinearExtension D) := ⟨fun a b ↦ ext_toEquiv fun u ↦ (hD0 ▸ u).elim0⟩
    exact Subsingleton.elim _ _
  · have hPDpos : 0 < Nat.card (P ⊕ₗ D) := by rw [natCard_lexSum]; omega
    have hge : Nat.card (P ⊕ₗ D) - 1 ≤ k - 1 := by rw [natCard_lexSum]; omega
    rw [inducedMidLE_def, lexSumFst_evacuation_of_ge hPDpos hge f]
    have hexp : k - 1 + 1 - Nat.card (P ⊕ₗ D) = k - Nat.card P - Nat.card D := by
      rw [natCard_lexSum]; omega
    rw [hexp]
    change (evacuation (Nat.card (P ⊕ₗ D) - 1)
      (((promotion (Nat.card (P ⊕ₗ D))) ^ (k - Nat.card P - Nat.card D)) f.lexSumFst)).lexSumSnd = _
    have hgt1 : Nat.card P < Nat.card (P ⊕ₗ D) - 1 ∨ Nat.card D = 1 := by
      rw [natCard_lexSum]; omega
    rcases hgt1 with hgt | hD1
    · rw [lexSumSnd_evacuation_of_gt hgt,
        lexSumSnd_promotion_pow _ _ (by rw [natCard_lexSum]; omega)]
      have hsub1 : Nat.card (P ⊕ₗ D) - 1 - Nat.card P = Nat.card D - 1 := by
        rw [natCard_lexSum]; omega
      have hsub2 : Nat.card (P ⊕ₗ D) - Nat.card P = Nat.card D := by rw [natCard_lexSum]; omega
      rw [hsub1, hsub2]; rfl
    · have hsub : Subsingleton (LinearExtension D) := by
        have h1 : Nat.card D ≤ 1 := by omega
        have : Subsingleton D := Finite.card_le_one_iff_subsingleton.mp h1
        exact inferInstance
      exact Subsingleton.elim _ _

/-- Action of `evacuation m` on `inducedMidLE f` always factors through an explicit permutation
`inducedMidEvacPerm m : Equiv.Perm (LinearExtension D)` depending only on `m`, `Nat.card P`, and
`Nat.card D`. -/
private noncomputable def inducedMidEvacPerm (m : ℕ) : Equiv.Perm (LinearExtension D) :=
  if m ≤ Nat.card P then 1
  else if m < Nat.card P + Nat.card D then evacuation (m - Nat.card P)
  else evacuation (Nat.card D - 1) * (promotion (Nat.card D)) ^ (m + 1 - Nat.card P - Nat.card D)

private lemma inducedMidLE_evacuation_eq_perm (m : ℕ) (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (evacuation m f) = inducedMidEvacPerm (P := P) m (inducedMidLE f) := by
  dsimp only [inducedMidEvacPerm]
  split_ifs with h1 h2
  · rw [Equiv.Perm.one_apply]
    simpa only [Nat.add_sub_cancel] using inducedMidLE_evacuation_of_le (k := m + 1) (by omega) f
  · simpa only [Nat.add_sub_cancel] using
      inducedMidLE_evacuation_of_lt (k := m + 1) (by omega) (by omega) f
  · simpa only [Nat.add_sub_cancel] using inducedMidLE_evacuation_of_ge (k := m + 1) (by omega) f

private lemma inducedMidEvacPerm_mul_self (m : ℕ) :
    inducedMidEvacPerm (P := P) (D := D) m * inducedMidEvacPerm (P := P) (D := D) m = 1 := by
  ext g u
  obtain ⟨fP⟩ := (inferInstance : Nonempty (LinearExtension P))
  let f : LinearExtension ((P ⊕ₗ D) ⊕ₗ PUnit.{1}) :=
    tripleLexSumEquiv.symm (fP, g, default)
  have hmid : inducedMidLE f = g := inducedMidLE_tripleLexSumEquiv_symm (fP, g, default)
  have hsq : inducedMidLE (evacuation m (evacuation m f)) = inducedMidLE f := by
    rw [evacuation_apply_apply]
  rw [inducedMidLE_evacuation_eq_perm, inducedMidLE_evacuation_eq_perm, hmid] at hsq
  exact congr_arg (fun h : LinearExtension D ↦ h.toEquiv u) hsq

private lemma inducedMidLE_intervalEvacuation_eq_perm (j k : ℕ)
    (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (intervalEvacuation j k f) =
      ((inducedMidEvacPerm (P := P) (D := D) (k - 1) *
        inducedMidEvacPerm (P := P) (D := D) (k - j) *
        inducedMidEvacPerm (P := P) (D := D) (k - 1)) : Equiv.Perm (LinearExtension D))
        (inducedMidLE f) := by
  change inducedMidLE (evacuation (k - 1) (evacuation (k - j) (evacuation (k - 1) f))) = _
  rw [inducedMidLE_evacuation_eq_perm, inducedMidLE_evacuation_eq_perm,
    inducedMidLE_evacuation_eq_perm]
  rfl

private lemma inducedMidLE_benderKnuth_eq_perm (i : ℕ) (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE (benderKnuth i f) =
      (if Nat.card P < i ∧ i < Nat.card P + Nat.card D then benderKnuth (i - Nat.card P) else 1)
        (inducedMidLE f) := by
  split_ifs with h
  · exact inducedMidLE_benderKnuth_of_mem h.1 h.2 f
  · rw [Equiv.Perm.one_apply]
    rcases le_or_gt i (Nat.card P) with hle | hgt
    · exact inducedMidLE_benderKnuth_of_le hle f
    · exact inducedMidLE_benderKnuth_of_ge (by omega) f

/-- If `i ≤ Nat.card P` or `k - j ≤ Nat.card P`, then
`(benderKnuth i * intervalEvacuation j k) ^ 2` fixes `inducedMidLE f` (and therefore fixes every
label in the middle summand `D`). -/
theorem inducedMidLE_cactusSq_of_le_or_sub_le {i j k : ℕ}
    (h : i ≤ Nat.card P ∨ k - j ≤ Nat.card P)
    (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    inducedMidLE ((((benderKnuth i * intervalEvacuation j k) ^ 2 :
      Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)) = inducedMidLE f := by
  have hsq_apply : ∀ (σ τ : Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))),
      (((σ * τ) ^ 2 : Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f) = σ (τ (σ (τ f))) :=
    fun σ τ ↦ by rw [sq]; rfl
  rw [hsq_apply]
  rcases h with hi | hkj
  · rw [inducedMidLE_benderKnuth_of_le hi, inducedMidLE_intervalEvacuation_eq_perm,
      inducedMidLE_benderKnuth_of_le hi, inducedMidLE_intervalEvacuation_eq_perm]
    set σ : Equiv.Perm (LinearExtension D) :=
      inducedMidEvacPerm (P := P) (D := D) (k - 1) *
        inducedMidEvacPerm (P := P) (D := D) (k - j) *
        inducedMidEvacPerm (P := P) (D := D) (k - 1)
    have hσ2 : σ * σ = 1 := by
      have h1 := inducedMidEvacPerm_mul_self (P := P) (D := D) (k - 1)
      have h2 := inducedMidEvacPerm_mul_self (P := P) (D := D) (k - j)
      calc σ * σ
          = inducedMidEvacPerm (P := P) (k - 1) * inducedMidEvacPerm (P := P) (k - j) *
              (inducedMidEvacPerm (P := P) (k - 1) * inducedMidEvacPerm (P := P) (k - 1)) *
              inducedMidEvacPerm (P := P) (k - j) * inducedMidEvacPerm (P := P) (k - 1) := by
              dsimp only [σ]; group
        _ = inducedMidEvacPerm (P := P) (k - 1) *
              (inducedMidEvacPerm (P := P) (k - j) * inducedMidEvacPerm (P := P) (k - j)) *
              inducedMidEvacPerm (P := P) (k - 1) := by rw [h1]; group
        _ = 1 := by rw [h2, mul_one, h1]
    exact congr_arg (fun τ : Equiv.Perm (LinearExtension D) ↦ τ (inducedMidLE f)) hσ2
  · have hq : ∀ g : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q),
        inducedMidLE (intervalEvacuation j k g) = inducedMidLE g := fun g ↦ by
      rw [inducedMidLE_intervalEvacuation_eq_perm]
      have hmid_one : inducedMidEvacPerm (P := P) (D := D) (k - j) = 1 := by
        dsimp only [inducedMidEvacPerm]; exact ite_eq_left hkj
      rw [hmid_one, mul_one, inducedMidEvacPerm_mul_self]; rfl
    rw [inducedMidLE_benderKnuth_eq_perm, hq, inducedMidLE_benderKnuth_eq_perm, hq]
    split_ifs with hrange
    · exact benderKnuth_apply_apply _ _
    · rfl

end InducedMid

/-! ### 5. Cactus-Compatibility and Universe Transport -/

section CactusCompatible

/-- A triple `(p, n, q)` is *cactus-compatible* if for every finite poset `P` of size `p`,
every poset `D` in $\mathfrak{D}_n$, every finite poset `Q` of size `q`, every linear extension `f`
of `(P ⊕ₗ D) ⊕ₗ Q`, and all `1 ≤ i`, `i + 1 < j < k ≤ p + n + q`, the cactus element
`(t_i * q_{j,k}) ^ 2` fixes the $1$-indexed labels of all elements in `D`. -/
def IsCactusCompatible (p n q : ℕ) : Prop :=
  ∀ (P D Q : Type) [PartialOrder P] [PartialOrder D] [PartialOrder Q]
    [Finite P] [Finite D] [Finite Q],
    Nat.card P = p → IsDisjointChainUnion n D → Nat.card Q = q →
    ∀ (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) ⦃i j k : ℕ⦄,
      1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
      ∀ x : D,
        ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
          LinearExtension.intervalEvacuation j k) ^ 2 :
            Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
          f.label (tripleMidInl x)

lemma isCactusCompatible_def (p n q : ℕ) :
    IsCactusCompatible p n q =
      (∀ (P D Q : Type) [PartialOrder P] [PartialOrder D] [PartialOrder Q]
        [Finite P] [Finite D] [Finite Q],
        Nat.card P = p → IsDisjointChainUnion n D → Nat.card Q = q →
        ∀ (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) ⦃i j k : ℕ⦄,
          1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
          ∀ x : D,
            ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
              LinearExtension.intervalEvacuation j k) ^ 2 :
                Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
              f.label (tripleMidInl x)) := rfl

/-- Characterization of `IsCactusCompatible p n q` via the induced restriction map
`inducedMidLE`. -/
theorem isCactusCompatible_iff_inducedMidLE {p n q : ℕ} :
    IsCactusCompatible p n q ↔
      ∀ (P D Q : Type) [PartialOrder P] [PartialOrder D] [PartialOrder Q]
        [Finite P] [Finite D] [Finite Q],
        Nat.card P = p → IsDisjointChainUnion n D → Nat.card Q = q →
        ∀ (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) ⦃i j k : ℕ⦄,
          1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
          inducedMidLE
            ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
              LinearExtension.intervalEvacuation j k) ^ 2 :
                Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)) =
            inducedMidLE f := by
  refine ⟨fun h P D Q _ _ _ _ _ _ hP hD hQ f i j k hi hij hjk hk ↦
      (forall_label_tripleMidInl_eq_iff _ f).mp (h P D Q hP hD hQ f hi hij hjk hk),
    fun h P D Q _ _ _ _ _ _ hP hD hQ f i j k hi hij hjk hk ↦
      (forall_label_tripleMidInl_eq_iff _ f).mpr (h P D Q hP hD hQ f hi hij hjk hk)⟩

private def type0Carrier (A : Type*) : Type := Fin (Nat.card A)

private noncomputable def type0Equiv (A : Type*) [Finite A] : A ≃ type0Carrier A :=
  let _ : Fintype A := Fintype.ofFinite A
  (Fintype.equivFin A).trans (finCongr Nat.card_eq_fintype_card.symm)

@[instance_reducible]
private noncomputable def type0PartialOrder (A : Type*) [PartialOrder A] [Finite A] :
    PartialOrder (type0Carrier A) :=
  PartialOrder.lift (type0Equiv A).symm (type0Equiv A).symm.injective

private noncomputable def type0OrderIso (A : Type*) [PartialOrder A] [Finite A] :
    let _ := type0PartialOrder A
    A ≃o type0Carrier A :=
  let _ := type0PartialOrder A
  { toEquiv := type0Equiv A
    map_rel_iff' := fun {a b} ↦ by
      change (type0Equiv A).symm (type0Equiv A a) ≤ (type0Equiv A).symm (type0Equiv A b) ↔ a ≤ b
      simp }

private def sumLexCongr {A A' B B' : Type*} [PartialOrder A] [PartialOrder A']
    [PartialOrder B] [PartialOrder B'] (eA : A ≃o A') (eB : B ≃o B') :
    A ⊕ₗ B ≃o A' ⊕ₗ B' where
  toEquiv := toLex.symm.trans ((Equiv.sumCongr eA.toEquiv eB.toEquiv).trans toLex)
  map_rel_iff' := by
    intro x y
    obtain ⟨a₁ | b₁, rfl⟩ := toLex.surjective x <;>
      obtain ⟨a₂ | b₂, rfl⟩ := toLex.surjective y <;>
      simp

/-- Universe-polymorphic form of `IsCactusCompatible`: if `(p, n, q)` is cactus-compatible, then
`(t_i * q_{j,k}) ^ 2` fixes the labels of all elements in `D` for finite posets `P`, `D`, `Q` in
arbitrary universes. -/
theorem IsCactusCompatible.fixes_labels_univ {p n q : ℕ} (h : IsCactusCompatible p n q)
    {P : Type*} {D : Type*} {Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    (hP : Nat.card P = p) (hD : IsDisjointChainUnion n D) (hQ : Nat.card Q = q)
    (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) {i j k : ℕ}
    (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hk : k ≤ p + n + q) (x : D) :
    ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
      LinearExtension.intervalEvacuation j k) ^ 2 :
        Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
      f.label (tripleMidInl x) := by
  let _ : PartialOrder (type0Carrier P) := type0PartialOrder P
  let _ : PartialOrder (type0Carrier D) := type0PartialOrder D
  let _ : PartialOrder (type0Carrier Q) := type0PartialOrder Q
  have _ : Finite (type0Carrier P) := inferInstanceAs (Finite (Fin (Nat.card P)))
  have _ : Finite (type0Carrier D) := inferInstanceAs (Finite (Fin (Nat.card D)))
  have _ : Finite (type0Carrier Q) := inferInstanceAs (Finite (Fin (Nat.card Q)))
  let eP : P ≃o type0Carrier P := type0OrderIso P
  let eD : D ≃o type0Carrier D := type0OrderIso D
  let eQ : Q ≃o type0Carrier Q := type0OrderIso Q
  let eR : (P ⊕ₗ D) ⊕ₗ Q ≃o (type0Carrier P ⊕ₗ type0Carrier D) ⊕ₗ type0Carrier Q :=
    sumLexCongr (sumLexCongr eP eD) eQ
  have hP0 : Nat.card (type0Carrier P) = p := (Nat.card_congr eP.symm.toEquiv).trans hP
  have hD0 : IsDisjointChainUnion n (type0Carrier D) :=
    (isDisjointChainUnion_iff_of_orderIso eD).mp hD
  have hQ0 : Nat.card (type0Carrier Q) = q := (Nat.card_congr eQ.symm.toEquiv).trans hQ
  have hfix := h (type0Carrier P) (type0Carrier D) (type0Carrier Q) hP0 hD0 hQ0
    (eR.linearExtensionCongr f) hi hij hjk hk (eD x)
  have heR_mid : eR (tripleMidInl x) = tripleMidInl (eD x) := rfl
  have hcong : eR.linearExtensionCongr
      ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
        LinearExtension.intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)) =
      (((LinearExtension.benderKnuth
          (P := (type0Carrier P ⊕ₗ type0Carrier D) ⊕ₗ type0Carrier Q) i *
        LinearExtension.intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension ((type0Carrier P ⊕ₗ type0Carrier D) ⊕ₗ type0Carrier Q)))
        (eR.linearExtensionCongr f)) := by
    have hsq1 : (((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
        LinearExtension.intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f) =
        LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
          (LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k f))) := by
      rw [sq]; rfl
    have hsq2 : (((LinearExtension.benderKnuth
          (P := (type0Carrier P ⊕ₗ type0Carrier D) ⊕ₗ type0Carrier Q) i *
        LinearExtension.intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension ((type0Carrier P ⊕ₗ type0Carrier D) ⊕ₗ type0Carrier Q)))
        (eR.linearExtensionCongr f)) =
        LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
          (LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
            (eR.linearExtensionCongr f)))) := by
      rw [sq]; rfl
    rw [hsq1, hsq2]
    simp only [LinearExtension.linearExtensionCongr_benderKnuth,
      LinearExtension.linearExtensionCongr_intervalEvacuation]
  rw [← eR.linearExtensionCongr_label_apply _ (tripleMidInl x),
    ← eR.linearExtensionCongr_label_apply f (tripleMidInl x), heR_mid, hcong]
  exact hfix

end CactusCompatible

end TripleOrdinalSum

end Papers.arxiv_2308_07240
