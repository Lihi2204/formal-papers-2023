module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Srivastava, Dhara Thakkar, "The
   Frobenius Problem for the Proth Numbers", arXiv:2311.12462, https://arxiv.org/abs/2311.12462v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12462.ProthSemigroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Apéry Set of `P_{2^r + 1}(n)`: Tuple Upper Bound and Forbidden Layers

This module formalizes the first half of Section 3 (excluding the exchange relations already
formalized in `Papers.arxiv_2311_12462.ProthSemigroup`) of Srivastava and Thakkar's paper
*"The Frobenius Problem for the Proth Numbers"* (`arXiv:2311.12462`), under standard Lean axioms.

It introduces the tuple set `P(r, n)` (`aperyTupleSet (n + r)`), proves its cardinality formula
`2 ^ (n + r + 1) - 1`, proves injectivity of the weighted generator sum `aperyTupleSum` on
`aperyTupleSet m` whenever `m + 1 < k * 2 ^ (n + 1)` (in particular for `k = 2 ^ r + 1` and
`m = n + r`), proves that every element of `Ap(P_{2^r+1}(n), s_0)` is represented by a tuple in
`aperyTupleSet (n + r)`, proves strictness of this inclusion, and defines the forbidden layers
`E_l`, `F_1`, `F_2`, the literal paper set `F`, and the repaired set `aperyForbidden n r` valid
for all `1 ≤ r` (the disjointness, cardinality, and exact Apéry-set characterization follow in
`Papers.arxiv_2311_12462.AperyCharacterization`).

## Main declarations

- `Papers.arxiv_2311_12462.aperyTuplePred`, `Papers.arxiv_2311_12462.aperyTupleSet`,
  `Papers.arxiv_2311_12462.aperyTupleFinset`, `Papers.arxiv_2311_12462.aperyTupleSum`:
  the Apéry tuple predicate, set, finite set, and generator-weighted sum.
- `Papers.arxiv_2311_12462.aperyTupleSet_ncard`,
  `Papers.arxiv_2311_12462.injOn_aperyTupleSum_proth`,
  `Papers.arxiv_2311_12462.ncard_image_aperyTupleSum`: cardinality `2 ^ (m + 1) - 1` and
  injectivity of `aperyTupleSum`.
- `Papers.arxiv_2311_12462.mem_aperySet_prothSemigroup_imp_exists_aperyTuple`,
  `Papers.arxiv_2311_12462.aperySet_prothSemigroup_ne_image`: upper bound on
  `Ap(P_{2^r+1}(n), s_0)` and strictness of the inclusion for `2 ≤ n`, `1 ≤ r`.
- `Papers.arxiv_2311_12462.exclAperySet`, `Papers.arxiv_2311_12462.aperyLayerE`,
  `Papers.arxiv_2311_12462.aperyForbiddenF1`, `Papers.arxiv_2311_12462.aperyForbiddenF2`,
  `Papers.arxiv_2311_12462.aperyForbiddenPaper`, `Papers.arxiv_2311_12462.aperyForbidden`:
  the three excluded elements, layers `E_l`, `F_1`, `F_2`, the literal paper set `F`, and the
  repaired set valid for all `1 ≤ r`.
- `Papers.arxiv_2311_12462.exclAperySet_subset_aperyLayerE_zero`,
  `Papers.arxiv_2311_12462.exclAperySet_ncard`,
  `Papers.arxiv_2311_12462.aperyForbidden_eq_aperyForbiddenPaper_sdiff`,
  `Papers.arxiv_2311_12462.aperyForbiddenPaper_eq_aperyForbidden`,
  `Papers.arxiv_2311_12462.aperyForbidden_subset_image`: layer containment, cardinality `3`,
  and comparison between `aperyForbiddenPaper` and `aperyForbidden`.

## Source correspondence

Specification file: `TheFrobeniusProblemForTheProthNumbers.tex`.

- Section 3:
  - Definition of `P(r, n)` and `\label{card-P}`: `aperyTuplePred`, `aperyTupleSet`,
    `aperyTupleFinset`, `aperyTupleSet_ncard`.
  - `\label{AP}`: `mem_aperySet_prothSemigroup_imp_exists_aperyTuple`,
    `aperySet_prothSemigroup_subset_image`.
  - Remark following `\label{AP}`: `aperySet_prothSemigroup_ne_image`.
  - Definitions of `F_1`, `F_2`, `E_l`, `F`: `exclAperySet`, `aperyLayerE`,
    `aperyForbiddenF1`, `aperyForbiddenF2`, `aperyForbiddenPaper`, `aperyForbidden`, together with
    `aperyForbidden_eq_aperyForbiddenPaper_sdiff` and `aperyForbiddenPaper_eq_aperyForbidden`.

## Formalization Notes

At `r = 1`, the literal index range `0 ≤ l ≤ r - 2` in `F_2` is empty, while `F_1 = E_0` still
contains the three excluded elements `exclAperySet n 1`, so `aperyForbiddenPaper n 1` differs from
`aperyForbidden n 1`; the full `r = 1` disproofs and Apéry-set characterization appear in
`Papers.arxiv_2311_12462.AperyCharacterization`.
-/

public section

namespace Papers.arxiv_2311_12462

section AperyTupleSet

/-- Predicate defining valid Apéry-set coefficient tuples of length `m`: every entry lies in
`{0, 1, 2}`, and whenever an entry `a j` equals `2`, every strictly earlier entry `a i` (`i < j`)
equals `0`. -/
@[expose] def aperyTuplePred (m : ℕ) (a : Fin m → ℕ) : Prop :=
  (∀ i, a i ≤ 2) ∧ ∀ i j : Fin m, i < j → a j = 2 → a i = 0

/-- Characterization of `aperyTuplePred`. -/
theorem aperyTuplePred_iff (m : ℕ) (a : Fin m → ℕ) :
    aperyTuplePred m a ↔ (∀ i, a i ≤ 2) ∧ ∀ i j : Fin m, i < j → a j = 2 → a i = 0 :=
  Iff.rfl

/-- The set `P(r, n)` (at `m = n + r`) of valid Apéry coefficient tuples `Fin m → ℕ`. -/
@[expose] def aperyTupleSet (m : ℕ) : Set (Fin m → ℕ) :=
  {a | aperyTuplePred m a}

/-- Definitional unfolding of `aperyTupleSet`. -/
theorem aperyTupleSet_def (m : ℕ) : aperyTupleSet m = {a | aperyTuplePred m a} := rfl

/-- Membership characterization for `aperyTupleSet`. -/
@[simp, grind =]
theorem mem_aperyTupleSet_iff {m : ℕ} {a : Fin m → ℕ} :
    a ∈ aperyTupleSet m ↔ aperyTuplePred m a :=
  Iff.rfl

/-- Decidability of `aperyTuplePred m`. -/
instance instDecidablePredAperyTuplePred (m : ℕ) : DecidablePred (aperyTuplePred m) := fun a ↦
  decidable_of_iff
    ((∀ i : Fin m, a i ≤ 2) ∧ ∀ i j : Fin m, i < j → a j = 2 → a i = 0)
    (aperyTuplePred_iff m a).symm

/-- Finite-set version of `aperyTupleSet m`. -/
@[expose] def aperyTupleFinset (m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ ({0, 1, 2} : Finset ℕ)).filter (aperyTuplePred m)

/-- Definitional unfolding of `aperyTupleFinset`. -/
theorem aperyTupleFinset_def (m : ℕ) :
    aperyTupleFinset m =
      (Fintype.piFinset fun _ : Fin m ↦ ({0, 1, 2} : Finset ℕ)).filter (aperyTuplePred m) :=
  rfl

/-- Membership characterization for `aperyTupleFinset`. -/
@[simp, grind =]
theorem mem_aperyTupleFinset_iff {m : ℕ} {a : Fin m → ℕ} :
    a ∈ aperyTupleFinset m ↔ a ∈ aperyTupleSet m := by
  rw [aperyTupleFinset_def, Finset.mem_filter, Fintype.mem_piFinset, mem_aperyTupleSet_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hi := h.1 i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Coercion of `aperyTupleFinset m` to `Set` equals `aperyTupleSet m`. -/
@[simp]
theorem coe_aperyTupleFinset (m : ℕ) :
    (aperyTupleFinset m : Set (Fin m → ℕ)) = aperyTupleSet m := by
  ext a
  simp

/-- `aperyTupleSet m` is finite for every `m : ℕ`. -/
theorem finite_aperyTupleSet (m : ℕ) : (aperyTupleSet m).Finite := by
  rw [← coe_aperyTupleFinset]
  exact Finset.finite_toSet _

/-- Generator-weighted sum `∑ i, a_i * s_{i+1}` associated to a tuple `a : Fin m → ℕ`. -/
@[expose] def aperyTupleSum (k n m : ℕ) (a : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, a i * prothGen k n (i.1 + 1)

/-- Definitional unfolding of `aperyTupleSum`. -/
theorem aperyTupleSum_def (k n m : ℕ) (a : Fin m → ℕ) :
    aperyTupleSum k n m a = ∑ i : Fin m, a i * prothGen k n (i.1 + 1) := rfl

private def finConsNat {m : ℕ} (c : ℕ) (t : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cons (α := fun _ ↦ ℕ) c t

private lemma finConsNat_zero {m : ℕ} (c : ℕ) (t : Fin m → ℕ) : finConsNat c t 0 = c := by
  simp [finConsNat]

private lemma finConsNat_succ {m : ℕ} (c : ℕ) (t : Fin m → ℕ) (i : Fin m) :
    finConsNat c t i.succ = t i := by
  simp [finConsNat]

private lemma finConsNat_self_tail {m : ℕ} (a : Fin (m + 1) → ℕ) :
    finConsNat (a 0) (Fin.tail a) = a := by
  ext i
  cases i using Fin.cases with
  | zero => simp [finConsNat_zero]
  | succ i' => simp [finConsNat_succ, Fin.tail]

private lemma finConsNat_inj {m c : ℕ} :
    Function.Injective (finConsNat c : (Fin m → ℕ) → Fin (m + 1) → ℕ) := by
  intro t₁ t₂ h
  ext i
  have hi := congrFun h i.succ
  simpa [finConsNat_succ] using hi

private lemma aperyTuplePred_cons_zero {m : ℕ} {t : Fin m → ℕ} :
    aperyTuplePred (m + 1) (finConsNat 0 t) ↔ aperyTuplePred m t := by
  refine ⟨fun ⟨hle, htwo⟩ ↦ ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩,
      fun ⟨hle, htwo⟩ ↦ ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩⟩
  · simpa [finConsNat_succ] using hle i.succ
  · simpa [finConsNat_succ] using
      htwo i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (by simpa [finConsNat_succ] using hj)
  · cases i using Fin.cases with
    | zero => simp [finConsNat_zero]
    | succ i' => simpa [finConsNat_succ] using hle i'
  · cases i using Fin.cases with
    | zero => simp [finConsNat_zero]
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j' =>
        simp only [finConsNat_succ] at hj ⊢
        exact htwo i' j' (Fin.succ_lt_succ_iff.mp hij) hj

private lemma aperyTuplePred_cons_pos {m c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) {t : Fin m → ℕ} :
    aperyTuplePred (m + 1) (finConsNat c t) ↔ ∀ i, t i ≤ 1 := by
  constructor
  · rintro ⟨hle, htwo⟩ i
    have hi2 : t i ≤ 2 := by simpa [finConsNat_succ] using hle i.succ
    have hne2 : t i ≠ 2 := by
      intro heq
      have h0 : finConsNat c t 0 = 0 :=
        htwo 0 i.succ (Fin.succ_pos i) (by simpa [finConsNat_succ] using heq)
      rw [finConsNat_zero] at h0
      omega
    omega
  · intro ht
    refine ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩
    · cases i using Fin.cases with
      | zero => simpa [finConsNat_zero] using hc2
      | succ i' =>
        simp only [finConsNat_succ]
        exact le_trans (ht i') (by decide)
    · cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j' =>
        simp only [finConsNat_succ] at hj
        have := ht j'
        omega

private lemma tail_mem_of_aperyTuplePred_zero {m : ℕ} {a : Fin (m + 1) → ℕ}
    (ha : aperyTuplePred (m + 1) a) (ha0 : a 0 = 0) : aperyTuplePred m (Fin.tail a) := by
  apply aperyTuplePred_cons_zero.mp
  rw [← ha0, finConsNat_self_tail]
  exact ha

private lemma tail_le_one_of_aperyTuplePred_pos {m : ℕ} {a : Fin (m + 1) → ℕ}
    (ha : aperyTuplePred (m + 1) a) (ha0 : 0 < a 0) : ∀ i : Fin m, Fin.tail a i ≤ 1 := by
  have ha2 : a 0 ≤ 2 := ha.1 0
  have heq := finConsNat_self_tail a
  exact (aperyTuplePred_cons_pos ha0 ha2).mp (heq ▸ ha)

private lemma aperyTupleFinset_succ (m : ℕ) :
    aperyTupleFinset (m + 1) =
      (aperyTupleFinset m).image (finConsNat 0) ∪
        ((Fintype.piFinset fun _ : Fin m ↦ ({0, 1} : Finset ℕ)).image (finConsNat 1) ∪
          (Fintype.piFinset fun _ : Fin m ↦ ({0, 1} : Finset ℕ)).image (finConsNat 2)) := by
  ext a
  simp only [Finset.mem_union, Finset.mem_image, mem_aperyTupleFinset_iff, mem_aperyTupleSet_iff,
    Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ha
    have ha0 : a 0 ≤ 2 := ha.1 0
    interval_cases h0 : a 0
    · left
      refine ⟨Fin.tail a, tail_mem_of_aperyTuplePred_zero ha h0, ?_⟩
      simpa [h0] using finConsNat_self_tail a
    · right; left
      refine ⟨Fin.tail a, fun i ↦ ?_, ?_⟩
      · have := tail_le_one_of_aperyTuplePred_pos ha (by omega) i
        omega
      · simpa [h0] using finConsNat_self_tail a
    · right; right
      refine ⟨Fin.tail a, fun i ↦ ?_, ?_⟩
      · have := tail_le_one_of_aperyTuplePred_pos ha (by omega) i
        omega
      · simpa [h0] using finConsNat_self_tail a
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact aperyTuplePred_cons_zero.mpr ht
    · refine (aperyTuplePred_cons_pos (c := 1) le_rfl (by decide)).mpr fun i ↦ ?_
      rcases ht i with h | h <;> omega
    · refine (aperyTuplePred_cons_pos (c := 2) (by decide) le_rfl).mpr fun i ↦ ?_
      rcases ht i with h | h <;> omega

/-- Cardinality of `aperyTupleFinset m` equals `2 ^ (m + 1) - 1`. -/
theorem aperyTupleFinset_card (m : ℕ) : (aperyTupleFinset m).card = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero =>
    have huniq : aperyTupleFinset 0 = {Fin.elim0} := by
      ext a
      simp only [Finset.mem_singleton, mem_aperyTupleFinset_iff, mem_aperyTupleSet_iff]
      refine ⟨fun _ ↦ Subsingleton.elim a Fin.elim0, fun h ↦ ?_⟩
      subst h
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    rw [huniq, Finset.card_singleton]
    decide
  | succ m ih =>
    rw [aperyTupleFinset_succ]
    have hdisj1 :
        Disjoint ((aperyTupleFinset m).image (finConsNat 0))
          ((Fintype.piFinset fun _ : Fin m ↦ ({0, 1} : Finset ℕ)).image (finConsNat 1) ∪
            (Fintype.piFinset fun _ : Fin m ↦ ({0, 1} : Finset ℕ)).image (finConsNat 2)) := by
      rw [Finset.disjoint_left]
      rintro a ha hb
      rcases Finset.mem_image.mp ha with ⟨t, _, rfl⟩
      rcases Finset.mem_union.mp hb with hb | hb
      · rcases Finset.mem_image.mp hb with ⟨t', _, h⟩
        have := congrFun h 0
        simp [finConsNat_zero] at this
      · rcases Finset.mem_image.mp hb with ⟨t', _, h⟩
        have := congrFun h 0
        simp [finConsNat_zero] at this
    have hdisj2 :
        Disjoint
          ((Fintype.piFinset fun _ : Fin m ↦ ({0, 1} : Finset ℕ)).image (finConsNat 1))
          ((Fintype.piFinset fun _ : Fin m ↦ ({0, 1} : Finset ℕ)).image (finConsNat 2)) := by
      rw [Finset.disjoint_left]
      rintro a ha hb
      rcases Finset.mem_image.mp ha with ⟨t, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨t', _, h⟩
      have := congrFun h 0
      simp [finConsNat_zero] at this
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_image_of_injective _ finConsNat_inj,
      Finset.card_image_of_injective _ finConsNat_inj,
      Finset.card_image_of_injective _ finConsNat_inj,
      ih, Fintype.card_piFinset]
    have h2 : (∏ _ : Fin m, ({0, 1} : Finset ℕ).card) = 2 ^ m := by
      simp
    rw [h2]
    have hpow_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ m + 2 ^ m := by ring
    omega

/-- Cardinality of `aperyTupleSet m` equals `2 ^ (m + 1) - 1`. -/
theorem aperyTupleSet_ncard (m : ℕ) : (aperyTupleSet m).ncard = 2 ^ (m + 1) - 1 := by
  rw [← coe_aperyTupleFinset, Set.ncard_coe_finset, aperyTupleFinset_card]

/-- Algebraic expansion of `aperyTupleSum k n m a` modulo `k * 2 ^ (n + 1)`. -/
theorem aperyTupleSum_eq_mul_add_sum (k n m : ℕ) (a : Fin m → ℕ) :
    aperyTupleSum k n m a =
      k * 2 ^ (n + 1) * (∑ i : Fin m, a i * 2 ^ i.1) + ∑ i : Fin m, a i := by
  rw [aperyTupleSum_def]
  have hterm : ∀ i : Fin m,
      a i * prothGen k n (i.1 + 1) = k * 2 ^ (n + 1) * (a i * 2 ^ i.1) + a i := by
    intro i
    rw [prothGen_def, show n + (i.1 + 1) = (n + 1) + i.1 by ring, pow_add]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]

/-- Every tuple `a ∈ aperyTupleSet m` has entry sum at most `m + 1`. -/
theorem sum_le_of_mem_aperyTupleSet {m : ℕ} {a : Fin m → ℕ} (ha : a ∈ aperyTupleSet m) :
    ∑ i : Fin m, a i ≤ m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    rw [mem_aperyTupleSet_iff] at ha
    have ha0 : a 0 ≤ 2 := ha.1 0
    rcases Nat.eq_zero_or_pos (a 0) with h0 | hpos
    · have hih := ih (tail_mem_of_aperyTuplePred_zero ha h0)
      simp only [Fin.tail] at hih
      omega
    · have htail_le := tail_le_one_of_aperyTuplePred_pos ha hpos
      have hsum : ∑ i : Fin m, a i.succ ≤ m := by
        calc
          ∑ i : Fin m, a i.succ ≤ ∑ _ : Fin m, 1 :=
            Finset.sum_le_sum fun i _ ↦ htail_le i
          _ = m := by simp
      omega

private lemma injOn_pow2_binary (m : ℕ) :
    Set.InjOn (fun a : Fin m → ℕ ↦ ∑ i : Fin m, a i * 2 ^ i.1) {a | ∀ i, a i ≤ 1} := by
  induction m with
  | zero =>
    intro a _ b _ _
    exact Subsingleton.elim a b
  | succ m ih =>
    intro a ha b hb heq
    dsimp only at heq
    have ha_sum : ∑ i : Fin (m + 1), a i * 2 ^ i.1 =
        a 0 + 2 * ∑ i : Fin m, a i.succ * 2 ^ i.1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', mul_left_comm,
        Finset.mul_sum]
    have hb_sum : ∑ i : Fin (m + 1), b i * 2 ^ i.1 =
        b 0 + 2 * ∑ i : Fin m, b i.succ * 2 ^ i.1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', mul_left_comm,
        Finset.mul_sum]
    rw [ha_sum, hb_sum] at heq
    have ha0 : a 0 ≤ 1 := ha 0
    have hb0 : b 0 ≤ 1 := hb 0
    have h0 : a 0 = b 0 := by omega
    have htail : Fin.tail a = Fin.tail b :=
      ih (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) (by dsimp only; simp only [Fin.tail]; omega)
    ext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i' => exact congrFun htail i'

private lemma sum_coeff_le_of_pow2_eq_add_one (m : ℕ) :
    ∀ {u v : Fin m → ℕ}, u ∈ aperyTupleSet m → (∀ i, v i ≤ 1) →
      (∑ i : Fin m, u i * 2 ^ i.1) = 1 + ∑ i : Fin m, v i * 2 ^ i.1 →
      ∑ i : Fin m, u i ≤ 1 + ∑ i : Fin m, v i := by
  induction m with
  | zero =>
    intro u v _ _ heq
    simp at heq
  | succ m ih =>
    intro u v hu hv heq
    have hu_sum : ∑ i : Fin (m + 1), u i * 2 ^ i.1 =
        u 0 + 2 * ∑ i : Fin m, u i.succ * 2 ^ i.1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', mul_left_comm,
        Finset.mul_sum]
    have hv_sum : ∑ i : Fin (m + 1), v i * 2 ^ i.1 =
        v 0 + 2 * ∑ i : Fin m, v i.succ * 2 ^ i.1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', mul_left_comm,
        Finset.mul_sum]
    rw [hu_sum, hv_sum] at heq
    have hu0 : u 0 ≤ 2 := hu.1 0
    have hv0 : v 0 ≤ 1 := hv 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rcases Nat.eq_zero_or_pos (v 0) with hv0z | hv0p
    · rw [hv0z] at heq ⊢
      have hu01 : u 0 = 1 := by omega
      have htail_u := tail_le_one_of_aperyTuplePred_pos hu (by omega)
      have htail_eq : Fin.tail u = Fin.tail v :=
        injOn_pow2_binary m htail_u (fun i ↦ hv i.succ)
          (by dsimp only; simp only [Fin.tail]; omega)
      have hsum_tail : ∑ i : Fin m, u i.succ = ∑ i : Fin m, v i.succ := by
        refine Finset.sum_congr rfl fun i _ ↦ congrFun htail_eq i
      omega
    · have hv01 : v 0 = 1 := by omega
      rw [hv01] at heq ⊢
      have hu0_cases : u 0 = 0 ∨ u 0 = 2 := by omega
      rcases hu0_cases with hu0z | hu02
      · have htail_mem : Fin.tail u ∈ aperyTupleSet m := tail_mem_of_aperyTuplePred_zero hu hu0z
        have hih := ih htail_mem (fun i ↦ hv i.succ) (by simp only [Fin.tail]; omega)
        simp only [Fin.tail] at hih
        omega
      · have htail_u := tail_le_one_of_aperyTuplePred_pos hu (by omega)
        have htail_eq : Fin.tail u = Fin.tail v :=
          injOn_pow2_binary m htail_u (fun i ↦ hv i.succ)
            (by dsimp only; simp only [Fin.tail]; omega)
        have hsum_tail : ∑ i : Fin m, u i.succ = ∑ i : Fin m, v i.succ := by
          refine Finset.sum_congr rfl fun i _ ↦ congrFun htail_eq i
        omega

private lemma injOn_pow2_and_sum (m : ℕ) :
    Set.InjOn (fun a : Fin m → ℕ ↦ (∑ i : Fin m, a i * 2 ^ i.1, ∑ i : Fin m, a i))
      (aperyTupleSet m) := by
  induction m with
  | zero =>
    intro a _ b _ _
    exact Subsingleton.elim a b
  | succ m ih =>
    intro a ha b hb heq
    have hpow : (∑ i : Fin (m + 1), a i * 2 ^ i.1) = ∑ i : Fin (m + 1), b i * 2 ^ i.1 :=
      (Prod.ext_iff.mp heq).1
    have hsum : (∑ i : Fin (m + 1), a i) = ∑ i : Fin (m + 1), b i :=
      (Prod.ext_iff.mp heq).2
    have ha_pow : ∑ i : Fin (m + 1), a i * 2 ^ i.1 =
        a 0 + 2 * ∑ i : Fin m, a i.succ * 2 ^ i.1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', mul_left_comm,
        Finset.mul_sum]
    have hb_pow : ∑ i : Fin (m + 1), b i * 2 ^ i.1 =
        b 0 + 2 * ∑ i : Fin m, b i.succ * 2 ^ i.1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', mul_left_comm,
        Finset.mul_sum]
    rw [ha_pow, hb_pow] at hpow
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have ha0 : a 0 ≤ 2 := ha.1 0
    have hb0 : b 0 ≤ 2 := hb.1 0
    have h0 : a 0 = b 0 := by
      by_contra hne
      have hcases : (a 0 = 2 ∧ b 0 = 0) ∨ (a 0 = 0 ∧ b 0 = 2) := by omega
      rcases hcases with ⟨ha2, hb0z⟩ | ⟨ha0z, hb2⟩
      · have hta := tail_le_one_of_aperyTuplePred_pos ha (by omega)
        have htb : Fin.tail b ∈ aperyTupleSet m := tail_mem_of_aperyTuplePred_zero hb hb0z
        have hle := sum_coeff_le_of_pow2_eq_add_one m htb hta (by simp only [Fin.tail]; omega)
        simp only [Fin.tail] at hle
        omega
      · have htb := tail_le_one_of_aperyTuplePred_pos hb (by omega)
        have hta : Fin.tail a ∈ aperyTupleSet m := tail_mem_of_aperyTuplePred_zero ha ha0z
        have hle := sum_coeff_le_of_pow2_eq_add_one m hta htb (by simp only [Fin.tail]; omega)
        simp only [Fin.tail] at hle
        omega
    rcases Nat.eq_zero_or_pos (a 0) with ha0z | ha0p
    · have hta : Fin.tail a ∈ aperyTupleSet m := tail_mem_of_aperyTuplePred_zero ha ha0z
      have htb : Fin.tail b ∈ aperyTupleSet m := tail_mem_of_aperyTuplePred_zero hb (h0 ▸ ha0z)
      have htail : Fin.tail a = Fin.tail b := ih hta htb <| by
        dsimp only
        apply Prod.ext <;> simp only [Fin.tail] <;> omega
      ext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i' => exact congrFun htail i'
    · have hta := tail_le_one_of_aperyTuplePred_pos ha ha0p
      have htb := tail_le_one_of_aperyTuplePred_pos hb (h0 ▸ ha0p)
      have htail : Fin.tail a = Fin.tail b :=
        injOn_pow2_binary m hta htb (by dsimp only; simp only [Fin.tail]; omega)
      ext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i' => exact congrFun htail i'

/-- Injectivity of `aperyTupleSum k n m` on `aperyTupleSet m` whenever `m + 1 < k * 2 ^ (n + 1)`.
-/
theorem injOn_aperyTupleSum {k n m : ℕ} (hm : m + 1 < k * 2 ^ (n + 1)) :
    Set.InjOn (aperyTupleSum k n m) (aperyTupleSet m) := by
  intro a ha b hb heq
  rw [aperyTupleSum_eq_mul_add_sum, aperyTupleSum_eq_mul_add_sum] at heq
  have ha_lt : ∑ i : Fin m, a i < k * 2 ^ (n + 1) :=
    lt_of_le_of_lt (sum_le_of_mem_aperyTupleSet ha) hm
  have hb_lt : ∑ i : Fin m, b i < k * 2 ^ (n + 1) :=
    lt_of_le_of_lt (sum_le_of_mem_aperyTupleSet hb) hm
  have hmod : (∑ i : Fin m, a i) = ∑ i : Fin m, b i := by
    have h1 := congrArg (· % (k * 2 ^ (n + 1))) heq
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using h1
  have hkpos : 0 < k * 2 ^ (n + 1) := by omega
  have hpow : (∑ i : Fin m, a i * 2 ^ i.1) = ∑ i : Fin m, b i * 2 ^ i.1 := by
    have h1 : k * 2 ^ (n + 1) * (∑ i : Fin m, a i * 2 ^ i.1) =
        k * 2 ^ (n + 1) * (∑ i : Fin m, b i * 2 ^ i.1) := by omega
    exact mul_left_cancel₀ hkpos.ne' h1
  exact injOn_pow2_and_sum m ha hb (Prod.ext hpow hmod)

/-- For all `n, r : ℕ`, `n + r + 1 < (2 ^ r + 1) * 2 ^ (n + 1)`. -/
theorem add_one_lt_mul_two_pow (n r : ℕ) : n + r + 1 < (2 ^ r + 1) * 2 ^ (n + 1) := by
  have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have h2 : r < 2 ^ r := Nat.lt_two_pow_self
  have h3 : 2 ^ r ≤ 2 ^ r * 2 ^ (n + 1) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [add_mul, one_mul]
  omega

/-- Injectivity of `aperyTupleSum (2 ^ r + 1) n (n + r)` on `aperyTupleSet (n + r)`. -/
theorem injOn_aperyTupleSum_proth (n r : ℕ) :
    Set.InjOn (aperyTupleSum (2 ^ r + 1) n (n + r)) (aperyTupleSet (n + r)) :=
  injOn_aperyTupleSum (add_one_lt_mul_two_pow n r)

/-- Cardinality of the image `aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)` is
`2 ^ (n + r + 1) - 1`. -/
theorem ncard_image_aperyTupleSum (n r : ℕ) :
    (aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)).ncard =
      2 ^ (n + r + 1) - 1 := by
  rw [(injOn_aperyTupleSum_proth n r).ncard_image, aperyTupleSet_ncard]

end AperyTupleSet

section AperySetUpperBound

private lemma two_pow_add_one_lt_succ {r : ℕ} (hr : 1 ≤ r) : 2 ^ r + 1 < 2 ^ (r + 1) := by
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  rw [pow_succ']
  omega

private lemma aperyTupleSum_sub_single_mem {k n m : ℕ} (a : Fin m → ℕ) (i : Fin m)
    (hi : 1 ≤ a i) :
    aperyTupleSum k n m a - prothGen k n (i.1 + 1) ∈ prothSemigroup k n := by
  have hsum_mem : ∀ b : Fin m → ℕ, aperyTupleSum k n m b ∈ prothSemigroup k n := fun b ↦
    (prothSemigroup k n).sum_mem fun j _ ↦ by
      simpa [smul_eq_mul] using
        (prothSemigroup k n).nsmul_mem (prothGen_mem_prothSemigroup k n (j.1 + 1)) (b j)
  have heq : aperyTupleSum k n m (Function.update a i (a i - 1)) + prothGen k n (i.1 + 1) =
      aperyTupleSum k n m a := by
    rw [aperyTupleSum_def, aperyTupleSum_def,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ a j * prothGen k n (j.1 + 1))
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
        (fun j ↦ Function.update a i (a i - 1) j * prothGen k n (j.1 + 1)) (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, Function.update a i (a i - 1) j * prothGen k n (j.1 + 1) =
          ∑ j ∈ Finset.univ.erase i, a j * prothGen k n (j.1 + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    have hmul : (a i - 1) * prothGen k n (i.1 + 1) + prothGen k n (i.1 + 1) =
        a i * prothGen k n (i.1 + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel hi]
    omega
  rw [← heq, Nat.add_sub_cancel]
  exact hsum_mem _

private lemma aperyTupleSum_sub_two_mul_mem {k n m : ℕ} (a : Fin m → ℕ) (i : Fin m)
    (hi : a i = 2) :
    ∃ r ∈ prothSemigroup k n, aperyTupleSum k n m a = r + 2 * prothGen k n (i.1 + 1) := by
  have hsum_mem : ∀ b : Fin m → ℕ, aperyTupleSum k n m b ∈ prothSemigroup k n := fun b ↦
    (prothSemigroup k n).sum_mem fun j _ ↦ by
      simpa [smul_eq_mul] using
        (prothSemigroup k n).nsmul_mem (prothGen_mem_prothSemigroup k n (j.1 + 1)) (b j)
  refine ⟨aperyTupleSum k n m (Function.update a i 0), hsum_mem _, ?_⟩
  rw [aperyTupleSum_def, aperyTupleSum_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ a j * prothGen k n (j.1 + 1))
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ Function.update a i 0 j * prothGen k n (j.1 + 1)) (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, Function.update a i 0 j * prothGen k n (j.1 + 1) =
        ∑ j ∈ Finset.univ.erase i, a j * prothGen k n (j.1 + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self, zero_mul, zero_add, hi]
  ring

/-- Every element of `Ap(P_{2^r+1}(n), s_0)` is of the form `∑ i, a_i * s_{i+1}` for some tuple
`a ∈ aperyTupleSet (n + r)` whenever `0 < n` and `1 ≤ r`. -/
theorem mem_aperySet_prothSemigroup_imp_exists_aperyTuple {n r s : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    (hs : s ∈ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)) :
    ∃ a ∈ aperyTupleSet (n + r), s = aperyTupleSum (2 ^ r + 1) n (n + r) a := by
  classical
  let k := 2 ^ r + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_lo : 2 ^ r < k := Nat.lt_succ_self _
  have hk_hi : k < 2 ^ (r + 1) := two_pow_add_one_lt_succ hr
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact ⟨fun _ ↦ 0, ⟨fun _ ↦ Nat.zero_le 2, fun _ _ _ h ↦ by simp at h⟩,
        by simp [aperyTupleSum_def]⟩
    · have hex : ∃ j, j ≤ n + r ∧ prothGen k n j ≤ s ∧ s - prothGen k n j ∈ prothSemigroup k n :=
        exists_sub_prothGen_mem_of_pos hn hk_lo hk_hi hs.1 hs_pos
      let j := Nat.find hex
      have hj_spec := Nat.find_spec hex
      have hj_le : j ≤ n + r := hj_spec.1
      have hj_sle : prothGen k n j ≤ s := hj_spec.2.1
      have hj_mem : s - prothGen k n j ∈ prothSemigroup k n := hj_spec.2.2
      have hj_min : ∀ j' < j,
          ¬ (j' ≤ n + r ∧ prothGen k n j' ≤ s ∧ s - prothGen k n j' ∈ prothSemigroup k n) :=
        fun j' hj' ↦ Nat.find_min hex hj'
      have hj_ne0 : j ≠ 0 := by
        intro h0
        rw [h0] at hj_sle hj_mem
        exact (AddSubmonoid.mem_aperySet_iff_sub.mp hs).2 hj_sle hj_mem
      have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne0
      have hsub_ap : s - prothGen k n j ∈ (prothSemigroup k n).aperySet (prothGen k n 0) := by
        rw [AddSubmonoid.mem_aperySet_iff_sub]
        refine ⟨hj_mem, fun hle hsub0 ↦ ?_⟩
        have hs0_le : prothGen k n 0 ≤ s := le_trans hle (Nat.sub_le s _)
        have heq : s - prothGen k n 0 = (s - prothGen k n j - prothGen k n 0) + prothGen k n j := by
          omega
        exact (AddSubmonoid.mem_aperySet_iff_sub.mp hs).2 hs0_le
          (heq ▸ (prothSemigroup k n).add_mem hsub0 (prothGen_mem_prothSemigroup k n j))
      have hsub_lt : s - prothGen k n j < s := Nat.sub_lt hs_pos (prothGen_pos k n j)
      obtain ⟨a, ha_mem, ha_eq⟩ := ih (s - prothGen k n j) hsub_lt hsub_ap
      let j₀ : Fin (n + r) := ⟨j - 1, by omega⟩
      have hj₀_val : j₀.1 + 1 = j := Nat.sub_add_cancel hj_pos
      have ha_zero_lt : ∀ i : Fin (n + r), i < j₀ → a i = 0 := by
        intro i hij
        by_contra hne
        have hi1 : 1 ≤ a i := Nat.pos_of_ne_zero hne
        have hterm_le : prothGen k n (i.1 + 1) ≤ aperyTupleSum k n (n + r) a := by
          rw [aperyTupleSum_def]
          calc
            prothGen k n (i.1 + 1) ≤ a i * prothGen k n (i.1 + 1) := Nat.le_mul_of_pos_left _ hi1
            _ ≤ ∑ t : Fin (n + r), a t * prothGen k n (t.1 + 1) :=
              Finset.single_le_sum (f := fun t : Fin (n + r) ↦ a t * prothGen k n (t.1 + 1))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hrem_mem : s - prothGen k n j - prothGen k n (i.1 + 1) ∈ prothSemigroup k n := by
          rw [ha_eq]
          exact aperyTupleSum_sub_single_mem a i hi1
        have hs_mem : s - prothGen k n (i.1 + 1) ∈ prothSemigroup k n := by
          have hs_le : prothGen k n (i.1 + 1) ≤ s - prothGen k n j := ha_eq ▸ hterm_le
          have heq : s - prothGen k n (i.1 + 1) =
              (s - prothGen k n j - prothGen k n (i.1 + 1)) + prothGen k n j := by omega
          exact heq ▸ (prothSemigroup k n).add_mem hrem_mem (prothGen_mem_prothSemigroup k n j)
        have hij' : i.1 + 1 < j := by omega
        have hgen_le : prothGen k n (i.1 + 1) ≤ s := by
          have hle := (prothGen_strictMono (n := n) hk_pos).monotone hij'.le
          omega
        exact hj_min (i.1 + 1) hij' ⟨by omega, hgen_le, hs_mem⟩
      have ha_ne_two_ge : ∀ l : Fin (n + r), j₀ ≤ l → a l ≠ 2 := by
        intro l hjl hl2
        have ha_eq' : s - prothGen k n j = aperyTupleSum k n (n + r) a := ha_eq
        obtain ⟨rem, hrem_mem, hrem_eq⟩ := aperyTupleSum_sub_two_mul_mem (k := k) (n := n) a l hl2
        rw [← ha_eq'] at hrem_eq
        have hs_decomp : s = rem + (prothGen k n j + 2 * prothGen k n (l.1 + 1)) := by omega
        have hpred_le : prothGen k n (j - 1) ≤ s := by
          have := (prothGen_strictMono (n := n) hk_pos).monotone (Nat.sub_le j 1)
          omega
        have hpred_mem : s - prothGen k n (j - 1) ∈ prothSemigroup k n := by
          rcases lt_or_eq_of_le (show l.1 + 1 ≤ n + r from l.2) with hlt | htop
          · have hexch := prothGen_add_two_mul_eq (k := k) (n := n) (j := l.1 + 1) hj_pos
            have heq : s - prothGen k n (j - 1) =
                rem + (prothGen k n (j - 1) + prothGen k n (l.1 + 1 + 1)) := by omega
            exact heq ▸ (prothSemigroup k n).add_mem hrem_mem
              ((prothSemigroup k n).add_mem (prothGen_mem_prothSemigroup k n _)
                (prothGen_mem_prothSemigroup k n _))
          · have hexch := prothGen_add_two_mul_top_eq hn hk_lo hk_hi hj_pos
            rw [htop] at hs_decomp
            have heq : s - prothGen k n (j - 1) =
                rem + (prothGen k n (j - 1) +
                  (((k - 2 ^ r) * 2 ^ (n + 1) + 3) * prothGen k n 0 +
                    ((2 ^ (r + 1) - k) * 2 ^ n - 2) * prothGen k n 1)) := by omega
            rw [heq]
            refine (prothSemigroup k n).add_mem hrem_mem
              ((prothSemigroup k n).add_mem (prothGen_mem_prothSemigroup k n _)
                ((prothSemigroup k n).add_mem ?_ ?_))
            · simpa [smul_eq_mul] using
                (prothSemigroup k n).nsmul_mem (prothGen_mem_prothSemigroup k n 0) _
            · simpa [smul_eq_mul] using
                (prothSemigroup k n).nsmul_mem (prothGen_mem_prothSemigroup k n 1) _
        exact hj_min (j - 1) (Nat.sub_lt hj_pos one_pos) ⟨by omega, hpred_le, hpred_mem⟩
      let a' := Function.update a j₀ (a j₀ + 1)
      refine ⟨a', ⟨fun i ↦ ?_, fun p q hpq hq2 ↦ ?_⟩, ?_⟩
      · by_cases hij : i = j₀
        · subst hij
          dsimp only [a']
          rw [Function.update_self]
          have hle2 := ha_mem.1 j₀
          have hne2 := ha_ne_two_ge j₀ le_rfl
          omega
        · dsimp only [a']
          rw [Function.update_of_ne hij]
          exact ha_mem.1 i
      · by_cases hqj : q = j₀
        · subst hqj
          dsimp only [a']
          rw [Function.update_of_ne hpq.ne]
          exact ha_zero_lt p hpq
        · dsimp only [a'] at hq2 ⊢
          rw [Function.update_of_ne hqj] at hq2
          have hq_lt : q < j₀ := by
            by_contra hnot
            exact ha_ne_two_ge q (not_lt.mp hnot) hq2
          have hp_lt : p < j₀ := lt_trans hpq hq_lt
          rw [Function.update_of_ne hp_lt.ne]
          exact ha_zero_lt p hp_lt
      · have hsum_a' : aperyTupleSum k n (n + r) a' =
            aperyTupleSum k n (n + r) a + prothGen k n j := by
          rw [aperyTupleSum_def, aperyTupleSum_def,
            ← Finset.add_sum_erase Finset.univ (fun t ↦ a' t * prothGen k n (t.1 + 1))
              (Finset.mem_univ j₀),
            ← Finset.add_sum_erase Finset.univ (fun t ↦ a t * prothGen k n (t.1 + 1))
              (Finset.mem_univ j₀)]
          have hrest :
              ∑ t ∈ Finset.univ.erase j₀, a' t * prothGen k n (t.1 + 1) =
                ∑ t ∈ Finset.univ.erase j₀, a t * prothGen k n (t.1 + 1) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            simp only [a', Function.update_of_ne (Finset.ne_of_mem_erase ht)]
          rw [hrest]
          simp only [a', Function.update_self, hj₀_val, add_mul, one_mul]
          omega
        rw [hsum_a', ← ha_eq, Nat.sub_add_cancel hj_sle]

/-- Subset form of the Apéry-set upper bound:
`Ap(P_{2^r+1}(n), s_0) ⊆ aperyTupleSum (2^r+1) n (n+r) '' aperyTupleSet (n+r)`. -/
theorem aperySet_prothSemigroup_subset_image {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) ⊆
      aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r) := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := mem_aperySet_prothSemigroup_imp_exists_aperyTuple hn hr hs
  exact ⟨a, ha, rfl⟩

/-- Strictness of the Apéry-set tuple upper bound whenever `2 ≤ n` and `1 ≤ r`:
`Ap(P_{2^r+1}(n), s_0) ≠ aperyTupleSum (2^r+1) n (n+r) '' aperyTupleSet (n+r)`. -/
theorem aperySet_prothSemigroup_ne_image {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) ≠
      aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r) := by
  intro heq
  have hS := isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n
  have hs0_mem := prothGen_mem_prothSemigroup (2 ^ r + 1) n 0
  have hcard_lhs :
      ((prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)).ncard =
        prothGen (2 ^ r + 1) n 0 := by
    rw [← Nat.card_coe_set_eq, hS.natCard_aperySet hs0_mem]
  have hcard_rhs := ncard_image_aperyTupleSum n r
  have hcard_eq : prothGen (2 ^ r + 1) n 0 = 2 ^ (n + r + 1) - 1 := by
    rw [← hcard_lhs, ← hcard_rhs, heq]
  rw [prothGen_zero] at hcard_eq
  have h2n : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hmul : 4 ≤ 2 ^ n * (2 ^ r - 1) := by
    calc
      4 = 4 * 1 := by ring
      _ ≤ 2 ^ n * (2 ^ r - 1) := Nat.mul_le_mul h2n (by omega)
  have hpow : 2 ^ (n + r + 1) = 2 * (2 ^ n * 2 ^ r) := by
    rw [pow_add, pow_add]
    ring
  have hmul2 : 2 ^ n * 2 ^ r = 2 ^ n * (2 ^ r - 1) + 2 ^ n := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r)
  have hpow_pos : 1 ≤ 2 ^ (n + r + 1) := Nat.one_le_two_pow
  rw [hpow, hmul2, add_mul, one_mul, mul_comm (2 ^ r) (2 ^ n), hmul2] at hcard_eq
  omega

end AperySetUpperBound

section ForbiddenSets

/-- The three excluded elements `{s_1 + s_n + s_{n+r}, 2 * s_1 + s_n + s_{n+r}, s_n + s_{n+r}}`
of `P_{2^r+1}(n)`. -/
@[expose] def exclAperySet (n r : ℕ) : Set ℕ :=
  {prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r),
   2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r),
   prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r)}

/-- Definitional unfolding of `exclAperySet`. -/
theorem exclAperySet_def (n r : ℕ) :
    exclAperySet n r =
      {prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r),
       2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r),
       prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r)} := rfl

/-- Membership characterization for `exclAperySet`. -/
@[simp, grind =]
theorem mem_exclAperySet_iff {n r x : ℕ} :
    x ∈ exclAperySet n r ↔
      x = prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) ∨
      x = 2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
            prothGen (2 ^ r + 1) n (n + r) ∨
      x = prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r) := by
  simp [exclAperySet_def]

/-- The `l`-th layer `E_l` (`0 ≤ l < r`) of candidate non-Apéry sums
`a_1 s_1 + ... + a_{n+l} s_{n+l} + s_{n+r}` with `a_{n+l} ∈ {1, 2}` and `a` satisfying
`aperyTuplePred`. -/
@[expose] def aperyLayerE (n r l : ℕ) : Set ℕ :=
  {s | ∃ a ∈ aperyTupleSet (n + r),
    (∀ h : n + r - 1 < n + r, a ⟨n + r - 1, h⟩ = 1) ∧
    (∀ i : Fin (n + r), n + l ≤ i.1 → i.1 < n + r - 1 → a i = 0) ∧
    (∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 1 ∨ a ⟨n + l - 1, h⟩ = 2) ∧
    s = aperyTupleSum (2 ^ r + 1) n (n + r) a}

/-- Definitional unfolding of `aperyLayerE`. -/
theorem aperyLayerE_def (n r l : ℕ) :
    aperyLayerE n r l =
      {s | ∃ a ∈ aperyTupleSet (n + r),
        (∀ h : n + r - 1 < n + r, a ⟨n + r - 1, h⟩ = 1) ∧
        (∀ i : Fin (n + r), n + l ≤ i.1 → i.1 < n + r - 1 → a i = 0) ∧
        (∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 1 ∨ a ⟨n + l - 1, h⟩ = 2) ∧
        s = aperyTupleSum (2 ^ r + 1) n (n + r) a} := rfl

/-- Membership characterization for `aperyLayerE`. -/
theorem mem_aperyLayerE_iff {n r l s : ℕ} :
    s ∈ aperyLayerE n r l ↔
      ∃ a ∈ aperyTupleSet (n + r),
        (∀ h : n + r - 1 < n + r, a ⟨n + r - 1, h⟩ = 1) ∧
        (∀ i : Fin (n + r), n + l ≤ i.1 → i.1 < n + r - 1 → a i = 0) ∧
        (∀ h : n + l - 1 < n + r, a ⟨n + l - 1, h⟩ = 1 ∨ a ⟨n + l - 1, h⟩ = 2) ∧
        s = aperyTupleSum (2 ^ r + 1) n (n + r) a :=
  Iff.rfl

/-- The first forbidden layer `F_1 = E_{r - 1}`. -/
@[expose] def aperyForbiddenF1 (n r : ℕ) : Set ℕ :=
  aperyLayerE n r (r - 1)

/-- Definitional unfolding of `aperyForbiddenF1`. -/
theorem aperyForbiddenF1_def (n r : ℕ) : aperyForbiddenF1 n r = aperyLayerE n r (r - 1) := rfl

/-- The second forbidden set `F_2 = ({2 * s_{n+r}} ∪ ⋃ l < r - 1, E_l) \ exclAperySet n r`
(using `l < r - 1` rather than truncated `ℕ`-subtraction `l ≤ r - 2`, so at `r = 1` the union
over `0 ≤ l ≤ r - 2` is properly empty). -/
@[expose] def aperyForbiddenF2 (n r : ℕ) : Set ℕ :=
  ({2 * prothGen (2 ^ r + 1) n (n + r)} ∪ ⋃ l ∈ Set.Iio (r - 1), aperyLayerE n r l) \
    exclAperySet n r

/-- Definitional unfolding of `aperyForbiddenF2`. -/
theorem aperyForbiddenF2_def (n r : ℕ) :
    aperyForbiddenF2 n r =
      ({2 * prothGen (2 ^ r + 1) n (n + r)} ∪ ⋃ l ∈ Set.Iio (r - 1), aperyLayerE n r l) \
        exclAperySet n r := rfl

/-- The paper's literal forbidden set `F = F_1 ∪ F_2`. -/
@[expose] def aperyForbiddenPaper (n r : ℕ) : Set ℕ :=
  aperyForbiddenF1 n r ∪ aperyForbiddenF2 n r

/-- Definitional unfolding of `aperyForbiddenPaper`. -/
theorem aperyForbiddenPaper_def (n r : ℕ) :
    aperyForbiddenPaper n r = aperyForbiddenF1 n r ∪ aperyForbiddenF2 n r := rfl

/-- The repaired forbidden set `({2 * s_{n+r}} ∪ ⋃ l < r, E_l) \ exclAperySet n r`, valid for all
`2 ≤ n` and `1 ≤ r` (including `r = 1`). -/
@[expose] def aperyForbidden (n r : ℕ) : Set ℕ :=
  ({2 * prothGen (2 ^ r + 1) n (n + r)} ∪ ⋃ l ∈ Set.Iio r, aperyLayerE n r l) \
    exclAperySet n r

/-- Definitional unfolding of `aperyForbidden`. -/
theorem aperyForbidden_def (n r : ℕ) :
    aperyForbidden n r =
      ({2 * prothGen (2 ^ r + 1) n (n + r)} ∪ ⋃ l ∈ Set.Iio r, aperyLayerE n r l) \
        exclAperySet n r := rfl

private def twoTopTuple (n r : ℕ) (h : 0 < n + r) : Fin (n + r) → ℕ :=
  Pi.single ⟨n + r - 1, Nat.sub_lt h one_pos⟩ 2

private lemma twoTopTuple_mem (n r : ℕ) (h : 0 < n + r) :
    twoTopTuple n r h ∈ aperyTupleSet (n + r) := by
  refine ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩
  · dsimp only [twoTopTuple]
    by_cases heq : i = ⟨n + r - 1, Nat.sub_lt h one_pos⟩
    · simp [heq]
    · simp [Pi.single_eq_of_ne heq]
  · dsimp only [twoTopTuple] at hj ⊢
    by_cases hjeq : j = ⟨n + r - 1, Nat.sub_lt h one_pos⟩
    · have hine : i ≠ ⟨n + r - 1, Nat.sub_lt h one_pos⟩ := hjeq ▸ hij.ne
      simp [Pi.single_eq_of_ne hine]
    · simp [Pi.single_eq_of_ne hjeq] at hj

private lemma aperyTupleSum_twoTopTuple (n r : ℕ) (h : 0 < n + r) :
    aperyTupleSum (2 ^ r + 1) n (n + r) (twoTopTuple n r h) =
      2 * prothGen (2 ^ r + 1) n (n + r) := by
  let topIdx : Fin (n + r) := ⟨n + r - 1, Nat.sub_lt h one_pos⟩
  rw [aperyTupleSum_def, Finset.sum_eq_single topIdx]
  · simp only [twoTopTuple, topIdx, Pi.single_eq_same]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
  · intro j _ hj
    simp [twoTopTuple, topIdx, Pi.single_eq_of_ne hj]
  · intro hnot
    exact (hnot (Finset.mem_univ topIdx)).elim

private def exclTuple (c n r : ℕ) : Fin (n + r) → ℕ :=
  fun i ↦
    if i.1 = 0 then c
    else if i.1 = n - 1 then 1
    else if i.1 = n + r - 1 then 1
    else 0

private lemma exclTuple_mem {c n r : ℕ} (hc : c ≤ 2) :
    exclTuple c n r ∈ aperyTupleSet (n + r) := by
  refine ⟨fun i ↦ ?_, fun i j hij hj ↦ ?_⟩
  · dsimp only [exclTuple]
    split_ifs <;> omega
  · dsimp only [exclTuple] at hj
    split_ifs at hj with h0 hn hnr
    · exact absurd (Fin.lt_def.mp hij) (by omega)
    all_goals omega

private lemma aperyTupleSum_exclTuple {c n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    aperyTupleSum (2 ^ r + 1) n (n + r) (exclTuple c n r) =
      c * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
        prothGen (2 ^ r + 1) n (n + r) := by
  let k := 2 ^ r + 1
  let i0 : Fin (n + r) := ⟨0, by omega⟩
  let iN : Fin (n + r) := ⟨n - 1, by omega⟩
  let iT : Fin (n + r) := ⟨n + r - 1, by omega⟩
  have h0N : i0 ≠ iN := by simp [Fin.ext_iff, i0, iN]; omega
  have h0T : i0 ≠ iT := by simp [Fin.ext_iff, i0, iT]; omega
  have hNT : iN ≠ iT := by simp [Fin.ext_iff, iN, iT]; omega
  have hpt : ∀ i : Fin (n + r),
      exclTuple c n r i * prothGen k n (i.1 + 1) =
        (if i = i0 then c * prothGen k n 1 else 0) +
          (if i = iN then prothGen k n n else 0) +
          (if i = iT then prothGen k n (n + r) else 0) := by
    intro i
    dsimp only [exclTuple]
    by_cases hi0 : i = i0
    · subst hi0
      have hiN : i0 ≠ iN := h0N
      have hiT : i0 ≠ iT := h0T
      simp [i0, hiN, hiT]
    · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      by_cases hiN : i = iN
      · subst hiN
        have hiT : iN ≠ iT := hNT
        simp [iN, hi0', hi0, hiT, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      · have hiN' : i.1 ≠ n - 1 := fun h ↦ hiN (Fin.ext h)
        by_cases hiT : i = iT
        · subst hiT
          simp [iT, hi0', hiN', hi0, hiN, Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
        · have hiT' : i.1 ≠ n + r - 1 := fun h ↦ hiT (Fin.ext h)
          simp [hi0', hiN', hiT', hi0, hiN, hiT]
  dsimp only [k] at hpt
  rw [aperyTupleSum_def]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma exclTuple_mem_aperyLayerE_zero {c n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hc : c ≤ 2) :
    aperyTupleSum (2 ^ r + 1) n (n + r) (exclTuple c n r) ∈ aperyLayerE n r 0 := by
  refine ⟨exclTuple c n r, exclTuple_mem hc, fun h ↦ ?_, fun i hi1 hi2 ↦ ?_, fun h ↦ ?_, rfl⟩
  · have h1 : n + r - 1 ≠ 0 := by omega
    have h2 : n + r - 1 ≠ n - 1 := by omega
    simp [exclTuple, h1, h2]
  · dsimp only [exclTuple]
    split_ifs with h0 hn1 hnr <;> omega
  · left
    dsimp only [exclTuple]
    split_ifs <;> omega

/-- Every element of `exclAperySet n r` lies in `aperyLayerE n r 0` whenever `2 ≤ n` and `1 ≤ r`.
-/
theorem exclAperySet_subset_aperyLayerE_zero {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    exclAperySet n r ⊆ aperyLayerE n r 0 := by
  intro x hx
  rw [mem_exclAperySet_iff] at hx
  rcases hx with rfl | rfl | rfl
  · simpa [aperyTupleSum_exclTuple (c := 1) hn hr] using
      exclTuple_mem_aperyLayerE_zero (c := 1) hn hr (by decide)
  · simpa [aperyTupleSum_exclTuple (c := 2) hn hr] using
      exclTuple_mem_aperyLayerE_zero (c := 2) hn hr le_rfl
  · simpa [aperyTupleSum_exclTuple (c := 0) hn hr] using
      exclTuple_mem_aperyLayerE_zero (c := 0) hn hr (by decide)

/-- Every element of `exclAperySet n r` lies in the image of `aperyTupleSet (n + r)` whenever
`2 ≤ n` and `1 ≤ r`. -/
theorem exclAperySet_subset_image {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    exclAperySet n r ⊆ aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r) := by
  intro x hx
  obtain ⟨a, ha, _, _, _, rfl⟩ := exclAperySet_subset_aperyLayerE_zero hn hr hx
  exact ⟨a, ha, rfl⟩

/-- `exclAperySet n r` has cardinality `3` for all `n, r : ℕ`. -/
theorem exclAperySet_ncard (n r : ℕ) : (exclAperySet n r).ncard = 3 := by
  let s1 := prothGen (2 ^ r + 1) n 1
  let sn := prothGen (2 ^ r + 1) n n
  let st := prothGen (2 ^ r + 1) n (n + r)
  have hs1 : 0 < s1 := prothGen_pos (2 ^ r + 1) n 1
  rw [exclAperySet_def]
  change ({s1 + sn + st, 2 * s1 + sn + st, sn + st} : Set ℕ).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega),
    Set.ncard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; omega),
    Set.ncard_singleton]

private lemma notMem_exclAperySet_two_mul_top {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    2 * prothGen (2 ^ r + 1) n (n + r) ∉ exclAperySet n r := by
  intro hx
  obtain ⟨a, ha, htop, _, _, heq⟩ := exclAperySet_subset_aperyLayerE_zero hn hr hx
  have hpos : 0 < n + r := by omega
  rw [← aperyTupleSum_twoTopTuple n r hpos] at heq
  have htupl := injOn_aperyTupleSum_proth n r (twoTopTuple_mem n r hpos) ha heq
  have h1 := congrFun htupl ⟨n + r - 1, Nat.sub_lt hpos one_pos⟩
  have h2 := htop (Nat.sub_lt hpos one_pos)
  dsimp only [twoTopTuple] at h1
  rw [Pi.single_eq_same] at h1
  omega

private lemma disjoint_exclAperySet_aperyLayerE {n r l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l)
    (hlr : l < r) : Disjoint (exclAperySet n r) (aperyLayerE n r l) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨a, ha, _, ha_mid, _, hxa⟩ := exclAperySet_subset_aperyLayerE_zero hn (by omega) hx1
  obtain ⟨b, hb, _, _, hb_val, hxb⟩ := hx2
  have htupl := injOn_aperyTupleSum_proth n r ha hb (hxa.symm.trans hxb)
  let idx : Fin (n + r) := ⟨n + l - 1, by omega⟩
  have hidx_val : idx.1 = n + l - 1 := rfl
  have ha0 : a idx = 0 := ha_mid idx (by rw [hidx_val]; omega) (by rw [hidx_val]; omega)
  have hb_pos : b idx = 1 ∨ b idx = 2 := hb_val (by omega)
  have hidx := congrFun htupl idx
  change a idx = b idx at hidx
  omega

/-- Relation between the repaired set `aperyForbidden n r` and the paper's literal set
`aperyForbiddenPaper n r` for all `1 ≤ r`. -/
theorem aperyForbidden_eq_aperyForbiddenPaper_sdiff (n r : ℕ) (hr : 1 ≤ r) :
    aperyForbidden n r = aperyForbiddenPaper n r \ exclAperySet n r := by
  ext x
  simp only [aperyForbidden_def, aperyForbiddenPaper_def, aperyForbiddenF1_def,
    aperyForbiddenF2_def, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_Iio]
  constructor
  · rintro ⟨h1 | ⟨l, hl, hmem⟩, hnot⟩
    · exact ⟨Or.inr ⟨Or.inl h1, hnot⟩, hnot⟩
    · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hl) with hlt | rfl
      · exact ⟨Or.inr ⟨Or.inr ⟨l, hlt, hmem⟩, hnot⟩, hnot⟩
      · exact ⟨Or.inl hmem, hnot⟩
  · rintro ⟨hmem | ⟨hmem, _⟩, hnot⟩
    · exact ⟨Or.inr ⟨r - 1, Nat.sub_lt hr one_pos, hmem⟩, hnot⟩
    · rcases hmem with h1 | ⟨l, hl, hmem⟩
      · exact ⟨Or.inl h1, hnot⟩
      · exact ⟨Or.inr ⟨l, lt_trans hl (Nat.sub_lt hr one_pos), hmem⟩, hnot⟩

/-- Whenever `2 ≤ n` and `2 ≤ r`, the paper's literal forbidden set `aperyForbiddenPaper n r`
equals `aperyForbidden n r`. -/
theorem aperyForbiddenPaper_eq_aperyForbidden {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    aperyForbiddenPaper n r = aperyForbidden n r := by
  rw [aperyForbidden_eq_aperyForbiddenPaper_sdiff n r (by omega)]
  ext x
  simp only [Set.mem_sdiff, iff_self_and]
  intro hx hx_excl
  rw [aperyForbiddenPaper_def, aperyForbiddenF1_def, aperyForbiddenF2_def, Set.mem_union] at hx
  rcases hx with hx1 | hx2
  · exact (Set.disjoint_left.mp
      (disjoint_exclAperySet_aperyLayerE hn (l := r - 1) (by omega) (by omega))
      hx_excl hx1).elim
  · exact hx2.2 hx_excl

/-- `aperyForbidden n r` is contained in
`aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r)` whenever `1 ≤ n` and `1 ≤ r`. -/
theorem aperyForbidden_subset_image {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    aperyForbidden n r ⊆ aperyTupleSum (2 ^ r + 1) n (n + r) '' aperyTupleSet (n + r) := by
  intro x hx
  rw [aperyForbidden_def, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hx
  rcases hx.1 with rfl | ⟨l, hl⟩
  · have hpos : 0 < n + r := by omega
    exact ⟨twoTopTuple n r hpos, twoTopTuple_mem n r hpos, aperyTupleSum_twoTopTuple n r hpos⟩
  · simp only [Set.mem_iUnion, exists_prop] at hl
    obtain ⟨_, a, ha, _, _, _, rfl⟩ := hl
    exact ⟨a, ha, rfl⟩

end ForbiddenSets

end Papers.arxiv_2311_12462
