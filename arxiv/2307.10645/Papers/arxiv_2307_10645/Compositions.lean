module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2307_10645.DegreeQuadratic
public import Papers.arxiv_2307_10645.PolynomialCert

/-!
# Relatively Prime Compositions and Ordering Conventions

Lean 4 formalization of Section 1, Remarks (a), (g), (h), (i), and (j) of Wolfdieter Lang,
*Cantor's List of Real Algebraic Numbers of Heights 1 to 7* (`arXiv:2307.10645v1`,
`https://arxiv.org/abs/2307.10645`, `CantorAlgNr.tex`).

## Main declarations

* **Remark (a)** (`Papers.arxiv_2307_10645.*`): `IsRelPrimePartition`,
  `IsRelPrimeComposition`, `isRelPrimeComposition_iff_ofComposition`, `indiscrete_parts_fold_gcd`,
  `isRelPrimePartition_indiscrete_iff`, `relPrimePartitionCount`,
  `relPrimePartitionCount_initial`, `relPrimeCompositionCount`,
  `relPrimeCompositionCount_initial`, `fallingAbsCoeffs`, `fallingAbsCoeffs_filter_pos_sum`,
  `fallingAbsCoeffs_filter_pos_gcd_of_isPrimitive`, `polyRelPrimeComposition`.
* **Remark (g)**: `recordedComposition`, `recordedListComposition`,
  `recordedComposition_intListToPoly`, `recordedComposition_length_and_count_zero`,
  `zero_notMem_recordedComposition_of_pos_le_two`,
  `filter_pos_fallingAbsCoeffs_length_eq_one_iff`, `zero_notMem_recordedComposition_of_small`,
  `first_recorded_zero_instances_five_three`.
* **Remarks (h)--(j)**: `sorted_real_roots_pairwise_lt`, `compOrderLe`, `compOrderBool`,
  `compOrderLe_iff_compOrderBool`, `compOrderLe_examples`, `signReflectPoly`, `signReflectList`,
  `signReflectPoly_intListToPoly`, `signReflectPoly_mem_cantorPolySet`,
  `recordedComposition_signReflectPoly`, `aeval_signReflectPoly_eq_zero_iff`,
  `map_bracketRoot_eq_neg_reverse_of_signReflectList`, `omega_40_to_43_signature_order`.

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 1:
* Remark (a) (lines 131--132, OEIS A000837, A000740): `IsRelPrimePartition`,
  `IsRelPrimeComposition`, `relPrimePartitionCount_initial`, `relPrimeCompositionCount_initial`,
  `polyRelPrimeComposition`.
* Remark (g) (lines 177--182): `recordedComposition_length_and_count_zero`,
  `filter_pos_fallingAbsCoeffs_length_eq_one_iff`, `zero_notMem_recordedComposition_of_small`,
  `first_recorded_zero_instances_five_three`.
* Remarks (h)--(j) (lines 184--192, Table 1 $\omega(40)$--$\omega(43)$):
  `sorted_real_roots_pairwise_lt`, `compOrderLe_examples`, `omega_40_to_43_signature_order`.
-/

public section

namespace Papers.arxiv_2307_10645

open Polynomial

section SharedPolyHelpers

private lemma list_range_map_sum_eq_finset {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe]; rfl

private lemma list_filter_pos_sum : ∀ l : List ℕ, (l.filter (0 < ·)).sum = l.sum
  | [] => rfl
  | 0 :: t => by simpa using list_filter_pos_sum t
  | (a + 1) :: t => by simp [list_filter_pos_sum t]

private lemma list_filter_pos_foldr_gcd :
    ∀ l : List ℕ, (l.filter (0 < ·)).foldr Nat.gcd 0 = l.foldr Nat.gcd 0
  | [] => rfl
  | 0 :: t => by simpa using list_filter_pos_foldr_gcd t
  | (a + 1) :: t => by simp [list_filter_pos_foldr_gcd t]

private lemma list_length_eq_filter_pos_add_count_zero :
    ∀ l : List ℕ, l.length = (l.filter (0 < ·)).length + l.count 0
  | [] => rfl
  | 0 :: t => by simp [list_length_eq_filter_pos_add_count_zero t]; omega
  | (a + 1) :: t => by simp [list_length_eq_filter_pos_add_count_zero t]; omega

private lemma list_length_le_sum_of_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => le_rfl
  | a :: t, h => by
    have ha := h a (by simp)
    have ht := list_length_le_sum_of_pos fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]; omega

private lemma foldr_gcd_dvd_of_mem : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → l.foldr Nat.gcd 0 ∣ a
  | [], _, h => by simp at h
  | _ :: t, _, h => (List.mem_cons.mp h).elim (fun h1 ↦ h1 ▸ Nat.gcd_dvd_left _ _)
      fun ht ↦ dvd_trans (Nat.gcd_dvd_right _ _) (foldr_gcd_dvd_of_mem ht)

private lemma aeval_eq_eval_map_intCast {K : Type*} [CommRing K] (P : ℤ[X]) (x : K) :
    aeval x P = (P.map (Int.castRingHom K)).eval x := by
  rw [aeval_def, algebraMap_int_eq, ← eval_map]

private lemma coeff_comp_neg_X_int (P : ℤ[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1) ^ j * P.coeff j := by
  induction P using Polynomial.induction_on' generalizing j with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      mul_left_comm, show (-1 : ℤ[X]) ^ n = C ((-1 : ℤ) ^ n) by simp, ← mul_assoc, ← C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h]

/-- A product `Q * R` in `ℤ[X]` with `Q.natDegree = 1` and `1 ≤ R.natDegree` is reducible. -/
theorem not_irreducible_of_mul_linear {P Q R : ℤ[X]} (hP : P = Q * R) (hQ : Q.natDegree = 1)
    (hR : 1 ≤ R.natDegree) : ¬ Irreducible P := fun hirr ↦ by
  rcases hirr.isUnit_or_isUnit hP with hu | hu <;>
    have := Polynomial.natDegree_eq_zero_of_isUnit hu <;> omega

/-- Explicit polynomial expansion of `intListToPoly [a₀, a₁]`. -/
theorem intListToPoly_two (a₀ a₁ : ℤ) : intListToPoly [a₀, a₁] = C a₁ * X + C a₀ := by
  rw [intListToPoly_cons, intListToPoly_cons, intListToPoly_nil, mul_zero, add_zero]; ring

/-- Explicit polynomial expansion of `intListToPoly [a₀, a₁, a₂]`. -/
theorem intListToPoly_three (a₀ a₁ a₂ : ℤ) :
    intListToPoly [a₀, a₁, a₂] = C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  rw [intListToPoly_cons, intListToPoly_two]; ring

/-- Explicit polynomial expansion of `intListToPoly [a₀, a₁, a₂, a₃]`. -/
theorem intListToPoly_four (a₀ a₁ a₂ a₃ : ℤ) :
    intListToPoly [a₀, a₁, a₂, a₃] = C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  rw [intListToPoly_cons, intListToPoly_three]; ring

/-- Explicit polynomial expansion of `intListToPoly [a₀, a₁, a₂, a₃, a₄]`. -/
theorem intListToPoly_five (a₀ a₁ a₂ a₃ a₄ : ℤ) :
    intListToPoly [a₀, a₁, a₂, a₃, a₄] =
      C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  rw [intListToPoly_cons, intListToPoly_four]; ring

/-- Membership in `cantorPolySet n k` from computable list checks (`listGcd`, positive leading
coefficient, `isIrredSmallBool`, length, and coefficient `l¹`-sum). -/
theorem intListToPoly_mem_cantorPolySet {n k : ℕ} {l : List ℤ} (hgcd : listGcd l = 1)
    (hlc : 0 < l.getLastD 0) (hirr : isIrredSmallBool l = true) (hlen : l.length = k + 1)
    (hsum : (l.map Int.natAbs).sum + k - 1 = n) : intListToPoly l ∈ cantorPolySet n k := by
  rw [mem_cantorPolySet]
  have hdeg : (intListToPoly l).natDegree = k := by
    rw [natDegree_intListToPoly_of_getLastD_pos hlc, hlen, Nat.add_sub_cancel]
  refine ⟨isPrimitive_intListToPoly_of_listGcd hgcd,
    (leadingCoeff_intListToPoly_of_getLastD_pos hlc).symm ▸ hlc,
    irreducible_intListToPoly_of_isIrredSmallBool hirr, hdeg, ?_⟩
  have hsum_eq : ((List.range (k + 1)).map fun j ↦ ((intListToPoly l).coeff j).natAbs).sum =
      (l.map Int.natAbs).sum := by
    rw [← hlen]
    congr 1
    exact List.ext_getElem (by simp) fun j hj _ ↦ by
      simp [coeff_intListToPoly, List.getElem?_eq_getElem (by simpa using hj)]
  rw [cantorHeightPoly_def, hdeg, cantorK_def, hdeg, ← list_range_map_sum_eq_finset, hsum_eq,
    hsum]

/-- Insertion of `a : ℕ` into a descending list of natural numbers. -/
@[expose] def sortDescIns (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | y :: ys => if y ≤ a then a :: y :: ys else y :: sortDescIns a ys

/-- Descending insertion sort on `List ℕ`. -/
@[expose] def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => sortDescIns x (sortDesc xs)

private lemma perm_sortDesc_ins (x : ℕ) : ∀ l, List.Perm (sortDescIns x l) (x :: l)
  | [] => .refl _
  | y :: ys => by
    rw [sortDescIns]
    split_ifs
    · exact .refl _
    · exact ((perm_sortDesc_ins x ys).cons y).trans (.swap _ _ _)

private lemma perm_sortDesc : ∀ l, List.Perm (sortDesc l) l
  | [] => .refl _
  | x :: xs => (perm_sortDesc_ins x _).trans ((perm_sortDesc xs).cons x)

private lemma pw_sortDesc_ins (x : ℕ) :
    ∀ {l}, l.Pairwise (· ≥ ·) → (sortDescIns x l).Pairwise (· ≥ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    rw [sortDescIns]; split_ifs with hle
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun h1 ↦ h1 ▸ hle)
        fun hm ↦ ((List.pairwise_cons.mp h).1 z hm).trans hle, h⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, pw_sortDesc_ins x (List.pairwise_cons.mp h).2⟩
      exact (List.mem_cons.mp ((perm_sortDesc_ins x ys).mem_iff.mp hz)).elim
        (fun h1 ↦ by subst h1; omega) ((List.pairwise_cons.mp h).1 z)

private lemma pw_sortDesc : ∀ l, (sortDesc l).Pairwise (· ≥ ·)
  | [] => .nil
  | x :: xs => pw_sortDesc_ins x (pw_sortDesc xs)

private lemma sortDesc_eq_insertionSort (l : List ℕ) :
    sortDesc l = l.insertionSort (· ≥ ·) :=
  ((perm_sortDesc l).trans (List.perm_insertionSort (· ≥ ·) l).symm).eq_of_pairwise'
    (pw_sortDesc l) (List.pairwise_insertionSort (· ≥ ·) l)

private def compositionBlocksList : ℕ → List (List ℕ)
  | 0 => [[]]
  | K + 1 => (List.range (K + 1)).flatMap fun j ↦
      (compositionBlocksList (K + 1 - (j + 1))).map ((j + 1) :: ·)

private lemma mem_compositionBlocksList_iff :
    ∀ {K : ℕ} {bs : List ℕ}, bs ∈ compositionBlocksList K ↔ (∀ i ∈ bs, 0 < i) ∧ bs.sum = K
  | 0, [] => by simp [compositionBlocksList]
  | 0, a :: t => by
    simp only [compositionBlocksList, List.mem_singleton, reduceCtorEq, false_iff, not_and]
    intro hp hs
    have ha := hp a (by simp)
    simp only [List.sum_cons] at hs
    omega
  | K + 1, bs => by
    rw [compositionBlocksList]
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, _, t, ht, rfl⟩
      have iht := (mem_compositionBlocksList_iff (K := K + 1 - (j + 1)) (bs := t)).mp ht
      exact ⟨fun i hi ↦ (List.mem_cons.mp hi).elim (fun h ↦ by omega) (iht.1 i),
        by simp [iht.2]; omega⟩
    · rintro ⟨hpos, hsum⟩
      cases bs with
      | nil => simp at hsum
      | cons a t =>
        have ha : 0 < a := hpos a (by simp)
        have hle : a ≤ K + 1 := by simp only [List.sum_cons] at hsum; omega
        refine ⟨a - 1, by omega, t, (mem_compositionBlocksList_iff (K := K + 1 - (a - 1 + 1))
          (bs := t)).mpr ⟨fun i hi ↦ hpos i (List.mem_cons_of_mem _ hi),
            by simp only [List.sum_cons] at hsum; omega⟩, by simp; omega⟩

private lemma nodup_compositionBlocksList : ∀ K : ℕ, (compositionBlocksList K).Nodup
  | 0 => by simp [compositionBlocksList]
  | K + 1 => by
    rw [compositionBlocksList, List.nodup_flatMap]
    refine ⟨fun j _ ↦ (nodup_compositionBlocksList _).map fun _ _ h ↦ (List.cons.inj h).2,
      List.nodup_range.imp fun {j₁ j₂} hne ↦ ?_⟩
    dsimp only [Function.onFun]; rw [List.disjoint_left]; rintro _ h1 h2
    rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨_, _, h2'⟩
    exact hne (by have := (List.cons.inj h2').1; omega)

private lemma cbl_zero : compositionBlocksList 0 = [[]] := by simp [compositionBlocksList]
private lemma cbl_one : compositionBlocksList 1 = [[1]] := by
  rw [compositionBlocksList]; simp [cbl_zero]
private lemma cbl_two : compositionBlocksList 2 = [[1, 1], [2]] := by
  rw [compositionBlocksList]; simp [List.range_succ, cbl_zero, cbl_one]
private lemma cbl_three : compositionBlocksList 3 = [[1, 1, 1], [1, 2], [2, 1], [3]] := by
  rw [compositionBlocksList]; simp [List.range_succ, cbl_zero, cbl_one, cbl_two]
private lemma cbl_four : compositionBlocksList 4 =
    [[1, 1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 3], [2, 1, 1], [2, 2], [3, 1], [4]] := by
  rw [compositionBlocksList]; simp [List.range_succ, cbl_zero, cbl_one, cbl_two, cbl_three]
private lemma cbl_five : compositionBlocksList 5 =
    [[1, 1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 2, 1], [1, 1, 3], [1, 2, 1, 1], [1, 2, 2],
     [1, 3, 1], [1, 4], [2, 1, 1, 1], [2, 1, 2], [2, 2, 1], [2, 3], [3, 1, 1], [3, 2],
     [4, 1], [5]] := by
  rw [compositionBlocksList]
  simp [List.range_succ, cbl_zero, cbl_one, cbl_two, cbl_three, cbl_four]
private lemma cbl_six : compositionBlocksList 6 =
    [[1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 1, 1, 2, 1], [1, 1, 1, 3], [1, 1, 2, 1, 1],
     [1, 1, 2, 2], [1, 1, 3, 1], [1, 1, 4], [1, 2, 1, 1, 1], [1, 2, 1, 2], [1, 2, 2, 1],
     [1, 2, 3], [1, 3, 1, 1], [1, 3, 2], [1, 4, 1], [1, 5], [2, 1, 1, 1, 1], [2, 1, 1, 2],
     [2, 1, 2, 1], [2, 1, 3], [2, 2, 1, 1], [2, 2, 2], [2, 3, 1], [2, 4], [3, 1, 1, 1],
     [3, 1, 2], [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] := by
  rw [compositionBlocksList]
  simp [List.range_succ, cbl_zero, cbl_one, cbl_two, cbl_three, cbl_four, cbl_five]

end SharedPolyHelpers

section RemarkA

/-- A partition `p : K.Partition` is relatively prime when the GCD of its parts equals `1`
(OEIS A000837). -/
@[expose] def IsRelPrimePartition {K : ℕ} (p : K.Partition) : Prop :=
  p.parts.fold Nat.gcd 0 = 1

/-- Unfolding characterization of `IsRelPrimePartition`. -/
theorem isRelPrimePartition_iff {K : ℕ} (p : K.Partition) :
    IsRelPrimePartition p ↔ p.parts.fold Nat.gcd 0 = 1 := Iff.rfl

/-- Decidability of `IsRelPrimePartition`. -/
instance instDecidablePredIsRelPrimePartition {K : ℕ} :
    DecidablePred (@IsRelPrimePartition K) :=
  fun p ↦ inferInstanceAs (Decidable (p.parts.fold Nat.gcd 0 = 1))

/-- A composition `c : Composition K` is relatively prime when the GCD of its blocks equals `1`
(OEIS A000740). -/
@[expose] def IsRelPrimeComposition {K : ℕ} (c : Composition K) : Prop :=
  c.blocks.foldr Nat.gcd 0 = 1

/-- Unfolding characterization of `IsRelPrimeComposition`. -/
theorem isRelPrimeComposition_iff {K : ℕ} (c : Composition K) :
    IsRelPrimeComposition c ↔ c.blocks.foldr Nat.gcd 0 = 1 := Iff.rfl

/-- Decidability of `IsRelPrimeComposition`. -/
instance instDecidablePredIsRelPrimeComposition {K : ℕ} :
    DecidablePred (@IsRelPrimeComposition K) :=
  fun c ↦ inferInstanceAs (Decidable (c.blocks.foldr Nat.gcd 0 = 1))

/-- A composition of `K` is relatively prime iff its underlying partition
`Nat.Partition.ofComposition K c` is relatively prime. -/
theorem isRelPrimeComposition_iff_ofComposition {K : ℕ} (c : Composition K) :
    IsRelPrimeComposition c ↔ IsRelPrimePartition (Nat.Partition.ofComposition K c) := by
  rw [isRelPrimeComposition_iff, isRelPrimePartition_iff, Nat.Partition.ofComposition_parts,
    Multiset.coe_fold_r]

/-- For `1 ≤ K`, the indiscrete one-part partition `{K}` has part-GCD `gcd(K) = K`. -/
theorem indiscrete_parts_fold_gcd {K : ℕ} (hK : 1 ≤ K) :
    (Nat.Partition.indiscrete K).parts.fold Nat.gcd 0 = K := by
  rw [Nat.Partition.indiscrete_parts (by omega), Multiset.fold_singleton, Nat.gcd_zero_right]

/-- For `1 ≤ K`, `Nat.Partition.indiscrete K` is relatively prime iff `K = 1`. -/
theorem isRelPrimePartition_indiscrete_iff {K : ℕ} (hK : 1 ≤ K) :
    IsRelPrimePartition (Nat.Partition.indiscrete K) ↔ K = 1 := by
  rw [isRelPrimePartition_iff, indiscrete_parts_fold_gcd hK]

private lemma relPrimePartitionCount_eq_computable (K : ℕ) :
    (Finset.univ.filter (@IsRelPrimePartition K)).card =
      (((compositionBlocksList K).map sortDesc).dedup.filter
        fun bs ↦ bs.foldr Nat.gcd 0 == 1).length := by
  classical
  rw [← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)]
  refine Finset.card_bij (fun p _ ↦ sortDesc p.parts.toList) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRelPrimePartition_iff] at hp
    rw [List.mem_toFinset]
    refine List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_map.mpr
      ⟨p.parts.toList, (mem_compositionBlocksList_iff).mpr
        ⟨fun i hi ↦ p.parts_pos (Multiset.mem_toList.mp hi), by simpa using p.parts_sum⟩,
        rfl⟩), ?_⟩
    rw [beq_iff_eq, ← Multiset.coe_fold_r,
      show (sortDesc p.parts.toList : Multiset ℕ) = p.parts from
        (Multiset.coe_eq_coe.mpr (perm_sortDesc _)).trans (Multiset.coe_toList _), hp]
  · intro p₁ _ p₂ _ heq
    exact Nat.Partition.ext <| (Multiset.coe_toList _).symm.trans <|
      (Multiset.coe_eq_coe.mpr (perm_sortDesc _)).symm.trans <|
      (congrArg ((↑) : List ℕ → Multiset ℕ) heq).trans <|
      (Multiset.coe_eq_coe.mpr (perm_sortDesc _)).trans (Multiset.coe_toList _)
  · intro bs hbs
    rw [List.mem_toFinset, List.mem_filter, List.mem_dedup, List.mem_map] at hbs
    rcases hbs with ⟨⟨bs₀, hbs₀, rfl⟩, hgcd⟩
    obtain ⟨hpos, hsum⟩ := (mem_compositionBlocksList_iff).mp hbs₀
    have hperm := perm_sortDesc bs₀
    refine ⟨⟨sortDesc bs₀, fun hi ↦ hpos _ (hperm.mem_iff.mp hi),
        by rw [Multiset.sum_coe, hperm.sum_eq, hsum]⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRelPrimePartition_iff,
           Multiset.coe_fold_r]
         exact beq_iff_eq.mp hgcd,
      ((perm_sortDesc _).trans (Multiset.coe_eq_coe.mp (Multiset.coe_toList _))).eq_of_pairwise'
        (pw_sortDesc _) (pw_sortDesc _)⟩

private lemma relPrimeCompositionCount_eq_computable (K : ℕ) :
    (Finset.univ.filter (@IsRelPrimeComposition K)).card =
      ((compositionBlocksList K).filter fun bs ↦ bs.foldr Nat.gcd 0 == 1).length := by
  rw [← List.toFinset_card_of_nodup ((nodup_compositionBlocksList K).filter _)]
  refine Finset.card_bij (fun c _ ↦ c.blocks) ?_ (fun _ _ _ _ ↦ Composition.ext) ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRelPrimeComposition_iff] at hc
    rw [List.mem_toFinset, List.mem_filter, mem_compositionBlocksList_iff, beq_iff_eq]
    exact ⟨⟨fun i hi ↦ c.blocks_pos hi, c.blocks_sum⟩, hc⟩
  · intro bs hbs
    rw [List.mem_toFinset, List.mem_filter, mem_compositionBlocksList_iff, beq_iff_eq] at hbs
    exact ⟨⟨bs, fun hi ↦ hbs.1.1 _ hi, hbs.1.2⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRelPrimeComposition_iff,
           hbs.2], rfl⟩

/-- Number of relatively prime partitions of `K` (OEIS A000837). -/
@[expose] noncomputable def relPrimePartitionCount (K : ℕ) : ℕ :=
  (Finset.univ.filter (@IsRelPrimePartition K)).card

/-- Unfolding lemma for `relPrimePartitionCount`. -/
theorem relPrimePartitionCount_def (K : ℕ) :
    relPrimePartitionCount K = (Finset.univ.filter (@IsRelPrimePartition K)).card := rfl

/-- Initial values of `relPrimePartitionCount K` (OEIS A000837) for `K = 1..6`:
`[1, 1, 2, 3, 6, 7]`. -/
theorem relPrimePartitionCount_initial :
    [1, 2, 3, 4, 5, 6].map relPrimePartitionCount = [1, 1, 2, 3, 6, 7] := by
  simp only [List.map_cons, List.map_nil, relPrimePartitionCount_def,
    relPrimePartitionCount_eq_computable, cbl_one, cbl_two, cbl_three, cbl_four, cbl_five,
    cbl_six, sortDesc, sortDescIns]
  decide

/-- Number of relatively prime compositions of `K` (OEIS A000740). -/
@[expose] noncomputable def relPrimeCompositionCount (K : ℕ) : ℕ :=
  (Finset.univ.filter (@IsRelPrimeComposition K)).card

/-- Unfolding lemma for `relPrimeCompositionCount`. -/
theorem relPrimeCompositionCount_def (K : ℕ) :
    relPrimeCompositionCount K = (Finset.univ.filter (@IsRelPrimeComposition K)).card := rfl

/-- Initial values of `relPrimeCompositionCount K` (OEIS A000740) for `K = 1..6`:
`[1, 1, 3, 6, 15, 27]`. -/
theorem relPrimeCompositionCount_initial :
    [1, 2, 3, 4, 5, 6].map relPrimeCompositionCount = [1, 1, 3, 6, 15, 27] := by
  simp only [List.map_cons, List.map_nil, relPrimeCompositionCount_def,
    relPrimeCompositionCount_eq_computable, cbl_one, cbl_two, cbl_three, cbl_four, cbl_five,
    cbl_six]
  decide

/-- Coefficient absolute values `[|a_k|, |a_{k-1}|, ..., |a_0|]` of `P : ℤ[X]` ordered by falling
powers of `X`. -/
@[expose] noncomputable def fallingAbsCoeffs (P : ℤ[X]) : List ℕ :=
  (List.range (P.natDegree + 1)).reverse.map fun j ↦ (P.coeff j).natAbs

/-- Unfolding lemma for `fallingAbsCoeffs`. -/
theorem fallingAbsCoeffs_def (P : ℤ[X]) :
    fallingAbsCoeffs P = (List.range (P.natDegree + 1)).reverse.map fun j ↦ (P.coeff j).natAbs :=
  rfl

/-- Computes `fallingAbsCoeffs (intListToPoly l)` explicitly when `0 < l.getLastD 0`. -/
theorem fallingAbsCoeffs_intListToPoly {l : List ℤ} (hl : 0 < l.getLastD 0) :
    fallingAbsCoeffs (intListToPoly l) = (l.map Int.natAbs).reverse := by
  have hlne : l ≠ [] := fun h0 ↦ by simp [h0] at hl
  rw [fallingAbsCoeffs_def, natDegree_intListToPoly_of_getLastD_pos hl,
    Nat.sub_add_cancel (List.length_pos_iff.mpr hlne), List.map_reverse]
  congr 1
  exact List.ext_getElem (by simp) fun j hj _ ↦ by
    simp [coeff_intListToPoly, List.getElem?_eq_getElem (by simpa using hj)]

/-- Filtering positive entries of `fallingAbsCoeffs P` sums to `cantorK P`. -/
theorem fallingAbsCoeffs_filter_pos_sum (P : ℤ[X]) :
    ((fallingAbsCoeffs P).filter (0 < ·)).sum = cantorK P := by
  rw [list_filter_pos_sum, fallingAbsCoeffs_def, List.map_reverse, List.sum_reverse,
    list_range_map_sum_eq_finset, cantorK_def]

/-- For any primitive polynomial `P`, the positive entries of `fallingAbsCoeffs P` have GCD `1`. -/
theorem fallingAbsCoeffs_filter_pos_gcd_of_isPrimitive {P : ℤ[X]} (hprim : P.IsPrimitive) :
    ((fallingAbsCoeffs P).filter (0 < ·)).foldr Nat.gcd 0 = 1 := by
  rw [list_filter_pos_foldr_gcd]; set g := (fallingAbsCoeffs P).foldr Nat.gcd 0
  have hdvd : C (g : ℤ) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]; intro j
    by_cases hj : j < P.natDegree + 1
    · exact Int.natCast_dvd.mpr (foldr_gcd_dvd_of_mem
        (List.mem_map.mpr ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj), rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero _
  simpa using Int.isUnit_iff_natAbs_eq.mp (hprim (g : ℤ) hdvd)

/-- Canonical relatively prime composition of `cantorK P` attached to `P ∈ cantorPolySet n k`. -/
@[expose] noncomputable def polyRelPrimeComposition {n k : ℕ} {P : ℤ[X]}
    (hP : P ∈ cantorPolySet n k) :
    {c : Composition (cantorK P) // IsRelPrimeComposition c} :=
  ⟨{ blocks := (fallingAbsCoeffs P).filter (0 < ·)
     blocks_pos := fun hi ↦ by simpa using (List.mem_filter.mp hi).2
     blocks_sum := fallingAbsCoeffs_filter_pos_sum P },
   (isRelPrimeComposition_iff _).mpr
     (fallingAbsCoeffs_filter_pos_gcd_of_isPrimitive (mem_cantorPolySet.mp hP).1)⟩

/-- Blocks of `polyRelPrimeComposition hP` equal `(fallingAbsCoeffs P).filter (0 < ·)`. -/
@[simp] theorem polyRelPrimeComposition_blocks {n k : ℕ} {P : ℤ[X]}
    (hP : P ∈ cantorPolySet n k) :
    (polyRelPrimeComposition hP).1.blocks = (fallingAbsCoeffs P).filter (0 < ·) := rfl

end RemarkA

section RemarkG

/-- Recorded composition of `P : ℤ[X]` in falling powers of `X`: omits zeros when `m ≤ 2`,
retains all `k + 1` entries when `m ≥ 3`. -/
@[expose] noncomputable def recordedComposition (P : ℤ[X]) : List ℕ :=
  let pos := (fallingAbsCoeffs P).filter (0 < ·)
  if pos.length ≤ 2 then pos else fallingAbsCoeffs P

/-- Unfolding lemma for `recordedComposition`. -/
theorem recordedComposition_def (P : ℤ[X]) :
    recordedComposition P =
      let pos := (fallingAbsCoeffs P).filter (0 < ·)
      if pos.length ≤ 2 then pos else fallingAbsCoeffs P := rfl

/-- Computable recorded composition of a little-endian integer polynomial list `l`. -/
@[expose] def recordedListComposition (l : List ℤ) : List ℕ :=
  let falling := (l.map Int.natAbs).reverse
  let pos := falling.filter (0 < ·)
  if pos.length ≤ 2 then pos else falling

/-- When `0 < l.getLastD 0`, `recordedComposition (intListToPoly l)` equals
`recordedListComposition l`. -/
theorem recordedComposition_intListToPoly {l : List ℤ} (hl : 0 < l.getLastD 0) :
    recordedComposition (intListToPoly l) = recordedListComposition l := by
  rw [recordedComposition_def, recordedListComposition, fallingAbsCoeffs_intListToPoly hl]

/-- When `P : ℤ[X]` has `m ≥ 3` positive parts, `recordedComposition P` has length
`P.natDegree + 1` and `P.natDegree + 1 - m` zero parts. -/
theorem recordedComposition_length_and_count_zero {P : ℤ[X]}
    (hm : 3 ≤ ((fallingAbsCoeffs P).filter (0 < ·)).length) :
    (recordedComposition P).length = P.natDegree + 1 ∧
      (recordedComposition P).count 0 =
        P.natDegree + 1 - ((fallingAbsCoeffs P).filter (0 < ·)).length := by
  have hrec : recordedComposition P = fallingAbsCoeffs P := by
    rw [recordedComposition_def]; exact ite_eq_right (by omega)
  have hlen : (fallingAbsCoeffs P).length = P.natDegree + 1 := by simp [fallingAbsCoeffs_def]
  have := list_length_eq_filter_pos_add_count_zero (fallingAbsCoeffs P)
  rw [hrec]; exact ⟨hlen, by omega⟩

/-- Whenever `P : ℤ[X]` has at most two positive parts (`m ≤ 2`), `0` is omitted from
`recordedComposition P`. -/
theorem zero_notMem_recordedComposition_of_pos_le_two {P : ℤ[X]}
    (hm : ((fallingAbsCoeffs P).filter (0 < ·)).length ≤ 2) :
    0 ∉ recordedComposition P := by
  rw [recordedComposition_def, ite_eq_left hm]
  intro hz
  exact absurd (List.mem_filter.mp hz).2 (by decide)

/-- Among `P ∈ cantorPolySet n k`, a single positive part (`m = 1`) occurs iff `n = 1`, `k = 1`,
`P = X`, with `recordedComposition X = [1]`. -/
theorem filter_pos_fallingAbsCoeffs_length_eq_one_iff {n k : ℕ} {P : ℤ[X]} :
    (P ∈ cantorPolySet n k ∧ ((fallingAbsCoeffs P).filter (0 < ·)).length = 1) ↔
      n = 1 ∧ k = 1 ∧ P = X ∧ recordedComposition P = [1] := by
  have hX : (X : ℤ[X]) = intListToPoly [0, 1] := by rw [intListToPoly_two]; simp
  refine ⟨?_, ?_⟩
  · rintro ⟨hP, hm⟩; obtain ⟨hprim, hlc, hirr, hdeg, hht⟩ := mem_cantorPolySet.mp hP
    have hk0 : k ≠ 0 := fun h0 ↦ by
      subst h0; rw [eq_C_of_natDegree_eq_zero hdeg] at hprim hirr
      exact hirr.not_isUnit (isUnit_C.mpr (hprim (P.coeff 0) dvd_rfl))
    have hk_lt2 : k < 2 := by
      by_contra hk2
      have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ by
        obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0; have hd := congrArg natDegree hQ
        rw [hdeg, natDegree_mul X_ne_zero (right_ne_zero_of_mul (hQ ▸ hirr.ne_zero)),
          natDegree_X] at hd
        exact not_irreducible_of_mul_linear hQ natDegree_X (by omega) hirr
      have hcnt := list_length_eq_filter_pos_add_count_zero (fallingAbsCoeffs P)
      have hlen : (fallingAbsCoeffs P).length = k + 1 := by simp [fallingAbsCoeffs_def, hdeg]
      have hpk : 0 < (P.coeff k).natAbs := by
        rw [← hdeg, coeff_natDegree]; exact Int.natAbs_pos.mpr hlc.ne'
      have hp0 : 0 < (P.coeff 0).natAbs := Int.natAbs_pos.mpr hc0
      have hsplit : fallingAbsCoeffs P = [(P.coeff k).natAbs] ++
          ((List.range (k - 1)).reverse.map fun i ↦ (P.coeff (i + 1)).natAbs) ++
          [(P.coeff 0).natAbs] := by
        rw [fallingAbsCoeffs_def, hdeg, List.range_succ, List.reverse_append,
          List.reverse_singleton, List.map_append, List.map_singleton,
          show k = (k - 1) + 1 by omega, List.range_succ_eq_map, List.reverse_cons,
          List.map_append, List.map_singleton, List.map_reverse, List.map_map,
          ← List.append_assoc]
        simp [Function.comp_def]
      have hsub : (fallingAbsCoeffs P).count 0 ≤ k - 1 := by
        rw [hsplit, List.count_append, List.count_append, List.count_singleton,
          List.count_singleton, beq_eq_false_iff_ne.mpr hpk.ne',
          beq_eq_false_iff_ne.mpr hp0.ne']
        have hcle : ((List.range (k - 1)).reverse.map fun i ↦
            (P.coeff (i + 1)).natAbs).count 0 ≤
            ((List.range (k - 1)).reverse.map fun i ↦
              (P.coeff (i + 1)).natAbs).length := List.count_le_length
        simp only [List.length_map, List.length_reverse, List.length_range] at hcle
        simpa using hcle
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    have hn_pos : 1 ≤ n := by rw [← hht]; exact one_le_cantorHeightPoly (by omega)
    have hn1 : n = 1 := by
      by_contra hn_ne
      obtain ⟨a₁, a₀, ha₁, ha₀, _, _, rfl⟩ := (mem_cantorPolySet_one_iff (n := n) (by omega)).mp hP
      rw [← intListToPoly_two,
        fallingAbsCoeffs_intListToPoly (by simpa [List.getLastD] using ha₁)] at hm
      simp [Int.natAbs_pos.mpr ha₁.ne', Int.natAbs_pos.mpr ha₀] at hm
    subst hn1
    have hPX : P = X := by rwa [cantorPolySet_one_one, Set.mem_singleton_iff] at hP
    subst hPX
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [recordedComposition_def, hX, fallingAbsCoeffs_intListToPoly (by decide)]; rfl
  · rintro ⟨rfl, rfl, rfl, _⟩
    refine ⟨by simp [cantorPolySet_one_one], ?_⟩
    rw [hX, fallingAbsCoeffs_intListToPoly (by decide)]; rfl

/-- No Cantor polynomial `P ∈ cantorPolySet n k` with `n ≤ 4` or `k ≤ 2` has `0` in
`recordedComposition P`. -/
theorem zero_notMem_recordedComposition_of_small {n k : ℕ} {P : ℤ[X]}
    (hP : P ∈ cantorPolySet n k) (hsmall : n ≤ 4 ∨ k ≤ 2) : 0 ∉ recordedComposition P := by
  intro hz; obtain ⟨_, _, _, hdeg, hht⟩ := mem_cantorPolySet.mp hP
  set pos := (fallingAbsCoeffs P).filter (0 < ·)
  by_cases hle : pos.length ≤ 2
  · exact absurd hz (zero_notMem_recordedComposition_of_pos_le_two hle)
  · rw [recordedComposition_def, ite_eq_right hle] at hz
    have hc0 : 1 ≤ (fallingAbsCoeffs P).count 0 := List.count_pos_iff.mpr hz
    have hcnt := list_length_eq_filter_pos_add_count_zero (fallingAbsCoeffs P)
    have hlen : (fallingAbsCoeffs P).length = k + 1 := by simp [fallingAbsCoeffs_def, hdeg]
    have hpos_le_k : pos.length ≤ cantorK P := by
      rw [← fallingAbsCoeffs_filter_pos_sum P]
      exact list_length_le_sum_of_pos fun x hx ↦ by simpa using (List.mem_filter.mp hx).2
    have hK_eq : cantorK P + k - 1 = n := by rw [cantorHeightPoly_def, hdeg] at hht; exact hht
    have : pos.length = ((fallingAbsCoeffs P).filter (0 < ·)).length := rfl
    omega

/-- At `n = 5, k = 3`, `X^3 + s₂ X^2 + s₀` (`[1, 1, 0, 1]`) and `X^3 + s₁ X + s₀`
(`[1, 0, 1, 1]`) qualify for all four sign pairs. -/
theorem first_recorded_zero_instances_five_three {s₁ s₂ s₀ : ℤ} (hs₁ : s₁ ∈ ({1, -1} : Set ℤ))
    (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) (hs₀ : s₀ ∈ ({1, -1} : Set ℤ)) :
    (X ^ 3 + C s₂ * X ^ 2 + C s₀) ∈ cantorPolySet 5 3 ∧
      recordedComposition (X ^ 3 + C s₂ * X ^ 2 + C s₀) = [1, 1, 0, 1] ∧
      (X ^ 3 + C s₁ * X + C s₀) ∈ cantorPolySet 5 3 ∧
      recordedComposition (X ^ 3 + C s₁ * X + C s₀) = [1, 0, 1, 1] := by
  have hP1 : X ^ 3 + C s₂ * X ^ 2 + C s₀ = intListToPoly [s₀, 0, s₂, 1] := by
    rw [intListToPoly_four]; simp
  have hP2 : X ^ 3 + C s₁ * X + C s₀ = intListToPoly [s₀, s₁, 0, 1] := by
    rw [intListToPoly_four]; simp
  rw [hP1, hP2]; refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hs₂ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;>
      exact intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl
  · rcases hs₂ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;>
      (rw [recordedComposition_intListToPoly (by decide)]; rfl)
  · rcases hs₁ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;>
      exact intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl
  · rcases hs₁ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;>
      (rw [recordedComposition_intListToPoly (by decide)]; rfl)

end RemarkG

section RemarksHIJ

/-- Distinct real roots of any integer polynomial `P`, sorted by `(· ≤ ·)`, form a strictly
increasing list. -/
theorem sorted_real_roots_pairwise_lt (P : ℤ[X]) :
    ((P.map (Int.castRingHom ℝ)).roots.toFinset.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((P.map (Int.castRingHom ℝ)).roots.toFinset).sortedLT_sort.pairwise

/-- Cantor-Lang composition ordering on recorded compositions `c₁, c₂ : List ℕ`. -/
@[expose] def compOrderLe (c₁ c₂ : List ℕ) : Prop :=
  let pos₁ := c₁.filter (0 < ·); let pos₂ := c₂.filter (0 < ·)
  let part₁ := pos₁.insertionSort (· ≥ ·); let part₂ := pos₂.insertionSort (· ≥ ·)
  pos₁.length < pos₂.length ∨ (pos₁.length = pos₂.length ∧ (List.Lex (· < ·) part₂ part₁ ∨
    (part₁ = part₂ ∧ (List.Lex (· < ·) pos₂ pos₁ ∨
      (pos₁ = pos₂ ∧ (List.Lex (· < ·) c₂ c₁ ∨ c₁ = c₂))))))

/-- Unfolding lemma for `compOrderLe`. -/
theorem compOrderLe_def (c₁ c₂ : List ℕ) :
    compOrderLe c₁ c₂ = (let pos₁ := c₁.filter (0 < ·); let pos₂ := c₂.filter (0 < ·)
      let part₁ := pos₁.insertionSort (· ≥ ·); let part₂ := pos₂.insertionSort (· ≥ ·)
      pos₁.length < pos₂.length ∨ (pos₁.length = pos₂.length ∧ (List.Lex (· < ·) part₂ part₁ ∨
        (part₁ = part₂ ∧ (List.Lex (· < ·) pos₂ pos₁ ∨
          (pos₁ = pos₂ ∧ (List.Lex (· < ·) c₂ c₁ ∨ c₁ = c₂))))))) := rfl

/-- Computable strict lexicographical order on `List ℕ`. -/
@[expose] def listLexLtBool : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => decide (a < b) || (a == b && listLexLtBool xs ys)

private lemma listLexLtBool_eq_true_iff :
    ∀ l₁ l₂ : List ℕ, listLexLtBool l₁ l₂ = true ↔ List.Lex (· < ·) l₁ l₂
  | [], [] => by simp [listLexLtBool]
  | [], _ :: _ => by simp [listLexLtBool]
  | _ :: _, [] => by simp [listLexLtBool]
  | a :: xs, b :: ys => by
    simp only [listLexLtBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (hab | ⟨rfl, hrest⟩)
      · exact List.Lex.rel hab
      · exact List.Lex.cons ((listLexLtBool_eq_true_iff xs ys).mp hrest)
    · intro h
      cases h with
      | rel hab => exact Or.inl hab
      | cons hrest => exact Or.inr ⟨rfl, (listLexLtBool_eq_true_iff xs ys).mpr hrest⟩

/-- Computable boolean decision procedure for `compOrderLe`. -/
@[expose] def compOrderBool (c₁ c₂ : List ℕ) : Bool :=
  let pos₁ := c₁.filter (0 < ·)
  let pos₂ := c₂.filter (0 < ·)
  let part₁ := sortDesc pos₁
  let part₂ := sortDesc pos₂
  decide (pos₁.length < pos₂.length) ||
    (decide (pos₁.length = pos₂.length) &&
      (listLexLtBool part₂ part₁ ||
        (decide (part₁ = part₂) &&
          (listLexLtBool pos₂ pos₁ ||
            (decide (pos₁ = pos₂) && (listLexLtBool c₂ c₁ || decide (c₁ = c₂)))))))

/-- Equivalence between `compOrderLe` and `compOrderBool`. -/
theorem compOrderLe_iff_compOrderBool (c₁ c₂ : List ℕ) :
    compOrderLe c₁ c₂ ↔ compOrderBool c₁ c₂ = true := by
  dsimp only [compOrderLe_def, compOrderBool]
  rw [← sortDesc_eq_insertionSort (c₁.filter (0 < ·)),
    ← sortDesc_eq_insertionSort (c₂.filter (0 < ·))]
  simp [listLexLtBool_eq_true_iff]

/-- Decidability of `compOrderLe`. -/
instance instDecidableRelCompOrderLe : DecidableRel compOrderLe :=
  fun c₁ c₂ ↦ decidable_of_iff (compOrderBool c₁ c₂ = true)
    (compOrderLe_iff_compOrderBool c₁ c₂).symm

/-- Precedence examples: `[3, 1, 1]` precedes `[2, 2, 1]` and `[1, 1, 0, 1]` precedes
`[1, 0, 1, 1]`. -/
theorem compOrderLe_examples :
    (compOrderLe [3, 1, 1] [2, 2, 1] ∧ ¬ compOrderLe [2, 2, 1] [3, 1, 1]) ∧
      (compOrderLe [1, 1, 0, 1] [1, 0, 1, 1] ∧ ¬ compOrderLe [1, 0, 1, 1] [1, 1, 0, 1]) := by
  decide

/-- Sign-reflection operator `(-1)^{deg P} P(-X)` pairing `ω` with `-ω`. -/
@[expose] noncomputable def signReflectPoly (P : ℤ[X]) : ℤ[X] :=
  (-1) ^ P.natDegree * P.comp (-X)

/-- Unfolding lemma for `signReflectPoly`. -/
theorem signReflectPoly_def (P : ℤ[X]) :
    signReflectPoly P = (-1) ^ P.natDegree * P.comp (-X) := rfl

private lemma signReflectPoly_natDegree (P : ℤ[X]) :
    (signReflectPoly P).natDegree = P.natDegree := by
  rw [signReflectPoly_def]; rcases Nat.even_or_odd P.natDegree with he | ho
  · rw [he.neg_one_pow, one_mul, natDegree_eq_of_degree_eq degree_comp_neg_X]
  · rw [ho.neg_one_pow, neg_one_mul, natDegree_neg, natDegree_eq_of_degree_eq degree_comp_neg_X]

private lemma signReflectPoly_coeff_natAbs (P : ℤ[X]) (j : ℕ) :
    ((signReflectPoly P).coeff j).natAbs = (P.coeff j).natAbs := by
  rw [signReflectPoly_def]; rcases Nat.even_or_odd P.natDegree with he | ho
  · rw [he.neg_one_pow, one_mul, coeff_comp_neg_X_int, Int.natAbs_mul, Int.natAbs_pow]; simp
  · rw [ho.neg_one_pow, neg_one_mul, coeff_neg, coeff_comp_neg_X_int, Int.natAbs_neg,
      Int.natAbs_mul, Int.natAbs_pow]; simp

/-- Sign reflection preserves `fallingAbsCoeffs` and `recordedComposition`. -/
@[simp] theorem recordedComposition_signReflectPoly (P : ℤ[X]) :
    recordedComposition (signReflectPoly P) = recordedComposition P := by
  have hfall : fallingAbsCoeffs (signReflectPoly P) = fallingAbsCoeffs P := by
    rw [fallingAbsCoeffs_def, fallingAbsCoeffs_def, signReflectPoly_natDegree]
    exact List.map_congr_left fun j _ ↦ signReflectPoly_coeff_natAbs P j
  rw [recordedComposition_def, recordedComposition_def, hfall]

/-- Sign reflection maps `cantorPolySet n k` into itself. -/
theorem signReflectPoly_mem_cantorPolySet {n k : ℕ} {P : ℤ[X]} (hP : P ∈ cantorPolySet n k) :
    signReflectPoly P ∈ cantorPolySet n k := by
  obtain ⟨hprim, hlc, hirr, hdeg, hht⟩ := mem_cantorPolySet.mp hP; rw [mem_cantorPolySet]
  have hcomp_irr : Irreducible (P.comp (-X)) := by
    rw [show P.comp (-X) = (Polynomial.algEquivAevalNegX : ℤ[X] ≃ₐ[ℤ] ℤ[X]) P from rfl]
    exact (MulEquiv.irreducible_iff _).mpr hirr
  have hQ_prim : (signReflectPoly P).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]; intro r hr; rw [C_dvd_iff_dvd_coeff] at hr
    refine hprim r ((C_dvd_iff_dvd_coeff r P).mpr fun j ↦ ?_)
    rw [← Int.natAbs_dvd_natAbs, ← signReflectPoly_coeff_natAbs]
    exact Int.natAbs_dvd_natAbs.mpr (hr j)
  refine ⟨hQ_prim, ?_, ?_, (signReflectPoly_natDegree P).trans hdeg, ?_⟩
  · rw [leadingCoeff, signReflectPoly_natDegree, signReflectPoly_def]
    rcases Nat.even_or_odd P.natDegree with he | ho
    · rw [he.neg_one_pow, one_mul, coeff_comp_neg_X_int, he.neg_one_pow, one_mul]; exact hlc
    · rw [ho.neg_one_pow, neg_one_mul, coeff_neg, coeff_comp_neg_X_int, ho.neg_one_pow]
      have : 0 < P.coeff P.natDegree := hlc; omega
  · rw [signReflectPoly_def]; rcases Nat.even_or_odd P.natDegree with he | ho
    · simpa [he.neg_one_pow] using hcomp_irr
    · have hass : Associated (P.comp (-X)) ((-1) ^ P.natDegree * P.comp (-X)) :=
        ⟨-1, by simp [ho.neg_one_pow]⟩
      exact hass.irreducible hcomp_irr
  · rw [signReflectPoly_def]; rcases Nat.even_or_odd P.natDegree with he | ho
    · rw [he.neg_one_pow, one_mul, cantorHeightPoly_comp_neg_X, hht]
    · rw [ho.neg_one_pow, neg_one_mul, cantorHeightPoly_neg, cantorHeightPoly_comp_neg_X, hht]

/-- Over any integral domain `R`, `x` is a root of `signReflectPoly P` iff `-x` is a root of `P`. -/
theorem aeval_signReflectPoly_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] (P : ℤ[X])
    (x : R) : aeval x (signReflectPoly P) = 0 ↔ aeval (-x) P = 0 := by
  rw [signReflectPoly_def, map_mul, map_pow, map_neg, map_one, aeval_comp, map_neg, aeval_X,
    mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- Computable sign reflection on little-endian coefficient lists `l : List ℤ`. -/
@[expose] def signReflectList (l : List ℤ) : List ℤ :=
  let sgn : ℤ := if (l.length - 1) % 2 = 0 then 1 else -1
  l.mapIdx fun j a ↦ (if j % 2 = 0 then sgn else -sgn) * a

/-- When `0 < l.getLastD 0`,
`signReflectPoly (intListToPoly l) = intListToPoly (signReflectList l)`. -/
theorem signReflectPoly_intListToPoly {l : List ℤ} (hl : 0 < l.getLastD 0) :
    signReflectPoly (intListToPoly l) = intListToPoly (signReflectList l) := by
  have hdeg : (intListToPoly l).natDegree = l.length - 1 :=
    natDegree_intListToPoly_of_getLastD_pos hl
  have hpow : ∀ k : ℕ, (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hmod : k % 2 = 0 := by omega
      rw [ite_eq_left hmod, hm, ← two_mul, pow_mul]; norm_num
    · have hmod : k % 2 ≠ 0 := by omega
      rw [ite_eq_right hmod, hm, pow_add, pow_mul]; norm_num
  ext j
  rw [signReflectPoly_def, hdeg, coeff_intListToPoly]
  have hsgn : (-1 : ℤ) ^ (l.length - 1) = if (l.length - 1) % 2 = 0 then 1 else -1 :=
    hpow (l.length - 1)
  have hneg1 : ((-1 : ℤ[X]) ^ (l.length - 1) * (intListToPoly l).comp (-X)).coeff j =
      (-1 : ℤ) ^ (l.length - 1) * ((intListToPoly l).comp (-X)).coeff j := by
    rw [show (-1 : ℤ[X]) ^ (l.length - 1) = C ((-1 : ℤ) ^ (l.length - 1)) by simp, coeff_C_mul]
  rw [hneg1, coeff_comp_neg_X_int, coeff_intListToPoly, hsgn, hpow j]
  simp only [signReflectList, List.getElem?_mapIdx]
  cases hj : l[j]? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.getD_some]
    split_ifs <;> ring

private lemma pairwise_rev_neg {l : List ℝ} (hl : l.Pairwise (· < ·)) :
    ((l.map (- ·)).reverse).Pairwise (· < ·) := by
  rw [List.pairwise_reverse, List.pairwise_map]
  exact hl.imp fun {a b} hab ↦ neg_lt_neg hab

/-- When `signReflectList l₁ = l₂` and both `bs₁`, `bs₂` are certified bracket lists, the roots
of `l₂` equal the negated roots of `l₁` in reversed order. -/
theorem map_bracketRoot_eq_neg_reverse_of_signReflectList
    {l₁ l₂ : List ℤ} {bs₁ bs₂ : List (ℤ × ℤ × ℕ)}
    (hl₁ : 0 < l₁.getLastD 0) (href : signReflectList l₁ = l₂)
    (hbs₁ : checkBracketsList l₁ bs₁ = true)
    (hbs₂ : checkBracketsList l₂ bs₂ = true) :
    (bs₂.map fun b ↦ bracketRoot l₂ b.1 b.2.1 b.2.2) =
      ((bs₁.map fun b ↦ bracketRoot l₁ b.1 b.2.1 b.2.2).map (- ·)).reverse := by
  have hl₁0 : intListToPoly l₁ ≠ 0 := intListToPoly_ne_zero_of_getLastD_pos hl₁
  have hpoly : intListToPoly l₂ = signReflectPoly (intListToPoly l₁) :=
    href ▸ (signReflectPoly_intListToPoly hl₁).symm
  have hl₂0 : intListToPoly l₂ ≠ 0 := by
    rw [hpoly, signReflectPoly_def]
    intro h0
    have hcomp0 : (intListToPoly l₁).comp (-X) = 0 := by
      rcases Nat.even_or_odd (intListToPoly l₁).natDegree with he | ho
      · simpa [he.neg_one_pow] using h0
      · simpa [ho.neg_one_pow] using h0
    exact hl₁0 ((Polynomial.algEquivAevalNegX : ℤ[X] ≃ₐ[ℤ] ℤ[X]).injective
      ((show (Polynomial.algEquivAevalNegX : ℤ[X] ≃ₐ[ℤ] ℤ[X]) (intListToPoly l₁) = 0
          from hcomp0).trans (map_zero _).symm))
  set rs₁ := bs₁.map fun b ↦ bracketRoot l₁ b.1 b.2.1 b.2.2
  set rs₂ := bs₂.map fun b ↦ bracketRoot l₂ b.1 b.2.1 b.2.2
  set rs₁' := (rs₁.map (- ·)).reverse
  have hpw₁ : rs₁.Pairwise (· < ·) := pairwise_lt_map_bracketRoot hbs₁
  have hpw₂ : rs₂.Pairwise (· < ·) := pairwise_lt_map_bracketRoot hbs₂
  have hpw₁' : rs₁'.Pairwise (· < ·) := pairwise_rev_neg hpw₁
  have hnd₂ : rs₂.Nodup := hpw₂.imp ne_of_lt
  have hnd₁' : rs₁'.Nodup := hpw₁'.imp ne_of_lt
  have hs₁ := setOf_aeval_eq_map_bracketRoot hl₁0 hbs₁
  have hs₂ := setOf_aeval_eq_map_bracketRoot hl₂0 hbs₂
  have hperm : rs₂.Perm rs₁' := (List.perm_ext_iff_of_nodup hnd₂ hnd₁').mpr fun x ↦ by
    have hx₂ : x ∈ rs₂ ↔ aeval x (intListToPoly l₂) = 0 := by
      have hm : x ∈ (rs₂.toFinset : Set ℝ) ↔ aeval x (intListToPoly l₂) = 0 := by
        rw [← hs₂]; rfl
      simpa only [Finset.mem_coe, List.mem_toFinset] using hm
    have hx₁ : -x ∈ rs₁ ↔ aeval (-x) (intListToPoly l₁) = 0 := by
      have hm : -x ∈ (rs₁.toFinset : Set ℝ) ↔ aeval (-x) (intListToPoly l₁) = 0 := by
        rw [← hs₁]; rfl
      simpa only [Finset.mem_coe, List.mem_toFinset] using hm
    rw [hx₂, hpoly, aeval_signReflectPoly_eq_zero_iff, ← hx₁]
    simp only [rs₁', List.mem_reverse, List.mem_map]
    exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
  exact hperm.eq_of_pairwise' (hpw₂.imp le_of_lt) (hpw₁'.imp le_of_lt)

private lemma neg_setOf_aeval_of_signReflect {P Q : ℤ[X]} {r : ℝ} (href : signReflectPoly P = Q)
    (hs : {x : ℝ | aeval x P = 0} = {r}) : {x : ℝ | aeval x Q = 0} = {-r} := by
  ext x; rw [Set.mem_ofPred_eq, ← href, aeval_signReflectPoly_eq_zero_iff,
    show aeval (-x) P = 0 ↔ -x ∈ ({r} : Set ℝ) by rw [← hs]; rfl, Set.mem_singleton_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Concrete signature-pairing root order on `[1, 1, 0, 1]` (`n = 5, k = 3`, Table 1
`ω(40)..ω(43)`): `-r₁ < -r₂ < 0 < r₂ < r₁`. -/
theorem omega_40_to_43_signature_order :
    ∃ r₁ r₂ : ℝ,
      {x : ℝ | aeval x (X ^ 3 + X ^ 2 + 1 : ℤ[X]) = 0} = {-r₁} ∧
      {x : ℝ | aeval x (X ^ 3 - X ^ 2 - 1 : ℤ[X]) = 0} = {r₁} ∧
      {x : ℝ | aeval x (X ^ 3 - X ^ 2 + 1 : ℤ[X]) = 0} = {-r₂} ∧
      {x : ℝ | aeval x (X ^ 3 + X ^ 2 - 1 : ℤ[X]) = 0} = {r₂} ∧
      -r₁ < -r₂ ∧ -r₂ < 0 ∧ 0 < r₂ ∧ r₂ < r₁ := by
  let l₁ : List ℤ := [-1, 0, -1, 1]; let l₂ : List ℤ := [-1, 0, 1, 1]
  have hr₁_ioo := bracketRoot_mem_Ioo (l := l₁) (p₁ := 7) (p₂ := 8) (q := 5) (by decide)
  have hr₂_ioo := bracketRoot_mem_Ioo (l := l₂) (p₁ := 3) (p₂ := 4) (q := 4) (by decide)
  have hp₁ : (X ^ 3 - X ^ 2 - 1 : ℤ[X]) = intListToPoly l₁ := by
    rw [intListToPoly_four]; simp [sub_eq_add_neg]
  have hp₂ : (X ^ 3 + X ^ 2 - 1 : ℤ[X]) = intListToPoly l₂ := by
    rw [intListToPoly_four]; simp [sub_eq_add_neg]
  have hs₁ : {x : ℝ | aeval x (X ^ 3 - X ^ 2 - 1 : ℤ[X]) = 0} = {bracketRoot l₁ 7 8 5} := by
    rw [hp₁, setOf_aeval_eq_map_bracketRoot (intListToPoly_ne_zero_of_getLastD_pos (by decide))
      (by decide : checkBracketsList l₁ [(7, 8, 5)] = true)]; simp
  have hs₂ : {x : ℝ | aeval x (X ^ 3 + X ^ 2 - 1 : ℤ[X]) = 0} = {bracketRoot l₂ 3 4 4} := by
    rw [hp₂, setOf_aeval_eq_map_bracketRoot (intListToPoly_ne_zero_of_getLastD_pos (by decide))
      (by decide : checkBracketsList l₂ [(3, 4, 4)] = true)]; simp
  have href₁ : signReflectPoly (X ^ 3 - X ^ 2 - 1 : ℤ[X]) = X ^ 3 + X ^ 2 + 1 := by
    have hd : (X ^ 3 - X ^ 2 - 1 : ℤ[X]).natDegree = 3 := by
      rw [hp₁, natDegree_intListToPoly_of_getLastD_pos (by decide)]; rfl
    rw [signReflectPoly_def, hd]; simp only [sub_comp, pow_comp, X_comp, one_comp]; ring
  have href₂ : signReflectPoly (X ^ 3 + X ^ 2 - 1 : ℤ[X]) = X ^ 3 - X ^ 2 + 1 := by
    have hd : (X ^ 3 + X ^ 2 - 1 : ℤ[X]).natDegree = 3 := by
      rw [hp₂, natDegree_intListToPoly_of_getLastD_pos (by decide)]; rfl
    rw [signReflectPoly_def, hd]; simp only [sub_comp, add_comp, pow_comp, X_comp, one_comp]; ring
  norm_num [Set.mem_Ioo] at hr₁_ioo hr₂_ioo
  exact ⟨bracketRoot l₁ 7 8 5, bracketRoot l₂ 3 4 4, neg_setOf_aeval_of_signReflect href₁ hs₁,
    hs₁, neg_setOf_aeval_of_signReflect href₂ hs₂, hs₂,
    by linarith, by linarith, by linarith, by linarith⟩

end RemarksHIJ

end Papers.arxiv_2307_10645
