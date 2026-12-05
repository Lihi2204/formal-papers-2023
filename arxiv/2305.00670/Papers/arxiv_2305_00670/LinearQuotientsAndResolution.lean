module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Shan, Dancheng Lu, "Regularity of
   powers of path ideals of line graphs", arXiv:2305.00670, https://arxiv.org/abs/2305.00670,
   DOI: https://doi.org/10.1080/00927872.2024.2367170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Algebra.Field.ULift
public import Papers.arxiv_2305_00670.Defs
public import Papers.arxiv_2305_00670.LinePathIdeal

/-!
# Linear Quotients, Linear Resolutions, and Quasi-Linearity of Path Ideal Powers

For `SimpleGraph.pathGraph n` and its `t`-path ideal `(SimpleGraph.pathGraph n).pathIdeal R t` in
`MvPolynomial (Fin n) R`, this module formalizes `Theorem \label{main1.1}` and its equigenerated
implication chain from Section 2 of Jiawen Shan and Dancheng Lu, *Regularity of powers of path
ideals of line graphs* (`arXiv:2305.00670`, `main.tex`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

/-! ### 1. Equigenerated Monomial Ideal Implication Chain -/

section EquigeneratedImplications

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/- Over `[Field K]` and `[Finite V]`, every monomial ideal generated in single degree `d` whose
graded ideal module has a `d`-linear resolution is quasi-linear. -/
private lemma isQuasiLinear_of_isLinearResolution_recall {V K : Type u} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {d : ℕ} (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    {hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K)}
    (hlin : TauCeti.IsLinearResolution (TauCeti.ofIdealObj V K I hI) d) :
    MvPolynomial.IsQuasiLinear I :=
  TauCeti.isQuasiLinear_of_isLinearResolution hdeg hlin

/- Over `[Field K]` and `[Finite V]`, every monomial ideal generated in single degree `d` that has
linear quotients has a `d`-linear resolution. -/
private lemma isLinearResolution_of_hasLinearQuotients_recall {V K : Type u} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {d : ℕ} (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hlq : MvPolynomial.HasLinearQuotients I)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V K)) :
    TauCeti.IsLinearResolution (TauCeti.ofIdealObj V K I hI) d :=
  TauCeti.isLinearResolution_of_hasLinearQuotients hdeg hlq hI

/-- Implication chain for equigenerated monomial ideals (`main.tex:147-150`): for any
`B : Set (V →₀ ℕ)` whose elements all have degree `d` and
`I K := Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : K)) '' B)`, establishes the full
implication chain from linear quotients over all fields through linear resolutions over all/some
fields to quasi-linearity over some and all fields. -/
theorem equigeneratedMonomialIdeal_implications {V : Type u} [Finite V]
    (B : Set (V →₀ ℕ)) {d : ℕ} (hdeg : ∀ α ∈ B, α.degree = d) :
    let I : ∀ (K : Type u) [Field K], Ideal (MvPolynomial V K) :=
      fun K _ ↦ Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' B)
    ((∀ (K : Type u) [Field K], MvPolynomial.HasLinearQuotients (I K)) →
        ∀ (K : Type u) [Field K], TauCeti.IsLinearResolution (TauCeti.ofIdealObj V K (I K)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
            (MvPolynomial.isMonomialIdeal_span_monomial_image B))) d) ∧
      ((∀ (K : Type u) [Field K], TauCeti.IsLinearResolution (TauCeti.ofIdealObj V K (I K)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
            (MvPolynomial.isMonomialIdeal_span_monomial_image B))) d) →
        ∃ (K : Type u) (_ : Field K), TauCeti.IsLinearResolution (TauCeti.ofIdealObj V K (I K)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
            (MvPolynomial.isMonomialIdeal_span_monomial_image B))) d) ∧
      ((∃ (K : Type u) (_ : Field K), TauCeti.IsLinearResolution (TauCeti.ofIdealObj V K (I K)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
            (MvPolynomial.isMonomialIdeal_span_monomial_image B))) d) →
        ∃ (K : Type u) (_ : Field K), MvPolynomial.IsQuasiLinear (I K)) ∧
      ((∀ (K : Type u) [Field K], TauCeti.IsLinearResolution (TauCeti.ofIdealObj V K (I K)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
            (MvPolynomial.isMonomialIdeal_span_monomial_image B))) d) →
        ∀ (K : Type u) [Field K], MvPolynomial.IsQuasiLinear (I K)) ∧
      ((∀ (K : Type u) [Field K], MvPolynomial.HasLinearQuotients (I K)) →
        ∀ (K : Type u) [Field K], MvPolynomial.IsQuasiLinear (I K)) := by
  intro I
  have hsdeg : ∀ (K : Type u) [Field K], MvPolynomial.IsGeneratedInSingleDegree (I K) d :=
    fun K _ ↦ ⟨MvPolynomial.isMonomialIdeal_span_monomial_image B, fun α hα ↦ by
      rw [MvPolynomial.minimalMonomialExponents_eq_of_span_same_degree rfl hdeg] at hα
      exact hdeg α hα⟩
  refine ⟨fun h K _ ↦ isLinearResolution_of_hasLinearQuotients_recall (hsdeg K) (h K) _,
    fun h ↦ ⟨ULift.{u} ℚ, inferInstance, h (ULift.{u} ℚ)⟩, ?_,
    fun h K _ ↦ isQuasiLinear_of_isLinearResolution_recall (hsdeg K) (h K),
    fun h K _ ↦ isQuasiLinear_of_isLinearResolution_recall (hsdeg K)
      (isLinearResolution_of_hasLinearQuotients_recall (hsdeg K) (h K)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
          (MvPolynomial.isMonomialIdeal_span_monomial_image B)))⟩
  rintro ⟨K, hK, hlin⟩; let : Field K := hK
  exact ⟨K, hK, isQuasiLinear_of_isLinearResolution_recall (hsdeg K) hlin⟩

end EquigeneratedImplications

/-! ### 2. Descending-Lex Enumeration and Colon Variables -/

section EnumerationAndColonVars

/-- Every tuple `pathPowOrderEnum n t s j` belongs to
`Finset.CountingToolbox.weakCompositions (n - t + 1) s`. -/
theorem mem_weakCompositions_pathPowOrderEnum (n t s : ℕ)
    (j : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card) :
    pathPowOrderEnum n t s j ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s := by
  obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp ((Finset.orderIsoOfFin
    ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).map
      (toLex.trans OrderDual.toDual).toEmbedding)
    (Finset.card_map _)) j).2
  have hval : pathPowOrderEnum n t s j = a := by rw [pathPowOrderEnum_def, ← heq]; rfl
  rwa [hval]

/-- The coordinate sum of `pathPowOrderEnum n t s j` is `s`. -/
theorem sum_pathPowOrderEnum (n t s : ℕ)
    (j : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card) :
    ∑ i : Fin (n - t + 1), pathPowOrderEnum n t s j i = s :=
  Finset.CountingToolbox.mem_weakCompositions.mp (mem_weakCompositions_pathPowOrderEnum n t s j)

/-- `pathPowOrderEnum n t s` is injective. -/
theorem pathPowOrderEnum_injective (n t s : ℕ) : Function.Injective (pathPowOrderEnum n t s) := by
  intro i j hij; rw [pathPowOrderEnum_def, pathPowOrderEnum_def] at hij
  exact (Finset.orderIsoOfFin ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).map
    (toLex.trans OrderDual.toDual).toEmbedding) (Finset.card_map _)).injective
    (Subtype.ext (OrderDual.ofDual.injective (ofLex.injective hij)))

/-- The range of `pathPowOrderEnum n t s` is
`Finset.CountingToolbox.weakCompositions (n - t + 1) s`. -/
theorem range_pathPowOrderEnum (n t s : ℕ) :
    Set.range (pathPowOrderEnum n t s) =
      (Finset.CountingToolbox.weakCompositions (n - t + 1) s : Set (Fin (n - t + 1) → ℕ)) := by
  refine Set.Subset.antisymm
    (by rintro _ ⟨j, rfl⟩; exact mem_weakCompositions_pathPowOrderEnum n t s j) fun a ha ↦ ?_
  let emb := (toLex.trans OrderDual.toDual :
    (Fin (n - t + 1) → ℕ) ≃ OrderDual (Lex (Fin (n - t + 1) → ℕ))).toEmbedding
  let iso := Finset.orderIsoOfFin
    ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).map emb) (Finset.card_map _)
  have hmem : emb a ∈ (Finset.CountingToolbox.weakCompositions (n - t + 1) s).map emb :=
    Finset.mem_map.mpr ⟨a, ha, rfl⟩
  refine ⟨iso.symm ⟨emb a, hmem⟩, ?_⟩
  rw [pathPowOrderEnum_def]; change ofLex (OrderDual.ofDual (iso (iso.symm ⟨emb a, hmem⟩)).1) = a
  rw [iso.apply_symm_apply]; rfl

/-- `Finset.univ.image (pathPowOrderEnum n t s)` equals
`Finset.CountingToolbox.weakCompositions (n - t + 1) s`. -/
theorem image_univ_pathPowOrderEnum (n t s : ℕ) :
    Finset.univ.image (pathPowOrderEnum n t s) =
      Finset.CountingToolbox.weakCompositions (n - t + 1) s := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ, range_pathPowOrderEnum]

/-- `pathPowOrderEnum n t s` reverses the strict lexicographic order on `Fin (n - t + 1) → ℕ`. -/
theorem pathPowOrderEnum_lt_iff {n t s : ℕ}
    {i j : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card} :
    i < j ↔ toLex (pathPowOrderEnum n t s j) < toLex (pathPowOrderEnum n t s i) := by
  rw [pathPowOrderEnum_def, pathPowOrderEnum_def]
  let iso := Finset.orderIsoOfFin
    ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).map
      (toLex.trans OrderDual.toDual).toEmbedding)
    (Finset.card_map _)
  change i < j ↔ OrderDual.ofDual (iso j).1 < OrderDual.ofDual (iso i).1
  rw [← iso.lt_iff_lt, Subtype.mk_lt_mk]; exact Iff.rfl

/-- `Finset.CountingToolbox.weakCompositions (k + 1) s` is always nonempty (`0 < card`). -/
theorem card_weakCompositions_succ_pos (k s : ℕ) :
    0 < (Finset.CountingToolbox.weakCompositions (k + 1) s).card :=
  Finset.card_pos.mpr ⟨fun i : Fin (k + 1) ↦ if i = 0 then s else 0,
    Finset.CountingToolbox.mem_weakCompositions.mpr
      (by rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 1))]; simp)⟩

/-- At index `0`, `pathPowOrderEnum n t s` evaluates to `fun i ↦ if i = 0 then s else 0`. -/
theorem pathPowOrderEnum_zero (n t s : ℕ)
    (h0 : 0 < (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card :=
      card_weakCompositions_succ_pos (n - t) s) :
    pathPowOrderEnum n t s ⟨0, h0⟩ = fun i ↦ if i = 0 then s else 0 := by
  let a₀ : Fin (n - t + 1) → ℕ := fun i ↦ if i = 0 then s else 0
  obtain ⟨j₀, hj₀⟩ : a₀ ∈ Set.range (pathPowOrderEnum n t s) :=
    (range_pathPowOrderEnum n t s).symm ▸
      Finset.CountingToolbox.mem_weakCompositions.mpr (by simp [a₀])
  suffices hj0 : j₀ = ⟨0, h0⟩ by rw [← hj0, hj₀]
  by_contra hne
  have hlt : (⟨0, h0⟩ : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card) < j₀ :=
    Nat.pos_of_ne_zero fun hval ↦ hne (Fin.ext hval)
  rw [pathPowOrderEnum_lt_iff, hj₀] at hlt
  obtain ⟨m, hm_eq, hm_lt⟩ := hlt
  let b := pathPowOrderEnum n t s ⟨0, h0⟩
  have hb_sum : ∑ i : Fin (n - t + 1), b i = s := sum_pathPowOrderEnum n t s ⟨0, h0⟩
  by_cases hm0 : m = 0
  · subst hm0; have ha0_eq : a₀ 0 = s := by simp [a₀]
    have hb_le : b 0 ≤ s :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq hb_sum
    change a₀ 0 < b 0 at hm_lt; omega
  · have hb0 : b 0 = s := by simpa [a₀] using (hm_eq 0 (Fin.pos_iff_ne_zero.mpr hm0)).symm
    have hsplit := Finset.sum_erase_add Finset.univ b (Finset.mem_univ (0 : Fin (n - t + 1)))
    have hbm_le : b m ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (n - t + 1)), b i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩)
    change a₀ m < b m at hm_lt
    have ha0m : a₀ m = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hm0
    omega

/-- Membership characterization for `pathPowColonVars`: `v ∈ pathPowColonVars ht a` iff
`v.1 < n - t` and `0 < a ⟨v.1 + 1, _⟩`. -/
@[simp, grind =]
theorem mem_pathPowColonVars_iff {n t : ℕ} {ht : t ≤ n} {a : Fin (n - t + 1) → ℕ} {v : Fin n} :
    v ∈ pathPowColonVars ht a ↔ ∃ hv : v.1 < n - t, 0 < a ⟨v.1 + 1, Nat.succ_lt_succ hv⟩ := by
  rw [pathPowColonVars_def, Finset.mem_map]
  refine ⟨fun ⟨j, hj, hjeq⟩ ↦ ?_, fun ⟨hv, hpos⟩ ↦
    ⟨⟨v.1, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, Fin.ext (by simp)⟩⟩
  rw [Finset.mem_filter] at hj
  have hval : v.1 = j.1 := by rw [← hjeq]; simp
  refine ⟨hval ▸ j.2, ?_⟩
  have hidx : (⟨v.1 + 1, Nat.succ_lt_succ (hval ▸ j.2)⟩ : Fin (n - t + 1)) = j.succ :=
    Fin.ext (by simp [hval])
  rw [hidx]; exact hj.2

/-- Existential index form of `mem_pathPowColonVars_iff` matching `{X_{i - 1} | 1 ≤ i, 0 < a i}`. -/
theorem mem_pathPowColonVars_iff_exists {n t : ℕ} {ht : t ≤ n} {a : Fin (n - t + 1) → ℕ}
    {v : Fin n} :
    v ∈ pathPowColonVars ht a ↔ ∃ i : Fin (n - t + 1), 1 ≤ i.1 ∧ 0 < a i ∧ v.1 + 1 = i.1 := by
  rw [mem_pathPowColonVars_iff]
  refine ⟨fun ⟨hv, hpos⟩ ↦ ⟨⟨v.1 + 1, Nat.succ_lt_succ hv⟩, Nat.le_add_left 1 v.1, hpos, rfl⟩,
    fun ⟨i, _, hpos, hvi⟩ ↦ ⟨by omega, by
      have hi : (⟨v.1 + 1, by omega⟩ : Fin (n - t + 1)) = i := Fin.ext hvi; rwa [hi]⟩⟩

/-- The cardinality of `pathPowColonVars ht a` equals the number of `j : Fin (n - t)` with
`0 < a j.succ`. -/
theorem card_pathPowColonVars {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) :
    (pathPowColonVars ht a).card =
      (Finset.univ.filter fun j : Fin (n - t) ↦ 0 < a j.succ).card := by
  rw [pathPowColonVars_def, Finset.card_map]

/-- Equivalent cardinality formula counting `i : Fin (n - t + 1)` with `1 ≤ i.1` and `0 < a i`. -/
theorem card_pathPowColonVars_eq_filter_pos {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) :
    (pathPowColonVars ht a).card =
      (Finset.univ.filter fun i : Fin (n - t + 1) ↦ 1 ≤ i.1 ∧ 0 < a i).card := by
  rw [card_pathPowColonVars]
  refine Finset.card_bij (fun j _ ↦ j.succ)
    (fun j hj ↦ by rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, Nat.le_add_left 1 j.1,
      hj.2⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h) fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Fin.ext (by rw [Fin.val_succ]; dsimp only; omega)⟩
  have heq : (⟨i.1 - 1, by omega⟩ : Fin (n - t)).succ = i :=
    Fin.ext (by rw [Fin.val_succ]; dsimp only; omega)
  rw [heq]; exact hi.2.2

end EnumerationAndColonVars

/-! ### 3. Linear Quotients (`t ≤ n ≤ 2 * t`) and Non-Quasi-Linearity (`2 * t < n`) -/

section LinearQuotientsAndFailure

private lemma support_monomial_one_eq {σ R : Type*} [CommSemiring R] [Nontrivial R]
    (α : σ →₀ ℕ) : (MvPolynomial.monomial α (1 : R)).support = {α} := by
  classical rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]

private lemma exists_colonVar_of_pathSegmentPowExp_le {n t s : ℕ} (ht : t ≤ n) (hn : n ≤ 2 * t)
    {a b : Fin (n - t + 1) → ℕ} (ha : a ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s)
    (hb : b ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s)
    (hlex : toLex a < toLex b) {β : Fin n →₀ ℕ}
    (hle : pathSegmentPowExp ht b ≤ β + pathSegmentPowExp ht a) :
    ∃ v ∈ pathPowColonVars ht a, β v ≠ 0 := by
  obtain ⟨ℓ, hℓ_eq, hℓ_lt⟩ : ∃ ℓ : Fin (n - t + 1), (∀ m < ℓ, a m = b m) ∧ a ℓ < b ℓ := hlex
  have ha_sum := Finset.CountingToolbox.mem_weakCompositions.mp ha
  have hb_sum := Finset.CountingToolbox.mem_weakCompositions.mp hb
  have hlt_ab : (∑ m : Fin (n - t + 1) with m ≤ ℓ, a m) <
      ∑ m : Fin (n - t + 1) with m ≤ ℓ, b m := by
    have hmem_ℓ : ℓ ∈ Finset.univ.filter (fun m : Fin (n - t + 1) ↦ m ≤ ℓ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, le_rfl⟩
    rw [← Finset.sum_erase_add _ _ hmem_ℓ, ← Finset.sum_erase_add _ _ hmem_ℓ]
    have herase :
        (∑ m ∈ (Finset.univ.filter (fun m : Fin (n - t + 1) ↦ m ≤ ℓ)).erase ℓ, a m) =
          ∑ m ∈ (Finset.univ.filter (fun m : Fin (n - t + 1) ↦ m ≤ ℓ)).erase ℓ, b m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hm
      exact hℓ_eq m (lt_of_le_of_ne hm.2.2 hm.1)
    rw [herase]; exact Nat.add_lt_add_left hℓ_lt _
  have hex_gt : ∃ r : Fin (n - t + 1), ℓ < r ∧ 0 < a r := by
    by_contra! hall_zero
    have ha_le : (∑ m : Fin (n - t + 1) with m ≤ ℓ, a m) = s := by
      rw [← ha_sum]; refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
      rw [Finset.mem_filter] at hm
      exact Nat.le_zero.mp (hall_zero m (lt_of_not_ge fun h ↦ hm ⟨Finset.mem_univ m, h⟩))
    have hb_le : (∑ m : Fin (n - t + 1) with m ≤ ℓ, b m) ≤ s :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ Nat.zero_le _).trans_eq hb_sum
    omega
  let P : Finset (Fin (n - t + 1)) := Finset.univ.filter fun r ↦ ℓ < r ∧ 0 < a r
  have hP_ne : P.Nonempty :=
    let ⟨r, hr1, hr2⟩ := hex_gt; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, hr2⟩⟩
  let r₀ : Fin (n - t + 1) := P.min' hP_ne
  have hr₀_mem : ℓ < r₀ ∧ 0 < a r₀ := (Finset.mem_filter.mp (Finset.min'_mem P hP_ne)).2
  have hr₀_min : ∀ m : Fin (n - t + 1), ℓ < m → m < r₀ → a m = 0 := fun m hm1 hm2 ↦
    by_contra fun hne0 ↦ not_le_of_gt hm2 (Finset.min'_le P m
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1, Nat.pos_of_ne_zero hne0⟩))
  let v : Fin n := ⟨r₀.1 - 1, by omega⟩
  have hv_lt : v.1 < n - t := by dsimp [v]; omega
  have hvS : v ∈ pathPowColonVars ht a := mem_pathPowColonVars_iff.mpr ⟨hv_lt, by
    have heq : (⟨v.1 + 1, Nat.succ_lt_succ hv_lt⟩ : Fin (n - t + 1)) = r₀ :=
      Fin.ext (by dsimp [v]; omega)
    rw [heq]; exact hr₀_mem.2⟩
  have hsub_v : Finset.univ.filter (fun m : Fin (n - t + 1) ↦ m ≤ ℓ) ⊆
      Finset.univ.filter (fun m : Fin (n - t + 1) ↦ m.1 ≤ v.1) := fun m hm ↦ by
    rw [Finset.mem_filter] at hm ⊢
    have hmle : m.1 ≤ ℓ.1 := hm.2; have hℓlt : ℓ.1 < r₀.1 := hr₀_mem.1
    exact ⟨Finset.mem_univ m, by dsimp [v]; omega⟩
  have hfa_v : pathSegmentPowExp ht a v = ∑ m : Fin (n - t + 1) with m ≤ ℓ, a m := by
    rw [pathSegmentPowExp_apply_of_lt_sub ht hn a hv_lt]; symm
    refine Finset.sum_subset hsub_v fun m hm hnot ↦ ?_
    have hm_le : m.1 ≤ v.1 := (Finset.mem_filter.mp hm).2
    have hm_gt : ℓ < m := lt_of_not_ge fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    exact hr₀_min m hm_gt (Fin.lt_def.mpr (by dsimp [v] at hm_le; omega))
  have hfb_v : (∑ m : Fin (n - t + 1) with m ≤ ℓ, b m) ≤ pathSegmentPowExp ht b v :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_v fun _ _ _ ↦ Nat.zero_le _).trans_eq
      (pathSegmentPowExp_apply_of_lt_sub ht hn b hv_lt).symm
  have hle_v : pathSegmentPowExp ht b v ≤ β v + pathSegmentPowExp ht a v := hle v
  exact ⟨v, hvS, by omega⟩

private lemma exists_pathSegmentPowExp_le_of_mem_colonVars {n t s : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n)
    {a : Fin (n - t + 1) → ℕ} (ha : a ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s)
    {v : Fin n} (hvS : v ∈ pathPowColonVars ht a) {β : Fin n →₀ ℕ} (hβv : β v ≠ 0) :
    ∃ a' ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s,
      toLex a < toLex a' ∧ pathSegmentPowExp ht a' ≤ β + pathSegmentPowExp ht a := by
  obtain ⟨hv_lt, ha_pos⟩ := mem_pathPowColonVars_iff.mp hvS
  let m₀ : Fin (n - t + 1) := ⟨v.1, by omega⟩
  let m₁ : Fin (n - t + 1) := ⟨v.1 + 1, Nat.succ_lt_succ hv_lt⟩
  have hm_ne : m₀ ≠ m₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [m₀, m₁] at this; omega
  let a' : Fin (n - t + 1) → ℕ := fun k ↦
    if k = m₀ then a m₀ + 1 else if k = m₁ then a m₁ - 1 else a k
  have hrel : a' + Pi.single m₁ 1 = a + Pi.single m₀ 1 := by
    ext k; simp only [Pi.add_apply, a']
    by_cases hk0 : k = m₀
    · subst hk0; simp [hm_ne]
    · by_cases hk1 : k = m₁
      · subst hk1; have hpos' : 0 < a m₁ := ha_pos
        simp only [Ne.symm hm_ne, ↓reduceIte, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hm_ne)]; omega
      · simp [hk0, hk1]
  have ha'_mem : a' ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s := by
    rw [Finset.CountingToolbox.mem_weakCompositions]
    have hsum := congrArg (fun g : Fin (n - t + 1) → ℕ ↦ ∑ k, g k) hrel
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte] at hsum
    have ha_sum := Finset.CountingToolbox.mem_weakCompositions.mp ha
    omega
  refine ⟨a', ha'_mem, ⟨m₀, fun k hk ↦ by
    have hk0 : k ≠ m₀ := ne_of_lt hk
    have hk1 : k ≠ m₁ := fun h ↦ by
      have hlt0 : k.1 < v.1 := hk; have hval : k.1 = v.1 + 1 := congrArg Fin.val h; omega
    simp [a', hk0, hk1], by simp [a']⟩, fun w ↦ ?_⟩
  have hexp := congrArg (fun g ↦ pathSegmentPowExp ht g w) hrel
  rw [pathSegmentPowExp_add, pathSegmentPowExp_add, pathSegmentPowExp_single,
    pathSegmentPowExp_single, one_smul, one_smul] at hexp
  simp only [Finsupp.coe_add, Pi.add_apply, SimpleGraph.pathSegmentExp_apply, m₀, m₁] at hexp
  rw [Finsupp.coe_add, Pi.add_apply]
  rcases eq_or_ne w v with rfl | hwv
  · have hw0 : w.1 ≤ w.1 ∧ w.1 < w.1 + t := ⟨le_rfl, by omega⟩
    have hw1 : ¬ (w.1 + 1 ≤ w.1 ∧ w.1 < w.1 + 1 + t) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hw0 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hw1] at hexp
    omega
  · have hw_ne : w.1 ≠ v.1 := fun h ↦ hwv (Fin.ext h)
    split_ifs at hexp <;> omega

/-- Over any nontrivial commutative semiring `R`, when `1 ≤ t ≤ n` and `n ≤ 2 * t`, every power
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` has linear quotients along the
descending-lexicographic sequence `j ↦ pathSegmentPowExp ht (pathPowOrderEnum n t s j)` with
colon-variable sets `j ↦ pathPowColonVars ht (pathPowOrderEnum n t s j)`. -/
theorem hasLinearQuotientsSeq_pathIdeal_pathGraph_pow (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (s : ℕ) :
    MvPolynomial.HasLinearQuotientsSeq (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s)
      (fun j ↦ pathSegmentPowExp ht (pathPowOrderEnum n t s j))
      (fun j ↦ pathPowColonVars ht (pathPowOrderEnum n t s j)) := by
  let q := (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card
  let f : Fin q → Fin n →₀ ℕ := fun j ↦ pathSegmentPowExp ht (pathPowOrderEnum n t s j)
  let S : Fin q → Finset (Fin n) := fun j ↦ pathPowColonVars ht (pathPowOrderEnum n t s j)
  have hI : ((SimpleGraph.pathGraph n).pathIdeal R t) ^ s =
      Ideal.span (Set.range fun j : Fin q ↦ MvPolynomial.monomial (f j) (1 : R)) := by
    rw [pathIdeal_pathGraph_pow_eq_span R ht1 ht s, ← range_pathPowOrderEnum n t s,
      ← Set.range_comp, ← Set.range_comp]; rfl
  refine MvPolynomial.hasLinearQuotientsSeq_of_monomialList f S hI (fun j ↦ by
    dsimp only [f]; rw [pathSegmentPowExp_degree, sum_pathPowOrderEnum]) fun j ↦ ?_
  let B : Set (Fin n →₀ ℕ) := f '' {i : Fin q | i < j}
  rw [show Ideal.span {MvPolynomial.monomial (f i) (1 : R) | (i : Fin q) (_ : i < j)} =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' B) by
    congr 1; ext p; simp [B]]
  have hLmon := (MvPolynomial.isMonomialIdeal_span_monomial_image (R := R) B
    ).isMonomialIdeal_colon_singleton_monomial (f j)
  refine (hLmon.ext_iff (MvPolynomial.isMonomialIdeal_coordVarIdeal R _)).mpr fun β ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.mem_coordVarIdeal_iff,
    support_monomial_one_eq, support_monomial_one_eq]
  simp only [Finset.mem_singleton, forall_eq, Finset.mem_coe, B]
  refine ⟨fun ⟨_, ⟨i, hij, rfl⟩, hle⟩ ↦ exists_colonVar_of_pathSegmentPowExp_le ht hn
      (mem_weakCompositions_pathPowOrderEnum n t s j)
      (mem_weakCompositions_pathPowOrderEnum n t s i) (pathPowOrderEnum_lt_iff.mp hij) hle,
    fun ⟨v, hvS, hβv⟩ ↦ ?_⟩
  obtain ⟨a', ha', hlex, hle⟩ := exists_pathSegmentPowExp_le_of_mem_colonVars ht1 ht
    (mem_weakCompositions_pathPowOrderEnum n t s j) hvS hβv
  obtain ⟨i, hi_eq⟩ : a' ∈ Set.range (pathPowOrderEnum n t s) :=
    (range_pathPowOrderEnum n t s).symm ▸ ha'
  exact ⟨f i, ⟨i, pathPowOrderEnum_lt_iff.mpr (hi_eq ▸ hlex), rfl⟩,
    by dsimp only [f]; rwa [hi_eq]⟩

/-- Over any nontrivial commutative semiring `R`, when `1 ≤ t ≤ n` and `n ≤ 2 * t`, every power
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` has linear quotients. -/
theorem hasLinearQuotients_pathIdeal_pathGraph_pow (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (s : ℕ) :
    MvPolynomial.HasLinearQuotients (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) :=
  (hasLinearQuotientsSeq_pathIdeal_pathGraph_pow R ht1 ht hn s).hasLinearQuotients

/-- Over any nontrivial commutative semiring `R`, when `2 ≤ t`, `2 * t < n`, and `1 ≤ s`, the power
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` is not quasi-linear. -/
theorem not_isQuasiLinear_pathIdeal_pathGraph_pow_of_lt (R : Type*) [CommSemiring R] [Nontrivial R]
    {n t s : ℕ} (ht2 : 2 ≤ t) (hn : 2 * t < n) (hs : 1 ≤ s) :
    ¬ MvPolynomial.IsQuasiLinear (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) := by
  classical
  intro hql
  have ht1 : 1 ≤ t := by omega
  have ht : t ≤ n := by omega
  let idxLast : Fin (n - t + 1) := ⟨n - t, by omega⟩
  let idxFirst : Fin (n - t + 1) := ⟨0, by omega⟩
  let aLast : Fin (n - t + 1) → ℕ := Pi.single idxLast s
  let aFirst : Fin (n - t + 1) → ℕ := Pi.single idxFirst s
  have hne_idx : idxFirst ≠ idxLast :=
    fun h ↦ absurd (congrArg Fin.val h) (by dsimp [idxFirst, idxLast]; omega)
  have hne_a : aFirst ≠ aLast := fun h ↦ by
    have h0 := congrArg (fun g : Fin (n - t + 1) → ℕ ↦ g idxFirst) h
    simp only [aFirst, aLast, Pi.single_eq_same, Pi.single_eq_of_ne hne_idx] at h0; omega
  let α : Fin n →₀ ℕ := pathSegmentPowExp ht aLast
  let β₀ : Fin n →₀ ℕ := pathSegmentPowExp ht aFirst
  have hmin_eq := minimalMonomialExponents_pathIdeal_pathGraph_pow R ht1 ht s
  have hα_mem : α ∈ MvPolynomial.minimalMonomialExponents
      (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) :=
    hmin_eq ▸ ⟨aLast, Finset.CountingToolbox.mem_weakCompositions.mpr (by simp [aLast]), rfl⟩
  have hβ₀_mem : β₀ ∈ MvPolynomial.minimalMonomialExponents
      (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) \ {α} :=
    ⟨hmin_eq ▸ ⟨aFirst, Finset.CountingToolbox.mem_weakCompositions.mpr (by simp [aFirst]), rfl⟩,
      fun h ↦ hne_a (pathSegmentPowExp_injective ht1 ht h)⟩
  obtain ⟨S, hS⟩ := hql.2.2 α hα_mem
  have hβ₀_col : MvPolynomial.monomial β₀ (1 : R) ∈ MvPolynomial.coordVarIdeal R S := by
    rw [← hS, Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨β₀, hβ₀_mem, rfl⟩)
  rw [MvPolynomial.mem_coordVarIdeal_iff, support_monomial_one_eq] at hβ₀_col
  obtain ⟨v, hvS, hβ₀v⟩ := hβ₀_col β₀ (Finset.mem_singleton_self β₀)
  have hv_lt_t : v.1 < t := by
    dsimp only [β₀, aFirst] at hβ₀v
    rw [pathSegmentPowExp_single, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      SimpleGraph.pathSegmentExp_apply] at hβ₀v
    dsimp only [idxFirst] at hβ₀v; split_ifs at hβ₀v <;> [omega; simp at hβ₀v]
  have hXv_col : MvPolynomial.X v ∈
      (Ideal.span ((fun β : Fin n →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        (MvPolynomial.minimalMonomialExponents
          (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) \ {α}))).colon
        ({MvPolynomial.monomial α (1 : R)} : Set (MvPolynomial (Fin n) R)) := by
    change MvPolynomial.X v ∈ (Ideal.span {MvPolynomial.monomial β (1 : R) | β ∈
        MvPolynomial.minimalMonomialExponents
          (((SimpleGraph.pathGraph n).pathIdeal R t) ^ s) \ {α}}).colon
        ({MvPolynomial.monomial α (1 : R)} : Set (MvPolynomial (Fin n) R))
    rw [hS, MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span (Set.mem_image_of_mem _ hvS)
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.mem_ideal_span_monomial_image, support_monomial_one_eq] at hXv_col
  obtain ⟨β, ⟨hβ_min, hβ_ne⟩, hβ_le⟩ := hXv_col (Finsupp.single v 1 + α)
    (Finset.mem_singleton_self _)
  rw [hmin_eq] at hβ_min; obtain ⟨b, hb_mem, rfl⟩ := hβ_min
  have hb_ne : b ≠ aLast := fun h ↦ hβ_ne (congrArg (pathSegmentPowExp ht) h)
  have hb_sum := Finset.CountingToolbox.mem_weakCompositions.mp hb_mem
  have hex_i : ∃ i : Fin (n - t + 1), i.1 < n - t ∧ 1 ≤ b i := by
    by_contra! hall0; apply hb_ne
    have hblast : b idxLast = s := by
      rw [← hb_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ idxLast),
        Finset.sum_eq_zero fun i hi ↦ Nat.lt_one_iff.mp (hall0 i (lt_of_le_of_ne
          (Nat.lt_succ_iff.mp i.2) fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq))), zero_add]
    ext i; by_cases hi : i = idxLast
    · subst hi; simp [aLast, hblast]
    · simp [aLast, hi, Nat.lt_one_iff.mp (hall0 i (lt_of_le_of_ne
        (Nat.lt_succ_iff.mp i.2) fun heq ↦ hi (Fin.ext heq)))]
  obtain ⟨i, hi_lt, hbi⟩ := hex_i
  have hα_zero : ∀ {w : Fin n}, w.1 < n - t → α w = 0 := fun {w} hw ↦ by
    dsimp only [α, aLast]
    rw [pathSegmentPowExp_single, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      SimpleGraph.pathSegmentExp_apply]
    dsimp only [idxLast]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
  have hv_eq_of_mem : ∀ (w : Fin n), w.1 < n - t → i.1 ≤ w.1 → w.1 < i.1 + t → w = v :=
    fun w hw_sub hwi hw_lt ↦ by
      have hbw : 1 ≤ pathSegmentPowExp ht b w := by
        rw [pathSegmentPowExp_apply]
        have h1 := Finset.single_le_sum
          (f := fun j : Fin (n - t + 1) ↦ if j.1 ≤ w.1 ∧ w.1 < j.1 + t then b j else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hwi, hw_lt⟩ h] at h1; omega
      have hle_w := hβ_le w
      rw [Finsupp.coe_add, Pi.add_apply, hα_zero hw_sub, add_zero] at hle_w
      by_contra hwv; rw [Finsupp.single_eq_of_ne hwv] at hle_w; omega
  by_cases hi_pen : i.1 < n - t - 1
  · let w₁ : Fin n := ⟨i.1, by omega⟩; let w₂ : Fin n := ⟨i.1 + 1, by omega⟩
    have heq := congrArg Fin.val ((hv_eq_of_mem w₁ (by dsimp [w₁]; omega) le_rfl
      (by dsimp [w₁]; omega)).trans (hv_eq_of_mem w₂ (by dsimp [w₂]; omega)
      (by dsimp [w₂]; omega) (by dsimp [w₂]; omega)).symm)
    dsimp [w₁, w₂] at heq; omega
  · let w₁ : Fin n := ⟨i.1, by omega⟩
    have hv_val := congrArg Fin.val (hv_eq_of_mem w₁ (by dsimp [w₁]; omega) le_rfl
      (by dsimp [w₁]; omega)).symm
    dsimp [w₁] at hv_val; omega

end LinearQuotientsAndFailure

/-! ### 4. Main Equivalence (`Theorem \label{main1.1}`) and Field Independence -/

section MainEquivalence

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over `[Nontrivial R]` and `1 ≤ t ≤ n`, every power
`((SimpleGraph.pathGraph n).pathIdeal R t) ^ s` is nonzero (`≠ ⊥`). -/
theorem pathIdeal_pathGraph_pow_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R] {n t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) :
    ((SimpleGraph.pathGraph n).pathIdeal R t) ^ s ≠ ⊥ := by
  classical
  intro hbot
  let a₀ : Fin (n - t + 1) → ℕ := Pi.single ⟨0, by omega⟩ s
  have hmem : MvPolynomial.monomial (pathSegmentPowExp ht a₀) (1 : R) ∈
      ((SimpleGraph.pathGraph n).pathIdeal R t) ^ s := by
    rw [pathIdeal_pathGraph_pow_eq_span R ht1 ht s]
    exact Ideal.subset_span ⟨pathSegmentPowExp ht a₀, ⟨a₀,
      Finset.CountingToolbox.mem_weakCompositions.mpr (by simp [a₀]), rfl⟩, rfl⟩
  rw [hbot, Submodule.mem_bot, MvPolynomial.monomial_eq_zero] at hmem
  exact one_ne_zero hmem

/-- Over `[Nontrivial R]`, every positive power `(G.pathIdeal R t) ^ s` (`1 ≤ s`) of any path ideal
is a proper ideal (`≠ ⊤`). -/
theorem pathIdeal_pow_ne_top {V : Type*} (R : Type*) [CommSemiring R] [Nontrivial R]
    (G : SimpleGraph V) (t : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (G.pathIdeal R t) ^ s ≠ ⊤ := fun htop ↦
  SimpleGraph.pathIdeal_ne_top R G t (top_unique (htop ▸ Ideal.pow_le_self (by omega)))

/-- Over a field `K`, when `1 ≤ t ≤ n` and `n ≤ 2 * t`, every power
`((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` has an `(s * t)`-linear graded resolution. -/
theorem isLinearResolution_pathIdeal_pathGraph_pow (K : Type) [Field K] {n t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (s : ℕ) :
    TauCeti.IsLinearResolution
      (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
          ((SimpleGraph.isMonomialIdeal_pathIdeal _ _ _).pow _)))
      ((s * t : ℕ) : ℤ) := by
  exact isLinearResolution_of_hasLinearQuotients_recall
    (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K ht1 ht s)
    (hasLinearQuotients_pathIdeal_pathGraph_pow K ht1 ht hn s) _

/-- Seven-way equivalence (`Theorem \label{main1.1}`) characterizing when some or all positive
powers of `(SimpleGraph.pathGraph n).pathIdeal K t` (`2 ≤ t ≤ n`) over a field `K` have a linear
resolution, have linear quotients, or are quasi-linear: all six algebraic properties are
equivalent to `t ≤ n ∧ n ≤ 2 * t`. -/
theorem tfae_pathIdeal_pathGraph_linearResolution (K : Type) [Field K] {n t : ℕ}
    (ht2 : 2 ≤ t) (ht : t ≤ n) :
    List.TFAE
      [∃ s : ℕ, 1 ≤ s ∧ TauCeti.IsLinearResolution
          (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
              ((SimpleGraph.isMonomialIdeal_pathIdeal _ _ _).pow _)))
          ((s * t : ℕ) : ℤ),
        ∀ s : ℕ, 1 ≤ s → TauCeti.IsLinearResolution
          (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
              ((SimpleGraph.isMonomialIdeal_pathIdeal _ _ _).pow _)))
          ((s * t : ℕ) : ℤ),
        t ≤ n ∧ n ≤ 2 * t,
        ∃ s : ℕ, 1 ≤ s ∧
          MvPolynomial.HasLinearQuotients (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s),
        ∀ s : ℕ, 1 ≤ s →
          MvPolynomial.HasLinearQuotients (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s),
        ∃ s : ℕ, 1 ≤ s ∧
          MvPolynomial.IsQuasiLinear (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s),
        ∀ s : ℕ, 1 ≤ s →
          MvPolynomial.IsQuasiLinear (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)] := by
  have ht1 : 1 ≤ t := by omega
  tfae_have 3 → 5 := fun ⟨_, hn⟩ s _ ↦ hasLinearQuotients_pathIdeal_pathGraph_pow K ht1 ht hn s
  tfae_have 5 → 4 := fun h ↦ ⟨1, le_rfl, h 1 le_rfl⟩
  tfae_have 4 → 1 := fun ⟨s, hs, hlq⟩ ↦ ⟨s, hs, isLinearResolution_of_hasLinearQuotients_recall
    (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K ht1 ht s) hlq _⟩
  tfae_have 5 → 2 := fun h s hs ↦ isLinearResolution_of_hasLinearQuotients_recall
    (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K ht1 ht s) (h s hs) _
  tfae_have 2 → 7 := fun h s hs ↦ isQuasiLinear_of_isLinearResolution_recall
    (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K ht1 ht s) (h s hs)
  tfae_have 7 → 6 := fun h ↦ ⟨1, le_rfl, h 1 le_rfl⟩
  tfae_have 1 → 6 := fun ⟨s, hs, hlin⟩ ↦ ⟨s, hs, isQuasiLinear_of_isLinearResolution_recall
    (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K ht1 ht s) hlin⟩
  tfae_have 6 → 3 := fun ⟨s, hs, hql⟩ ↦
    ⟨ht, by_contra fun hn ↦ not_isQuasiLinear_pathIdeal_pathGraph_pow_of_lt K ht2 (by omega) hs hql⟩
  tfae_finish

/-- Base-field independence for a fixed positive power `s ≥ 1` of
`(SimpleGraph.pathGraph n).pathIdeal K t` (`2 ≤ t ≤ n`): having linear quotients over all fields,
having an `(s * t)`-linear resolution over all fields, having an `(s * t)`-linear resolution over
some field, being quasi-linear over some field, being quasi-linear over all fields, and `n ≤ 2 * t`
are all equivalent. -/
theorem tfae_pathIdeal_pathGraph_pow_field {n t s : ℕ} (ht2 : 2 ≤ t) (ht : t ≤ n) (hs : 1 ≤ s) :
    List.TFAE
      [∀ (K : Type) [Field K],
          MvPolynomial.HasLinearQuotients (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s),
        ∀ (K : Type) [Field K], TauCeti.IsLinearResolution
          (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
              ((SimpleGraph.isMonomialIdeal_pathIdeal _ _ _).pow _)))
          ((s * t : ℕ) : ℤ),
        ∃ (K : Type) (_ : Field K), @TauCeti.IsLinearResolution (Fin n) K _
          (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ _
              ((SimpleGraph.isMonomialIdeal_pathIdeal _ _ _).pow _)))
          ((s * t : ℕ) : ℤ),
        ∃ (K : Type) (_ : Field K),
          MvPolynomial.IsQuasiLinear (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s),
        ∀ (K : Type) [Field K],
          MvPolynomial.IsQuasiLinear (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s),
        n ≤ 2 * t] := by
  have ht1 : 1 ≤ t := by omega
  let B : Set (Fin n →₀ ℕ) :=
    pathSegmentPowExp ht '' (Finset.CountingToolbox.weakCompositions (n - t + 1) s :
      Set (Fin (n - t + 1) → ℕ))
  obtain ⟨h12, _⟩ := equigeneratedMonomialIdeal_implications B (by
    rintro _ ⟨a, ha, rfl⟩
    rw [Finset.mem_coe, Finset.CountingToolbox.mem_weakCompositions] at ha
    rw [pathSegmentPowExp_degree, ha])
  have hIeq : ∀ (K : Type) [Field K], ((SimpleGraph.pathGraph n).pathIdeal K t) ^ s =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' B) :=
    fun K _ ↦ pathIdeal_pathGraph_pow_eq_span K ht1 ht s
  tfae_have 6 → 1 := fun hn K _ ↦ hasLinearQuotients_pathIdeal_pathGraph_pow K ht1 ht hn s
  tfae_have 1 → 2 := fun h K _ ↦ by
    have h' : ∀ (L : Type) [Field L], MvPolynomial.HasLinearQuotients
        (Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : L)) '' B)) :=
      fun L _ ↦ (hIeq L) ▸ h L
    simpa only [← hIeq K] using h12 h' K
  tfae_have 2 → 3 := fun h ↦ ⟨ℚ, inferInstance, h ℚ⟩
  tfae_have 3 → 4 := by
    rintro ⟨K, hK, hlin⟩; let : Field K := hK
    exact ⟨K, hK, isQuasiLinear_of_isLinearResolution_recall
      (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K ht1 ht s) hlin⟩
  tfae_have 5 → 4 := fun h ↦ ⟨ℚ, inferInstance, h ℚ⟩
  tfae_have 4 → 6 := by
    rintro ⟨K, hK, hql⟩; let : Field K := hK
    by_contra hn
    exact not_isQuasiLinear_pathIdeal_pathGraph_pow_of_lt K ht2 (by omega) hs hql
  tfae_have 2 → 5 := fun h K _ ↦ isQuasiLinear_of_isLinearResolution_recall
    (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K ht1 ht s) (h K)
  tfae_finish

private lemma map_colon_singleton {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A ≃+* B) (J : Ideal A) (u : A) :
    (Ideal.map f.toRingHom J).colon ({f u} : Set B) =
      Ideal.map f.toRingHom (J.colon ({u} : Set A)) := by
  ext y
  rw [Submodule.mem_colon_singleton, smul_eq_mul,
    Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective,
    Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨f.symm y, ?_, f.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨x * u, ?_, by rw [map_mul, hxy]; rfl⟩⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact f.injective (by
      change f.toRingHom (f.symm y * u) = f.toRingHom x
      rw [map_mul, show f.toRingHom (f.symm y) = y from f.apply_symm_apply y]
      exact hxy.symm) ▸ hx
  · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx; exact hx

private lemma minimalMonomialExponents_map_rename {V W R : Type*} [CommSemiring R] [Nontrivial R]
    (e : V ≃ W) {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.rename e).toRingHom I) ∧
      MvPolynomial.minimalMonomialExponents (Ideal.map (MvPolynomial.rename e).toRingHom I) =
        Finsupp.mapDomain e '' MvPolynomial.minimalMonomialExponents I := by
  have hsp : Ideal.map (MvPolynomial.rename e).toRingHom I =
      Ideal.span ((fun β : W →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        (Finsupp.mapDomain e '' MvPolynomial.minimalMonomialExponents I)) := by
    nth_rw 1 [hI.eq_span_minimalMonomialExponents]
    rw [Ideal.map_span, Set.image_image, Set.image_image]
    congr 1; ext p; simp only [Set.mem_image]
    refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
    change MvPolynomial.rename e (MvPolynomial.monomial α 1) = p ↔ _
    rw [MvPolynomial.rename_monomial]
  have hmon : MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.rename e).toRingHom I) :=
    hsp ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  refine ⟨hmon, symm <| hmon.eq_minimalMonomialExponents_iff.mpr ⟨?_, hsp⟩⟩
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
  have hle' : α ≤ β := fun v ↦ by simpa [Finsupp.mapDomain_equiv_apply] using hle (e v)
  exact MvPolynomial.isAntichain_minimalMonomialExponents I hα hβ
    (fun h ↦ hne (congrArg _ h)) hle'

private lemma map_coordVarIdeal_rename {V W R : Type*} [CommSemiring R] (e : V ≃ W) (S : Set V) :
    Ideal.map (MvPolynomial.rename e).toRingHom (MvPolynomial.coordVarIdeal R S) =
      MvPolynomial.coordVarIdeal R (e '' S) := by
  rw [MvPolynomial.coordVarIdeal_def, Ideal.map_span, MvPolynomial.coordVarIdeal_def,
    Set.image_image, Set.image_image]; simp

private lemma degree_mapDomain {V W : Type*} (e : V ≃ W) (α : V →₀ ℕ) :
    (Finsupp.mapDomain e α).degree = α.degree := by
  change (Finsupp.mapDomain e α).sum (fun _ ↦ id) = α.sum (fun _ ↦ id)
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma isQuasiLinear_map_rename {V W R : Type*} [CommSemiring R] [Nontrivial R]
    (e : V ≃ W) {I : Ideal (MvPolynomial V R)} (hql : MvPolynomial.IsQuasiLinear I) :
    MvPolynomial.IsQuasiLinear (Ideal.map (MvPolynomial.rename e).toRingHom I) := by
  obtain ⟨hmon, ⟨d, hdeg⟩, hcol⟩ := hql
  obtain ⟨hmon', hmin'⟩ := minimalMonomialExponents_map_rename e hmon
  refine ⟨hmon', ⟨d, hmon', fun β hβ ↦ ?_⟩, fun β hβ ↦ ?_⟩
  · rw [hmin'] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; rw [degree_mapDomain, hdeg.2 α hα]
  · rw [hmin'] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; obtain ⟨S, hS⟩ := hcol α hα
    refine ⟨e '' S, ?_⟩
    let ψ := (MvPolynomial.renameEquiv R e).toRingEquiv
    have hsp : Ideal.span {MvPolynomial.monomial γ (1 : R) |
        γ ∈ MvPolynomial.minimalMonomialExponents
          (Ideal.map (MvPolynomial.rename e).toRingHom I) \ {Finsupp.mapDomain e α}} =
        Ideal.map ψ.toRingHom (Ideal.span {MvPolynomial.monomial γ (1 : R) |
          γ ∈ MvPolynomial.minimalMonomialExponents I \ {α}}) := by
      rw [hmin', Ideal.map_span]; congr 1; ext p
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, ψ]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨⟨γ, hγ, rfl⟩, hne⟩, rfl⟩
        exact ⟨MvPolynomial.monomial γ 1, ⟨γ, ⟨hγ, fun h ↦ hne (congrArg _ h)⟩, rfl⟩,
          MvPolynomial.rename_monomial e γ 1⟩
      · rintro ⟨_, ⟨γ, ⟨hγ, hne⟩, rfl⟩, rfl⟩
        exact ⟨Finsupp.mapDomain e γ,
          ⟨⟨γ, hγ, rfl⟩, fun h ↦ hne (Finsupp.mapDomain_injective e.injective h)⟩,
          (MvPolynomial.rename_monomial e γ 1).symm⟩
    have hpt : MvPolynomial.monomial (Finsupp.mapDomain e α) (1 : R) =
        ψ (MvPolynomial.monomial α (1 : R)) := by simp [ψ, MvPolynomial.rename_monomial]
    rw [hsp, hpt, map_colon_singleton ψ]
    exact (congrArg (Ideal.map (MvPolynomial.rename e).toRingHom) hS).trans
      (map_coordVarIdeal_rename e S)

private lemma isQuasiLinear_of_hasLinearQuotients_fin (K : Type*) [Field K] {n d : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hdeg : MvPolynomial.IsGeneratedInSingleDegree I d)
    (hlq : MvPolynomial.HasLinearQuotients I) : MvPolynomial.IsQuasiLinear I := by
  let e : Fin n ≃ ULift (Fin n) := Equiv.ulift.symm
  have : Finite (ULift (Fin n)) := Finite.of_equiv (Fin n) e
  obtain ⟨q, f, S, hmon, hinj, hrange, hcol⟩ := hlq
  obtain ⟨hmon', hmin'⟩ := minimalMonomialExponents_map_rename e hmon
  have hlq' : MvPolynomial.HasLinearQuotients (Ideal.map (MvPolynomial.rename e).toRingHom I) := by
    refine ⟨q, Finsupp.mapDomain e ∘ f, fun j ↦ (S j).map e.toEmbedding, hmon',
      (Finsupp.mapDomain_injective e.injective).comp hinj,
      by rw [Set.range_comp, hrange, hmin'], fun j ↦ ?_⟩
    let ψ := (MvPolynomial.renameEquiv K e).toRingEquiv
    have hsp : Ideal.span {MvPolynomial.monomial ((Finsupp.mapDomain e ∘ f) i) (1 : K) |
        (i : Fin q) (_ : i < j)} =
        Ideal.map ψ.toRingHom
          (Ideal.span {MvPolynomial.monomial (f i) (1 : K) | (i : Fin q) (_ : i < j)}) := by
      rw [Ideal.map_span]; congr 1; ext p; simp [ψ, MvPolynomial.rename_monomial]
    have hpt : MvPolynomial.monomial ((Finsupp.mapDomain e ∘ f) j) (1 : K) =
        ψ (MvPolynomial.monomial (f j) (1 : K)) := by simp [ψ, MvPolynomial.rename_monomial]
    rw [hsp, hpt, map_colon_singleton ψ, Finset.coe_map, Equiv.coe_toEmbedding]
    exact (congrArg (Ideal.map (MvPolynomial.rename e).toRingHom) (hcol j)).trans
      (map_coordVarIdeal_rename e (S j : Set (Fin n)))
  have hback := isQuasiLinear_map_rename e.symm (TauCeti.isQuasiLinear_of_hasLinearQuotients
    ⟨hmon', fun β hβ ↦ by
      rw [hmin'] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; rw [degree_mapDomain, hdeg.2 α hα]⟩ hlq')
  have hid_hom : (MvPolynomial.rename e.symm).toRingHom.comp (MvPolynomial.rename e).toRingHom =
      RingHom.id (MvPolynomial (Fin n) K) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [e])
  rwa [Ideal.map_map, hid_hom, Ideal.map_id] at hback

/-- Over any field `K` (in any universe), for `2 ≤ t ≤ n` and `1 ≤ s`,
`((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` is quasi-linear if and only if `n ≤ 2 * t`. -/
theorem isQuasiLinear_pathIdeal_pathGraph_pow_iff (K : Type*) [Field K] {n t s : ℕ}
    (ht2 : 2 ≤ t) (ht : t ≤ n) (hs : 1 ≤ s) :
    MvPolynomial.IsQuasiLinear (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s) ↔ n ≤ 2 * t :=
  ⟨fun hql ↦ by_contra fun hn ↦
      not_isQuasiLinear_pathIdeal_pathGraph_pow_of_lt K ht2 (by omega) hs hql,
    fun hn ↦ isQuasiLinear_of_hasLinearQuotients_fin K
      (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K (by omega) ht s)
      (hasLinearQuotients_pathIdeal_pathGraph_pow K (by omega) ht hn s)⟩

/-- Over any field `K` (in any universe), for `2 ≤ t ≤ n` and `1 ≤ s`,
`((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` has linear quotients if and only if
`n ≤ 2 * t`. -/
theorem hasLinearQuotients_pathIdeal_pathGraph_pow_iff (K : Type*) [Field K] {n t s : ℕ}
    (ht2 : 2 ≤ t) (ht : t ≤ n) (hs : 1 ≤ s) :
    MvPolynomial.HasLinearQuotients (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s) ↔
      n ≤ 2 * t :=
  ⟨fun hlq ↦ (isQuasiLinear_pathIdeal_pathGraph_pow_iff K ht2 ht hs).mp
      (isQuasiLinear_of_hasLinearQuotients_fin K
        (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow K (by omega) ht s) hlq),
    fun hn ↦ hasLinearQuotients_pathIdeal_pathGraph_pow K (by omega) ht hn s⟩

end MainEquivalence

end Papers.arxiv_2305_00670

end
