module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.UnaryPredicates

/-!
# Variations of Rigidity: Indexes of Rigidity and Unary-Predicate Index Classification

Isolation properties of algebraic `1`-types, characterizations of the index of rigidity over
parameter sets (`Remark 3.1`), constant-expansion bridges for algebraic
closure and relative rigidity indexes, and the classification of indexes of rigidity in
unary-predicate structures (`Example 3.2(1)`, `\label{ind_rig}` item 1), formalizing Section 3
(`main.tex:722-753`) of S. V. Sudoplatov, *Variations of rigidity*, `arXiv:2307.13228v1`.

## Main declarations

- Isolation of algebraic `1`-types and Remark 3.1:
  `isLeast_definable₁_sameTypeOver_of_mem_acl`, `isLeast_definable₁_of_mem_acl`,
  `rigidityIndexOver_lt_top_iff`, `rigidityIndexOver_eq_top_iff`,
  `rigidityIndexOver_eq_top_or_exists_nat`, `rigidityIndexOver_eq_zero_iff`,
  `rigidityIndex_eq_zero_iff`, `rigidityIndexOver_eq_nat_iff`, `rigidityIndexOver_eq_one_iff`,
  `rigidityIndex_eq_one_iff`, `rigidityIndexOver_eq_sSup_minimal_definable`,
  `acl_empty_withConstants_eq`, `sameTypeOver_empty_withConstants_iff`,
  `rigidityIndexOver_eq_withConstants`.
- Example 3.2(1) (`\label{ind_rig}` item 1, unary-predicate structures):
  `rigidityIndex_eq_zero_iff_of_isUnaryPredicate`,
  `rigidityIndex_eq_one_iff_of_isUnaryPredicate`,
  `rigidityIndex_le_of_forall_unaryAtomIntersection_encard_le`,
  `rigidityIndex_lt_top_iff_of_isUnaryPredicate`,
  `rigidityIndex_eq_top_iff_of_isUnaryPredicate`,
  `singleUnaryLang`, `isUnaryPredicate_singleUnaryLang`, `natInitialUnaryStructure`,
  `natInitialUnaryStructure_relMap`, `rigidityIndex_natInitialUnaryStructure`,
  `natUnaryLang`, `isUnaryPredicate_natUnaryLang`, `SigmaFin`, `sigmaFinUnaryStructure`,
  `sigmaFinUnaryStructure_relMap`, `rigidityIndex_sigmaFinUnaryStructure`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Section 3
  (`main.tex:722-753`), Remark 3.1, and Example 3.2(1) (`\label{ind_rig}`,
  item 1).

## Formalization Notes

- Example 3.2(1) (`main.tex:748-749`): the phrase "these finite intersections" in the
  $\mathrm{ind}_{\mathrm{rig}}(\mathcal{M}) \in \omega$ characterization refers back to the minimal
  nonempty ("maximal") finite signed intersections of `main.tex:745-747`; bounding all finite
  signed intersections is sufficient (`rigidityIndex_le_of_forall_unaryAtomIntersection_encard_le`),
  and bounding minimal nonempty ones is both necessary and sufficient
  (`rigidityIndex_lt_top_iff_of_isUnaryPredicate`).
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Isolation of Algebraic `1`-Types, Remark 3.1, and Relative Rigidity Index API -/

section AlgebraicTypesAndIndex

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- For every `a ∈ L.acl M A`, `{b : M | L.SameTypeOver A a b}` is the `⊆`-minimum finite
`A`-definable subset of `M` containing `a`. -/
theorem isLeast_definable₁_sameTypeOver_of_mem_acl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    IsLeast {D : Set M | A.Definable₁ L D ∧ D.Finite ∧ a ∈ D} {b : M | L.SameTypeOver A a b} :=
  ⟨⟨definable₁_sameTypeOver_of_mem_acl ha, finite_sameTypeOver_of_mem_acl ha,
      SameTypeOver.refl A a⟩,
    fun _ ⟨hD, _, haD⟩ _ hb ↦ (mem_definable₁_iff_of_sameTypeOver hD hb).mp haD⟩

/-- For every `a ∈ L.acl M A`, `{b : M | L.SameTypeOver A a b}` is the `⊆`-minimum `A`-definable
subset of `M` containing `a`. -/
theorem isLeast_definable₁_of_mem_acl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    IsLeast {D : Set M | A.Definable₁ L D ∧ a ∈ D} {b : M | L.SameTypeOver A a b} :=
  ⟨⟨definable₁_sameTypeOver_of_mem_acl ha, SameTypeOver.refl A a⟩,
    fun _ ⟨hD, haD⟩ _ hb ↦ (mem_definable₁_iff_of_sameTypeOver hD hb).mp haD⟩

/-- `rigidityIndexOver L M A < ⊤` if and only if the solution-set sizes of all algebraic `1`-types
over `A` are uniformly bounded by a natural number `B`. -/
theorem rigidityIndexOver_lt_top_iff {A : Set M} :
    rigidityIndexOver L M A < ⊤ ↔
      ∃ B : ℕ, ∀ a ∈ L.acl M A, {b : M | L.SameTypeOver A a b}.encard ≤ B := by
  rw [rigidityIndexOver_def]
  refine ⟨fun h ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp h.ne
    exact ⟨B, fun a ha ↦ by rw [hB]; exact le_sSup ⟨a, ha, rfl⟩⟩
  · refine (sSup_le ?_).trans_lt (ENat.natCast_lt_top B)
    rintro _ ⟨a, ha, rfl⟩; exact hB a ha

/-- `rigidityIndexOver L M A = ⊤` if and only if for every `B : ℕ` there exists `a ∈ L.acl M A`
whose type over `A` has strictly more than `B` realizations in `M`. -/
theorem rigidityIndexOver_eq_top_iff {A : Set M} :
    rigidityIndexOver L M A = ⊤ ↔
      ∀ B : ℕ, ∃ a ∈ L.acl M A, (B : ℕ∞) < {b : M | L.SameTypeOver A a b}.encard := by
  rw [← not_lt_top_iff, rigidityIndexOver_lt_top_iff]; push Not; rfl

/-- Every relative index of rigidity takes values in `ω + 1`: it is either `⊤` (`ω`) or a natural
number `(n : ℕ∞)`. -/
theorem rigidityIndexOver_eq_top_or_exists_nat (A : Set M) :
    rigidityIndexOver L M A = ⊤ ∨ ∃ n : ℕ, rigidityIndexOver L M A = n := by
  by_cases h : rigidityIndexOver L M A = ⊤
  · exact Or.inl h
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h; exact Or.inr ⟨n, hn.symm⟩

/-- `rigidityIndexOver L M A = 0` if and only if `L.acl M A = ∅`. -/
theorem rigidityIndexOver_eq_zero_iff {A : Set M} :
    rigidityIndexOver L M A = 0 ↔ L.acl M A = ∅ := by
  rw [rigidityIndexOver_def]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_, fun h ↦ by simp [h]⟩
  have hle : {b : M | L.SameTypeOver A a b}.encard ≤
      sSup ((fun a ↦ {b : M | L.SameTypeOver A a b}.encard) '' L.acl M A) :=
    le_sSup ⟨a, ha, rfl⟩
  exact absurd (h ▸ (one_le_encard_sameTypeOver A a).trans hle : (1 : ℕ∞) ≤ 0) (by decide)

/-- `rigidityIndex L M = 0` if and only if `L.acl M ∅ = ∅`. -/
theorem rigidityIndex_eq_zero_iff : rigidityIndex L M = 0 ↔ L.acl M ∅ = ∅ := by
  rw [rigidityIndex_eq, rigidityIndexOver_eq_zero_iff]

/-- For `1 ≤ n`, `rigidityIndexOver L M A = n` if and only if every `a ∈ L.acl M A` has at most `n`
type realizations over `A` and some `a ∈ L.acl M A` achieves `n`. -/
theorem rigidityIndexOver_eq_nat_iff {A : Set M} {n : ℕ} (hn : 1 ≤ n) :
    rigidityIndexOver L M A = n ↔
      (∃ a ∈ L.acl M A, {b : M | L.SameTypeOver A a b}.encard = n) ∧
        ∀ a ∈ L.acl M A, {b : M | L.SameTypeOver A a b}.encard ≤ n := by
  rw [rigidityIndexOver_def]
  constructor
  · intro heq
    have hall : ∀ a ∈ L.acl M A, {b : M | L.SameTypeOver A a b}.encard ≤ n := fun a ha ↦ by
      rw [← heq]; exact le_sSup ⟨a, ha, rfl⟩
    have hnot_le : ¬ sSup ((fun a ↦ {b : M | L.SameTypeOver A a b}.encard) '' L.acl M A) ≤
        ((n - 1 : ℕ) : ℕ∞) := by rw [heq, Nat.cast_le]; omega
    rw [sSup_le_iff] at hnot_le; push Not at hnot_le
    obtain ⟨_, ⟨a, ha, rfl⟩, hgt⟩ := hnot_le; dsimp only at hgt
    obtain ⟨k, hk⟩ := (finite_sameTypeOver_of_mem_acl ha).exists_encard_eq_coe
    have hk_gt : n - 1 < k := Nat.cast_lt.mp (hk ▸ hgt)
    have hk_le : k ≤ n := Nat.cast_le.mp (hk ▸ hall a ha)
    exact ⟨⟨a, ha, hk.trans (congr_arg Nat.cast (by omega))⟩, hall⟩
  · rintro ⟨⟨a₀, ha₀, hcard₀⟩, hall⟩
    refine le_antisymm (sSup_le ?_) (by rw [← hcard₀]; exact le_sSup ⟨a₀, ha₀, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩; exact hall a ha

/-- `rigidityIndexOver L M A = 1` if and only if `L.dcl M A` is nonempty and
`L.acl M A = L.dcl M A`. -/
theorem rigidityIndexOver_eq_one_iff {A : Set M} :
    rigidityIndexOver L M A = 1 ↔ (L.dcl M A).Nonempty ∧ L.acl M A = L.dcl M A := by
  change rigidityIndexOver L M A = ((1 : ℕ) : ℕ∞) ↔ _
  rw [rigidityIndexOver_eq_nat_iff le_rfl]
  refine ⟨fun ⟨⟨a₀, ha₀, hcard₀⟩, hall⟩ ↦ ⟨⟨a₀, (encard_sameTypeOver_eq_one_iff_mem_dcl ha₀).mp
      hcard₀⟩, Set.Subset.antisymm (fun a ha ↦ (encard_sameTypeOver_eq_one_iff_mem_dcl ha).mp
        (le_antisymm (hall a ha) (one_le_encard_sameTypeOver A a))) (dcl_subset_acl A)⟩,
    fun ⟨⟨a₀, ha₀⟩, heq⟩ ↦ ⟨⟨a₀, heq ▸ ha₀, (encard_sameTypeOver_eq_one_iff_mem_dcl
      (heq ▸ ha₀)).mpr ha₀⟩, fun a ha ↦
        ((encard_sameTypeOver_eq_one_iff_mem_dcl ha).mpr (heq ▸ ha)).le⟩⟩

/-- `rigidityIndex L M = 1` if and only if `L.dcl M ∅` is nonempty and
`L.acl M ∅ = L.dcl M ∅`. -/
theorem rigidityIndex_eq_one_iff :
    rigidityIndex L M = 1 ↔ (L.dcl M ∅).Nonempty ∧ L.acl M ∅ = L.dcl M ∅ := by
  rw [rigidityIndex_eq, rigidityIndexOver_eq_one_iff]

/-- `rigidityIndexOver L M A` equals the supremum of `Set.encard D` over all minimal nonempty
finite `A`-definable subsets `D ⊆ M`. -/
theorem rigidityIndexOver_eq_sSup_minimal_definable (A : Set M) :
    rigidityIndexOver L M A =
      sSup {Set.encard D | (D : Set M) (_ : A.Definable₁ L D) (_ : D.Finite) (_ : D.Nonempty)
        (_ : ∀ E : Set M, A.Definable₁ L E → E.Nonempty → E ⊆ D → E = D)} := by
  rw [rigidityIndexOver_def]; congr 1; ext k
  exact ⟨fun ⟨a, ha, hk⟩ ↦ hk ▸ ⟨{b : M | L.SameTypeOver A a b},
      definable₁_sameTypeOver_of_mem_acl ha, finite_sameTypeOver_of_mem_acl ha,
      ⟨a, SameTypeOver.refl A a⟩, fun _ hE hne hsub ↦ eq_sameTypeOver_of_definable₁_subset hE hne
        hsub, rfl⟩,
    fun ⟨D, hD, hfin, ⟨a, haD⟩, hmin, hk⟩ ↦
      let ⟨ha, heq⟩ := eq_sameTypeOver_of_minimal_definable₁ hD hfin haD hmin
      ⟨a, ha, (congr_arg Set.encard heq).trans hk⟩⟩

/-- Algebraic closure over `∅` in `L[[A]]` coincides with algebraic closure over `A` in `L`. -/
theorem acl_empty_withConstants_eq (A : Set M) : L[[A]].acl M ∅ = L.acl M A := by
  ext x; simp only [mem_acl_iff]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦
    (Set.definable_iff_empty_definable_with_params (L := L) (A := A)).symm

/-- Equality of complete `1`-types over `∅` in `L[[A]]` coincides with equality of complete
`1`-types over `A` in `L`. -/
theorem sameTypeOver_empty_withConstants_iff (A : Set M) (a b : M) :
    L[[A]].SameTypeOver (∅ : Set M) a b ↔ L.SameTypeOver A a b := by
  rw [sameTypeOver_iff_forall_definable₁, sameTypeOver_iff_forall_definable₁]
  exact forall_congr' fun _ ↦ imp_congr_left
    (Set.definable_iff_empty_definable_with_params (L := L) (A := A)).symm

/-- The relative index of rigidity over `A` in `L` equals the absolute index of rigidity in the
constant expansion `L[[A]]`. -/
theorem rigidityIndexOver_eq_withConstants (A : Set M) :
    rigidityIndexOver L M A = rigidityIndex L[[A]] M := by
  rw [rigidityIndex_eq, rigidityIndexOver_def, rigidityIndexOver_def,
    acl_empty_withConstants_eq]
  simp_rw [sameTypeOver_empty_withConstants_iff]

end AlgebraicTypesAndIndex

/-! ### 2. Example 3.2(1): Index of Rigidity in Unary-Predicate Structures -/

section UnaryPredicateStructures

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma exists_mem_acl_sameTypeOver_eq_of_minimal_unaryAtom (hL : IsUnaryPredicate L)
    {D : Set M}
    (hmin : Minimal (fun E : Set M ↦ IsUnaryAtomIntersection L M E ∧ E.Finite ∧ E.Nonempty) D) :
    ∃ a ∈ L.acl M ∅, {b : M | L.SameTypeOver ∅ a b} = D := by
  have hmin_def := (minimal_definable₁_iff_minimal_unaryAtomIntersection hL).mpr hmin
  obtain ⟨a, haD⟩ := hmin_def.prop.2.2
  obtain ⟨ha_acl, htp_eq⟩ := eq_sameTypeOver_of_minimal_definable₁ hmin_def.prop.1
    hmin_def.prop.2.1 haD fun E hE hne hsub ↦ Set.Subset.antisymm hsub
      (hmin_def.le_of_le ⟨hE, hmin_def.prop.2.1.subset hsub, hne⟩ hsub)
  exact ⟨a, ha_acl, htp_eq⟩

/-- Over a unary-predicate language `L`, `rigidityIndex L M = 0` if and only if there is no finite
nonempty signed unary intersection in `M`. -/
theorem rigidityIndex_eq_zero_iff_of_isUnaryPredicate (hL : IsUnaryPredicate L) :
    rigidityIndex L M = 0 ↔
      ¬ ∃ D : Set M, IsUnaryAtomIntersection L M D ∧ D.Finite ∧ D.Nonempty := by
  rw [rigidityIndex_eq_zero_iff]
  refine ⟨fun hempty ⟨D, hD_at, hD_fin, x, hx⟩ ↦
      Set.notMem_empty x (hempty ▸ mem_acl_iff.mpr ⟨D, hD_at.definable₁, hD_fin, hx⟩),
    fun hno ↦ Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      hno ⟨{b : M | L.SameTypeOver ∅ a b},
        ((minimal_definable₁_iff_minimal_unaryAtomIntersection hL).mp
          (minimal_definable₁_sameTypeOver_of_mem_acl ha)).prop⟩⟩

/-- Over a unary-predicate language `L`, `rigidityIndex L M = 1` if and only if
`(L.dcl M ∅).Nonempty` and no minimal nonempty finite signed unary intersection has at least `2`
elements. -/
theorem rigidityIndex_eq_one_iff_of_isUnaryPredicate (hL : IsUnaryPredicate L) :
    rigidityIndex L M = 1 ↔
      (L.dcl M ∅).Nonempty ∧
        ¬ ∃ D : Set M,
          Minimal (fun E : Set M ↦ IsUnaryAtomIntersection L M E ∧ E.Finite ∧ E.Nonempty) D ∧
            2 ≤ D.encard := by
  rw [rigidityIndex_eq_one_iff]
  refine and_congr_right fun _ ↦ ⟨fun heq ⟨D, hmin, h2⟩ ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨a, ha_acl, htp_eq⟩ := exists_mem_acl_sameTypeOver_eq_of_minimal_unaryAtom hL hmin
    have h1 : D.encard = 1 :=
      htp_eq ▸ (encard_sameTypeOver_eq_one_iff_mem_dcl ha_acl).mpr (heq ▸ ha_acl)
    exact absurd (h1 ▸ h2 : (2 : ℕ∞) ≤ 1) (by decide)
  · refine Set.Subset.antisymm (fun a ha ↦ ?_) (dcl_subset_acl ∅)
    have hmin := (minimal_definable₁_iff_minimal_unaryAtomIntersection hL).mp
      (minimal_definable₁_sameTypeOver_of_mem_acl ha)
    obtain ⟨k, hk⟩ := (finite_sameTypeOver_of_mem_acl ha).exists_encard_eq_coe
    have hk_pos : 1 ≤ k := Nat.cast_le.mp (hk ▸ one_le_encard_sameTypeOver ∅ a)
    have hk_lt : ¬ 2 ≤ k := fun h2 ↦ hno ⟨_, hmin, hk ▸ Nat.cast_le.mpr h2⟩
    exact (encard_sameTypeOver_eq_one_iff_mem_dcl ha).mp (hk.trans (congr_arg Nat.cast (by omega)))

/-- If all finite signed unary intersections in `M` have `encard` bounded by `B`, then
`rigidityIndex L M ≤ B`. -/
theorem rigidityIndex_le_of_forall_unaryAtomIntersection_encard_le (hL : IsUnaryPredicate L)
    {B : ℕ∞} (hB : ∀ D : Set M, IsUnaryAtomIntersection L M D → D.Finite → D.encard ≤ B) :
    rigidityIndex L M ≤ B := by
  rw [rigidityIndex_eq, rigidityIndexOver_def]; refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩
  have hmin := (minimal_definable₁_iff_minimal_unaryAtomIntersection hL).mp
    (minimal_definable₁_sameTypeOver_of_mem_acl ha)
  exact hB _ hmin.prop.1 hmin.prop.2.1

/-- Over a unary-predicate language `L`, `rigidityIndex L M < ⊤` if and only if the cardinalities
of all minimal nonempty finite signed unary intersections are uniformly bounded by some `B : ℕ`. -/
theorem rigidityIndex_lt_top_iff_of_isUnaryPredicate (hL : IsUnaryPredicate L) :
    rigidityIndex L M < ⊤ ↔
      ∃ B : ℕ, ∀ D : Set M,
        Minimal (fun E : Set M ↦ IsUnaryAtomIntersection L M E ∧ E.Finite ∧ E.Nonempty) D →
          D.encard ≤ B := by
  rw [rigidityIndex_eq, rigidityIndexOver_lt_top_iff]
  refine exists_congr fun B ↦ ⟨fun hB D hmin ↦ ?_, fun hB a ha ↦
    hB _ ((minimal_definable₁_iff_minimal_unaryAtomIntersection hL).mp
      (minimal_definable₁_sameTypeOver_of_mem_acl ha))⟩
  obtain ⟨a, ha_acl, htp_eq⟩ := exists_mem_acl_sameTypeOver_eq_of_minimal_unaryAtom hL hmin
  exact htp_eq ▸ hB a ha_acl

/-- Over a unary-predicate language `L`, `rigidityIndex L M = ⊤` if and only if minimal nonempty
finite signed unary intersections have unbounded cardinalities. -/
theorem rigidityIndex_eq_top_iff_of_isUnaryPredicate (hL : IsUnaryPredicate L) :
    rigidityIndex L M = ⊤ ↔
      ∀ B : ℕ, ∃ D : Set M,
        Minimal (fun E : Set M ↦ IsUnaryAtomIntersection L M E ∧ E.Finite ∧ E.Nonempty) D ∧
          (B : ℕ∞) < D.encard := by
  rw [← not_lt_top_iff, rigidityIndex_lt_top_iff_of_isUnaryPredicate hL]; push Not; rfl

end UnaryPredicateStructures

/-! ### 3. Unary-Predicate Realization Examples -/

section UnaryIndexExamples

/-- Language consisting of a single unary predicate symbol `() : Unit`. -/
@[expose] def singleUnaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations | 1 => Unit | 0 => Empty | _ + 2 => Empty

/-- `singleUnaryLang` is a language of unary predicates. -/
theorem isUnaryPredicate_singleUnaryLang : IsUnaryPredicate singleUnaryLang :=
  isUnaryPredicate_iff.mpr ⟨fun _ ↦ inferInstanceAs (IsEmpty Empty), fun n hn ↦ match n with
    | 0 => inferInstanceAs (IsEmpty Empty) | 1 => absurd rfl hn
    | _ + 2 => inferInstanceAs (IsEmpty Empty)⟩

/-- Structure on `ℕ` over `singleUnaryLang` interpreting the single unary predicate as `{k | k < n}`
(with exact size `n` and infinite complement `{k | n ≤ k}`). -/
@[instance_reducible]
def natInitialUnaryStructure (n : ℕ) : singleUnaryLang.Structure ℕ where
  funMap f := Empty.elim f
  RelMap {k} r x := match k, r with
    | 1, () => x 0 < n | 0, r => Empty.elim r | _ + 2, r => Empty.elim r

theorem natInitialUnaryStructure_relMap (n : ℕ) (x : Fin 1 → ℕ) :
    @Structure.RelMap singleUnaryLang ℕ (natInitialUnaryStructure n) 1 () x ↔ x 0 < n := Iff.rfl

private lemma unarySignedInter_natInitial_cases (n : ℕ)
    (S : List (singleUnaryLang.Relations 1 × Bool)) :
    let _ : singleUnaryLang.Structure ℕ := natInitialUnaryStructure n
    unarySignedInter ℕ S = ∅ ∨ unarySignedInter ℕ S = {k : ℕ | k < n} ∨
      unarySignedInter ℕ S = {k : ℕ | k < n}ᶜ ∨ unarySignedInter ℕ S = Set.univ := by
  let _ : singleUnaryLang.Structure ℕ := natInitialUnaryStructure n
  let u0 : singleUnaryLang.Relations 1 := ()
  have htrue : unarySignedLiteral (L := singleUnaryLang) ℕ u0 true = {k : ℕ | k < n} := by
    ext x; rw [mem_unarySignedLiteral_true]; rfl
  have hfalse : unarySignedLiteral (L := singleUnaryLang) ℕ u0 false = {k : ℕ | k < n}ᶜ := by
    ext x; rw [mem_unarySignedLiteral_false]; rfl
  simp only [unarySignedInter_def]
  by_cases ht : (u0, true) ∈ S <;> by_cases hf : (u0, false) ∈ S
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (hfalse ▸ Set.mem_iInter₂.mp hx _ hf) (htrue ▸ Set.mem_iInter₂.mp hx _ ht))
  · refine Or.inr (Or.inl (Set.Subset.antisymm (fun x hx ↦ htrue ▸ Set.mem_iInter₂.mp hx _ ht)
      fun x hx ↦ Set.mem_iInter₂.mpr fun ⟨⟨⟩, b⟩ hb ↦ ?_))
    cases b <;> [exact absurd hb hf; exact htrue.symm ▸ hx]
  · refine Or.inr (Or.inr (Or.inl (Set.Subset.antisymm
      (fun x hx ↦ hfalse ▸ Set.mem_iInter₂.mp hx _ hf)
      fun x hx ↦ Set.mem_iInter₂.mpr fun ⟨⟨⟩, b⟩ hb ↦ ?_)))
    cases b <;> [exact hfalse.symm ▸ hx; exact absurd hb ht]
  · refine Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun x ↦
      Set.mem_iInter₂.mpr fun ⟨⟨⟩, b⟩ hb ↦ ?_)))
    cases b <;> [exact absurd hb hf; exact absurd hb ht]

/-- For every `n : ℕ`, `(ℕ, {k | k < n})` over `singleUnaryLang` has `rigidityIndex = n`. -/
theorem rigidityIndex_natInitialUnaryStructure (n : ℕ) :
    @rigidityIndex singleUnaryLang ℕ (natInitialUnaryStructure n) = n := by
  let _ : singleUnaryLang.Structure ℕ := natInitialUnaryStructure n
  let In : Set ℕ := {k : ℕ | k < n}
  have hinf_compl : ¬ Inᶜ.Finite :=
    (Set.infinite_of_injective_forall_mem (fun _ _ h ↦ Nat.add_left_cancel h)
      (by simp [In] : ∀ k : ℕ, n + k ∈ Inᶜ)).not_finite
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero]
    rw [rigidityIndex_eq_zero_iff_of_isUnaryPredicate isUnaryPredicate_singleUnaryLang]
    rintro ⟨D, hDat, hfin, hne⟩
    obtain ⟨S, rfl⟩ := isUnaryAtomIntersection_iff.mp hDat
    rcases unarySignedInter_natInitial_cases 0 S with h0 | hI | hc | hu
    · exact Set.not_nonempty_empty (h0 ▸ hne)
    · have hI0 : ({k : ℕ | k < 0} : Set ℕ) = ∅ := by ext x; simp
      exact Set.not_nonempty_empty ((hI.trans hI0) ▸ hne)
    · exact hinf_compl (hc ▸ hfin)
    · exact Set.infinite_univ (hu ▸ hfin)
  · rw [rigidityIndex_eq, rigidityIndexOver_eq_sSup_minimal_definable]
    have h_only : ∀ D : Set ℕ,
        Minimal (fun E : Set ℕ ↦ (∅ : Set ℕ).Definable₁ singleUnaryLang E ∧ E.Finite ∧
          E.Nonempty) D ↔ D = In := fun D ↦ by
      rw [minimal_definable₁_iff_minimal_unaryAtomIntersection isUnaryPredicate_singleUnaryLang]
      have hprop : ∀ E : Set ℕ,
          (IsUnaryAtomIntersection singleUnaryLang ℕ E ∧ E.Finite ∧ E.Nonempty) ↔ E = In := by
        intro E; constructor
        · rintro ⟨hEat, hfin, hne⟩
          obtain ⟨S, rfl⟩ := isUnaryAtomIntersection_iff.mp hEat
          rcases unarySignedInter_natInitial_cases n S with h0 | hI | hc | hu
          · exact (Set.not_nonempty_empty (h0 ▸ hne)).elim
          · exact hI
          · exact (hinf_compl (hc ▸ hfin)).elim
          · exact (Set.infinite_univ (hu ▸ hfin)).elim
        · rintro rfl
          refine ⟨isUnaryAtomIntersection_iff.mpr ⟨[((), true)], ?_⟩,
            Set.finite_lt_nat n, ⟨0, hn⟩⟩
          ext x
          rw [unarySignedInter_cons, unarySignedInter_nil, Set.mem_inter_iff,
            mem_unarySignedLiteral_true]
          simp [In, natInitialUnaryStructure_relMap]
      simp_rw [hprop]; exact ⟨fun h ↦ h.prop, fun h ↦ ⟨h, fun _ h' _ ↦ (h ▸ h'.symm).subset⟩⟩
    have hset : {Set.encard D | (D : Set ℕ) (_ : (∅ : Set ℕ).Definable₁ singleUnaryLang D)
        (_ : D.Finite) (_ : D.Nonempty)
        (_ : ∀ E : Set ℕ, (∅ : Set ℕ).Definable₁ singleUnaryLang E → E.Nonempty → E ⊆ D →
          E = D)} = {In.encard} := by
      ext k; simp only [Set.mem_singleton_iff]
      refine ⟨fun ⟨D, hD, hfin, hne, hmin, hk⟩ ↦ ?_, fun hk ↦ ?_⟩
      · have hm : Minimal (fun E : Set ℕ ↦ (∅ : Set ℕ).Definable₁ singleUnaryLang E ∧ E.Finite ∧
            E.Nonempty) D :=
          ⟨⟨hD, hfin, hne⟩, fun E ⟨hE, _, hEne⟩ hsub ↦ (hmin E hE hEne hsub).symm.subset⟩
        exact hk.symm.trans (congr_arg Set.encard ((h_only D).mp hm))
      · subst hk; have hm := (h_only In).mpr rfl
        exact ⟨In, hm.prop.1, hm.prop.2.1, hm.prop.2.2, fun E hE hEne hsub ↦
          Set.Subset.antisymm hsub (hm.le_of_le ⟨hE, hm.prop.2.1.subset hsub, hEne⟩ hsub), rfl⟩
    have hencard : In.encard = n := by
      have hfin := Set.finite_lt_nat n
      have htf : hfin.toFinset = Finset.range n := by ext x; simp
      simpa [In, htf] using hfin.encard_eq_coe_toFinset_card
    rw [hset, sSup_singleton, hencard]

/-- Countable unary-predicate language with predicate symbols indexed by `ℕ`. -/
@[expose] def natUnaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations | 1 => ℕ | 0 => Empty | _ + 2 => Empty

/-- `natUnaryLang` is a language of unary predicates. -/
theorem isUnaryPredicate_natUnaryLang : IsUnaryPredicate natUnaryLang :=
  isUnaryPredicate_iff.mpr ⟨fun _ ↦ inferInstanceAs (IsEmpty Empty), fun n hn ↦ match n with
    | 0 => inferInstanceAs (IsEmpty Empty) | 1 => absurd rfl hn
    | _ + 2 => inferInstanceAs (IsEmpty Empty)⟩

/-- Countable disjoint union `Σ k : ℕ, Fin (k + 1)` of finite fibers of size `k + 1`. -/
abbrev SigmaFin : Type := Σ k : ℕ, Fin (k + 1)

/-- Unary-predicate structure on `SigmaFin` interpreting `m : ℕ` as `{z | z.1 = m}` of size
`m + 1`. -/
@[instance_reducible]
def sigmaFinUnaryStructure : natUnaryLang.Structure SigmaFin where
  funMap f := Empty.elim f
  RelMap {d} r x := match d, r with
    | 1, m => (x 0).1 = m | 0, r => Empty.elim r | _ + 2, r => Empty.elim r

@[simp, grind =] theorem sigmaFinUnaryStructure_relMap (m : ℕ) (x : Fin 1 → SigmaFin) :
    @Structure.RelMap natUnaryLang SigmaFin sigmaFinUnaryStructure 1 m x ↔ (x 0).1 = m := Iff.rfl

/-- The countable unary-predicate structure `sigmaFinUnaryStructure` on `Σ k : ℕ, Fin (k + 1)` has
`rigidityIndex = ⊤`. -/
theorem rigidityIndex_sigmaFinUnaryStructure :
    @rigidityIndex natUnaryLang SigmaFin sigmaFinUnaryStructure = ⊤ := by
  let _ : natUnaryLang.Structure SigmaFin := sigmaFinUnaryStructure
  rw [rigidityIndex_eq, rigidityIndexOver_eq_top_iff]; intro B
  let mkB : Fin (B + 1) → SigmaFin := fun j ↦ ⟨B, j⟩
  let F : Set SigmaFin := Set.range mkB
  have hat : IsUnaryAtomIntersection natUnaryLang SigmaFin F :=
    isUnaryAtomIntersection_iff.mpr ⟨[(B, true)], by
      ext ⟨k, j⟩
      rw [unarySignedInter_cons, unarySignedInter_nil, Set.mem_inter_iff,
        mem_unarySignedLiteral_true]
      simp only [F, mkB, Set.mem_range, Set.mem_univ, and_true, sigmaFinUnaryStructure_relMap]
      exact ⟨fun ⟨_, hi⟩ ↦ congr_arg Sigma.fst hi.symm, fun h ↦ by subst h; exact ⟨j, rfl⟩⟩⟩
  have hF_card : F.encard = ((B + 1 : ℕ) : ℕ∞) := by
    have hinj : Function.Injective mkB :=
      fun (_ _ : Fin (B + 1)) h ↦ eq_of_heq (Sigma.mk.inj h).2
    rw [show F = Set.range mkB from rfl, hinj.encard_range,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  let a₀ : SigmaFin := ⟨B, 0⟩
  have ha₀_acl : a₀ ∈ natUnaryLang.acl SigmaFin ∅ :=
    mem_acl_iff.mpr ⟨F, hat.definable₁, Set.finite_range mkB, ⟨0, rfl⟩⟩
  have hsub : F ⊆ {b : SigmaFin | natUnaryLang.SameTypeOver ∅ a₀ b} := by
    rintro _ ⟨j, rfl⟩
    let sw : SigmaFin ≃[natUnaryLang] SigmaFin :=
      { toEquiv := _root_.Equiv.swap a₀ ⟨B, j⟩
        map_fun' := fun {_} f _ ↦ Empty.elim f
        map_rel' := fun {d} r u ↦ match d, r with
          | 0, r => Empty.elim r | _ + 2, r => Empty.elim r
          | 1, m => by
            change (_root_.Equiv.swap a₀ ⟨B, j⟩ (u 0)).1 = m ↔ (u 0).1 = m
            by_cases h1 : u 0 = a₀
            · rw [h1, _root_.Equiv.swap_apply_left]
            · by_cases h2 : u 0 = ⟨B, j⟩
              · rw [h2, _root_.Equiv.swap_apply_right]
              · rw [_root_.Equiv.swap_apply_of_ne_of_ne h1 h2] }
    have hsw : sw a₀ = mkB j := _root_.Equiv.swap_apply_left a₀ ⟨B, j⟩
    exact hsw ▸ sameTypeOver_empty_of_aut sw a₀
  exact ⟨a₀, ha₀_acl, (Nat.cast_lt.mpr (Nat.lt_succ_self B)).trans_le
    (hF_card ▸ Set.encard_le_encard hsub)⟩

end UnaryIndexExamples

end Papers.arxiv_2307_13228
