module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
László Lovász, "The matroid of a graphing", arXiv:2311.03868, https://arxiv.org/abs/2311.03868
(J. Combin. Theory Ser. B, 2024, https://doi.org/10.1016/j.jctb.2024.08.001). Original paper
copyright (c) 2023–2024 László Lovász, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.SetTheory.Descriptive.LusinNovikov

/-!
# The Semilattice of Borel Partitions

This module formalizes the basic theory of Borel partitions ($\mathcal{B}$-partitions) on
measurable and standard Borel spaces, representing partitions canonically as equivalence relations
`P : Setoid J` in Mathlib's `CompleteLattice (Setoid J)` (where `P ≤ Q` means `P` refines `Q`,
`P ⊓ Q` is the meet, and `P ⊔ Q` is the join).

## Main declarations

- `Papers.arxiv_2311_03868.equivClass`, `Papers.arxiv_2311_03868.saturation`,
  `Papers.arxiv_2311_03868.finiteClasses`, `Papers.arxiv_2311_03868.finiteClassUnion`:
  equivalence classes, relational saturation $\mathcal{P}(X)$, family of finite classes, and union
  of finite classes of a partition `P : Setoid J`, with `@[simp]` / `_def` calculus.
- `Papers.arxiv_2311_03868.IsBorelPartition`,
  `Papers.arxiv_2311_03868.IsFiniteClassRep`: Borel partitions (whose saturation preserves
  measurable sets) and Borel finite-class representatives meeting each finite class in a unique
  point and avoiding every infinite class.
- `Papers.arxiv_2311_03868.isBorelPartition_sup`: the join `P ⊔ Q` of two Borel partitions is a
  Borel partition.
- `Papers.arxiv_2311_03868.saturation_inf_eq_iUnion`,
  `Papers.arxiv_2311_03868.isBorelPartition_inf_of_countable`: the intersection decomposition for
  `(P ⊓ Q).saturation A` and closure of Borel partitions under meets with a countably-many-classes
  Borel partition.
- `Papers.arxiv_2311_03868.measurableSet_encard_inter_ge`,
  `Papers.arxiv_2311_03868.measurableSet_encard_inter_eq`,
  `Papers.arxiv_2311_03868.setOf_encard_inter_eq_sUnion`,
  `Papers.arxiv_2311_03868.IsBorelPartition.measurable_encard_equivClass_inter`,
  `Papers.arxiv_2311_03868.IsBorelPartition.measurable_encard_equivClass`,
  `Papers.arxiv_2311_03868.IsBorelPartition.measurable_ncard_equivClass_inter`,
  `Papers.arxiv_2311_03868.IsBorelPartition.measurable_ncard_equivClass`,
  `Papers.arxiv_2311_03868.IsBorelPartition.measurableSet_equivClass_encard_eq`,
  `Papers.arxiv_2311_03868.IsBorelPartition.measurableSet_finiteClassUnion`:
  Borel measurability of class-intersection cardinalities $|P \cap A|$, class sizes $|P_x|$, and
  the union of finite classes on any standard Borel space.
- `Papers.arxiv_2311_03868.IsBorelPartition.exists_isFiniteClassRep`:
  existence of a Borel finite-class representative for every Borel partition on a standard Borel
  space.
- `Papers.arxiv_2311_03868.realMixedPartition`,
  `Papers.arxiv_2311_03868.isBorelPartition_realMixedPartition`,
  `Papers.arxiv_2311_03868.finiteClassUnion_realMixedPartition`,
  `Papers.arxiv_2311_03868.isFiniteClassRep_realMixedPartition`:
  concrete non-vacuity witness on $\mathbb{R}$ mixing singleton, pair, and infinite classes.

## Source correspondence

Formalizes Section 2.1 ("The semilattice of $\mathcal{B}$-partitions") of László Lovász,
"The matroid of a graphing" (`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

- `LEM:JOIN-B` (a): `Papers.arxiv_2311_03868.isBorelPartition_sup`.
- `EQ:PPQQB` and `LEM:JOIN-B` (b): `Papers.arxiv_2311_03868.saturation_inf_eq_iUnion`,
  `Papers.arxiv_2311_03868.isBorelPartition_inf_of_countable`.
- `LEM:FIN-PART`: `Papers.arxiv_2311_03868.measurableSet_encard_inter_ge`,
  `Papers.arxiv_2311_03868.measurableSet_encard_inter_eq`,
  `Papers.arxiv_2311_03868.setOf_encard_inter_eq_sUnion`, and the
  `Papers.arxiv_2311_03868.IsBorelPartition.measurable*` corollaries.
- `LEM:REPRESENTATIVE`: `Papers.arxiv_2311_03868.IsBorelPartition.exists_isFiniteClassRep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03868

/-! ### Equivalence classes, saturations, and finite classes -/

section Basic

variable {J : Type*}

/-- The equivalence class `{y : J | P x y}` of `x : J` under the partition `P : Setoid J`. -/
def equivClass (P : Setoid J) (x : J) : Set J := {y : J | P x y}

theorem equivClass_def (P : Setoid J) (x : J) : equivClass P x = {y : J | P x y} := rfl

@[simp, grind =]
theorem mem_equivClass_iff {P : Setoid J} {x y : J} : y ∈ equivClass P x ↔ P x y := Iff.rfl

/-- Every element belongs to its own equivalence class. -/
@[grind .]
theorem self_mem_equivClass (P : Setoid J) (x : J) : x ∈ equivClass P x := P.refl' x

/-- Every equivalence class of `P : Setoid J` is nonempty. -/
theorem equivClass_nonempty (P : Setoid J) (x : J) : (equivClass P x).Nonempty := ⟨x, P.refl' x⟩

/-- Two elements have the same equivalence class under `P` if and only if they are `P`-equivalent.
-/
theorem equivClass_eq_iff {P : Setoid J} {x y : J} :
    equivClass P x = equivClass P y ↔ P x y := by
  refine ⟨fun h ↦ by
      have hy : y ∈ equivClass P x := h.symm ▸ P.refl' y
      exact hy, fun hxy ↦ ?_⟩
  ext z
  exact ⟨fun hxz ↦ P.trans' (P.symm' hxy) hxz, fun hyz ↦ P.trans' hxy hyz⟩

/-- Coarsening a partition enlarges every equivalence class. -/
theorem equivClass_mono {P Q : Setoid J} (h : P ≤ Q) (x : J) :
    equivClass P x ⊆ equivClass Q x := fun _ hy ↦ h hy

@[simp, grind =]
theorem equivClass_inf (P Q : Setoid J) (x : J) :
    equivClass (P ⊓ Q) x = equivClass P x ∩ equivClass Q x := rfl

@[simp, grind =]
theorem equivClass_bot (x : J) : equivClass (⊥ : Setoid J) x = {x} := by
  ext y; simp [equivClass_def, eq_comm]

@[simp, grind =]
theorem equivClass_top (x : J) : equivClass (⊤ : Setoid J) x = Set.univ := by
  ext y; simp [equivClass_def]

/-- The `P`-saturation `{y : J | ∃ x ∈ X, P x y}` of a subset `X : Set J`, i.e., the union of all
equivalence classes of `P` intersecting `X`. -/
def saturation (P : Setoid J) (X : Set J) : Set J := {y : J | ∃ x ∈ X, P x y}

theorem saturation_def (P : Setoid J) (X : Set J) :
    saturation P X = {y : J | ∃ x ∈ X, P x y} := rfl

@[simp, grind =]
theorem mem_saturation_iff {P : Setoid J} {X : Set J} {y : J} :
    y ∈ saturation P X ↔ ∃ x ∈ X, P x y := Iff.rfl

/-- An element belongs to `P.saturation X` if and only if its `P`-class intersects `X`. -/
theorem mem_saturation_iff_nonempty_inter {P : Setoid J} {X : Set J} {y : J} :
    y ∈ saturation P X ↔ (equivClass P y ∩ X).Nonempty :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, P.symm' hxy, hx⟩, fun ⟨x, hyx, hx⟩ ↦ ⟨x, hx, P.symm' hyx⟩⟩

/-- Every set is contained in its `P`-saturation. -/
theorem subset_saturation (P : Setoid J) (X : Set J) : X ⊆ saturation P X :=
  fun x hx ↦ ⟨x, hx, P.refl' x⟩

/-- Saturation is monotone in the subset argument. -/
theorem saturation_mono (P : Setoid J) {X Y : Set J} (h : X ⊆ Y) :
    saturation P X ⊆ saturation P Y := fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, h hx, hxy⟩

/-- Saturation is monotone in the partition argument. -/
theorem saturation_mono_left {P Q : Setoid J} (h : P ≤ Q) (X : Set J) :
    saturation P X ⊆ saturation Q X := fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hx, h hxy⟩

@[simp, grind =]
theorem saturation_empty (P : Setoid J) : saturation P ∅ = ∅ := by ext y; simp

@[simp, grind =]
theorem saturation_univ (P : Setoid J) : saturation P Set.univ = Set.univ := by
  ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y, trivial, P.refl' y⟩⟩

@[simp, grind =]
theorem saturation_union (P : Setoid J) (X Y : Set J) :
    saturation P (X ∪ Y) = saturation P X ∪ saturation P Y := by
  ext y
  simp only [mem_saturation_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hx.elim (fun h ↦ .inl ⟨x, h, hxy⟩) (fun h ↦ .inr ⟨x, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hxy⟩ ↦ ⟨x, .inl hx, hxy⟩) (fun ⟨x, hx, hxy⟩ ↦ ⟨x, .inr hx, hxy⟩)⟩

@[simp, grind =]
theorem saturation_iUnion {ι : Sort*} (P : Setoid J) (f : ι → Set J) :
    saturation P (⋃ i, f i) = ⋃ i, saturation P (f i) := by
  ext y
  simp only [mem_saturation_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hxi⟩, hxy⟩ ↦ ⟨i, x, hxi, hxy⟩, fun ⟨i, x, hxi, hxy⟩ ↦ ⟨x, ⟨i, hxi⟩, hxy⟩⟩

@[simp, grind =]
theorem saturation_singleton (P : Setoid J) (x : J) : saturation P {x} = equivClass P x := by
  ext y; simp

@[simp, grind =]
theorem saturation_equivClass_eq (P : Setoid J) (x : J) :
    saturation P (equivClass P x) = equivClass P x := by
  ext y; exact ⟨fun ⟨_, hxz, hzy⟩ ↦ P.trans' hxz hzy, fun hxy ↦ ⟨x, P.refl' x, hxy⟩⟩

/-- `P.saturation X` is the union of all equivalence classes of `P` that intersect `X`. -/
theorem saturation_eq_sUnion_classes (P : Setoid J) (X : Set J) :
    saturation P X = ⋃₀ {C : Set J | (∃ x : J, C = equivClass P x) ∧ (C ∩ X).Nonempty} := by
  ext y
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ⟨equivClass P y, ⟨⟨y, rfl⟩, mem_saturation_iff_nonempty_inter.mp hy⟩,
      P.refl' y⟩,
    fun ⟨_, ⟨⟨_, rfl⟩, ⟨x, hzx, hxX⟩⟩, hzy⟩ ↦ ⟨x, hxX, P.trans' (P.symm' hzx) hzy⟩⟩

@[simp, grind =]
theorem saturation_idempotent (P : Setoid J) (X : Set J) :
    saturation P (saturation P X) = saturation P X := by
  ext y
  exact ⟨fun ⟨_, ⟨x, hx, hxz⟩, hzy⟩ ↦ ⟨x, hx, P.trans' hxz hzy⟩, fun h ↦ subset_saturation P _ h⟩

@[simp, grind =]
theorem saturation_bot (X : Set J) : saturation (⊥ : Setoid J) X = X := by ext y; simp

/-- The family of finite equivalence classes of a partition `P : Setoid J`. -/
def finiteClasses (P : Setoid J) : Set (Set J) :=
  {C : Set J | (∃ x : J, C = equivClass P x) ∧ C.Finite}

theorem finiteClasses_def (P : Setoid J) :
    finiteClasses P = {C : Set J | (∃ x : J, C = equivClass P x) ∧ C.Finite} := rfl

@[simp, grind =]
theorem mem_finiteClasses_iff {P : Setoid J} {C : Set J} :
    C ∈ finiteClasses P ↔ (∃ x : J, C = equivClass P x) ∧ C.Finite := Iff.rfl

/-- The union `{x : J | (P.equivClass x).Finite}` of all finite equivalence classes of `P`. -/
def finiteClassUnion (P : Setoid J) : Set J := {x : J | (equivClass P x).Finite}

theorem finiteClassUnion_def (P : Setoid J) :
    finiteClassUnion P = {x : J | (equivClass P x).Finite} := rfl

@[simp, grind =]
theorem mem_finiteClassUnion_iff {P : Setoid J} {x : J} :
    x ∈ finiteClassUnion P ↔ (equivClass P x).Finite := Iff.rfl

/-- `P.finiteClassUnion` equals the union of the family `P.finiteClasses`. -/
theorem finiteClassUnion_eq_sUnion_finiteClasses (P : Setoid J) :
    finiteClassUnion P = ⋃₀ (finiteClasses P) := by
  ext x
  simp only [mem_finiteClassUnion_iff, Set.mem_sUnion, mem_finiteClasses_iff]
  refine ⟨fun hfin ↦ ⟨equivClass P x, ⟨⟨x, rfl⟩, hfin⟩, P.refl' x⟩, ?_⟩
  rintro ⟨_, ⟨⟨_, rfl⟩, hfin⟩, hyx⟩
  rwa [equivClass_eq_iff.mpr (P.symm' hyx)]

@[simp, grind =]
theorem finiteClassUnion_saturated (P : Setoid J) :
    saturation P (finiteClassUnion P) = finiteClassUnion P := by
  ext x
  refine ⟨fun ⟨_, hy, hyx⟩ ↦ ?_, fun hx ↦ subset_saturation P _ hx⟩
  simpa [equivClass_eq_iff.mpr (P.symm' hyx)] using hy

/-- Decomposition of `(P ⊓ Q).saturation A` over equivalence classes of `Q`:
`(P ⊓ Q)(A) = ⋃_{Q_c ∈ Q} (Q_c ∩ P(Q_c ∩ A))`. -/
theorem saturation_inf_eq_iUnion (P Q : Setoid J) (A : Set J) :
    saturation (P ⊓ Q) A =
      ⋃ c : Quotient Q,
        {y : J | Quotient.mk Q y = c} ∩ saturation P ({y : J | Quotient.mk Q y = c} ∩ A) := by
  ext y
  simp only [mem_saturation_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hxA, hPxy, hQxy⟩ ↦ ⟨Quotient.mk Q y, rfl, x, ⟨Quotient.sound hQxy, hxA⟩, hPxy⟩,
    fun ⟨_, hyc, x, ⟨hxc, hxA⟩, hPxy⟩ ↦ ⟨x, hxA, hPxy, Quotient.exact (hxc.trans hyc.symm)⟩⟩

/-- Set identity expressing `{x : J | (P.equivClass x ∩ A).encard = k}` as the union of all
equivalence classes `C` of `P` satisfying `(C ∩ A).encard = k`. -/
theorem setOf_encard_inter_eq_sUnion (P : Setoid J) (A : Set J) (k : ℕ∞) :
    {x : J | (equivClass P x ∩ A).encard = k} =
      ⋃₀ {C : Set J | (∃ x : J, C = equivClass P x) ∧ (C ∩ A).encard = k} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sUnion]
  refine ⟨fun hk ↦ ⟨equivClass P x, ⟨⟨x, rfl⟩, hk⟩, P.refl' x⟩, ?_⟩
  rintro ⟨_, ⟨⟨_, rfl⟩, hk⟩, hyx⟩
  rwa [equivClass_eq_iff.mpr (P.symm' hyx)]

end Basic

/-! ### Borel partitions, finite-class representatives, and join/meet closure -/

section Measurable

variable {J : Type*} [MeasurableSpace J]

/-- A partition `P : Setoid J` on a measurable space `J` is a Borel partition
($\mathcal{B}$-partition) if `P.saturation A` is measurable for every measurable subset `A`. -/
def IsBorelPartition (P : Setoid J) : Prop :=
  ∀ A : Set J, MeasurableSet A → MeasurableSet (saturation P A)

theorem isBorelPartition_def (P : Setoid J) :
    IsBorelPartition P = (∀ A : Set J, MeasurableSet A → MeasurableSet (saturation P A)) := rfl

@[grind =]
theorem isBorelPartition_iff {P : Setoid J} :
    IsBorelPartition P ↔ ∀ A : Set J, MeasurableSet A → MeasurableSet (saturation P A) := Iff.rfl

/-- The saturation of any measurable set under a Borel partition is measurable. -/
theorem IsBorelPartition.measurableSet_saturation {P : Setoid J} (hP : IsBorelPartition P)
    {A : Set J} (hA : MeasurableSet A) : MeasurableSet (saturation P A) := hP A hA

/-- The finest partition `⊥` (singleton classes) is a Borel partition. -/
theorem isBorelPartition_bot : IsBorelPartition (⊥ : Setoid J) :=
  fun A hA ↦ by rwa [saturation_bot]

/-- The coarsest partition `⊤` (a single class) is a Borel partition. -/
theorem isBorelPartition_top : IsBorelPartition (⊤ : Setoid J) := by
  intro A _
  by_cases hA : A.Nonempty
  · have hsat : saturation (⊤ : Setoid J) A = Set.univ := by
      ext y; obtain ⟨x, hx⟩ := hA; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, hx, trivial⟩⟩
    exact hsat ▸ MeasurableSet.univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, saturation_empty]
    exact MeasurableSet.empty

/-- A measurable set `S : Set J` is a finite-class representative for `P : Setoid J` if `S` meets
every finite equivalence class of `P` in exactly one point and is disjoint from every infinite
equivalence class of `P`. -/
def IsFiniteClassRep (P : Setoid J) (S : Set J) : Prop :=
  MeasurableSet S ∧
    (∀ x : J, (equivClass P x).Finite → (S ∩ equivClass P x).encard = 1) ∧
    (∀ x : J, (equivClass P x).Infinite → S ∩ equivClass P x = ∅)

theorem isFiniteClassRep_def (P : Setoid J) (S : Set J) :
    IsFiniteClassRep P S =
      (MeasurableSet S ∧
        (∀ x : J, (equivClass P x).Finite → (S ∩ equivClass P x).encard = 1) ∧
        (∀ x : J, (equivClass P x).Infinite → S ∩ equivClass P x = ∅)) := rfl

@[grind =]
theorem isFiniteClassRep_iff {P : Setoid J} {S : Set J} :
    IsFiniteClassRep P S ↔
      MeasurableSet S ∧
        (∀ x : J, (equivClass P x).Finite → (S ∩ equivClass P x).encard = 1) ∧
        (∀ x : J, (equivClass P x).Infinite → S ∩ equivClass P x = ∅) := Iff.rfl

/-- A finite-class representative is measurable. -/
theorem IsFiniteClassRep.measurableSet {P : Setoid J} {S : Set J} (hS : IsFiniteClassRep P S) :
    MeasurableSet S := hS.1

/-- A finite-class representative meets every finite equivalence class in a unique point. -/
theorem IsFiniteClassRep.existsUnique_mem_equivClass {P : Setoid J} {S : Set J}
    (hS : IsFiniteClassRep P S) {x : J} (hx : (equivClass P x).Finite) :
    ∃! y : J, y ∈ S ∧ y ∈ equivClass P x := by
  obtain ⟨y, hy⟩ := Set.encard_eq_one.mp (hS.2.1 x hx)
  refine ⟨y, ?_, fun z hz ↦ Set.mem_singleton_iff.mp (hy ▸ hz)⟩
  have hy' : y ∈ S ∩ equivClass P x := hy.symm ▸ Set.mem_singleton y
  exact hy'

/-- Distinct points of a finite-class representative cannot lie in the same `P`-class. -/
theorem IsFiniteClassRep.eq_of_mem_of_rel {P : Setoid J} {S : Set J} (hS : IsFiniteClassRep P S)
    {x y : J} (hx : x ∈ S) (hy : y ∈ S) (hxy : P x y) : x = y := by
  by_cases hfin : (equivClass P x).Finite
  · exact (hS.existsUnique_mem_equivClass hfin).unique ⟨hx, P.refl' x⟩ ⟨hy, hxy⟩
  · have hmem : x ∈ S ∩ equivClass P x := ⟨hx, P.refl' x⟩
    rw [hS.2.2 x hfin] at hmem
    exact hmem.elim

/-- Every finite-class representative is contained in the union of finite equivalence classes. -/
theorem IsFiniteClassRep.subset_finiteClassUnion {P : Setoid J} {S : Set J}
    (hS : IsFiniteClassRep P S) : S ⊆ finiteClassUnion P := by
  intro x hx
  by_contra hinf
  have hmem : x ∈ S ∩ equivClass P x := ⟨hx, P.refl' x⟩
  rw [hS.2.2 x hinf] at hmem
  exact hmem

/-- The `P`-saturation of any finite-class representative equals `P.finiteClassUnion`. -/
theorem IsFiniteClassRep.saturation_eq_finiteClassUnion {P : Setoid J} {S : Set J}
    (hS : IsFiniteClassRep P S) : saturation P S = finiteClassUnion P := by
  ext x
  refine ⟨fun ⟨_, hyS, hyx⟩ ↦ ?_, fun hxfin ↦ ?_⟩
  · simpa [equivClass_eq_iff.mpr (P.symm' hyx)] using hS.subset_finiteClassUnion hyS
  · obtain ⟨y, ⟨hyS, hxy⟩, _⟩ := hS.existsUnique_mem_equivClass hxfin
    exact ⟨y, hyS, P.symm' hxy⟩

/-- The join `P ⊔ Q` of two Borel partitions is a Borel partition. -/
theorem isBorelPartition_sup {P Q : Setoid J} (hP : IsBorelPartition P)
    (hQ : IsBorelPartition Q) : IsBorelPartition (P ⊔ Q) := by
  intro A hA
  let U : ℕ → Set J :=
    Nat.rec A fun k Uk ↦ if Even k then saturation P Uk else saturation Q Uk
  have hU_succ : ∀ k, U (k + 1) = if Even k then saturation P (U k) else saturation Q (U k) :=
    fun _ ↦ rfl
  have hU_meas : ∀ k, MeasurableSet (U k) := by
    intro k
    induction k with
    | zero => exact hA
    | succ k ih =>
      rw [hU_succ]
      split_ifs
      · exact hP (U k) ih
      · exact hQ (U k) ih
  have hU_step : ∀ k, U k ⊆ U (k + 1) := by
    intro k; rw [hU_succ]; split_ifs
    · exact subset_saturation P (U k)
    · exact subset_saturation Q (U k)
  have hU_sub : ∀ k, U k ⊆ saturation (P ⊔ Q) A := by
    intro k
    induction k with
    | zero => exact subset_saturation (P ⊔ Q) A
    | succ k ih =>
      rw [hU_succ]; split_ifs
      · exact (saturation_mono_left le_sup_left (U k)).trans
          ((saturation_mono (P ⊔ Q) ih).trans (saturation_idempotent (P ⊔ Q) A).subset)
      · exact (saturation_mono_left le_sup_right (U k)).trans
          ((saturation_mono (P ⊔ Q) ih).trans (saturation_idempotent (P ⊔ Q) A).subset)
  have hW_P : ∀ ⦃x y : J⦄, P x y → x ∈ ⋃ k, U k → y ∈ ⋃ k, U k := by
    intro x y hxy hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    by_cases hk : Even k
    · refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
      simp only [hU_succ, hk, ↓reduceIte]
      exact ⟨x, hxk, hxy⟩
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      refine Set.mem_iUnion.mpr ⟨k + 2, ?_⟩
      simp only [hU_succ, hk1, ↓reduceIte]
      exact ⟨x, hU_step k hxk, hxy⟩
  have hW_Q : ∀ ⦃x y : J⦄, Q x y → x ∈ ⋃ k, U k → y ∈ ⋃ k, U k := by
    intro x y hxy hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      refine Set.mem_iUnion.mpr ⟨k + 2, ?_⟩
      simp only [hU_succ, hk1, ↓reduceIte]
      exact ⟨x, hU_step k hxk, hxy⟩
    · refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
      simp only [hU_succ, hk, ↓reduceIte]
      exact ⟨x, hxk, hxy⟩
  have hW_sup : ∀ ⦃x y : J⦄, (P ⊔ Q) x y → (x ∈ ⋃ k, U k ↔ y ∈ ⋃ k, U k) := by
    intro x y hxy
    rw [Setoid.sup_eq_eqvGen] at hxy
    induction hxy with
    | rel _ _ hab =>
      rcases hab with hPab | hQab
      · exact ⟨hW_P hPab, hW_P (P.symm' hPab)⟩
      · exact ⟨hW_Q hQab, hW_Q (Q.symm' hQab)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hEq : saturation (P ⊔ Q) A = ⋃ k, U k := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset hU_sub)
    rintro y ⟨x, hxA, hxy⟩
    exact (hW_sup hxy).mp (Set.mem_iUnion.mpr ⟨0, hxA⟩)
  exact hEq ▸ MeasurableSet.iUnion hU_meas

end Measurable

section MeasurableSingleton

variable {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Every equivalence class of a Borel partition on a space with measurable singletons is
measurable. -/
theorem IsBorelPartition.measurableSet_equivClass {P : Setoid J} (hP : IsBorelPartition P)
    (x : J) : MeasurableSet (equivClass P x) := by
  rw [← saturation_singleton]
  exact hP {x} (measurableSet_singleton x)

/-- The meet `P ⊓ Q` of two Borel partitions is a Borel partition whenever `Q` has countably many
equivalence classes. -/
theorem isBorelPartition_inf_of_countable {P Q : Setoid J} (hP : IsBorelPartition P)
    (hQ : IsBorelPartition Q) (hcnt : Countable (Quotient Q)) : IsBorelPartition (P ⊓ Q) := by
  have : Countable (Quotient Q) := hcnt
  intro A hA
  rw [saturation_inf_eq_iUnion]
  refine MeasurableSet.iUnion fun c ↦ ?_
  have hc : MeasurableSet {y : J | Quotient.mk Q y = c} := by
    induction c using Quotient.inductionOn with
    | h z =>
      have hEq : {y : J | Quotient.mk Q y = Quotient.mk Q z} = equivClass Q z := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_equivClass_iff]
        exact ⟨fun h ↦ Q.symm' (Quotient.exact h), fun h ↦ Quotient.sound (Q.symm' h)⟩
      exact hEq ▸ hQ.measurableSet_equivClass z
  exact hc.inter (hP _ (hc.inter hA))

end MeasurableSingleton

/-! ### Cardinality measurability and finite-class representatives on standard Borel spaces -/

section StandardBorel

open MeasureTheory

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private def ratInterval {m : ℕ} (q : Fin (m + 1) → ℚ) (i : Fin (m + 2)) : Set ℝ :=
  (if h : 0 < i.1 then Set.Ioi (q ⟨i.1 - 1, by omega⟩ : ℝ) else Set.univ) ∩
    (if h : i.1 < m + 1 then Set.Iio (q ⟨i.1, h⟩ : ℝ) else Set.univ)

private lemma measurableSet_ratInterval {m : ℕ} (q : Fin (m + 1) → ℚ) (i : Fin (m + 2)) :
    MeasurableSet (ratInterval q i) := by
  unfold ratInterval
  refine MeasurableSet.inter ?_ ?_ <;> split_ifs
  · exact measurableSet_Ioi
  · exact MeasurableSet.univ
  · exact measurableSet_Iio
  · exact MeasurableSet.univ

private lemma mem_ratInterval_iff {m : ℕ} {q : Fin (m + 1) → ℚ} {i : Fin (m + 2)} {r : ℝ} :
    r ∈ ratInterval q i ↔
      (∀ h : 0 < i.1, (q ⟨i.1 - 1, by omega⟩ : ℝ) < r) ∧
        (∀ h : i.1 < m + 1, r < (q ⟨i.1, h⟩ : ℝ)) := by
  unfold ratInterval
  simp only [Set.mem_inter_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ by simpa [h] using h1, fun h ↦ by simpa [h] using h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · split_ifs with h
    · exact h1 h
    · trivial
  · split_ifs with h
    · exact h2 h
    · trivial

private lemma pairwise_disjoint_ratInterval {m : ℕ} {q : Fin (m + 1) → ℚ} (hq : StrictMono q)
    {i j : Fin (m + 2)} (hij : i < j) {r : ℝ} (hi : r ∈ ratInterval q i)
    (hj : r ∈ ratInterval q j) : False := by
  have hi_lt : i.1 < m + 1 := by omega
  have hj_pos : 0 < j.1 := by omega
  have h1 : r < (q ⟨i.1, hi_lt⟩ : ℝ) := (mem_ratInterval_iff.mp hi).2 hi_lt
  have h2 : (q ⟨j.1 - 1, by omega⟩ : ℝ) < r := (mem_ratInterval_iff.mp hj).1 hj_pos
  have hle : (⟨i.1, hi_lt⟩ : Fin (m + 1)) ≤ ⟨j.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  exact lt_asymm (lt_of_lt_of_le h1 (Rat.cast_le.mpr (hq.monotone hle))) h2

/-- For a Borel partition `P` on a standard Borel space `J`, a measurable set `A : Set J`, and
`k : ℕ`, the set `{x : J | (k : ℕ∞) ≤ (P.equivClass x ∩ A).encard}` is measurable. -/
theorem measurableSet_encard_inter_ge {P : Setoid J} {A : Set J} (hP : IsBorelPartition P)
    (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet {x : J | (k : ℕ∞) ≤ (equivClass P x ∩ A).encard} := by
  match k with
  | 0 =>
    have hEq : {x : J | ((0 : ℕ) : ℕ∞) ≤ (equivClass P x ∩ A).encard} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ by simp
    exact hEq ▸ MeasurableSet.univ
  | 1 =>
    have hEq : {x : J | ((1 : ℕ) : ℕ∞) ≤ (equivClass P x ∩ A).encard} = saturation P A := by
      ext x
      simp only [Set.mem_ofPred_eq, Nat.cast_one, Set.one_le_encard_iff_nonempty,
        mem_saturation_iff_nonempty_inter]
    exact hEq ▸ hP A hA
  | m + 2 =>
    let e : J → ℝ := embeddingReal J
    have he_meas : Measurable e := measurable_embeddingReal J
    have hEq :
        {x : J | ((m + 2 : ℕ) : ℕ∞) ≤ (equivClass P x ∩ A).encard} =
          ⋃ q : {q : Fin (m + 1) → ℚ // StrictMono q},
            ⋂ i : Fin (m + 2), saturation P (A ∩ e ⁻¹' ratInterval q.1 i) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, mem_saturation_iff,
        Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hle
        let _ : LinearOrder J := Descriptive.borelLinearOrder J
        obtain ⟨s, hsub, hcard⟩ := Set.exists_subset_encard_eq hle
        have hfin : s.Finite := Set.finite_of_encard_eq_coe hcard
        have hfinCard : hfin.toFinset.card = m + 2 := by
          rw [← ENat.natCast_inj, ← hfin.encard_eq_coe_toFinset_card, hcard]
        let f : Fin (m + 2) ↪o J := hfin.toFinset.orderEmbOfFin hfinCard
        have hf_lt : ∀ j : Fin (m + 1), e (f j.castSucc) < e (f j.succ) := fun _ ↦
          Descriptive.borelLT_iff.mp (f.strictMono Fin.castSucc_lt_succ)
        choose q hq_left hq_right using fun j : Fin (m + 1) ↦ exists_rat_btwn (hf_lt j)
        have hq_mono : StrictMono q := fun j₁ j₂ hj ↦ by
          have hstep : j₁.succ ≤ j₂.castSucc := Fin.mk_le_mk.mpr hj
          have hle_ef : e (f j₁.succ) ≤ e (f j₂.castSucc) :=
            Descriptive.borelLE_iff.mp (f.monotone hstep)
          exact Rat.cast_lt.mp (lt_trans (lt_of_lt_of_le (hq_right j₁) hle_ef) (hq_left j₂))
        refine ⟨⟨q, hq_mono⟩, fun i ↦ ?_⟩
        obtain ⟨hPx, hAfi⟩ :=
          hsub (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hfinCard i))
        refine ⟨f i, ⟨hAfi, mem_ratInterval_iff.mpr ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩⟩, P.symm' hPx⟩
        · have hj : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ = i := Fin.ext (by simp; omega)
          have h := hq_right ⟨i.1 - 1, by omega⟩
          rwa [hj] at h
        · have hj : (⟨i.1, hlt⟩ : Fin (m + 1)).castSucc = i := Fin.ext rfl
          have h := hq_left ⟨i.1, hlt⟩
          rwa [hj] at h
      · rintro ⟨⟨q, hq⟩, hsat⟩
        choose y hy using hsat
        have hy_inj : Function.Injective y := fun i j hij ↦ by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact pairwise_disjoint_ratInterval hq hlt (hy i).1.2 (hij ▸ (hy j).1.2)
          · exact pairwise_disjoint_ratInterval hq hgt (hy j).1.2 (hij.symm ▸ (hy i).1.2)
        have hsub : Set.range y ⊆ equivClass P x ∩ A := by
          rintro _ ⟨i, rfl⟩
          exact ⟨P.symm' (hy i).2, (hy i).1.1⟩
        have hcard : (Set.range y).encard = (m + 2 : ℕ) := by
          rw [hy_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        exact hcard ▸ Set.encard_le_encard hsub
    rw [hEq]
    exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iInter fun i ↦
      hP _ (hA.inter (he_meas (measurableSet_ratInterval q.1 i)))

/-- For a Borel partition `P` on a standard Borel space `J`, a measurable set `A : Set J`, and
`k : ℕ∞` (finite or `⊤`), the set `{x : J | (P.equivClass x ∩ A).encard = k}` is measurable. -/
theorem measurableSet_encard_inter_eq {P : Setoid J} {A : Set J} (hP : IsBorelPartition P)
    (hA : MeasurableSet A) (k : ℕ∞) :
    MeasurableSet {x : J | (equivClass P x ∩ A).encard = k} := by
  cases k with
  | top =>
    have hEq : {x : J | (equivClass P x ∩ A).encard = ⊤} =
        ⋂ n : ℕ, {x : J | (n : ℕ∞) ≤ (equivClass P x ∩ A).encard} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      generalize (equivClass P x ∩ A).encard = c
      cases c with
      | top => simp
      | coe m =>
        simp only [ENat.natCast_ne_top, false_iff, not_forall, ENat.natCast_le_natCast]
        exact ⟨m + 1, by omega⟩
    exact hEq ▸ MeasurableSet.iInter fun n ↦ measurableSet_encard_inter_ge hP hA n
  | coe k =>
    have hEq : {x : J | (equivClass P x ∩ A).encard = (k : ℕ∞)} =
        {x : J | (k : ℕ∞) ≤ (equivClass P x ∩ A).encard} \
          {x : J | ((k + 1 : ℕ) : ℕ∞) ≤ (equivClass P x ∩ A).encard} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      generalize (equivClass P x ∩ A).encard = c
      cases c with
      | top => simp
      | coe m => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega
    exact hEq ▸ (measurableSet_encard_inter_ge hP hA k).diff
      (measurableSet_encard_inter_ge hP hA (k + 1))

/-- For a Borel partition `P` on a standard Borel space `J` and a measurable set `A : Set J`, the
intersection cardinality map `x ↦ (P.equivClass x ∩ A).encard` is measurable. -/
theorem IsBorelPartition.measurable_encard_equivClass_inter {P : Setoid J} {A : Set J}
    (hP : IsBorelPartition P) (hA : MeasurableSet A) :
    Measurable (fun x : J ↦ (equivClass P x ∩ A).encard) :=
  measurable_to_countable' fun k ↦ measurableSet_encard_inter_eq hP hA k

/-- For a Borel partition `P` on a standard Borel space `J`, the class-size map
`x ↦ (P.equivClass x).encard` is measurable. -/
theorem IsBorelPartition.measurable_encard_equivClass {P : Setoid J} (hP : IsBorelPartition P) :
    Measurable (fun x : J ↦ (equivClass P x).encard) := by
  simpa only [Set.inter_univ] using hP.measurable_encard_equivClass_inter MeasurableSet.univ

/-- For a Borel partition `P` on a standard Borel space `J` and a measurable set `A : Set J`, the
finite-valued intersection cardinality map `x ↦ (P.equivClass x ∩ A).ncard` is measurable. -/
theorem IsBorelPartition.measurable_ncard_equivClass_inter {P : Setoid J} {A : Set J}
    (hP : IsBorelPartition P) (hA : MeasurableSet A) :
    Measurable (fun x : J ↦ (equivClass P x ∩ A).ncard) :=
  (measurable_from_top (f := ENat.toNat)).comp (hP.measurable_encard_equivClass_inter hA)

/-- For a Borel partition `P` on a standard Borel space `J`, the finite-valued class-size map
`x ↦ (P.equivClass x).ncard` is measurable. -/
theorem IsBorelPartition.measurable_ncard_equivClass {P : Setoid J} (hP : IsBorelPartition P) :
    Measurable (fun x : J ↦ (equivClass P x).ncard) :=
  (measurable_from_top (f := ENat.toNat)).comp hP.measurable_encard_equivClass

/-- For a Borel partition `P` on a standard Borel space `J` and `k : ℕ∞`, the union
`{x : J | (P.equivClass x).encard = k}` of `k`-element classes is measurable. -/
theorem IsBorelPartition.measurableSet_equivClass_encard_eq {P : Setoid J}
    (hP : IsBorelPartition P) (k : ℕ∞) :
    MeasurableSet {x : J | (equivClass P x).encard = k} := by
  simpa only [Set.inter_univ] using measurableSet_encard_inter_eq hP MeasurableSet.univ k

/-- For a Borel partition `P` on a standard Borel space `J`, the union `P.finiteClassUnion` of
finite classes is measurable. -/
theorem IsBorelPartition.measurableSet_finiteClassUnion {P : Setoid J}
    (hP : IsBorelPartition P) : MeasurableSet (finiteClassUnion P) := by
  have hEq : finiteClassUnion P = {x : J | (equivClass P x).encard = ⊤}ᶜ := by
    ext x; simp
  exact hEq ▸ (hP.measurableSet_equivClass_encard_eq ⊤).compl

/-- Every Borel partition `P` on a standard Borel space `J` admits a Borel finite-class
representative `S : Set J`. -/
theorem IsBorelPartition.exists_isFiniteClassRep {P : Setoid J} (hP : IsBorelPartition P) :
    ∃ S : Set J, IsFiniteClassRep P S := by
  let e : J → ℝ := embeddingReal J
  have he_meas : Measurable e := measurable_embeddingReal J
  let U : ℚ → Set J := fun q ↦ {x : J | (equivClass P x ∩ e ⁻¹' Set.Iio (q : ℝ)).encard = 1}
  let V : ℚ → Set J := fun q ↦ U q ∩ finiteClassUnion P ∩ e ⁻¹' Set.Iio (q : ℝ)
  let S : Set J := ⋃ q : ℚ, V q
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iUnion fun q ↦ ?_
    have hIio : MeasurableSet (e ⁻¹' Set.Iio (q : ℝ)) := he_meas measurableSet_Iio
    exact ((measurableSet_encard_inter_eq hP hIio 1).inter
      hP.measurableSet_finiteClassUnion).inter hIio
  have hS_mem :
      ∀ x : J, x ∈ S ↔ (equivClass P x).Finite ∧ ∀ y ∈ equivClass P x, e x ≤ e y := by
    intro x
    have : Nonempty J := ⟨x⟩
    constructor
    · intro hxS
      obtain ⟨q, ⟨hxU, hxfin⟩, hxq⟩ := Set.mem_iUnion.mp hxS
      refine ⟨hxfin, fun y hy ↦ ?_⟩
      by_contra hlt
      have hyx : e y < e x := lt_of_not_ge hlt
      obtain ⟨z, hz⟩ := Set.encard_eq_one.mp hxU
      have hxz : x = z := Set.mem_singleton_iff.mp (hz ▸ ⟨P.refl' x, hxq⟩)
      have hyz : y = z := Set.mem_singleton_iff.mp (hz ▸ ⟨hy, lt_trans hyx hxq⟩)
      exact lt_irrefl (e x) ((hxz.trans hyz.symm) ▸ hyx)
    · rintro ⟨hfin, hmin⟩
      let T : Set J := equivClass P x \ {x}
      have hT_fin : T.Finite := hfin.subset Set.sdiff_subset
      have hq_exists : ∃ q : ℚ, e x < (q : ℝ) ∧ ∀ y ∈ T, (q : ℝ) ≤ e y := by
        by_cases hT_ne : T.Nonempty
        · let m : J := Descriptive.borelMin T
          have hmT : m ∈ T := Descriptive.borelMin_mem hT_ne hT_fin
          have hm_le : ∀ y ∈ T, e m ≤ e y := fun y hy ↦
            Descriptive.borelLE_iff.mp (Descriptive.borelLE_borelMin hT_ne hT_fin hy)
          have hxm : e x < e m :=
            Descriptive.borelLT_iff.mp (Descriptive.borelLT_iff_borelLE_and_ne.mpr
              ⟨Descriptive.borelLE_iff.mpr (hmin m hmT.1), Ne.symm hmT.2⟩)
          obtain ⟨q, hxq, hqm⟩ := exists_rat_btwn hxm
          exact ⟨q, hxq, fun y hy ↦ le_trans (le_of_lt hqm) (hm_le y hy)⟩
        · obtain ⟨q, hxq⟩ := exists_rat_gt (e x)
          exact ⟨q, hxq, fun y hy ↦ (hT_ne ⟨y, hy⟩).elim⟩
      obtain ⟨q, hxq, hqT⟩ := hq_exists
      refine Set.mem_iUnion.mpr ⟨q, ⟨?_, hfin⟩, hxq⟩
      have hinter : equivClass P x ∩ e ⁻¹' Set.Iio (q : ℝ) = {x} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff]
        refine ⟨fun ⟨hy, hyq⟩ ↦ ?_, ?_⟩
        · by_contra hne
          exact not_lt_of_ge (hqT y ⟨hy, hne⟩) hyq
        · rintro rfl
          exact ⟨P.refl' y, hxq⟩
      change (equivClass P x ∩ e ⁻¹' Set.Iio (q : ℝ)).encard = 1
      rw [hinter, Set.encard_singleton]
  refine ⟨S, hS_meas, fun x hfin ↦ ?_, fun x hinf ↦ ?_⟩
  · have : Nonempty J := ⟨x⟩
    let m : J := Descriptive.borelMin (equivClass P x)
    have hm_mem : m ∈ equivClass P x := Descriptive.borelMin_mem (equivClass_nonempty P x) hfin
    have hm_le : ∀ y ∈ equivClass P x, e m ≤ e y := fun y hy ↦
      Descriptive.borelLE_iff.mp (Descriptive.borelLE_borelMin (equivClass_nonempty P x) hfin hy)
    have hEq : S ∩ equivClass P x = {m} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzS, hz⟩
        have hz_le : ∀ y ∈ equivClass P z, e z ≤ e y := ((hS_mem z).mp hzS).2
        have hcls : equivClass P z = equivClass P x := equivClass_eq_iff.mpr (P.symm' hz)
        exact (Descriptive.borelMin_eq_of_mem_of_forall_borelLE hz fun y hy ↦
          Descriptive.borelLE_iff.mpr (hz_le y (hcls.symm ▸ hy))).symm
      · rintro rfl
        have hcls : equivClass P m = equivClass P x := equivClass_eq_iff.mpr (P.symm' hm_mem)
        exact ⟨(hS_mem m).mpr ⟨hcls ▸ hfin, fun y hy ↦ hm_le y (hcls ▸ hy)⟩, hm_mem⟩
    rw [hEq, Set.encard_singleton]
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyS hyx
    have hcls : equivClass P y = equivClass P x := equivClass_eq_iff.mpr (P.symm' hyx)
    exact hinf (hcls ▸ ((hS_mem y).mp hyS).1)

end StandardBorel

/-! ### Concrete non-vacuity witnesses on `ℝ` -/

section Examples

/-- Concrete Borel partition on `ℝ` pairing `x` with `-x` when `|x| < 1` and collapsing
`{x : ℝ | 1 ≤ |x|}` into a single infinite equivalence class. -/
noncomputable def realMixedPartition : Setoid ℝ :=
  Setoid.ker fun x : ℝ ↦ if |x| < 1 then |x| else 1

theorem realMixedPartition_def :
    realMixedPartition = Setoid.ker (fun x : ℝ ↦ if |x| < 1 then |x| else 1) := rfl

private lemma equivClass_realMixedPartition_of_lt {x : ℝ} (hx : |x| < 1) :
    equivClass realMixedPartition x = {x, -x} := by
  ext y
  simp only [mem_equivClass_iff, realMixedPartition, Setoid.ker_def, hx, ↓reduceIte,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs with hy
  · rw [eq_comm, abs_eq_abs]
  · refine ⟨fun h ↦ by linarith, ?_⟩
    rintro (rfl | rfl)
    · exact (hy hx).elim
    · exact (hy (by simpa [abs_neg] using hx)).elim

private lemma equivClass_realMixedPartition_of_ge {x : ℝ} (hx : 1 ≤ |x|) :
    equivClass realMixedPartition x = {y : ℝ | 1 ≤ |y|} := by
  ext y
  simp only [mem_equivClass_iff, realMixedPartition, Setoid.ker_def, not_lt_of_ge hx, ↓reduceIte,
    Set.mem_ofPred_eq]
  split_ifs with hy
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ not_lt.mp hy, fun _ ↦ rfl⟩

/-- `realMixedPartition` is a Borel partition on the standard Borel space `ℝ`. -/
theorem isBorelPartition_realMixedPartition : IsBorelPartition realMixedPartition := by
  classical
  intro A hA
  have hlt_meas : MeasurableSet {y : ℝ | |y| < 1} := continuous_abs.measurable measurableSet_Iio
  have hge_meas : MeasurableSet {y : ℝ | 1 ≤ |y|} := continuous_abs.measurable measurableSet_Ici
  have hEq : saturation realMixedPartition A =
      ({y : ℝ | |y| < 1} ∩ (A ∪ (fun y : ℝ ↦ -y) ⁻¹' A)) ∪
        if (A ∩ {z : ℝ | 1 ≤ |z|}).Nonempty then {y : ℝ | 1 ≤ |y|} else ∅ := by
    ext y
    rw [mem_saturation_iff_nonempty_inter]
    by_cases hy : |y| < 1
    · rw [equivClass_realMixedPartition_of_lt hy]
      have hy_not_ge : ¬ 1 ≤ |y| := not_le_of_gt hy
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨_, rfl | rfl, hzA⟩
        · exact Or.inl ⟨hy, Or.inl hzA⟩
        · exact Or.inl ⟨hy, Or.inr hzA⟩
      · rintro (⟨_, hyA | hnyA⟩ | hright)
        · exact ⟨y, Set.mem_insert y {-y}, hyA⟩
        · exact ⟨-y, Set.mem_insert_of_mem y (Set.mem_singleton (-y)), hnyA⟩
        · split_ifs at hright
          · exact (hy_not_ge hright).elim
          · exact hright.elim
    · have hy_ge : 1 ≤ |y| := not_lt.mp hy
      rw [equivClass_realMixedPartition_of_ge hy_ge]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hne
        have hne' : (A ∩ {z : ℝ | 1 ≤ |z|}).Nonempty := by rwa [Set.inter_comm]
        exact Or.inr (by simpa [hne'] using hy_ge)
      · rintro (⟨hylt, _⟩ | hright)
        · exact (hy hylt).elim
        · split_ifs at hright with hne'
          · rwa [Set.inter_comm]
          · exact hright.elim
  rw [hEq]
  refine (hlt_meas.inter (hA.union (measurable_neg hA))).union ?_
  split_ifs
  · exact hge_meas
  · exact MeasurableSet.empty

/-- The union of finite classes of `realMixedPartition` is `{x : ℝ | |x| < 1}`. -/
theorem finiteClassUnion_realMixedPartition :
    finiteClassUnion realMixedPartition = {x : ℝ | |x| < 1} := by
  ext x
  simp only [mem_finiteClassUnion_iff, Set.mem_ofPred_eq]
  refine ⟨fun hfin ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx
    rw [equivClass_realMixedPartition_of_ge (not_lt.mp hx)] at hfin
    have hinf : ({y : ℝ | 1 ≤ |y|}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n + 1 : ℝ))
        (fun a b h ↦ by exact_mod_cast add_right_cancel h) fun n ↦ by
          have hpos : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
          rw [Set.mem_ofPred_eq, abs_of_nonneg hpos]
          linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hinf hfin
  · rw [equivClass_realMixedPartition_of_lt hx]
    exact (Set.finite_singleton (-x)).insert x

/-- The half-open interval `[0, 1)` is a concrete Borel finite-class representative for
`realMixedPartition`. -/
theorem isFiniteClassRep_realMixedPartition :
    IsFiniteClassRep realMixedPartition (Set.Ico (0 : ℝ) 1) := by
  refine ⟨measurableSet_Ico, fun x hxfin ↦ ?_, fun x hxinf ↦ ?_⟩
  · have hx : |x| < 1 := by
      have : x ∈ finiteClassUnion realMixedPartition := hxfin
      rwa [finiteClassUnion_realMixedPartition] at this
    rw [equivClass_realMixedPartition_of_lt hx]
    have hEq : Set.Ico (0 : ℝ) 1 ∩ {x, -x} = {|x|} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨hy0, _⟩, hy⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨⟨abs_nonneg x, hx⟩, abs_choice x⟩⟩
      rcases hy with rfl | rfl
      · exact (abs_of_nonneg hy0).symm
      · exact (abs_of_nonpos (by linarith)).symm
    rw [hEq, Set.encard_singleton]
  · have hx : 1 ≤ |x| := by
      have hnot : x ∉ finiteClassUnion realMixedPartition := hxinf
      rw [finiteClassUnion_realMixedPartition] at hnot
      exact not_lt.mp hnot
    rw [equivClass_realMixedPartition_of_ge hx]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨hy0, hy1⟩ hge
    rw [abs_of_nonneg hy0] at hge
    linarith

/-- Non-vacuity witness: `realMixedPartition.finiteClassUnion` is strictly nontrivial, containing
`0` and excluding `1`. -/
theorem zero_mem_and_one_notMem_finiteClassUnion_realMixedPartition :
    (0 : ℝ) ∈ finiteClassUnion realMixedPartition ∧
      (1 : ℝ) ∉ finiteClassUnion realMixedPartition := by
  rw [finiteClassUnion_realMixedPartition]
  simp

end Examples

end Papers.arxiv_2311_03868
