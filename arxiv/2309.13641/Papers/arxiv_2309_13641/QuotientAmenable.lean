module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Trinity Vittadello, "Transformations
   on hypergraph families", arXiv:2309.13641 (v1), https://arxiv.org/abs/2309.13641v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13641.Quotient
public import Papers.arxiv_2309_13641.Transformations

/-!
# Amenable Hypergraph Transformations, Quotient Commutativity, and Preserving Relations

This module formalizes Section 4.1 (`def:AmenQuotHT`, Remark, `Proposition:CommQuotHT`,
`def:presER`, and Remark) together with Lemma `lemma:RequivH` (Section 4.2.2) of Sean Trinity
Vittadello, *Transformations on hypergraph families* (`arXiv:2309.13641v1`), all under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2309_13641.HypergraphTransform.QuotWellDefined`,
  `Papers.arxiv_2309_13641.HypergraphTransform.partialQuot`,
  `Papers.arxiv_2309_13641.HypergraphTransform.DQuot`,
  `Papers.arxiv_2309_13641.HypergraphTransform.IsAmenable`,
  `Papers.arxiv_2309_13641.HypergraphTransform.DQuotWellDefined`,
  `Papers.arxiv_2309_13641.HypergraphTransform.quotTransform`: quotient partial
  transformations, quotient maximal subsets, amenability, and quotient hypergraph transformations
  (`def:AmenQuotHT` and Remark).
- `Papers.arxiv_2309_13641.ambQuotientFamily_coincidenceSet_subset`: quotient inclusion of
  coincidence sets for amenable hypergraph transformations (`Proposition:CommQuotHT`).
- `Papers.arxiv_2309_13641.IsDistPreserving`,
  `Papers.arxiv_2309_13641.IsDisjointnessPreserving`,
  `Papers.arxiv_2309_13641.isCompMaxSubset_components_subset_of_isAmenable`: component- and
  disjointness-preserving equivalence relations (`def:presER` and Remark).
- `Papers.arxiv_2309_13641.vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving`,
  `Papers.arxiv_2309_13641.vertDisjoint_iff_of_ambQuotient_eq`: characterization of vertex
  disjointness under `W`-disjointness preserving equivalence relations (`lemma:RequivH`).
- `Papers.arxiv_2309_13641.exists_nontrivial_amenable_commQuotHT_witness`: concrete `Fin 4`
  non-vacuity witness demonstrating nontrivial amenable hypergraph transformations and
  `Proposition:CommQuotHT`.

## Source correspondence

- `main.tex` (`arXiv:2309.13641v1`):
  - `\label{def:AmenQuotHT}` and Remark: `HypergraphTransform.QuotWellDefined`,
    `HypergraphTransform.partialQuot`, `HypergraphTransform.DQuot`,
    `HypergraphTransform.IsAmenable`, `HypergraphTransform.DQuotWellDefined`,
    `HypergraphTransform.IsAmenable.dQuotWellDefined`, `HypergraphTransform.quotTransform`,
    `HypergraphTransform.quotTransform_D_eq_DQuot`.
  - `\label{Proposition:CommQuotHT}`: `ambQuotientFamily_coincidenceSet_subset` (generalized to
    all `n : ℕ`).
  - `\label{def:presER}` and Remark: `IsDistPreserving`, `IsDisjointnessPreserving`,
    `isCompMaxSubset_components_subset_of_isAmenable`.
  - `\label{lemma:RequivH}`: `vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving`,
    `vertDisjoint_iff_of_ambQuotient_eq`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2309_13641

/-! ### Amenable and Quotient Hypergraph Transformations (`def:AmenQuotHT`) -/

section AmenableQuotient

namespace HypergraphTransform

variable {V M : Type*} {loops : Bool}

/-- A hypergraph transformation `T` has a *well-defined quotient map* with respect to `R` if
`X // R = Y // R` implies `T(X) // R = T(Y) // R` for all `X, Y ∈ T.dom`. -/
def QuotWellDefined (T : HypergraphTransform V M loops) (R : Setoid V) : Prop :=
  ∀ X Y (hX : X ∈ T.dom) (hY : Y ∈ T.dom),
    X.ambQuotient R = Y.ambQuotient R →
      (T.apply X hX).ambQuotient R = (T.apply Y hY).ambQuotient R

lemma quotWellDefined_def (T : HypergraphTransform V M loops) (R : Setoid V) :
    T.QuotWellDefined R ↔
      ∀ X Y (hX : X ∈ T.dom) (hY : Y ∈ T.dom),
        X.ambQuotient R = Y.ambQuotient R →
          (T.apply X hX).ambQuotient R = (T.apply Y hY).ambQuotient R := Iff.rfl

@[simp, grind =] theorem quotWellDefined_iff {T : HypergraphTransform V M loops}
    {R : Setoid V} :
    T.QuotWellDefined R ↔
      ∀ X Y (hX : X ∈ T.dom) (hY : Y ∈ T.dom),
        X.ambQuotient R = Y.ambQuotient R →
          (T.apply X hX).ambQuotient R = (T.apply Y hY).ambQuotient R := Iff.rfl

/-- The quotient partial transformation `π / R : 𝔛 / R → 𝔛_univ / R` defined on each
`X' ∈ 𝔛 / R` by choosing a representative preimage `X ∈ 𝔛` and mapping `X' ↦ T(X) // R`. -/
noncomputable def partialQuot (T : HypergraphTransform V M loops) (R : Setoid V) :
    PartialTransform (Quotient R) Unit loops where
  dom := FinHypergraph.ambQuotientFamily T.dom R
  toFun X' :=
    let h := FinHypergraph.mem_ambQuotientFamily_iff.mp X'.2
    (T.apply (Classical.choose h) (Classical.choose_spec h).1).ambQuotient R

@[simp, grind =] theorem partialQuot_dom (T : HypergraphTransform V M loops) (R : Setoid V) :
    (T.partialQuot R).dom = FinHypergraph.ambQuotientFamily T.dom R := by rfl

theorem mem_partialQuot_dom_iff {T : HypergraphTransform V M loops} {R : Setoid V}
    {X' : FinHypergraph (Quotient R) Unit loops} :
    X' ∈ (T.partialQuot R).dom ↔ ∃ X ∈ T.dom, X.ambQuotient R = X' := by
  rw [partialQuot_dom, FinHypergraph.mem_ambQuotientFamily_iff]

theorem ambQuotient_mem_partialQuot_dom {T : HypergraphTransform V M loops} {R : Setoid V}
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    X.ambQuotient R ∈ (T.partialQuot R).dom :=
  mem_partialQuot_dom_iff.mpr ⟨X, hX, rfl⟩

/-- When `T.QuotWellDefined R` holds, `(T.partialQuot R).apply (X // R) = T(X) // R`. -/
theorem partialQuot_apply {T : HypergraphTransform V M loops} {R : Setoid V}
    (hwd : T.QuotWellDefined R) {X : FinHypergraph V M loops} (hX : X ∈ T.dom)
    (hXq : X.ambQuotient R ∈ (T.partialQuot R).dom) :
    (T.partialQuot R).apply (X.ambQuotient R) hXq = (T.apply X hX).ambQuotient R := by
  have h := FinHypergraph.mem_ambQuotientFamily_iff.mp (partialQuot_dom T R ▸ hXq)
  have hspec := Classical.choose_spec h
  exact hwd (Classical.choose h) X hspec.1 hX hspec.2

theorem partialQuot_apply_of_eq {T : HypergraphTransform V M loops} {R : Setoid V}
    (hwd : T.QuotWellDefined R) {X : FinHypergraph V M loops} (hX : X ∈ T.dom)
    {X' : FinHypergraph (Quotient R) Unit loops} (hEq : X.ambQuotient R = X')
    (hX' : X' ∈ (T.partialQuot R).dom) :
    (T.partialQuot R).apply X' hX' = (T.apply X hX).ambQuotient R := by
  subst hEq; exact partialQuot_apply hwd hX hX'

/-- The quotient set `D_X / R := { S // R | S ∈ D_X }` for `X ∈ T.dom`. -/
noncomputable def DQuot (T : HypergraphTransform V M loops) (R : Setoid V)
    (X : FinHypergraph V M loops) (hX : X ∈ T.dom) :
    Finset (FinHypergraph (Quotient R) Unit loops) :=
  @Finset.image _ _ (Classical.decEq _) (·.ambQuotient R) (T.D X hX)

lemma DQuot_def (T : HypergraphTransform V M loops) (R : Setoid V)
    (X : FinHypergraph V M loops) (hX : X ∈ T.dom) :
    T.DQuot R X hX = @Finset.image _ _ (Classical.decEq _) (·.ambQuotient R) (T.D X hX) := by
  rfl

@[simp, grind =] theorem mem_DQuot_iff {T : HypergraphTransform V M loops} {R : Setoid V}
    {X : FinHypergraph V M loops} {hX : X ∈ T.dom}
    {S' : FinHypergraph (Quotient R) Unit loops} :
    S' ∈ T.DQuot R X hX ↔ ∃ S ∈ T.D X hX, S.ambQuotient R = S' := by
  classical
  rw [DQuot_def, Subsingleton.elim (Classical.decEq (FinHypergraph (Quotient R) Unit loops))
    inferInstance, Finset.mem_image]

theorem coe_DQuot (T : HypergraphTransform V M loops) (R : Setoid V)
    (X : FinHypergraph V M loops) (hX : X ∈ T.dom) :
    (T.DQuot R X hX : Set (FinHypergraph (Quotient R) Unit loops)) =
      FinHypergraph.ambQuotientFamily (T.D X hX : Set (FinHypergraph V M loops)) R := by
  ext S'; simp [FinHypergraph.mem_ambQuotientFamily_iff]

theorem DQuot_subset_ambQuotientFamily_dist (T : HypergraphTransform V M loops) (R : Setoid V)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    (T.DQuot R X hX : Set (FinHypergraph (Quotient R) Unit loops)) ⊆
      FinHypergraph.ambQuotientFamily T.dist R := by
  intro S' hS'
  rcases mem_DQuot_iff.mp (Finset.mem_coe.mp hS') with ⟨S, hSD, rfl⟩
  exact FinHypergraph.mem_ambQuotientFamily_iff.mpr ⟨S, T.D_subset_dist hX hSD, rfl⟩

/-- `T` is *amenable* with respect to `R` (`def:AmenQuotHT`) if `T.partialQuot R` is well defined,
`(T.partialQuot R, T.dist / R)` forms a hypergraph transformation, and `T.DQuot R X hX` is
`(T.dist / R)`-maximal for every `X ∈ T.dom`. -/
def IsAmenable (T : HypergraphTransform V M loops) (R : Setoid V) : Prop :=
  T.QuotWellDefined R ∧
    IsHypergraphTransform (T.partialQuot R) (FinHypergraph.ambQuotientFamily T.dist R) ∧
    ∀ X (hX : X ∈ T.dom),
      IsCompMaxSubset (FinHypergraph.ambQuotientFamily T.dist R) (X.ambQuotient R)
        (T.DQuot R X hX)

lemma isAmenable_def (T : HypergraphTransform V M loops) (R : Setoid V) :
    T.IsAmenable R ↔
      T.QuotWellDefined R ∧
        IsHypergraphTransform (T.partialQuot R) (FinHypergraph.ambQuotientFamily T.dist R) ∧
        ∀ X (hX : X ∈ T.dom),
          IsCompMaxSubset (FinHypergraph.ambQuotientFamily T.dist R) (X.ambQuotient R)
            (T.DQuot R X hX) := Iff.rfl

@[simp, grind =] theorem isAmenable_iff {T : HypergraphTransform V M loops} {R : Setoid V} :
    T.IsAmenable R ↔
      T.QuotWellDefined R ∧
        IsHypergraphTransform (T.partialQuot R) (FinHypergraph.ambQuotientFamily T.dist R) ∧
        ∀ X (hX : X ∈ T.dom),
          IsCompMaxSubset (FinHypergraph.ambQuotientFamily T.dist R) (X.ambQuotient R)
            (T.DQuot R X hX) := Iff.rfl

theorem IsAmenable.quotWellDefined {T : HypergraphTransform V M loops} {R : Setoid V}
    (h : T.IsAmenable R) : T.QuotWellDefined R := h.1

theorem IsAmenable.isHypergraphTransform {T : HypergraphTransform V M loops} {R : Setoid V}
    (h : T.IsAmenable R) :
    IsHypergraphTransform (T.partialQuot R) (FinHypergraph.ambQuotientFamily T.dist R) := h.2.1

theorem IsAmenable.isCompMaxSubset {T : HypergraphTransform V M loops} {R : Setoid V}
    (h : T.IsAmenable R) {X : FinHypergraph V M loops} (hX : X ∈ T.dom) :
    IsCompMaxSubset (FinHypergraph.ambQuotientFamily T.dist R) (X.ambQuotient R)
      (T.DQuot R X hX) := h.2.2 X hX

/-- Well-definedness of the quotient maximal subsets `D_X / R` with respect to `R`. -/
def DQuotWellDefined (T : HypergraphTransform V M loops) (R : Setoid V) : Prop :=
  ∀ X Y (hX : X ∈ T.dom) (hY : Y ∈ T.dom),
    X.ambQuotient R = Y.ambQuotient R → T.DQuot R X hX = T.DQuot R Y hY

lemma DQuotWellDefined_def (T : HypergraphTransform V M loops) (R : Setoid V) :
    T.DQuotWellDefined R ↔
      ∀ X Y (hX : X ∈ T.dom) (hY : Y ∈ T.dom),
        X.ambQuotient R = Y.ambQuotient R → T.DQuot R X hX = T.DQuot R Y hY := Iff.rfl

@[simp, grind =] theorem DQuotWellDefined_iff {T : HypergraphTransform V M loops}
    {R : Setoid V} :
    T.DQuotWellDefined R ↔
      ∀ X Y (hX : X ∈ T.dom) (hY : Y ∈ T.dom),
        X.ambQuotient R = Y.ambQuotient R → T.DQuot R X hX = T.DQuot R Y hY := Iff.rfl

/-- Remark (`subsec:Quotients_def`): amenability implies `D_X / R` is well defined on `X // R`. -/
theorem IsAmenable.dQuotWellDefined {T : HypergraphTransform V M loops} {R : Setoid V}
    (h : T.IsAmenable R) : T.DQuotWellDefined R := fun _ _ hX hY heq ↦
  (isCompMaxSubset_unique (heq ▸ h.isCompMaxSubset hX) (h.isCompMaxSubset hY)).symm

/-- The *quotient hypergraph transformation* `T / R := (𝔛 / R, π / R, 𝒮 / R)` associated to an
amenable hypergraph transformation `T` (`def:AmenQuotHT`). -/
noncomputable def quotTransform (T : HypergraphTransform V M loops) (R : Setoid V)
    (h : T.IsAmenable R) : HypergraphTransform (Quotient R) Unit loops where
  partialMap := T.partialQuot R
  dist := FinHypergraph.ambQuotientFamily T.dist R
  isHT := h.2.1

@[simp, grind =] theorem quotTransform_partialMap (T : HypergraphTransform V M loops)
    (R : Setoid V) (h : T.IsAmenable R) :
    (T.quotTransform R h).partialMap = T.partialQuot R := by rfl

@[simp, grind =] theorem quotTransform_dom (T : HypergraphTransform V M loops)
    (R : Setoid V) (h : T.IsAmenable R) :
    (T.quotTransform R h).dom = FinHypergraph.ambQuotientFamily T.dom R := by rfl

@[simp, grind =] theorem quotTransform_dist (T : HypergraphTransform V M loops)
    (R : Setoid V) (h : T.IsAmenable R) :
    (T.quotTransform R h).dist = FinHypergraph.ambQuotientFamily T.dist R := by rfl

theorem quotTransform_apply {T : HypergraphTransform V M loops} {R : Setoid V}
    (h : T.IsAmenable R) {X : FinHypergraph V M loops} (hX : X ∈ T.dom)
    (hXq : X.ambQuotient R ∈ (T.quotTransform R h).dom) :
    (T.quotTransform R h).apply (X.ambQuotient R) hXq = (T.apply X hX).ambQuotient R := by
  rw [HypergraphTransform.apply_def]
  exact partialQuot_apply h.quotWellDefined hX
    (HypergraphTransform.partialQuot_dom T R ▸ quotTransform_dom T R h ▸ hXq)

theorem quotTransform_apply_of_eq {T : HypergraphTransform V M loops} {R : Setoid V}
    (h : T.IsAmenable R) {X : FinHypergraph V M loops} (hX : X ∈ T.dom)
    {X' : FinHypergraph (Quotient R) Unit loops} (hEq : X.ambQuotient R = X')
    (hX' : X' ∈ (T.quotTransform R h).dom) :
    (T.quotTransform R h).apply X' hX' = (T.apply X hX).ambQuotient R := by
  subst hEq; exact quotTransform_apply h hX hX'

/-- The `(T.dist / R)`-maximal subset of `X // R` in `T.quotTransform R h` equals `T.DQuot R X`.
-/
theorem quotTransform_D_eq_DQuot {T : HypergraphTransform V M loops} {R : Setoid V}
    (h : T.IsAmenable R) {X : FinHypergraph V M loops} (hX : X ∈ T.dom)
    (hXq : X.ambQuotient R ∈ (T.quotTransform R h).dom) :
    (T.quotTransform R h).D (X.ambQuotient R) hXq = T.DQuot R X hX :=
  isCompMaxSubset_unique (h.isCompMaxSubset hX)
    ((quotTransform_dist T R h) ▸ (T.quotTransform R h).D_spec hXq)

end HypergraphTransform

end AmenableQuotient

/-! ### Quotient Commutativity (`Proposition:CommQuotHT`) -/

section QuotientCommutativity

variable {V M : Type*} {loops : Bool}

private lemma partialTransform_apply_congr {U N : Type*} {b : Bool}
    {π : PartialTransform U N b} {X Y : FinHypergraph U N b} (h : X = Y)
    (hX : X ∈ π.dom) (hY : Y ∈ π.dom) : π.apply X hX = π.apply Y hY := by
  subst h; rfl

private lemma compList_ambQuotient_dom_and_apply {R : Setoid V} :
    ∀ {l₁ : List (PartialTransform V M loops)}
      {l₂ : List (PartialTransform (Quotient R) Unit loops)},
      List.Forall₂
        (fun p q ↦
          (∀ X ∈ p.dom, X.ambQuotient R ∈ q.dom) ∧
          (∀ X (hX : X ∈ p.dom) (hXq : X.ambQuotient R ∈ q.dom),
            q.apply (X.ambQuotient R) hXq = (p.apply X hX).ambQuotient R))
        l₁ l₂ →
      (∀ X ∈ (PartialTransform.compList l₁).dom,
        X.ambQuotient R ∈ (PartialTransform.compList l₂).dom) ∧
      (∀ X (hX : X ∈ (PartialTransform.compList l₁).dom)
          (hXq : X.ambQuotient R ∈ (PartialTransform.compList l₂).dom),
        (PartialTransform.compList l₂).apply (X.ambQuotient R) hXq =
          ((PartialTransform.compList l₁).apply X hX).ambQuotient R)
  | [], [], .nil =>
    ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ rfl⟩
  | p :: l₁, q :: l₂, .cons ⟨hpq_dom, hpq_apply⟩ htail => by
    obtain ⟨ih_dom, ih_apply⟩ := compList_ambQuotient_dom_and_apply htail
    refine ⟨fun X hX ↦ ?_, fun X hX hXq ↦ ?_⟩
    · rw [PartialTransform.compList_cons, PartialTransform.mem_comp_dom_iff] at hX ⊢
      have hXq : X.ambQuotient R ∈ q.dom := hpq_dom X hX.1
      refine ⟨hXq, ?_⟩
      rw [hpq_apply X hX.1 hXq]
      exact ih_dom _ hX.2
    · let hX' : X ∈ ((PartialTransform.compList l₁).comp p).dom := hX
      let hXq' : X.ambQuotient R ∈ ((PartialTransform.compList l₂).comp q).dom := hXq
      change ((PartialTransform.compList l₂).comp q).apply (X.ambQuotient R) hXq' =
        (((PartialTransform.compList l₁).comp p).apply X hX').ambQuotient R
      rw [PartialTransform.comp_apply, PartialTransform.comp_apply]
      have heq : q.apply (X.ambQuotient R) hXq'.1 = (p.apply X hX'.1).ambQuotient R :=
        hpq_apply X hX'.1 hXq'.1
      have hYq : (p.apply X hX'.1).ambQuotient R ∈ (PartialTransform.compList l₂).dom :=
        ih_dom _ hX'.2
      exact (partialTransform_apply_congr heq hXq'.2 hYq).trans (ih_apply _ hX'.2 hYq)

private lemma forall₂_ofFn_rel {α β : Type*} (Rel : α → β → Prop) :
    ∀ {n : ℕ} (f : Fin n → α) (g : Fin n → β),
      (∀ i : Fin n, Rel (f i) (g i)) → List.Forall₂ Rel (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | _ + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0)
      (forall₂_ofFn_rel Rel (fun i ↦ f i.succ) (fun i ↦ g i.succ) fun i ↦ h i.succ)

private lemma compPerm_forall₂_agree {n : ℕ} {R : Setoid V}
    {π : Fin n → PartialTransform V M loops}
    {π' : Fin n → PartialTransform (Quotient R) Unit loops}
    (hdom : ∀ i X, X ∈ (π i).dom → X.ambQuotient R ∈ (π' i).dom)
    (happ : ∀ i X (hX : X ∈ (π i).dom) (hXq : X.ambQuotient R ∈ (π' i).dom),
      (π' i).apply (X.ambQuotient R) hXq = ((π i).apply X hX).ambQuotient R)
    (σ : Equiv.Perm (Fin n)) :
    List.Forall₂
      (fun p q ↦
        (∀ X ∈ p.dom, X.ambQuotient R ∈ q.dom) ∧
        (∀ X (hX : X ∈ p.dom) (hXq : X.ambQuotient R ∈ q.dom),
          q.apply (X.ambQuotient R) hXq = (p.apply X hX).ambQuotient R))
      (List.ofFn fun i ↦ π (σ i)) (List.ofFn fun i ↦ π' (σ i)) :=
  forall₂_ofFn_rel _ (fun i ↦ π (σ i)) (fun i ↦ π' (σ i)) fun i ↦ ⟨hdom (σ i), happ (σ i)⟩

theorem compPerm_ambQuotient_dom {n : ℕ} {R : Setoid V}
    {π : Fin n → PartialTransform V M loops}
    {π' : Fin n → PartialTransform (Quotient R) Unit loops}
    (hdom : ∀ i X, X ∈ (π i).dom → X.ambQuotient R ∈ (π' i).dom)
    (happ : ∀ i X (hX : X ∈ (π i).dom) (hXq : X.ambQuotient R ∈ (π' i).dom),
      (π' i).apply (X.ambQuotient R) hXq = ((π i).apply X hX).ambQuotient R)
    (σ : Equiv.Perm (Fin n)) {X : FinHypergraph V M loops}
    (hX : X ∈ (compPerm π σ).dom) :
    X.ambQuotient R ∈ (compPerm π' σ).dom :=
  (compList_ambQuotient_dom_and_apply (compPerm_forall₂_agree hdom happ σ)).1 X hX

theorem compPerm_ambQuotient_apply {n : ℕ} {R : Setoid V}
    {π : Fin n → PartialTransform V M loops}
    {π' : Fin n → PartialTransform (Quotient R) Unit loops}
    (hdom : ∀ i X, X ∈ (π i).dom → X.ambQuotient R ∈ (π' i).dom)
    (happ : ∀ i X (hX : X ∈ (π i).dom) (hXq : X.ambQuotient R ∈ (π' i).dom),
      (π' i).apply (X.ambQuotient R) hXq = ((π i).apply X hX).ambQuotient R)
    (σ : Equiv.Perm (Fin n)) {X : FinHypergraph V M loops}
    (hX : X ∈ (compPerm π σ).dom)
    (hXq : X.ambQuotient R ∈ (compPerm π' σ).dom) :
    (compPerm π' σ).apply (X.ambQuotient R) hXq = ((compPerm π σ).apply X hX).ambQuotient R :=
  (compList_ambQuotient_dom_and_apply (compPerm_forall₂_agree hdom happ σ)).2 X hX hXq

/-- Quotient inclusion of coincidence sets for families of partial transformations agreeing
with quotient projection. -/
theorem ambQuotientFamily_coincidenceSet_subset_of_agree {n : ℕ} {R : Setoid V}
    {π : Fin n → PartialTransform V M loops}
    {π' : Fin n → PartialTransform (Quotient R) Unit loops}
    (hdom : ∀ i X, X ∈ (π i).dom → X.ambQuotient R ∈ (π' i).dom)
    (happ : ∀ i X (hX : X ∈ (π i).dom) (hXq : X.ambQuotient R ∈ (π' i).dom),
      (π' i).apply (X.ambQuotient R) hXq = ((π i).apply X hX).ambQuotient R) :
    FinHypergraph.ambQuotientFamily (coincidenceSet π) R ⊆ coincidenceSet π' := by
  rintro X' hX'
  rcases FinHypergraph.mem_ambQuotientFamily_iff.mp hX' with ⟨X, ⟨hXdom, hXeq⟩, rfl⟩
  have hqdom : X.ambQuotient R ∈ ⋂ σ : Equiv.Perm (Fin n), (compPerm π' σ).dom :=
    Set.mem_iInter.mpr fun σ ↦ compPerm_ambQuotient_dom hdom happ σ (Set.mem_iInter.mp hXdom σ)
  refine ⟨hqdom, fun σ σ' ↦ ?_⟩
  rw [compPerm_ambQuotient_apply hdom happ σ (Set.mem_iInter.mp hXdom σ),
    compPerm_ambQuotient_apply hdom happ σ' (Set.mem_iInter.mp hXdom σ'),
    hXeq σ σ']

/-- For any finite family `(T_i)_{i : Fin n}` of amenable hypergraph transformations with respect
to `R`, the quotient of the coincidence set of `(T_i)` is contained in the coincidence set of the
quotient hypergraph transformations `(T_i / R)` (`Proposition:CommQuotHT`). -/
theorem ambQuotientFamily_coincidenceSet_subset {n : ℕ}
    (T : Fin n → HypergraphTransform V M loops) (R : Setoid V)
    (ham : ∀ i : Fin n, (T i).IsAmenable R) :
    FinHypergraph.ambQuotientFamily (coincidenceSet fun i ↦ (T i).partialMap) R ⊆
      coincidenceSet fun i ↦ ((T i).quotTransform R (ham i)).partialMap :=
  ambQuotientFamily_coincidenceSet_subset_of_agree
    (fun _ _ hX ↦ HypergraphTransform.ambQuotient_mem_partialQuot_dom hX)
    (fun i _ hX hXq ↦ HypergraphTransform.quotTransform_apply (ham i) hX hXq)

end QuotientCommutativity

/-! ### Component-Preserving and Disjointness-Preserving Equivalence Relations (`def:presER`) -/

section PreservingRelations

variable {V M : Type*} {loops : Bool}

/-- An equivalence relation `R` on `V` is *`S`-preserving with respect to `𝔛`* (`def:SpresER`)
when `U.components ⊆ X.components` implies `(U // R).components ⊆ (X // R).components` for all
`U ∈ S` and `X ∈ 𝔛`. -/
def IsDistPreserving (R : Setoid V) (S 𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ U ∈ S, ∀ X ∈ 𝔛,
    U.components ⊆ X.components → (U.ambQuotient R).components ⊆ (X.ambQuotient R).components

lemma isDistPreserving_def (R : Setoid V) (S 𝔛 : Set (FinHypergraph V M loops)) :
    IsDistPreserving R S 𝔛 ↔
      ∀ U ∈ S, ∀ X ∈ 𝔛,
        U.components ⊆ X.components →
          (U.ambQuotient R).components ⊆ (X.ambQuotient R).components := Iff.rfl

@[simp, grind =] theorem isDistPreserving_iff {R : Setoid V}
    {S 𝔛 : Set (FinHypergraph V M loops)} :
    IsDistPreserving R S 𝔛 ↔
      ∀ U ∈ S, ∀ X ∈ 𝔛,
        U.components ⊆ X.components →
          (U.ambQuotient R).components ⊆ (X.ambQuotient R).components := Iff.rfl

/-- An equivalence relation `R` on `V` is *`W`-disjointness preserving with respect to `𝔛`*
(`def:DpresER`) when `W.VertDisjoint X` implies `(W // R).VertDisjoint (X // R)` for all
`X ∈ 𝔛`. -/
def IsDisjointnessPreserving (R : Setoid V) (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ X ∈ 𝔛, W.VertDisjoint X → (W.ambQuotient R).VertDisjoint (X.ambQuotient R)

lemma isDisjointnessPreserving_def (R : Setoid V) (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) :
    IsDisjointnessPreserving R W 𝔛 ↔
      ∀ X ∈ 𝔛, W.VertDisjoint X → (W.ambQuotient R).VertDisjoint (X.ambQuotient R) := Iff.rfl

@[simp, grind =] theorem isDisjointnessPreserving_iff {R : Setoid V}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)} :
    IsDisjointnessPreserving R W 𝔛 ↔
      ∀ X ∈ 𝔛, W.VertDisjoint X → (W.ambQuotient R).VertDisjoint (X.ambQuotient R) := Iff.rfl

/-- Remark (`def:presER`): if `T` is amenable with respect to `R`, `X ∈ T.dom`, and
`S ∈ T.D X hX`, then `(S // R).components ⊆ (X // R).components`. -/
theorem isCompMaxSubset_components_subset_of_isAmenable
    {T : HypergraphTransform V M loops} {R : Setoid V} (h : T.IsAmenable R)
    {X : FinHypergraph V M loops} (hX : X ∈ T.dom) {S : FinHypergraph V M loops}
    (hS : S ∈ T.D X hX) :
    (S.ambQuotient R).components ⊆ (X.ambQuotient R).components :=
  (h.isCompMaxSubset hX).2.2.2.1 (S.ambQuotient R)
    (HypergraphTransform.mem_DQuot_iff.mpr ⟨S, hS, rfl⟩)

end PreservingRelations

/-! ### Disjointness Equivalence Under `W`-Disjointness Preservation (`lemma:RequivH`) -/

section RequivH

variable {V M : Type*} {loops : Bool}

/-- Unconditional backward direction of `lemma:RequivH` Part (1): vertex disjointness of quotients
always implies vertex disjointness of the original hypergraphs. -/
theorem vertDisjoint_of_ambQuotient_vertDisjoint {W X : FinHypergraph V M loops}
    {R : Setoid V} (h : (W.ambQuotient R).VertDisjoint (X.ambQuotient R)) :
    W.VertDisjoint X := by
  rw [FinHypergraph.vertDisjoint_iff, Finset.disjoint_left] at h ⊢
  intro v hvW hvX
  exact h (FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨v, hvW, rfl⟩)
    (FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨v, hvX, rfl⟩)

/-- `lemma:RequivH` Part (1): if `R` is `W`-disjointness preserving with respect to `𝔛`, then
for all `X ∈ 𝔛`, `W` and `X` are vertex disjoint if and only if `W // R` and `X // R` are
vertex disjoint. -/
theorem vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving {R : Setoid V}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hpres : IsDisjointnessPreserving R W 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    W.VertDisjoint X ↔ (W.ambQuotient R).VertDisjoint (X.ambQuotient R) :=
  ⟨fun hWX ↦ hpres X hX hWX, vertDisjoint_of_ambQuotient_vertDisjoint⟩

/-- `lemma:RequivH` Part (2): if `R` is `W`-disjointness preserving with respect to `𝔛` and
`X, Y ∈ 𝔛` satisfy `X // R = Y // R`, then `W.VertDisjoint X ↔ W.VertDisjoint Y`. -/
theorem vertDisjoint_iff_of_ambQuotient_eq {R : Setoid V} {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hpres : IsDisjointnessPreserving R W 𝔛)
    {X Y : FinHypergraph V M loops} (hX : X ∈ 𝔛) (hY : Y ∈ 𝔛)
    (heq : X.ambQuotient R = Y.ambQuotient R) :
    W.VertDisjoint X ↔ W.VertDisjoint Y :=
  (vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving hpres hX).trans
    ((congrArg (FinHypergraph.VertDisjoint (W.ambQuotient R)) heq).to_iff.trans
      (vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving hpres hY).symm)

end RequivH

/-! ### Concrete Non-Vacuity Witness on `Fin 4` -/

section Witnesses

private def ptHG {U : Type*} (a : U) : FinHypergraph U Unit false :=
  ⟨{a}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

private lemma ptHG_inj {U : Type*} {a b : U} (h : ptHG a = ptHG b) : a = b :=
  Finset.singleton_injective (congrArg FinHypergraph.verts h)

private lemma ptHG_ne_null {U : Type*} (a : U) : ptHG a ≠ FinHypergraph.null := by
  rw [ne_eq, FinHypergraph.null_iff]; exact Finset.singleton_ne_empty a

private lemma ptHG_isConnected {U : Type*} (a : U) : (ptHG a).IsConnected := by
  refine ⟨ptHG_ne_null a, fun u hu v hv ↦ ?_⟩
  rcases Finset.mem_singleton.mp hu with rfl; rcases Finset.mem_singleton.mp hv with rfl
  exact FinHypergraph.VertConnected.refl hu

private lemma ptHG_vertDisjoint {U : Type*} {a b : U} (hab : a ≠ b) :
    (ptHG a).VertDisjoint (ptHG b) := by
  rw [FinHypergraph.vertDisjoint_iff]; exact Finset.disjoint_singleton.mpr hab

private lemma ptHG_ambQuotient {U : Type*} (R : Setoid U) (a : U) :
    (ptHG a).ambQuotient R = ptHG (Quotient.mk R a) := by
  apply FinHypergraph.ext
  · ext q; simp [ptHG, eq_comm]
  · ext f; rw [FinHypergraph.mem_ambQuotient_edges_iff_forall]; simp [ptHG]

private lemma ptHG_oplus_components {U : Type*} [DecidableEq (FinHypergraph U Unit false)]
    {a b : U} (hab : a ≠ b) :
    ((ptHG a).oplus (ptHG b)).components = {ptHG a, ptHG b} := by
  rw [FinHypergraph.oplus_eq_union,
    FinHypergraph.components_union_of_vertDisjoint (ptHG_vertDisjoint hab),
    (ptHG_isConnected a).components_eq_singleton, (ptHG_isConnected b).components_eq_singleton]
  rfl

private lemma isCompMaxSubset_null {U N : Type*} {b : Bool} (X : FinHypergraph U N b) :
    IsCompMaxSubset {FinHypergraph.null} X {FinHypergraph.null} :=
  isCompMaxSubset_iff.mpr ⟨by simp, by simp, fun _ ↦ Finset.mem_singleton_self _,
    fun T hT ↦ by rw [Finset.mem_singleton.mp hT]; simp [FinHypergraph.null_components],
    fun T hT _ ↦ ⟨FinHypergraph.null, Finset.mem_singleton_self _,
      by rw [Set.mem_singleton_iff.mp hT]⟩⟩

private lemma isCompMaxSubset_ptPair {U : Type*} {a b w : U} (haw : a ≠ w) (hbw : b ≠ w)
    {X : FinHypergraph U Unit false} (hX : X = ptHG a ∨ X = (ptHG a).oplus (ptHG w)) :
    IsCompMaxSubset {ptHG a, ptHG b} X {ptHG a} := by
  classical
  have hsub : (ptHG a).components ⊆ X.components := by
    rcases hX with rfl | rfl
    · exact Finset.Subset.rfl
    · rw [ptHG_oplus_components haw, (ptHG_isConnected _).components_eq_singleton]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  refine isCompMaxSubset_iff.mpr ⟨by simp, by simp,
    fun h ↦ False.elim (h.elim (ptHG_ne_null a).symm (ptHG_ne_null b).symm),
    fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hsub,
    fun T hT hTs ↦ ⟨ptHG a, Finset.mem_singleton_self _, ?_⟩⟩
  rcases hT with rfl | rfl
  · exact Finset.Subset.rfl
  · have hmem : ptHG b ∈ X.components :=
      hTs ((ptHG_isConnected b).components_eq_singleton ▸ Finset.mem_singleton_self _)
    rcases hX with rfl | rfl
    · rw [(ptHG_isConnected a).components_eq_singleton, Finset.mem_singleton] at hmem; rw [hmem]
    · rw [ptHG_oplus_components haw, Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [hmem.resolve_right fun h ↦ hbw (ptHG_inj h)]

private lemma isHT_singleton_step {U N : Type*} {b : Bool}
    {π : PartialTransform U N b} {S : Set (FinHypergraph U N b)}
    {hmax : IsCompMax S π.dom} {X A : FinHypergraph U N b} (hX : X ∈ π.dom)
    (hD : compMaxSubset S π.dom X hmax hX = {A}) (hA : A ∈ π.dom)
    (hdisj : (π.apply A hA).VertDisjoint (X.directDiff A))
    (happ : π.apply X hX = (X.directDiff A).oplus (π.apply A hA)) :
    let S_X := distSet π (compMaxSubset S π.dom X hmax hX) X
    (π.imageFinset S_X : Set (FinHypergraph U N b)).Pairwise FinHypergraph.VertDisjoint ∧
      (π.imageFinset S_X).card = S_X.card ∧
      π.apply X hX = (X.directDiff (FinHypergraph.directSum S_X)).oplus
        (FinHypergraph.directSum (π.imageFinset S_X)) := by
  classical
  have hS : distSet π (compMaxSubset S π.dom X hmax hX) X = {A} := by
    ext T; rw [mem_distSet_iff, hD, Finset.mem_singleton]
    exact ⟨And.left, fun hT ↦ by subst hT; exact ⟨rfl, hA, hdisj⟩⟩
  dsimp only; rw [hS, PartialTransform.imageFinset_singleton hA,
    FinHypergraph.directSum_singleton, FinHypergraph.directSum_singleton]
  exact ⟨by simp, by simp, happ⟩

private noncomputable def ptReplacePairHT {U : Type*} (a₀ a₁ b w : U)
    (h0w : a₀ ≠ w) (h1w : a₁ ≠ w) (h0b : a₀ ≠ b) (h1b : a₁ ≠ b) (hbw : b ≠ w) :
    HypergraphTransform U Unit false :=
  let _ := Classical.decEq (FinHypergraph U Unit false)
  let A₀ := ptHG a₀; let A₁ := ptHG a₁; let B := ptHG b; let W := ptHG w
  let π : PartialTransform U Unit false :=
    { dom := {A₀, A₁, A₀.oplus W, A₁.oplus W}
      toFun := fun X ↦ @ite _ (w ∈ X.1.verts) (Classical.dec _) (B.oplus W) B }
  have hcm0 : IsCompMaxSubset {A₀, A₁} A₀ {A₀} := isCompMaxSubset_ptPair h0w h1w (Or.inl rfl)
  have hcm1 : IsCompMaxSubset {A₀, A₁} A₁ {A₁} :=
    Set.pair_comm A₁ A₀ ▸ isCompMaxSubset_ptPair h1w h0w (Or.inl rfl)
  have hcm0W : IsCompMaxSubset {A₀, A₁} (A₀.oplus W) {A₀} :=
    isCompMaxSubset_ptPair h0w h1w (Or.inr rfl)
  have hcm1W : IsCompMaxSubset {A₀, A₁} (A₁.oplus W) {A₁} :=
    Set.pair_comm A₁ A₀ ▸ isCompMaxSubset_ptPair h1w h0w (Or.inr rfl)
  have hmax : IsCompMax {A₀, A₁} π.dom :=
    ⟨fun _ hX ↦ hX.elim (fun h ↦ h ▸ Set.mem_insert _ _)
      (fun h ↦ h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
     fun _ hX ↦ by
       rcases hX with rfl | rfl | rfl | rfl
       exacts [⟨{A₀}, hcm0⟩, ⟨{A₁}, hcm1⟩, ⟨{A₀}, hcm0W⟩, ⟨{A₁}, hcm1W⟩]⟩
  have happ0 : ∀ {a} (haw : a ≠ w) (h : ptHG a ∈ π.dom), π.apply (ptHG a) h = B :=
    fun haw _ ↦ (@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr
      fun hm ↦ absurd (Finset.mem_singleton.mp hm).symm haw
  have happW : ∀ {a} (h : (ptHG a).oplus W ∈ π.dom),
      π.apply ((ptHG a).oplus W) h = B.oplus W := fun {a} _ ↦
    (@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun hm ↦
      have hmem : w ∈ ((ptHG a).oplus W).verts := by
        rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
        exact Or.inr (Finset.mem_singleton_self w)
      absurd hmem hm
  { partialMap := π
    dist := {A₀, A₁}
    isHT := by
      refine ⟨hmax.1, ⟨fun U hU ↦ ?_, fun h0 ↦ ?_⟩, hmax, fun X hX ↦ ?_⟩
      · rcases hU with rfl | rfl
        · rw [happ0 h0w]; exact (ptHG_vertDisjoint h0b).compDisjoint
        · rw [happ0 h1w]; exact (ptHG_vertDisjoint h1b).compDisjoint
      · exact absurd h0 (fun h ↦ h.elim (ptHG_ne_null a₀).symm (ptHG_ne_null a₁).symm)
      · have stepA : ∀ {a : U} (haw : a ≠ w) (hA : ptHG a ∈ π.dom)
            (hcm : IsCompMaxSubset {A₀, A₁} (ptHG a) {ptHG a}), _ := fun haw hA hcm ↦
          isHT_singleton_step hA (compMaxSubset_eq hmax hA hcm) hA
            (by rw [FinHypergraph.directDiff_self]; exact FinHypergraph.vertDisjoint_null _)
            (by rw [happ0 haw hA, FinHypergraph.directDiff_self, FinHypergraph.oplus_eq_union,
              FinHypergraph.null_union])
        have stepAW : ∀ {a : U} (haw : a ≠ w) (hA : ptHG a ∈ π.dom)
            (hAW : (ptHG a).oplus W ∈ π.dom)
            (hcm : IsCompMaxSubset {A₀, A₁} ((ptHG a).oplus W) {ptHG a}), _ :=
            fun {a} haw hA hAW hcm ↦ by
          have hdiff : ((ptHG a).oplus W).directDiff (ptHG a) = W := by
            rw [FinHypergraph.oplus_eq_union, FinHypergraph.union_comm]
            exact (FinHypergraph.add_directDiff_cancel (ptHG_vertDisjoint haw).symm).symm
          exact isHT_singleton_step hAW (compMaxSubset_eq hmax hAW hcm) hA
            (by rw [happ0 haw hA, hdiff]; exact ptHG_vertDisjoint hbw)
            (by rw [happW hAW, happ0 haw hA, hdiff, FinHypergraph.oplus_eq_union,
              FinHypergraph.oplus_eq_union, FinHypergraph.union_comm])
        have h0d : A₀ ∈ π.dom := Set.mem_insert _ _
        have h1d : A₁ ∈ π.dom := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        have h0W : A₀.oplus W ∈ π.dom :=
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have h1W : A₁.oplus W ∈ π.dom :=
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        rcases hX with rfl | rfl | rfl | rfl
        exacts [stepA h0w h0d hcm0, stepA h1w h1d hcm1,
          stepAW h0w h0d h0W hcm0W, stepAW h1w h1d h1W hcm1W] }

private lemma ptReplacePairHT_apply_notMem {U : Type*} {a₀ a₁ b w : U}
    {h0w : a₀ ≠ w} {h1w : a₁ ≠ w} {h0b : a₀ ≠ b} {h1b : a₁ ≠ b} {hbw : b ≠ w}
    {X : FinHypergraph U Unit false}
    (hX : X ∈ (ptReplacePairHT a₀ a₁ b w h0w h1w h0b h1b hbw).dom) (hw : w ∉ X.verts) :
    (ptReplacePairHT a₀ a₁ b w h0w h1w h0b h1b hbw).apply X hX = ptHG b :=
  (@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr fun hm ↦ absurd hm hw

private lemma ptReplacePairHT_apply_mem {U : Type*} {a₀ a₁ b w : U}
    {h0w : a₀ ≠ w} {h1w : a₁ ≠ w} {h0b : a₀ ≠ b} {h1b : a₁ ≠ b} {hbw : b ≠ w}
    {X : FinHypergraph U Unit false}
    (hX : X ∈ (ptReplacePairHT a₀ a₁ b w h0w h1w h0b h1b hbw).dom) (hw : w ∈ X.verts) :
    (ptReplacePairHT a₀ a₁ b w h0w h1w h0b h1b hbw).apply X hX = (ptHG b).oplus (ptHG w) :=
  (@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun hm ↦ absurd hw hm

private lemma ptReplacePairHT_D_cases {U : Type*} {a₀ a₁ b w : U}
    {h0w : a₀ ≠ w} {h1w : a₁ ≠ w} {h0b : a₀ ≠ b} {h1b : a₁ ≠ b} {hbw : b ≠ w}
    {X : FinHypergraph U Unit false}
    (hX : X ∈ (ptReplacePairHT a₀ a₁ b w h0w h1w h0b h1b hbw).dom) :
    let T := ptReplacePairHT a₀ a₁ b w h0w h1w h0b h1b hbw
    T.D X hX = {ptHG a₀} ∨ T.D X hX = {ptHG a₁} := by
  let T := ptReplacePairHT a₀ a₁ b w h0w h1w h0b h1b hbw
  have hX' : X ∈ ({ptHG a₀, ptHG a₁, (ptHG a₀).oplus (ptHG w),
      (ptHG a₁).oplus (ptHG w)} : Set _) := hX
  have hTd : T.dist = {ptHG a₀, ptHG a₁} := rfl
  rcases hX' with rfl | rfl | rfl | rfl
  · exact Or.inl (compMaxSubset_eq T.isCompMax hX
      (hTd ▸ isCompMaxSubset_ptPair h0w h1w (Or.inl rfl)))
  · exact Or.inr (compMaxSubset_eq T.isCompMax hX
      (hTd ▸ Set.pair_comm (ptHG a₁) (ptHG a₀) ▸ isCompMaxSubset_ptPair h1w h0w (Or.inl rfl)))
  · exact Or.inl (compMaxSubset_eq T.isCompMax hX
      (hTd ▸ isCompMaxSubset_ptPair h0w h1w (Or.inr rfl)))
  · exact Or.inr (compMaxSubset_eq T.isCompMax hX
      (hTd ▸ Set.pair_comm (ptHG a₁) (ptHG a₀) ▸ isCompMaxSubset_ptPair h1w h0w (Or.inr rfl)))

private noncomputable def addSingletonHT {U : Type*} {b : Bool}
    (𝔛 : Set (FinHypergraph U Unit b)) (h0 : FinHypergraph.null ∈ 𝔛)
    (W : FinHypergraph U Unit b) (hW : W ≠ FinHypergraph.null) :
    HypergraphTransform U Unit b :=
  let π : PartialTransform U Unit b :=
    { dom := 𝔛
      toFun := fun X ↦ @ite _ (W.VertDisjoint X.1) (Classical.dec _) (X.1.oplus W) X.1 }
  have hmax : IsCompMax {FinHypergraph.null} π.dom :=
    ⟨Set.singleton_subset_iff.mpr h0, fun X _ ↦ ⟨{FinHypergraph.null}, isCompMaxSubset_null X⟩⟩
  { partialMap := π
    dist := {FinHypergraph.null}
    isHT := by
      classical
      have happ : ∀ X (hX : X ∈ π.dom),
          π.apply X hX = @ite _ (W.VertDisjoint X) (Classical.dec _) (X.oplus W) X :=
        fun _ _ ↦ rfl
      have hnullW : π.apply FinHypergraph.null h0 = W := by
        rw [happ, ite_eq_left_iff.mpr (fun h ↦ absurd (FinHypergraph.vertDisjoint_null W) h),
          FinHypergraph.oplus_eq_union, FinHypergraph.null_union]
      refine ⟨Set.singleton_subset_iff.mpr h0, ⟨fun U hU ↦ ?_, fun _ ↦ hnullW.symm ▸ hW⟩,
        hmax, fun X hX ↦ ?_⟩
      · obtain rfl := Set.mem_singleton_iff.mp hU; exact FinHypergraph.null_compDisjoint _
      · have hD := compMaxSubset_eq hmax hX (isCompMaxSubset_null X)
        by_cases hdisj : W.VertDisjoint X
        · exact isHT_singleton_step hX hD h0
            (by rw [hnullW, FinHypergraph.directDiff_null]; exact hdisj)
            (by rw [happ, ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h), hnullW,
              FinHypergraph.directDiff_null])
        · have hS : distSet π (compMaxSubset {FinHypergraph.null} π.dom X hmax hX) X = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro T hT
            rcases (mem_distSet_iff.mp hT) with ⟨hTD, _, hTd⟩
            rw [hD, Finset.mem_singleton] at hTD; subst hTD
            rw [hnullW, FinHypergraph.directDiff_null] at hTd; exact hdisj hTd
          dsimp only; rw [hS, FinHypergraph.directSum_empty, FinHypergraph.directDiff_null,
            PartialTransform.imageFinset_empty, FinHypergraph.directSum_empty]
          exact ⟨by simp, by simp, by
            rw [happ, ite_eq_right_iff.mpr (fun h ↦ absurd h hdisj),
              FinHypergraph.oplus_eq_union, FinHypergraph.union_null]⟩ }

private lemma addSingletonHT_apply_of_disj {U : Type*} {b : Bool}
    {𝔛 : Set (FinHypergraph U Unit b)} {h0 : FinHypergraph.null ∈ 𝔛}
    {W : FinHypergraph U Unit b} {hW : W ≠ FinHypergraph.null}
    {X : FinHypergraph U Unit b} (hX : X ∈ (addSingletonHT 𝔛 h0 W hW).dom)
    (hdisj : W.VertDisjoint X) :
    (addSingletonHT 𝔛 h0 W hW).apply X hX = X.oplus W := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hdisj h

private lemma addSingletonHT_apply_of_not_disj {U : Type*} {b : Bool}
    {𝔛 : Set (FinHypergraph U Unit b)} {h0 : FinHypergraph.null ∈ 𝔛}
    {W : FinHypergraph U Unit b} {hW : W ≠ FinHypergraph.null}
    {X : FinHypergraph U Unit b} (hX : X ∈ (addSingletonHT 𝔛 h0 W hW).dom)
    (hdisj : ¬ W.VertDisjoint X) :
    (addSingletonHT 𝔛 h0 W hW).apply X hX = X := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hdisj

/-- Concrete `Fin 4` non-vacuity witness exhibiting two disjoint, nontrivial amenable hypergraph
transformations `T 0, T 1` for an equivalence relation `R` collapsing `{0, 1}`, distinct
hypergraphs `S₀ ≠ S₁` with `S₀ // R = S₁ // R`, `Proposition:CommQuotHT`, `DQuotWellDefined`,
`IsDisjointnessPreserving`, and `IsDistPreserving`. -/
theorem exists_nontrivial_amenable_commQuotHT_witness :
    ∃ (R : Setoid (Fin 4)) (T : Fin 2 → HypergraphTransform (Fin 4) Unit false)
      (ham : ∀ i : Fin 2, (T i).IsAmenable R) (S₀ S₁ W : FinHypergraph (Fin 4) Unit false),
      S₀ ≠ S₁ ∧ S₀.ambQuotient R = S₁.ambQuotient R ∧
      DisjointTransforms (T 0) (T 1) ∧
      S₀ ∈ coincidenceSet (fun i ↦ (T i).partialMap) ∧
      S₀.ambQuotient R ∈
        coincidenceSet (fun i ↦ ((T i).quotTransform R (ham i)).partialMap) ∧
      (∃ hq₀, ((T 0).quotTransform R (ham 0)).apply (S₀.ambQuotient R) hq₀ ≠
        S₀.ambQuotient R) ∧
      (∃ hq₁, ((T 1).quotTransform R (ham 1)).apply (S₀.ambQuotient R) hq₁ ≠
        S₀.ambQuotient R) ∧
      (T 0).DQuotWellDefined R ∧
      IsDisjointnessPreserving R W (T 1).dom ∧
      IsDistPreserving R (T 0).dist (T 0).dom := by
  classical
  let cl : Fin 4 → Fin 4 := fun v ↦ if v = 1 then 0 else v
  let R : Setoid (Fin 4) := Setoid.ker cl
  have h01R : Quotient.mk R 0 = Quotient.mk R 1 := Quotient.sound (by simp [R, cl])
  have h02R : Quotient.mk R 0 ≠ Quotient.mk R 2 :=
    fun h ↦ by have h' := Quotient.exact h; simp [R, cl] at h'
  have h03R : Quotient.mk R 0 ≠ Quotient.mk R 3 :=
    fun h ↦ by have h' := Quotient.exact h; simp [R, cl] at h'
  have h23R : Quotient.mk R 2 ≠ Quotient.mk R 3 :=
    fun h ↦ by have h' := Quotient.exact h; simp [R, cl] at h'
  let V0 := ptHG (0 : Fin 4); let V1 := ptHG (1 : Fin 4)
  let V2 := ptHG (2 : Fin 4); let W := ptHG (3 : Fin 4)
  let Vq0 := ptHG (Quotient.mk R 0); let Vq2 := ptHG (Quotient.mk R 2)
  let Wq := ptHG (Quotient.mk R 3)
  have hV0q : V0.ambQuotient R = Vq0 := ptHG_ambQuotient R 0
  have hV1q : V1.ambQuotient R = Vq0 := by rw [ptHG_ambQuotient R 1, ← h01R]
  have hV2q : V2.ambQuotient R = Vq2 := ptHG_ambQuotient R 2
  have hWq : W.ambQuotient R = Wq := ptHG_ambQuotient R 3
  have hVq0_ne : Vq0 ≠ Vq0.oplus Wq := fun h ↦ by
    have hq3 : Quotient.mk R 3 ∈ Vq0.verts := by
      rw [h, FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
      exact Or.inr (Finset.mem_singleton_self _)
    exact h03R (Finset.mem_singleton.mp hq3).symm
  let T₀ := ptReplacePairHT (0 : Fin 4) 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let T₀' := ptReplacePairHT (Quotient.mk R 0) (Quotient.mk R 0)
    (Quotient.mk R 2) (Quotient.mk R 3) h03R h03R h02R h02R h23R
  let T₁ := addSingletonHT Set.univ (Set.mem_univ _) W (ptHG_ne_null 3)
  have hT₀_pt : ∀ {a : Fin 4} (ha : a ≠ 3) h, T₀.apply (ptHG a) h = V2 := fun ha h ↦
    ptReplacePairHT_apply_notMem h (fun hm ↦ ha (Finset.mem_singleton.mp hm).symm)
  have hT₀_op : ∀ {a : Fin 4} h, T₀.apply ((ptHG a).oplus W) h = V2.oplus W := fun h ↦
    ptReplacePairHT_apply_mem h (by
      rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
      exact Or.inr (Finset.mem_singleton_self _))
  have hZcases : ∀ Z (hZ : Z ∈ T₀.dom),
      (Z.ambQuotient R = Vq0 ∧ (T₀.apply Z hZ).ambQuotient R = Vq2) ∨
      (Z.ambQuotient R = Vq0.oplus Wq ∧ (T₀.apply Z hZ).ambQuotient R = Vq2.oplus Wq) := by
    intro Z hZ; have hZ' : Z ∈ ({V0, V1, V0.oplus W, V1.oplus W} : Set _) := hZ
    rcases hZ' with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hV0q, by rw [hT₀_pt (by decide), hV2q]⟩
    · exact Or.inl ⟨hV1q, by rw [hT₀_pt (by decide), hV2q]⟩
    · exact Or.inr ⟨by rw [FinHypergraph.ambQuotient_oplus, hV0q, hWq],
        by rw [hT₀_op, FinHypergraph.ambQuotient_oplus, hV2q, hWq]⟩
    · exact Or.inr ⟨by rw [FinHypergraph.ambQuotient_oplus, hV1q, hWq],
        by rw [hT₀_op, FinHypergraph.ambQuotient_oplus, hV2q, hWq]⟩
  have hwd₀ : T₀.QuotWellDefined R := fun X Y hX hY heq ↦ by
    rcases hZcases X hX with ⟨hXq, hTX⟩ | ⟨hXq, hTX⟩ <;>
    rcases hZcases Y hY with ⟨hYq, hTY⟩ | ⟨hYq, hTY⟩
    · rw [hTX, hTY]
    · exact absurd (hXq.symm.trans (heq.trans hYq)) hVq0_ne
    · exact absurd (hYq.symm.trans (heq.symm.trans hXq)) hVq0_ne
    · rw [hTX, hTY]
  have hdist₀q : FinHypergraph.ambQuotientFamily T₀.dist R = T₀'.dist := by
    ext X'; simp only [FinHypergraph.mem_ambQuotientFamily_iff]
    refine ⟨fun ⟨X, hX, hXq⟩ ↦ hXq ▸ hX.elim (fun h ↦ h ▸ hV0q ▸ Set.mem_insert _ _)
      (fun h ↦ h ▸ hV1q ▸ Set.mem_insert _ _), fun h ↦ ?_⟩
    exact ⟨V0, Set.mem_insert _ _, h.elim (fun e ↦ e ▸ hV0q)
      (fun e ↦ (Set.mem_singleton_iff.mp e) ▸ hV0q)⟩
  have hdom₀q : (T₀.partialQuot R).dom = T₀'.dom := by
    ext X'; rw [HypergraphTransform.mem_partialQuot_dom_iff]
    refine ⟨fun ⟨X, hX, hXq⟩ ↦ hXq ▸ ?_, fun hX' ↦ ?_⟩
    · rcases hZcases X hX with ⟨hXq', _⟩ | ⟨hXq', _⟩ <;> rw [hXq']
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · have hX'' : X' ∈ ({Vq0, Vq0, Vq0.oplus Wq, Vq0.oplus Wq} : Set _) := hX'
      rcases hX'' with rfl | rfl | rfl | rfl
      · exact ⟨V0, Set.mem_insert _ _, hV0q⟩
      · exact ⟨V0, Set.mem_insert _ _, hV0q⟩
      · exact ⟨V0.oplus W, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
          by rw [FinHypergraph.ambQuotient_oplus, hV0q, hWq]⟩
      · exact ⟨V0.oplus W, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
          by rw [FinHypergraph.ambQuotient_oplus, hV0q, hWq]⟩
  have hpartial₀_eq : T₀.partialQuot R = T₀'.partialMap := by
    refine PartialTransform.ext hdom₀q fun X' hX'₁ hX'₂ ↦ ?_
    obtain ⟨X, hX, rfl⟩ := HypergraphTransform.mem_partialQuot_dom_iff.mp hX'₁
    rw [HypergraphTransform.partialQuot_apply hwd₀ hX hX'₁]
    rcases hZcases X hX with ⟨hXq, hTX⟩ | ⟨hXq, hTX⟩
    · rw [hTX]; symm
      exact ptReplacePairHT_apply_notMem hX'₂ (by rw [hXq]; simp [Vq0, ptHG, h03R.symm])
    · rw [hTX]; symm; exact ptReplacePairHT_apply_mem hX'₂ (by
        rw [hXq, FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
        exact Or.inr (Finset.mem_singleton_self _))
  have h₀ : T₀.IsAmenable R := by
    refine ⟨hwd₀, hdist₀q ▸ hpartial₀_eq ▸ T₀'.isHT, fun X hX ↦ ?_⟩
    have hDq : T₀.DQuot R X hX = {Vq0} := by
      ext U; rw [HypergraphTransform.mem_DQuot_iff, Finset.mem_singleton]
      rcases ptReplacePairHT_D_cases hX with hD | hD <;> rw [hD]
      · exact ⟨fun ⟨S, hS, hUS⟩ ↦ by rw [Finset.mem_singleton.mp hS, hV0q] at hUS; exact hUS.symm,
          fun hU ↦ ⟨V0, Finset.mem_singleton_self _, hU ▸ hV0q⟩⟩
      · exact ⟨fun ⟨S, hS, hUS⟩ ↦ by rw [Finset.mem_singleton.mp hS, hV1q] at hUS; exact hUS.symm,
          fun hU ↦ ⟨V1, Finset.mem_singleton_self _, hU ▸ hV1q⟩⟩
    rw [hdist₀q, hDq]
    rcases hZcases X hX with ⟨hXq, _⟩ | ⟨hXq, _⟩ <;> rw [hXq]
    exacts [isCompMaxSubset_ptPair h03R h03R (Or.inl rfl),
      isCompMaxSubset_ptPair h03R h03R (Or.inr rfl)]
  have hpresW : IsDisjointnessPreserving R W T₁.dom := by
    intro X _ hWX
    rw [FinHypergraph.vertDisjoint_iff, Finset.disjoint_left] at hWX ⊢
    intro q hqW hqX; rw [hWq] at hqW
    have hq3 : q = Quotient.mk R 3 := by simpa [Wq, ptHG] using hqW
    rw [hq3, FinHypergraph.mem_ambQuotient_verts_iff] at hqX
    rcases hqX with ⟨v, hvX, hv3⟩
    have hcl := Quotient.exact hv3
    have hv3eq : v = 3 := by fin_cases v <;> simp [cl] at hcl ⊢
    exact hWX (by simp [W, ptHG]) (hv3eq ▸ hvX)
  have happ₁ : ∀ Z (hZ : Z ∈ T₁.dom), (T₁.apply Z hZ).ambQuotient R =
      if Wq.VertDisjoint (Z.ambQuotient R) then (Z.ambQuotient R).oplus Wq
      else Z.ambQuotient R := fun Z hZ ↦ by
    by_cases hdisj : W.VertDisjoint Z
    · have hq := (vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving hpresW hZ).mp hdisj
      rw [addSingletonHT_apply_of_disj hZ hdisj, FinHypergraph.ambQuotient_oplus, hWq,
        ite_eq_left_iff.mpr fun h ↦ absurd (hWq ▸ hq) h]
    · have hq : ¬ Wq.VertDisjoint (Z.ambQuotient R) := fun h ↦ hdisj
        ((vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving hpresW hZ).mpr (hWq ▸ h))
      rw [addSingletonHT_apply_of_not_disj hZ hdisj, ite_eq_right_iff.mpr fun h ↦ absurd h hq]
  have hwd₁ : T₁.QuotWellDefined R := fun X Y hX hY heq ↦ by
    rw [happ₁ X hX, happ₁ Y hY, heq]
  have h₁ : T₁.IsAmenable R := by
    have hdist₁q : FinHypergraph.ambQuotientFamily T₁.dist R = {FinHypergraph.null} := by
      ext X'; rw [FinHypergraph.mem_ambQuotientFamily_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨X, hX, hXq⟩ ↦ ?_, fun h ↦ ⟨FinHypergraph.null, Set.mem_singleton _, by
        rw [h, FinHypergraph.ambQuotient_null]⟩⟩
      rw [show T₁.dist = {FinHypergraph.null} from rfl, Set.mem_singleton_iff] at hX
      rw [← hXq, hX, FinHypergraph.ambQuotient_null]
    have hnull_qdom : FinHypergraph.null ∈ (T₁.partialQuot R).dom :=
      HypergraphTransform.mem_partialQuot_dom_iff.mpr
        ⟨FinHypergraph.null, Set.mem_univ _, FinHypergraph.ambQuotient_null R⟩
    let T₁' := addSingletonHT (T₁.partialQuot R).dom hnull_qdom Wq (ptHG_ne_null _)
    have hpartial_eq : T₁.partialQuot R = T₁'.partialMap := by
      refine PartialTransform.ext rfl fun X' hX'₁ _ ↦ ?_
      obtain ⟨X, hXdom, rfl⟩ := HypergraphTransform.mem_partialQuot_dom_iff.mp hX'₁
      rw [HypergraphTransform.partialQuot_apply hwd₁ hXdom hX'₁, happ₁ X hXdom]; rfl
    refine ⟨hwd₁, hdist₁q ▸ hpartial_eq ▸ T₁'.isHT, fun X hX ↦ ?_⟩
    have hDX : T₁.D X hX = {FinHypergraph.null} :=
      compMaxSubset_eq T₁.isCompMax hX (isCompMaxSubset_null X)
    have hDq : T₁.DQuot R X hX = {FinHypergraph.null} := by
      ext U; rw [HypergraphTransform.mem_DQuot_iff, hDX, Finset.mem_singleton]
      exact ⟨fun ⟨S, hS, hUS⟩ ↦ by rw [Finset.mem_singleton.mp hS] at hUS; simp [← hUS],
        fun hU ↦ ⟨FinHypergraph.null, Finset.mem_singleton_self _, by simp [hU]⟩⟩
    rw [hdist₁q, hDq]; exact isCompMaxSubset_null _
  let Tseq : Fin 2 → HypergraphTransform (Fin 4) Unit false := ![T₀, T₁]
  have ham : ∀ i : Fin 2, (Tseq i).IsAmenable R := fun i ↦ by fin_cases i <;> [exact h₀; exact h₁]
  have hdisjT : DisjointTransforms (Tseq 0) (Tseq 1) := by
    rw [disjointTransforms_iff]; intro X hX Y hY
    have hX3 : (3 : Fin 4) ∉ X.verts := by
      rcases hX with hX | ⟨Z, hZ, hZdom, rfl⟩
      · rcases hX with rfl | rfl <;> simp [ptHG]
      · rcases hZ with rfl | rfl
        · have h0d : V0 ∈ T₀.dom := hZdom
          change (3 : Fin 4) ∉ (T₀.apply V0 h0d).verts
          rw [hT₀_pt (by decide)]; simp [V2, ptHG]
        · have h1d : V1 ∈ T₀.dom := hZdom
          change (3 : Fin 4) ∉ (T₀.apply V1 h1d).verts
          rw [hT₀_pt (by decide)]; simp [V2, ptHG]
    rcases hY with hY | ⟨Z, hZ, _, rfl⟩
    · rw [show (Tseq 1).dist = {FinHypergraph.null} from rfl, Set.mem_singleton_iff] at hY
      subst hY; exact FinHypergraph.vertDisjoint_null X
    · rw [show (Tseq 1).dist = {FinHypergraph.null} from rfl, Set.mem_singleton_iff] at hZ
      subst hZ
      have hnull₁ : FinHypergraph.null ∈ T₁.dom := Set.mem_univ _
      have hT₁n : (Tseq 1).partialMap.apply FinHypergraph.null (Set.mem_univ _) = W := by
        change T₁.apply FinHypergraph.null hnull₁ = W
        rw [addSingletonHT_apply_of_disj hnull₁ (FinHypergraph.vertDisjoint_null W),
          FinHypergraph.oplus_eq_union, FinHypergraph.null_union]
      rw [hT₁n, FinHypergraph.vertDisjoint_iff, Finset.disjoint_right]
      intro v hvW; have hv3 : v = 3 := by simpa [W, ptHG] using hvW
      exact hv3 ▸ hX3
  have hV0_coin : V0 ∈ coincidenceSet (fun i ↦ (Tseq i).partialMap) := by
    have hfun : (fun i : Fin 2 ↦ (Tseq i).partialMap) =
        ![(Tseq 0).partialMap, (Tseq 1).partialMap] := by funext i; fin_cases i <;> rfl
    rw [hfun, coincidenceSet_pair_eq_inter_dom hdisjT]
    have hV0d₀ : V0 ∈ (Tseq 0).dom := Set.mem_insert _ _
    have hV0d₁ : V0 ∈ (Tseq 1).dom := Set.mem_univ _
    have hV0dT₁ : V0 ∈ T₁.dom := Set.mem_univ _
    have hT₁V0 : (Tseq 1).partialMap.apply V0 hV0d₁ = V0.oplus W := by
      change T₁.apply V0 hV0dT₁ = V0.oplus W
      exact addSingletonHT_apply_of_disj hV0dT₁
        (ptHG_vertDisjoint (by decide : (0 : Fin 4) ≠ 3)).symm
    refine ⟨⟨hV0d₀, hV0d₁⟩, ⟨hV0d₁, ?_⟩⟩
    rw [hT₁V0]
    exact show V0.oplus W ∈ (Tseq 0).dom from
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hV0q_coin : V0.ambQuotient R ∈
      coincidenceSet (fun i ↦ ((Tseq i).quotTransform R (ham i)).partialMap) :=
    ambQuotientFamily_coincidenceSet_subset Tseq R ham ⟨V0, hV0_coin, rfl⟩
  have hact₀ : ∃ hq₀, ((Tseq 0).quotTransform R (ham 0)).apply (V0.ambQuotient R) hq₀ ≠
      V0.ambQuotient R := by
    have hV0d : V0 ∈ (Tseq 0).dom := Set.mem_insert _ _
    have hV0d₀ : V0 ∈ T₀.dom := hV0d
    have hq₀ : V0.ambQuotient R ∈ ((Tseq 0).quotTransform R (ham 0)).dom :=
      HypergraphTransform.quotTransform_dom (Tseq 0) R (ham 0) ▸
        (HypergraphTransform.partialQuot_dom (Tseq 0) R ▸
          HypergraphTransform.ambQuotient_mem_partialQuot_dom hV0d)
    refine ⟨hq₀, fun h ↦ ?_⟩
    have h1 := (HypergraphTransform.quotTransform_apply (ham 0) hV0d hq₀).symm.trans h
    change (T₀.apply V0 hV0d₀).ambQuotient R = V0.ambQuotient R at h1
    rw [hT₀_pt (by decide), hV2q, hV0q] at h1; exact h02R (ptHG_inj h1).symm
  have hact₁ : ∃ hq₁, ((Tseq 1).quotTransform R (ham 1)).apply (V0.ambQuotient R) hq₁ ≠
      V0.ambQuotient R := by
    have hV0d : V0 ∈ (Tseq 1).dom := Set.mem_univ V0
    have hV0d₁ : V0 ∈ T₁.dom := hV0d
    have hq₁ : V0.ambQuotient R ∈ ((Tseq 1).quotTransform R (ham 1)).dom :=
      HypergraphTransform.quotTransform_dom (Tseq 1) R (ham 1) ▸
        (HypergraphTransform.partialQuot_dom (Tseq 1) R ▸
          HypergraphTransform.ambQuotient_mem_partialQuot_dom hV0d)
    refine ⟨hq₁, fun h ↦ ?_⟩
    have h1 := (HypergraphTransform.quotTransform_apply (ham 1) hV0d hq₁).symm.trans h
    have hT₁V0 : (Tseq 1).apply V0 hV0d = V0.oplus W := by
      change T₁.apply V0 hV0d₁ = V0.oplus W
      exact addSingletonHT_apply_of_disj hV0d₁
        (ptHG_vertDisjoint (by decide : (0 : Fin 4) ≠ 3)).symm
    rw [hT₁V0, FinHypergraph.ambQuotient_oplus, hV0q, hWq] at h1; exact hVq0_ne h1.symm
  have hdist₀_pres : IsDistPreserving R (Tseq 0).dist (Tseq 0).dom := by
    intro U hU X hX _
    have hUq : U.ambQuotient R = Vq0 := hU.elim (fun h ↦ h ▸ hV0q) (fun h ↦ h ▸ hV1q)
    rw [hUq, (ptHG_isConnected _).components_eq_singleton, Finset.singleton_subset_iff]
    have hX' : X ∈ ({V0, V1, V0.oplus W, V1.oplus W} : Set _) := hX
    rcases hX' with rfl | rfl | rfl | rfl
    · rw [hV0q, (ptHG_isConnected _).components_eq_singleton]; exact Finset.mem_singleton_self _
    · rw [hV1q, (ptHG_isConnected _).components_eq_singleton]; exact Finset.mem_singleton_self _
    · rw [FinHypergraph.ambQuotient_oplus, hV0q, hWq, ptHG_oplus_components h03R]
      exact Finset.mem_insert_self _ _
    · rw [FinHypergraph.ambQuotient_oplus, hV1q, hWq, ptHG_oplus_components h03R]
      exact Finset.mem_insert_self _ _
  exact ⟨R, Tseq, ham, V0, V1, W, fun h ↦ absurd (ptHG_inj h) (by decide), hV0q.trans hV1q.symm,
    hdisjT, hV0_coin, hV0q_coin, hact₀, hact₁, (ham 0).dQuotWellDefined, hpresW, hdist₀_pres⟩

end Witnesses

end Papers.arxiv_2309_13641
