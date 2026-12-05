module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.SmallCardFour

/-!
# Exact Order-Type Classification for $n = 5$ and Coincidence Below $6$ Points

Establishes the exact classification and count $\#\mathrm{ot}(5) = 3$ of oriented and unoriented
planar order types on $5$ points in general position (`convexPentagon`, `quadInteriorFive`, and
`triInteriorFive`), proves that oriented and unoriented order-type equivalence coincide whenever
$|P| \leq 5$, and computes the total count $1 + 1 + 2 + 3 = 7$ of planar order types of
cardinality at most $5$, adapted from Section 1 of J. Leaños, Christophe Ndjatchi, and L. M.
Ríos-Castro, *Disjointness graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian*
(`arXiv:2303.16700v1`).

## Main declarations

- **Canonical $5$-point configurations and distinctness**:
  - `convexPentagonInt`, `quadInteriorFiveInt`, `triInteriorFiveInt`, `convexPentagonPt`,
    `quadInteriorFivePt`, `triInteriorFivePt`, `convexPentagon`, `quadInteriorFive`,
    `triInteriorFive`.
  - `not_sameOrderType_convexPentagon_quadInteriorFive`,
    `not_sameOrderType_convexPentagon_triInteriorFive`,
    `not_sameOrderType_quadInteriorFive_triInteriorFive`.
- **Classification and counts for $n = 5$**:
  - `sameOrientedOrderType_card_eq_five`, `numOrientedOrderTypes_five`, `numOrderTypes_five`.
- **Coincidence of oriented and unoriented order types and total count for $|P| \leq 5$**:
  - `sameOrderType_iff_sameOrientedOrderType_of_card_le_five`,
    `PlanarOrientedOrderTypeCard.equivOrderTypeCardOfLeFive`,
    `PlanarOrientedOrderType.toOrderType_eq_iff_of_card_le_five`,
    `instFinitePlanarOrderTypeLeFive`, `instFinitePlanarOrientedOrderTypeLeFive`,
    `natCard_planarOrderType_card_le_five`, `natCard_planarOrientedOrderType_card_le_five`.

## Source correspondence

- Section 1 (`Hamiltonicity.tex`, lines 280–294, used for `\label{cor:main}` on
  lines 296–301): exact count $\#\mathrm{ot}(5) = 3$ (`numOrderTypes_five`,
  `numOrientedOrderTypes_five`) and coincidence of oriented and unoriented order types for
  $|P| \leq 5$ (`sameOrderType_iff_sameOrientedOrderType_of_card_le_five`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Exact Order-Type Classification for `n = 5` and Coincidence Below `6` Points -/

section CardFive

/-- Coordinates `(0, 0), (2, 0), (3, 1), (1, 3), (-1, 1)` of a convex pentagon. -/
def convexPentagonInt : Fin 5 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (3, 1) | 3 => (1, 3) | 4 => (-1, 1)

/-- Coordinates `(0, 0), (4, 0), (4, 4), (0, 4), (1, 2)` of a `5`-point set with `4` hull
vertices. -/
def quadInteriorFiveInt : Fin 5 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (4, 0) | 2 => (4, 4) | 3 => (0, 4) | 4 => (1, 2)

/-- Coordinates `(0, 0), (10, 0), (0, 10), (2, 1), (1, 2)` of a `5`-point set with `3` hull
vertices. -/
def triInteriorFiveInt : Fin 5 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (10, 0) | 2 => (0, 10) | 3 => (2, 1) | 4 => (1, 2)

/-- Explicit integer-coordinate vertices `(0, 0), (2, 0), (3, 1), (1, 3), (-1, 1)` of a convex
pentagon. -/
def convexPentagonPt (i : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((convexPentagonInt i).1 : ℝ) ((convexPentagonInt i).2 : ℝ)

/-- Explicit integer-coordinate vertices `(0, 0), (4, 0), (4, 4), (0, 4), (1, 2)` of a `5`-point
set with `4` convex-hull vertices and `1` interior point. -/
def quadInteriorFivePt (i : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((quadInteriorFiveInt i).1 : ℝ) ((quadInteriorFiveInt i).2 : ℝ)

/-- Explicit integer-coordinate vertices `(0, 0), (10, 0), (0, 10), (2, 1), (1, 2)` of a `5`-point
set with `3` convex-hull vertices and `2` interior points. -/
def triInteriorFivePt (i : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((triInteriorFiveInt i).1 : ℝ) ((triInteriorFiveInt i).2 : ℝ)

/-- Canonical `5`-point set in convex and general position (`5` convex-hull vertices). -/
noncomputable def convexPentagon : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image convexPentagonPt

/-- Definitional unfolding of `convexPentagon`. -/
theorem convexPentagon_def :
    convexPentagon =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2));
       Finset.univ.image convexPentagonPt) := rfl

@[simp, grind =]
theorem mem_convexPentagon_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ convexPentagon ↔ ∃ i : Fin 5, convexPentagonPt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) convexPentagonPt Finset.univ ↔ _
  simp

@[simp]
theorem card_convexPentagon : convexPentagon.card = 5 :=
  card_image_fin_of_int convexPentagonInt (by decide)

/-- Canonical `5`-point set in general position with `4` convex-hull vertices and `1` interior
point. -/
noncomputable def quadInteriorFive : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image quadInteriorFivePt

/-- Definitional unfolding of `quadInteriorFive`. -/
theorem quadInteriorFive_def :
    quadInteriorFive =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2));
       Finset.univ.image quadInteriorFivePt) := rfl

@[simp, grind =]
theorem mem_quadInteriorFive_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quadInteriorFive ↔ ∃ i : Fin 5, quadInteriorFivePt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) quadInteriorFivePt Finset.univ ↔ _
  simp

@[simp]
theorem card_quadInteriorFive : quadInteriorFive.card = 5 :=
  card_image_fin_of_int quadInteriorFiveInt (by decide)

/-- Canonical `5`-point set in general position with `3` convex-hull vertices and `2` interior
points. -/
noncomputable def triInteriorFive : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image triInteriorFivePt

/-- Definitional unfolding of `triInteriorFive`. -/
theorem triInteriorFive_def :
    triInteriorFive =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2));
       Finset.univ.image triInteriorFivePt) := rfl

@[simp, grind =]
theorem mem_triInteriorFive_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triInteriorFive ↔ ∃ i : Fin 5, triInteriorFivePt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) triInteriorFivePt Finset.univ ↔ _
  simp

@[simp]
theorem card_triInteriorFive : triInteriorFive.card = 5 :=
  card_image_fin_of_int triInteriorFiveInt (by decide)

/-- The canonical convex pentagon `convexPentagon` is in general position. -/
theorem isInGeneralPosition_convexPentagon : IsInGeneralPosition convexPentagon :=
  isInGeneralPosition_of_intTable convexPentagonInt (fun _ ↦ mem_convexPentagon_iff) (by decide)

/-- The canonical `5`-point set `convexPentagon` is in convex position. -/
theorem isInConvexPosition_convexPentagon : IsInConvexPosition convexPentagon :=
  isInConvexPosition_of_intTable (by omega : 3 ≤ 5) convexPentagonInt (by decide)
    (fun _ ↦ mem_convexPentagon_iff) (by decide)

/-- The canonical `5`-point set `quadInteriorFive` is in general position. -/
theorem isInGeneralPosition_quadInteriorFive : IsInGeneralPosition quadInteriorFive :=
  isInGeneralPosition_of_intTable quadInteriorFiveInt (fun _ ↦ mem_quadInteriorFive_iff)
    (by decide)

/-- The canonical `5`-point set `triInteriorFive` is in general position. -/
theorem isInGeneralPosition_triInteriorFive : IsInGeneralPosition triInteriorFive :=
  isInGeneralPosition_of_intTable triInteriorFiveInt (fun _ ↦ mem_triInteriorFive_iff)
    (by decide)

private def intSegDisjoint (fi : Fin 5 → ℤ × ℤ)
    (u v : {q : Fin 5 × Fin 5 // q.1 < q.2}) : Bool :=
  decide (u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2) &&
    !decide (intOrientSignType (fi u.1.1) (fi u.1.2) (fi v.1.1) =
        -intOrientSignType (fi u.1.1) (fi u.1.2) (fi v.1.2) ∧
      intOrientSignType (fi v.1.1) (fi v.1.2) (fi u.1.1) =
        -intOrientSignType (fi v.1.1) (fi v.1.2) (fi u.1.2))

private noncomputable def orderedAdjCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {p : V × V // G.Adj p.1 p.2}

private lemma orderedAdjCount_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : orderedAdjCount G = orderedAdjCount H :=
  Nat.card_congr
    { toFun := fun p ↦ ⟨(e p.1.1, e p.1.2), e.map_rel_iff.mpr p.2⟩
      invFun := fun q ↦ ⟨(e.symm q.1.1, e.symm q.1.2), e.symm.map_rel_iff.mpr q.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (e.symm_apply_apply _)
        (e.symm_apply_apply _))
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (e.apply_symm_apply _)
        (e.apply_symm_apply _)) }

private noncomputable def ltPairEquivSegmentOf {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (fi : Fin 5 → ℤ × ℤ) (hfi : Function.Injective (fun i ↦ mkIntPt (fi i)))
    (hmem : ∀ x, x ∈ P ↔ ∃ i : Fin 5, mkIntPt (fi i) = x) :
    {q : Fin 5 × Fin 5 // q.1 < q.2} ≃ SegmentOf P :=
  Equiv.ofBijective
    (fun u ↦ mkSegmentOf ((hmem _).mpr ⟨u.1.1, rfl⟩) ((hmem _).mpr ⟨u.1.2, rfl⟩)
      (fun h ↦ u.2.ne (hfi h)))
    ⟨fun u v huv ↦ by
       rw [mkSegmentOf_eq_iff] at huv
       have hu1 : mkIntPt (fi u.1.1) ∈ ({mkIntPt (fi v.1.1), mkIntPt (fi v.1.2)} :
           Set (EuclideanSpace ℝ (Fin 2))) := huv ▸ Set.mem_insert _ _
       have hu2 : mkIntPt (fi u.1.2) ∈ ({mkIntPt (fi v.1.1), mkIntPt (fi v.1.2)} :
           Set (EuclideanSpace ℝ (Fin 2))) :=
         huv ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hfi.eq_iff] at hu1 hu2
       have hu_lt := u.2
       have hv_lt := v.2
       rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
       · omega
       · exact Subtype.ext (Prod.ext h1 h2)
       · omega
       · omega,
     fun s ↦ by
       rcases s with ⟨_, x, hx, y, hy, hxy, rfl⟩
       rcases (hmem x).mp hx with ⟨i, rfl⟩
       rcases (hmem y).mp hy with ⟨j, rfl⟩
       have hij : i ≠ j := fun h ↦ hxy (congrArg (fun m ↦ mkIntPt (fi m)) h)
       rcases lt_or_gt_of_ne hij with hlt | hgt
       · exact ⟨⟨(i, j), hlt⟩, rfl⟩
       · refine ⟨⟨(j, i), hgt⟩, SegmentOf.ext ?_⟩
         rw [mkSegmentOf_val, segment_symm]⟩

private lemma orderedAdjCount_eq_intFilterCard {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (fi : Fin 5 → ℤ × ℤ)
    (hfi : ∀ i j : Fin 5, fi i = fi j → i = j)
    (hmem : ∀ x, x ∈ P ↔ ∃ i : Fin 5, mkIntPt (fi i) = x) :
    orderedAdjCount (segmentDisjointnessGraph P) =
      (Finset.univ.filter
        (fun p : {q : Fin 5 × Fin 5 // q.1 < q.2} × {q : Fin 5 × Fin 5 // q.1 < q.2} ↦
          intSegDisjoint fi p.1 p.2 = true)).card := by
  have hinj := mkIntPt_injective_of_int fi hfi
  let eSeg := ltPairEquivSegmentOf fi hinj hmem
  have hadj : ∀ u v : {q : Fin 5 × Fin 5 // q.1 < q.2},
      (segmentDisjointnessGraph P).Adj (eSeg u) (eSeg v) ↔ intSegDisjoint fi u v = true := by
    intro u v
    have hu_val : (eSeg u).1 = segment ℝ (mkIntPt (fi u.1.1)) (mkIntPt (fi u.1.2)) :=
      congrArg Subtype.val (Equiv.ofBijective_apply _ _ u)
    have hv_val : (eSeg v).1 = segment ℝ (mkIntPt (fi v.1.1)) (mkIntPt (fi v.1.2)) :=
      congrArg Subtype.val (Equiv.ofBijective_apply _ _ v)
    rw [segmentDisjointnessGraph_adj, hu_val, hv_val,
      disjoint_segment_iff_tripleOrientation hP
        ((hmem _).mpr ⟨u.1.1, rfl⟩) ((hmem _).mpr ⟨u.1.2, rfl⟩) (fun h ↦ u.2.ne (hinj h))
        ((hmem _).mpr ⟨v.1.1, rfl⟩) ((hmem _).mpr ⟨v.1.2, rfl⟩) (fun h ↦ v.2.ne (hinj h)),
      tripleOrientation_mkIntPt, tripleOrientation_mkIntPt,
      tripleOrientation_mkIntPt, tripleOrientation_mkIntPt]
    have hdisj :
        Disjoint ({mkIntPt (fi u.1.1), mkIntPt (fi u.1.2)} : Set (EuclideanSpace ℝ (Fin 2)))
          {mkIntPt (fi v.1.1), mkIntPt (fi v.1.2)} ↔
          (u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2) := by
      simp only [Set.disjoint_insert_left, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.disjoint_singleton_left, not_or, hinj.eq_iff]
      tauto
    rw [hdisj]
    unfold intSegDisjoint
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  have heq : orderedAdjCount (segmentDisjointnessGraph P) =
      Nat.card {p : {q : Fin 5 × Fin 5 // q.1 < q.2} × {q : Fin 5 × Fin 5 // q.1 < q.2} //
        intSegDisjoint fi p.1 p.2 = true} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨(eSeg.symm p.1.1, eSeg.symm p.1.2),
          (hadj _ _).mp (by simpa [eSeg] using p.2)⟩
        invFun := fun q ↦ ⟨(eSeg q.1.1, eSeg q.1.2), (hadj _ _).mpr q.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (eSeg.apply_symm_apply _)
          (eSeg.apply_symm_apply _))
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (eSeg.symm_apply_apply _)
          (eSeg.symm_apply_apply _)) }
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma orderedAdjCount_convexPentagon :
    orderedAdjCount (segmentDisjointnessGraph convexPentagon) = 20 := by
  rw [orderedAdjCount_eq_intFilterCard isInGeneralPosition_convexPentagon
    convexPentagonInt (by decide) (fun _ ↦ mem_convexPentagon_iff)]
  decide

private lemma orderedAdjCount_quadInteriorFive :
    orderedAdjCount (segmentDisjointnessGraph quadInteriorFive) = 24 := by
  rw [orderedAdjCount_eq_intFilterCard isInGeneralPosition_quadInteriorFive
    quadInteriorFiveInt (by decide) (fun _ ↦ mem_quadInteriorFive_iff)]
  decide

private lemma orderedAdjCount_triInteriorFive :
    orderedAdjCount (segmentDisjointnessGraph triInteriorFive) = 28 := by
  rw [orderedAdjCount_eq_intFilterCard isInGeneralPosition_triInteriorFive
    triInteriorFiveInt (by decide) (fun _ ↦ mem_triInteriorFive_iff)]
  decide

/-- `convexPentagon` and `quadInteriorFive` do not have the same unoriented order type. -/
theorem not_sameOrderType_convexPentagon_quadInteriorFive :
    ¬ SameOrderType convexPentagon quadInteriorFive := by
  intro h
  have hcnt := orderedAdjCount_congr
    (h.segmentDisjointnessGraphIso isInGeneralPosition_convexPentagon
      isInGeneralPosition_quadInteriorFive)
  rw [orderedAdjCount_convexPentagon, orderedAdjCount_quadInteriorFive] at hcnt
  omega

/-- `convexPentagon` and `triInteriorFive` do not have the same unoriented order type. -/
theorem not_sameOrderType_convexPentagon_triInteriorFive :
    ¬ SameOrderType convexPentagon triInteriorFive := by
  intro h
  have hcnt := orderedAdjCount_congr
    (h.segmentDisjointnessGraphIso isInGeneralPosition_convexPentagon
      isInGeneralPosition_triInteriorFive)
  rw [orderedAdjCount_convexPentagon, orderedAdjCount_triInteriorFive] at hcnt
  omega

/-- `quadInteriorFive` and `triInteriorFive` do not have the same unoriented order type. -/
theorem not_sameOrderType_quadInteriorFive_triInteriorFive :
    ¬ SameOrderType quadInteriorFive triInteriorFive := by
  intro h
  have hcnt := orderedAdjCount_congr
    (h.segmentDisjointnessGraphIso isInGeneralPosition_quadInteriorFive
      isInGeneralPosition_triInteriorFive)
  rw [orderedAdjCount_quadInteriorFive, orderedAdjCount_triInteriorFive] at hcnt
  omega

private def radial5Sign (s123 s124 s134 s234 : SignType) (i j k : Fin 5) : SignType :=
  if i = 0 then 1
  else if i = 1 ∧ j = 2 ∧ k = 3 then s123
  else if i = 1 ∧ j = 2 ∧ k = 4 then s124
  else if i = 1 ∧ j = 3 ∧ k = 4 then s134
  else if i = 2 ∧ j = 3 ∧ k = 4 then s234
  else 0

private lemma sameOrientedOrderType_of_radial5_perm
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (p : Fin 5 ≃ ↥P)
    (fi : Fin 5 → ℤ × ℤ) (hfi : ∀ i j : Fin 5, fi i = fi j → i = j)
    (hmem : ∀ x, x ∈ Q ↔ ∃ i : Fin 5, mkIntPt (fi i) = x)
    (h0 : ∀ ⦃i j : Fin 5⦄, (0 : Fin 5) < i → i < j → 0 < orientDet (p 0).1 (p i).1 (p j).1)
    {s123 s124 s134 s234 : SignType}
    (h123 : tripleOrientation (p 1).1 (p 2).1 (p 3).1 = s123)
    (h124 : tripleOrientation (p 1).1 (p 2).1 (p 4).1 = s124)
    (h134 : tripleOrientation (p 1).1 (p 3).1 (p 4).1 = s134)
    (h234 : tripleOrientation (p 2).1 (p 3).1 (p 4).1 = s234)
    (σ : Fin 5 → Fin 5) (hσ_inj : ∀ a b : Fin 5, σ a = σ b → a = b)
    (hmatch : ∀ i j k : Fin 5, i < j → j < k →
      radial5Sign s123 s124 s134 s234 i j k =
        intOrientSignType (fi (σ i)) (fi (σ j)) (fi (σ k))) :
    SameOrientedOrderType P Q := by
  let eσ : Fin 5 ≃ Fin 5 :=
    Equiv.ofBijective σ ((Finite.injective_iff_bijective (f := σ)).mp hσ_inj)
  let q := finEquivOfMem (fun i ↦ mkIntPt (fi i)) (mkIntPt_injective_of_int fi hfi) hmem
  refine sameOrientedOrderType_of_strictMono_orient p (eσ.trans q) fun i j k hij hjk ↦ ?_
  have hq_eq : ∀ m : Fin 5, ((eσ.trans q) m).1 = mkIntPt (fi (σ m)) := fun m ↦ by
    simp only [Equiv.trans_apply, q, finEquivOfMem_val]
    exact congrArg (fun idx ↦ mkIntPt (fi idx)) (Equiv.ofBijective_apply _ _ m)
  rw [hq_eq, hq_eq, hq_eq, tripleOrientation_mkIntPt, ← hmatch i j k hij hjk]
  have h012 := tripleOrientation_eq_one_iff.mpr (h0 (i := 1) (j := 2) (by decide) (by decide))
  have h013 := tripleOrientation_eq_one_iff.mpr (h0 (i := 1) (j := 3) (by decide) (by decide))
  have h014 := tripleOrientation_eq_one_iff.mpr (h0 (i := 1) (j := 4) (by decide) (by decide))
  have h023 := tripleOrientation_eq_one_iff.mpr (h0 (i := 2) (j := 3) (by decide) (by decide))
  have h024 := tripleOrientation_eq_one_iff.mpr (h0 (i := 2) (j := 4) (by decide) (by decide))
  have h034 := tripleOrientation_eq_one_iff.mpr (h0 (i := 3) (j := 4) (by decide) (by decide))
  revert hij hjk
  fin_cases i <;> fin_cases j <;> intro hij <;> (try exact absurd hij (by decide)) <;>
    fin_cases k <;> intro hjk <;> (try exact absurd hjk (by decide)) <;>
    dsimp only [radial5Sign]
  · exact h012
  · exact h013
  · exact h014
  · exact h023
  · exact h024
  · exact h034
  · exact h123
  · exact h124
  · exact h134
  · exact h234

/-- Every `5`-point planar set in general position has the same oriented order type as
`convexPentagon`, `quadInteriorFive`, or `triInteriorFive`. -/
theorem sameOrientedOrderType_card_eq_five {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : P.card = 5) :
    SameOrientedOrderType P convexPentagon ∨
      SameOrientedOrderType P quadInteriorFive ∨
      SameOrientedOrderType P triInteriorFive := by
  let p := radialOrderEquiv hP hcard (by omega : 3 ≤ 5)
  have h0 : ∀ ⦃i j : Fin 5⦄, (0 : Fin 5) < i → i < j → 0 < orientDet (p 0).1 (p i).1 (p j).1 :=
    orientDet_radialOrderEquiv_zero_pos hP hcard (by omega)
  have h012 := h0 (i := 1) (j := 2) (by decide) (by decide)
  have h013 := h0 (i := 1) (j := 3) (by decide) (by decide)
  have h014 := h0 (i := 1) (j := 4) (by decide) (by decide)
  have h023 := h0 (i := 2) (j := 3) (by decide) (by decide)
  have h024 := h0 (i := 2) (j := 4) (by decide) (by decide)
  have h034 := h0 (i := 3) (j := 4) (by decide) (by decide)
  have hpl1 : orientDet (p 0).1 (p 1).1 (p 2).1 * orientDet (p 1).1 (p 3).1 (p 4).1 +
      orientDet (p 0).1 (p 1).1 (p 4).1 * orientDet (p 1).1 (p 2).1 (p 3).1 =
      orientDet (p 0).1 (p 1).1 (p 3).1 * orientDet (p 1).1 (p 2).1 (p 4).1 := by
    have h := orientDet_plucker (p 1).1 (p 0).1 (p 2).1 (p 3).1 (p 4).1
    simp only [orientDet_eq] at h ⊢; linarith
  have hpl2 : orientDet (p 0).1 (p 1).1 (p 2).1 * orientDet (p 2).1 (p 3).1 (p 4).1 +
      orientDet (p 0).1 (p 2).1 (p 4).1 * orientDet (p 1).1 (p 2).1 (p 3).1 =
      orientDet (p 0).1 (p 2).1 (p 3).1 * orientDet (p 1).1 (p 2).1 (p 4).1 := by
    have h := orientDet_plucker (p 2).1 (p 0).1 (p 1).1 (p 3).1 (p 4).1
    simp only [orientDet_eq] at h ⊢; linarith
  have hpl3 : orientDet (p 0).1 (p 1).1 (p 3).1 * orientDet (p 2).1 (p 3).1 (p 4).1 +
      orientDet (p 0).1 (p 3).1 (p 4).1 * orientDet (p 1).1 (p 2).1 (p 3).1 =
      orientDet (p 0).1 (p 2).1 (p 3).1 * orientDet (p 1).1 (p 3).1 (p 4).1 := by
    have h := orientDet_plucker (p 3).1 (p 0).1 (p 1).1 (p 2).1 (p 4).1
    simp only [orientDet_eq] at h ⊢; linarith
  have hpl4 : orientDet (p 0).1 (p 3).1 (p 4).1 * orientDet (p 1).1 (p 2).1 (p 4).1 +
      orientDet (p 0).1 (p 1).1 (p 4).1 * orientDet (p 2).1 (p 3).1 (p 4).1 =
      orientDet (p 0).1 (p 2).1 (p 4).1 * orientDet (p 1).1 (p 3).1 (p 4).1 := by
    have h := orientDet_plucker (p 4).1 (p 0).1 (p 1).1 (p 2).1 (p 3).1
    simp only [orientDet_eq] at h ⊢; linarith
  have hne123 : orientDet (p 1).1 (p 2).1 (p 3).1 ≠ 0 :=
    orientDet_radial_ne_zero_of_lt hP hcard (by omega) (by decide) (by decide)
  have hne124 : orientDet (p 1).1 (p 2).1 (p 4).1 ≠ 0 :=
    orientDet_radial_ne_zero_of_lt hP hcard (by omega) (by decide) (by decide)
  have hne134 : orientDet (p 1).1 (p 3).1 (p 4).1 ≠ 0 :=
    orientDet_radial_ne_zero_of_lt hP hcard (by omega) (by decide) (by decide)
  have hne234 : orientDet (p 2).1 (p 3).1 (p 4).1 ≠ 0 :=
    orientDet_radial_ne_zero_of_lt hP hcard (by omega) (by decide) (by decide)
  rcases lt_or_gt_of_ne hne123 with h123 | h123 <;>
    rcases lt_or_gt_of_ne hne124 with h124 | h124 <;>
    rcases lt_or_gt_of_ne hne134 with h134 | h134 <;>
    rcases lt_or_gt_of_ne hne234 with h234 | h234
  · exact Or.inr (Or.inr (sameOrientedOrderType_of_radial5_perm p triInteriorFiveInt (by decide)
      (fun _ ↦ mem_triInteriorFive_iff) h0
      (tripleOrientation_eq_neg_one_iff.mpr h123) (tripleOrientation_eq_neg_one_iff.mpr h124)
      (tripleOrientation_eq_neg_one_iff.mpr h134) (tripleOrientation_eq_neg_one_iff.mpr h234)
      ![0, 1, 3, 4, 2] (by decide) (by decide)))
  · exact Or.inr (Or.inr (sameOrientedOrderType_of_radial5_perm p triInteriorFiveInt (by decide)
      (fun _ ↦ mem_triInteriorFive_iff) h0
      (tripleOrientation_eq_neg_one_iff.mpr h123) (tripleOrientation_eq_neg_one_iff.mpr h124)
      (tripleOrientation_eq_neg_one_iff.mpr h134) (tripleOrientation_eq_one_iff.mpr h234)
      ![2, 0, 4, 3, 1] (by decide) (by decide)))
  · nlinarith
  · exact Or.inr (Or.inl (sameOrientedOrderType_of_radial5_perm p quadInteriorFiveInt (by decide)
      (fun _ ↦ mem_quadInteriorFive_iff) h0
      (tripleOrientation_eq_neg_one_iff.mpr h123) (tripleOrientation_eq_neg_one_iff.mpr h124)
      (tripleOrientation_eq_one_iff.mpr h134) (tripleOrientation_eq_one_iff.mpr h234)
      ![3, 0, 4, 1, 2] (by decide) (by decide)))
  · nlinarith
  · nlinarith
  · nlinarith
  · exact Or.inr (Or.inl (sameOrientedOrderType_of_radial5_perm p quadInteriorFiveInt (by decide)
      (fun _ ↦ mem_quadInteriorFive_iff) h0
      (tripleOrientation_eq_neg_one_iff.mpr h123) (tripleOrientation_eq_one_iff.mpr h124)
      (tripleOrientation_eq_one_iff.mpr h134) (tripleOrientation_eq_one_iff.mpr h234)
      ![2, 3, 4, 0, 1] (by decide) (by decide)))
  · exact Or.inr (Or.inr (sameOrientedOrderType_of_radial5_perm p triInteriorFiveInt (by decide)
      (fun _ ↦ mem_triInteriorFive_iff) h0
      (tripleOrientation_eq_one_iff.mpr h123) (tripleOrientation_eq_neg_one_iff.mpr h124)
      (tripleOrientation_eq_neg_one_iff.mpr h134) (tripleOrientation_eq_neg_one_iff.mpr h234)
      ![1, 2, 4, 3, 0] (by decide) (by decide)))
  · nlinarith
  · nlinarith
  · nlinarith
  · exact Or.inr (Or.inl (sameOrientedOrderType_of_radial5_perm p quadInteriorFiveInt (by decide)
      (fun _ ↦ mem_quadInteriorFive_iff) h0
      (tripleOrientation_eq_one_iff.mpr h123) (tripleOrientation_eq_one_iff.mpr h124)
      (tripleOrientation_eq_neg_one_iff.mpr h134) (tripleOrientation_eq_neg_one_iff.mpr h234)
      ![0, 1, 2, 4, 3] (by decide) (by decide)))
  · nlinarith
  · exact Or.inr (Or.inl (sameOrientedOrderType_of_radial5_perm p quadInteriorFiveInt (by decide)
      (fun _ ↦ mem_quadInteriorFive_iff) h0
      (tripleOrientation_eq_one_iff.mpr h123) (tripleOrientation_eq_one_iff.mpr h124)
      (tripleOrientation_eq_one_iff.mpr h134) (tripleOrientation_eq_neg_one_iff.mpr h234)
      ![1, 2, 3, 4, 0] (by decide) (by decide)))
  · exact Or.inl (sameOrientedOrderType_of_radial5_perm p convexPentagonInt (by decide)
      (fun _ ↦ mem_convexPentagon_iff) h0
      (tripleOrientation_eq_one_iff.mpr h123) (tripleOrientation_eq_one_iff.mpr h124)
      (tripleOrientation_eq_one_iff.mpr h134) (tripleOrientation_eq_one_iff.mpr h234)
      ![0, 1, 2, 3, 4] (by decide) (by decide))

private noncomputable def repsFive : Fin 3 → GeneralPositionCardSet 5
  | 0 => ⟨convexPentagon, isInGeneralPosition_convexPentagon, card_convexPentagon⟩
  | 1 => ⟨quadInteriorFive, isInGeneralPosition_quadInteriorFive, card_quadInteriorFive⟩
  | 2 => ⟨triInteriorFive, isInGeneralPosition_triInteriorFive, card_triInteriorFive⟩

private lemma repsFive_pairwise_not_sameOrderType :
    Pairwise fun i j : Fin 3 ↦ ¬ SameOrderType (repsFive i).1 (repsFive j).1 := by
  intro i j hne hrel
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · exact not_sameOrderType_convexPentagon_quadInteriorFive hrel
  · exact not_sameOrderType_convexPentagon_triInteriorFive hrel
  · exact not_sameOrderType_convexPentagon_quadInteriorFive hrel.symm
  · exact hne rfl
  · exact not_sameOrderType_quadInteriorFive_triInteriorFive hrel
  · exact not_sameOrderType_convexPentagon_triInteriorFive hrel.symm
  · exact not_sameOrderType_quadInteriorFive_triInteriorFive hrel.symm
  · exact hne rfl

/-- There are exactly `3` oriented planar order types on `5` points in general position in `ℝ²`. -/
theorem numOrientedOrderTypes_five : numOrientedOrderTypes 5 = 3 := by
  rw [numOrientedOrderTypes_def]
  refine natCard_quotient_eq_of_reps (orientedOrderTypeCardSetoid 5) repsFive
    (fun x ↦ ?_) (fun i j hne h ↦ repsFive_pairwise_not_sameOrderType hne h.sameOrderType)
  rcases sameOrientedOrderType_card_eq_five x.2.1 x.2.2 with h0 | h1 | h2
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

/-- There are exactly `3` unoriented planar order types on `5` points in general position in `ℝ²`
(`#ot(5) = 3`). -/
theorem numOrderTypes_five : numOrderTypes 5 = 3 := by
  rw [numOrderTypes_def]
  refine natCard_quotient_eq_of_reps (orderTypeCardSetoid 5) repsFive
    (fun x ↦ ?_) repsFive_pairwise_not_sameOrderType
  rcases sameOrientedOrderType_card_eq_five x.2.1 x.2.2 with h0 | h1 | h2
  · exact ⟨0, h0.sameOrderType⟩
  · exact ⟨1, h1.sameOrderType⟩
  · exact ⟨2, h2.sameOrderType⟩

/-- For any general-position planar point sets `P` and `Q` with `P.card ≤ 5`, unoriented and
oriented order-type equivalence coincide. -/
theorem sameOrderType_iff_sameOrientedOrderType_of_card_le_five
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q) (hle : P.card ≤ 5) :
    SameOrderType P Q ↔ SameOrientedOrderType P Q := by
  refine ⟨fun hPQ ↦ ?_, SameOrientedOrderType.sameOrderType⟩
  have hQcard : Q.card = P.card := hPQ.card_eq.symm
  rcases le_or_gt P.card 2 with h2 | hgt2
  · exact sameOrientedOrderType_of_card_le_two hPQ.card_eq h2
  · interval_cases hn : P.card
    · exact sameOrientedOrderType_of_card_eq_three hP hQ hn hQcard
    · rcases sameOrientedOrderType_card_eq_four hP hn with hP0 | hP1 <;>
        rcases sameOrientedOrderType_card_eq_four hQ hQcard with hQ0 | hQ1
      · exact hP0.trans hQ0.symm
      · exact False.elim (not_sameOrderType_convexQuadSet_interiorQuadSet
          (hP0.symm.sameOrderType.trans (hPQ.trans hQ1.sameOrderType)))
      · exact False.elim (not_sameOrderType_convexQuadSet_interiorQuadSet
          (hQ0.symm.sameOrderType.trans (hPQ.symm.trans hP1.sameOrderType)))
      · exact hP1.trans hQ1.symm
    · rcases sameOrientedOrderType_card_eq_five hP hn with hP0 | hP1 | hP2 <;>
        rcases sameOrientedOrderType_card_eq_five hQ hQcard with hQ0 | hQ1 | hQ2
      · exact hP0.trans hQ0.symm
      · exact False.elim (not_sameOrderType_convexPentagon_quadInteriorFive
          (hP0.symm.sameOrderType.trans (hPQ.trans hQ1.sameOrderType)))
      · exact False.elim (not_sameOrderType_convexPentagon_triInteriorFive
          (hP0.symm.sameOrderType.trans (hPQ.trans hQ2.sameOrderType)))
      · exact False.elim (not_sameOrderType_convexPentagon_quadInteriorFive
          (hQ0.symm.sameOrderType.trans (hPQ.symm.trans hP1.sameOrderType)))
      · exact hP1.trans hQ1.symm
      · exact False.elim (not_sameOrderType_quadInteriorFive_triInteriorFive
          (hP1.symm.sameOrderType.trans (hPQ.trans hQ2.sameOrderType)))
      · exact False.elim (not_sameOrderType_convexPentagon_triInteriorFive
          (hQ0.symm.sameOrderType.trans (hPQ.symm.trans hP2.sameOrderType)))
      · exact False.elim (not_sameOrderType_quadInteriorFive_triInteriorFive
          (hQ1.symm.sameOrderType.trans (hPQ.symm.trans hP2.sameOrderType)))
      · exact hP2.trans hQ2.symm

/-- For every `n ≤ 5`, the forgetful map from oriented to unoriented `n`-point planar order types
is a bijection. -/
noncomputable def PlanarOrientedOrderTypeCard.equivOrderTypeCardOfLeFive {n : ℕ}
    (hle : n ≤ 5) :
    PlanarOrientedOrderTypeCard n ≃ PlanarOrderTypeCard n :=
  Equiv.ofBijective (PlanarOrientedOrderTypeCard.toOrderTypeCard n)
    ⟨Quotient.ind₂ fun P Q h ↦
      Quotient.sound ((sameOrderType_iff_sameOrientedOrderType_of_card_le_five P.2.1 Q.2.1
        (P.2.2.trans_le hle)).mp (Quotient.exact h)),
     PlanarOrientedOrderTypeCard.toOrderTypeCard_surjective n⟩

/-- On planar order types of cardinality at most `5`, `PlanarOrientedOrderType.toOrderType` is
injective. -/
theorem PlanarOrientedOrderType.toOrderType_eq_iff_of_card_le_five
    {ot₁ ot₂ : PlanarOrientedOrderType} (hle : ot₁.card ≤ 5) :
    ot₁.toOrderType = ot₂.toOrderType ↔ ot₁ = ot₂ := by
  refine ⟨fun h ↦ ?_, congrArg PlanarOrientedOrderType.toOrderType⟩
  induction ot₁ using Quotient.ind with
  | _ P =>
    induction ot₂ using Quotient.ind with
    | _ Q =>
      exact Quotient.sound ((sameOrderType_iff_sameOrientedOrderType_of_card_le_five P.2.1 Q.2.1
        hle).mp (Quotient.exact h))

private def fiberRangeTwoToFiveEquiv {α : Type*} {c : α → ℕ} (hc : ∀ x, 2 ≤ c x) :
    {x : α // c x ≤ 5} ≃
      ({x : α // c x = 2} ⊕ {x : α // c x = 3}) ⊕
        ({x : α // c x = 4} ⊕ {x : α // c x = 5}) where
  toFun x :=
    if h2 : c x.1 = 2 then Sum.inl (Sum.inl ⟨x.1, h2⟩)
    else if h3 : c x.1 = 3 then Sum.inl (Sum.inr ⟨x.1, h3⟩)
    else if h4 : c x.1 = 4 then Sum.inr (Sum.inl ⟨x.1, h4⟩)
    else Sum.inr (Sum.inr ⟨x.1, by have := hc x.1; have := x.2; omega⟩)
  invFun
    | Sum.inl (Sum.inl y) => ⟨y.1, y.2.le.trans (by omega)⟩
    | Sum.inl (Sum.inr y) => ⟨y.1, y.2.le.trans (by omega)⟩
    | Sum.inr (Sum.inl y) => ⟨y.1, y.2.le.trans (by omega)⟩
    | Sum.inr (Sum.inr y) => ⟨y.1, y.2.le⟩
  left_inv x := by
    apply Subtype.ext
    have hge := hc x.1
    have hle := x.2
    rcases (show c x.1 = 2 ∨ c x.1 = 3 ∨ c x.1 = 4 ∨ c x.1 = 5 by omega) with
      h | h | h | h <;> simp [h]
  right_inv s := by
    rcases s with (⟨x, h⟩ | ⟨x, h⟩) | (⟨x, h⟩ | ⟨x, h⟩) <;> simp [h]

private noncomputable def orderTypeLeFiveEquiv :
    {ot : PlanarOrderType // ot.card ≤ 5} ≃
      (PlanarOrderTypeCard 2 ⊕ PlanarOrderTypeCard 3) ⊕
        (PlanarOrderTypeCard 4 ⊕ PlanarOrderTypeCard 5) :=
  (fiberRangeTwoToFiveEquiv PlanarOrderType.two_le_card).trans
    (Equiv.sumCongr
      (Equiv.sumCongr (planarOrderTypeCardEquivFiber (by omega))
        (planarOrderTypeCardEquivFiber (by omega)))
      (Equiv.sumCongr (planarOrderTypeCardEquivFiber (by omega))
        (planarOrderTypeCardEquivFiber (by omega))))

private noncomputable def orientedOrderTypeLeFiveEquiv :
    {ot : PlanarOrientedOrderType // ot.card ≤ 5} ≃
      (PlanarOrientedOrderTypeCard 2 ⊕ PlanarOrientedOrderTypeCard 3) ⊕
        (PlanarOrientedOrderTypeCard 4 ⊕ PlanarOrientedOrderTypeCard 5) :=
  (fiberRangeTwoToFiveEquiv PlanarOrientedOrderType.two_le_card).trans
    (Equiv.sumCongr
      (Equiv.sumCongr (planarOrientedOrderTypeCardEquivFiber (by omega))
        (planarOrientedOrderTypeCardEquivFiber (by omega)))
      (Equiv.sumCongr (planarOrientedOrderTypeCardEquivFiber (by omega))
        (planarOrientedOrderTypeCardEquivFiber (by omega))))

/-- There are finitely many unoriented planar order types of cardinality at most `5`. -/
instance instFinitePlanarOrderTypeLeFive : Finite {ot : PlanarOrderType // ot.card ≤ 5} :=
  Finite.of_equiv _ orderTypeLeFiveEquiv.symm

/-- There are finitely many oriented planar order types of cardinality at most `5`. -/
instance instFinitePlanarOrientedOrderTypeLeFive :
    Finite {ot : PlanarOrientedOrderType // ot.card ≤ 5} :=
  Finite.of_equiv _ orientedOrderTypeLeFiveEquiv.symm

/-- Across cardinalities `2 ≤ n ≤ 5`, there are `1 + 1 + 2 + 3 = 7` unoriented planar order
types. -/
theorem natCard_planarOrderType_card_le_five :
    Nat.card {ot : PlanarOrderType // ot.card ≤ 5} = 7 := by
  rw [Nat.card_congr orderTypeLeFiveEquiv, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    ← numOrderTypes_def, ← numOrderTypes_def, ← numOrderTypes_def, ← numOrderTypes_def,
    numOrderTypes_two, numOrderTypes_three, numOrderTypes_four, numOrderTypes_five]

/-- Across cardinalities `2 ≤ n ≤ 5`, there are `1 + 1 + 2 + 3 = 7` oriented planar order
types. -/
theorem natCard_planarOrientedOrderType_card_le_five :
    Nat.card {ot : PlanarOrientedOrderType // ot.card ≤ 5} = 7 := by
  rw [Nat.card_congr orientedOrderTypeLeFiveEquiv, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    ← numOrientedOrderTypes_def, ← numOrientedOrderTypes_def,
    ← numOrientedOrderTypes_def, ← numOrientedOrderTypes_def,
    numOrientedOrderTypes_two, numOrientedOrderTypes_three,
    numOrientedOrderTypes_four, numOrientedOrderTypes_five]

end CardFive

end Papers.arxiv_2303_16700
