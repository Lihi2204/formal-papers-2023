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

public import Papers.arxiv_2303_16700.OrderTypeQuotients

/-!
# Chirotope Comparison Infrastructure and Exact Order-Type Counts for $n \leq 4$

Builds integer-coordinate chirotope realization and comparison helpers for finite planar point sets
in general position, and establishes the exact classifications and counts $\#\mathrm{ot}(2) = 1$,
$\#\mathrm{ot}(3) = 1$, and $\#\mathrm{ot}(4) = 2$ (both oriented and unoriented), adapted from
Section 1 of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of
segments in $\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v1`).

## Main declarations

- **Integer-coordinate chirotope helpers**:
  - `sameOrientedOrderType_of_strictMono_orient`, `mkIntPt`, `intOrientDet`, `intOrientSignType`,
    `orientDet_mkIntPt`, `tripleOrientation_mkIntPt`, `mkIntPt_injective_of_int`,
    `finEquivOfMem`, `finEquivOfMem_val`, `card_image_fin_of_int`,
    `isInGeneralPosition_of_intTable`, `isInConvexPosition_of_intTable`,
    `natCard_quotient_eq_of_reps`, `orientDet_radial_ne_zero_of_lt`.
- **Exact classifications and counts for $n \in \{2, 3, 4\}$**:
  - $n = 2$: `unitPairInt`, `unitPairPt`, `unitPairPointSet`, `isInGeneralPosition_of_card_le_two`,
    `sameOrientedOrderType_of_card_le_two`, `numOrientedOrderTypes_two`, `numOrderTypes_two`.
  - $n = 3$: `triangleInt`, `trianglePt`, `trianglePointSet`, `isInConvexPosition_of_card_eq_three`,
    `sameOrientedOrderType_of_card_eq_three`, `numOrientedOrderTypes_three`, `numOrderTypes_three`.
  - $n = 4$: `convexQuadInt`, `interiorQuadInt`, `convexQuadPt`, `interiorQuadPt`, `convexQuadSet`,
    `interiorQuadSet`, `not_isInConvexPosition_interiorQuadSet`,
    `not_sameOrderType_convexQuadSet_interiorQuadSet`, `sameOrientedOrderType_card_eq_four`,
    `numOrientedOrderTypes_four`, `numOrderTypes_four`.

## Source correspondence

- Section 1 (`Hamiltonicity.tex`, lines 280–294): exact counts
  $\#\mathrm{ot}(2) = 1$, $\#\mathrm{ot}(3) = 1$, and $\#\mathrm{ot}(4) = 2$ (`numOrderTypes_two`,
  `numOrderTypes_three`, `numOrderTypes_four`, `numOrientedOrderTypes_two`,
  `numOrientedOrderTypes_three`, `numOrientedOrderTypes_four`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Integer-Coordinate Point Sets and Chirotope Comparison Infrastructure -/

section ChirotopeHelpers

/-- Two `n`-point planar sets have the same oriented order type if an indexing bijection
preserves `tripleOrientation` on all strictly increasing triples `i < j < k`. -/
theorem sameOrientedOrderType_of_strictMono_orient {n : ℕ}
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (p : Fin n ≃ ↥P) (q : Fin n ≃ ↥Q)
    (h : ∀ ⦃i j k : Fin n⦄, i < j → j < k →
      tripleOrientation (p i).1 (p j).1 (p k).1 = tripleOrientation (q i).1 (q j).1 (q k).1) :
    SameOrientedOrderType P Q := by
  refine ⟨p.symm.trans q, fun a b c ↦ ?_⟩
  obtain ⟨i, rfl⟩ := p.surjective a
  obtain ⟨j, rfl⟩ := p.surjective b
  obtain ⟨k, rfl⟩ := p.surjective c
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact h hij hjk
    · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _)]
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [tripleOrientation_swap_right (p i).1 (p k).1 (p j).1,
          tripleOrientation_swap_right (q i).1 (q k).1 (q j).1, h hik hjk]
      · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _)]
      · rw [tripleOrientation_cycle (p k).1 (p i).1 (p j).1,
          tripleOrientation_cycle (q k).1 (q i).1 (q j).1, h hik hij]
  · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _),
      tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _)]
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [tripleOrientation_swap_left (p j).1 (p i).1 (p k).1,
          tripleOrientation_swap_left (q j).1 (q i).1 (q k).1, h hij hik]
      · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _)]
      · rw [← tripleOrientation_cycle (p i).1 (p j).1 (p k).1,
          ← tripleOrientation_cycle (q i).1 (q j).1 (q k).1, h hjk hik]
    · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _)]
    · rw [tripleOrientation_swap_left (p j).1 (p i).1 (p k).1,
        tripleOrientation_cycle (p k).1 (p j).1 (p i).1,
        tripleOrientation_swap_left (q j).1 (q i).1 (q k).1,
        tripleOrientation_cycle (q k).1 (q j).1 (q i).1, h hjk hij]

/-- Embeds an integer grid pair `(x, y) : ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
def mkIntPt (c : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint (c.1 : ℝ) (c.2 : ℝ)

/-- Exact integer `3 × 3` orientation determinant of three integer grid points. -/
def intOrientDet (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Discrete `SignType` orientation of three integer grid points. -/
def intOrientSignType (a b c : ℤ × ℤ) : SignType :=
  let d := intOrientDet a b c
  if 0 < d then 1 else if d < 0 then -1 else 0

/-- The real orientation determinant of `mkIntPt` points equals the cast of `intOrientDet`. -/
theorem orientDet_mkIntPt (a b c : ℤ × ℤ) :
    orientDet (mkIntPt a) (mkIntPt b) (mkIntPt c) = (intOrientDet a b c : ℝ) := by
  simp only [mkIntPt, intOrientDet, orientDet_eq, mkPlanePoint_apply_zero, mkPlanePoint_apply_one]
  push_cast
  ring

/-- The `tripleOrientation` of `mkIntPt` points equals `intOrientSignType`. -/
theorem tripleOrientation_mkIntPt (a b c : ℤ × ℤ) :
    tripleOrientation (mkIntPt a) (mkIntPt b) (mkIntPt c) = intOrientSignType a b c := by
  unfold intOrientSignType
  dsimp only
  split_ifs with hpos hneg
  · exact tripleOrientation_eq_one_iff.mpr (by rw [orientDet_mkIntPt]; exact_mod_cast hpos)
  · exact tripleOrientation_eq_neg_one_iff.mpr (by rw [orientDet_mkIntPt]; exact_mod_cast hneg)
  · have hz : intOrientDet a b c = 0 := by omega
    exact tripleOrientation_eq_zero_iff.mpr (by rw [orientDet_mkIntPt, hz, Int.cast_zero])

/-- Injectivity of `i ↦ mkIntPt (fi i)` from injectivity of the integer table `fi`. -/
theorem mkIntPt_injective_of_int {n : ℕ} (fi : Fin n → ℤ × ℤ)
    (hfi : ∀ i j : Fin n, fi i = fi j → i = j) :
    Function.Injective (fun i ↦ mkIntPt (fi i)) := by
  intro i j hij
  have h0 : (fi i).1 = (fi j).1 :=
    Int.cast_injective (α := ℝ) (congrArg (· 0) hij)
  have h1 : (fi i).2 = (fi j).2 :=
    Int.cast_injective (α := ℝ) (congrArg (· 1) hij)
  exact hfi i j (Prod.ext h0 h1)

/-- Constructs `Fin n ≃ ↥P` from an injective enumeration `f : Fin n → ℝ²` covering `P`. -/
noncomputable def finEquivOfMem {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : Fin n → EuclideanSpace ℝ (Fin 2)) (hf : Function.Injective f)
    (hmem : ∀ x, x ∈ P ↔ ∃ i : Fin n, f i = x) : Fin n ≃ ↥P :=
  Equiv.ofBijective
    (fun i ↦ ⟨f i, (hmem (f i)).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ hij ↦ hf (congrArg Subtype.val hij),
      fun ⟨x, hx⟩ ↦
        let ⟨i, hi⟩ := (hmem x).mp hx
        ⟨i, Subtype.ext hi⟩⟩

/-- Evaluation of `finEquivOfMem` on index `i : Fin n`. -/
theorem finEquivOfMem_val {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : Fin n → EuclideanSpace ℝ (Fin 2)) (hf : Function.Injective f)
    (hmem : ∀ x, x ∈ P ↔ ∃ i : Fin n, f i = x) (i : Fin n) :
    (finEquivOfMem f hf hmem i).1 = f i :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ i)

/-- The image of `Fin n` under an injective integer coordinate table has cardinality `n`. -/
theorem card_image_fin_of_int {n : ℕ} (fi : Fin n → ℤ × ℤ)
    (hfi : ∀ i j : Fin n, fi i = fi j → i = j) :
    (@Finset.image _ _ (Classical.decEq _) (fun i ↦ mkIntPt (fi i)) Finset.univ).card = n :=
  (@Finset.card_image_of_injective (Fin n) (EuclideanSpace ℝ (Fin 2)) (fun i ↦ mkIntPt (fi i))
    (Classical.decEq _) Finset.univ (mkIntPt_injective_of_int fi hfi)).trans (Finset.card_fin n)

/-- A finite planar set realized by an integer table with nonzero determinants on increasing
triples is in general position. -/
theorem isInGeneralPosition_of_intTable {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (fi : Fin n → ℤ × ℤ) (hmem : ∀ x, x ∈ P ↔ ∃ i : Fin n, mkIntPt (fi i) = x)
    (hdet : ∀ i j k : Fin n, i < j → j < k → intOrientDet (fi i) (fi j) (fi k) ≠ 0) :
    IsInGeneralPosition P := by
  rw [isInGeneralPosition_iff_orientDet_ne_zero]
  intro a b c ha hb hc hab hbc hac
  rcases (hmem a).mp ha with ⟨i, rfl⟩
  rcases (hmem b).mp hb with ⟨j, rfl⟩
  rcases (hmem c).mp hc with ⟨k, rfl⟩
  have hlt : ∀ {u v w : Fin n}, u < v → v < w →
      orientDet (mkIntPt (fi u)) (mkIntPt (fi v)) (mkIntPt (fi w)) ≠ 0 :=
    fun {u v w} huv hvw ↦ by rw [orientDet_mkIntPt]; exact_mod_cast hdet u v w huv hvw
  have hij : i ≠ j := fun h ↦ hab (congrArg (fun m ↦ mkIntPt (fi m)) h)
  have hjk : j ≠ k := fun h ↦ hbc (congrArg (fun m ↦ mkIntPt (fi m)) h)
  have hik : i ≠ k := fun h ↦ hac (congrArg (fun m ↦ mkIntPt (fi m)) h)
  rcases lt_or_gt_of_ne hij with hij' | hij' <;>
    rcases lt_or_gt_of_ne hjk with hjk' | hjk' <;>
    rcases lt_or_gt_of_ne hik with hik' | hik'
  · exact hlt hij' hjk'
  · omega
  · rw [orientDet_swap_right]; exact neg_ne_zero.mpr (hlt hik' hjk')
  · rw [orientDet_cycle (mkIntPt (fi k))]; exact hlt hik' hij'
  · rw [orientDet_swap_left]; exact neg_ne_zero.mpr (hlt hij' hik')
  · rw [← orientDet_cycle]; exact hlt hjk' hik'
  · omega
  · rw [orientDet_swap_left, orientDet_cycle (mkIntPt (fi k))]
    exact neg_ne_zero.mpr (hlt hjk' hij')

/-- A finite planar set of size `n ≥ 3` realized by an injective integer table with strictly
positive determinants on increasing triples is in convex position. -/
theorem isInConvexPosition_of_intTable {n : ℕ} (hn3 : 3 ≤ n)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (fi : Fin n → ℤ × ℤ)
    (hfi : ∀ i j : Fin n, fi i = fi j → i = j)
    (hmem : ∀ x, x ∈ P ↔ ∃ i : Fin n, mkIntPt (fi i) = x)
    (hpos : ∀ i j k : Fin n, i < j → j < k → 0 < intOrientDet (fi i) (fi j) (fi k)) :
    IsInConvexPosition P := by
  let q := finEquivOfMem (fun i ↦ mkIntPt (fi i)) (mkIntPt_injective_of_int fi hfi) hmem
  refine isInConvexPosition_of_forall_orientDet_pos hn3 q fun i j k hij hjk ↦ ?_
  simp only [q, finEquivOfMem_val, orientDet_mkIntPt]
  exact_mod_cast hpos i j k hij hjk

/-- If `reps : Fin k → α` meets every equivalence class of `s` and its elements are pairwise
inequivalent, then `Nat.card (Quotient s) = k`. -/
theorem natCard_quotient_eq_of_reps {α : Type*} (s : Setoid α)
    {k : ℕ} (reps : Fin k → α)
    (hsurj : ∀ x : α, ∃ i : Fin k, s.r x (reps i))
    (hpair : Pairwise fun i j : Fin k ↦ ¬ s.r (reps i) (reps j)) :
    Nat.card (Quotient s) = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ Quotient.mk s (reps i)) :=
    ⟨fun i j hij ↦ by_contra fun hne ↦ hpair hne (Quotient.exact hij),
     Quotient.ind fun x ↦
       let ⟨i, hi⟩ := hsurj x
       ⟨i, (Quotient.sound hi).symm⟩⟩
  simpa [Nat.card_fin] using (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

/-- Any strictly increasing triple in `radialOrderEquiv` has nonzero orientation determinant. -/
theorem orientDet_radial_ne_zero_of_lt {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    orientDet (radialOrderEquiv hP hn hn3 i)
      (radialOrderEquiv hP hn hn3 j) (radialOrderEquiv hP hn hn3 k) ≠ 0 := by
  let p := radialOrderEquiv hP hn hn3
  have hne : ∀ {u v : Fin n}, u < v → (p u).1 ≠ (p v).1 :=
    fun huv h ↦ huv.ne (p.injective (Subtype.ext h))
  exact isInGeneralPosition_iff_orientDet_ne_zero.mp hP
    (p i).2 (p j).2 (p k).2 (hne hij) (hne hjk) (hne (hij.trans hjk))

end ChirotopeHelpers

/-! ### 2. Exact Order-Type Classifications and Counts for `n = 2` and `n = 3` -/

section CardTwoAndThree

/-- Coordinates `(0, 0), (1, 0)` of a canonical `2`-point set. -/
def unitPairInt : Fin 2 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)

/-- Explicit integer-coordinate vertices `(0, 0), (1, 0)` of a canonical `2`-point set. -/
def unitPairPt (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((unitPairInt i).1 : ℝ) ((unitPairInt i).2 : ℝ)

/-- Canonical `2`-element planar point set `{(0, 0), (1, 0)}`. -/
noncomputable def unitPairPointSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image unitPairPt

/-- Definitional unfolding of `unitPairPointSet`. -/
theorem unitPairPointSet_def :
    unitPairPointSet =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2)); Finset.univ.image unitPairPt) := rfl

@[simp, grind =]
theorem mem_unitPairPointSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitPairPointSet ↔ ∃ i : Fin 2, unitPairPt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) unitPairPt Finset.univ ↔ _
  simp

@[simp]
theorem card_unitPairPointSet : unitPairPointSet.card = 2 :=
  card_image_fin_of_int unitPairInt (by decide)

/-- Every finite planar point set of cardinality at most `2` is vacuously in general position. -/
theorem isInGeneralPosition_of_card_le_two {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : P.card ≤ 2) : IsInGeneralPosition P := by
  classical
  rw [isInGeneralPosition_iff_not_collinear]
  intro a b c ha hb hc hab hbc hac _
  have hsub : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton] at hle
  omega

/-- The canonical `2`-point set `unitPairPointSet` is in general position. -/
theorem isInGeneralPosition_unitPairPointSet : IsInGeneralPosition unitPairPointSet :=
  isInGeneralPosition_of_card_le_two card_unitPairPointSet.le

/-- Any two finite planar point sets of equal cardinality at most `2` have the same oriented
order type. -/
theorem sameOrientedOrderType_of_card_le_two {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : P.card = Q.card) (hle : P.card ≤ 2) :
    SameOrientedOrderType P Q := by
  let eP : Fin P.card ≃ ↥P := Fintype.equivOfCardEq (by simp)
  let eQ : Fin P.card ≃ ↥Q := Fintype.equivOfCardEq (by simp [hcard])
  exact sameOrientedOrderType_of_strictMono_orient eP eQ (fun _ _ _ hij hjk ↦ by omega)

/-- There is exactly `1` oriented planar order type on `2` points in general position in `ℝ²`. -/
theorem numOrientedOrderTypes_two : numOrientedOrderTypes 2 = 1 := by
  rw [numOrientedOrderTypes_def]
  exact natCard_quotient_eq_of_reps (orientedOrderTypeCardSetoid 2)
    (fun _ : Fin 1 ↦ ⟨unitPairPointSet, isInGeneralPosition_unitPairPointSet,
      card_unitPairPointSet⟩)
    (fun x ↦ ⟨0, sameOrientedOrderType_of_card_le_two
      (x.2.2.trans card_unitPairPointSet.symm) x.2.2.le⟩)
    (fun i j hne ↦ False.elim (hne (Subsingleton.elim i j)))

/-- There is exactly `1` unoriented planar order type on `2` points in general position in `ℝ²`
(`#ot(2) = 1`). -/
theorem numOrderTypes_two : numOrderTypes 2 = 1 := by
  rw [numOrderTypes_def]
  exact natCard_quotient_eq_of_reps (orderTypeCardSetoid 2)
    (fun _ : Fin 1 ↦ ⟨unitPairPointSet, isInGeneralPosition_unitPairPointSet,
      card_unitPairPointSet⟩)
    (fun x ↦ ⟨0, (sameOrientedOrderType_of_card_le_two
      (x.2.2.trans card_unitPairPointSet.symm) x.2.2.le).sameOrderType⟩)
    (fun i j hne ↦ False.elim (hne (Subsingleton.elim i j)))

/-- Coordinates `(0, 0), (1, 0), (0, 1)` of a canonical triangle. -/
def triangleInt : Fin 3 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1)

/-- Explicit integer-coordinate vertices `(0, 0), (1, 0), (0, 1)` of a canonical triangle. -/
def trianglePt (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((triangleInt i).1 : ℝ) ((triangleInt i).2 : ℝ)

/-- Canonical `3`-element planar point set `{(0, 0), (1, 0), (0, 1)}` in general position. -/
noncomputable def trianglePointSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image trianglePt

/-- Definitional unfolding of `trianglePointSet`. -/
theorem trianglePointSet_def :
    trianglePointSet =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2)); Finset.univ.image trianglePt) := rfl

@[simp, grind =]
theorem mem_trianglePointSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ trianglePointSet ↔ ∃ i : Fin 3, trianglePt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) trianglePt Finset.univ ↔ _
  simp

@[simp]
theorem card_trianglePointSet : trianglePointSet.card = 3 :=
  card_image_fin_of_int triangleInt (by decide)

/-- The canonical `3`-point set `trianglePointSet` is in general position. -/
theorem isInGeneralPosition_trianglePointSet : IsInGeneralPosition trianglePointSet :=
  isInGeneralPosition_of_intTable triangleInt (fun _ ↦ mem_trianglePointSet_iff) (by decide)

/-- Every `3`-point planar set in general position is in convex position. -/
theorem isInConvexPosition_of_card_eq_three {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : P.card = 3) : IsInConvexPosition P :=
  (isInConvexPosition_iff_consecutive_orientDet_radial_pos hP hcard le_rfl).mpr
    (fun _ hi h1 ↦ by omega)

/-- Any two `3`-point planar sets in general position have the same oriented order type. -/
theorem sameOrientedOrderType_of_card_eq_three {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q)
    (hPcard : P.card = 3) (hQcard : Q.card = 3) :
    SameOrientedOrderType P Q :=
  sameOrientedOrderType_of_isInConvexPosition hP hQ
    (isInConvexPosition_of_card_eq_three hP hPcard)
    (isInConvexPosition_of_card_eq_three hQ hQcard)
    (hPcard.trans hQcard.symm)

/-- There is exactly `1` oriented planar order type on `3` points in general position in `ℝ²`. -/
theorem numOrientedOrderTypes_three : numOrientedOrderTypes 3 = 1 := by
  rw [numOrientedOrderTypes_def]
  exact natCard_quotient_eq_of_reps (orientedOrderTypeCardSetoid 3)
    (fun _ : Fin 1 ↦ ⟨trianglePointSet, isInGeneralPosition_trianglePointSet,
      card_trianglePointSet⟩)
    (fun x ↦ ⟨0, sameOrientedOrderType_of_card_eq_three x.2.1
      isInGeneralPosition_trianglePointSet x.2.2 card_trianglePointSet⟩)
    (fun i j hne ↦ False.elim (hne (Subsingleton.elim i j)))

/-- There is exactly `1` unoriented planar order type on `3` points in general position in `ℝ²`
(`#ot(3) = 1`). -/
theorem numOrderTypes_three : numOrderTypes 3 = 1 := by
  rw [numOrderTypes_def]
  exact natCard_quotient_eq_of_reps (orderTypeCardSetoid 3)
    (fun _ : Fin 1 ↦ ⟨trianglePointSet, isInGeneralPosition_trianglePointSet,
      card_trianglePointSet⟩)
    (fun x ↦ ⟨0, (sameOrientedOrderType_of_card_eq_three x.2.1
      isInGeneralPosition_trianglePointSet x.2.2 card_trianglePointSet).sameOrderType⟩)
    (fun i j hne ↦ False.elim (hne (Subsingleton.elim i j)))

end CardTwoAndThree

/-! ### 3. Exact Order-Type Classification and Count for `n = 4` -/

section CardFour

/-- Coordinates `(0, 0), (2, 0), (2, 2), (0, 2)` of a convex quadrilateral. -/
def convexQuadInt : Fin 4 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (2, 2) | 3 => (0, 2)

/-- Coordinates `(0, 0), (4, 0), (1, 1), (0, 4)` of a non-convex `4`-point set. -/
def interiorQuadInt : Fin 4 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (4, 0) | 2 => (1, 1) | 3 => (0, 4)

/-- Explicit integer-coordinate vertices `(0, 0), (2, 0), (2, 2), (0, 2)` of a convex
quadrilateral. -/
def convexQuadPt (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((convexQuadInt i).1 : ℝ) ((convexQuadInt i).2 : ℝ)

/-- Explicit integer-coordinate vertices `(0, 0), (4, 0), (1, 1), (0, 4)` of a non-convex
`4`-point configuration in general position. -/
def interiorQuadPt (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((interiorQuadInt i).1 : ℝ) ((interiorQuadInt i).2 : ℝ)

/-- Canonical `4`-point set in convex and general position. -/
noncomputable def convexQuadSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image convexQuadPt

/-- Definitional unfolding of `convexQuadSet`. -/
theorem convexQuadSet_def :
    convexQuadSet =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2)); Finset.univ.image convexQuadPt) := rfl

@[simp, grind =]
theorem mem_convexQuadSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ convexQuadSet ↔ ∃ i : Fin 4, convexQuadPt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) convexQuadPt Finset.univ ↔ _
  simp

@[simp]
theorem card_convexQuadSet : convexQuadSet.card = 4 :=
  card_image_fin_of_int convexQuadInt (by decide)

/-- The canonical convex quadrilateral `convexQuadSet` is in general position. -/
theorem isInGeneralPosition_convexQuadSet : IsInGeneralPosition convexQuadSet :=
  isInGeneralPosition_of_intTable convexQuadInt (fun _ ↦ mem_convexQuadSet_iff) (by decide)

/-- The canonical `4`-point set `convexQuadSet` is in convex position. -/
theorem isInConvexPosition_convexQuadSet : IsInConvexPosition convexQuadSet :=
  isInConvexPosition_of_intTable (by omega : 3 ≤ 4) convexQuadInt (by decide)
    (fun _ ↦ mem_convexQuadSet_iff) (by decide)

/-- Canonical non-convex `4`-point set in general position (`3` hull vertices with `1` interior
point). -/
noncomputable def interiorQuadSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image interiorQuadPt

/-- Definitional unfolding of `interiorQuadSet`. -/
theorem interiorQuadSet_def :
    interiorQuadSet =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2)); Finset.univ.image interiorQuadPt) :=
  rfl

@[simp, grind =]
theorem mem_interiorQuadSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interiorQuadSet ↔ ∃ i : Fin 4, interiorQuadPt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) interiorQuadPt Finset.univ ↔ _
  simp

@[simp]
theorem card_interiorQuadSet : interiorQuadSet.card = 4 :=
  card_image_fin_of_int interiorQuadInt (by decide)

/-- The canonical non-convex `4`-point set `interiorQuadSet` is in general position. -/
theorem isInGeneralPosition_interiorQuadSet : IsInGeneralPosition interiorQuadSet :=
  isInGeneralPosition_of_intTable interiorQuadInt (fun _ ↦ mem_interiorQuadSet_iff) (by decide)

/-- The `4`-point set `interiorQuadSet` is not in convex position because `(1, 1)` lies in the
convex hull of `{(0, 0), (4, 0), (0, 4)}`. -/
theorem not_isInConvexPosition_interiorQuadSet : ¬ IsInConvexPosition interiorQuadSet := by
  intro hconv
  have hinj := mkIntPt_injective_of_int interiorQuadInt (by decide)
  have hnot := convexIndependent_set_iff_notMem_convexHull_sdiff.mp hconv
    (interiorQuadPt 2) (mem_interiorQuadSet_iff.mpr ⟨2, rfl⟩)
  refine hnot ?_
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (interiorQuadSet : Set (EuclideanSpace ℝ (Fin 2))) \ {interiorQuadPt 2}
  have hmemS : ∀ i : Fin 4, i ≠ 2 → interiorQuadPt i ∈ convexHull ℝ S := fun i hi ↦
    subset_convexHull ℝ S
      ⟨mem_interiorQuadSet_iff.mpr ⟨i, rfl⟩, fun h ↦ hi (hinj (Set.mem_singleton_iff.mp h))⟩
  have hmid : mkPlanePoint 2 2 ∈ convexHull ℝ S := by
    have hcomb := (convex_convexHull ℝ S) (hmemS 1 (by decide)) (hmemS 3 (by decide))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    suffices heq : (1 / 2 : ℝ) • interiorQuadPt 1 + (1 / 2 : ℝ) • interiorQuadPt 3 =
        mkPlanePoint 2 2 by rwa [heq] at hcomb
    refine planePoint_ext ?_ ?_ <;>
      (simp only [interiorQuadPt, interiorQuadInt, PiLp.add_apply, PiLp.smul_apply,
         smul_eq_mul, mkPlanePoint_apply_zero, mkPlanePoint_apply_one];
       norm_num)
  have hcomb := (convex_convexHull ℝ S) (hmemS 0 (by decide)) hmid
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  suffices heq : (1 / 2 : ℝ) • interiorQuadPt 0 + (1 / 2 : ℝ) • mkPlanePoint 2 2 =
      interiorQuadPt 2 by rwa [heq] at hcomb
  refine planePoint_ext ?_ ?_ <;>
    (simp only [interiorQuadPt, interiorQuadInt, PiLp.add_apply, PiLp.smul_apply,
       smul_eq_mul, mkPlanePoint_apply_zero, mkPlanePoint_apply_one];
     norm_num)

/-- The two `4`-point configurations `convexQuadSet` and `interiorQuadSet` do not have the same
unoriented order type. -/
theorem not_sameOrderType_convexQuadSet_interiorQuadSet :
    ¬ SameOrderType convexQuadSet interiorQuadSet :=
  fun h ↦ not_isInConvexPosition_interiorQuadSet
    ((h.isInConvexPosition_iff isInGeneralPosition_convexQuadSet
      isInGeneralPosition_interiorQuadSet).mp isInConvexPosition_convexQuadSet)

private def radial4Sign (s123 : SignType) (i j k : Fin 4) : SignType :=
  if i = 0 then 1
  else if i = 1 ∧ j = 2 ∧ k = 3 then s123
  else 0

private lemma sameOrientedOrderType_of_radial4
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (p : Fin 4 ≃ ↥P)
    (fi : Fin 4 → ℤ × ℤ) (hfi : ∀ i j : Fin 4, fi i = fi j → i = j)
    (hmem : ∀ x, x ∈ Q ↔ ∃ i : Fin 4, mkIntPt (fi i) = x)
    (h0 : ∀ ⦃i j : Fin 4⦄, (0 : Fin 4) < i → i < j → 0 < orientDet (p 0).1 (p i).1 (p j).1)
    {s123 : SignType} (h123 : tripleOrientation (p 1).1 (p 2).1 (p 3).1 = s123)
    (hmatch : ∀ i j k : Fin 4, i < j → j < k →
      radial4Sign s123 i j k = intOrientSignType (fi i) (fi j) (fi k)) :
    SameOrientedOrderType P Q := by
  let q := finEquivOfMem (fun i ↦ mkIntPt (fi i)) (mkIntPt_injective_of_int fi hfi) hmem
  refine sameOrientedOrderType_of_strictMono_orient p q fun i j k hij hjk ↦ ?_
  simp only [q, finEquivOfMem_val, tripleOrientation_mkIntPt, ← hmatch i j k hij hjk]
  have h012 := tripleOrientation_eq_one_iff.mpr (h0 (i := 1) (j := 2) (by decide) (by decide))
  have h013 := tripleOrientation_eq_one_iff.mpr (h0 (i := 1) (j := 3) (by decide) (by decide))
  have h023 := tripleOrientation_eq_one_iff.mpr (h0 (i := 2) (j := 3) (by decide) (by decide))
  revert hij hjk
  fin_cases i <;> fin_cases j <;> intro hij <;> (try exact absurd hij (by decide)) <;>
    fin_cases k <;> intro hjk <;> (try exact absurd hjk (by decide)) <;>
    dsimp only [radial4Sign]
  · exact h012
  · exact h013
  · exact h023
  · exact h123

/-- Every `4`-point planar set in general position has the same oriented order type as either
`convexQuadSet` or `interiorQuadSet`. -/
theorem sameOrientedOrderType_card_eq_four {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hcard : P.card = 4) :
    SameOrientedOrderType P convexQuadSet ∨ SameOrientedOrderType P interiorQuadSet := by
  let p := radialOrderEquiv hP hcard (by omega : 3 ≤ 4)
  have h0 : ∀ ⦃i j : Fin 4⦄, (0 : Fin 4) < i → i < j → 0 < orientDet (p 0).1 (p i).1 (p j).1 :=
    orientDet_radialOrderEquiv_zero_pos hP hcard (by omega)
  have h123_ne : orientDet (p 1).1 (p 2).1 (p 3).1 ≠ 0 :=
    orientDet_radial_ne_zero_of_lt hP hcard (by omega) (by decide) (by decide)
  rcases lt_or_gt_of_ne h123_ne with hneg | hpos
  · exact Or.inr (sameOrientedOrderType_of_radial4 p interiorQuadInt (by decide)
      (fun _ ↦ mem_interiorQuadSet_iff) h0 (tripleOrientation_eq_neg_one_iff.mpr hneg) (by decide))
  · exact Or.inl (sameOrientedOrderType_of_radial4 p convexQuadInt (by decide)
      (fun _ ↦ mem_convexQuadSet_iff) h0 (tripleOrientation_eq_one_iff.mpr hpos) (by decide))

private noncomputable def repsFour : Fin 2 → GeneralPositionCardSet 4
  | 0 => ⟨convexQuadSet, isInGeneralPosition_convexQuadSet, card_convexQuadSet⟩
  | 1 => ⟨interiorQuadSet, isInGeneralPosition_interiorQuadSet, card_interiorQuadSet⟩

private lemma repsFour_pairwise_not_sameOrderType :
    Pairwise fun i j : Fin 2 ↦ ¬ SameOrderType (repsFour i).1 (repsFour j).1 := by
  intro i j hne hrel
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · exact not_sameOrderType_convexQuadSet_interiorQuadSet hrel
  · exact not_sameOrderType_convexQuadSet_interiorQuadSet hrel.symm
  · exact hne rfl

/-- There are exactly `2` oriented planar order types on `4` points in general position in `ℝ²`. -/
theorem numOrientedOrderTypes_four : numOrientedOrderTypes 4 = 2 := by
  rw [numOrientedOrderTypes_def]
  refine natCard_quotient_eq_of_reps (orientedOrderTypeCardSetoid 4) repsFour
    (fun x ↦ ?_) (fun i j hne h ↦ repsFour_pairwise_not_sameOrderType hne h.sameOrderType)
  rcases sameOrientedOrderType_card_eq_four x.2.1 x.2.2 with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

/-- There are exactly `2` unoriented planar order types on `4` points in general position in `ℝ²`
(`#ot(4) = 2`). -/
theorem numOrderTypes_four : numOrderTypes 4 = 2 := by
  rw [numOrderTypes_def]
  refine natCard_quotient_eq_of_reps (orderTypeCardSetoid 4) repsFour
    (fun x ↦ ?_) repsFour_pairwise_not_sameOrderType
  rcases sameOrientedOrderType_card_eq_four x.2.1 x.2.2 with h0 | h1
  · exact ⟨0, h0.sameOrderType⟩
  · exact ⟨1, h1.sameOrderType⟩

end CardFour

end Papers.arxiv_2303_16700
