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

public import Papers.arxiv_2303_16700.ConvexOrderType

/-!
# Planar Order-Type Quotients, Lifted Invariants, and Universal Finiteness

For finite planar point sets $P \subset \mathbb{R}^2$ in general position, this module constructs
the quotient types of unoriented (`SameOrderType`) and oriented (`SameOrientedOrderType`)
planar order types—both at fixed cardinality $n$ and across all $n \geq 2$—lifts cardinality and
spanning-cycle existence (`HasSpanningCycle`) to the quotients, and proves universal finiteness of
every fixed-cardinality quotient via chirotope injection, adapted from Section 1 of J. Leaños,
Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of segments in $\mathbb{R}^2$ are
almost all hamiltonian* (`arXiv:2303.16700v1`).

## Main declarations

- **General-position carriers and order-type setoids / quotients**:
  - `GeneralPositionCardSet`, `GeneralPositionPointSet`.
  - `orderTypeCardSetoid`, `orientedOrderTypeCardSetoid`, `PlanarOrderTypeCard`,
    `PlanarOrientedOrderTypeCard`, `PlanarOrientedOrderTypeCard.toOrderTypeCard`.
  - `orderTypeSetoid`, `orientedOrderTypeSetoid`, `PlanarOrderType`, `PlanarOrientedOrderType`.
- **Lifted cardinality and spanning-cycle invariants**:
  - `PlanarOrderType.card`, `PlanarOrderType.two_le_card`, `PlanarOrderType.HasSpanningCycle`,
    `PlanarOrientedOrderType.card`, `PlanarOrientedOrderType.two_le_card`,
    `PlanarOrientedOrderType.HasSpanningCycle`, `PlanarOrientedOrderType.toOrderType`.
- **Cardinality fibers, universal finiteness, and order-type counts**:
  - `planarOrderTypeCardEquivFiber`, `planarOrientedOrderTypeCardEquivFiber`.
  - `instFinitePlanarOrientedOrderTypeCard`, `instFinitePlanarOrderTypeCard`.
  - `numOrderTypes`, `numOrientedOrderTypes`.

## Source correspondence

- Section 1 (`Hamiltonicity.tex`, lines 263–271): equivalence relation $\sim$ of planar order
  types, quotient types `PlanarOrderTypeCard`, `PlanarOrientedOrderTypeCard`, `PlanarOrderType`,
  `PlanarOrientedOrderType`, lifted spanning-cycle invariants, and counts `numOrderTypes`,
  `numOrientedOrderTypes`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Planar Order-Type Quotients, Lifted Invariants, and Universal Finiteness -/

section OrderTypeQuotients

/-- Carrier of finite planar point sets in general position of fixed cardinality `n`. -/
def GeneralPositionCardSet (n : ℕ) : Type :=
  {P : Finset (EuclideanSpace ℝ (Fin 2)) // IsInGeneralPosition P ∧ P.card = n}

/-- Carrier of finite planar point sets in general position of cardinality at least `2`. -/
def GeneralPositionPointSet : Type :=
  {P : Finset (EuclideanSpace ℝ (Fin 2)) // IsInGeneralPosition P ∧ 2 ≤ P.card}

/-- Equivalence relation `SameOrderType` on `GeneralPositionCardSet n`. -/
def orderTypeCardSetoid (n : ℕ) : Setoid (GeneralPositionCardSet n) where
  r P Q := SameOrderType P.1 Q.1
  iseqv := ⟨fun P ↦ SameOrderType.refl P.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
theorem orderTypeCardSetoid_rel {n : ℕ} (P Q : GeneralPositionCardSet n) :
    (orderTypeCardSetoid n).r P Q ↔ SameOrderType P.1 Q.1 := Iff.rfl

/-- Equivalence relation `SameOrientedOrderType` on `GeneralPositionCardSet n`. -/
def orientedOrderTypeCardSetoid (n : ℕ) : Setoid (GeneralPositionCardSet n) where
  r P Q := SameOrientedOrderType P.1 Q.1
  iseqv :=
    ⟨fun P ↦ SameOrientedOrderType.refl P.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
theorem orientedOrderTypeCardSetoid_rel {n : ℕ} (P Q : GeneralPositionCardSet n) :
    (orientedOrderTypeCardSetoid n).r P Q ↔ SameOrientedOrderType P.1 Q.1 := Iff.rfl

/-- Quotient type of unoriented planar order types on `n` points in general position in `ℝ²`. -/
def PlanarOrderTypeCard (n : ℕ) : Type :=
  Quotient (orderTypeCardSetoid n)

/-- Quotient type of oriented planar order types on `n` points in general position in `ℝ²`. -/
def PlanarOrientedOrderTypeCard (n : ℕ) : Type :=
  Quotient (orientedOrderTypeCardSetoid n)

/-- Canonical forgetful projection from oriented to unoriented planar order types of cardinality
`n`. -/
def PlanarOrientedOrderTypeCard.toOrderTypeCard (n : ℕ) :
    PlanarOrientedOrderTypeCard n → PlanarOrderTypeCard n :=
  Quotient.lift (fun P ↦ Quotient.mk (orderTypeCardSetoid n) P)
    (fun _ _ h ↦ Quotient.sound h.sameOrderType)

@[simp, grind =]
theorem PlanarOrientedOrderTypeCard.toOrderTypeCard_mk {n : ℕ} (P : GeneralPositionCardSet n) :
    PlanarOrientedOrderTypeCard.toOrderTypeCard n
      (Quotient.mk (orientedOrderTypeCardSetoid n) P) =
      Quotient.mk (orderTypeCardSetoid n) P := rfl

/-- The forgetful map from oriented to unoriented `n`-point order types is surjective. -/
theorem PlanarOrientedOrderTypeCard.toOrderTypeCard_surjective (n : ℕ) :
    Function.Surjective (PlanarOrientedOrderTypeCard.toOrderTypeCard n) :=
  Quotient.ind fun P ↦ ⟨Quotient.mk (orientedOrderTypeCardSetoid n) P, rfl⟩

/-- Equivalence relation `SameOrderType` on `GeneralPositionPointSet` (`|P| ≥ 2`). -/
def orderTypeSetoid : Setoid GeneralPositionPointSet where
  r P Q := SameOrderType P.1 Q.1
  iseqv := ⟨fun P ↦ SameOrderType.refl P.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
theorem orderTypeSetoid_rel (P Q : GeneralPositionPointSet) :
    orderTypeSetoid.r P Q ↔ SameOrderType P.1 Q.1 := Iff.rfl

/-- Equivalence relation `SameOrientedOrderType` on `GeneralPositionPointSet` (`|P| ≥ 2`). -/
def orientedOrderTypeSetoid : Setoid GeneralPositionPointSet where
  r P Q := SameOrientedOrderType P.1 Q.1
  iseqv :=
    ⟨fun P ↦ SameOrientedOrderType.refl P.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
theorem orientedOrderTypeSetoid_rel (P Q : GeneralPositionPointSet) :
    orientedOrderTypeSetoid.r P Q ↔ SameOrientedOrderType P.1 Q.1 := Iff.rfl

/-- Quotient type of unoriented planar order types on `n ≥ 2` points in general position in `ℝ²`. -/
def PlanarOrderType : Type :=
  Quotient orderTypeSetoid

/-- Quotient type of oriented planar order types on `n ≥ 2` points in general position in `ℝ²`. -/
def PlanarOrientedOrderType : Type :=
  Quotient orientedOrderTypeSetoid

/-- Number of points of an unoriented planar order type. -/
def PlanarOrderType.card : PlanarOrderType → ℕ :=
  Quotient.lift (fun P : GeneralPositionPointSet ↦ P.1.card)
    (fun _ _ h ↦ h.card_eq)

@[simp, grind =]
theorem PlanarOrderType.card_mk (P : GeneralPositionPointSet) :
    PlanarOrderType.card (Quotient.mk orderTypeSetoid P) = P.1.card := rfl

/-- Every `PlanarOrderType` has cardinality at least `2`. -/
theorem PlanarOrderType.two_le_card (ot : PlanarOrderType) : 2 ≤ ot.card := by
  induction ot using Quotient.ind with
  | _ P => exact P.2.2

/-- Well-defined spanning-cycle predicate on `PlanarOrderType`, lifted from
`HasSpanningCycle (segmentDisjointnessGraph P.1)` via `SameOrderType.hasSpanningCycle_iff`. -/
def PlanarOrderType.HasSpanningCycle : PlanarOrderType → Prop :=
  Quotient.lift
    (fun P : GeneralPositionPointSet ↦
      arxiv_2303_16700.HasSpanningCycle (segmentDisjointnessGraph P.1))
    (fun P Q h ↦ propext (h.hasSpanningCycle_iff P.2.1 Q.2.1))

@[simp, grind =]
theorem PlanarOrderType.hasSpanningCycle_mk (P : GeneralPositionPointSet) :
    PlanarOrderType.HasSpanningCycle (Quotient.mk orderTypeSetoid P) ↔
      arxiv_2303_16700.HasSpanningCycle (segmentDisjointnessGraph P.1) := Iff.rfl

/-- Number of points of an oriented planar order type. -/
def PlanarOrientedOrderType.card : PlanarOrientedOrderType → ℕ :=
  Quotient.lift (fun P : GeneralPositionPointSet ↦ P.1.card)
    (fun _ _ h ↦ h.card_eq)

@[simp, grind =]
theorem PlanarOrientedOrderType.card_mk (P : GeneralPositionPointSet) :
    PlanarOrientedOrderType.card (Quotient.mk orientedOrderTypeSetoid P) = P.1.card := rfl

/-- Every `PlanarOrientedOrderType` has cardinality at least `2`. -/
theorem PlanarOrientedOrderType.two_le_card (ot : PlanarOrientedOrderType) : 2 ≤ ot.card := by
  induction ot using Quotient.ind with
  | _ P => exact P.2.2

/-- Well-defined spanning-cycle predicate on `PlanarOrientedOrderType`, lifted from
`HasSpanningCycle (segmentDisjointnessGraph P.1)` via
`SameOrientedOrderType.hasSpanningCycle_iff`. -/
def PlanarOrientedOrderType.HasSpanningCycle : PlanarOrientedOrderType → Prop :=
  Quotient.lift
    (fun P : GeneralPositionPointSet ↦
      arxiv_2303_16700.HasSpanningCycle (segmentDisjointnessGraph P.1))
    (fun P Q h ↦ propext (h.hasSpanningCycle_iff P.2.1 Q.2.1))

@[simp, grind =]
theorem PlanarOrientedOrderType.hasSpanningCycle_mk (P : GeneralPositionPointSet) :
    PlanarOrientedOrderType.HasSpanningCycle (Quotient.mk orientedOrderTypeSetoid P) ↔
      arxiv_2303_16700.HasSpanningCycle (segmentDisjointnessGraph P.1) := Iff.rfl

/-- Canonical forgetful projection from `PlanarOrientedOrderType` to `PlanarOrderType`. -/
def PlanarOrientedOrderType.toOrderType : PlanarOrientedOrderType → PlanarOrderType :=
  Quotient.lift (fun P ↦ Quotient.mk orderTypeSetoid P)
    (fun _ _ h ↦ Quotient.sound h.sameOrderType)

@[simp, grind =]
theorem PlanarOrientedOrderType.toOrderType_mk (P : GeneralPositionPointSet) :
    PlanarOrientedOrderType.toOrderType (Quotient.mk orientedOrderTypeSetoid P) =
      Quotient.mk orderTypeSetoid P := rfl

/-- The forgetful map `PlanarOrientedOrderType.toOrderType` is surjective. -/
theorem PlanarOrientedOrderType.toOrderType_surjective :
    Function.Surjective PlanarOrientedOrderType.toOrderType :=
  Quotient.ind fun P ↦ ⟨Quotient.mk orientedOrderTypeSetoid P, rfl⟩

@[simp, grind =]
theorem PlanarOrientedOrderType.card_toOrderType (ot : PlanarOrientedOrderType) :
    ot.toOrderType.card = ot.card := by
  induction ot using Quotient.ind with
  | _ P => rfl

@[simp, grind =]
theorem PlanarOrientedOrderType.hasSpanningCycle_toOrderType (ot : PlanarOrientedOrderType) :
    ot.toOrderType.HasSpanningCycle ↔ ot.HasSpanningCycle := by
  induction ot using Quotient.ind with
  | _ P => rfl

/-- Canonical equivalence between the cardinality-`n` fiber `{ot : PlanarOrderType // ot.card = n}`
and `PlanarOrderTypeCard n` for every `2 ≤ n`. -/
noncomputable def planarOrderTypeCardEquivFiber {n : ℕ} (hn : 2 ≤ n) :
    {ot : PlanarOrderType // ot.card = n} ≃ PlanarOrderTypeCard n where
  toFun x :=
    let P := x.1.out
    have hcard : P.1.card = n := by
      have hmk : Quotient.mk orderTypeSetoid P = x.1 := Quotient.out_eq x.1
      rw [← PlanarOrderType.card_mk P, hmk, x.2]
    Quotient.mk (orderTypeCardSetoid n) ⟨P.1, P.2.1, hcard⟩
  invFun y :=
    ⟨Quotient.lift
        (fun Q : GeneralPositionCardSet n ↦
          Quotient.mk orderTypeSetoid ⟨Q.1, Q.2.1, hn.trans_eq Q.2.2.symm⟩)
        (fun _ _ h ↦ Quotient.sound h) y,
     by
       induction y using Quotient.ind with
       | _ Q => exact Q.2.2⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    exact Quotient.out_eq x.1
  right_inv y := by
    induction y using Quotient.ind with
    | _ Q =>
      dsimp only
      let x₀ : PlanarOrderType :=
        Quotient.mk orderTypeSetoid ⟨Q.1, Q.2.1, hn.trans_eq Q.2.2.symm⟩
      have hout : SameOrderType x₀.out.1 Q.1 := Quotient.exact (Quotient.out_eq x₀)
      exact Quotient.sound hout

@[simp]
theorem planarOrderTypeCardEquivFiber_symm_mk {n : ℕ} (hn : 2 ≤ n)
    (Q : GeneralPositionCardSet n) :
    ((planarOrderTypeCardEquivFiber hn).symm (Quotient.mk (orderTypeCardSetoid n) Q)).1 =
      Quotient.mk orderTypeSetoid ⟨Q.1, Q.2.1, hn.trans_eq Q.2.2.symm⟩ := rfl

@[simp]
theorem planarOrderTypeCardEquivFiber_apply_mk {n : ℕ} (hn : 2 ≤ n)
    (P : GeneralPositionPointSet) (hcard : P.1.card = n) :
    planarOrderTypeCardEquivFiber hn ⟨Quotient.mk orderTypeSetoid P, hcard⟩ =
      Quotient.mk (orderTypeCardSetoid n) ⟨P.1, P.2.1, hcard⟩ := by
  apply (planarOrderTypeCardEquivFiber hn).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rfl

/-- Canonical equivalence between the cardinality-`n` fiber
`{ot : PlanarOrientedOrderType // ot.card = n}` and `PlanarOrientedOrderTypeCard n` for `2 ≤ n`. -/
noncomputable def planarOrientedOrderTypeCardEquivFiber {n : ℕ} (hn : 2 ≤ n) :
    {ot : PlanarOrientedOrderType // ot.card = n} ≃ PlanarOrientedOrderTypeCard n where
  toFun x :=
    let P := x.1.out
    have hcard : P.1.card = n := by
      have hmk : Quotient.mk orientedOrderTypeSetoid P = x.1 := Quotient.out_eq x.1
      rw [← PlanarOrientedOrderType.card_mk P, hmk, x.2]
    Quotient.mk (orientedOrderTypeCardSetoid n) ⟨P.1, P.2.1, hcard⟩
  invFun y :=
    ⟨Quotient.lift
        (fun Q : GeneralPositionCardSet n ↦
          Quotient.mk orientedOrderTypeSetoid ⟨Q.1, Q.2.1, hn.trans_eq Q.2.2.symm⟩)
        (fun _ _ h ↦ Quotient.sound h) y,
     by
       induction y using Quotient.ind with
       | _ Q => exact Q.2.2⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    exact Quotient.out_eq x.1
  right_inv y := by
    induction y using Quotient.ind with
    | _ Q =>
      dsimp only
      let x₀ : PlanarOrientedOrderType :=
        Quotient.mk orientedOrderTypeSetoid ⟨Q.1, Q.2.1, hn.trans_eq Q.2.2.symm⟩
      have hout : SameOrientedOrderType x₀.out.1 Q.1 := Quotient.exact (Quotient.out_eq x₀)
      exact Quotient.sound hout

@[simp]
theorem planarOrientedOrderTypeCardEquivFiber_symm_mk {n : ℕ} (hn : 2 ≤ n)
    (Q : GeneralPositionCardSet n) :
    ((planarOrientedOrderTypeCardEquivFiber hn).symm
      (Quotient.mk (orientedOrderTypeCardSetoid n) Q)).1 =
      Quotient.mk orientedOrderTypeSetoid ⟨Q.1, Q.2.1, hn.trans_eq Q.2.2.symm⟩ := rfl

@[simp]
theorem planarOrientedOrderTypeCardEquivFiber_apply_mk {n : ℕ} (hn : 2 ≤ n)
    (P : GeneralPositionPointSet) (hcard : P.1.card = n) :
    planarOrientedOrderTypeCardEquivFiber hn ⟨Quotient.mk orientedOrderTypeSetoid P, hcard⟩ =
      Quotient.mk (orientedOrderTypeCardSetoid n) ⟨P.1, P.2.1, hcard⟩ := by
  apply (planarOrientedOrderTypeCardEquivFiber hn).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rfl

private noncomputable def repIndexEquiv {n : ℕ} (P : GeneralPositionCardSet n) : Fin n ≃ ↥P.1 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, P.2.2])

private noncomputable def orientedOrderTypeChirotope {n : ℕ}
    (x : PlanarOrientedOrderTypeCard n) : Fin n → Fin n → Fin n → SignType :=
  let e := repIndexEquiv x.out
  fun i j k ↦ tripleOrientation (e i).1 (e j).1 (e k).1

/-- For every `n : ℕ`, there are only finitely many oriented planar order types on `n` points in
general position in `ℝ²`. -/
instance instFinitePlanarOrientedOrderTypeCard (n : ℕ) :
    Finite (PlanarOrientedOrderTypeCard n) := by
  refine Finite.of_injective (orientedOrderTypeChirotope (n := n)) fun x y hxy ↦ ?_
  let e₁ := repIndexEquiv x.out
  let e₂ := repIndexEquiv y.out
  have hrel : SameOrientedOrderType x.out.1 y.out.1 := by
    refine ⟨e₁.symm.trans e₂, fun a b c ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e₁.surjective a
    obtain ⟨j, rfl⟩ := e₁.surjective b
    obtain ⟨k, rfl⟩ := e₁.surjective c
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact congrFun (congrFun (congrFun hxy i) j) k
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Quotient.sound hrel

/-- For every `n : ℕ`, there are only finitely many unoriented planar order types on `n` points in
general position in `ℝ²`. -/
instance instFinitePlanarOrderTypeCard (n : ℕ) : Finite (PlanarOrderTypeCard n) :=
  Finite.of_surjective (PlanarOrientedOrderTypeCard.toOrderTypeCard n)
    (PlanarOrientedOrderTypeCard.toOrderTypeCard_surjective n)

/-- Number `#ot(n)` of unoriented planar order types on `n` points in general position in `ℝ²`. -/
noncomputable def numOrderTypes (n : ℕ) : ℕ :=
  Nat.card (PlanarOrderTypeCard n)

/-- Definitional unfolding of `numOrderTypes`. -/
theorem numOrderTypes_def (n : ℕ) : numOrderTypes n = Nat.card (PlanarOrderTypeCard n) := rfl

/-- Number of oriented planar order types on `n` points in general position in `ℝ²`. -/
noncomputable def numOrientedOrderTypes (n : ℕ) : ℕ :=
  Nat.card (PlanarOrientedOrderTypeCard n)

/-- Definitional unfolding of `numOrientedOrderTypes`. -/
theorem numOrientedOrderTypes_def (n : ℕ) :
    numOrientedOrderTypes n = Nat.card (PlanarOrientedOrderTypeCard n) := rfl

end OrderTypeQuotients

end Papers.arxiv_2303_16700
