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

public import Papers.arxiv_2303_16700.SegmentGraphs

/-!
# Order-Type Equivalences, Canonical Convex Hexagon, and Decision Trees

Defines oriented and unoriented planar order-type equivalence (`SameOrientedOrderType`,
`SameOrderType`), proves that order-type equivalence preserves the edge disjointness graph $D(P)$
and spanning cycles, defines the canonical convex $6$-point configuration $C_6$ (`convexHexagon`),
and defines the `PlanarSignTree` certificate AST, adapted from Section 1 of J. Leaños, Christophe
Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of segments in $\mathbb{R}^2$ are almost
all hamiltonian* (`arXiv:2303.16700v1`).

## Main declarations

- **Order-type equivalences and induced graph isomorphisms**:
  - `SameOrientedOrderType`, `SameOrderType`,
    `SameOrderType.segmentDisjointnessGraphIso`,
    `SameOrientedOrderType.segmentDisjointnessGraphIso`,
    `SameOrderType.hasSpanningCycle_iff`, `SameOrientedOrderType.hasSpanningCycle_iff`.
- **Canonical convex hexagon $C_6$**:
  - `convexHexagonPt`, `convexHexagon`, `isInGeneralPosition_convexHexagon`,
    `isInConvexPosition_convexHexagon`,
    `sameOrderType_convexHexagon_iff_sameOrientedOrderType`.
- **Orientation-sign decision trees**:
  - `PlanarSignTree`, `PlanarSignTree.nodeCount`, `PlanarSignTree.nodeCount_pos`.

## Source correspondence

- Section 1 (`Hamiltonicity.tex`, lines 251–278): order-type equivalence $P \sim Q$, induced graph
  isomorphism $D(P) \cong D(Q)$, and canonical convex $6$-point configuration $C_6$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. Order-Type Equivalences and Induced Graph Isomorphisms -/

section OrderTypesAndHexagon

/-- Two finite planar point sets `P` and `Q` have the same oriented order type if there exists a
bijection `γ : ↥P ≃ ↥Q` preserving the discrete orientation `tripleOrientation` of every ordered
triple. -/
def SameOrientedOrderType (P Q : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ γ : ↥P ≃ ↥Q, ∀ a b c : ↥P,
    tripleOrientation a.1 b.1 c.1 = tripleOrientation (γ a).1 (γ b).1 (γ c).1

/-- Definitional unfolding of `SameOrientedOrderType`. -/
theorem sameOrientedOrderType_def (P Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    SameOrientedOrderType P Q =
      ∃ γ : ↥P ≃ ↥Q, ∀ a b c : ↥P,
        tripleOrientation a.1 b.1 c.1 = tripleOrientation (γ a).1 (γ b).1 (γ c).1 := rfl

/-- Two finite planar point sets `P` and `Q` have the same (unoriented) order type if there exists a
bijection `γ : ↥P ≃ ↥Q` that either preserves or uniformly reverses the orientation of every ordered
triple. -/
def SameOrderType (P Q : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ γ : ↥P ≃ ↥Q,
    (∀ a b c : ↥P, tripleOrientation a.1 b.1 c.1 = tripleOrientation (γ a).1 (γ b).1 (γ c).1) ∨
    (∀ a b c : ↥P, tripleOrientation a.1 b.1 c.1 = -tripleOrientation (γ a).1 (γ b).1 (γ c).1)

/-- Definitional unfolding of `SameOrderType`. -/
theorem sameOrderType_def (P Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    SameOrderType P Q =
      ∃ γ : ↥P ≃ ↥Q,
        (∀ a b c : ↥P, tripleOrientation a.1 b.1 c.1 = tripleOrientation (γ a).1 (γ b).1 (γ c).1) ∨
        (∀ a b c : ↥P,
          tripleOrientation a.1 b.1 c.1 = -tripleOrientation (γ a).1 (γ b).1 (γ c).1) := rfl

/-- Reflexivity of `SameOrientedOrderType`. -/
@[refl]
theorem SameOrientedOrderType.refl (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    SameOrientedOrderType P P :=
  ⟨Equiv.refl ↥P, fun _ _ _ ↦ rfl⟩

/-- Symmetry of `SameOrientedOrderType`. -/
@[symm]
theorem SameOrientedOrderType.symm {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : SameOrientedOrderType P Q) : SameOrientedOrderType Q P := by
  rcases h with ⟨γ, hγ⟩
  exact ⟨γ.symm, fun a b c ↦ by simpa using (hγ (γ.symm a) (γ.symm b) (γ.symm c)).symm⟩

/-- Transitivity of `SameOrientedOrderType`. -/
@[trans]
theorem SameOrientedOrderType.trans {P Q R : Finset (EuclideanSpace ℝ (Fin 2))}
    (hPQ : SameOrientedOrderType P Q) (hQR : SameOrientedOrderType Q R) :
    SameOrientedOrderType P R := by
  rcases hPQ with ⟨γ₁, h₁⟩
  rcases hQR with ⟨γ₂, h₂⟩
  exact ⟨γ₁.trans γ₂, fun a b c ↦ (h₁ a b c).trans (h₂ (γ₁ a) (γ₁ b) (γ₁ c))⟩

/-- Reflexivity of `SameOrderType`. -/
@[refl]
theorem SameOrderType.refl (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    SameOrderType P P :=
  ⟨Equiv.refl ↥P, Or.inl fun _ _ _ ↦ rfl⟩

/-- Symmetry of `SameOrderType`. -/
@[symm]
theorem SameOrderType.symm {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : SameOrderType P Q) : SameOrderType Q P := by
  rcases h with ⟨γ, hγ | hγ⟩
  · exact ⟨γ.symm, Or.inl fun a b c ↦ by simpa using (hγ (γ.symm a) (γ.symm b) (γ.symm c)).symm⟩
  · refine ⟨γ.symm, Or.inr fun a b c ↦ ?_⟩
    have h1 := hγ (γ.symm a) (γ.symm b) (γ.symm c)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1, neg_neg]

/-- Transitivity of `SameOrderType`. -/
@[trans]
theorem SameOrderType.trans {P Q R : Finset (EuclideanSpace ℝ (Fin 2))}
    (hPQ : SameOrderType P Q) (hQR : SameOrderType Q R) :
    SameOrderType P R := by
  rcases hPQ with ⟨γ₁, h₁ | h₁⟩ <;> rcases hQR with ⟨γ₂, h₂ | h₂⟩
  · exact ⟨γ₁.trans γ₂, Or.inl fun a b c ↦ (h₁ a b c).trans (h₂ (γ₁ a) (γ₁ b) (γ₁ c))⟩
  · exact ⟨γ₁.trans γ₂, Or.inr fun a b c ↦ (h₁ a b c).trans (h₂ (γ₁ a) (γ₁ b) (γ₁ c))⟩
  · exact ⟨γ₁.trans γ₂, Or.inr fun a b c ↦ by rw [h₁ a b c, h₂ (γ₁ a) (γ₁ b) (γ₁ c)]; rfl⟩
  · exact ⟨γ₁.trans γ₂, Or.inl fun a b c ↦ by rw [h₁ a b c, h₂ (γ₁ a) (γ₁ b) (γ₁ c), neg_neg]; rfl⟩

/-- Oriented order-type equivalence implies unoriented order-type equivalence. -/
theorem SameOrientedOrderType.sameOrderType {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : SameOrientedOrderType P Q) : SameOrderType P Q :=
  let ⟨γ, hγ⟩ := h
  ⟨γ, Or.inl hγ⟩

/-- Point sets with the same oriented order type have equal cardinality. -/
theorem SameOrientedOrderType.card_eq {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : SameOrientedOrderType P Q) : P.card = Q.card := by
  rcases h with ⟨γ, _⟩
  simpa [Fintype.card_coe] using Fintype.card_congr γ

/-- Point sets with the same order type have equal cardinality. -/
theorem SameOrderType.card_eq {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : SameOrderType P Q) : P.card = Q.card := by
  rcases h with ⟨γ, _⟩
  simpa [Fintype.card_coe] using Fintype.card_congr γ

private lemma ne_val_of_not_isDiag' {P : Finset (EuclideanSpace ℝ (Fin 2))} {a b : ↥P}
    (h : ¬ (s(a, b) : Sym2 ↥P).IsDiag) : a.1 ≠ b.1 :=
  fun hab ↦ h (Sym2.mk_isDiag_iff.mpr (Subtype.ext hab))

/-- An order-type equivalence between two general-position planar point sets `P` and `Q` induces a
graph isomorphism `segmentDisjointnessGraph P ≃g segmentDisjointnessGraph Q`. -/
noncomputable def SameOrderType.segmentDisjointnessGraphIso
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q) (h : SameOrderType P Q) :
    segmentDisjointnessGraph P ≃g segmentDisjointnessGraph Q :=
  let γ : ↥P ≃ ↥Q := h.choose
  let ePair : {e : Sym2 ↥P // ¬ e.IsDiag} ≃ {e : Sym2 ↥Q // ¬ e.IsDiag} :=
    { toFun := fun e ↦ ⟨e.1.map γ, by rw [Sym2.isDiag_map γ.injective]; exact e.2⟩
      invFun := fun e ↦ ⟨e.1.map γ.symm, by rw [Sym2.isDiag_map γ.symm.injective]; exact e.2⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
  { toEquiv :=
      (offDiagSym2EquivSegmentOf P).symm.trans (ePair.trans (offDiagSym2EquivSegmentOf Q))
    map_rel_iff' := by
      intro s t
      obtain ⟨e₁, rfl⟩ := (offDiagSym2EquivSegmentOf P).surjective s
      obtain ⟨e₂, rfl⟩ := (offDiagSym2EquivSegmentOf P).surjective t
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ u v =>
          have hab := ne_val_of_not_isDiag' he₁
          have huv := ne_val_of_not_isDiag' he₂
          have habQ : (γ a).1 ≠ (γ b).1 := fun hEq ↦ hab (congrArg Subtype.val (γ.injective
            (Subtype.ext hEq)))
          have huvQ : (γ u).1 ≠ (γ v).1 := fun hEq ↦ huv (congrArg Subtype.val (γ.injective
            (Subtype.ext hEq)))
          have hePair_ab : (ePair ⟨s(a, b), he₁⟩).1 = s(γ a, γ b) := rfl
          have hePair_uv : (ePair ⟨s(u, v), he₂⟩).1 = s(γ u, γ v) := rfl
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply, segmentDisjointnessGraph_adj,
            offDiagSym2EquivSegmentOf_val, hePair_ab, hePair_uv, sym2Segment_mk]
          rw [disjoint_segment_iff_tripleOrientation hQ (γ a).2 (γ b).2 habQ (γ u).2 (γ v).2 huvQ,
            disjoint_segment_iff_tripleOrientation hP a.2 b.2 hab u.2 v.2 huv]
          have hdisj_iff :
              Disjoint ({(γ a).1, (γ b).1} : Set (EuclideanSpace ℝ (Fin 2)))
                  {(γ u).1, (γ v).1} ↔
                Disjoint ({a.1, b.1} : Set (EuclideanSpace ℝ (Fin 2))) {u.1, v.1} := by
            simp only [Set.disjoint_insert_left, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.disjoint_singleton_left, ← Subtype.ext_iff, γ.apply_eq_iff_eq]
          have horient_iff :
              (tripleOrientation (γ a).1 (γ b).1 (γ u).1 =
                  -tripleOrientation (γ a).1 (γ b).1 (γ v).1 ∧
                tripleOrientation (γ u).1 (γ v).1 (γ a).1 =
                  -tripleOrientation (γ u).1 (γ v).1 (γ b).1) ↔
              (tripleOrientation a.1 b.1 u.1 = -tripleOrientation a.1 b.1 v.1 ∧
                tripleOrientation u.1 v.1 a.1 = -tripleOrientation u.1 v.1 b.1) := by
            rcases h.choose_spec with hγ | hγ
            · dsimp only [γ]
              rw [hγ a b u, hγ a b v, hγ u v a, hγ u v b]
            · dsimp only [γ]
              rw [hγ a b u, hγ a b v, hγ u v a, hγ u v b]
              generalize tripleOrientation (h.choose a).1 (h.choose b).1 (h.choose u).1 = s₁
              generalize tripleOrientation (h.choose a).1 (h.choose b).1 (h.choose v).1 = s₂
              generalize tripleOrientation (h.choose u).1 (h.choose v).1 (h.choose a).1 = s₃
              generalize tripleOrientation (h.choose u).1 (h.choose v).1 (h.choose b).1 = s₄
              cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> decide
          rw [hdisj_iff, horient_iff] }

/-- An oriented order-type equivalence between two general-position planar point sets `P` and `Q`
induces a graph isomorphism `segmentDisjointnessGraph P ≃g segmentDisjointnessGraph Q`. -/
noncomputable def SameOrientedOrderType.segmentDisjointnessGraphIso
    {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q) (h : SameOrientedOrderType P Q) :
    segmentDisjointnessGraph P ≃g segmentDisjointnessGraph Q :=
  h.sameOrderType.segmentDisjointnessGraphIso hP hQ

/-- Point sets in general position with the same order type have equivalent spanning-cycle
existence on their edge disjointness graphs. -/
theorem SameOrderType.hasSpanningCycle_iff {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q) (h : SameOrderType P Q) :
    HasSpanningCycle (segmentDisjointnessGraph P) ↔
      HasSpanningCycle (segmentDisjointnessGraph Q) :=
  hasSpanningCycle_iff_of_iso (h.segmentDisjointnessGraphIso hP hQ)

/-- Point sets in general position with the same oriented order type have equivalent spanning-cycle
existence on their edge disjointness graphs. -/
theorem SameOrientedOrderType.hasSpanningCycle_iff {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (hQ : IsInGeneralPosition Q) (h : SameOrientedOrderType P Q) :
    HasSpanningCycle (segmentDisjointnessGraph P) ↔
      HasSpanningCycle (segmentDisjointnessGraph Q) :=
  hasSpanningCycle_iff_of_iso (h.segmentDisjointnessGraphIso hP hQ)

/-! ### 2. Canonical Convex Hexagon ($C_6$) and Decision Trees -/

/-- Explicit integer-coordinate vertices `(0, 0), (2, 0), (3, 1), (2, 3), (0, 3), (-1, 1)` of the
canonical convex hexagon $C_6$ in counterclockwise order. -/
def convexHexagonPt : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => mkPlanePoint 0 0
  | 1 => mkPlanePoint 2 0
  | 2 => mkPlanePoint 3 1
  | 3 => mkPlanePoint 2 3
  | 4 => mkPlanePoint 0 3
  | 5 => mkPlanePoint (-1) 1

/-- The six vertex placements `convexHexagonPt` are pairwise distinct. -/
theorem convexHexagonPt_injective : Function.Injective convexHexagonPt := by
  intro i j hij
  have h0 : convexHexagonPt i 0 = convexHexagonPt j 0 := congrArg (· 0) hij
  have h1 : convexHexagonPt i 1 = convexHexagonPt j 1 := congrArg (· 1) hij
  fin_cases i <;> fin_cases j <;>
    simp only [convexHexagonPt, mkPlanePoint_apply_zero, mkPlanePoint_apply_one] at h0 h1 <;>
    first | rfl | linarith

/-- Canonical `6`-element planar point set $C_6$ in convex position. -/
noncomputable def convexHexagon : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image convexHexagonPt

/-- Definitional unfolding of `convexHexagon`. -/
theorem convexHexagon_def :
    convexHexagon =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2)); Finset.univ.image convexHexagonPt) :=
  rfl

@[simp, grind =]
theorem mem_convexHexagon_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ convexHexagon ↔ ∃ i : Fin 6, convexHexagonPt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) convexHexagonPt Finset.univ ↔ _
  simp

@[simp]
theorem card_convexHexagon : convexHexagon.card = 6 := by
  have h := @Finset.card_image_of_injective (Fin 6) (EuclideanSpace ℝ (Fin 2)) convexHexagonPt
    (Classical.decEq (EuclideanSpace ℝ (Fin 2))) Finset.univ convexHexagonPt_injective
  exact h.trans (Finset.card_fin 6)

/-- Every counterclockwise-ordered triple `i < j < k` of vertices of `convexHexagonPt` has strictly
positive orientation determinant. -/
theorem orientDet_convexHexagonPt_pos {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    0 < orientDet (convexHexagonPt i) (convexHexagonPt j) (convexHexagonPt k) := by
  revert hij hjk
  fin_cases i <;> fin_cases j <;> intro hij <;> (try exact absurd hij (by decide)) <;>
    fin_cases k <;> intro hjk <;> (try exact absurd hjk (by decide)) <;>
    (simp only [convexHexagonPt, orientDet_eq, mkPlanePoint_apply_zero, mkPlanePoint_apply_one];
     norm_num)

/-- The canonical convex hexagon `convexHexagon` is in general position. -/
theorem isInGeneralPosition_convexHexagon : IsInGeneralPosition convexHexagon := by
  rw [isInGeneralPosition_iff_orientDet_ne_zero]
  intro a b c ha hb hc hab hbc hac
  rw [mem_convexHexagon_iff] at ha hb hc
  rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, rfl⟩; rcases hc with ⟨k, rfl⟩
  have hij : i ≠ j := fun h ↦ hab (congrArg convexHexagonPt h)
  have hjk : j ≠ k := fun h ↦ hbc (congrArg convexHexagonPt h)
  have hik : i ≠ k := fun h ↦ hac (congrArg convexHexagonPt h)
  rcases lt_or_gt_of_ne hij with hij' | hij' <;>
    rcases lt_or_gt_of_ne hjk with hjk' | hjk' <;>
    rcases lt_or_gt_of_ne hik with hik' | hik'
  · exact (orientDet_convexHexagonPt_pos hij' hjk').ne'
  · omega
  · rw [orientDet_swap_right (convexHexagonPt i) (convexHexagonPt k) (convexHexagonPt j)]
    exact neg_ne_zero.mpr (orientDet_convexHexagonPt_pos hik' hjk').ne'
  · rw [orientDet_cycle (convexHexagonPt k) (convexHexagonPt i) (convexHexagonPt j)]
    exact (orientDet_convexHexagonPt_pos hik' hij').ne'
  · rw [orientDet_swap_left (convexHexagonPt j) (convexHexagonPt i) (convexHexagonPt k)]
    exact neg_ne_zero.mpr (orientDet_convexHexagonPt_pos hij' hik').ne'
  · rw [← orientDet_cycle (convexHexagonPt i) (convexHexagonPt j) (convexHexagonPt k)]
    exact (orientDet_convexHexagonPt_pos hjk' hik').ne'
  · omega
  · rw [orientDet_swap_left (convexHexagonPt j) (convexHexagonPt i) (convexHexagonPt k),
      orientDet_cycle (convexHexagonPt k) (convexHexagonPt j) (convexHexagonPt i)]
    exact neg_ne_zero.mpr (orientDet_convexHexagonPt_pos hjk' hij').ne'

private def hexSepCoeff : Fin 6 → ℝ × ℝ
  | 0 => (-1, -2)
  | 1 => (1, -2)
  | 2 => (3, 1)
  | 3 => (1, 2)
  | 4 => (-1, 2)
  | 5 => (-3, -1)

private def hexSepLinear (i : Fin 6) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := (hexSepCoeff i).1 * p 0 + (hexSepCoeff i).2 * p 1
  map_add' p q := by simp only [PiLp.add_apply]; ring
  map_smul' r p := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma hexSepLinear_lt (i j : Fin 6) (hij : j ≠ i) :
    hexSepLinear i (convexHexagonPt j) < hexSepLinear i (convexHexagonPt i) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (hij rfl)
    | (simp only [hexSepLinear, hexSepCoeff, LinearMap.coe_mk, AddHom.coe_mk, convexHexagonPt,
         mkPlanePoint_apply_zero, mkPlanePoint_apply_one];
       norm_num)

/-- The canonical `6`-point set `convexHexagon` is in convex position. -/
theorem isInConvexPosition_convexHexagon : IsInConvexPosition convexHexagon := by
  have hconv : ConvexIndependent ℝ
      ((↑) : ↥(convexHexagon : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)) ↔
      ∀ x ∈ (convexHexagon : Set (EuclideanSpace ℝ (Fin 2))),
        x ∉ convexHull ℝ ((convexHexagon : Set (EuclideanSpace ℝ (Fin 2))) \ {x}) :=
    convexIndependent_set_iff_notMem_convexHull_sdiff
  refine hconv.mpr fun x hx hxmem ↦ ?_
  rcases mem_convexHexagon_iff.mp (Finset.mem_coe.mp hx) with ⟨i, rfl⟩
  let H : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | hexSepLinear i z < hexSepLinear i (convexHexagonPt i)}
  have hH_conv : Convex ℝ H :=
    convex_halfSpace_lt (hexSepLinear i).isLinear (hexSepLinear i (convexHexagonPt i))
  have hsub : (convexHexagon : Set (EuclideanSpace ℝ (Fin 2))) \ {convexHexagonPt i} ⊆ H := by
    rintro y ⟨hy, hyne⟩
    rcases mem_convexHexagon_iff.mp (Finset.mem_coe.mp hy) with ⟨j, rfl⟩
    exact hexSepLinear_lt i j (fun h ↦ hyne (congrArg convexHexagonPt h))
  have hmem : convexHexagonPt i ∈ H := convexHull_min hsub hH_conv hxmem
  dsimp only [H] at hmem
  rw [Set.mem_ofPred_eq] at hmem
  exact lt_irrefl _ hmem

private lemma tripleOrientation_convexHexagonPt_rev_lt {i j k : Fin 6}
    (hij : i < j) (hjk : j < k) :
    tripleOrientation (convexHexagonPt i.rev) (convexHexagonPt j.rev) (convexHexagonPt k.rev) =
      -tripleOrientation (convexHexagonPt i) (convexHexagonPt j) (convexHexagonPt k) := by
  have h1 : tripleOrientation (convexHexagonPt i) (convexHexagonPt j) (convexHexagonPt k) = 1 :=
    tripleOrientation_eq_one_iff.mpr (orientDet_convexHexagonPt_pos hij hjk)
  have hrev_pos : 0 < orientDet (convexHexagonPt k.rev) (convexHexagonPt j.rev)
      (convexHexagonPt i.rev) :=
    orientDet_convexHexagonPt_pos (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
  have hrev_neg : orientDet (convexHexagonPt i.rev) (convexHexagonPt j.rev)
      (convexHexagonPt k.rev) < 0 := by
    rw [orientDet_swap_left (convexHexagonPt j.rev) (convexHexagonPt i.rev) (convexHexagonPt k.rev),
      orientDet_cycle (convexHexagonPt k.rev) (convexHexagonPt j.rev) (convexHexagonPt i.rev)]
    linarith
  rw [h1, tripleOrientation_eq_neg_one_iff.mpr hrev_neg]

private lemma tripleOrientation_convexHexagonPt_rev (i j k : Fin 6) :
    tripleOrientation (convexHexagonPt i.rev) (convexHexagonPt j.rev) (convexHexagonPt k.rev) =
      -tripleOrientation (convexHexagonPt i) (convexHexagonPt j) (convexHexagonPt k) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact tripleOrientation_convexHexagonPt_rev_lt hij hjk
    · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _), neg_zero]
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [tripleOrientation_swap_right (convexHexagonPt i.rev) (convexHexagonPt k.rev)
            (convexHexagonPt j.rev),
          tripleOrientation_swap_right (convexHexagonPt i) (convexHexagonPt k) (convexHexagonPt j),
          tripleOrientation_convexHexagonPt_rev_lt hik hjk]
      · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _), neg_zero]
      · rw [tripleOrientation_cycle (convexHexagonPt k.rev) (convexHexagonPt i.rev)
            (convexHexagonPt j.rev),
          tripleOrientation_cycle (convexHexagonPt k) (convexHexagonPt i) (convexHexagonPt j),
          tripleOrientation_convexHexagonPt_rev_lt hik hij]
  · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _),
      tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _), neg_zero]
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · rcases lt_trichotomy i k with hik | rfl | hik
      · rw [tripleOrientation_swap_left (convexHexagonPt j.rev) (convexHexagonPt i.rev)
            (convexHexagonPt k.rev),
          tripleOrientation_swap_left (convexHexagonPt j) (convexHexagonPt i) (convexHexagonPt k),
          tripleOrientation_convexHexagonPt_rev_lt hij hik]
      · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _), neg_zero]
      · rw [← tripleOrientation_cycle (convexHexagonPt i.rev) (convexHexagonPt j.rev)
            (convexHexagonPt k.rev),
          ← tripleOrientation_cycle (convexHexagonPt i) (convexHexagonPt j) (convexHexagonPt k),
          tripleOrientation_convexHexagonPt_rev_lt hjk hik]
    · rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _), neg_zero]
    · rw [tripleOrientation_swap_left (convexHexagonPt j.rev) (convexHexagonPt i.rev)
          (convexHexagonPt k.rev),
        tripleOrientation_cycle (convexHexagonPt k.rev) (convexHexagonPt j.rev)
          (convexHexagonPt i.rev),
        tripleOrientation_swap_left (convexHexagonPt j) (convexHexagonPt i) (convexHexagonPt k),
        tripleOrientation_cycle (convexHexagonPt k) (convexHexagonPt j) (convexHexagonPt i),
        tripleOrientation_convexHexagonPt_rev_lt hjk hij]

/-- Unoriented and oriented order-type equivalence with `convexHexagon` coincide because
`convexHexagon` admits an orientation-reversing self-bijection `i ↦ 5 - i`. -/
theorem sameOrderType_convexHexagon_iff_sameOrientedOrderType
    {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    SameOrderType P convexHexagon ↔ SameOrientedOrderType P convexHexagon := by
  refine ⟨fun h ↦ ?_, SameOrientedOrderType.sameOrderType⟩
  rcases h with ⟨γ, hpos | hneg⟩
  · exact ⟨γ, hpos⟩
  · let eFin : Fin 6 ≃ ↥convexHexagon :=
      Equiv.ofBijective
        (fun i ↦ ⟨convexHexagonPt i, mem_convexHexagon_iff.mpr ⟨i, rfl⟩⟩)
        ⟨fun i j hij ↦ convexHexagonPt_injective (congrArg Subtype.val hij),
          fun ⟨x, hx⟩ ↦
            let ⟨i, hi⟩ := mem_convexHexagon_iff.mp hx
            ⟨i, Subtype.ext hi⟩⟩
    let rev : Fin 6 ≃ Fin 6 :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    let ρ : ↥convexHexagon ≃ ↥convexHexagon := eFin.symm.trans (rev.trans eFin)
    have hρ_orient : ∀ x y z : ↥convexHexagon,
        tripleOrientation (ρ x).1 (ρ y).1 (ρ z).1 = -tripleOrientation x.1 y.1 z.1 := by
      intro x y z
      obtain ⟨i, rfl⟩ := eFin.surjective x
      obtain ⟨j, rfl⟩ := eFin.surjective y
      obtain ⟨k, rfl⟩ := eFin.surjective z
      have heFin : ∀ m : Fin 6, (eFin m).1 = convexHexagonPt m := fun m ↦
        congrArg Subtype.val (Equiv.ofBijective_apply _ _ m)
      have hρ_val : ∀ m : Fin 6, (ρ (eFin m)).1 = convexHexagonPt m.rev := fun m ↦ by
        dsimp only [ρ, rev]
        simp [heFin]
      rw [hρ_val, hρ_val, hρ_val, heFin, heFin, heFin]
      exact tripleOrientation_convexHexagonPt_rev i j k
    refine ⟨γ.trans ρ, fun a b c ↦ ?_⟩
    simp only [Equiv.trans_apply]
    rw [hρ_orient (γ a) (γ b) (γ c), ← hneg a b c]

/-- Binary decision tree certifying Hamiltonicity of radially sorted planar point sets via
orientation-sign splits, `5`-point Grassmann–Plücker contradictions, and explicit cycles. -/
inductive PlanarSignTree : Type
  | branch (a b c : ℕ) (pos neg : PlanarSignTree)
  | plucker (p a b c d : ℕ)
  | cycle (verts : List ℕ)
  deriving DecidableEq, Repr

/-- Total number of internal and leaf nodes in a `PlanarSignTree`. -/
def PlanarSignTree.nodeCount : PlanarSignTree → ℕ
  | .branch _ _ _ pos neg => 1 + pos.nodeCount + neg.nodeCount
  | .plucker _ _ _ _ _ => 1
  | .cycle _ => 1

@[simp, grind =]
theorem PlanarSignTree.nodeCount_branch (a b c : ℕ) (pos neg : PlanarSignTree) :
    (PlanarSignTree.branch a b c pos neg).nodeCount = 1 + pos.nodeCount + neg.nodeCount := rfl

@[simp, grind =]
theorem PlanarSignTree.nodeCount_plucker (p a b c d : ℕ) :
    (PlanarSignTree.plucker p a b c d).nodeCount = 1 := rfl

@[simp, grind =]
theorem PlanarSignTree.nodeCount_cycle (verts : List ℕ) :
    (PlanarSignTree.cycle verts).nodeCount = 1 := rfl

/-- Every `PlanarSignTree` has at least one node. -/
theorem PlanarSignTree.nodeCount_pos (t : PlanarSignTree) : 0 < t.nodeCount := by
  cases t <;> simp [Nat.pos_iff_ne_zero]

end OrderTypesAndHexagon

end Papers.arxiv_2303_16700
