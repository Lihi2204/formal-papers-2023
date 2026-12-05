module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2305_03163.OneHomogBounds

/-!
# Isosceles-Generated Reduction and Edge-Colored Complete Graph Reformulation

Formalizes the two closing remarks of Section 6 of Christian Bargetz, Adam Bartoš, Wiesław Kubiś,
and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 1822–1845) under standard Lean axioms.

## Main declarations

- Remark 1 (reduction of non-power-of-two $1$-homogeneous spaces to isosceles-generated spaces,
  `main.tex` lines 1822–1825): `not_isBooleanMetricSpace_of_card_not_two_pow`,
  `one_homog_not_two_pow_cases`, `isoGenDeltaHom`,
  `exists_isoGen_or_rainbow_eq_deltaHom_one`, `deltaHom_one_le_max_isoGen`.
- Remark 2 (edge-colored complete graphs on `SimpleGraph.completeGraph` /
  `SimpleGraph.TopEdgeLabeling`, `main.tex` lines 1827–1845):
  `IsColoringAut`, `IsColoringHomogeneousOfDegree`, `IsVertexTransitiveColoring`,
  `isColoringHomogeneousOfDegree_one_iff_isVertexTransitiveColoring`,
  `metricEdgeLabeling`, `isVertexTransitiveColoring_metricEdgeLabeling_iff`,
  `distCard_eq_ncard_range_metricEdgeLabeling_add_one`,
  `coloringWeight`, `coloringMetricSpace`, `isHomogeneousOfDegree_coloringMetricSpace_iff`,
  `distCard_coloringMetricSpace`, `ncard_range_add_one_le_deltaHom`,
  `deltaHom_eq_sSup_topEdgeLabeling`, `deltaHom_one_eq_sSup_topEdgeLabeling`.

## Source correspondence

- First closing remark (`main.tex` lines 1822–1825):
  `not_isBooleanMetricSpace_of_card_not_two_pow`, `one_homog_not_two_pow_cases`,
  `isoGenDeltaHom`, `exists_isoGen_or_rainbow_eq_deltaHom_one`, `deltaHom_one_le_max_isoGen`.
- Second closing remark (`main.tex` lines 1827–1845): `IsColoringAut` through
  `deltaHom_one_eq_sSup_topEdgeLabeling`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Remark 1: Reduction of $\Delta_1(n)$ to isosceles-generated spaces -/

section IsoscelesGeneratedReduction

@[instance_reducible]
private def pullBackMetric {X Y : Type*} [MetricSpace X] (e : Y ≃ X) : MetricSpace Y where
  dist y₁ y₂ := dist (e y₁) (e y₂)
  dist_self y := dist_self (e y)
  dist_comm y₁ y₂ := dist_comm (e y₁) (e y₂)
  dist_triangle y₁ y₂ y₃ := dist_triangle (e y₁) (e y₂) (e y₃)
  eq_of_dist_eq_zero h := e.injective (dist_eq_zero.mp h)

private def pullBackIso {X Y : Type*} [MetricSpace X] (e : Y ≃ X) :
    let _ := pullBackMetric e
    Y ≃ᵢ X :=
  let _ := pullBackMetric e
  { toEquiv := e
    isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }

/-- A finite metric space whose cardinality is not a power of two cannot be Boolean. -/
theorem not_isBooleanMetricSpace_of_card_not_two_pow {X : Type*} [MetricSpace X] [Finite X]
    {n : ℕ} (hcard : Nat.card X = n) (hnot : ∀ m : ℕ, n ≠ 2 ^ m) :
    ¬ IsBooleanMetricSpace X := fun hB ↦ by
  obtain ⟨m, hm⟩ := hB.exists_card_eq_two_pow
  exact hnot m (hcard.symm.trans hm)

/-- A finite $1$-homogeneous metric space whose cardinality $n$ is not a power of two is either
isosceles-generated or isometric to a rainbow duplicate of a $1$-homogeneous isosceles-generated
component $Y$ with $|Y| = n / 2$ and $\delta(X) = \delta(Y) + n / 2$. -/
theorem one_homog_not_two_pow_cases {X : Type*} [MetricSpace X] [Finite X] {n : ℕ}
    (hcard : Nat.card X = n) (hnot : ∀ m : ℕ, n ≠ 2 ^ m) (h1 : IsHomogeneousOfDegree X 1) :
    IsIsoscelesGenerated X ∨
      (Even n ∧ ∃ c : Quotient (isoGenSetoid X),
        let Y := EquivClass (isoGenSetoid X) c
        IsHomogeneousOfDegree Y 1 ∧ IsIsoscelesGenerated Y ∧
          Nat.card Y = n / 2 ∧ distCard X = distCard Y + n / 2) := by
  have hnb : ¬ IsBooleanMetricSpace X :=
    not_isBooleanMetricSpace_of_card_not_two_pow hcard hnot
  rcases homogeneous_one_cases X h1 with hgen | hrain | hB
  · exact Or.inl hgen
  · right
    obtain ⟨c, H, h_uniq, r, hr_pos, hr_tri, g, hY_gen, h_ab, hr_disj, hr_inj, hg_sq, hg_conj,
      ⟨e⟩⟩ := hrain
    let Y := EquivClass (isoGenSetoid X) c
    have hY1 : IsHomogeneousOfDegree Y 1 :=
      (isInvariantSetoid_isoGenSetoid X).isHomogeneousOfDegree_equivClass c h1
    have _ : Nonempty Y := ⟨⟨c.out, EquivClass.out_mem _ c⟩⟩
    have _ : Fintype Y := Fintype.ofFinite Y
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    have hcard_rd : Nat.card (RainbowDuplicate Y) = Nat.card X := Nat.card_congr e.toEquiv
    have hcard_2Y : Nat.card (RainbowDuplicate Y) = 2 * Nat.card Y := by
      rw [Nat.card_eq_fintype_card, card_rainbowDuplicate, ← Nat.card_eq_fintype_card, mul_comm]
    have h2Y : n = 2 * Nat.card Y := by omega
    have heven : Even n := ⟨Nat.card Y, by omega⟩
    have hY_card : Nat.card Y = n / 2 := by omega
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    let eH : H ≃ Y := Equiv.ofBijective (fun h ↦ h.1 y₀)
      ⟨fun _ _ heq ↦ (h_uniq y₀ _).unique rfl heq.symm, fun y ↦ (h_uniq y₀ y).exists⟩
    have hH_card : Nat.card H = n / 2 := (Nat.card_congr eH).trans hY_card
    have _ : Finite H := Finite.of_equiv Y eH.symm
    have hdist : distCard X = distCard Y + n / 2 := by
      rw [← distCard_isometryEquiv e, distCard_def, RainbowDuplicate.distSet_eq,
        Set.ncard_union_eq (RainbowDuplicate.disjoint_distSet_range r hr_disj)
          (distSet_finite Y) (Set.finite_range r),
        ← distCard_def, Set.ncard_range_of_injective hr_inj, hH_card]
    exact ⟨heven, c, hY1, hY_gen, hY_card, hdist⟩
  · exact absurd hB hnb

/-- Maximal number of distances in a $k$-homogeneous isosceles-generated metric space of
cardinality $n$. -/
noncomputable def isoGenDeltaHom (k n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ m : MetricSpace (Fin n),
    @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
      @IsIsoscelesGenerated (Fin n) m ∧
      @distCard (Fin n) m.toPseudoMetricSpace = d}

/-- Definitional expansion of `isoGenDeltaHom`. -/
theorem isoGenDeltaHom_def (k n : ℕ) :
    isoGenDeltaHom k n = sSup {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
        @IsIsoscelesGenerated (Fin n) m ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d} := rfl

private lemma isoGenDeltaHom_set_bddAbove (k n : ℕ) :
    BddAbove {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
        @IsIsoscelesGenerated (Fin n) m ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d} := by
  refine ⟨n * n, ?_⟩
  rintro d ⟨m, _, _, rfl⟩
  simpa using @distCard_le_mul_self (Fin n) m.toPseudoMetricSpace inferInstance

private theorem distCard_le_isoGenDeltaHom {X : Type*} [MetricSpace X] {k n : ℕ} (hn : 0 < n)
    (hcard : Nat.card X = n) (hhom : IsHomogeneousOfDegree X k)
    (hgen : IsIsoscelesGenerated X) :
    distCard X ≤ isoGenDeltaHom k n := by
  have _ : Finite X := Nat.finite_of_card_ne_zero (hcard ▸ hn.ne')
  have _ : Fintype X := Fintype.ofFinite X
  have hfc : Fintype.card X = n := by rw [← Nat.card_eq_fintype_card, hcard]
  let e : Fin n ≃ X := (Fintype.equivFinOfCardEq hfc).symm
  let m := pullBackMetric e
  let eIso := pullBackIso e
  have hm_hom : @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k :=
    (@isHomogeneousOfDegree_congr (Fin n) X m.toPseudoMetricSpace _ eIso k).mpr hhom
  have hm_gen : @IsIsoscelesGenerated (Fin n) m := by
    rw [@isIsoscelesGenerated_iff_forall_rel (Fin n) m]
    intro a b
    have hrel := (isIsoscelesGenerated_iff_forall_rel.mp hgen) (e a) (e b)
    have hmap := @Isometry.isoGenSetoid_map X (Fin n) _ m eIso.symm eIso.symm.isometry
      (e a) (e b) hrel
    change @isoGenSetoid (Fin n) m (eIso.symm (eIso a)) (eIso.symm (eIso b)) at hmap
    rwa [eIso.symm_apply_apply a, eIso.symm_apply_apply b] at hmap
  have hmem : @distCard (Fin n) m.toPseudoMetricSpace ∈
      {d : ℕ | ∃ m' : MetricSpace (Fin n),
        @IsHomogeneousOfDegree (Fin n) m'.toPseudoMetricSpace k ∧
          @IsIsoscelesGenerated (Fin n) m' ∧
          @distCard (Fin n) m'.toPseudoMetricSpace = d} :=
    ⟨m, hm_hom, hm_gen, rfl⟩
  rw [← @distCard_isometryEquiv (Fin n) X m.toPseudoMetricSpace _ eIso]
  exact le_csSup (isoGenDeltaHom_set_bddAbove k n) hmem

/-- When $n > 0$ is not a power of two, any extremal $1$-homogeneous space of cardinality $n$
either is isosceles-generated or arises as a rainbow duplicate of a $1$-homogeneous
isosceles-generated space of cardinality $n / 2$ with $\delta(Y) + n / 2 = \Delta_1(n)$. -/
theorem exists_isoGen_or_rainbow_eq_deltaHom_one {n : ℕ} (hn : 0 < n)
    (hnot : ∀ m : ℕ, n ≠ 2 ^ m) :
    (∃ m : MetricSpace (Fin n),
      @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace 1 ∧
        @IsIsoscelesGenerated (Fin n) m ∧
        @distCard (Fin n) m.toPseudoMetricSpace = deltaHom 1 n) ∨
      (Even n ∧ ∃ mY : MetricSpace (Fin (n / 2)),
        @IsHomogeneousOfDegree (Fin (n / 2)) mY.toPseudoMetricSpace 1 ∧
          @IsIsoscelesGenerated (Fin (n / 2)) mY ∧
          @distCard (Fin (n / 2)) mY.toPseudoMetricSpace + n / 2 = deltaHom 1 n) := by
  obtain ⟨m, hm1, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := 1) hn
  let _ := m
  rcases one_homog_not_two_pow_cases (X := Fin n) (Nat.card_fin n) hnot hm1 with
    hgen | ⟨heven, c, hY1, hYgen, hYcard, hdist⟩
  · exact Or.inl ⟨m, hm1, hgen, hd⟩
  · right
    refine ⟨heven, ?_⟩
    let Y := EquivClass (isoGenSetoid (Fin n)) c
    have _ : Fintype Y := Fintype.ofFinite Y
    have hfc : Fintype.card Y = n / 2 := by rw [← Nat.card_eq_fintype_card, hYcard]
    let e : Fin (n / 2) ≃ Y := (Fintype.equivFinOfCardEq hfc).symm
    let mY := pullBackMetric e
    let eIso := pullBackIso e
    have hmY1 : @IsHomogeneousOfDegree (Fin (n / 2)) mY.toPseudoMetricSpace 1 :=
      (@isHomogeneousOfDegree_congr (Fin (n / 2)) Y mY.toPseudoMetricSpace _ eIso 1).mpr hY1
    have hmYgen : @IsIsoscelesGenerated (Fin (n / 2)) mY := by
      rw [@isIsoscelesGenerated_iff_forall_rel (Fin (n / 2)) mY]
      intro a b
      have hrel := (isIsoscelesGenerated_iff_forall_rel.mp hYgen) (e a) (e b)
      have hmap := @Isometry.isoGenSetoid_map Y (Fin (n / 2)) _ mY eIso.symm eIso.symm.isometry
        (e a) (e b) hrel
      change @isoGenSetoid (Fin (n / 2)) mY (eIso.symm (eIso a)) (eIso.symm (eIso b)) at hmap
      rwa [eIso.symm_apply_apply a, eIso.symm_apply_apply b] at hmap
    have hdistY : @distCard (Fin (n / 2)) mY.toPseudoMetricSpace = distCard Y :=
      @distCard_isometryEquiv (Fin (n / 2)) Y mY.toPseudoMetricSpace _ eIso
    refine ⟨mY, hmY1, hmYgen, ?_⟩
    rw [hdistY, ← hdist, hd]

/-- Consequently, when $n > 0$ is not a power of two, $\Delta_1(n)$ is bounded by the extremal
values over isosceles-generated $1$-homogeneous spaces of size $n$ and $n / 2$. -/
theorem deltaHom_one_le_max_isoGen {n : ℕ} (hn : 0 < n) (hnot : ∀ m : ℕ, n ≠ 2 ^ m) :
    deltaHom 1 n ≤
      max (isoGenDeltaHom 1 n) (if Even n then isoGenDeltaHom 1 (n / 2) + n / 2 else 0) := by
  rcases exists_isoGen_or_rainbow_eq_deltaHom_one hn hnot with
    ⟨m, hm1, hmgen, hd⟩ | ⟨heven, mY, hmY1, hmYgen, hd⟩
  · have hle := @distCard_le_isoGenDeltaHom (Fin n) m 1 n hn (Nat.card_fin n) hm1 hmgen
    rw [hd] at hle
    exact hle.trans (le_max_left _ _)
  · obtain ⟨l, rfl⟩ := heven
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at hn
    · have hl_pos : 0 < (l + l) / 2 := by omega
      have hle := @distCard_le_isoGenDeltaHom (Fin ((l + l) / 2)) mY 1 ((l + l) / 2) hl_pos
        (Nat.card_fin _) hmY1 hmYgen
      have hev : Even (l + l) := ⟨l, rfl⟩
      rw [← hd]
      simp only [hev, ↓reduceIte]
      exact (Nat.add_le_add_right hle _).trans (le_max_right _ _)

end IsoscelesGeneratedReduction

/-! ### Remark 2: Edge-colored complete graph reformulation -/

section CompleteGraphColorings

/-- An automorphism of a complete-graph edge coloring `C : SimpleGraph.TopEdgeLabeling V K` is a
vertex permutation preserving the pullback of `C`. -/
def IsColoringAut {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    (g : Equiv.Perm V) : Prop :=
  C.pullback g.toEmbedding = C

/-- Definitional expansion of `IsColoringAut`. -/
theorem isColoringAut_def {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    (g : Equiv.Perm V) :
    IsColoringAut C g = (C.pullback g.toEmbedding = C) := rfl

/-- Pointwise edge-color characterization of `IsColoringAut`. -/
theorem isColoringAut_iff {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    (g : Equiv.Perm V) :
    IsColoringAut C g ↔
      ∀ ⦃x y : V⦄ (h : x ≠ y), C.get (g x) (g y) (g.injective.ne h) = C.get x y h := by
  constructor
  · intro hg x y h
    have heq := congrArg (fun L : SimpleGraph.TopEdgeLabeling V K ↦ L.get x y h) hg
    change C.get (g x) (g y) (g.injective.ne h) = C.get x y h at heq
    exact heq
  · intro h
    apply SimpleGraph.EdgeLabeling.ext_get
    intro x y hadj
    exact h hadj

/-- A complete-graph edge coloring `C` is $k$-homogeneous if every color-preserving bijection
between finite subsets `A, B ⊆ V` with `|A| ≤ k` extends to a coloring automorphism of `C`. -/
def IsColoringHomogeneousOfDegree {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    (k : ℕ) : Prop :=
  ∀ (A B : Set V) (f : A ≃ B), A.Finite → A.ncard ≤ k →
    (∀ (a₁ a₂ : A) (h : (a₁ : V) ≠ a₂),
      C.get (f a₁).1 (f a₂).1 (Subtype.coe_ne_coe.mpr (f.injective.ne (Subtype.coe_ne_coe.mp h))) =
        C.get a₁.1 a₂.1 h) →
    ∃ g : Equiv.Perm V, IsColoringAut C g ∧ ∀ a : A, g a.1 = (f a).1

/-- Definitional expansion of `IsColoringHomogeneousOfDegree`. -/
theorem isColoringHomogeneousOfDegree_def {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    (k : ℕ) :
    IsColoringHomogeneousOfDegree C k =
      (∀ (A B : Set V) (f : A ≃ B), A.Finite → A.ncard ≤ k →
        (∀ (a₁ a₂ : A) (h : (a₁ : V) ≠ a₂),
          C.get (f a₁).1 (f a₂).1
              (Subtype.coe_ne_coe.mpr (f.injective.ne (Subtype.coe_ne_coe.mp h))) =
            C.get a₁.1 a₂.1 h) →
        ∃ g : Equiv.Perm V, IsColoringAut C g ∧ ∀ a : A, g a.1 = (f a).1) := rfl

/-- A complete-graph edge coloring `C` is vertex-transitive if its coloring automorphism group acts
transitively on vertices. -/
def IsVertexTransitiveColoring {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K) : Prop :=
  ∀ x y : V, ∃ g : Equiv.Perm V, IsColoringAut C g ∧ g x = y

/-- Definitional expansion of `IsVertexTransitiveColoring`. -/
theorem isVertexTransitiveColoring_def {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K) :
    IsVertexTransitiveColoring C =
      (∀ x y : V, ∃ g : Equiv.Perm V, IsColoringAut C g ∧ g x = y) := rfl

/-- A complete-graph edge coloring is $1$-homogeneous iff it is vertex-transitive. -/
theorem isColoringHomogeneousOfDegree_one_iff_isVertexTransitiveColoring {V K : Type*}
    (C : SimpleGraph.TopEdgeLabeling V K) :
    IsColoringHomogeneousOfDegree C 1 ↔ IsVertexTransitiveColoring C := by
  constructor
  · intro h1 x y
    let f : ({x} : Set V) ≃ ({y} : Set V) :=
      { toFun := fun _ ↦ ⟨y, Set.mem_singleton y⟩
        invFun := fun _ ↦ ⟨x, Set.mem_singleton x⟩
        left_inv := fun a ↦ Subtype.ext (Set.mem_singleton_iff.mp a.2).symm
        right_inv := fun b ↦ Subtype.ext (Set.mem_singleton_iff.mp b.2).symm }
    have hpres : ∀ (a₁ a₂ : ({x} : Set V)) (h : (a₁ : V) ≠ a₂),
        C.get (f a₁).1 (f a₂).1
            (Subtype.coe_ne_coe.mpr (f.injective.ne (Subtype.coe_ne_coe.mp h))) =
          C.get a₁.1 a₂.1 h := fun a₁ a₂ h ↦ by
      exfalso
      exact h ((Set.mem_singleton_iff.mp a₁.2).trans (Set.mem_singleton_iff.mp a₂.2).symm)
    obtain ⟨g, hg, hgx⟩ := h1 {x} {y} f (Set.finite_singleton x) (by simp) hpres
    exact ⟨g, hg, hgx ⟨x, Set.mem_singleton x⟩⟩
  · intro hvt A B f hfin hcard _
    rcases Nat.eq_zero_or_pos A.ncard with h0 | hpos
    · have hA : A = ∅ := (Set.ncard_eq_zero hfin).mp h0
      refine ⟨1, (isColoringAut_iff C 1).mpr fun _ _ _ ↦ rfl, fun a ↦ ?_⟩
      exfalso; exact Set.notMem_empty a.1 (hA ▸ a.2)
    · have h1 : A.ncard = 1 := by omega
      obtain ⟨x, hAx⟩ := Set.ncard_eq_one.mp h1
      obtain ⟨g, hg, hgx⟩ := hvt x (f ⟨x, hAx ▸ Set.mem_singleton x⟩).1
      refine ⟨g, hg, fun a ↦ ?_⟩
      have ha : a = ⟨x, hAx ▸ Set.mem_singleton x⟩ :=
        Subtype.ext (Set.mem_singleton_iff.mp (hAx ▸ a.2))
      subst ha
      exact hgx

/-- The edge labeling on `SimpleGraph.completeGraph X` induced by the metric distance on `X`. -/
def metricEdgeLabeling (X : Type*) [PseudoMetricSpace X] :
    SimpleGraph.TopEdgeLabeling X ℝ :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ dist x y) (fun _ _ _ ↦ dist_comm _ _)

/-- Value of `metricEdgeLabeling X` on an edge `{x, y}` (`x ≠ y`). -/
@[simp, grind =]
theorem metricEdgeLabeling_get {X : Type*} [PseudoMetricSpace X] {x y : X} (h : x ≠ y) :
    (metricEdgeLabeling X).get x y h = dist x y := rfl

/-- Permutations preserving `metricEdgeLabeling X` are precisely distance-preserving bijections
(`X ≃ᵢ X`). -/
theorem isColoringAut_metricEdgeLabeling_iff {X : Type*} [PseudoMetricSpace X]
    (g : Equiv.Perm X) :
    IsColoringAut (metricEdgeLabeling X) g ↔ ∀ x y : X, dist (g x) (g y) = dist x y := by
  rw [isColoringAut_iff]
  constructor
  · intro hg x y
    by_cases h : x = y
    · subst h; simp
    · simpa only [metricEdgeLabeling_get] using hg h
  · intro hd x y h
    simpa only [metricEdgeLabeling_get] using hd x y

/-- `metricEdgeLabeling X` is $k$-homogeneous iff `X` is $k$-homogeneous as a metric space. -/
theorem isColoringHomogeneousOfDegree_metricEdgeLabeling_iff {X : Type*} [PseudoMetricSpace X]
    (k : ℕ) :
    IsColoringHomogeneousOfDegree (metricEdgeLabeling X) k ↔ IsHomogeneousOfDegree X k := by
  constructor
  · intro hC A B f hfin hcard
    have hpres : ∀ (a₁ a₂ : A) (h : (a₁ : X) ≠ a₂),
        (metricEdgeLabeling X).get (f a₁).1 (f a₂).1
            (Subtype.coe_ne_coe.mpr (f.injective.ne (Subtype.coe_ne_coe.mp h))) =
          (metricEdgeLabeling X).get a₁.1 a₂.1 h := fun a₁ a₂ _ ↦ by
      simp only [metricEdgeLabeling_get]
      exact f.dist_eq a₁ a₂
    obtain ⟨g, hg, hgf⟩ := hC A B f.toEquiv hfin hcard hpres
    have hdist : ∀ x y : X, dist (g x) (g y) = dist x y :=
      (isColoringAut_metricEdgeLabeling_iff g).mp hg
    refine ⟨{ toEquiv := g, isometry_toFun := Isometry.of_dist_eq hdist }, fun a ↦ hgf a⟩
  · intro hX A B f hfin hcard hpres
    let fIso : A ≃ᵢ B :=
      { toEquiv := f
        isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
          by_cases h : (a₁ : X) = a₂
          · have ha : a₁ = a₂ := Subtype.ext h; subst ha; simp
          · change dist (f a₁ : X) (f a₂ : X) = dist (a₁ : X) (a₂ : X)
            simpa only [metricEdgeLabeling_get] using hpres a₁ a₂ h }
    obtain ⟨F, hF⟩ := hX A B fIso hfin hcard
    refine ⟨F.toEquiv, (isColoringAut_metricEdgeLabeling_iff F.toEquiv).mpr F.dist_eq, hF⟩

/-- `metricEdgeLabeling X` is vertex-transitive iff `X` is $1$-homogeneous. -/
theorem isVertexTransitiveColoring_metricEdgeLabeling_iff {X : Type*} [PseudoMetricSpace X] :
    IsVertexTransitiveColoring (metricEdgeLabeling X) ↔ IsHomogeneousOfDegree X 1 :=
  (isColoringHomogeneousOfDegree_one_iff_isVertexTransitiveColoring
    (metricEdgeLabeling X)).symm.trans
    (isColoringHomogeneousOfDegree_metricEdgeLabeling_iff 1)

/-- In a metric space `X`, `distSet X = insert 0 (Set.range (metricEdgeLabeling X))` and `0` does
not lie in `Set.range (metricEdgeLabeling X)`. -/
theorem distSet_eq_insert_range_metricEdgeLabeling {X : Type*} [MetricSpace X] [Nonempty X] :
    distSet X = insert (0 : ℝ) (Set.range (metricEdgeLabeling X)) ∧
      (0 : ℝ) ∉ Set.range (metricEdgeLabeling X) := by
  refine ⟨?_, ?_⟩
  · ext r
    simp only [mem_distSet, Set.mem_insert_iff]
    constructor
    · rintro ⟨x, y, rfl⟩
      by_cases hxy : x = y
      · left; subst hxy; exact dist_self x
      · right; exact ⟨⟨s(x, y), hxy⟩, rfl⟩
    · rintro (rfl | ⟨⟨e, he⟩, rfl⟩)
      · obtain ⟨x⟩ := ‹Nonempty X›; exact ⟨x, x, dist_self x⟩
      · induction e using Sym2.inductionOn with
        | hf x y => exact ⟨x, y, rfl⟩
  · rintro ⟨⟨e, he⟩, h0⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hne : x ≠ y := he
      have hdx : dist x y = 0 := h0
      exact hne (dist_eq_zero.mp hdx)

private lemma sym2_finite {V : Type*} [Finite V] : Finite (Sym2 V) :=
  Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2)) fun s ↦ by
    induction s using Sym2.inductionOn with
    | hf x y => exact ⟨(x, y), rfl⟩

/-- For any finite nonempty metric space `X`, `distCard X` equals one plus the number of edge
colors used by `metricEdgeLabeling X`. -/
theorem distCard_eq_ncard_range_metricEdgeLabeling_add_one {X : Type*} [MetricSpace X]
    [Nonempty X] [Finite X] :
    distCard X = (Set.range (metricEdgeLabeling X)).ncard + 1 := by
  obtain ⟨hEq, hnot⟩ := distSet_eq_insert_range_metricEdgeLabeling (X := X)
  have _ : Finite (Sym2 X) := sym2_finite
  have hfin : (Set.range (metricEdgeLabeling X)).Finite := Set.finite_range _
  rw [distCard_def, hEq, Set.ncard_insert_of_notMem hnot hfin]

/-- Weight map embedding the finite edge-color range of `C : SimpleGraph.TopEdgeLabeling V K`
injectively into `[a, 2 * a]`. -/
noncomputable def coloringWeight {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (_ : 0 < a) (c : Set.range C) : ℝ :=
  let _ : Finite (Sym2 V) :=
    Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2)) fun s ↦ by
      induction s using Sym2.inductionOn with | hf x y => exact ⟨(x, y), rfl⟩
  let _ : Fintype (Set.range C) := (Set.finite_range C).fintype
  a + a * ((Fintype.equivFin (Set.range C) c : ℕ) : ℝ) /
    ((Fintype.card (Set.range C) + 1 : ℕ) : ℝ)

private lemma weight_formula_mem_Icc {α : Type*} [Fintype α] {a : ℝ} (ha : 0 < a) (c : α) :
    a + a * ((Fintype.equivFin α c : ℕ) : ℝ) / ((Fintype.card α + 1 : ℕ) : ℝ) ∈
      Set.Icc a (2 * a) := by
  have hlt : (Fintype.equivFin α c : ℕ) < Fintype.card α + 1 :=
    Nat.lt_succ_of_lt (Fintype.equivFin α c).isLt
  have hden : (0 : ℝ) < ((Fintype.card α + 1 : ℕ) : ℝ) := by positivity
  have hle : ((Fintype.equivFin α c : ℕ) : ℝ) ≤ ((Fintype.card α + 1 : ℕ) : ℝ) := by
    exact_mod_cast hlt.le
  have hfrac_nonneg : 0 ≤ a * ((Fintype.equivFin α c : ℕ) : ℝ) /
      ((Fintype.card α + 1 : ℕ) : ℝ) := by positivity
  have hfrac_le : ((Fintype.equivFin α c : ℕ) : ℝ) / ((Fintype.card α + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden).mpr hle
  refine ⟨le_add_of_nonneg_right hfrac_nonneg, ?_⟩
  rw [mul_div_assoc, two_mul]
  exact add_le_add_right (mul_le_of_le_one_right ha.le hfrac_le) a

private lemma weight_formula_injective {α : Type*} [Fintype α] {a : ℝ} (ha : 0 < a) :
    Function.Injective (fun c : α ↦
      a + a * ((Fintype.equivFin α c : ℕ) : ℝ) / ((Fintype.card α + 1 : ℕ) : ℝ)) := by
  intro c₁ c₂ heq
  dsimp only at heq
  have hden : ((Fintype.card α + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : a * ((Fintype.equivFin α c₁ : ℕ) : ℝ) =
      a * ((Fintype.equivFin α c₂ : ℕ) : ℝ) :=
    (div_left_inj₀ hden).mp (add_left_cancel heq)
  have hcast : ((Fintype.equivFin α c₁ : ℕ) : ℝ) = ((Fintype.equivFin α c₂ : ℕ) : ℝ) :=
    mul_left_cancel₀ ha.ne' hmul
  have hval : (Fintype.equivFin α c₁ : ℕ) = (Fintype.equivFin α c₂ : ℕ) := by
    exact_mod_cast hcast
  exact (Fintype.equivFin α).injective (Fin.ext hval)

/-- Every value of `coloringWeight C ha` lies in `[a, 2 * a]`. -/
theorem coloringWeight_mem_Icc {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a) (c : Set.range C) :
    coloringWeight C ha c ∈ Set.Icc a (2 * a) := by
  let _ : Finite (Sym2 V) := sym2_finite
  let _ : Fintype (Set.range C) := (Set.finite_range C).fintype
  exact weight_formula_mem_Icc ha c

/-- `coloringWeight C ha` is injective on `Set.range C`. -/
theorem coloringWeight_injective {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a) :
    Function.Injective (coloringWeight C ha) := by
  let _ : Finite (Sym2 V) := sym2_finite
  let _ : Fintype (Set.range C) := (Set.finite_range C).fintype
  exact weight_formula_injective ha

/-- Metric space structure on `V` induced by a finite complete-graph edge coloring `C` and scale
`a > 0`, assigning `0` on the diagonal and `coloringWeight C ha` in `[a, 2 * a]` off the
diagonal. -/
@[instance_reducible]
noncomputable def coloringMetricSpace {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a) : MetricSpace V := by
  classical
  let d : V → V → ℝ := fun x y ↦
    if h : x = y then 0 else coloringWeight C ha ⟨C.get x y h, Set.mem_range_self _⟩
  have hd_nonneg : ∀ x y : V, 0 ≤ d x y := fun x y ↦ by
    dsimp only [d]
    split_ifs with h
    · exact le_rfl
    · exact le_trans ha.le (coloringWeight_mem_Icc C ha _).1
  refine
    { dist := d
      dist_self := fun x ↦ by simp [d]
      dist_comm := fun x y ↦ by
        dsimp only [d]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · congr 1; apply Subtype.ext; exact (C.get_comm x y h2).symm
      dist_triangle := fun x y z ↦ by
        by_cases hxz : x = z
        · subst hxz
          have h0 : d x x = 0 := by simp [d]
          rw [h0]
          exact add_nonneg (hd_nonneg x y) (hd_nonneg y x)
        · by_cases hxy : x = y
          · subst hxy; simp [d, hxz]
          · by_cases hyz : y = z
            · subst hyz; simp [d, hxz]
            · have hxzm : d x z ≤ 2 * a := by
                simp only [d, hxz, ↓reduceDIte]
                exact (coloringWeight_mem_Icc C ha _).2
              have hxym : a ≤ d x y := by
                simp only [d, hxy, ↓reduceDIte]
                exact (coloringWeight_mem_Icc C ha _).1
              have hyzm : a ≤ d y z := by
                simp only [d, hyz, ↓reduceDIte]
                exact (coloringWeight_mem_Icc C ha _).1
              linarith
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        by_contra hne
        have hpos : a ≤ d x y := by
          simp only [d, hne, ↓reduceDIte]
          exact (coloringWeight_mem_Icc C ha _).1
        linarith }

/-- Off-diagonal distance formula for `coloringMetricSpace C ha`. -/
theorem coloringMetricSpace_dist_ne {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a) {x y : V} (h : x ≠ y) :
    let _ := coloringMetricSpace C ha
    dist x y = coloringWeight C ha ⟨C.get x y h, Set.mem_range_self _⟩ := by
  classical
  dsimp only [coloringMetricSpace]
  change (if h' : x = y then 0 else coloringWeight C ha ⟨C.get x y h', _⟩) = _
  simp only [h, ↓reduceDIte]

/-- Equality of distances in `coloringMetricSpace C ha` for two non-equal pairs holds iff their
edge colors agree in `C`. -/
theorem coloringMetricSpace_dist_eq_iff {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a)
    {x₁ y₁ x₂ y₂ : V} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    let _ := coloringMetricSpace C ha
    dist x₁ y₁ = dist x₂ y₂ ↔ C.get x₁ y₁ h₁ = C.get x₂ y₂ h₂ := by
  dsimp only
  let _ := coloringMetricSpace C ha
  rw [coloringMetricSpace_dist_ne C ha h₁, coloringMetricSpace_dist_ne C ha h₂]
  constructor
  · intro heq; exact congrArg Subtype.val (coloringWeight_injective C ha heq)
  · intro heq; congr 1; exact Subtype.ext heq

/-- Under `coloringMetricSpace C ha`, $k$-homogeneity as a metric space coincides with
$k$-homogeneity of the edge coloring `C`. -/
theorem isHomogeneousOfDegree_coloringMetricSpace_iff {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    let _ := coloringMetricSpace C ha
    IsHomogeneousOfDegree V k ↔ IsColoringHomogeneousOfDegree C k := by
  dsimp only
  let _ := coloringMetricSpace C ha
  constructor
  · intro hX A B f hfin hcard hpres
    let fIso : A ≃ᵢ B :=
      { toEquiv := f
        isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
          by_cases h : (a₁ : V) = a₂
          · have ha_eq : a₁ = a₂ := Subtype.ext h; subst ha_eq; simp
          · have hfne : (f a₁ : V) ≠ (f a₂ : V) :=
              Subtype.coe_ne_coe.mpr (f.injective.ne (Subtype.coe_ne_coe.mp h))
            exact (coloringMetricSpace_dist_eq_iff C ha hfne h).mpr (hpres a₁ a₂ h) }
    obtain ⟨F, hF⟩ := hX A B fIso hfin hcard
    have hAut : IsColoringAut C F.toEquiv := (isColoringAut_iff C F.toEquiv).mpr fun x y hxy ↦
      (coloringMetricSpace_dist_eq_iff C ha (F.injective.ne hxy) hxy).mp (F.dist_eq x y)
    exact ⟨F.toEquiv, hAut, hF⟩
  · intro hC A B f hfin hcard
    have hpres : ∀ (a₁ a₂ : A) (h : (a₁ : V) ≠ a₂),
        C.get (f a₁).1 (f a₂).1
            (Subtype.coe_ne_coe.mpr (f.injective.ne (Subtype.coe_ne_coe.mp h))) =
          C.get a₁.1 a₂.1 h := fun a₁ a₂ h ↦ by
      have hfne : (f a₁ : V) ≠ (f a₂ : V) :=
        Subtype.coe_ne_coe.mpr (f.injective.ne (Subtype.coe_ne_coe.mp h))
      exact (coloringMetricSpace_dist_eq_iff C ha hfne h).mp (f.dist_eq a₁ a₂)
    obtain ⟨g, hg, hgf⟩ := hC A B f.toEquiv hfin hcard hpres
    have hdist : ∀ x y : V, dist (g x) (g y) = dist x y := fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy; simp
      · exact (coloringMetricSpace_dist_eq_iff C ha (g.injective.ne hxy) hxy).mpr
          ((isColoringAut_iff C g).mp hg hxy)
    exact ⟨{ toEquiv := g, isometry_toFun := Isometry.of_dist_eq hdist }, hgf⟩

/-- Under `coloringMetricSpace C ha`, $1$-homogeneity as a metric space coincides with
vertex-transitivity of `C`. -/
theorem isHomogeneousOfDegree_one_coloringMetricSpace_iff {V K : Type*} [Finite V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a) :
    let _ := coloringMetricSpace C ha
    IsHomogeneousOfDegree V 1 ↔ IsVertexTransitiveColoring C :=
  (isHomogeneousOfDegree_coloringMetricSpace_iff C ha 1).trans
    (isColoringHomogeneousOfDegree_one_iff_isVertexTransitiveColoring C)

/-- On any finite nonempty vertex set, `distCard` of `coloringMetricSpace C ha` equals one plus
the number of edge colors used by `C`. -/
theorem distCard_coloringMetricSpace {V K : Type*} [Finite V] [Nonempty V]
    (C : SimpleGraph.TopEdgeLabeling V K) {a : ℝ} (ha : 0 < a) :
    let _ := coloringMetricSpace C ha
    distCard V = (Set.range C).ncard + 1 := by
  dsimp only
  let _ := coloringMetricSpace C ha
  let w : Set.range C → ℝ := coloringWeight C ha
  have _ : Finite (Sym2 V) := sym2_finite
  have _ : Finite (Set.range C) := (Set.finite_range C).to_subtype
  have hD : distSet V = insert (0 : ℝ) (Set.range w) := by
    ext r
    simp only [mem_distSet, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨x, y, rfl⟩
      by_cases hxy : x = y
      · left; subst hxy; exact dist_self x
      · right
        refine ⟨⟨C.get x y hxy, Set.mem_range_self _⟩, ?_⟩
        exact (coloringMetricSpace_dist_ne C ha hxy).symm
    · rintro (rfl | ⟨⟨c, e, rfl⟩, rfl⟩)
      · obtain ⟨x⟩ := ‹Nonempty V›; exact ⟨x, x, dist_self x⟩
      · obtain ⟨e_val, he⟩ := e
        induction e_val using Sym2.inductionOn with
        | hf x y =>
          have hxy : x ≠ y := he
          exact ⟨x, y, coloringMetricSpace_dist_ne C ha hxy⟩
  have h0_not : (0 : ℝ) ∉ Set.range w := by
    rintro ⟨c, hc⟩
    have hm := (coloringWeight_mem_Icc C ha c).1
    linarith
  have hw_fin : (Set.range w).Finite := Set.finite_range w
  have hc_fin : (Set.range C).Finite := Set.finite_range C
  rw [distCard_def, hD, Set.ncard_insert_of_notMem h0_not hw_fin,
    Set.ncard_range_of_injective (coloringWeight_injective C ha), Nat.card_coe_set_eq]

/-- Any $k$-homogeneous complete-graph edge coloring on a finite nonempty $n$-vertex set uses
at most $\Delta_k(n)$ colors (counting the diagonal color). -/
theorem ncard_range_add_one_le_deltaHom {V K : Type*} [Finite V] [Nonempty V] {k n : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V K) (hcard : Nat.card V = n)
    (hhom : IsColoringHomogeneousOfDegree C k) :
    (Set.range C).ncard + 1 ≤ deltaHom k n := by
  have hn : 0 < n := by
    have _ : Fintype V := Fintype.ofFinite V
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  let _ := coloringMetricSpace C one_pos
  have hVhom : IsHomogeneousOfDegree V k :=
    (isHomogeneousOfDegree_coloringMetricSpace_iff C one_pos k).mpr hhom
  have hle := distCard_le_deltaHom hn hcard hVhom
  rwa [distCard_coloringMetricSpace C one_pos] at hle

/-- Reformulation of $\Delta_k(n)$ as the maximal number of colors in a $k$-homogeneous coloring
of the complete graph on `Fin n`. -/
theorem deltaHom_eq_sSup_topEdgeLabeling {k n : ℕ} (hn : 0 < n) :
    deltaHom k n = sSup {m : ℕ | ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) ℝ,
      IsColoringHomogeneousOfDegree C k ∧ (Set.range C).ncard + 1 = m} := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hbdd : BddAbove {m : ℕ | ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) ℝ,
      IsColoringHomogeneousOfDegree C k ∧ (Set.range C).ncard + 1 = m} := by
    refine ⟨deltaHom k n, ?_⟩
    rintro m ⟨C, hC, rfl⟩
    exact ncard_range_add_one_le_deltaHom C (Nat.card_fin n) hC
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := k) hn
  let _ := m
  let C := metricEdgeLabeling (Fin n)
  have hC : IsColoringHomogeneousOfDegree C k :=
    (isColoringHomogeneousOfDegree_metricEdgeLabeling_iff k).mpr hm
  have hcardC : (Set.range C).ncard + 1 = deltaHom k n := by
    rw [← distCard_eq_ncard_range_metricEdgeLabeling_add_one, hd]
  have hmem : deltaHom k n ∈ {m : ℕ | ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) ℝ,
      IsColoringHomogeneousOfDegree C k ∧ (Set.range C).ncard + 1 = m} :=
    ⟨C, hC, hcardC⟩
  exact le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨deltaHom k n, hmem⟩ fun d ⟨C', hC', hd'⟩ ↦
    hd' ▸ ncard_range_add_one_le_deltaHom C' (Nat.card_fin n) hC')

/-- For every $n > 0$, $\Delta_1(n)$ equals the maximal number of colors used by a
vertex-transitive edge coloring of `SimpleGraph.completeGraph (Fin n)`. -/
theorem deltaHom_one_eq_sSup_topEdgeLabeling {n : ℕ} (hn : 0 < n) :
    deltaHom 1 n = sSup {m : ℕ | ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) ℝ,
      IsVertexTransitiveColoring C ∧ (Set.range C).ncard + 1 = m} := by
  rw [deltaHom_eq_sSup_topEdgeLabeling hn]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, isColoringHomogeneousOfDegree_one_iff_isVertexTransitiveColoring]

end CompleteGraphColorings

end Papers.arxiv_2305_03163
