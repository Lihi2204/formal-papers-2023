module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v2), https://arxiv.org/abs/2305.05860v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

/-!
# Crossimplicial Bicomplexes, Two-Layer Networks, and Multicomplexes

Foundations of crossimplicial bicomplexes (CSBs), their canonical order isomorphism with abstract
simplicial complexes on `V₁ ⊕ V₂`, intralayer simplicial complexes and fibers, combinatorial
dimension and `n`-skeleta, two-layered networks and cross-clique bicomplexes, and crossimplicial
multicomplexes (CSMs).

## Main declarations

- `Papers.arxiv_2305_05860.CrossBicomplex`, `CrossBicomplex.swap`,
  `CrossBicomplex.orderIsoAbstractSimplicialComplex`, `CrossBicomplex.Cell`,
  `CrossBicomplex.topComplex`, `CrossBicomplex.botComplex`, `CrossBicomplex.topGraph`,
  `CrossBicomplex.botGraph`, `CrossBicomplex.topFiberComplex`,
  `CrossBicomplex.botFiberComplex`, `CrossBicomplex.crossDim`, `CrossBicomplex.skeleton`.
- `Papers.arxiv_2305_05860.TwoLayerNetwork`, `Papers.arxiv_2305_05860.IsCrossClique`,
  `Papers.arxiv_2305_05860.crossCliqueBicomplex`,
  `Papers.arxiv_2305_05860.CrossMulticomplex`, `CrossMulticomplex.IsUndirected`,
  `CrossMulticomplex.ofUpper`.

## Source correspondence

- `csmc.tex`: crossimplices, CSBs, intralayer complexes, dimension, `n`-skeleton, 2-layered
  networks and cross-clique bicomplexes, and CSMs.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2305_05860

/-! ### 1. Crossimplicial bicomplexes and comparison with `AbstractSimplicialComplex` -/

/-- An abstract crossimplicial bicomplex (CSB) on vertex types `V₁` and `V₂`: a downward-closed
collection of nonempty finite vertex pairs `(σ₁, σ₂) : Finset V₁ × Finset V₂` containing all
intralayer vertex singletons `({v}, ∅)` and `(∅, {v})`. -/
@[ext]
structure CrossBicomplex (V₁ : Type*) (V₂ : Type*) where
  /-- The underlying set of crossimplices `(σ₁, σ₂)`. -/
  simplices : Set (Finset V₁ × Finset V₂)
  /-- Every crossimplex has at least one vertex in `V₁` or `V₂`. -/
  nonempty_of_mem : ∀ {a : Finset V₁ × Finset V₂}, a ∈ simplices → a.1.Nonempty ∨ a.2.Nonempty
  /-- Nonempty sub-pairs of a crossimplex are crossimplices. -/
  subset_mem : ∀ {a b : Finset V₁ × Finset V₂}, a ∈ simplices →
    b.1 ⊆ a.1 → b.2 ⊆ a.2 → (b.1.Nonempty ∨ b.2.Nonempty) → b ∈ simplices
  /-- Every vertex in `V₁` spans a `(0, -1)`-crossimplex. -/
  inl_singleton_mem : ∀ v : V₁, ({v}, ∅) ∈ simplices
  /-- Every vertex in `V₂` spans a `(-1, 0)`-crossimplex. -/
  inr_singleton_mem : ∀ v : V₂, (∅, {v}) ∈ simplices

namespace CrossBicomplex

section BasicAPI

variable {V₁ V₂ : Type*}

instance : SetLike (CrossBicomplex V₁ V₂) (Finset V₁ × Finset V₂) where
  coe X := X.simplices
  coe_injective _ _ h := CrossBicomplex.ext h

instance : LE (CrossBicomplex V₁ V₂) where
  le X Y := X.simplices ⊆ Y.simplices

instance : LT (CrossBicomplex V₁ V₂) where
  lt X Y := X.simplices ⊂ Y.simplices

instance : PartialOrder (CrossBicomplex V₁ V₂) :=
  PartialOrder.lift (fun X : CrossBicomplex V₁ V₂ ↦ X.simplices)
    (fun _ _ h ↦ CrossBicomplex.ext h)

/-- Definitional characterization of `X ≤ Y` for crossimplicial bicomplexes. -/
theorem le_def {X Y : CrossBicomplex V₁ V₂} : X ≤ Y ↔ ∀ a ∈ X, a ∈ Y :=
  Iff.rfl

/-- Membership characterization for `X : CrossBicomplex V₁ V₂`. -/
@[simp, grind =]
theorem mem_simplices_iff {X : CrossBicomplex V₁ V₂} {a : Finset V₁ × Finset V₂} :
    a ∈ X.simplices ↔ a ∈ X :=
  Iff.rfl

/-- A crossimplex `a ∈ X` is maximal if no strictly larger crossimplex in `X` contains it. -/
def IsMaximal (X : CrossBicomplex V₁ V₂) (a : Finset V₁ × Finset V₂) : Prop :=
  a ∈ X ∧ ∀ b ∈ X, a.1 ⊆ b.1 → a.2 ⊆ b.2 → b = a

/-- Definitional equation for `CrossBicomplex.IsMaximal`. -/
theorem isMaximal_def (X : CrossBicomplex V₁ V₂) (a : Finset V₁ × Finset V₂) :
    X.IsMaximal a ↔ a ∈ X ∧ ∀ b ∈ X, a.1 ⊆ b.1 → a.2 ⊆ b.2 → b = a :=
  Iff.rfl

/-- Swap the top and bottom layers of a crossimplicial bicomplex. -/
def swap (X : CrossBicomplex V₁ V₂) : CrossBicomplex V₂ V₁ where
  simplices := {p | (p.2, p.1) ∈ X}
  nonempty_of_mem h := (X.nonempty_of_mem h).symm
  subset_mem h h1 h2 hne := X.subset_mem h h2 h1 hne.symm
  inl_singleton_mem v := X.inr_singleton_mem v
  inr_singleton_mem v := X.inl_singleton_mem v

/-- Definitional characterization of membership in `X.swap`. -/
@[simp, grind =]
theorem mem_swap_iff {X : CrossBicomplex V₁ V₂} {p : Finset V₂ × Finset V₁} :
    p ∈ X.swap ↔ (p.2, p.1) ∈ X :=
  Iff.rfl

/-- Swapping layers twice recovers the original bicomplex. -/
@[simp]
theorem swap_swap (X : CrossBicomplex V₁ V₂) : X.swap.swap = X := by
  ext p; simp

/-- The discrete CSB containing only isolated layer vertices. -/
instance : Bot (CrossBicomplex V₁ V₂) where
  bot :=
    { simplices := {a | (∃ v : V₁, a = ({v}, ∅)) ∨ (∃ v : V₂, a = (∅, {v}))}
      nonempty_of_mem := by
        rintro a (⟨v, rfl⟩ | ⟨v, rfl⟩)
        · exact Or.inl (singleton_nonempty v)
        · exact Or.inr (singleton_nonempty v)
      subset_mem := by
        rintro a b (⟨v, rfl⟩ | ⟨v, rfl⟩) hb1 hb2 hne
        · rw [Finset.subset_singleton_iff] at hb1
          rw [Finset.subset_empty] at hb2
          rcases hb1 with h1 | h1
          · rcases hne with hn1 | hn2
            · rw [h1] at hn1; exact absurd hn1 (by simp)
            · rw [hb2] at hn2; exact absurd hn2 (by simp)
          · exact Or.inl ⟨v, Prod.ext h1 hb2⟩
        · rw [Finset.subset_empty] at hb1
          rw [Finset.subset_singleton_iff] at hb2
          rcases hb2 with h2 | h2
          · rcases hne with hn1 | hn2
            · rw [hb1] at hn1; exact absurd hn1 (by simp)
            · rw [h2] at hn2; exact absurd hn2 (by simp)
          · exact Or.inr ⟨v, Prod.ext hb1 h2⟩
      inl_singleton_mem := fun v ↦ Or.inl ⟨v, rfl⟩
      inr_singleton_mem := fun v ↦ Or.inr ⟨v, rfl⟩ }

/-- The full CSB on `V₁` and `V₂` containing every nonempty pair `(σ₁, σ₂)`. -/
instance : Top (CrossBicomplex V₁ V₂) where
  top :=
    { simplices := {a | a.1.Nonempty ∨ a.2.Nonempty}
      nonempty_of_mem := fun h ↦ h
      subset_mem := fun _ _ _ hne ↦ hne
      inl_singleton_mem := fun v ↦ Or.inl (singleton_nonempty v)
      inr_singleton_mem := fun v ↦ Or.inr (singleton_nonempty v) }

/-- Membership in `⊤ : CrossBicomplex V₁ V₂`. -/
@[simp, grind =]
theorem mem_top_iff {a : Finset V₁ × Finset V₂} :
    a ∈ (⊤ : CrossBicomplex V₁ V₂) ↔ a.1.Nonempty ∨ a.2.Nonempty :=
  Iff.rfl

end BasicAPI

end CrossBicomplex

end Papers.arxiv_2305_05860

end

end

public section

noncomputable section

open Finset

namespace Papers.arxiv_2305_05860

namespace CrossBicomplex

section OrderIsoSection

variable {V₁ V₂ : Type*}

private def pairToSum [DecidableEq V₁] [DecidableEq V₂] (p : Finset V₁ × Finset V₂) :
    Finset (V₁ ⊕ V₂) :=
  p.1.image Sum.inl ∪ p.2.image Sum.inr

private def sumToPair (σ : Finset (V₁ ⊕ V₂)) : Finset V₁ × Finset V₂ :=
  (σ.preimage Sum.inl Sum.inl_injective.injOn, σ.preimage Sum.inr Sum.inr_injective.injOn)

private theorem sumToPair_pairToSum [DecidableEq V₁] [DecidableEq V₂]
    (p : Finset V₁ × Finset V₂) : sumToPair (pairToSum p) = p := by
  ext x <;> simp [sumToPair, pairToSum]

private theorem pairToSum_sumToPair [DecidableEq V₁] [DecidableEq V₂]
    (σ : Finset (V₁ ⊕ V₂)) : pairToSum (sumToPair σ) = σ := by
  ext x
  cases x with
  | inl v => simp [sumToPair, pairToSum]
  | inr v => simp [sumToPair, pairToSum]

private theorem pairToSum_subset_iff [DecidableEq V₁] [DecidableEq V₂]
    {a b : Finset V₁ × Finset V₂} :
    pairToSum b ⊆ pairToSum a ↔ b.1 ⊆ a.1 ∧ b.2 ⊆ a.2 := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have := h (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      simpa [pairToSum] using this
    · have := h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      simpa [pairToSum] using this
  · rintro ⟨h1, h2⟩ x hx
    simp only [pairToSum, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inl ⟨v, h1 hv, rfl⟩
    · exact Or.inr ⟨v, h2 hv, rfl⟩

/-- Canonical order isomorphism between crossimplicial bicomplexes on `(V₁, V₂)` and
abstract simplicial complexes on the disjoint sum `V₁ ⊕ V₂`. -/
def orderIsoAbstractSimplicialComplex (V₁ : Type*) (V₂ : Type*) :
    CrossBicomplex V₁ V₂ ≃o AbstractSimplicialComplex (V₁ ⊕ V₂) :=
  let d₁ : DecidableEq V₁ := Classical.decEq V₁
  let d₂ : DecidableEq V₂ := Classical.decEq V₂
  { toFun := fun X ↦
      { faces := pairToSum '' X.simplices
        isRelLowerSet_faces := by
          rintro σ ⟨a, ha, rfl⟩
          refine ⟨?_, fun {τ} hτσ hτne ↦ ?_⟩
          · rcases X.nonempty_of_mem ha with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact ⟨Sum.inl v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)⟩
            · exact ⟨Sum.inr v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
          · have hsub : (sumToPair τ).1 ⊆ a.1 ∧ (sumToPair τ).2 ⊆ a.2 := by
              rw [← pairToSum_subset_iff, pairToSum_sumToPair]
              exact hτσ
            have hne : (sumToPair τ).1.Nonempty ∨ (sumToPair τ).2.Nonempty := by
              obtain ⟨x, hx⟩ := hτne
              cases x with
              | inl v => exact Or.inl ⟨v, by simpa [sumToPair] using hx⟩
              | inr v => exact Or.inr ⟨v, by simpa [sumToPair] using hx⟩
            exact ⟨sumToPair τ, X.subset_mem ha hsub.1 hsub.2 hne, pairToSum_sumToPair τ⟩
        singleton_mem := fun v ↦ by
          cases v with
          | inl v =>
            refine ⟨({v}, ∅), X.inl_singleton_mem v, ?_⟩
            ext x; cases x <;> simp [pairToSum]
          | inr v =>
            refine ⟨(∅, {v}), X.inr_singleton_mem v, ?_⟩
            ext x; cases x <;> simp [pairToSum] }
    invFun := fun K ↦
      { simplices := sumToPair '' K.faces
        nonempty_of_mem := by
          rintro a ⟨σ, hσ, rfl⟩
          obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
          cases x with
          | inl v => exact Or.inl ⟨v, by simpa [sumToPair] using hx⟩
          | inr v => exact Or.inr ⟨v, by simpa [sumToPair] using hx⟩
        subset_mem := by
          rintro a b ⟨σ, hσ, rfl⟩ hb1 hb2 hne
          refine ⟨pairToSum b, K.isRelLowerSet_faces.mem_of_le hσ ?_ ?_, sumToPair_pairToSum b⟩
          · rw [← pairToSum_sumToPair σ, pairToSum_subset_iff]
            exact ⟨hb1, hb2⟩
          · rcases hne with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact ⟨Sum.inl v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)⟩
            · exact ⟨Sum.inr v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
        inl_singleton_mem := fun v ↦ by
          refine ⟨{Sum.inl v}, K.singleton_mem _, ?_⟩
          ext x <;> simp [sumToPair]
        inr_singleton_mem := fun v ↦ by
          refine ⟨{Sum.inr v}, K.singleton_mem _, ?_⟩
          ext x <;> simp [sumToPair] }
    left_inv := fun X ↦ by
      ext a
      simp only [Set.mem_image, mem_simplices_iff]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        simpa [sumToPair_pairToSum] using hb
      · intro ha
        exact ⟨pairToSum a, ⟨a, ha, rfl⟩, sumToPair_pairToSum a⟩
    right_inv := fun K ↦ by
      refine SetLike.ext fun σ ↦ ?_
      change σ ∈ (pairToSum '' (sumToPair '' K.faces)) ↔ σ ∈ K
      constructor
      · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
        have hmem : τ ∈ K := hτ
        rwa [pairToSum_sumToPair]
      · intro hσ
        exact ⟨sumToPair σ, ⟨σ, hσ, rfl⟩, pairToSum_sumToPair σ⟩
    map_rel_iff' := by
      intro X Y
      constructor
      · intro h a ha
        have hmem : pairToSum a ∈ pairToSum '' Y.simplices := h ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hab⟩ := hmem
        have : b = a := by
          calc b = sumToPair (pairToSum b) := (sumToPair_pairToSum b).symm
            _ = sumToPair (pairToSum a) := congrArg sumToPair hab
            _ = a := sumToPair_pairToSum a
        exact this ▸ hb
      · intro h σ hσ
        obtain ⟨a, ha, rfl⟩ := hσ
        exact ⟨a, h ha, rfl⟩ }

/-- A pair `(σ₁, σ₂)` maps into `orderIsoAbstractSimplicialComplex V₁ V₂ X` iff `(σ₁, σ₂) ∈ X`. -/
@[simp]
theorem mem_orderIsoAbstractSimplicialComplex_iff [DecidableEq V₁] [DecidableEq V₂]
    {X : CrossBicomplex V₁ V₂} {σ₁ : Finset V₁} {σ₂ : Finset V₂} :
    (σ₁.image Sum.inl ∪ σ₂.image Sum.inr) ∈ orderIsoAbstractSimplicialComplex V₁ V₂ X ↔
      (σ₁, σ₂) ∈ X := by
  have hsum : sumToPair (σ₁.image Sum.inl ∪ σ₂.image Sum.inr) = (σ₁, σ₂) := by
    ext x <;> simp [sumToPair]
  change (σ₁.image Sum.inl ∪ σ₂.image Sum.inr) ∈
      ((@pairToSum V₁ V₂ (Classical.decEq V₁) (Classical.decEq V₂)) '' X.simplices) ↔ _
  constructor
  · rintro ⟨a, ha, hea⟩
    have haeq : a = (σ₁, σ₂) := by
      calc a = sumToPair (@pairToSum V₁ V₂ (Classical.decEq V₁) (Classical.decEq V₂) a) :=
            (@sumToPair_pairToSum V₁ V₂ (Classical.decEq V₁) (Classical.decEq V₂) a).symm
        _ = sumToPair (σ₁.image Sum.inl ∪ σ₂.image Sum.inr) := congrArg sumToPair hea
        _ = (σ₁, σ₂) := hsum
    exact haeq ▸ ha
  · intro h
    refine ⟨(σ₁, σ₂), h, ?_⟩
    ext x
    cases x <;> simp [pairToSum]

end OrderIsoSection

end CrossBicomplex

end Papers.arxiv_2305_05860

end

end

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2305_05860

namespace CrossBicomplex

section BasicAPI

variable {V₁ V₂ : Type*}

/-- The set `X_{k,l}` of `(k, l)`-crossimplices of `X` for integers `k, l : ℤ`. For `k = l = -1`
or `k < -1` or `l < -1`, this set is empty. -/
def crossimplices (X : CrossBicomplex V₁ V₂) (k l : ℤ) : Set (Finset V₁ × Finset V₂) :=
  {a | a ∈ X ∧ (a.1.card : ℤ) = k + 1 ∧ (a.2.card : ℤ) = l + 1}

/-- Membership characterization for `X.crossimplices k l`. -/
@[simp, grind =]
theorem mem_crossimplices_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ}
    {a : Finset V₁ × Finset V₂} :
    a ∈ X.crossimplices k l ↔ a ∈ X ∧ (a.1.card : ℤ) = k + 1 ∧ (a.2.card : ℤ) = l + 1 :=
  Iff.rfl

/-- The set `X_{-1,-1}` is empty. -/
@[simp]
theorem crossimplices_neg_one_neg_one (X : CrossBicomplex V₁ V₂) :
    X.crossimplices (-1) (-1) = ∅ := by
  ext a
  simp only [mem_crossimplices_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha h1 h2
  rcases X.nonempty_of_mem ha with hn1 | hn2
  · have := Finset.card_pos.mpr hn1; omega
  · have := Finset.card_pos.mpr hn2; omega

/-- The type of `(k, l)`-crossimplices (`(k, l)`-cells) of `X`. -/
abbrev Cell (X : CrossBicomplex V₁ V₂) (k l : ℤ) : Type _ :=
  {a : Finset V₁ × Finset V₂ // a ∈ X.crossimplices k l}

/-- Two `(k, l)`-cells with the same underlying finset pair are equal. -/
@[ext]
theorem Cell.ext {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a b : X.Cell k l}
    (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- The type `X.Cell (-1) (-1)` is empty. -/
instance (X : CrossBicomplex V₁ V₂) : IsEmpty (X.Cell (-1) (-1)) :=
  ⟨fun a ↦ by
    obtain ⟨ha, h1, h2⟩ := a.2
    rcases X.nonempty_of_mem ha with hn1 | hn2
    · have := Finset.card_pos.mpr hn1; omega
    · have := Finset.card_pos.mpr hn2; omega⟩

/-- The type `X.Cell k l` is empty whenever `k < -1` or `l < -1`. -/
theorem isEmpty_cell_of_lt {X : CrossBicomplex V₁ V₂} {k l : ℤ} (h : k < -1 ∨ l < -1) :
    IsEmpty (X.Cell k l) :=
  ⟨fun a ↦ by
    obtain ⟨_, h1, h2⟩ := a.2
    rcases h with hk | hl <;> omega⟩

/-- Finite types `V₁` and `V₂` make `X.Cell k l` finite for every `k, l : ℤ`. -/
instance instFiniteCell [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂) (k l : ℤ) :
    Finite (X.Cell k l) := by
  classical
  let := Fintype.ofFinite V₁
  let := Fintype.ofFinite V₂
  exact Subtype.finite

/-- The `(0, -1)`-cells of `X` are in canonical bijection with `V₁`. -/
def cellZeroNegOneEquiv (X : CrossBicomplex V₁ V₂) : X.Cell 0 (-1) ≃ V₁ where
  toFun a := (Finset.card_eq_one.mp
    (by have h := a.2; simp only [mem_crossimplices_iff] at h; omega : a.1.1.card = 1)).choose
  invFun v := ⟨({v}, ∅), X.inl_singleton_mem v, by simp, by simp⟩
  left_inv a := by
    apply Cell.ext
    have ha := a.2
    simp only [mem_crossimplices_iff] at ha
    have h1 := (Finset.card_eq_one.mp (by omega : a.1.1.card = 1)).choose_spec
    have hc2 : a.1.2 = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Prod.ext h1.symm hc2.symm
  right_inv v :=
    (Finset.singleton_injective
      (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec).symm

/-- Evaluation of `(X.cellZeroNegOneEquiv).symm v` is `({v}, ∅)`. -/
@[simp]
theorem cellZeroNegOneEquiv_symm_apply (X : CrossBicomplex V₁ V₂) (v : V₁) :
    ((X.cellZeroNegOneEquiv).symm v).1 = ({v}, ∅) :=
  rfl

/-- Characterization of `X.cellZeroNegOneEquiv a` via singleton membership. -/
@[simp]
theorem cellZeroNegOneEquiv_apply_eq_iff {X : CrossBicomplex V₁ V₂} {a : X.Cell 0 (-1)}
    {v : V₁} : X.cellZeroNegOneEquiv a = v ↔ a.1 = ({v}, ∅) := by
  constructor
  · rintro rfl
    exact congrArg Subtype.val ((X.cellZeroNegOneEquiv).symm_apply_apply a).symm
  · intro h
    have ha : a = (X.cellZeroNegOneEquiv).symm v := Cell.ext h
    rw [ha, Equiv.apply_symm_apply]

/-- The `(-1, 0)`-cells of `X` are in canonical bijection with `V₂`. -/
def cellNegOneZeroEquiv (X : CrossBicomplex V₁ V₂) : X.Cell (-1) 0 ≃ V₂ where
  toFun a := (Finset.card_eq_one.mp
    (by have h := a.2; simp only [mem_crossimplices_iff] at h; omega : a.1.2.card = 1)).choose
  invFun v := ⟨(∅, {v}), X.inr_singleton_mem v, by simp, by simp⟩
  left_inv a := by
    apply Cell.ext
    have ha := a.2
    simp only [mem_crossimplices_iff] at ha
    have hc1 : a.1.1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have h2 := (Finset.card_eq_one.mp (by omega : a.1.2.card = 1)).choose_spec
    exact Prod.ext hc1.symm h2.symm
  right_inv v :=
    (Finset.singleton_injective
      (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec).symm

/-- Evaluation of `(X.cellNegOneZeroEquiv).symm v` is `(∅, {v})`. -/
@[simp]
theorem cellNegOneZeroEquiv_symm_apply (X : CrossBicomplex V₁ V₂) (v : V₂) :
    ((X.cellNegOneZeroEquiv).symm v).1 = (∅, {v}) :=
  rfl

/-- Characterization of `X.cellNegOneZeroEquiv a` via singleton membership. -/
@[simp]
theorem cellNegOneZeroEquiv_apply_eq_iff {X : CrossBicomplex V₁ V₂} {a : X.Cell (-1) 0}
    {v : V₂} : X.cellNegOneZeroEquiv a = v ↔ a.1 = (∅, {v}) := by
  constructor
  · rintro rfl
    exact congrArg Subtype.val ((X.cellNegOneZeroEquiv).symm_apply_apply a).symm
  · intro h
    have ha : a = (X.cellNegOneZeroEquiv).symm v := Cell.ext h
    rw [ha, Equiv.apply_symm_apply]

/-- The `(0, 0)`-cells (cross-edges) of `X` correspond to pairs `(v₁, v₂) : V₁ × V₂` with
`({v₁}, {v₂}) ∈ X`. -/
def cellZeroZeroEquiv (X : CrossBicomplex V₁ V₂) :
    X.Cell 0 0 ≃ {p : V₁ × V₂ // ({p.1}, {p.2}) ∈ X} where
  toFun a :=
    let v₁ := (Finset.card_eq_one.mp
      (by have h := a.2; simp only [mem_crossimplices_iff] at h; omega : a.1.1.card = 1)).choose
    let v₂ := (Finset.card_eq_one.mp
      (by have h := a.2; simp only [mem_crossimplices_iff] at h; omega : a.1.2.card = 1)).choose
    ⟨(v₁, v₂), by
      have ha := a.2
      simp only [mem_crossimplices_iff] at ha
      have h1 := (Finset.card_eq_one.mp (by omega : a.1.1.card = 1)).choose_spec
      have h2 := (Finset.card_eq_one.mp (by omega : a.1.2.card = 1)).choose_spec
      have hpair : ({v₁}, {v₂}) = a.1 := Prod.ext h1.symm h2.symm
      exact hpair ▸ ha.1⟩
  invFun p := ⟨({p.1.1}, {p.1.2}), p.2, by simp, by simp⟩
  left_inv a := by
    apply Cell.ext
    have ha := a.2
    simp only [mem_crossimplices_iff] at ha
    have h1 := (Finset.card_eq_one.mp (by omega : a.1.1.card = 1)).choose_spec
    have h2 := (Finset.card_eq_one.mp (by omega : a.1.2.card = 1)).choose_spec
    exact Prod.ext h1.symm h2.symm
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext
      (Finset.singleton_injective
        (Finset.card_eq_one.mp (Finset.card_singleton p.1.1)).choose_spec).symm
      (Finset.singleton_injective
        (Finset.card_eq_one.mp (Finset.card_singleton p.1.2)).choose_spec).symm

/-- Evaluation of `(X.cellZeroZeroEquiv).symm p` is `({p.1.1}, {p.1.2})`. -/
@[simp]
theorem cellZeroZeroEquiv_symm_apply (X : CrossBicomplex V₁ V₂)
    (p : {p : V₁ × V₂ // ({p.1}, {p.2}) ∈ X}) :
    ((X.cellZeroZeroEquiv).symm p).1 = ({p.1.1}, {p.1.2}) :=
  rfl

/-- Characterization of `(X.cellZeroZeroEquiv a).1` via singleton pairs. -/
@[simp]
theorem cellZeroZeroEquiv_apply_eq_iff {X : CrossBicomplex V₁ V₂} {a : X.Cell 0 0}
    {p : V₁ × V₂} : (X.cellZeroZeroEquiv a).1 = p ↔ a.1 = ({p.1}, {p.2}) := by
  constructor
  · rintro rfl
    have h := congrArg Subtype.val ((X.cellZeroZeroEquiv).symm_apply_apply a).symm
    exact h
  · intro h
    have hp : ({p.1}, {p.2}) ∈ X := h ▸ a.2.1
    have ha : a = (X.cellZeroZeroEquiv).symm ⟨p, hp⟩ := Cell.ext h
    rw [ha, Equiv.apply_symm_apply]


/-- Top intralayer simplicial complex `X_{\bullet, -1}` on `V₁`. -/
def topComplex (X : CrossBicomplex V₁ V₂) : AbstractSimplicialComplex V₁ where
  faces := {σ | (σ, ∅) ∈ X}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨?_, fun {τ} hτσ hτne ↦ X.subset_mem hσ hτσ (Finset.Subset.refl _) (Or.inl hτne)⟩
    rcases X.nonempty_of_mem hσ with hne | hne
    · exact hne
    · exact absurd hne (by simp)
  singleton_mem := X.inl_singleton_mem

/-- Membership characterization for `X.topComplex`. -/
@[simp, grind =]
theorem mem_topComplex_iff {X : CrossBicomplex V₁ V₂} {σ : Finset V₁} :
    σ ∈ X.topComplex ↔ (σ, ∅) ∈ X :=
  Iff.rfl

/-- Bottom intralayer simplicial complex `X_{-1, \bullet}` on `V₂`. -/
def botComplex (X : CrossBicomplex V₁ V₂) : AbstractSimplicialComplex V₂ :=
  X.swap.topComplex

/-- Membership characterization for `X.botComplex`. -/
@[simp, grind =]
theorem mem_botComplex_iff {X : CrossBicomplex V₁ V₂} {τ : Finset V₂} :
    τ ∈ X.botComplex ↔ (∅, τ) ∈ X :=
  Iff.rfl

/-- Top intralayer `1`-skeleton graph `X_{1, -1}` on `V₁`. -/
def topGraph (X : CrossBicomplex V₁ V₂) : SimpleGraph V₁ :=
  X.topComplex.oneSkeleton

/-- Adjacency characterization in `X.topGraph`. -/
@[simp, grind =]
theorem topGraph_adj [DecidableEq V₁] {X : CrossBicomplex V₁ V₂} {u v : V₁} :
    X.topGraph.Adj u v ↔ u ≠ v ∧ ({u, v}, ∅) ∈ X := by
  simp [topGraph]

/-- Bottom intralayer `1`-skeleton graph `X_{-1, 1}` on `V₂`. -/
def botGraph (X : CrossBicomplex V₁ V₂) : SimpleGraph V₂ :=
  X.botComplex.oneSkeleton

/-- Adjacency characterization in `X.botGraph`. -/
@[simp, grind =]
theorem botGraph_adj [DecidableEq V₂] {X : CrossBicomplex V₁ V₂} {u v : V₂} :
    X.botGraph.Adj u v ↔ u ≠ v ∧ (∅, {u, v}) ∈ X := by
  simp [botGraph]

/-- Two intralayer simplices `σ ∈ X_{\bullet, -1}` and `τ ∈ X_{-1, \bullet}` are interconnected
(`σ ~ τ`) if `(σ, τ) ∈ X`. -/
def Interconnected (X : CrossBicomplex V₁ V₂) (σ : Finset V₁) (τ : Finset V₂) : Prop :=
  (σ, τ) ∈ X

/-- Definitional equation for `CrossBicomplex.Interconnected`. -/
@[simp, grind =]
theorem interconnected_iff {X : CrossBicomplex V₁ V₂} {σ : Finset V₁} {τ : Finset V₂} :
    X.Interconnected σ τ ↔ (σ, τ) ∈ X :=
  Iff.rfl

/-- Top fiber precomplex `X_{\bullet, τ}` over a bottom face `τ : Finset V₂`. -/
def topFiberPre (X : CrossBicomplex V₁ V₂) (τ : Finset V₂) :
    PreAbstractSimplicialComplex V₁ where
  faces := {σ | σ.Nonempty ∧ (σ, τ) ∈ X}
  isRelLowerSet_faces := fun {_} h ↦
    ⟨h.1, fun {_} hsub hne ↦ ⟨hne, X.subset_mem h.2 hsub (Finset.Subset.refl _) (Or.inl hne)⟩⟩

/-- Membership characterization for `X.topFiberPre τ`. -/
@[simp, grind =]
theorem mem_topFiberPre_iff {X : CrossBicomplex V₁ V₂} {τ : Finset V₂} {σ : Finset V₁} :
    σ ∈ X.topFiberPre τ ↔ σ.Nonempty ∧ (σ, τ) ∈ X :=
  Iff.rfl

/-- Top cross-neighborhood `{v₁ : V₁ | ({v₁}, {v₂}) ∈ X}` of a bottom vertex `v₂ : V₂`. -/
def topNeighborSet (X : CrossBicomplex V₁ V₂) (v₂ : V₂) : Set V₁ :=
  {v₁ | ({v₁}, {v₂}) ∈ X}

/-- Bottom cross-neighborhood `{v₂ : V₂ | ({v₁}, {v₂}) ∈ X}` of a top vertex `v₁ : V₁`. -/
def botNeighborSet (X : CrossBicomplex V₁ V₂) (v₁ : V₁) : Set V₂ :=
  {v₂ | ({v₁}, {v₂}) ∈ X}

/-- Membership characterization for `X.topNeighborSet v₂`. -/
@[simp, grind =]
theorem mem_topNeighborSet_iff {X : CrossBicomplex V₁ V₂} {v₂ : V₂} {v₁ : V₁} :
    v₁ ∈ X.topNeighborSet v₂ ↔ ({v₁}, {v₂}) ∈ X :=
  Iff.rfl

/-- Membership characterization for `X.botNeighborSet v₁`. -/
@[simp, grind =]
theorem mem_botNeighborSet_iff {X : CrossBicomplex V₁ V₂} {v₁ : V₁} {v₂ : V₂} :
    v₂ ∈ X.botNeighborSet v₁ ↔ ({v₁}, {v₂}) ∈ X :=
  Iff.rfl

/-- Top fiber abstract simplicial complex on the cross-neighborhood `X.topNeighborSet v₂`. -/
def topFiberComplex (X : CrossBicomplex V₁ V₂) (v₂ : V₂) :
    AbstractSimplicialComplex (X.topNeighborSet v₂) where
  faces := {σ | σ.Nonempty ∧ (σ.map (Function.Embedding.subtype _), {v₂}) ∈ X}
  isRelLowerSet_faces := fun {_} h ↦
    ⟨h.1, fun {_} hsub hne ↦
      ⟨hne, X.subset_mem h.2 (Finset.map_subset_map.mpr hsub) (Finset.Subset.refl _)
        (Or.inl (Finset.map_nonempty.mpr hne))⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    rw [Finset.map_singleton]
    exact v.2

/-- Membership characterization for `X.topFiberComplex v₂`. -/
@[simp, grind =]
theorem mem_topFiberComplex_iff {X : CrossBicomplex V₁ V₂} {v₂ : V₂}
    {σ : Finset (X.topNeighborSet v₂)} :
    σ ∈ X.topFiberComplex v₂ ↔ σ.Nonempty ∧ (σ.map (Function.Embedding.subtype _), {v₂}) ∈ X :=
  Iff.rfl

/-- Bottom fiber abstract simplicial complex on the cross-neighborhood `X.botNeighborSet v₁`. -/
def botFiberComplex (X : CrossBicomplex V₁ V₂) (v₁ : V₁) :
    AbstractSimplicialComplex (X.botNeighborSet v₁) :=
  X.swap.topFiberComplex v₁

/-- Membership characterization for `X.botFiberComplex v₁`. -/
@[simp, grind =]
theorem mem_botFiberComplex_iff {X : CrossBicomplex V₁ V₂} {v₁ : V₁}
    {τ : Finset (X.botNeighborSet v₁)} :
    τ ∈ X.botFiberComplex v₁ ↔ τ.Nonempty ∧ ({v₁}, τ.map (Function.Embedding.subtype _)) ∈ X :=
  Iff.rfl

/-- Dimension of a crossimplex pair `(σ₁, σ₂)`: equals `k + l + 1` when `|σ₁| = k + 1` and
`|σ₂| = l + 1`, i.e., `(σ₁.card + σ₂.card : ℤ) - 1`. -/
def simplexDim (a : Finset V₁ × Finset V₂) : ℤ :=
  (a.1.card + a.2.card : ℤ) - 1

/-- For a `(k, l)`-cell, `simplexDim a.1 = k + l + 1`. -/
@[simp, grind =]
theorem simplexDim_cell {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    simplexDim a.1 = k + l + 1 := by
  obtain ⟨_, h1, h2⟩ := a.2
  simp only [simplexDim]
  omega

/-- The combinatorial dimension of `X`, defined as the dimension of its associated abstract
simplicial complex on `V₁ ⊕ V₂`. -/
def crossDim (X : CrossBicomplex V₁ V₂) : WithBot ℕ∞ :=
  (orderIsoAbstractSimplicialComplex V₁ V₂ X).dimension

/-- Definitional equation for `CrossBicomplex.crossDim`. -/
theorem crossDim_def (X : CrossBicomplex V₁ V₂) :
    X.crossDim = (orderIsoAbstractSimplicialComplex V₁ V₂ X).dimension :=
  rfl

/-- The `n`-skeleton of a CSB `X`, restricting to crossimplices of dimension at most `n`
(`a.1.card + a.2.card ≤ n + 1`). -/
def skeleton (X : CrossBicomplex V₁ V₂) (n : ℕ) : CrossBicomplex V₁ V₂ where
  simplices := {a | a ∈ X ∧ a.1.card + a.2.card ≤ n + 1}
  nonempty_of_mem h := X.nonempty_of_mem h.1
  subset_mem h hb1 hb2 hne :=
    ⟨X.subset_mem h.1 hb1 hb2 hne,
      (add_le_add (Finset.card_le_card hb1) (Finset.card_le_card hb2)).trans h.2⟩
  inl_singleton_mem v := ⟨X.inl_singleton_mem v, by simp⟩
  inr_singleton_mem v := ⟨X.inr_singleton_mem v, by simp⟩

/-- Membership characterization for `X.skeleton n`. -/
@[simp, grind =]
theorem mem_skeleton_iff {X : CrossBicomplex V₁ V₂} {n : ℕ} {a : Finset V₁ × Finset V₂} :
    a ∈ X.skeleton n ↔ a ∈ X ∧ a.1.card + a.2.card ≤ n + 1 :=
  Iff.rfl

end BasicAPI

end CrossBicomplex

/-! ### 2. Two-layered networks, cross-clique bicomplexes, and multicomplexes -/

/-- A two-layered network `\Gamma` consisting of two intralayer simple graphs `\Gamma_1` on `V₁`
and `\Gamma_2` on `V₂`, together with a bipartite interlayer link relation `E_{1,2} ⊆ V₁ × V₂`. -/
@[ext]
structure TwoLayerNetwork (V₁ : Type*) (V₂ : Type*) where
  /-- Top intralayer graph on `V₁`. -/
  top : SimpleGraph V₁
  /-- Bottom intralayer graph on `V₂`. -/
  bot : SimpleGraph V₂
  /-- Interlayer edge relation between `V₁` and `V₂`. -/
  inter : V₁ → V₂ → Prop

/-- A pair `(σ₁, σ₂)` is a cross-clique in `\Gamma` if `σ₁` is a clique of `\Gamma.top`, `σ₂`
is a clique of `\Gamma.bot`, and every `v₁ ∈ σ₁` connects via `\Gamma.inter` to every
`v₂ ∈ σ₂`. -/
def IsCrossClique {V₁ V₂ : Type*} (Γ : TwoLayerNetwork V₁ V₂)
    (σ₁ : Finset V₁) (σ₂ : Finset V₂) : Prop :=
  Γ.top.IsClique (σ₁ : Set V₁) ∧ Γ.bot.IsClique (σ₂ : Set V₂) ∧
    ∀ v₁ ∈ σ₁, ∀ v₂ ∈ σ₂, Γ.inter v₁ v₂

/-- Characterization of `IsCrossClique`. -/
@[simp, grind =]
theorem isCrossClique_iff {V₁ V₂ : Type*} {Γ : TwoLayerNetwork V₁ V₂}
    {σ₁ : Finset V₁} {σ₂ : Finset V₂} :
    IsCrossClique Γ σ₁ σ₂ ↔
      Γ.top.IsClique (σ₁ : Set V₁) ∧ Γ.bot.IsClique (σ₂ : Set V₂) ∧
        ∀ v₁ ∈ σ₁, ∀ v₂ ∈ σ₂, Γ.inter v₁ v₂ :=
  Iff.rfl

/-- The cross-clique bicomplex associated to a two-layered network `\Gamma`, whose `(k, l)`-cells
are the `(k + 1, l + 1)`-cross-cliques of `\Gamma`. -/
def crossCliqueBicomplex {V₁ V₂ : Type*} (Γ : TwoLayerNetwork V₁ V₂) : CrossBicomplex V₁ V₂ where
  simplices := {a | (a.1.Nonempty ∨ a.2.Nonempty) ∧ IsCrossClique Γ a.1 a.2}
  nonempty_of_mem h := h.1
  subset_mem h hb1 hb2 hne :=
    ⟨hne,
      h.2.1.subset (Finset.coe_subset.mpr hb1),
      h.2.2.1.subset (Finset.coe_subset.mpr hb2),
      fun v₁ hv₁ v₂ hv₂ ↦ h.2.2.2 v₁ (hb1 hv₁) v₂ (hb2 hv₂)⟩
  inl_singleton_mem v :=
    ⟨Or.inl (singleton_nonempty v), by simp, by simp, fun _ _ _ h ↦ by simp at h⟩
  inr_singleton_mem v :=
    ⟨Or.inr (singleton_nonempty v), by simp, by simp, fun _ h _ _ ↦ by simp at h⟩

/-- Membership characterization for `crossCliqueBicomplex Γ`. -/
@[simp, grind =]
theorem mem_crossCliqueBicomplex_iff {V₁ V₂ : Type*} {Γ : TwoLayerNetwork V₁ V₂}
    {a : Finset V₁ × Finset V₂} :
    a ∈ crossCliqueBicomplex Γ ↔ (a.1.Nonempty ∨ a.2.Nonempty) ∧ IsCrossClique Γ a.1 a.2 :=
  Iff.rfl

/-- The top intralayer simplicial complex of `crossCliqueBicomplex Γ` is the Whitney clique complex
`Γ.top.cliqueComplex`. -/
@[simp]
theorem topComplex_crossCliqueBicomplex {V₁ V₂ : Type*} (Γ : TwoLayerNetwork V₁ V₂) :
    (crossCliqueBicomplex Γ).topComplex = Γ.top.cliqueComplex := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [CrossBicomplex.mem_topComplex_iff, mem_crossCliqueBicomplex_iff,
    isCrossClique_iff, SimpleGraph.mem_cliqueComplex_iff]
  constructor
  · rintro ⟨hne, hcl, _, _⟩
    exact ⟨hne.resolve_right (by simp), hcl⟩
  · rintro ⟨hne, hcl⟩
    exact ⟨Or.inl hne, hcl, by simp, fun _ _ _ hv2 ↦ by simp at hv2⟩

/-- The bottom intralayer simplicial complex of `crossCliqueBicomplex Γ` is the Whitney clique
complex `Γ.bot.cliqueComplex`. -/
@[simp]
theorem botComplex_crossCliqueBicomplex {V₁ V₂ : Type*} (Γ : TwoLayerNetwork V₁ V₂) :
    (crossCliqueBicomplex Γ).botComplex = Γ.bot.cliqueComplex := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [CrossBicomplex.mem_botComplex_iff, mem_crossCliqueBicomplex_iff,
    isCrossClique_iff, SimpleGraph.mem_cliqueComplex_iff]
  constructor
  · rintro ⟨hne, _, hcl, _⟩
    exact ⟨hne.resolve_left (by simp), hcl⟩
  · rintro ⟨hne, hcl⟩
    exact ⟨Or.inr hne, by simp, hcl, fun _ hv1 ↦ by simp at hv1⟩

/-- The top intralayer graph of `crossCliqueBicomplex Γ` recovers `Γ.top`. -/
@[simp]
theorem topGraph_crossCliqueBicomplex {V₁ V₂ : Type*} (Γ : TwoLayerNetwork V₁ V₂) :
    (crossCliqueBicomplex Γ).topGraph = Γ.top := by
  rw [CrossBicomplex.topGraph, topComplex_crossCliqueBicomplex,
    SimpleGraph.oneSkeleton_cliqueComplex]

/-- The bottom intralayer graph of `crossCliqueBicomplex Γ` recovers `Γ.bot`. -/
@[simp]
theorem botGraph_crossCliqueBicomplex {V₁ V₂ : Type*} (Γ : TwoLayerNetwork V₁ V₂) :
    (crossCliqueBicomplex Γ).botGraph = Γ.bot := by
  rw [CrossBicomplex.botGraph, botComplex_crossCliqueBicomplex,
    SimpleGraph.oneSkeleton_cliqueComplex]

/-- A crossimplicial multicomplex (CSM) on an index subset `S ⊆ ℕ`: a family of vertex types
`V s` for `s ∈ S` equipped with a CSB `bicomplex hst` on `(V s, V t)` for each ordered pair of
distinct indices `s ≠ t` in `S`. -/
@[ext]
structure CrossMulticomplex (S : Set ℕ) where
  /-- Vertex set `V_s` for each layer `s ∈ S`. -/
  vertex : S → Type*
  /-- Pairwise crossimplicial bicomplex `\mathcal{X}^{s,t}` for `s ≠ t`. -/
  bicomplex : ∀ {s t : S}, s ≠ t → CrossBicomplex (vertex s) (vertex t)

namespace CrossMulticomplex

/-- Predicate that a crossimplicial multicomplex is undirected: for all `s ≠ t`, `\mathcal{X}^{t,s}`
is the layer-swap of `\mathcal{X}^{s,t}`, putting `(σ, τ) ∈ \mathcal{X}^{s,t}` in canonical
bijection with `(τ, σ) ∈ \mathcal{X}^{t,s}`. -/
def IsUndirected {S : Set ℕ} (M : CrossMulticomplex S) : Prop :=
  ∀ {s t : S} (hst : s ≠ t), M.bicomplex hst.symm = (M.bicomplex hst).swap

/-- Definitional characterization of `CrossMulticomplex.IsUndirected`. -/
theorem isUndirected_def {S : Set ℕ} (M : CrossMulticomplex S) :
    M.IsUndirected ↔ ∀ {s t : S} (hst : s ≠ t), M.bicomplex hst.symm = (M.bicomplex hst).swap :=
  Iff.rfl

/-- An undirected CSM is completely determined by the upper-triangular family `s < t`. -/
def ofUpper {S : Set ℕ} (V : S → Type*)
    (upper : ∀ {s t : S}, s < t → CrossBicomplex (V s) (V t)) : CrossMulticomplex S where
  vertex := V
  bicomplex {s t} hst :=
    if hlt : s < t then upper hlt else (upper (lt_of_le_of_ne (not_lt.mp hlt) hst.symm)).swap

/-- On an upper pair `s < t`, `(ofUpper V upper).bicomplex` agrees with `upper`. -/
@[simp, grind =]
theorem ofUpper_bicomplex_lt {S : Set ℕ} (V : S → Type*)
    (upper : ∀ {s t : S}, s < t → CrossBicomplex (V s) (V t)) {s t : S} (hlt : s < t) :
    (ofUpper V upper).bicomplex (ne_of_lt hlt) = upper hlt := by
  dsimp only [ofUpper]
  exact dite_eq_left_of_eq_true (eq_true hlt)

/-- On a lower pair `t < s`, `(ofUpper V upper).bicomplex` is the layer-swap of `upper`. -/
@[simp, grind =]
theorem ofUpper_bicomplex_gt {S : Set ℕ} (V : S → Type*)
    (upper : ∀ {s t : S}, s < t → CrossBicomplex (V s) (V t)) {s t : S} (hgt : t < s) :
    (ofUpper V upper).bicomplex (ne_of_gt hgt) = (upper hgt).swap := by
  dsimp only [ofUpper]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr hgt.le))

/-- The CSM constructed from an upper-triangular family `s < t` is undirected. -/
theorem isUndirected_ofUpper {S : Set ℕ} (V : S → Type*)
    (upper : ∀ {s t : S}, s < t → CrossBicomplex (V s) (V t)) :
    (ofUpper V upper).IsUndirected := by
  intro s t hst
  dsimp only [ofUpper]
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hnot : ¬ t < s := not_lt.mpr hlt.le
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_right_of_eq_false (eq_false hnot)]
  · have hnot : ¬ s < t := not_lt.mpr hgt.le
    rw [dite_eq_left_of_eq_true (eq_true hgt), dite_eq_right_of_eq_false (eq_false hnot),
      CrossBicomplex.swap_swap]

/-- Two undirected CSMs on the same vertex family agreeing for all `s < t` are equal. -/
theorem eq_of_isUndirected_of_lt {S : Set ℕ} {M₁ M₂ : CrossMulticomplex S}
    (hV : M₁.vertex = M₂.vertex)
    (hu₁ : M₁.IsUndirected) (hu₂ : M₂.IsUndirected)
    (hlt : ∀ {s t : S} (h : s < t),
      hV ▸ M₁.bicomplex (ne_of_lt h) = M₂.bicomplex (ne_of_lt h)) :
    M₁ = M₂ := by
  cases M₁ with | mk V₁ B₁ =>
  cases M₂ with | mk V₂ B₂ =>
  dsimp only at hV
  subst hV
  congr 1
  funext s t hst
  rcases lt_or_gt_of_ne hst with h | h
  · exact hlt h
  · have h1 := hu₁ (ne_of_lt h)
    have h2 := hu₂ (ne_of_lt h)
    have heq : B₁ (ne_of_lt h) = B₂ (ne_of_lt h) := hlt h
    dsimp only at h1 h2
    rw [h1, h2, heq]

end CrossMulticomplex

end Papers.arxiv_2305_05860

end

end


