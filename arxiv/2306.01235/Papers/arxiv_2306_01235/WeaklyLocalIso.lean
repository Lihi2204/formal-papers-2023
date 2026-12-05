module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang-Eon Han, "Pseudocovering and digital
   covering spaces", arXiv:2306.01235, https://arxiv.org/abs/2306.01235v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01235.Preliminaries

/-!
# Local and Weakly Local $(k_0, k_1)$-Isomorphisms (`arXiv:2306.01235`, §3)

Formalization of Definitions 2–3 and Proposition 3.4 `(3.9)` of Sang-Eon Han,
*"Pseudocovering and digital covering spaces"* (`arXiv:2306.01235`):

- **Local $(k_0, k_1)$-isomorphisms and local $k_0$-isomorphisms (Definition 2)**:
  `IsLocalDigitalIso`, `isLocalDigitalIso_iff`, `isLocalDigitalIso_iff_induce`,
  `IsDigitalIso.isLocalDigitalIso`, `IsLocalDigitalIso.isDigitalContinuous`,
  `IsLocalDigitalIso.preimage_digitalNbhd`, `IsLocalDigitalIso.disjoint_digitalNbhd`,
  `IsLocalDigitalIso.surjective`, `IsSelfLocalDigitalIso`.
- **Weakly local ($WL$-) $(k_0, k_1)$-isomorphisms and $WL$-$k_0$-isomorphisms (Definition 3)**:
  `IsGraphWeaklyLocalDigitalIso`, `isGraphWeaklyLocalDigitalIso_iff`,
  `IsWeaklyLocalDigitalIso`, `isWeaklyLocalDigitalIso_iff`,
  `isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff`,
  `isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff_isDigitalIso`,
  `IsLocalDigitalIso.isWeaklyLocalDigitalIso`, `IsWeaklyLocalDigitalIso.isDigitalContinuous`,
  `IsWeaklyLocalDigitalIso.disjoint_digitalNbhd`, `IsSelfWeaklyLocalDigitalIso`.
- **Fibre neighborhood inclusion (Proposition 3.4 `(3.9)`)**:
  `iUnion_digitalNbhd_subset_preimage`, `biUnion_fibre_digitalNbhd_subset_preimage`.

## Source correspondence

- `main.tex`:
  - Definition 2 (§3): `IsLocalDigitalIso`, `isLocalDigitalIso_def`, `isLocalDigitalIso_iff`,
    `isLocalDigitalIso_iff_induce`, `IsSelfLocalDigitalIso`, `isSelfLocalDigitalIso_def`,
    `isSelfLocalDigitalIso_iff`.
  - Definition 3 (§3): `IsGraphWeaklyLocalDigitalIso`, `isGraphWeaklyLocalDigitalIso_def`,
    `isGraphWeaklyLocalDigitalIso_iff`, `IsWeaklyLocalDigitalIso`, `isWeaklyLocalDigitalIso_def`,
    `isWeaklyLocalDigitalIso_iff`, `isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff`,
    `isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff_isDigitalIso`,
    `IsSelfWeaklyLocalDigitalIso`, `isSelfWeaklyLocalDigitalIso_def`,
    `isSelfWeaklyLocalDigitalIso_iff`.
  - Proposition 3.4 `(3.9)` (§3): `iUnion_digitalNbhd_subset_preimage`,
    `biUnion_fibre_digitalNbhd_subset_preimage`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2306_01235

/-! ### 1. Local $(k_0, k_1)$-Isomorphisms (Definition 2) -/

/-- **Definition 2**: A map `h : X.carrier → Y.carrier` between digital images is a
**local $(k_0, k_1)$-isomorphism** if for every `x ∈ X`, `h` maps `digitalNbhd X x`
$(k_0, k_1)$-isomorphically onto `digitalNbhd Y (h x)`. -/
def IsLocalDigitalIso (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) : Prop :=
  X.graph.IsLocalDigitalIso Y.graph h

/-- Definitional unfolding of `IsLocalDigitalIso`. -/
lemma isLocalDigitalIso_def (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsLocalDigitalIso X Y h = X.graph.IsLocalDigitalIso Y.graph h :=
  rfl

/-- Logical characterization of `IsLocalDigitalIso`: for every `x ∈ X`, `h` restricts to an
adjacency-preserving and adjacency-reflecting bijection from `digitalNbhd X x` onto
`digitalNbhd Y (h x)`. -/
@[simp, grind =]
lemma isLocalDigitalIso_iff {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} :
    IsLocalDigitalIso X Y h ↔
      ∀ x : X.carrier,
        Set.BijOn h (digitalNbhd X x) (digitalNbhd Y (h x)) ∧
          ∀ ⦃u v : X.carrier⦄, u ∈ digitalNbhd X x → v ∈ digitalNbhd X x →
            (Y.graph.Adj (h u) (h v) ↔ X.graph.Adj u v) := by
  rw [isLocalDigitalIso_def]
  change X.graph.IsRadiusLocalDigitalIso Y.graph 1 h ↔ _
  rw [SimpleGraph.isRadiusLocalDigitalIso_iff]
  simp_rw [digitalNbhd_def]

/-- Induced-subgraph formulation of Definition 2: `h` is a local $(k_0, k_1)$-isomorphism iff for
every `x ∈ X`, `h` restricts to a digital isomorphism `N_{k_0}(x, 1) → N_{k_1}(h(x), 1)`. -/
theorem isLocalDigitalIso_iff_induce (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsLocalDigitalIso X Y h ↔
      ∀ x : X.carrier,
        ∃ hm : Set.MapsTo h (digitalNbhd X x) (digitalNbhd Y (h x)),
          _root_.SimpleGraph.Digital.IsDigitalIso (X.graph.induce (digitalNbhd X x))
            (Y.graph.induce (digitalNbhd Y (h x)))
            (hm.restrict h (digitalNbhd X x) (digitalNbhd Y (h x))) := by
  rw [isLocalDigitalIso_def]
  change X.graph.IsRadiusLocalDigitalIso Y.graph 1 h ↔ _
  rw [SimpleGraph.isRadiusLocalDigitalIso_iff_induce]
  simp_rw [digitalNbhd_def]

/-- Every global digital isomorphism is a local digital isomorphism. -/
theorem IsDigitalIso.isLocalDigitalIso {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} (hh : IsDigitalIso X Y h) :
    IsLocalDigitalIso X Y h := by
  rw [isDigitalIso_def] at hh
  rw [isLocalDigitalIso_def]
  exact _root_.SimpleGraph.Digital.IsDigitalIso.isRadiusLocalDigitalIso hh 1

/-- Every local digital isomorphism is digitally continuous. -/
theorem IsLocalDigitalIso.isDigitalContinuous {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} (hh : IsLocalDigitalIso X Y h) :
    IsDigitalContinuous X Y h := by
  rw [isLocalDigitalIso_def] at hh
  rw [isDigitalContinuous_def]
  exact SimpleGraph.IsLocalDigitalIso.digitalContinuous hh

/-- Under a local digital isomorphism `h`, the preimage of `digitalNbhd Y b` is the union of
`digitalNbhd X e` over `e ∈ h ⁻¹' {b}`. -/
theorem IsLocalDigitalIso.preimage_digitalNbhd {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} (hh : IsLocalDigitalIso X Y h) (b : Y.carrier) :
    h ⁻¹' digitalNbhd Y b = ⋃ e ∈ h ⁻¹' {b}, digitalNbhd X e := by
  rw [isLocalDigitalIso_def] at hh
  simpa only [digitalNbhd_def] using
    SimpleGraph.IsLocalDigitalIso.preimage_digitalNeighborhood_one hh b

/-- Unit digital neighborhoods around distinct points in the same fibre of a local digital
isomorphism are disjoint. -/
theorem IsLocalDigitalIso.disjoint_digitalNbhd {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} (hh : IsLocalDigitalIso X Y h) {e₁ e₂ : X.carrier}
    (hne : e₁ ≠ e₂) (heq : h e₁ = h e₂) :
    Disjoint (digitalNbhd X e₁) (digitalNbhd X e₂) := by
  rw [isLocalDigitalIso_def] at hh
  simpa only [digitalNbhd_def] using
    SimpleGraph.IsLocalDigitalIso.disjoint_digitalNeighborhood_one hh hne heq

/-- Every local digital isomorphism from a nonempty digital image into a connected digital image is
surjective. -/
theorem IsLocalDigitalIso.surjective {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} (hh : IsLocalDigitalIso X Y h)
    [Nonempty X.carrier] (hY : Y.graph.Connected) :
    Function.Surjective h := by
  rw [isLocalDigitalIso_def] at hh
  exact SimpleGraph.IsLocalDigitalIso.surjective hh hY

/-- **Definition 2 (local $k_0$-isomorphism)**: When `X` and `Y` share ambient dimension `n₀ = n₁`
and adjacency number `k₀ = k₁`, a local $(k_0, k_1)$-isomorphism is called a local
$k_0$-isomorphism. -/
def IsSelfLocalDigitalIso (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) : Prop :=
  X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsLocalDigitalIso X Y h

/-- Definitional unfolding of `IsSelfLocalDigitalIso`. -/
lemma isSelfLocalDigitalIso_def (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsSelfLocalDigitalIso X Y h =
      (X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsLocalDigitalIso X Y h) :=
  rfl

/-- Logical characterization of `IsSelfLocalDigitalIso`. -/
@[simp, grind =]
lemma isSelfLocalDigitalIso_iff {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} :
    IsSelfLocalDigitalIso X Y h ↔
      X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsLocalDigitalIso X Y h :=
  Iff.rfl

/-! ### 2. Weakly Local ($WL$-) $(k_0, k_1)$-Isomorphisms (Definition 3) -/

/-- Graph-level weakly local ($WL$-) digital isomorphism: for every vertex `x`, `h` restricts to a
digital isomorphism from `G₁.digitalNeighborhood x 1` onto its image in `G₂`. -/
def IsGraphWeaklyLocalDigitalIso {V W : Type*} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (h : V → W) : Prop :=
  ∀ x : V,
    _root_.SimpleGraph.Digital.IsDigitalIso (G₁.induce (G₁.digitalNeighborhood x 1))
      (G₂.induce (h '' G₁.digitalNeighborhood x 1))
      ((Set.mapsTo_image h (G₁.digitalNeighborhood x 1)).restrict
        h (G₁.digitalNeighborhood x 1) (h '' G₁.digitalNeighborhood x 1))

/-- Definitional unfolding of `IsGraphWeaklyLocalDigitalIso`. -/
lemma isGraphWeaklyLocalDigitalIso_def {V W : Type*} (G₁ : SimpleGraph V)
    (G₂ : SimpleGraph W) (h : V → W) :
    IsGraphWeaklyLocalDigitalIso G₁ G₂ h =
      (∀ x : V,
        _root_.SimpleGraph.Digital.IsDigitalIso (G₁.induce (G₁.digitalNeighborhood x 1))
          (G₂.induce (h '' G₁.digitalNeighborhood x 1))
          ((Set.mapsTo_image h (G₁.digitalNeighborhood x 1)).restrict
            h (G₁.digitalNeighborhood x 1) (h '' G₁.digitalNeighborhood x 1))) :=
  rfl

/-- Logical characterization of `IsGraphWeaklyLocalDigitalIso`: `h` is injective on every unit
neighborhood `G₁.digitalNeighborhood x 1` and preserves and reflects adjacency on it. -/
@[simp, grind =]
theorem isGraphWeaklyLocalDigitalIso_iff {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {h : V → W} :
    IsGraphWeaklyLocalDigitalIso G₁ G₂ h ↔
      ∀ x : V,
        Set.InjOn h (G₁.digitalNeighborhood x 1) ∧
          ∀ ⦃u v : V⦄,
            u ∈ G₁.digitalNeighborhood x 1 → v ∈ G₁.digitalNeighborhood x 1 →
              (G₂.Adj (h u) (h v) ↔ G₁.Adj u v) := by
  rw [isGraphWeaklyLocalDigitalIso_def]
  refine forall_congr' fun x ↦ ?_
  rw [SimpleGraph.Digital.IsDigitalIso,
    SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
  constructor
  · rintro ⟨⟨hinj, _⟩, hadj⟩
    refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ (hadj ⟨u, hu⟩ ⟨v, hv⟩).symm⟩
    exact congrArg Subtype.val (hinj (Subtype.ext huv :
      (Set.mapsTo_image h (G₁.digitalNeighborhood x 1)).restrict
        h (G₁.digitalNeighborhood x 1) (h '' G₁.digitalNeighborhood x 1) ⟨u, hu⟩ =
      (Set.mapsTo_image h (G₁.digitalNeighborhood x 1)).restrict
        h (G₁.digitalNeighborhood x 1) (h '' G₁.digitalNeighborhood x 1) ⟨v, hv⟩))
  · rintro ⟨hinj, hadj⟩
    refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext (hinj hu hv (congrArg Subtype.val huv)),
      ?_⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hadj hu hv).symm⟩
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- **Definition 3**: A map `h : X.carrier → Y.carrier` between digital images is a
**weakly local ($WL$-) $(k_0, k_1)$-isomorphism** if for every `x ∈ X`, `h` maps
`digitalNbhd X x` $(k_0, k_1)$-isomorphically onto `h '' digitalNbhd X x`. -/
def IsWeaklyLocalDigitalIso (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) : Prop :=
  ∀ x : X.carrier,
    _root_.SimpleGraph.Digital.IsDigitalIso (X.graph.induce (digitalNbhd X x))
      (Y.graph.induce (h '' digitalNbhd X x))
      ((Set.mapsTo_image h (digitalNbhd X x)).restrict
        h (digitalNbhd X x) (h '' digitalNbhd X x))

/-- Definitional unfolding of `IsWeaklyLocalDigitalIso`. -/
lemma isWeaklyLocalDigitalIso_def (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsWeaklyLocalDigitalIso X Y h =
      (∀ x : X.carrier,
        _root_.SimpleGraph.Digital.IsDigitalIso (X.graph.induce (digitalNbhd X x))
          (Y.graph.induce (h '' digitalNbhd X x))
          ((Set.mapsTo_image h (digitalNbhd X x)).restrict
            h (digitalNbhd X x) (h '' digitalNbhd X x))) :=
  rfl

/-- Logical characterization of `IsWeaklyLocalDigitalIso`: for every `x ∈ X`, `h` is injective on
`digitalNbhd X x` and preserves and reflects digital adjacency on `digitalNbhd X x`. -/
@[simp, grind =]
theorem isWeaklyLocalDigitalIso_iff {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} :
    IsWeaklyLocalDigitalIso X Y h ↔
      ∀ x : X.carrier,
        Set.InjOn h (digitalNbhd X x) ∧
          ∀ ⦃u v : X.carrier⦄, u ∈ digitalNbhd X x → v ∈ digitalNbhd X x →
            (Y.graph.Adj (h u) (h v) ↔ X.graph.Adj u v) := by
  have hgraph : IsWeaklyLocalDigitalIso X Y h ↔ IsGraphWeaklyLocalDigitalIso X.graph Y.graph h := by
    rw [isWeaklyLocalDigitalIso_def, isGraphWeaklyLocalDigitalIso_def]
    simp_rw [digitalNbhd_def]
  rw [hgraph, isGraphWeaklyLocalDigitalIso_iff]
  simp_rw [digitalNbhd_def]

/-- Restriction of a map `p : X.carrier → Y.carrier` from `digitalNbhd X e` into `digitalNbhd Y b`
is a graph-level $WL$-$(k_0, k_1)$-isomorphism iff `p` is injective and preserves and reflects
adjacency on `digitalNbhd X e`. -/
theorem isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff
    {X Y : DigitalTopology.DigitalImage} {p : X.carrier → Y.carrier}
    {e : X.carrier} {b : Y.carrier}
    (hm : Set.MapsTo p (digitalNbhd X e) (digitalNbhd Y b)) :
    IsGraphWeaklyLocalDigitalIso
        (X.graph.induce (digitalNbhd X e))
        (Y.graph.induce (digitalNbhd Y b))
        (hm.restrict p (digitalNbhd X e) (digitalNbhd Y b)) ↔
      Set.InjOn p (digitalNbhd X e) ∧
        ∀ ⦃u v : X.carrier⦄, u ∈ digitalNbhd X e → v ∈ digitalNbhd X e →
          (Y.graph.Adj (p u) (p v) ↔ X.graph.Adj u v) := by
  rw [isGraphWeaklyLocalDigitalIso_iff]
  let e₀ : digitalNbhd X e := ⟨e, self_mem_digitalNbhd X e⟩
  have huniv : ∀ u : digitalNbhd X e,
      u ∈ (X.graph.induce (digitalNbhd X e)).digitalNeighborhood e₀ 1 := by
    intro u
    rw [SimpleGraph.digitalNeighborhood_one, Set.mem_insert_iff]
    rcases mem_digitalNbhd_iff.mp u.2 with hux | hadj
    · exact Or.inl (Subtype.ext hux)
    · exact Or.inr hadj
  constructor
  · intro hwl
    obtain ⟨hinj, hadj⟩ := hwl e₀
    refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ ?_⟩
    · exact congrArg Subtype.val
        (hinj (huniv ⟨u, hu⟩) (huniv ⟨v, hv⟩) (Subtype.ext huv))
    · exact hadj (huniv ⟨u, hu⟩) (huniv ⟨v, hv⟩)
  · rintro ⟨hinj, hadj⟩ x
    refine ⟨fun u _ v _ huv ↦ ?_, fun u v _ _ ↦ hadj u.2 v.2⟩
    exact Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val huv))

/-- Restriction of `p : X.carrier → Y.carrier` from `digitalNbhd X e` into `digitalNbhd Y b` is a
graph-level $WL$-$(k_0, k_1)$-isomorphism iff it is a digital isomorphism from `digitalNbhd X e`
onto `p '' digitalNbhd X e`. -/
theorem isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff_isDigitalIso
    {X Y : DigitalTopology.DigitalImage} {p : X.carrier → Y.carrier}
    {e : X.carrier} {b : Y.carrier}
    (hm : Set.MapsTo p (digitalNbhd X e) (digitalNbhd Y b)) :
    IsGraphWeaklyLocalDigitalIso
        (X.graph.induce (digitalNbhd X e))
        (Y.graph.induce (digitalNbhd Y b))
        (hm.restrict p (digitalNbhd X e) (digitalNbhd Y b)) ↔
      _root_.SimpleGraph.Digital.IsDigitalIso (X.graph.induce (digitalNbhd X e))
        (Y.graph.induce (p '' digitalNbhd X e))
        ((Set.mapsTo_image p (digitalNbhd X e)).restrict
          p (digitalNbhd X e) (p '' digitalNbhd X e)) := by
  rw [isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff hm,
    SimpleGraph.Digital.IsDigitalIso,
    SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
  constructor
  · rintro ⟨hinj, hadj⟩
    refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext (hinj hu hv (congrArg Subtype.val huv)),
      ?_⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hadj hu hv).symm⟩
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨⟨hinj, _⟩, hadj⟩
    refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ (hadj ⟨u, hu⟩ ⟨v, hv⟩).symm⟩
    exact congrArg Subtype.val (hinj (Subtype.ext huv :
      (Set.mapsTo_image p (digitalNbhd X e)).restrict
        p (digitalNbhd X e) (p '' digitalNbhd X e) ⟨u, hu⟩ =
      (Set.mapsTo_image p (digitalNbhd X e)).restrict
        p (digitalNbhd X e) (p '' digitalNbhd X e) ⟨v, hv⟩))

/-- Every local $(k_0, k_1)$-isomorphism is a weakly local $(k_0, k_1)$-isomorphism. -/
theorem IsLocalDigitalIso.isWeaklyLocalDigitalIso
    {X Y : DigitalTopology.DigitalImage} {h : X.carrier → Y.carrier}
    (hh : IsLocalDigitalIso X Y h) :
    IsWeaklyLocalDigitalIso X Y h := by
  rw [isLocalDigitalIso_iff] at hh
  rw [isWeaklyLocalDigitalIso_iff]
  intro x
  exact ⟨(hh x).1.injOn, (hh x).2⟩

/-- Every weakly local $(k_0, k_1)$-isomorphism is digitally $(k_0, k_1)$-continuous. -/
theorem IsWeaklyLocalDigitalIso.isDigitalContinuous
    {X Y : DigitalTopology.DigitalImage} {h : X.carrier → Y.carrier}
    (hh : IsWeaklyLocalDigitalIso X Y h) :
    IsDigitalContinuous X Y h := by
  rw [isWeaklyLocalDigitalIso_iff] at hh
  rw [isDigitalContinuous_iff]
  intro x y hxy
  have hy : y ∈ digitalNbhd X x := mem_digitalNbhd_iff.mpr (Or.inr hxy)
  exact Or.inr (((hh x).2 (self_mem_digitalNbhd X x) hy).mpr hxy)

/-- Distinct points in the same fibre of a weakly local $(k_0, k_1)$-isomorphism have disjoint
unit digital neighborhoods. -/
theorem IsWeaklyLocalDigitalIso.disjoint_digitalNbhd
    {X Y : DigitalTopology.DigitalImage} {h : X.carrier → Y.carrier}
    (hh : IsWeaklyLocalDigitalIso X Y h) {e₁ e₂ : X.carrier}
    (hne : e₁ ≠ e₂) (heq : h e₁ = h e₂) :
    Disjoint (digitalNbhd X e₁) (digitalNbhd X e₂) := by
  rw [isWeaklyLocalDigitalIso_iff] at hh
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have he₁z : e₁ ∈ digitalNbhd X z := digitalNbhd_symm.mp hz₁
  have he₂z : e₂ ∈ digitalNbhd X z := digitalNbhd_symm.mp hz₂
  exact hne ((hh z).1 he₁z he₂z heq)

/-- **Definition 3 ($WL$-$k_0$-isomorphism)**: When `X` and `Y` share ambient dimension `n₀ = n₁`
and adjacency number `k₀ = k₁`, a $WL$-$(k_0, k_1)$-isomorphism is called a
$WL$-$k_0$-isomorphism. -/
def IsSelfWeaklyLocalDigitalIso (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) : Prop :=
  X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsWeaklyLocalDigitalIso X Y h

/-- Definitional unfolding of `IsSelfWeaklyLocalDigitalIso`. -/
lemma isSelfWeaklyLocalDigitalIso_def (X Y : DigitalTopology.DigitalImage)
    (h : X.carrier → Y.carrier) :
    IsSelfWeaklyLocalDigitalIso X Y h =
      (X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsWeaklyLocalDigitalIso X Y h) :=
  rfl

/-- Logical characterization of `IsSelfWeaklyLocalDigitalIso`. -/
@[simp, grind =]
lemma isSelfWeaklyLocalDigitalIso_iff {X Y : DigitalTopology.DigitalImage}
    {h : X.carrier → Y.carrier} :
    IsSelfWeaklyLocalDigitalIso X Y h ↔
      X.dim = Y.dim ∧ X.adjNum = Y.adjNum ∧ IsWeaklyLocalDigitalIso X Y h :=
  Iff.rfl

/-! ### 3. Fibre Neighborhood Inclusion (Proposition 3.4 `(3.9)`) -/

/-- **Proposition 3.4 `(3.9)` (indexed form)**: For any $WL$-$(k_0, k_1)$-isomorphism
`p : E.carrier → B.carrier`, `b ∈ B`, and family `(e_i)_{i ∈ M}` in the fibre `p ⁻¹' {b}`,
the union $\bigcup_{i \in M} N_{k_0}(e_i, 1)$ is contained in $p^{-1}(N_{k_1}(b, 1))$. -/
theorem iUnion_digitalNbhd_subset_preimage {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} (hp : IsWeaklyLocalDigitalIso E B p) (b : B.carrier)
    {M : Type*} (e : M → E.carrier) (he : ∀ i : M, e i ∈ p ⁻¹' {b}) :
    (⋃ i : M, digitalNbhd E (e i)) ⊆ p ⁻¹' digitalNbhd B b := by
  have hcont := (isDigitalContinuous_iff_image_digitalNbhd E B p).mp hp.isDigitalContinuous
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  have hpi : p (e i) = b := he i
  have hpx : p x ∈ digitalNbhd B (p (e i)) := hcont (e i) (Set.mem_image_of_mem p hxi)
  rwa [hpi] at hpx

/-- **Proposition 3.4 `(3.9)` (fibre-union form)**: For any $WL$-$(k_0, k_1)$-isomorphism
`p : E.carrier → B.carrier` and `b ∈ B`, $\bigcup_{e \in p^{-1}(\{b\})} N_{k_0}(e, 1)$ is
contained in $p^{-1}(N_{k_1}(b, 1))$. -/
theorem biUnion_fibre_digitalNbhd_subset_preimage {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} (hp : IsWeaklyLocalDigitalIso E B p) (b : B.carrier) :
    (⋃ e ∈ p ⁻¹' {b}, digitalNbhd E e) ⊆ p ⁻¹' digitalNbhd B b := by
  have hcont := (isDigitalContinuous_iff_image_digitalNbhd E B p).mp hp.isDigitalContinuous
  intro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
  have hpe : p e = b := he
  have hpx : p x ∈ digitalNbhd B (p e) := hcont e (Set.mem_image_of_mem p hxe)
  rwa [hpe] at hpx

end Papers.arxiv_2306_01235
